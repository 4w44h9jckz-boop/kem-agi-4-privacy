// The Go side of the KEM differential test (wallet/src/bin/kemdiff.rs): Go's crypto/mlkem
// recomputes the wallet's ML-KEM-768 and ML-KEM-1024 cases, with crypto/mlkem/mlkemtest for
// deterministic encapsulation, and encapsulates N times per KEM with its own randomness
// for the wallet to decapsulate. Go has X-Wing only inside crypto/hpke, which does not export
// the KEM's shared secret, so X-Wing cases are skipped here.
//
// Usage: go run . CASES N    (prints a JSON report)
package main

import (
	"bufio"
	"bytes"
	"crypto/mlkem"
	"crypto/mlkem/mlkemtest"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"
	"runtime"
	"strconv"
	"strings"
)

type kem struct {
	keygen func(seed []byte) (pk []byte, dec func(ct []byte) ([]byte, error), err error)
	encDet func(pk, m []byte) (ss, ct []byte, err error)
	encRnd func(pk []byte) (ss, ct []byte, err error)
	pkOK   func(pk []byte) bool
}

var kems = map[string]kem{
	"mlkem768": {
		keygen: func(seed []byte) ([]byte, func([]byte) ([]byte, error), error) {
			dk, err := mlkem.NewDecapsulationKey768(seed)
			if err != nil {
				return nil, nil, err
			}
			return dk.EncapsulationKey().Bytes(), dk.Decapsulate, nil
		},
		encDet: func(pk, m []byte) ([]byte, []byte, error) {
			ek, err := mlkem.NewEncapsulationKey768(pk)
			if err != nil {
				return nil, nil, err
			}
			return mlkemtest.Encapsulate768(ek, m)
		},
		encRnd: func(pk []byte) ([]byte, []byte, error) {
			ek, err := mlkem.NewEncapsulationKey768(pk)
			if err != nil {
				return nil, nil, err
			}
			ss, ct := ek.Encapsulate()
			return ss, ct, nil
		},
		pkOK: func(pk []byte) bool { _, err := mlkem.NewEncapsulationKey768(pk); return err == nil },
	},
	"mlkem1024": {
		keygen: func(seed []byte) ([]byte, func([]byte) ([]byte, error), error) {
			dk, err := mlkem.NewDecapsulationKey1024(seed)
			if err != nil {
				return nil, nil, err
			}
			return dk.EncapsulationKey().Bytes(), dk.Decapsulate, nil
		},
		encDet: func(pk, m []byte) ([]byte, []byte, error) {
			ek, err := mlkem.NewEncapsulationKey1024(pk)
			if err != nil {
				return nil, nil, err
			}
			return mlkemtest.Encapsulate1024(ek, m)
		},
		encRnd: func(pk []byte) ([]byte, []byte, error) {
			ek, err := mlkem.NewEncapsulationKey1024(pk)
			if err != nil {
				return nil, nil, err
			}
			ss, ct := ek.Encapsulate()
			return ss, ct, nil
		},
		pkOK: func(pk []byte) bool { _, err := mlkem.NewEncapsulationKey1024(pk); return err == nil },
	},
}

func unhex(s string) []byte {
	b, err := hex.DecodeString(s)
	if err != nil {
		panic(err)
	}
	return b
}

func main() {
	if len(os.Args) != 3 {
		fmt.Fprintln(os.Stderr, "usage: go run . CASES N")
		os.Exit(2)
	}
	n, _ := strconv.Atoi(os.Args[2])
	f, err := os.Open(os.Args[1])
	if err != nil {
		panic(err)
	}
	defer f.Close()

	impl := "Go crypto/mlkem (" + runtime.Version() + ")"
	checks := map[string]map[string][2]int{}
	skipped := map[string]int{}
	mismatches := []string{}
	type enc struct {
		Kem  string `json:"kem"`
		Seed string `json:"seed"`
		Ct   string `json:"ct"`
		Ss   string `json:"ss"`
	}
	encaps := []enc{}
	done := map[string]int{}

	tally := func(k, check string, ok bool, source string) {
		if checks[k] == nil {
			checks[k] = map[string][2]int{}
		}
		c := checks[k][check]
		if ok {
			c[0]++
		} else {
			mismatches = append(mismatches, fmt.Sprintf("%s: %s %s %s", impl, k, source, check))
		}
		c[1]++
		checks[k][check] = c
	}

	sc := bufio.NewScanner(f)
	sc.Buffer(make([]byte, 1<<20), 1<<24)
	for sc.Scan() {
		x := strings.Fields(sc.Text())
		name, source := x[0], x[1]
		k, ok := kems[name]
		if !ok {
			skipped[name]++
			continue
		}
		seed, pk, m, ct, ss := unhex(x[2]), unhex(x[3]), unhex(x[4]), unhex(x[5]), unhex(x[6])
		gpk, dec, err := k.keygen(seed)
		tally(name, "keygen", err == nil && bytes.Equal(gpk, pk), source)
		if err != nil {
			continue
		}
		got, err := dec(ct)
		tally(name, "decaps", err == nil && bytes.Equal(got, ss), source)
		r1, e1 := dec(unhex(x[7]))
		r2, e2 := dec(unhex(x[9]))
		tally(name, "rejection", e1 == nil && e2 == nil && bytes.Equal(r1, unhex(x[8])) && bytes.Equal(r2, unhex(x[10])), source)
		dss, dct, err := k.encDet(pk, m)
		tally(name, "encaps_det", err == nil && bytes.Equal(dss, ss) && bytes.Equal(dct, ct), source)
		verdict := "reject"
		if k.pkOK(unhex(x[11])) {
			verdict = "accept"
		}
		tally(name, "bad_pk", verdict == x[12], source)
		if strings.HasPrefix(source, "label/") && done[name] < n {
			rss, rct, err := k.encRnd(pk)
			if err != nil {
				panic(err)
			}
			encaps = append(encaps, enc{name, x[2], hex.EncodeToString(rct), hex.EncodeToString(rss)})
			done[name]++
		}
	}
	if err := sc.Err(); err != nil {
		panic(err)
	}
	out, _ := json.MarshalIndent(map[string]any{
		"impl":       impl,
		"checks":     checks,
		"observed":   map[string]any{"skipped_cases": skipped, "why": "X-Wing is in crypto/hpke only, which does not export the KEM's shared secret"},
		"mismatches": mismatches,
		"encaps":     encaps,
	}, "", " ")
	fmt.Println(string(out))
}
