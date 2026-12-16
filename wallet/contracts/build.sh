#!/usr/bin/env bash
# Compiles the wallet's contracts into build/<Name>.json (abi, bytecode, runtime).
# Usage: SOLC=/path/to/solc-0.8.30 wallet/contracts/build.sh
set -euo pipefail
cd "$(dirname "$0")"
SOLC="${SOLC:-solc}"
"$SOLC" --version | tail -1
for f in ERC5564Announcer ERC6538Registry StealthPay SuiteCanary; do
  "$SOLC" --optimize --optimize-runs 200 --evm-version prague --combined-json abi,bin,bin-runtime "$f.sol" \
    | python3 -c "
import json,sys
d=json.load(sys.stdin)['contracts']
k=[k for k in d if k.endswith(':$f')][0]
c=d[k]
json.dump({'contract':'$f','compiler':'$("$SOLC" --version | tail -1)','abi':c['abi'],'bytecode':'0x'+c['bin'],'runtime':'0x'+c['bin-runtime']},open('build/$f.json','w'),indent=1)
print('$f', len(c['bin'])//2, 'bytes')"
done
# Yul contracts (the frame opcodes need verbatim): creation and runtime code via standard JSON.
for f in FrameAccount FrameAccountProxy Create2Factory WotsValidator; do
  python3 - "$SOLC" "$f" <<'PY'
import json, subprocess, sys
solc, name = sys.argv[1], sys.argv[2]
inp = {"language": "Yul", "sources": {f"{name}.yul": {"content": open(f"{name}.yul").read()}},
       "settings": {"evmVersion": "prague", "optimizer": {"enabled": True, "details": {"yul": True}},
                    "outputSelection": {"*": {"*": ["evm.bytecode.object", "evm.deployedBytecode.object"]}}}}
out = json.loads(subprocess.run([solc, "--standard-json"], input=json.dumps(inp), capture_output=True, text=True).stdout)
errs = [e for e in out.get("errors", []) if e.get("severity") == "error"]
assert not errs, errs
c = out["contracts"][f"{name}.yul"][name]["evm"]
ver = subprocess.run([solc, "--version"], capture_output=True, text=True).stdout.strip().splitlines()[-1]
json.dump({"contract": name, "compiler": ver, "abi": [], "bytecode": "0x" + c["bytecode"]["object"],
           "runtime": "0x" + c["deployedBytecode"]["object"]}, open(f"build/{name}.json", "w"), indent=1)
print(name, len(c["bytecode"]["object"]) // 2, "bytes")
PY
done
