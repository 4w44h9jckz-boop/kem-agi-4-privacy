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
