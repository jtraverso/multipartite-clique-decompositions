#!/bin/bash
# usage: chain.sh A.lean B.lean ... -- compile modules in order inside ONE global-lock acquisition;
# stop at the first failure. Log in .tmp/chain.log
P=/c/lean/bklot_general
inner=$P/.tmp/chain_inner.sh
{
echo 'export LEAN_PATH="$(cat '$P'/.tmp/leanpath.txt | tr -d '"'"'\r\n'"'"')"'
echo "cd $P"
for f in "$@"; do
  m=${f%.lean}
  echo "mkdir -p .lake/build/lib/lean/$(dirname $m)"
  echo "echo '=== $f'"
  echo "/c/Users/jtrav/.elan/toolchains/leanprover--lean4---v4.35.0-rc3/bin/lean.exe -o .lake/build/lib/lean/$m.olean -i .lake/build/lib/lean/$m.ilean $f || { echo FAIL $f; exit 1; }"
done
echo "echo ALLOK"
} > $inner
bash /c/lean/palomar-helpers/lean_locked.sh $P bash $inner > $P/.tmp/chain.log 2>&1 < /dev/null
echo "EXIT $?" >> $P/.tmp/chain.log
grep -v jobassign $P/.tmp/chain.log | head -${CHAIN_LINES:-80}
