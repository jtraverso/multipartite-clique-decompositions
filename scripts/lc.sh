#!/bin/bash
# usage: lc.sh BKLOTGen/Foo.lean -- compile one module with lean.exe directly (global lock held),
# writing .olean/.ilean into .lake/build/lib/lean so that later modules can import it.
P=/c/lean/bklot_general
f=$1; m=${f%.lean}; log=$P/.tmp/$(echo $m | tr '/' '_').log
mkdir -p $P/.lake/build/lib/lean/$(dirname $m)
cat > $P/.tmp/lc_inner_$(echo $m | tr '/' '_').sh <<EOS
export LEAN_PATH="\$(cat $P/.tmp/leanpath.txt | tr -d '\r\n')"
cd $P
/c/Users/jtrav/.elan/toolchains/leanprover--lean4---v4.35.0-rc3/bin/lean.exe -o .lake/build/lib/lean/$m.olean -i .lake/build/lib/lean/$m.ilean $f
EOS
bash /c/lean/palomar-helpers/lean_locked.sh $P bash $P/.tmp/lc_inner_$(echo $m | tr '/' '_').sh > "$log" 2>&1 < /dev/null
echo "EXIT $?" >> "$log"
grep -v "jobassign" "$log" | head -${2:-60}
