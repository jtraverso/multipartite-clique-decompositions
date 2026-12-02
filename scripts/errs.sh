#!/bin/bash
# print only error blocks (and file markers) from a lean log
awk '/^=== /{print; next} /^EXIT|^ALLOK|^FAIL/{print; next} /: error/{p=1} /: warning/{p=0} p{print}' "${1:-/c/lean/bklot_general/.tmp/chain.log}" | head -${2:-150}
