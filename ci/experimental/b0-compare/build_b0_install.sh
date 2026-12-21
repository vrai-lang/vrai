#!/usr/bin/env bash
# Build the isolated B0 source-profile installation from a frozen candidate checkout.
# Mirrors b3-install in the candidate's b3.just, with the source profile switched on.
set -euo pipefail
umask 077
cand=$(cd "$1" && pwd -P)
out=$2
[[ "$out" = /* && "$out" != *:* ]]
mkdir "$out"
out=$(cd "$out" && pwd -P)
install="$out/install"
unset VRAI_CAPTURE LEAN_PATH
(cd "$cand/formal/experimental/f0029" && python3 -IB - "$install" <<'PY'
from pathlib import Path
import runpy, sys
runpy.run_path("rust_search_stage.py")["install"](Path(sys.argv[1]).resolve(), source=True)
PY
)
cd "$cand/spock"
export CARGO_TARGET_DIR="$out/target"
export VRAI_B3_SEAL
VRAI_B3_SEAL=$(cat "$install/seal")
[[ "$VRAI_B3_SEAL" =~ ^[0-9a-f]{64}$ ]]
cargo +1.97 build --locked --profile gate -p spock_types --example surface_ast_dump --features experimental-certified-run
cp "$CARGO_TARGET_DIR/gate/examples/surface_ast_dump" "$install/"
cargo +1.97 build --locked --profile gate -p spock-cli --bin spock --features experimental-rust-evidence
cp "$CARGO_TARGET_DIR/gate/spock" "$install/"
{ rustc +1.97 -Vv; sha256sum Cargo.lock; cat "$install/checker/sources.sha256" "$install/seal"; } > "$install/build.txt"
test -f "$install/checker/modules/B0V1Route.olean"
test -f "$install/checker/front/source/plan.json"
