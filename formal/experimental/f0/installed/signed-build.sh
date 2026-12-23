#!/usr/bin/env bash
# Build only from the approved revision in a fresh, private workspace.
set -euo pipefail
out=$1
lane=$2
lean=$3
dump=$4
rev=0d7a6075e46e363b41575ab05a563f479bc1e8ef
[[ "$out" == /private/tmp/* ]]
mkdir -m 700 "$out/signed"
(cd ../../.. && git archive "$rev" formal/Surface/Surface formal/experimental/{scope,semantics,f0,f0029/B0V1Inventory.lean} \
    spock/{Cargo.toml,specs,examples} tools/surface/cases/case0081.spock) | tar -xf - -C "$out/signed"
cd "$out/signed/formal/experimental/f0"
just map-induction "$out/build" "$lane" "$lean" "$dump"
