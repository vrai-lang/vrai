# Experimental #585. Standalone Linux installation from this checkout.
b3-negative:
    python3 -IB rust_search_negative.py

# Diagnostic staging only. Each kernel probe runs in a separate process.
b3-row-stage packet sha out:
    python3 -IB ../../../ci/experimental/f0029/row_cost.py {{quote(packet)}} {{quote(sha)}} {{quote(out)}}

# Isolated B0 contract and structural proofs. Reuse the exporter and shared parents only.
b0-stage install out:
    #!/usr/bin/env bash
    set -euo pipefail
    umask 077
    install=$(cd {{quote(install)}} && pwd -P)
    mkdir {{quote(out)}}
    out=$(cd {{quote(out)}} && pwd -P)
    [[ "$out" != *:* && "$install" != *:* ]]
    (cd ../../../spock/crates/spock/tests/fixtures && "$install/surface_ast_dump" --inventory b0_swap.spock) > "$out/b0.json"
    for leaf in B0Language B0Catalog B0Expressions B0Source B0Origin B0Bounds B0Admission \
        B0Guarantee B0Fixture B0Controls B0Projection B0Resolve B0Facts B0Declarations \
        B0Frame B0Layout B0Assignments B0Actions B0Schedule B0Input B0Requests B0Evidence \
        B0Order B0EvidenceControls B0Front B0Reserve B0Types B0Signatures B0Callables \
        B0Tables B0State B0Bindings B0Record B0TypeOk B0Assembly B0Claims B0Retention \
        B0Safety B0Elaborate B0Marks B0BodyExpr B0BodyForms B0BodyWrites \
        B0BodyBlock B0BodyLoop B0BodyModel B0BodyPass B0TrField B0TrBool \
        B0TrWrites B0TrEntry B0TrActions B0Local B0Core \
        B0Inspect B0SemRequests B0SemFrame B0SemExpr B0SemWrites B0SemLoad B0Complete; do
        cp "$leaf.lean" "$out/"
        echo "$leaf" >> "$out/modules.list"
    done

# Experimental #605 author diagnostic. Stage one retained packet, never issue.
b0-v1-stage packet out:
    #!/usr/bin/env bash
    set -euo pipefail
    umask 077
    mkdir {{quote(out)}}
    out=$(cd {{quote(out)}} && pwd -P)
    [[ "$out" != *:* ]]
    cp {{quote(packet)}} "$out/rust-run.json"
    mkdir "$out/CertifiedRun"
    for leaf in Cover Order Transport; do
        cp "../certified/CertifiedRun/$leaf.lean" "$out/CertifiedRun/"
        echo "CertifiedRun/$leaf" >> "$out/modules.list"
    done
    # Change only the provider import, as in the family and legacy B0 plans.
    [[ "$(head -1 RustSearchVerify.lean)" == "import InstanceRustInventory" ]]
    { echo "import B0V1Kernel"; tail -n +2 RustSearchVerify.lean; } > "$out/RustSearchVerify.lean"
    for leaf in RustSearchPacket RustSearchRows RustSearchIR RustSearchInputs RustSearchValidation RustSearchQuotation \
        B0Language B0Catalog B0Expressions B0Source B0Origin B0Bounds B0Admission \
        B0Projection B0Resolve B0Facts B0Declarations B0Frame B0Layout B0Assignments \
        B0Actions B0Schedule B0Input B0Requests B0Evidence B0V1Translation B0V1Statement \
        B0V1Source B0V1Plain B0V1Packet B0V1Kernel RustSearchVerify \
        B0V1PacketControls B0V1Inventory B0V1Probe \
        B0V1CopyControl B0V1LegacyControl B0V1InventoryControls; do
        if [[ "$leaf" != RustSearchVerify ]]; then cp "$leaf.lean" "$out/"; fi
        echo "$leaf" >> "$out/modules.list"
    done

# Separate trials reuse the completed private source proofs. Run each
# RustSearchVerify through the lane guard before checking the logs.
b0-v1-substitutions proofs out:
    python3 -IB b0_v1_substitutions.py stage {{quote(proofs)}} {{quote(out)}}

b0-v1-rejections proofs out:
    python3 -IB b0_v1_substitutions.py check {{quote(proofs)}} {{quote(out)}}

# Isolated #605 installation only. Require a versioned source receipt for
# both B0 inputs and preserve the existing continuation refusals.
b0-v1-reports install reports:
    python3 -IB rust_search_readiness.py {{quote(install)}} --source-reports {{quote(reports)}}

b0-contract install out: (b0-stage install out)
    #!/usr/bin/env bash
    set -euo pipefail
    install=$(cd {{quote(install)}} && pwd -P)
    lean=$(cat "$install/checker/tools")
    cd {{quote(out)}}
    export LEAN_PATH="$(pwd -P):$install/checker/modules"
    while read -r leaf; do
        "$lean" -j1 -M16384 -DwarningAsError=true -o "$leaf.olean" "$leaf.lean" </dev/null
    done < modules.list

b3-install out:
    #!/usr/bin/env bash
    set -euo pipefail
    out={{quote(out)}}
    [[ "$out" = /* && "$out" != *:* ]]
    umask 077
    mkdir "$out"
    out=$(cd "$out" && pwd -P)
    install="$out/install"
    python3 -IB rust_search_stage.py "$install"
    cd ../../../spock
    unset VRAI_CAPTURE
    export CARGO_TARGET_DIR="$out/target"
    export VRAI_B3_SEAL
    VRAI_B3_SEAL=$(cat "$install/seal")
    [[ "$VRAI_B3_SEAL" =~ ^[0-9a-f]{64}$ ]]
    cargo +1.97 build --locked --profile gate -p spock_types --example surface_ast_dump --features experimental-certified-run
    cp "$CARGO_TARGET_DIR/gate/examples/surface_ast_dump" "$install/"
    cargo +1.97 build --locked --profile gate -p spock-cli --bin spock --features experimental-rust-evidence
    cp "$CARGO_TARGET_DIR/gate/spock" "$install/"
    { rustc +1.97 -Vv; sha256sum Cargo.lock; cat "$install/checker/sources.sha256" "$install/seal"; } > "$install/build.txt"

b3-integration out: b3-negative (b3-install out) (b3-check out)

# The engine tests save their actual observed packets for independent checking.
b3-check out:
    #!/usr/bin/env bash
    set -euo pipefail
    out=$(cd {{quote(out)}} && pwd -P)
    export VRAI_B3_INSTALL="$out/install" VRAI_B3_SCRATCH="$out/captures"
    export VRAI_B3_SEAL
    VRAI_B3_SEAL=$(cat "$VRAI_B3_INSTALL/seal")
    unset VRAI_CAPTURE
    mkdir -m 700 "$VRAI_B3_SCRATCH" "$out/reports"
    (cd ../../../spock && CARGO_TARGET_DIR="$out/target" cargo +1.97 test --locked --profile gate \
        -p spock-cli --bin spock --features experimental-rust-evidence certified_strict::search:: \
        -- --include-ignored --test-threads=1 --nocapture)
    python3 -IB rust_search_readiness.py "$VRAI_B3_INSTALL" "$VRAI_B3_SCRATCH"
    python3 -IB rust_search_readiness.py "$VRAI_B3_INSTALL" --reports "$out/reports"
    python3 -IB rust_search_order.py "$VRAI_B3_INSTALL"
    python3 -IB rust_search_receipts.py "$VRAI_B3_INSTALL" "$VRAI_B3_SCRATCH"

# Fresh transaction run and nonce. Bound actions must remain unsupported.
b3-tcommit-repeat out:
    #!/usr/bin/env bash
    set -euo pipefail
    out=$(cd {{quote(out)}} && pwd -P)
    unset VRAI_CAPTURE
    python3 -IB rust_search_readiness.py "$out/install" --repeat "$out/reports"

# Run the same harness for both releases. The reference is a separate checkout.
b3-perf before out:
    #!/usr/bin/env bash
    set -euo pipefail
    before={{quote(before)}}
    out={{quote(out)}}
    [[ "$before" = /* && "$out" = /* ]]
    unset VRAI_B3_SEAL VRAI_CAPTURE
    mkdir -m 700 "$out"
    mkdir "$out/capture"
    root=$(cd ../../../spock && pwd -P)
    for file in specs/lost_update.spock specs/kvstore.spock; do cmp "$before/spock/$file" "$root/$file"; done
    build() {
        (cd "$1" && CARGO_TARGET_DIR="$out/target-$2" cargo +1.97 build --release --locked \
            -p spock-cli --bin spock)
        cp "$out/target-$2/release/spock" "$out/$2"
    }
    build "$before/spock" base
    build "$root" head
    cd "$root"
    export CARGO_TARGET_DIR="$out/target-head"
    cargo +1.97 build --release --locked -p spock_types --example surface_ast_dump --features experimental-certified-run
    cp "$CARGO_TARGET_DIR/release/examples/surface_ast_dump" "$out/capture/"
    cargo +1.97 build --release --locked -p spock-cli --bin spock --features experimental-rust-evidence
    cp "$CARGO_TARGET_DIR/release/spock" "$out/capture/"
    { rustc +1.97 -Vv; sha256sum Cargo.lock; } > "$out/capture/build.txt"
    git -C "$before" rev-parse HEAD
    git rev-parse HEAD
    sha256sum "$out/base" "$out/head" "$out/capture/spock"
    cd - >/dev/null
    python3 -IB rust_search_perf.py "$out"

# #608. Compare ordinary and strict outcomes, including independently supplied B0 inputs.
b3-order install:
    python3 -IB rust_search_order.py {{quote(install)}}

# Local delivery lane. The guard owns each individual build and test.
b3-order-guarded out guards b0:
    #!/usr/bin/env bash
    set -euo pipefail
    out={{quote(out)}}
    guards={{quote(guards)}}
    b0={{quote(b0)}}
    export LC_ALL=C
    unset VRAI_B3_SEAL VRAI_CAPTURE
    export VRAI_B3_INSTALL="$out/install" VRAI_B3_SCRATCH="$out/captures"
    mkdir -m 700 "$out" "$out/install" "$out/captures"
    workspace=$(cd ../../../spock && pwd -P)
    guarded() {
        python3 -B "$guards/cargo_guard.py" "$workspace" -- "$1" --locked --profile gate \
            --target-dir "$out/target" "${@:2}"
    }
    guarded build -p spock_types --example surface_ast_dump --features experimental-certified-run
    cp "$out/target/gate/examples/surface_ast_dump" "$out/install/"
    guarded build -p spock-cli --bin spock --features experimental-rust-evidence
    cp "$out/target/gate/spock" "$out/install/"
    git rev-parse HEAD > "$out/install/build.txt"
    guarded test -p spock-cli --bin spock --features experimental-rust-evidence \
        certified_strict::search:: -- --include-ignored --test-threads=1 --nocapture
    python3 -IB rust_search_order.py "$out/install" --b0 "$b0"

# #608. Isolated cold install. The B0 fixtures and the parked read-back source
# are test inputs only. No checker can opt out of the order restriction.
b3-order-accept out guards b0 readback: b3-negative (b3-order-guarded out guards b0)
    #!/usr/bin/env bash
    set -euo pipefail
    umask 077
    export LC_ALL=C
    unset VRAI_B3_SEAL VRAI_CAPTURE VRAI_B3_INSTALL VRAI_B3_SCRATCH
    out={{quote(out)}}
    guards={{quote(guards)}}
    workspace=$(cd ../../../spock && pwd -P)
    guarded() {
        python3 -B "$guards/cargo_guard.py" "$workspace" -- "$1" --locked --profile gate \
            --target-dir "$out/target" "${@:2}"
    }
    check="$out/check"
    mkdir "$check" "$out/legacy"
    python3 -IB rust_capture_cases.py "$out/install" "$out/captures"
    python3 -IB rust_search_order.py "$out/install" --b0 {{quote(b0)}} \
        --read-back {{quote(readback)}} --observations "$check/orders.json"
    guarded build -p spock_types --example ast_dump --features experimental-certified-run
    guarded build -p spock-cli --bin spock --features experimental-certified-run
    cp "$out/target/gate/spock" "$out/target/gate/examples/ast_dump" "$out/install/build.txt" "$out/legacy/"
    guarded test -p spock-cli --bin spock --features experimental-certified-run \
        certified_strict -- --test-threads=1
    python3 -IB rust_order_legacy.py "$out/legacy" "$check"
    sealed="$out/sealed"
    python3 -IB - "$sealed" "$guards/lane_lean.py" <<'PY'
    from pathlib import Path
    import runpy, sys
    runpy.run_path("rust_search_stage.py")["install"](Path(sys.argv[1]), guard=Path(sys.argv[2]))
    PY
    checker="$sealed/checker"
    export VRAI_B3_SEAL
    VRAI_B3_SEAL=$(cat "$sealed/seal")
    [[ "$VRAI_B3_SEAL" =~ ^[0-9a-f]{64}$ ]]
    guarded build -p spock-cli --bin spock --features experimental-rust-evidence
    cp "$out/target/gate/spock" "$out/install/surface_ast_dump" "$sealed/"
    cat "$out/install/build.txt" "$checker/sources.sha256" "$sealed/seal" > "$sealed/build.txt"
    python3 -IB rust_search_order.py "$sealed" --read-back {{quote(readback)}}
    python3 -IB rust_search_readiness.py "$sealed"
    python3 -IB rust_search_readiness.py "$sealed" --damage
    cp RustSearchOrderControls.lean "$check/"
    cd "$check"
    run_lean() {
        python3 -B "$guards/lane_lean.py" --lean-path "$checker/modules" "$(cat "$checker/tools")" \
            -j1 -M16384 -DwarningAsError=true "$1"
    }
    run_lean RustSearchOrderControls.lean
    for model in one_proc two_procs; do
        mkdir "$model"
        (cd "$model"
         cp "$out/captures/$model/rust-run.json" "$checker/RustSearchReadiness.lean" .
         run_lean RustSearchReadiness.lean
         python3 -IB - "$checker/rust_search_check.py" <<'PY'
    from pathlib import Path
    import runpy, sys
    runpy.run_path(sys.argv[1])["imports"](Path.cwd(), "loaded.json")
    PY
         test "$(cat order)" = unsupported
         test ! -e claim.json
         cmp rust-run.json "$out/captures/$model/rust-run.json"
         echo "$model: Lean readiness withheld issuance")
    done

# #605. Each line identifies the trial, retained proof directory, installed
# profile and leaf for a guarded invocation. No claim can be issued here.
b0-v1-trials mode root out:
    python3 -IB b0_v1_trials.py {{quote(mode)}} {{quote(root)}} {{quote(out)}}

# Compare statement inventories exported by B0V1Review on both installed proofs.
b0-v1-review root:
    python3 -IB b0_v1_review.py {{quote(root)}}

b0-v1-compare root:
    python3 -IB b0_v1_compare.py {{quote(root)}}

# Read-only. The custodian supplies the frozen identities and original reports.
b0-v1-freeze root:
    python3 -IB b0_v1_freeze.py {{quote(root)}}

b0-v1-cohort root census digest reports:
    python3 -IB b0_v1_freeze.py {{quote(root)}} {{quote(census)}} {{quote(digest)}} {{quote(reports)}}
