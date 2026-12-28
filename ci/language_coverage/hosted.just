# Called by language-coverage.yml after checkout.
select:
    cd ../.. && python3 -B ci/language_coverage/hosted.py select

# Both verified cache products use the repository toolchain. Build the second
# dumper with the exact lowering flags of the source checker.
run:
    cd ../../spock && rustup toolchain install
    cd ../../spock && cargo build --locked --profile gate -p spock_types --example surface_ast_dump --features experimental-source-certificate,experimental-ghost-carriers,experimental-generic-functions,experimental-struct-lets
    cd ../.. && python3 -B ci/language_coverage/hosted.py run

# Replay the mutation controls against an already collected raw.json.
controls:
    cd ../.. && python3 -B ci/language_coverage/test_candidates.py
