#!/usr/bin/env bash
set -euo pipefail
frontend=formal/experimental/f0/frontend
archive="$F0/$PRODUCT.tar"
digest() { sha256sum "$archive" | cut -d' ' -f1; }

if [[ -n $MATCH ]]; then
    # Bind the complete archive (names, modes, bytes) to the returned key before extraction.
    if [[ ! -f $archive || -L $archive || $MATCH != "$PREFIX$(digest)" ]]; then
        echo "Invalid f0 $PRODUCT cache entry" >&2
        exit 1
    fi
    echo "Verified f0 $PRODUCT hit $MATCH"
    tar -C "$F0" -xf "$archive"
    exit 0
fi

echo "Building f0 $PRODUCT on miss"
case "$PRODUCT" in
    dump)
        (cd spock
         rustup toolchain install 1.100.1 --profile minimal
         cmp crates/spock_types/examples/{ast_dump,surface_ast_dump}.rs
         cargo +1.100.1 build -q --locked --release -p spock_types --example surface_ast_dump)
        cp spock/target/release/examples/surface_ast_dump "$F0/"
        files=(surface_ast_dump) ;;
    spock)
        (cd spock && rustup toolchain install)
        (cd "$frontend/cli" && just build)
        cp spock/target/gate/spock "$F0/"
        files=(spock) ;;
    engines)
        # The engines of frontend/v11/controls. Their --version may name an older commit with the same spock tree.
        rustup toolchain install 1.97 --profile minimal
        mkdir "$F0/engines"
        for lane in generic:upstream imports:narrow; do
            just -f "$frontend/v11/controls/${lane%:*}/justfile" engine "$F0/engines-target"
            cp "$F0/engines-target/gate/spock" "$F0/engines/spock-${lane#*:}"
        done
        files=(engines) ;;
    proofs)
        (cd "$frontend/v11_sym"
         just build "$F0/build" "$LEAN"
         just native "$F0/build" "$F0/native" "$LEAN")
        cp "$F0/native/symhint" "$F0/"
        files=(build/lib build/src symhint) ;;
    baseline)
        (cd "$frontend/ledger" && PATH="$F0/cap:$PATH" just hosted-library "$F0/home")
        files=(home/.cache) ;;
    rank)
        (cd "$frontend/v11_rank"
         just build "$F0/build" "$LEAN"
         just native-safety "$F0/build" "$F0/native" "$LEAN"
         just native "$F0/build" "$F0/native" "$LEAN")
        files=(build/lib build/src native/symhint native/rankhint) ;;
    *) exit 1 ;;
esac
tar -C "$F0" -cf "$archive" "${files[@]}"
echo "save=$PREFIX$(digest)" >> "$GITHUB_OUTPUT"
