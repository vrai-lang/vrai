import RustSearchProbes

-- Force kernel reduction on a non-sorted index with a repeated key.
example : F0029.RustSearch.ordered [.int 1, .int 0, .int 1] =
    [.int 0, .int 1, .int 1] := by decide +kernel

run_cmd F0029.RustSearch.Controls.run
