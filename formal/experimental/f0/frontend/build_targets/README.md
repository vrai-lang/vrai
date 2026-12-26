# Additional build targets

Add one TOML file per feature. Each key names a directory whose `just build`
should compile the listed Lean modules and their imports. For example, a
new statement and its certificate could use `example.toml` with

```toml
v11 = ["ExampleStatementV11"]
v11_cert = ["ExampleFast"]
```

The builds are `v11`, `v11_cert`, `v11_load`, `v11_rank` and `v11_sym`.
Use modules available to that builder. This adds goals only, leaving source
search paths, the shared cache inventory and the CLI's sealed library alone.
Within a build each goal must occur once, including the original list.
The partial builds under `v11/controls` still take only their own goals.
