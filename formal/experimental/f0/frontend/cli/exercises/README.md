# CLI exercise groups

Add one Python file per group. The file name without `.py` is the name for
`just exercise-some` and `just hosted`. Define a synchronous function of
that name taking the shared `Exercise` instance. For example, in `sample.py`,

```python
def sample(exercise):
    assert exercise.lib.is_dir()
```

Keep imports and definitions free of side effects. The hosted planner also loads
the file. `just exercise` runs these groups in filename order of submission,
alongside the existing parallel groups. Leave the library, review index and
budgets intact for other groups. The serial groups still run last.
