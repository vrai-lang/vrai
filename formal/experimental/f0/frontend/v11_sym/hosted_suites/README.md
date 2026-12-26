# Expected hosted suites

Add a text file ending in `.txt` with one suite name per line. For example,
a pair of proofs and controls could go in `example.txt` as

```text
example
example_controls
```

`just hosted-test` requires each name exactly once in the plan for `all suites`.
This tests the hosted plan. Only the hosted workflow and its planner can
authorize and schedule a new suite.
