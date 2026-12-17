# Comparing the Lean statements

The challenge states all 29 mapped declarations of `TwoZeta.Paper.Statements` relative to the shared definitions imported at `comparator/Challenge.lean` (`TwoZeta/Defs/Core.lean`). Each challenge theorem has an open proof; the solution in `lean/` supplies the proofs. The comparison permits only Lean's three standard foundations (`propext`, `Classical.choice`, `Quot.sound`). Four unformalized motivic, analytic, and arithmetic-Borel rows (marked `not formalized` in `lean/CLAIM_MAP.tsv`) are omitted from the comparator roster.

To run the comparison on Linux with Git, elan, and bubblewrap, start at the root of the checked-out repository.

```sh
set -eu
comparison_dir=$(mktemp -d)
git archive HEAD:lean | tar -xf - -C "$comparison_dir"
cp -R comparator/Challenge.lean comparator/comparator.json comparator/lakefile.toml "$comparison_dir/"
cd "$comparison_dir"
lake exe cache get
lake --no-cache comparator --config=comparator.json
lake --no-cache comparator --config=comparator.json --paranoid
```

To run with a standalone external `nanoda` binary (such as `nanoda 0.4.32`) instead of the bundled binary, add an `"external_kernels": { "nanoda": ["<path-to-nanoda-binary>"] }` field to `comparator.json` with `enable_nanoda` omitted or `false`.

Lake compares the declarations and checks the solution. A successful run ends with `Your solution is okay!`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
