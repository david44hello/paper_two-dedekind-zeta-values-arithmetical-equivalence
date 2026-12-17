# TwoZeta — Lean 4 Formalization

Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization of the algebraic, representation-theoretic, polynomial-ideal, transcendence-degree, linear-disjointness, finite-group-character, cyclic-subgroup-rank, normal-closure-tower, and worked-example core of *Two Dedekind Zeta Values Recognize Arithmetical Equivalence of Number Fields* (`v1.07`).

See [WHAT_TO_READ.md](WHAT_TO_READ.md) for the exact scope, explicit external/upstream hypotheses, unformalized analytic/motivic layers, route differences, and verification summary; see [CLAIM_MAP.tsv](CLAIM_MAP.tsv), [AUDIT.md](AUDIT.md), and [AUDIT_NOTES.md](AUDIT_NOTES.md) for the declaration-by-declaration map and kernel foundation reports.

## Building and auditing

```sh
./scripts/check.sh
./scripts/kernel_replay.sh
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
