# Kernel axiom audit

Lean reported dependencies for 29 distinct declarations in 29 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 4.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `TwoZeta.Statements.cor_1_3_1_linear_indep` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.cor_1_3_2_galois_and_normal_closure_towers` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.cor_1_3_2_group_core` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.ex_5_1_totally_real` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.ex_5_2_s3_cubic` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.ex_5_3_perlis_gl3_f2` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.ex_5_4_trivial_rep_in_Iq` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.lem_2_1_conj_equiv_and_proj` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.lem_3_1_frob_reciprocity_ge_two` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.lem_3_1_frob_reciprocity_weight_one` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.lem_3_1_joint_genericity` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.lem_4_1_artin_binomial_ideal` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.lem_4_1_character_lagrange_indep` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.lem_4_1_monomial_binomial_ideal_and_trdeg` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.parity_covering` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.prop_1_4_a4_group_and_cubic_core` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.prop_1_4_a4_two_val_relation` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.prop_2_3_joint_eigenspace_indep` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.thm_1_1_1_multi_weight_ideal_trdeg_disjoint` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.thm_1_1_2a_exact_ideal_and_trdeg` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.thm_1_1_2b_two_field_recognition` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.thm_1_1_2c_single_parity_blind_spots` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.thm_1_1_3_all_weight_indep` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.thm_1_1_4_permChar_cyclic_rank` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.thm_1_1_4_two_val_cyclic_classes` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.thm_1_1_4_zeta_galois_orbits` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.thm_1_2_1_generic_block_det_indep` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.thm_1_2_2_block_det_invariants` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `TwoZeta.Statements.wedderburn_mult_eq_eigenspace_dim` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
