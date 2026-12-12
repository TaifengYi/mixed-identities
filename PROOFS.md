# Guide to the Lean proofs

Open [MixedIdentities.lean](MixedIdentities.lean) for the whole development. The passage from a regular word to a finite walk is common to the permutation and topological arguments. The formal proof selects a finite set of labels by iterating an ultrafilter. This supplies exactly the finite comparisons for which the paper uses Ramsey's theorem.

## Sections 1 to 4

The five results listed in the [README](README.md) have independent statements in [Challenge.lean](Challenge.lean) and proofs in [Solution.lean](Solution.lean). The table locates additional results by file and local name. The namespaces in these files are `MixedIdentities`, `MixedIdentities.Examples` and `BST`.

| Argument | File and declarations |
| --- | --- |
| Tuple types for the rationals, the symmetric group, edges and the partition into pairs | [Examples](Examples.lean) • `Rationals.same_orbit`, `sym_oligomorphic`, `sym_acl`, `Edge.oligomorphic`, `Edge.endpoint_algebraic`, `Edge.two_edges_span`, `Blocks.acl_eq` |
| Which of these actions have the geometry | [ExampleGeometry](ExampleGeometry.lean) • `sym_geometry`, `Rationals.geometry`, `Edge.no_geometry`, `Blocks.geometry` |
| Transposition identity, nontriviality in the free product and the motivating trajectory | [FreeExamples](FreeExamples.lean) • `transposition_mixed_identity`, `coprod_commutator_power_ne_one`, `repeated_letter_trajectory` |
| Lemma 3, including the order of the two distinguished vertices | [WalkOrder](WalkOrder.lean) • `walk_order` and [MixedIdentities](MixedIdentities.lean) • `oriented_walk_order` |
| Open boxes, pointwise topology, comeagre substitutions with infinitely many witnesses, and density in the closed case | [ExtrasTopology](ExtrasTopology.lean) • `HasPointwise.box`, `perm_polish`, `infinite_witnesses`, `dense_infinite_witnesses` |
| Lemma 5 | [Patterns](Patterns.lean) • `patterns` |
| Roelcke precompactness, nonprecompactness and the choice of a smaller neighbourhood | [ExtrasTopology](ExtrasTopology.lean) • `oligomorphic_roelcke`, `oligomorphic_not_precompact`, `shrinking_core`, `trivial_core`, `oligomorphic_escape` |
| Compact central factor and the explicit countable product of two-element groups | [ExtrasTopology](ExtrasTopology.lean) • `symmetric_compact_factor`, `polish_nontrivial_core_example` |
| Retractions, continuity and the two free product examples | [FreeExamples](FreeExamples.lean) • `singular_relations_iff_retraction`, `retraction_in_subspace_topology`, `transposition_obstructs_free_product`, `cyclic_free_product_example` |

## Section 5

The combined result is [`BST.PlaneSpace.symplectic_comparison`](SymplecticResults.lean). Its quantifier over actions allows kernels and sets of arbitrary cardinality. The group is the actual group on a countable direct sum of planes. The proofs also give results for abstract nondegenerate alternating forms over the two-element field.

| Argument | File and declarations |
| --- | --- |
| Geometric hypotheses | [MPGeometry](MPGeometry.lean) • `MPIndependent`, `HigherNeumann`, `MPGeometry`, `independent_iff`, `of_no_algebraicity`. Modularity is expressed by base monotonicity as in [Marimon and Pinsker, Fact 2.21](https://arxiv.org/abs/2606.24741v2). The quantified condition includes points in the closure of the empty set. |
| Simplification by removal of loops and identification of parallel points | [MPGeometry](MPGeometry.lean) • `simplify` constructs the [properties](MPSimple.lean) needed for the obstruction. |
| The space, transvections, finite tuple matching and generation | [PlaneSpace](PlaneSpace.lean), [Symplectic](Symplectic.lean) • `sp_match`, `sp_approx`, `sp_oligomorphic`, [SpUnion](SpUnion.lean) • `mem_finitary_iff`, `mem_finitary_iff_tail` |
| Simplicity | [SpSimple](SpSimple.lean) • `finitarySp_simple`, proved directly using quotients |
| Algebraic closure equals linear span, but the natural action fails higher Neumann | [MixedIdentities](MixedIdentities.lean) • `symplectic_acl`, `natural_obstruction`, `natural_failures` |
| Proposition 8, Step 1 | [Obstruction](Obstruction.lean) • `SimpleMP.avoid`, `TransvectionData.finite_witness`, `TransvectionData.chi_add` and [SymplecticResults](SymplecticResults.lean) • `no_odd_relation` |
| Proposition 8, Step 2 and conclusion | [Obstruction](Obstruction.lean) • `TransvectionData.obstruction` and [SymplecticResults](SymplecticResults.lean) • `finitary_no_geometry`, `finitary_algebraicity` |
| Proposition 9, quotient of the dual and the trivial restriction | [FullSp](FullSp.lean) • `SpQuot`, `finitary_trivial` and [DualInfinite](DualInfinite.lean) • `dual_quotient_uncountable` |
| Matching independent tuples and checking the criterion | [DualSurj](DualSurj.lean), [BackForth](BackForth.lean) • `sp_back_forth`, [DualAction](DualAction.lean) • `dual_match`, `dual_homogeneous`, `fullSpGeometry`, [MPLinear](MPLinear.lean) • `of_linear` |
| Density, discontinuity and descent | [ExtrasTopology](ExtrasTopology.lean) • `singular_of_dense`, [SpDensity](SpDensity.lean) • `sp_dense`, `sp_singular_of_full` and [MixedIdentities](MixedIdentities.lean) • `nonzero_discontinuous`, `full_oligomorphic`, `symplectic_descent` |

The code verifies the hypotheses of the cited geometric criterion. It does not assume a formal copy of Marimon and Pinsker's Theorem 3.8. The descent lemma takes the full group's singularity as a premise, and the unconditional instance supplies it using Theorem 1. Historical attribution, novelty and the final open question in Section 4 are outside Lean's scope.

## Reproducing the checks

Use `lake build MixedIdentities` followed by `lake env lean AuditAll.lean`. The audit uses `import all` to include internal helpers. It fails on an unlisted axiom or a missing proof module. The independent challenge is never imported by the proofs. For the separate comparison of the five main targets, see [VERIFICATION.md](VERIFICATION.md).
