# Local verification of the mixed identities formalization

**12 December 2026** · Lean 4.36.0 · Mathlib v4.36.0 at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

The build and both axiom audits passed. Comparator accepted the two local exports with all six checkers enabled. **The local comparison ran without the nested sandbox.** This is a local check of the supplied exports. It gives no certification of the export environment. An official Palomar run remains outstanding.

## Full development

The full build completed with Lean 4.36.0. [AuditAll.lean](AuditAll.lean) checks the declarations loaded from all proof modules, including their internal helpers. Only [Challenge.lean](Challenge.lean) contains placeholders, one per comparison statement. It is built separately from the proofs.

```text
Checked 625 declarations including 468 theorems in 32 modules.
All dependencies permitted by [propext, Classical.choice, Quot.sound].
'BST.PlaneSpace.symplectic_comparison' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.natural_failures' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.full_geometry' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.finitary_algebraicity' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.sp_singular_of_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.nonzero_discontinuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.symplectic_acl' depends on axioms: [propext, Classical.choice, Quot.sound]
'BST.symplectic_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Scope of the comparison

- The comparison covers the original five targets in [Solution.lean](Solution.lean). The supplementary results are checked by the full Lean build and axiom audit. See [PROOFS.md](PROOFS.md) for the correspondence with the paper.
- The axiom audit of each of the five targets appears below.
- Palomar's local metadata parser, v0.4 schema, source checks, comparator configuration parser and toolchain check passed. The nine dependency checkouts matched the pinned revisions. Mathlib and the project select the same Lean toolchain.
- Bubblewrap could not set up the nested sandbox on this host. The two modules were exported separately with Lean 4.36.0's `leanexport` and compared with the supplied `comparator.json`, both export arguments, `--paranoid` and `--inadvisably-no-sandbox`. Use the normal sandboxed command in the README for a new run on a compatible host.
- In an additional replay, the con-ron binary selected by Palomar's checker manifest for Lean 4.36.0 (release v4.37.0-rc2) passed its SHA-256 check and accepted the solution export with `--verified`. The project toolchain remains Lean 4.36.0.
- These checks concern the formal statements. Interpretation, priority, references and the prose proof require mathematical review.

## Axiom audit

```text
'MixedIdentities.all_mixed_identities_singular' depends on axioms: [propext, Classical.choice, Quot.sound]
'MixedIdentities.pointwise_avoidance' depends on axioms: [propext, Classical.choice, Quot.sound]
'MixedIdentities.uniform_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
'MixedIdentities.image_not_left_precompact' depends on axioms: [propext, Classical.choice, Quot.sound]
'MixedIdentities.relative_free_subgroups' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Comparator output

The first lines give file sizes and SHA-256 digests of the two exports used in this run. The exports are reproducible build products and are omitted from the source archive.

```text
33206666 ../Challenge.ndjson
64199104 ../Solution.ndjson
97405770 total
183e42419265746714c19b123c6c85c2c5539d292477f00dacdba81a0526942c  ../Challenge.ndjson
c84f2564ee3924fc7ccda780cb129c6d6dfe6e19a74574767e0e07b9acd8d05d  ../Solution.ndjson
WARNING: Sandbox disabled, this run is not trustworthy.
Running Lean paranoid kernel on solution
Lean paranoid kernel accepts the solution
Running lean4lean kernel on solution
checked 14228 declarations
lean4lean kernel accepts the solution
Running nanoda kernel on solution
nanoda kernel accepts the solution
Running con-leche kernel on solution
con-leche: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-leche: accepted 14227 declarations (--verified)
con-leche kernel accepts the solution
Running con-ron kernel on solution
con-ron: 1 inductive blocks modelled in-process: Lean.Syntax (30 generated records, checked by the fold as declarations and not counted as records of the file)
con-ron: accepted 14227 declarations (--verified)
con-ron kernel accepts the solution
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```

## Additional con-ron replay

```text
con-ron: accepted 14231 declarations (--verified)
```
