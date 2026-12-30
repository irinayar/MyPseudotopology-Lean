# Lean supplement for CoreflectionPGone v6

The filename and namespace retain v5 because the checked proofs are unchanged in v6. Theorem 4.1 and Example 4.2 have the same numbering in both versions.

## Lean supplement

Use Lean 4.35.0, with the Mathlib version fixed by the Lake manifest of [MyPseudotopology-Lean](https://github.com/irinayar/MyPseudotopology-Lean/tree/94d6205dc78327878a41839dd9467cab97c5e94a). In a fresh checkout of that revision, place CoreflectionPGone_v5.lean at the repository root. From there run

```sh
lake exe cache get
lake build LeanCheck.PGFourSubgroupIdeal
lake env lean CoreflectionPGone_v5.lean
```

The local check used the pinned source and existing Mathlib, PGNullFilters and PGXi object files. The four PGFour dependencies were compiled from source in a separate build directory. The output of the final Lean invocation is in Lean_axioms.txt. The check covers the new results. It does not recheck the entire older archive. No new Lean axioms are introduced.

- PG.V5.dichotomy proves Theorem 4.1 (i) iff (ii). HasLeast uses PG.NoCoreAll.InK. Mathlib orders finer topologies first. Represented explicitly quantifies over every filter and every point, including the requirement that the filter be proper. The proof does not need the Hausdorff hypothesis. The earlier PG.SubIdeal.coarsest_iff gives (i) iff (iii).
- PG.V5.Weight.group_base and hausdorff identify the group and separation properties of the topology induced by the product on finitely supported binary sequences.
- PG.V5.Weight.admissible proves all ideal conditions, including properness. The sets of weight at most r are the defining countable cover.
- PG.V5.Weight.converges proves convergence of the basis sequence to zero. PG.V5.Weight.many proves by induction that every neighbourhood for a nondiscrete finer group topology contains vectors of arbitrarily large weight. At each induction step shrink the neighbourhood and choose a nonzero vector avoiding a prescribed finite support.
- PG.V5.Weight.only_discrete and counterexample prove the discrete topology is the unique compatible topology and the convergence is not represented by any group topology. Together these prove the separation in Example 4.2.

The manuscript cites the earlier archive for the other mathematical results. A formal statement can differ in presentation from a written proof. In particular, the written counterexample chooses all disjoint supports in one neighbourhood and Lean uses induction with shrinking neighbourhoods.

