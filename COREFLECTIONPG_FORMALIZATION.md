# CoreflectionPG: Lean formalization of the additions

Checked with Lean 4.35.0 and Mathlib. No `sorry`; the declarations listed in `PGCorefOneAxioms` depend only on
`propext`, `Classical.choice` and `Quot.sound`. A Lean proof verifies its formal statement under its
hypotheses; the correspondence with the article requires mathematical review. The other modules for this article
are `PGTwoGeneration`, `PGFourCoref`, `PGFourCoreflection`, `PGFourAllGroups`, `PGFourDirected`, `PGFourSmall`,
`PGFourSubgroupIdeal`, `PGFourBohrSub`, `PGFourSection` and `PGFourMinimax` (see `PGFOUR_FORMALIZATION.md`).

## `PGCorefOne` (10 December 2026)

| Article | Declaration | What is formalized |
|---|---|---|
| Proposition `prop:pair` | `PG.CorefOne.pair` (with `kmem_pair_iff`; uses `PG.isPGConv_xi` and `PG.xi_hausdorff` of `PGXi`, `PG.kmem_iff` of `PGTwoCoreflection`) | For a Hausdorff group topology `β` and an admissible ideal `I`: the convergence `xi I` is a pseudotopological group convergence with unique limits, and a group topology `σ` belongs to `𝒦` (all `σ`-convergent filters converge) exactly when `σ` is finer than `β` and some `σ`-neighbourhood of `0` belongs to `I`. |
| Corollary `cor:rational` | `PG.CorefOne.rat_ideal_eq` (with `mem_zmultiples_inv_factorial`) | The ideal of the subsets of `ℚ` contained in a cyclic subgroup is the family of the sets contained in some `(1/n!) ℤ`; so it is countably generated, by subgroups. |
| Theorem `thm:section` | `PG.CorefOne.section_theorem` (with `indepSeq_of_iSupIndep`; uses `PG.Section4.no_coreflection_of_quotient` and `PG.CorefFour.nocoref_generated`) | With the hypothesis as stated in the article: a subgroup `Z` of `G` such that `G / Z` contains a direct sum of infinitely many nonzero subgroups (`iSupIndep`, any infinite index type). Then some free ultrafilter `u` on `G` has a PG with unique limits and no coreflection into the topological groups. |
