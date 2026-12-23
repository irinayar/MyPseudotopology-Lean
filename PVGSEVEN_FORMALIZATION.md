# PVGseven: Lean formalization

Checked with Lean 4.35.0 and Mathlib. No `sorry`; both declarations in `PVGSevenCore` depend only on
`propext`, `Classical.choice` and `Quot.sound` (the third also used by `pvgSeven_k5_cut_le_six`, which
needs only `propext`). A Lean proof verifies its formal statement under its hypotheses; the
correspondence with the article requires mathematical review.

## `PVGSevenCore` (23 December 2026)

Imports Mathlib only.

| Article | Declaration | What is formalized |
|---|---|---|
| Proposition 3.39/3.40 (`prop:oddcyclethreshold`, `prop:unequalcyclerates`), necessity direction | `pvgSeven_cycleChange_card_even` | For any `m : ℕ` with `NeZero m` and any cyclic labeling `l : ZMod m → Bool`, the number of indices `i` with `l i ≠ l (i+1)` is even. This is the combinatorial fact used throughout Section 3's odd-cycle frequency thread (the "achievable change-vectors are exactly the even-weight vectors" step). The achievability converse — every even-weight pattern arises from some `l` — is **not** formalized. |
| Proposition 3.42 (`prop:biasedcompletegraph`), Remark 3.41 (`rem:k5obstruction`), Proposition 3.50 (`prop:supportlowerbound`) | `pvgSeven_max_cut_le` | For `j ≤ n` naturals, `4·j·(n-j) ≤ n²` — the squeeze/second-moment bound used throughout the complete-graph/boundary-schedule thread. |
| Remark 3.41 (`rem:k5obstruction`), specialized instance | `pvgSeven_k5_cut_le_six` | At `n = 5`: for `j ≤ 5`, `j·(5-j) ≤ 6`, the pointwise bound whose contradiction with the required expected value `20/3` drives the K5 obstruction. |

## Scope note

This module formalizes the two elementary combinatorial cores of PVGseven.tex's Section 3
("A trichotomy for the colour-closure operator" and its odd-cycle/complete-graph/boundary-schedule
extensions, Propositions 3.21 through 3.56). It does **not** formalize: the limiting-frequency
realizability machinery (Propositions 3.32–3.38), the Fréchet/parity-polytope feasibility
characterizations in full generality (Propositions 3.40, 3.42–3.45), the Hadamard-matrix and
quadratic-residue schedule constructions (Propositions 3.48–3.49, 3.52), the Steiner-triple-system
necessity/sufficiency argument (Proposition 3.53), or the exposed-vertex/polytope-extremality results
(Proposition 3.56). These remain unformalized; the article's own proofs (independently verified by
repeated from-scratch re-derivation across several review cycles this session) stand on their own.
