# Supplement: pseudotopological vector groups on the real line, IV

Lean 4 proofs for the article that continues Part III. All declarations are in the namespace
`PVGFive.Finest`. The module is `LeanCheck/PVGFiveFinest.lean`; the axiom report is
`LeanCheck/PVGFiveFinestAxioms.lean`.

## The objects

- `s : Nat -> Real`: the sequence; `S = {0} u {+-s n}` is `Sset s`.
- `alpha : Nat -> Real`: an enumeration of a countable additive subgroup `A`.
- `Coh s alpha` (from `PVGFourDuality`): the union of the compact sets
  `e([-m,m]) + m (D_{alpha 0} K_S + ... + D_{alpha (m-1)} K_S)` with the coherent topology.
- `eC s alpha x`: the point `e x` of this group; `gamma_A` is the topology that `x -> eC x` induces on
  the line.

## Statements

| Declaration | Content |
|---|---|
| `coarser_than_gammaA` | every group topology between the Bohr and the Euclidean topology for which all sets `alpha i * S` are totally bounded is coarser than `gamma_A` |
| `gammaA_admissible` | `gamma_A` is itself such a topology, and `Coh s alpha` is a topological group |

The independence of the limits along different free ultrafilters is used in the form
`PVG.Q95.independence_finset` (module `PVGIndependence`).

## Axioms

```
'PVGFive.Finest.coarser_than_gammaA' depends on axioms: [propext, Classical.choice, Quot.sound]
'PVGFive.Finest.gammaA_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article
requires mathematical review.
