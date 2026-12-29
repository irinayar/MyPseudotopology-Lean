# PVGjournal — Lean supplement

**Countability and Joint Continuity of Addition in the Bohr Compactification**

This supplement checks parts of the proof. Numbering follows version 6.
It does not certify the full paper.

## Reproduce

From the repository root, use the pinned Lean and Mathlib versions.
With the dependencies installed, run:

```sh
lake build LeanCheck.PVGIndependence LeanCheck.PVGJournal
lake env lean PVGjournal_supplement/CheckIndependence.lean
lake env lean LeanCheck/PVGJournal.lean
```

The axiom reports for the checked declarations list only `propext`,
`Classical.choice`, and `Quot.sound`.

## Correspondence

* [PVGIndependence.lean](../LeanCheck/PVGIndependence.lean) —
  `PVG.Q95.independence` is the independence result from the original
  PVG paper, Theorem 10.5. It supplies the nonzero-coefficient case
  of Lemma 4.1 after reindexing the sequence from zero. The remaining
  case follows from injectivity of the real-line embedding.
* [PVGJournal.lean](../LeanCheck/PVGJournal.lean) — the namespace
  `PVGJournal` treats the abstract obstruction in Theorem 1.1.
  The labels are elements of an uncountable independent family.
  The indices are pairs of sequence positions. A tag encodes a finite
  binary prefix, and the labelled points are scaled differences.
  `near_of_colours` gives a collision in a finite colouring.
  `short_of_prefix` bounds the matching indices of two distinct labels.
  `accumulates` proves accumulation at the origin, and `finiteTrace`
  turns finite label bounds into finite traces.
  `fromPieceBounds` proves discontinuity of addition and failure of
  the compact closed-set test on the square under explicit hypotheses.

## Scope

The supplement does not instantiate all the hypotheses in the Bohr
compactification. In particular, obtaining neighbourhood hits from compact
covers, proving the coefficient bounds for the actual pieces and compact
sets, and assembling the concrete obstruction remain paper arguments.
The countable direction, the closed-subgroup assertion and the joint
colour classification are outside this supplement.
