/-!
# PVG V: the closed form for the `n = 3` exception family, at `|t| ≤ 10,000,000`

In the census of the `(1,3)` case (one limit of `2^n`, three of `3^m`) up to `|t| ≤ 10,000,000`,
every survivor with `n = 3` (so `t = 8 - S` for `S = 3^a + 3^b + 3^c`) found so far turns out to
have `3^11 ∣ S`. This module checks, by direct finite enumeration, that the converse also holds
in this range: among all triples `a ≤ b ≤ c < 21` (large enough to cover every exponent that
occurs below `10,000,000`), the ones with `3^11 ∣ S a b c` and `|8 - S a b c| ≤ 10,000,000` are
*exactly* the eighteen triples found by the census, in the same order, giving exactly the same
eighteen integers `t` quoted in the article (paragraph "A closed form that matches all eighteen
`n = 3` exceptions exactly").

This is the finite half of the claim: it is a closed-form statement about `v_3(S)`, checked here
by `decide +kernel` rather than by replaying the Python enumeration. It does **not** formalize
the other half, that `g` and `g'` genuinely exclude or admit `t` the way the article's direct
tests show (those moduli, and the resulting pair-sum sets, are far too large for this method --
see the remark on the branch `w ≥ 24` in the article for why), nor does it formalize that no
`n = 3` representation outside this closed form occurs; both remain open as stated in the article.
This file uses only core Lean 4 (`Nat`, `Int`, `List`, `decide`), no Mathlib import.
Axioms: `propext` only (checked by `#print axioms`); neither `Classical.choice` nor
`Quot.sound` is needed, since both theorems are pure decidable computations.
-/

namespace PVGSix
namespace ClosedForm

/-- All triples `(a, b, c)` with `a, b, c < 21`, in `a`-then-`b`-then-`c` order. -/
def allTriples : List (Nat × Nat × Nat) :=
  (List.range 21).flatMap (fun a => (List.range 21).flatMap (fun b => (List.range 21).map (fun c => (a, b, c))))

/-- `S (a,b,c) = 3^a + 3^b + 3^c`. -/
def S (p : Nat × Nat × Nat) : Nat := 3 ^ p.1 + 3 ^ p.2.1 + 3 ^ p.2.2

/-- `t (a,b,c) = 8 - S (a,b,c)`, as an integer. -/
def t (p : Nat × Nat × Nat) : Int := 8 - (S p : Int)

/-- Ascending order, `3^11 ∣ S`, and `|t| ≤ 10,000,000`. -/
def passes (p : Nat × Nat × Nat) : Bool :=
  decide (p.1 ≤ p.2.1) && decide (p.2.1 ≤ p.2.2) && decide (3 ^ 11 ∣ S p) && decide ((t p).natAbs ≤ 10000000)

/-- The eighteen triples the census found, in the order the enumeration above produces them. -/
def knownTriples : List (Nat × Nat × Nat) :=
  [(10,10,10), (11,11,11), (11,11,12), (11,11,13), (11,11,14), (11,12,12), (11,12,13), (11,12,14),
   (11,13,13), (11,13,14), (11,14,14), (12,12,12), (12,12,13), (12,12,14), (12,13,13), (12,13,14),
   (13,13,13), (13,13,14)]

/-- The corresponding eighteen values of `t`, as quoted in the article. -/
def knownT : List Int :=
  [-177139, -531433, -885727, -1948609, -5137255, -1240021, -2302903, -5491549, -3365785,
   -6554431, -9743077, -1594315, -2657197, -5845843, -3720079, -6908725, -4782961, -7971607]

set_option maxRecDepth 1000000 in
/-- The closed-form enumeration (bounded by exponent `< 21`) gives exactly the eighteen known
triples, in exactly this order: no extra triple, none missing. -/
theorem closed_form_triples_eq_known :
    allTriples.filter passes = knownTriples := by decide

set_option maxRecDepth 1000000 in
/-- The resulting values of `t` are exactly the eighteen quoted in the article. -/
theorem closed_form_t_eq_known :
    (allTriples.filter passes).map t = knownT := by decide

end ClosedForm
end PVGSix
