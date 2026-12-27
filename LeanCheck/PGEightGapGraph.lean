import LeanCheck.PGEightHoles

/-!
# PGeight, Corollary `cor:gapgraph`: cliques and colourings of the recurring-gap graph

For a set `B` in an abelian group `G`, the recurring-gap graph has an edge between `a ≠ b`
when `b - a` is a recurring difference of `B`. We prove, for an arbitrary `B`:

* `isClique_of_translates`: a finite set with infinitely many translates inside `B` is a clique
  (the step in the proof of part (2));
* `Uk_of_clique_lt`: if every finite clique has fewer than `k` elements, then every `k`-element
  set has only finitely many translates in `B` (part (2), with `B` in place of `C(P)`);
* `mod_coloring_proper`, `clique_card_le`: in `ℤ`, if no recurring difference is divisible by
  `n ≥ 1`, colouring by the residue mod `n` is proper, so every finite clique has at most `n`
  elements (part (3), `ω ≤ χ ≤ n`);
* `testII_of_clique_bound`: if every finite clique of the gap graph of the holes of `E` has
  fewer than `k` elements, test (II) holds for `E`.

Part (1) is `testII_of_no_clique` in `PGEightHoles`. The passage from `C(P)` to the holes of
`E = (2ℤ ∪ T_P) \ {0}` (Corollary `cor:TPhalfgraph`) is not formalized here.
-/

set_option autoImplicit false

namespace PG
namespace EightHoles

variable {G : Type*} [AddCommGroup G]

/-- A clique of the recurring-gap graph of `B`. -/
def IsClique (B : Set G) (S : Finset G) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Recurring B (b - a)

theorem isClique_of_translates {B : Set G} {S : Finset G} (h : (translates B S).Infinite) :
    IsClique B S := by
  intro a ha b hb hab
  have := recurring_of_translates (B := B) (Ne.symm hab) h
    (fun y hy => hy b hb) (fun y hy => hy a ha)
  exact this

/-- Corollary `cor:gapgraph` (2), for an arbitrary set `B`. -/
theorem Uk_of_clique_lt {B : Set G} (k : ℕ) (h : ∀ S : Finset G, IsClique B S → S.card < k) :
    ∀ S : Finset G, S.card = k → (translates B S).Finite := by
  intro S hS
  by_contra hinf
  have := h S (isClique_of_translates hinf)
  omega

/-- Corollary `cor:gapgraph` with Proposition `prop:holesgeneral`: a bound on the cliques of the
gap graph of the holes gives test (II). -/
theorem testII_of_clique_bound {E : Set G} (k : ℕ)
    (h : ∀ S : Finset G, IsClique (holes E) S → S.card < k) : TestII E :=
  testII_of_Uk k (Uk_of_clique_lt k h)

/-- Corollary `cor:gapgraph` (3): the colouring by residues mod `n` is proper. -/
theorem mod_coloring_proper {B : Set ℤ} {n : ℕ} (h : ∀ δ, Recurring B δ → ¬ (n : ℤ) ∣ δ)
    {a b : ℤ} (hab : Recurring B (b - a)) : a % (n : ℤ) ≠ b % (n : ℤ) := by
  intro hmod
  exact h _ hab (Int.ModEq.dvd hmod)

/-- Corollary `cor:gapgraph` (3): `ω ≤ χ ≤ n`. -/
theorem clique_card_le {B : Set ℤ} {n : ℕ} (hn : 0 < n) (h : ∀ δ, Recurring B δ → ¬ (n : ℤ) ∣ δ)
    (S : Finset ℤ) (hS : IsClique B S) : S.card ≤ n := by
  by_contra hlt
  push_neg at hlt
  have hmaps : ∀ a ∈ S, (fun s : ℤ => (s % (n : ℤ)).toNat) a ∈ Finset.range n := by
    intro a _
    have h1 := Int.emod_nonneg a (show (n : ℤ) ≠ 0 by exact_mod_cast hn.ne')
    have h2 := Int.emod_lt_of_pos a (show (0 : ℤ) < n by exact_mod_cast hn)
    simp only [Finset.mem_range]
    omega
  obtain ⟨a, ha, b, hb, hab, hfab⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simpa using hlt) hmaps
  have h1 := Int.emod_nonneg a (show (n : ℤ) ≠ 0 by exact_mod_cast hn.ne')
  have h2 := Int.emod_nonneg b (show (n : ℤ) ≠ 0 by exact_mod_cast hn.ne')
  have hfab' : (a % (n : ℤ)).toNat = (b % (n : ℤ)).toNat := hfab
  exact mod_coloring_proper h (hS a ha b hb hab) (by omega)

/-- Corollary `cor:gapgraph`: if no recurring difference of the holes of `E ⊆ ℤ` is divisible by
`n ≥ 1`, test (II) holds for `E`. -/
theorem testII_of_mod {E : Set ℤ} {n : ℕ} (hn : 0 < n)
    (h : ∀ δ, Recurring (holes E) δ → ¬ (n : ℤ) ∣ δ) : TestII E :=
  testII_of_clique_bound (n + 1) (fun S hS => Nat.lt_succ_of_le (clique_card_le hn h S hS))

end EightHoles
end PG
