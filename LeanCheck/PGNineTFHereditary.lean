import Mathlib
import LeanCheck.PGNineTFInvariance

/-!
# PGnine, Proposition `prop:tfdensity` (1): piecewise syndetic sets are hereditarily not
# translation-finite

`recurrent_thick`: in a set containing arbitrarily long intervals every finite set is recurrent.
`hered_piecewise_syndetic`: if finitely many translates of `B` together contain arbitrarily long
intervals, then every infinite `X ⊆ ℤ` contains an infinite `X'` every finite subset of which is
recurrent in `B`. The proof extends the recurrence sets to an ultrafilter and colours `X` by the
translate that carries each point.
-/

namespace PG
namespace NineTFHereditary
open PG.NineTFValues PG.NineTFInvariance

theorem recurrent_thick (T : Set ℤ) (h : ∀ n : ℕ, ∃ a : ℤ, ∀ i : ℕ, i ≤ n → a + i ∈ T)
    (G : Finset ℤ) : {t : ℤ | ∀ x ∈ G, x + t ∈ T}.Infinite := by
  intro hfin
  set M : ℤ := ∑ x ∈ G, |x| with hM
  have hGb : ∀ x ∈ G, -M ≤ x ∧ x ≤ M := by
    intro x hx
    have hxM : |x| ≤ M := Finset.single_le_sum (f := fun x => |x|) (fun _ _ => abs_nonneg _) hx
    exact abs_le.1 hxM
  set K : ℤ := ∑ t ∈ hfin.toFinset, |t| with hK
  have hKb : ∀ t, (∀ x ∈ G, x + t ∈ T) → |t| ≤ K := fun t ht =>
    Finset.single_le_sum (f := fun t => |t|) (fun _ _ => abs_nonneg _) (hfin.mem_toFinset.2 ht)
  have hK0 : 0 ≤ K := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  obtain ⟨a, ha⟩ := h ((2 * K).toNat + (2 * M).toNat + 2)
  have hmem : ∀ s : ℤ, 0 ≤ s → s ≤ (2 * K).toNat + 2 → ∀ x ∈ G, x + (a + M + s) ∈ T := by
    intro s hs0 hs1 x hx
    obtain ⟨h0, h1⟩ := hGb x hx
    have hi := ha (x + M + s).toNat (by omega)
    have : (((x + M + s).toNat : ℕ) : ℤ) = x + M + s := Int.toNat_of_nonneg (by omega)
    rw [this] at hi
    have e : x + (a + M + s) = a + (x + M + s) := by ring
    rw [e]; exact hi
  by_cases hneg : a + M < -K
  · have := hKb (a + M + 0) (hmem 0 le_rfl (by omega))
    have := neg_le_abs (a + M + 0)
    omega
  · have := hKb (a + M + (2 * K + 2)) (hmem _ (by omega) (by omega))
    have := le_abs_self (a + M + (2 * K + 2))
    omega

theorem hered_piecewise_syndetic (B : Set ℤ) (F : Finset ℤ)
    (h : ∀ n : ℕ, ∃ a : ℤ, ∀ i : ℕ, i ≤ n → ∃ f ∈ F, a + i - f ∈ B)
    (X : Set ℤ) (hX : X.Infinite) :
    ∃ X' ⊆ X, X'.Infinite ∧ ∀ G : Finset ℤ, ↑G ⊆ X' → {t : ℤ | ∀ x ∈ G, x + t ∈ B}.Infinite := by
  set T : Set ℤ := {z | ∃ f ∈ F, z - f ∈ B} with hT
  have hthick : ∀ n : ℕ, ∃ a : ℤ, ∀ i : ℕ, i ≤ n → a + i ∈ T := fun n => by
    obtain ⟨a, ha⟩ := h n
    exact ⟨a, fun i hi => ha i hi⟩
  have : Nonempty (Finset ℤ × ℕ) := ⟨(∅, 0)⟩
  let g : (Finset ℤ × ℕ) → Set ℤ := fun p =>
    {t | ∀ x ∈ p.1, x + t ∈ T} ∩ {t | (p.2 : ℤ) < |t|}
  let fl : Filter ℤ := ⨅ p, Filter.principal (g p)
  have hne : fl.NeBot := by
    apply Filter.iInf_neBot_of_directed'
    · intro p q
      refine ⟨(p.1 ∪ q.1, max p.2 q.2), ?_, ?_⟩
      · refine Filter.principal_mono.2 ?_
        rintro t ⟨h1, h2⟩
        refine ⟨fun x hx => h1 x (Finset.mem_union_left _ hx), ?_⟩
        have : (p.2 : ℤ) ≤ (max p.2 q.2 : ℕ) := by exact_mod_cast le_max_left _ _
        show (p.2 : ℤ) < |t|
        exact lt_of_le_of_lt this h2
      · refine Filter.principal_mono.2 ?_
        rintro t ⟨h1, h2⟩
        refine ⟨fun x hx => h1 x (Finset.mem_union_right _ hx), ?_⟩
        have : (q.2 : ℤ) ≤ (max p.2 q.2 : ℕ) := by exact_mod_cast le_max_right _ _
        show (q.2 : ℤ) < |t|
        exact lt_of_le_of_lt this h2
    · intro p
      rw [Filter.principal_neBot_iff]
      have hfin : {t : ℤ | |t| ≤ (p.2 : ℤ)}.Finite := by
        refine (Set.finite_Icc (-(p.2 : ℤ)) p.2).subset ?_
        intro t ht
        exact abs_le.1 ht
      obtain ⟨t, ht1, ht2⟩ := ((recurrent_thick T hthick p.1).sdiff hfin).nonempty
      exact ⟨t, ht1, show (p.2 : ℤ) < |t| from not_le.1 ht2⟩
  let u : Ultrafilter ℤ := Ultrafilter.of fl
  have hu : ∀ p, g p ∈ u := fun p =>
    Ultrafilter.of_le fl (Filter.mem_iInf_of_mem p (Filter.mem_principal_self _))
  have hinf : ∀ s ∈ u, s.Infinite := by
    intro s hs hfin
    let N : ℕ := hfin.toFinset.sup (fun t => t.natAbs)
    have h0 : g (∅, N) ∈ u := hu _
    obtain ⟨t, hts, -, htN⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hs h0)
    have hle : t.natAbs ≤ N := Finset.le_sup (f := fun t => t.natAbs) (hfin.mem_toFinset.2 hts)
    have htN' : (N : ℤ) < |t| := htN
    rw [Int.abs_eq_natAbs] at htN'
    omega
  -- every point of `X` is carried by one translate
  have hcol : ∀ x : ℤ, ∃ f ∈ F, {t | x + t - f ∈ B} ∈ u := by
    intro x
    have h1 : g ({x}, 0) ∈ u := hu _
    have h2 : (⋃ f ∈ F, {t | x + t - f ∈ B}) ∈ u := by
      refine Filter.mem_of_superset h1 ?_
      rintro t ⟨ht, -⟩
      obtain ⟨f, hf, hb⟩ := ht x (Finset.mem_singleton_self x)
      exact Set.mem_biUnion hf hb
    exact (Ultrafilter.finite_biUnion_mem_iff F.finite_toSet).1 h2
  have hcover : X ⊆ ⋃ f ∈ F, {x | x ∈ X ∧ {t | x + t - f ∈ B} ∈ u} := by
    intro x hx
    obtain ⟨f, hf, hu'⟩ := hcol x
    exact Set.mem_biUnion hf ⟨hx, hu'⟩
  have : ∃ f ∈ F, {x | x ∈ X ∧ {t | x + t - f ∈ B} ∈ u}.Infinite := by
    by_contra hc
    push Not at hc
    exact hX ((F.finite_toSet.biUnion (fun f hf => hc f hf)).subset hcover)
  obtain ⟨f, -, hXf⟩ := this
  refine ⟨_, fun x hx => hx.1, hXf, fun G hG => ?_⟩
  have hmem : (⋂ x ∈ G, {t | x + t - f ∈ B}) ∈ u :=
    (Filter.biInter_finset_mem G).2 (fun x hx => (hG hx).2)
  have hinjf : Function.Injective (fun t : ℤ => t - f) := fun a b hab => by simpa using hab
  refine ((hinf _ hmem).image hinjf.injOn).mono ?_
  rintro _ ⟨t, ht, rfl⟩ x hx
  have := Set.mem_iInter₂.1 ht x hx
  simp only [Set.mem_ofPred_eq] at this
  have e : x + (t - f) = x + t - f := by ring
  rw [e]; exact this

end NineTFHereditary
end PG
