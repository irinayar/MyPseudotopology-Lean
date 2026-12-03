import Mathlib

/-!
# PVGfour: splitting when the sum of two sets of coefficients covers the integers

`A` and `B` are sets of reals such that every integer is `a + b` with `a ∈ A`, `b ∈ B`.

* `lift`: an ultrafilter of integers that tends to `0` in the Bohr compactification can be
  written as `u₁ + u₂ - u₃ - u₄`, where the four `uᵢ` have one and the same ultrafilter.
* `splits`: every ultrafilter on `ℝ` that tends to `0` in the Bohr compactification is finer
  than the sum of two such ultrafilters, one concentrated near `A + A - A - A` and one on
  `B + B - B - B`.
* `common`: every point of `closure (e '' C) ∩ closure (e '' D)` lies in the closure of the image
  of an explicit set that is close to both `C` and `D`.

The theorem of Bogolyubov on `D - D + D - D` is **assumed**, in the form `Bogolyubov` for finite
colourings of `ℤ`; it is not proved here. The statements on ideals and pseudotopologies are not
formalized.
-/

namespace PVGFour

open Filter Topology

/-- The compact group in which the line is embedded. -/
abbrev K : Type := ℝ → AddCircle (1 : ℝ)

/-- The embedding `x ↦ (t ↦ x t mod 1)`. -/
def e (x : ℝ) : K := fun t => ((x * t : ℝ) : AddCircle (1 : ℝ))

lemma e_add (x y : ℝ) : e (x + y) = e x + e y := by
  funext t
  simp [e, add_mul]

lemma e_sub (x y : ℝ) : e (x - y) = e x - e y := by
  funext t
  simp [e, sub_mul]

lemma e_zero : e 0 = 0 := by
  funext t
  simp [e]

lemma continuous_e : Continuous e :=
  continuous_pi fun t => (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_id.mul_const t)

/-- Bogolyubov's theorem for finite colourings of the integers (assumed, not proved here):
for some colour, every integer of a Bohr neighbourhood of `0` is `u₁ + u₂ - u₃ - u₄`
with all `uᵢ` of that colour. -/
def Bogolyubov : Prop :=
  ∀ (κ : Type) [Finite κ] (c : ℤ → κ), ∃ (i : κ) (s : Finset ℝ) (η : ℝ), 0 < η ∧
    ∀ m : ℤ, (∀ β ∈ s, ‖((β * m : ℝ) : AddCircle (1 : ℝ))‖ < η) →
      ∃ u : Fin 4 → ℤ, (∀ j, c (u j) = i) ∧ m = u 0 + u 1 - u 2 - u 3

/-- The same-marginal lift. -/
theorem lift (hB : Bogolyubov) {X : Type*} (V : Ultrafilter X) (f : X → ℤ)
    (hf : Tendsto (fun x => e (f x : ℝ)) V (𝓝 0)) :
    ∃ L : Ultrafilter (X × (Fin 4 → ℤ)),
      (∀ᶠ p in (L : Filter (X × (Fin 4 → ℤ))), f p.1 = p.2 0 + p.2 1 - p.2 2 - p.2 3) ∧
      L.map Prod.fst = V ∧
      ∀ j : Fin 4, L.map (fun p => p.2 j) = L.map (fun p => p.2 0) := by
  classical
  set R : Set (X × (Fin 4 → ℤ)) := {p | f p.1 = p.2 0 + p.2 1 - p.2 2 - p.2 3} with hR
  set T : Finset (Set ℤ) → Set (X × (Fin 4 → ℤ)) :=
    fun s => {p | ∀ S ∈ s, ∀ j : Fin 4, (p.2 j ∈ S ↔ p.2 0 ∈ S)} with hT
  set G : Finset (Set ℤ) → Filter (X × (Fin 4 → ℤ)) :=
    fun s => comap Prod.fst (V : Filter X) ⊓ 𝓟 (R ∩ T s) with hG
  have hne : ∀ s, (G s).NeBot := by
    intro s
    refine inf_principal_neBot_iff.2 fun U hU => ?_
    obtain ⟨E, hE, hEU⟩ := mem_comap.1 hU
    obtain ⟨i, t, η, hη, H⟩ := hB (s → Prop) (fun u S => u ∈ (S : Set ℤ))
    have hnear : ∀ᶠ x in (V : Filter X), ∀ β ∈ t,
        ‖((β * (f x : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ < η := by
      refine (eventually_all_finset t).2 fun β _ => ?_
      have h1 : Tendsto (fun x => e (f x : ℝ) β) V (𝓝 0) := (tendsto_pi_nhds.1 hf) β
      have h2 := h1.norm
      rw [norm_zero] at h2
      filter_upwards [h2.eventually_lt_const hη] with x hx
      simpa [e, mul_comm] using hx
    obtain ⟨x, hxE, hx⟩ : ∃ x, x ∈ E ∧ ∀ β ∈ t,
        ‖((β * (f x : ℝ) : ℝ) : AddCircle (1 : ℝ))‖ < η :=
      Filter.nonempty_of_mem (inter_mem (show E ∈ (V : Filter X) from hE) hnear)
    obtain ⟨u, hu, hm⟩ := H (f x) hx
    refine ⟨(x, u), hEU hxE, hm, fun S hS j => ?_⟩
    have h1 := (hu j).trans (hu 0).symm
    have h2 := congrFun h1 ⟨S, hS⟩
    exact Iff.of_eq h2
  have hdir : Directed (· ≥ ·) G := by
    intro s t
    refine ⟨s ∪ t, ?_, ?_⟩
    · exact inf_le_inf_left _ (principal_mono.2 fun p hp =>
        ⟨hp.1, fun S hS j => hp.2 S (Finset.mem_union_left _ hS) j⟩)
    · exact inf_le_inf_left _ (principal_mono.2 fun p hp =>
        ⟨hp.1, fun S hS j => hp.2 S (Finset.mem_union_right _ hS) j⟩)
  have hinf : (⨅ s, G s).NeBot := iInf_neBot_of_directed' hdir hne
  set L : Ultrafilter (X × (Fin 4 → ℤ)) := Ultrafilter.of (⨅ s, G s) with hL
  have hLG : ∀ s, (L : Filter (X × (Fin 4 → ℤ))) ≤ G s := fun s =>
    le_trans (Ultrafilter.of_le _) (iInf_le _ _)
  have hmem : ∀ s, R ∩ T s ∈ (L : Filter (X × (Fin 4 → ℤ))) := fun s =>
    le_principal_iff.1 (le_trans (hLG s) inf_le_right)
  refine ⟨L, ?_, ?_, ?_⟩
  · exact mem_of_superset (hmem ∅) fun p hp => hp.1
  · refine Ultrafilter.coe_le_coe.1 ?_
    rw [Ultrafilter.coe_map]
    exact map_le_iff_le_comap.2 (le_trans (hLG ∅) inf_le_left)
  · intro j
    refine Ultrafilter.coe_le_coe.1 fun S hS => ?_
    rw [Ultrafilter.coe_map, mem_map]
    rw [Ultrafilter.coe_map, mem_map] at hS
    refine mem_of_superset (inter_mem hS (hmem {S})) ?_
    rintro p ⟨h0, -, h⟩
    exact (h S (Finset.mem_singleton_self S) j).2 h0

/-- The four terms built from `a` have limit `0` after cancellation. -/
lemma tendsto_balanced {α : Type*} (L : Ultrafilter α) (u : α → Fin 4 → ℤ) (a : ℤ → ℝ)
    (hu : ∀ j : Fin 4, L.map (fun p => u p j) = L.map (fun p => u p 0)) :
    Tendsto (fun p => e (a (u p 0) + a (u p 1) - a (u p 2) - a (u p 3))) L (𝓝 0) := by
  obtain ⟨w, -, hw⟩ := isCompact_univ.ultrafilter_le_nhds
    ((L.map (fun p => u p 0)).map (fun m => e (a m))) (by simp)
  have h : ∀ j : Fin 4, Tendsto (fun p => e (a (u p j))) L (𝓝 w) := by
    intro j
    have h1 : Tendsto (fun m => e (a m)) (L.map (fun p => u p j) : Ultrafilter ℤ) (𝓝 w) := by
      rw [hu j]
      exact hw
    rw [Ultrafilter.coe_map] at h1
    exact h1.comp tendsto_map
  have h2 := (((h 0).add (h 1)).sub (h 2)).sub (h 3)
  have h3 : w + w - w - w = (0 : K) := by abel
  rw [h3] at h2
  refine h2.congr fun p => ?_
  simp only [e_sub, e_add]

/-- The distance to the nearest integer tends to `0` if the image tends to `0`. -/
lemma tendsto_sub_round {α : Type*} {l : Filter α} (g : α → ℝ)
    (hg : Tendsto (fun x => e (g x)) l (𝓝 0)) :
    Tendsto (fun x => g x - round (g x)) l (𝓝 0) := by
  have h1 : Tendsto (fun x => e (g x) 1) l (𝓝 0) := (tendsto_pi_nhds.1 hg) 1
  have h2 := h1.norm
  rw [norm_zero] at h2
  refine tendsto_zero_iff_norm_tendsto_zero.2 (h2.congr fun x => ?_)
  simp [e, AddCircle.norm_eq, Real.norm_eq_abs]

/-- Every ultrafilter that tends to `0` splits. -/
theorem splits (hB : Bogolyubov) (A B : Set ℝ)
    (hAB : ∀ m : ℤ, ∃ a ∈ A, ∃ b ∈ B, a + b = (m : ℝ))
    (U : Ultrafilter ℝ) (hU : Tendsto e U (𝓝 0)) :
    ∃ P Q : Ultrafilter ℝ, Tendsto e P (𝓝 0) ∧ Tendsto e Q (𝓝 0) ∧
      {s | ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ a₃ ∈ A, ∃ a₄ ∈ A, ∃ ρ : ℝ, |ρ| ≤ 1 ∧
        s = a₁ + a₂ - a₃ - a₄ + ρ} ∈ P ∧
      {h | ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B, ∃ b₄ ∈ B, h = b₁ + b₂ - b₃ - b₄} ∈ Q ∧
      ∀ S ∈ P, ∀ T ∈ Q, {x | ∃ s ∈ S, ∃ h ∈ T, x = s + h} ∈ U := by
  choose a ha b hb hab using hAB
  have hρ : Tendsto (fun x : ℝ => x - round x) U (𝓝 0) := tendsto_sub_round (fun x => x) hU
  have heρ : Tendsto (fun x : ℝ => e (x - round x)) U (𝓝 0) := by
    have := (continuous_e.tendsto 0).comp hρ
    rwa [e_zero] at this
  have hf : Tendsto (fun x : ℝ => e (round x : ℝ)) U (𝓝 0) := by
    have := hU.sub heρ
    rw [sub_zero] at this
    refine this.congr fun x => ?_
    rw [← e_sub]
    ring_nf
  obtain ⟨L, hrel, hfst, hu⟩ := lift hB U (fun x => round x) hf
  have hx : Tendsto (Prod.fst : ℝ × (Fin 4 → ℤ) → ℝ) L (U : Filter ℝ) := by
    have h1 : map Prod.fst (L : Filter (ℝ × (Fin 4 → ℤ))) = (U : Filter ℝ) := by
      rw [← Ultrafilter.coe_map, hfst]
    exact h1.le
  set σ : ℝ × (Fin 4 → ℤ) → ℝ := fun p =>
    a (p.2 0) + a (p.2 1) - a (p.2 2) - a (p.2 3) + (p.1 - round p.1) with hσ
  set τ : ℝ × (Fin 4 → ℤ) → ℝ := fun p =>
    b (p.2 0) + b (p.2 1) - b (p.2 2) - b (p.2 3) with hτ
  have hsum : ∀ᶠ p in (L : Filter (ℝ × (Fin 4 → ℤ))), σ p + τ p = p.1 := by
    filter_upwards [hrel] with p hp
    have h1 : (round p.1 : ℝ) = (p.2 0 : ℝ) + p.2 1 - p.2 2 - p.2 3 := by exact_mod_cast hp
    simp only [hσ, hτ]
    rw [h1, ← hab (p.2 0), ← hab (p.2 1), ← hab (p.2 2), ← hab (p.2 3)]
    ring
  refine ⟨L.map σ, L.map τ, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Ultrafilter.coe_map, tendsto_map'_iff]
    have h1 := (tendsto_balanced L Prod.snd a hu).add (heρ.comp hx)
    rw [add_zero] at h1
    refine h1.congr fun p => ?_
    simp only [Function.comp, hσ]
    rw [← e_add]
  · rw [Ultrafilter.coe_map, tendsto_map'_iff]
    exact tendsto_balanced L Prod.snd b hu
  · refine Ultrafilter.mem_map.2 (univ_mem' fun p => ?_)
    refine ⟨_, ha (p.2 0), _, ha (p.2 1), _, ha (p.2 2), _, ha (p.2 3), p.1 - round p.1, ?_, rfl⟩
    exact le_trans (abs_sub_round p.1) (by norm_num)
  · refine Ultrafilter.mem_map.2 (univ_mem' fun p => ?_)
    exact ⟨_, hb (p.2 0), _, hb (p.2 1), _, hb (p.2 2), _, hb (p.2 3), rfl⟩
  · intro S hS T hT
    rw [← hfst]
    refine Ultrafilter.mem_map.2 ?_
    filter_upwards [Ultrafilter.mem_map.1 hS, Ultrafilter.mem_map.1 hT, hsum] with p h1 h2 h3
    exact ⟨_, h1, _, h2, h3.symm⟩

/-- A common point of the two closures lies in the closure of an explicit common set. -/
theorem common (hB : Bogolyubov) (A B C D : Set ℝ)
    (hAB : ∀ m : ℤ, ∃ a ∈ A, ∃ b ∈ B, a + b = (m : ℝ))
    (z : K) (hC : z ∈ closure (e '' C)) (hD : z ∈ closure (e '' D)) :
    z ∈ closure (e '' {x |
      (∃ c ∈ C, ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ a₃ ∈ A, ∃ a₄ ∈ A, x = c + a₁ + a₂ - a₃ - a₄) ∧
      (∃ d ∈ D, ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B, ∃ b₄ ∈ B, ∃ ρ : ℝ, |ρ| ≤ 1 ∧
        x = d + b₁ + b₂ - b₃ - b₄ + ρ)}) := by
  classical
  choose a ha b hb hab using hAB
  -- an ultrafilter on `C × D` along which both images tend to `z`
  set G : Filter (C × D) :=
    comap (fun p : C × D => (e (p.1 : ℝ), e (p.2 : ℝ))) (𝓝 (z, z)) with hG
  have hne : G.NeBot := by
    refine comap_neBot fun t ht => ?_
    rw [nhds_prod_eq] at ht
    obtain ⟨t1, h1, t2, h2, h12⟩ := mem_prod_iff.1 ht
    obtain ⟨_, hx1, c, hc, rfl⟩ := mem_closure_iff_nhds.1 hC t1 h1
    obtain ⟨_, hx2, d, hd, rfl⟩ := mem_closure_iff_nhds.1 hD t2 h2
    exact ⟨(⟨c, hc⟩, ⟨d, hd⟩), h12 ⟨hx1, hx2⟩⟩
  set V : Ultrafilter (C × D) := Ultrafilter.of G with hV
  have hVz : Tendsto (fun p : C × D => (e (p.1 : ℝ), e (p.2 : ℝ))) V (𝓝 (z, z)) :=
    tendsto_iff_comap.2 (Ultrafilter.of_le G)
  have hx : Tendsto (fun p : C × D => e (p.1 : ℝ)) V (𝓝 z) := hVz.fst_nhds
  have hy : Tendsto (fun p : C × D => e (p.2 : ℝ)) V (𝓝 z) := hVz.snd_nhds
  set g : C × D → ℝ := fun p => (p.2 : ℝ) - (p.1 : ℝ) with hg
  have heg : Tendsto (fun p => e (g p)) V (𝓝 0) := by
    have := hy.sub hx
    rw [sub_self] at this
    refine this.congr fun p => ?_
    rw [hg, e_sub]
  have hρ : Tendsto (fun p => g p - round (g p)) V (𝓝 0) := tendsto_sub_round g heg
  have heρ : Tendsto (fun p => e (g p - round (g p))) V (𝓝 0) := by
    have := (continuous_e.tendsto 0).comp hρ
    rwa [e_zero] at this
  have hf : Tendsto (fun p => e (round (g p) : ℝ)) V (𝓝 0) := by
    have := heg.sub heρ
    rw [sub_zero] at this
    refine this.congr fun p => ?_
    rw [← e_sub]
    ring_nf
  obtain ⟨L, hrel, hfst, hu⟩ := lift hB V (fun p => round (g p)) hf
  have hfstT : Tendsto (Prod.fst : (C × D) × (Fin 4 → ℤ) → C × D) L (V : Filter (C × D)) := by
    have h1 : map Prod.fst (L : Filter ((C × D) × (Fin 4 → ℤ))) = (V : Filter (C × D)) := by
      rw [← Ultrafilter.coe_map, hfst]
    exact h1.le
  set x' : (C × D) × (Fin 4 → ℤ) → ℝ := fun p =>
    (p.1.1 : ℝ) + (a (p.2 0) + a (p.2 1) - a (p.2 2) - a (p.2 3)) with hx'
  have hlim : Tendsto (fun p => e (x' p)) L (𝓝 z) := by
    have h1 := (hx.comp hfstT).add (tendsto_balanced L Prod.snd a hu)
    rw [add_zero] at h1
    refine h1.congr fun p => ?_
    simp only [Function.comp, hx']
    rw [← e_add]
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [hrel] with p hp
  refine ⟨x' p, ⟨?_, ?_⟩, rfl⟩
  · refine ⟨p.1.1, p.1.1.2, _, ha (p.2 0), _, ha (p.2 1), _, ha (p.2 2), _, ha (p.2 3), ?_⟩
    simp only [hx']; ring
  · refine ⟨p.1.2, p.1.2.2, _, hb (p.2 2), _, hb (p.2 3), _, hb (p.2 0), _, hb (p.2 1),
      -(g p.1 - round (g p.1)), ?_, ?_⟩
    · rw [abs_neg]
      exact le_trans (abs_sub_round _) (by norm_num)
    · have h1 : (round (g p.1) : ℝ) = (p.2 0 : ℝ) + p.2 1 - p.2 2 - p.2 3 := by exact_mod_cast hp
      simp only [hx', hg] at h1 ⊢
      rw [h1, ← hab (p.2 0), ← hab (p.2 1), ← hab (p.2 2), ← hab (p.2 3)]
      ring

end PVGFour

#print axioms PVGFour.splits
#print axioms PVGFour.common
