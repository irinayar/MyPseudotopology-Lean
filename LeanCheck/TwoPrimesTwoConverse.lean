import Mathlib
import LeanCheck.TwoPrimesTwoExact

/-!
# TwoPrimes: change-free intervals for pairs which are not separating

`not_meagre_of_not_separating`: if the pair is not separating and every window `Λ p q [c, d]` is the
whole circle, then the irrational numbers with arbitrarily large `Y` such that neither base has a
digit change with position in `(Y, 2Y]` do not form a meagre set.
-/

namespace TwoPrimesTwoExact

open Filter Topology Set TwoPrimesTwoBases TwoPrimesTwoDichotomy

/-- A cluster point along a filter which is covered by finitely many sets is a cluster point along
one of them. -/
lemma cluster_split {α X ι : Type*} [TopologicalSpace X] {F : Filter α} {u : α → X} {x : X}
    (s : Finset ι) (A : ι → Set α) (hcov : ∀ᶠ a in F, ∃ i ∈ s, a ∈ A i) (h : MapClusterPt x F u) :
    ∃ i ∈ s, MapClusterPt x (F ⊓ 𝓟 (A i)) u := by
  by_contra hne
  push Not at hne
  have h1 : ∀ i ∈ s, ∃ V ∈ 𝓝 x, ∀ᶠ a in F, a ∈ A i → u a ∉ V := by
    intro i hi
    have h2 := hne i hi
    rw [mapClusterPt_iff_frequently] at h2
    push Not at h2
    obtain ⟨V, hV, hev⟩ := h2
    exact ⟨V, hV, eventually_inf_principal.1 hev⟩
  choose! V hV hev using h1
  have hInt : (⋂ i ∈ s, V i) ∈ 𝓝 x := (biInter_finset_mem s).2 hV
  have hfreq := (mapClusterPt_iff_frequently.1 h) _ hInt
  have hall : ∀ᶠ a in F, ∀ i ∈ s, a ∈ A i → u a ∉ V i := (eventually_all_finset s).2 hev
  obtain ⟨a, ha, hacov, haev⟩ := (hfreq.and_eventually (hcov.and hall)).exists
  obtain ⟨i, hi, hai⟩ := hacov
  exact haev i hi hai (mem_iInter₂.1 ha i hi)

/-- The pairs in one residue class. -/
def cls (τ : ℕ) (c : ℕ × ℕ) : Set (ℕ × ℕ) := {nm | nm.1 % τ = c.1 ∧ nm.2 % τ = c.2}

/-- Limits along one residue class. -/
def Λc (p q τ : ℕ) (c : ℕ × ℕ) (I : Set ℝ) : Set UnitAddCircle :=
  {z | ∃ t ∈ I, MapClusterPt (z, t) (atTop ⊓ 𝓟 (cls τ c)) (f p q)}

lemma isClosed_limits {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {α : Type*}
    (F : Filter α) (u : α → X × ℝ) {I : Set ℝ} (hI : IsCompact I) :
    IsClosed {z : X | ∃ t ∈ I, MapClusterPt (z, t) F u} := by
  have hS : IsClosed {y : X × ℝ | MapClusterPt y F u} := isClosed_setOfPred_clusterPt
  have e : {z : X | ∃ t ∈ I, MapClusterPt (z, t) F u}
      = Prod.fst '' (((univ : Set X) ×ˢ I) ∩ {y | MapClusterPt y F u}) := by
    ext z
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨(z, t), ⟨⟨mem_univ _, ht⟩, h⟩, rfl⟩
    · rintro ⟨y, ⟨⟨-, ht⟩, h⟩, rfl⟩
      exact ⟨y.2, ht, h⟩
  rw [e]
  have h2 : IsCompact ((((univ : Set X) ×ˢ I)) ∩ {y | MapClusterPt y F u}) :=
    (isCompact_univ.prod hI).inter_right hS
  exact (h2.image continuous_fst).isClosed

variable {p q : ℕ}

lemma invariant_cls (hp : 2 ≤ p) (hco : Nat.Coprime p q) {τ a b : ℕ} (hτ : 0 < τ)
    {c c' : ℕ × ℕ} (h1 : (c'.1 + a) % τ = c.1) (h2 : (c'.2 + b) % τ = c.2)
    (h1' : c'.1 < τ) (h2' : c'.2 < τ) {I J : Set ℝ}
    (hIJ : ∀ t ∈ I, t - a * Real.log p + b * Real.log q ∈ J) {z : UnitAddCircle}
    (hz : z ∈ Λc p q τ c I) : (p ^ a * q ^ b) • z ∈ Λc p q τ c' J := by
  obtain ⟨t, ht, hcl⟩ := hz
  refine ⟨t - a * Real.log p + b * Real.log q, hIJ t ht, ?_⟩
  set g : UnitAddCircle × ℝ → UnitAddCircle × ℝ :=
    fun y => ((p ^ a * q ^ b) • y.1, y.2 - a * Real.log p + b * Real.log q) with hg
  have hgc : Continuous g := by
    apply Continuous.prodMk
    · exact (continuous_nsmul _).comp continuous_fst
    · exact (continuous_snd.sub continuous_const).add continuous_const
  have h3 : MapClusterPt (g (z, t)) (atTop ⊓ 𝓟 (cls τ c)) (g ∘ f p q) :=
    hcl.continuousAt_comp hgc.continuousAt
  set sh : ℕ × ℕ → ℕ × ℕ := fun nm => (nm.1 - a, nm.2 - b) with hsh
  have hshT : Tendsto sh atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro e
    refine ⟨(e.1 + a, e.2 + b), fun d hd => ?_⟩
    obtain ⟨k1, k2⟩ := Prod.le_def.1 hd
    simp only at k1 k2
    exact Prod.le_def.2 ⟨by simp [hsh]; omega, by simp [hsh]; omega⟩
  have hge : ∀ᶠ nm : ℕ × ℕ in atTop ⊓ 𝓟 (cls τ c), a ≤ nm.1 ∧ b ≤ nm.2 := by
    refine mem_inf_of_left ?_
    filter_upwards [eventually_ge_atTop ((a, b) : ℕ × ℕ)] with nm hnm
    exact Prod.le_def.1 hnm
  have hshc : Tendsto sh (atTop ⊓ 𝓟 (cls τ c)) (atTop ⊓ 𝓟 (cls τ c')) := by
    refine tendsto_inf.2 ⟨hshT.mono_left inf_le_left, tendsto_principal.2 ?_⟩
    have hc : ∀ᶠ nm : ℕ × ℕ in atTop ⊓ 𝓟 (cls τ c), nm ∈ cls τ c :=
      mem_inf_of_right (mem_principal_self _)
    filter_upwards [hc, hge] with nm hnm hab
    have key : ∀ n s x x' : ℕ, s ≤ n → n % τ = x → (x' + s) % τ = x → x' < τ → (n - s) % τ = x' := by
      intro n s x x' hs hn hx hx'
      have hm : Nat.ModEq τ (n - s + s) (x' + s) := by
        rw [Nat.sub_add_cancel hs]
        exact hn.trans hx.symm
      have := Nat.ModEq.add_right_cancel' s hm
      rw [Nat.ModEq, Nat.mod_eq_of_lt hx'] at this
      exact this
    exact ⟨key _ _ _ _ hab.1 hnm.1 h1 h1', key _ _ _ _ hab.2 hnm.2 h2 h2'⟩
  have hev : (g ∘ f p q) =ᶠ[atTop ⊓ 𝓟 (cls τ c)] (f p q ∘ sh) := by
    filter_upwards [hge] with nm hab
    obtain ⟨n, hn⟩ : ∃ n, nm.1 = n + a := ⟨nm.1 - a, by omega⟩
    obtain ⟨m, hm⟩ : ∃ m, nm.2 = m + b := ⟨nm.2 - b, by omega⟩
    simp only [Function.comp, hg, hsh, f, hn, hm, Nat.add_sub_cancel, Prod.mk.injEq]
    refine ⟨shift hp hco a b n m, ?_⟩
    unfold δ
    push_cast
    ring
  have h4 : MapClusterPt (g (z, t)) (atTop ⊓ 𝓟 (cls τ c)) (f p q ∘ sh) := by
    unfold MapClusterPt at h3 ⊢
    rwa [map_congr hev] at h3
  exact MapClusterPt.of_comp hshc h4

/-- If every window gives the whole circle, it does so along every residue class. -/
theorem all_classes (hp : 2 ≤ p) (hq : 2 ≤ q) (hco : Nat.Coprime p q) {τ : ℕ} (hτ : 0 < τ)
    (hall : ∀ c d : ℝ, c < d → Λ p q (Icc c d) = univ) (c' : ℕ × ℕ) (h1' : c'.1 < τ)
    (h2' : c'.2 < τ) {c d : ℝ} (hcd : c < d) : Λc p q τ c' (Icc c d) = univ := by
  set w : ℝ := (d - c) / 2 with hw
  have hw0 : 0 < w := by rw [hw]; linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / w)
  set J : ℕ → Set ℝ := fun k => Icc (k * w) ((k + 1) * w) with hJ
  set S : Finset (ℕ × ℕ × ℕ) :=
    (Finset.range (K + 1)) ×ˢ ((Finset.range τ) ×ˢ (Finset.range τ)) with hS
  have hcover : (univ : Set UnitAddCircle) ⊆ ⋃ i ∈ S, Λc p q τ i.2 (J i.1) := by
    intro z _
    have hz : z ∈ Λ p q (Icc 0 1) := by rw [hall 0 1 (by norm_num)]; exact mem_univ _
    obtain ⟨t, ht, hcl⟩ := hz
    have h0 : 0 ≤ t / w := div_nonneg ht.1 hw0.le
    set k := ⌊t / w⌋₊ with hk
    have hk1 : (k : ℝ) * w ≤ t := (le_div_iff₀ hw0).1 (Nat.floor_le h0)
    have hk2 : t < ((k : ℝ) + 1) * w := (div_lt_iff₀ hw0).1 (Nat.lt_floor_add_one _)
    have hkK : k < K + 1 := by
      have h1 : t / w ≤ 1 / w := div_le_div_of_nonneg_right ht.2 hw0.le
      have h2 : (k : ℝ) < K := lt_of_le_of_lt (le_trans (Nat.floor_le h0) h1) hK
      have h3 : k < K := by exact_mod_cast h2
      omega
    have hcov : ∀ᶠ nm : ℕ × ℕ in atTop, ∃ i ∈ (Finset.range τ) ×ˢ (Finset.range τ),
        nm ∈ cls τ i := by
      refine Eventually.of_forall (fun nm => ⟨(nm.1 % τ, nm.2 % τ), ?_, rfl, rfl⟩)
      exact Finset.mem_product.2
        ⟨Finset.mem_range.2 (Nat.mod_lt _ hτ), Finset.mem_range.2 (Nat.mod_lt _ hτ)⟩
    obtain ⟨i, hi, hcl'⟩ := cluster_split _ (cls τ) hcov hcl
    refine mem_biUnion (x := (k, i))
      (Finset.mem_product.2 ⟨Finset.mem_range.2 hkK, hi⟩) ⟨t, ⟨hk1, hk2.le⟩, hcl'⟩
  obtain ⟨i, hiS, hint⟩ := finite_cover_interior S (fun i => Λc p q τ i.2 (J i.1))
    (fun i _ => isClosed_limits _ _ isCompact_Icc) isOpen_univ univ_nonempty hcover
  obtain ⟨-, hi2⟩ := Finset.mem_product.1 hiS
  obtain ⟨he1, he2⟩ := Finset.mem_product.1 hi2
  rw [Finset.mem_range] at he1 he2
  obtain ⟨N, hN⟩ := expand isOpen_interior hint
  set e : ℝ := i.1 * w with he
  have hJk : J i.1 = Icc e (e + w) := by
    rw [hJ, he]
    ring_nf
  -- residues of the shift
  set a0 : ℕ := (i.2.1 + (τ - c'.1)) % τ with ha0
  set b0 : ℕ := (i.2.2 + (τ - c'.2)) % τ with hb0
  have hres : ∀ x y : ℕ, x < τ → y < τ → (y + (x + (τ - y)) % τ) % τ = x := by
    intro x y hx hy
    rw [Nat.add_mod_mod, show y + (x + (τ - y)) = x + τ by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hx]
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hpτ : 2 ≤ p ^ τ := le_trans hp (Nat.le_self_pow hτ.ne' p)
  have hqτ : 2 ≤ q ^ τ := le_trans hq (Nat.le_self_pow hτ.ne' q)
  have hcoτ : Nat.Coprime (p ^ τ) (q ^ τ) := Nat.Coprime.pow _ _ hco
  set off : ℝ := (b0 : ℝ) * Real.log q - a0 * Real.log p with hoff
  obtain ⟨a1, b1, ha1, hab⟩ := dense_balance hpτ hqτ hcoτ (c - e - off) (d - e - w - off)
    (by rw [hw]; linarith) N
  have elp : Real.log ((p ^ τ : ℕ) : ℝ) = τ * Real.log p := by
    push_cast; rw [Real.log_pow]
  have elq : Real.log ((q ^ τ : ℕ) : ℝ) = τ * Real.log q := by
    push_cast; rw [Real.log_pow]
  rw [elp, elq] at hab
  set a : ℕ := a0 + τ * a1 with ha
  set b : ℕ := b0 + τ * b1 with hb
  have hshiftab : (b : ℝ) * Real.log q - a * Real.log p ∈ Ioo (c - e) (d - e - w) := by
    have e1 : (b : ℝ) * Real.log q - a * Real.log p
        = off + ((b1 : ℝ) * (τ * Real.log q) - a1 * (τ * Real.log p)) := by
      rw [ha, hb, hoff]; push_cast; ring
    rw [e1]
    exact ⟨by linarith [hab.1], by linarith [hab.2]⟩
  have hmod1 : (c'.1 + a) % τ = i.2.1 := by
    rw [ha, ← Nat.add_assoc, Nat.add_mul_mod_self_left, ha0]
    exact hres _ _ he1 h1'
  have hmod2 : (c'.2 + b) % τ = i.2.2 := by
    rw [hb, ← Nat.add_assoc, Nat.add_mul_mod_self_left, hb0]
    exact hres _ _ he2 h2'
  apply eq_univ_of_forall
  intro z
  have hqb : ∃ z' : UnitAddCircle, (q ^ b) • z' = z := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective z
    refine ⟨((t / (q : ℝ) ^ b : ℝ) : UnitAddCircle), ?_⟩
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ (pow_ne_zero b hq0)]
  obtain ⟨z', hz'⟩ := hqb
  have hpa : N ≤ p ^ a := by
    have h1 : a1 ≤ a := by
      have : a1 ≤ τ * a1 := Nat.le_mul_of_pos_left a1 hτ
      omega
    exact le_trans (le_trans ha1 h1) (Nat.lt_pow_self (by omega : 1 < p)).le
  obtain ⟨u, hu, huz⟩ := hN (p ^ a) hpa z'
  have huΛ : u ∈ Λc p q τ i.2 (Icc e (e + w)) := hJk ▸ interior_subset hu
  have h := invariant_cls hp hco hτ hmod1 hmod2 h1' h2' (J := Icc c d) (fun t ht => by
    constructor
    · linarith [ht.1, hshiftab.1]
    · linarith [ht.2, hshiftab.2]) huΛ
  have e2 : (p ^ a * q ^ b) • u = z := by
    rw [mul_comm, mul_nsmul', huz, hz']
  rwa [e2] at h

/-- Powers modulo `a` are eventually periodic. -/
lemma pow_period (b a : ℕ) (ha : a ≠ 0) :
    ∃ τ K : ℕ, 0 < τ ∧ ∀ m, K ≤ m → ((b : ZMod a)) ^ (m + τ) = (b : ZMod a) ^ m := by
  have : NeZero a := ⟨ha⟩
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => (b : ZMod a) ^ m)
  have main : ∀ i j : ℕ, i < j → (b : ZMod a) ^ i = (b : ZMod a) ^ j →
      ∃ τ K : ℕ, 0 < τ ∧ ∀ m, K ≤ m → ((b : ZMod a)) ^ (m + τ) = (b : ZMod a) ^ m := by
    intro i j hij h
    refine ⟨j - i, i, by omega, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = i + k := ⟨m - i, by omega⟩
    rw [show i + k + (j - i) = j + k by omega, pow_add, pow_add, h]
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact main i j h1 h
  · exact main j i h1 h.symm

lemma pow_class {b a τ K : ℕ} (hper : ∀ m, K ≤ m → ((b : ZMod a)) ^ (m + τ) = (b : ZMod a) ^ m)
    {m m' : ℕ} (hm : K ≤ m) (hm' : K ≤ m') (h : m % τ = m' % τ) :
    (b : ZMod a) ^ m = (b : ZMod a) ^ m' := by
  have step : ∀ k m, K ≤ m → (b : ZMod a) ^ (m + τ * k) = (b : ZMod a) ^ m := by
    intro k
    induction k with
    | zero => intro m _; simp
    | succ k ih =>
      intro m hm
      rw [Nat.mul_succ, ← Nat.add_assoc, hper _ (by omega), ih m hm]
  have main : ∀ m m' : ℕ, K ≤ m → m ≤ m' → m % τ = m' % τ →
      (b : ZMod a) ^ m = (b : ZMod a) ^ m' := by
    intro m m' hm hle h
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).1 h
    have e : m' = m + τ * k := by omega
    rw [e, step k m hm]
  rcases le_total m m' with h1 | h1
  · exact main m m' hm h1 h
  · exact (main m' m hm' h1 h.symm).symm

/-- Digits are constant for the numbers of one cylinder. -/
lemma digits_const {l n M d : ℕ} (hl : 2 ≤ l) (hd : d ≤ l - 1) (hnM : n ≤ M) (T : ℤ) (ξ : ℝ)
    (h1 : (T + (d : ℝ) / ((l : ℝ) - 1)) / (l : ℝ) ^ n - (d : ℝ) / ((l : ℝ) - 1) / (l : ℝ) ^ M ≤ ξ)
    (h2 : ξ < (T + (d : ℝ) / ((l : ℝ) - 1)) / (l : ℝ) ^ n
        + (1 - (d : ℝ) / ((l : ℝ) - 1)) / (l : ℝ) ^ M)
    {k : ℕ} (hk1 : n < k) (hk2 : k ≤ M) : digit l ξ k = d := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hl1 : (0 : ℝ) < (l : ℝ) - 1 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  set S : ℕ → ℕ := fun i => ∑ j ∈ Finset.range i, l ^ j with hS
  have hSsucc : ∀ i, S (i + 1) = l * S i + 1 := by
    intro i
    simp only [hS]
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp [pow_succ']
  have hSgeo : ∀ i, ((l : ℝ) - 1) * S i = (l : ℝ) ^ i - 1 := by
    intro i
    simp only [hS]
    push_cast
    exact mul_geom_sum (l : ℝ) i
  have hSadd : ∀ i j, S (i + j) = l ^ j * S i + S j := by
    intro i j
    induction j with
    | zero => simp [hS]
    | succ j ih =>
      rw [← Nat.add_assoc, hSsucc, ih, hSsucc, pow_succ]
      ring
  have hSlt : ∀ i, d * S i < l ^ i := by
    intro i
    induction i with
    | zero => simp [hS]
    | succ i ih =>
      rw [hSsucc, pow_succ]
      have e : d * (l * S i + 1) = l * (d * S i) + d := by ring
      have h3 : l * (d * S i) + l ≤ l * l ^ i := by
        have := Nat.mul_le_mul_left l (Nat.succ_le_of_lt ih)
        rw [Nat.mul_succ] at this
        exact this
      rw [e, Nat.mul_comm (l ^ i) l]
      omega
  set A : ℕ → ℤ := fun i => (l : ℤ) ^ i * T + d * S i with hA
  set K := M - n with hK
  have hMK : (l : ℝ) ^ M = (l : ℝ) ^ n * (l : ℝ) ^ K := by
    rw [← pow_add]; congr 1; omega
  have hθK : (d : ℝ) / ((l : ℝ) - 1) * ((l : ℝ) ^ K - 1) = d * S K := by
    rw [← hSgeo K]; field_simp
  have hlo : (A K : ℝ) ≤ (l : ℝ) ^ M * ξ := by
    have h := mul_le_mul_of_nonneg_left h1 (pow_nonneg hl0.le M)
    have e : (l : ℝ) ^ M * ((T + (d : ℝ) / ((l : ℝ) - 1)) / (l : ℝ) ^ n
        - (d : ℝ) / ((l : ℝ) - 1) / (l : ℝ) ^ M)
        = (l : ℝ) ^ K * T + (d : ℝ) / ((l : ℝ) - 1) * ((l : ℝ) ^ K - 1) := by
      rw [hMK]; field_simp; ring
    rw [e, hθK] at h
    rw [hA]; push_cast; exact h
  have hhi : (l : ℝ) ^ M * ξ < A K + 1 := by
    have h := mul_lt_mul_of_pos_left h2 (pow_pos hl0 M)
    have e : (l : ℝ) ^ M * ((T + (d : ℝ) / ((l : ℝ) - 1)) / (l : ℝ) ^ n
        + (1 - (d : ℝ) / ((l : ℝ) - 1)) / (l : ℝ) ^ M)
        = (l : ℝ) ^ K * T + (d : ℝ) / ((l : ℝ) - 1) * ((l : ℝ) ^ K - 1) + 1 := by
      rw [hMK]; field_simp; ring
    rw [e, hθK] at h
    rw [hA]; push_cast; exact h
  have hfl : ∀ j, n ≤ j → j ≤ M → ⌊(l : ℝ) ^ j * ξ⌋ = A (j - n) := by
    intro j hj1 hj2
    rw [Int.floor_eq_iff]
    set i := M - j with hi
    have hKi : K = (j - n) + i := by omega
    have hM : (l : ℝ) ^ M = (l : ℝ) ^ i * (l : ℝ) ^ j := by
      rw [← pow_add]; congr 1; omega
    have hAK : A K = (l : ℤ) ^ i * A (j - n) + ((d * S i : ℕ) : ℤ) := by
      simp only [hA]
      rw [hKi, hSadd, pow_add]
      push_cast
      ring
    have hr : ((d * S i : ℕ) : ℝ) + 1 ≤ (l : ℝ) ^ i := by
      exact_mod_cast Nat.succ_le_of_lt (hSlt i)
    have hr0 : (0 : ℝ) ≤ ((d * S i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hAKR : (A K : ℝ) = (l : ℝ) ^ i * A (j - n) + ((d * S i : ℕ) : ℝ) := by
      rw [hAK]; push_cast; ring
    have hli : (0 : ℝ) < (l : ℝ) ^ i := pow_pos hl0 i
    constructor
    · have h3 : (l : ℝ) ^ i * A (j - n) ≤ (l : ℝ) ^ i * ((l : ℝ) ^ j * ξ) := by
        rw [← mul_assoc, ← hM]
        linarith
      exact le_of_mul_le_mul_left h3 hli
    · have h3 : (l : ℝ) ^ i * ((l : ℝ) ^ j * ξ) < (l : ℝ) ^ i * (A (j - n) + 1) := by
        rw [← mul_assoc, ← hM, mul_add, mul_one]
        linarith
      exact lt_of_mul_lt_mul_left h3 hli.le
  unfold digit
  rw [hfl k hk1.le hk2, hfl (k - 1) (by omega) (by omega)]
  have e : k - n = (k - 1 - n) + 1 := by omega
  simp only [hA]
  rw [e, hSsucc, pow_succ]
  push_cast
  ring

/-- For a pair which is not separating there is a rectangle where the two intervals meet. -/
lemma violating_point {A B ν θ ψ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (h : ν * Real.exp (A / 2) < θ + ψ * Real.exp (-B) ∨ ν * Real.exp (B / 2) < θ * Real.exp (-A) + ψ) :
    ∃ u v : ℝ, 0 < u ∧ u < 1 / 2 ∧ 0 < v ∧ v < 1 / 2 ∧
      ν * Real.exp (u * A + v * B)
        < θ * Real.exp ((2 * u - 1) * A) + ψ * Real.exp ((2 * v - 1) * B) := by
  have main : ∀ g : ℝ → ℝ, Continuous g → 0 < g 0 → ∃ ε : ℝ, 0 < ε ∧ ε < 1 / 2 ∧ 0 < g ε := by
    intro g hg h0
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < g ε := hg.continuousAt.eventually (lt_mem_nhds h0)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min (r / 2) (1 / 4), lt_min (by linarith) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num), hball ?_⟩
    have h2 : 0 < min (r / 2) (1 / 4 : ℝ) := lt_min (by linarith) (by norm_num)
    rw [Real.dist_eq, sub_zero, abs_of_pos h2]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  rcases h with h | h
  · obtain ⟨ε, h1, h2, h3⟩ := main
      (fun ε => θ * Real.exp ((2 * (1 / 2 - ε) - 1) * A) + ψ * Real.exp ((2 * ε - 1) * B)
        - ν * Real.exp ((1 / 2 - ε) * A + ε * B))
      (by fun_prop)
      (by
        have e1 : (2 * (1 / 2 - (0 : ℝ)) - 1) * A = 0 := by ring
        have e2 : (2 * (0 : ℝ) - 1) * B = -B := by ring
        have e3 : (1 / 2 - (0 : ℝ)) * A + 0 * B = A / 2 := by ring
        simp only [e1, e2, e3, Real.exp_zero, mul_one]
        linarith)
    exact ⟨1 / 2 - ε, ε, by linarith, by linarith, h1, h2, by linarith⟩
  · obtain ⟨ε, h1, h2, h3⟩ := main
      (fun ε => θ * Real.exp ((2 * ε - 1) * A) + ψ * Real.exp ((2 * (1 / 2 - ε) - 1) * B)
        - ν * Real.exp (ε * A + (1 / 2 - ε) * B))
      (by fun_prop)
      (by
        have e1 : (2 * (1 / 2 - (0 : ℝ)) - 1) * B = 0 := by ring
        have e2 : (2 * (0 : ℝ) - 1) * A = -A := by ring
        have e3 : (0 : ℝ) * A + (1 / 2 - 0) * B = B / 2 := by ring
        simp only [e1, e2, e3, Real.exp_zero, mul_one]
        linarith)
    exact ⟨ε, 1 / 2 - ε, h1, h2, by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 4000000 in
/-- For a pair which is not separating, numbers without changes in `(Y, 2Y]` are not meagre. -/
theorem not_meagre_of_not_separating (hp : 2 ≤ p) (hpq : p < q) (hco : Nat.Coprime p q)
    (hns : ¬ Separating p q) (hall : ∀ c d : ℝ, c < d → Λ p q (Icc c d) = univ) :
    ¬ IsMeagre {ξ : ℝ | Irrational ξ ∧ ∀ N : ℕ, ∃ Y : ℝ, (N : ℝ) ≤ Y ∧
      NoChange p ξ Y ∧ NoChange q ξ Y} := by
  have hq : 2 ≤ q := by omega
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hp0 : (0 : ℝ) < p := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hLp : 0 < Real.log p := Real.log_pos (by linarith)
  have hLq : 0 < Real.log q := Real.log_pos (by linarith)
  have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hqm : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  -- a common period
  obtain ⟨τ1, K1, hτ1, hper1⟩ := pow_period q (p - 1) (by omega)
  obtain ⟨τ2, K2, hτ2, hper2⟩ := pow_period p (q - 1) (by omega)
  set τ := τ1 * τ2 with hτdef
  have hτ : 0 < τ := Nat.mul_pos hτ1 hτ2
  set K := max K1 K2 with hKdef
  -- violating data
  have hns' := hns
  unfold Separating at hns'
  push Not at hns'
  obtain ⟨n1, m1, d, e, ν, hn1, hm1, hadm, hbad⟩ := hns' K
  obtain ⟨hdp, heq, hν0, κ1, hκ1⟩ := hadm
  set θ : ℝ := (d : ℝ) / ((p : ℝ) - 1) with hθ
  set φ : ℝ := (e : ℝ) / ((q : ℝ) - 1) with hφ
  have hθ0 : 0 ≤ θ := div_nonneg (Nat.cast_nonneg d) hpm.le
  have hφ0 : 0 ≤ φ := div_nonneg (Nat.cast_nonneg e) hqm.le
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one hpm]
    have : (d : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hdp
    rwa [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at this
  have hφ1 : φ ≤ 1 := by
    rw [hφ, div_le_one hqm]
    have : (e : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast heq
    rwa [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at this
  -- the numerator N = G ν
  set Nz : ℤ := ((p : ℤ) - 1) * ((q : ℤ) - 1) * κ1 + d * ((q : ℤ) - 1) * (q : ℤ) ^ m1
    - e * ((p : ℤ) - 1) * (p : ℤ) ^ n1 with hNz
  set G : ℝ := ((p : ℝ) - 1) * ((q : ℝ) - 1) with hG
  have hG0 : 0 < G := mul_pos hpm hqm
  have hNR : (Nz : ℝ) = G * ν := by
    have hν1 : ν = κ1 + θ * (q : ℝ) ^ m1 - φ * (p : ℝ) ^ n1 := by linarith
    rw [hNz, hG, hν1, hθ, hφ]
    push_cast
    field_simp
  have hNpos : (0 : ℝ) < Nz := by rw [hNR]; exact mul_pos hG0 hν0
  set c0 : ℕ × ℕ := (n1 % τ, m1 % τ) with hc0
  -- admissibility along the class
  have hclass : ∀ n m : ℕ, K ≤ n → K ≤ m → n % τ = c0.1 → m % τ = c0.2 →
      ∃ κ : ℤ, ν - θ * (q : ℝ) ^ m + φ * (p : ℝ) ^ n = κ := by
    intro n m hn hm hnc hmc
    have h1 : m % τ1 = m1 % τ1 := by
      have := congrArg (fun x => x % τ1) hmc
      simpa [hc0, hτdef, Nat.mod_mul_right_mod] using this
    have h2 : n % τ2 = n1 % τ2 := by
      have := congrArg (fun x => x % τ2) hnc
      simpa [hc0, hτdef, Nat.mod_mul_left_mod] using this
    have e1 := pow_class hper1 (le_trans (le_max_left _ _) hm) (le_trans (le_max_left _ _) hm1) h1
    have e2 := pow_class hper2 (le_trans (le_max_right _ _) hn) (le_trans (le_max_right _ _) hn1) h2
    have d1 : ((p - 1 : ℕ) : ℤ) ∣ (q : ℤ) ^ m - (q : ℤ) ^ m1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [e1, sub_self]
    have d2 : ((q - 1 : ℕ) : ℤ) ∣ (p : ℤ) ^ n - (p : ℤ) ^ n1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [e2, sub_self]
    obtain ⟨s, hs⟩ := d1
    obtain ⟨t, ht⟩ := d2
    have hsR : (q : ℝ) ^ m - (q : ℝ) ^ m1 = ((p : ℝ) - 1) * s := by
      have := congrArg (fun z : ℤ => (z : ℝ)) hs
      simpa [Nat.cast_sub (by omega : 1 ≤ p)] using this
    have htR : (p : ℝ) ^ n - (p : ℝ) ^ n1 = ((q : ℝ) - 1) * t := by
      have := congrArg (fun z : ℤ => (z : ℝ)) ht
      simpa [Nat.cast_sub (by omega : 1 ≤ q)] using this
    refine ⟨κ1 - d * s + e * t, ?_⟩
    have a1 : θ * (q : ℝ) ^ m = θ * (q : ℝ) ^ m1 + d * s := by
      have : (q : ℝ) ^ m = (q : ℝ) ^ m1 + ((p : ℝ) - 1) * s := by linarith
      rw [this, hθ]
      field_simp
    have a2 : φ * (p : ℝ) ^ n = φ * (p : ℝ) ^ n1 + e * t := by
      have : (p : ℝ) ^ n = (p : ℝ) ^ n1 + ((q : ℝ) - 1) * t := by linarith
      rw [this, hφ]
      field_simp
    push_cast
    linarith
  -- the violating point
  set A := Real.log p with hAdef
  set B := Real.log q with hBdef
  have hbad' : ν * Real.exp (A / 2) < θ + (1 - φ) * Real.exp (-B) ∨
      ν * Real.exp (B / 2) < θ * Real.exp (-A) + (1 - φ) := by
    have esp : Real.exp (A / 2) = Real.sqrt p := by
      rw [hAdef, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hp0]; congr 1; ring
    have esq : Real.exp (B / 2) = Real.sqrt q := by
      rw [hBdef, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hq0]; congr 1; ring
    have eip : Real.exp (-A) = 1 / (p : ℝ) := by
      rw [hAdef, Real.exp_neg, Real.exp_log hp0, one_div]
    have eiq : Real.exp (-B) = 1 / (q : ℝ) := by
      rw [hBdef, Real.exp_neg, Real.exp_log hq0, one_div]
    rw [esp, esq, eip, eiq, mul_one_div, mul_one_div]
    unfold Good at hbad
    rw [← hθ, ← hφ] at hbad
    by_cases h : θ + (1 - φ) / (q : ℝ) ≤ ν * Real.sqrt p
    · right
      by_contra h'
      exact hbad ⟨h, by linarith⟩
    · left; linarith
  obtain ⟨u, v, hu0, hu1, hv0, hv1, hlt⟩ := violating_point hLp hLq hbad'
  set δ0 : ℝ := v * B - u * A with hδ0
  -- a window of balances
  have hwin : ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, |t - δ0| ≤ η →
      0 < (t + u * A) / B ∧ (t + u * A) / B < 1 / 2 ∧
      ν * Real.exp (u * A + (t + u * A) / B * B)
        < θ * Real.exp ((2 * u - 1) * A) + (1 - φ) * Real.exp ((2 * ((t + u * A) / B) - 1) * B) := by
    have e0 : (δ0 + u * A) / B = v := by rw [hδ0]; field_simp; ring
    have hc : Continuous (fun t : ℝ => (t + u * A) / B) := by fun_prop
    have h1 : ∀ᶠ t in 𝓝 δ0, 0 < (t + u * A) / B :=
      hc.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < (δ0 + u * A) / B by rw [e0]; exact hv0))
    have h2 : ∀ᶠ t in 𝓝 δ0, (t + u * A) / B < 1 / 2 :=
      hc.continuousAt.eventually (gt_mem_nhds (show (δ0 + u * A) / B < 1 / 2 by rw [e0]; exact hv1))
    have hg : Continuous (fun t : ℝ =>
        θ * Real.exp ((2 * u - 1) * A) + (1 - φ) * Real.exp ((2 * ((t + u * A) / B) - 1) * B)
          - ν * Real.exp (u * A + (t + u * A) / B * B)) := by fun_prop
    have h3 : ∀ᶠ t in 𝓝 δ0, (0 : ℝ) < θ * Real.exp ((2 * u - 1) * A)
        + (1 - φ) * Real.exp ((2 * ((t + u * A) / B) - 1) * B)
        - ν * Real.exp (u * A + (t + u * A) / B * B) :=
      hg.continuousAt.eventually (lt_mem_nhds (show (0 : ℝ) < θ * Real.exp ((2 * u - 1) * A)
        + (1 - φ) * Real.exp ((2 * ((δ0 + u * A) / B) - 1) * B)
        - ν * Real.exp (u * A + (δ0 + u * A) / B * B) by rw [e0]; linarith))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and h3))
    refine ⟨r / 2, by linarith, fun t ht => ?_⟩
    have := hball (y := t) (by rw [Real.dist_eq]; linarith)
    exact ⟨this.1, this.2.1, by linarith [this.2.2]⟩
  obtain ⟨η, hη, hηwin⟩ := hwin
  have hΛ : Λc p q τ c0 (Icc (δ0 - η / 2) (δ0 + η / 2)) = univ :=
    all_classes hp hq hco hτ hall c0 (Nat.mod_lt _ hτ) (Nat.mod_lt _ hτ) (by linarith)
  -- data of a pair
  have hdata : ∀ nm : ℕ × ℕ, ∃ ur : ℤ, 0 ≤ ur ∧ ur < (p : ℤ) ^ nm.1 ∧
      (ur : ZMod (p ^ nm.1)) * ((q ^ nm.2 : ℕ) : ZMod (p ^ nm.1)) = 1 ∧
      x p q nm.1 nm.2 = (((ur : ℝ) / (p : ℝ) ^ nm.1 : ℝ) : UnitAddCircle) := by
    intro nm
    obtain ⟨u1, hu1', -⟩ := x_spec hp hco nm.1 nm.2
    have hpn : (0 : ℤ) < (p : ℤ) ^ nm.1 := by positivity
    have h1 : ((u1 % (p : ℤ) ^ nm.1 : ℤ) : ZMod (p ^ nm.1))
        * ((q ^ nm.2 : ℕ) : ZMod (p ^ nm.1)) = 1 := by
      have e1 : ((u1 % (p : ℤ) ^ nm.1 : ℤ) : ZMod (p ^ nm.1)) = (u1 : ZMod (p ^ nm.1)) := by
        have e2 : ((p : ℤ) ^ nm.1) = ((p ^ nm.1 : ℕ) : ℤ) := by push_cast; ring
        rw [e2, ZMod.intCast_mod]
      rw [e1]; exact hu1'
    exact ⟨_, Int.emod_nonneg _ hpn.ne', Int.emod_lt_of_pos _ hpn, h1, x_eq hp hco _ h1⟩
  choose ur hur0 hur1 hurinv hurx using hdata
  set κ : ℕ × ℕ → ℤ := fun nm => ⌊ν - θ * (q : ℝ) ^ nm.2 + φ * (p : ℝ) ^ nm.1 + 1 / 2⌋ with hκdef
  set T : ℕ × ℕ → ℤ := fun nm => (κ nm * ur nm) % (p : ℤ) ^ nm.1 with hTdef
  set α : ℕ × ℕ → ℝ := fun nm => (T nm + θ) / (p : ℝ) ^ nm.1 with hαdef
  set xt : ℕ × ℕ → ℝ := fun nm => (ur nm : ℝ) / (p : ℝ) ^ nm.1 with hxtdef
  set kk : ℕ × ℕ → ℤ := fun nm => ⌊G * α nm - Nz * xt nm + 1 / 2⌋ with hkkdef
  set good : Set (ℕ × ℕ) := {nm | K ≤ nm.1 ∧ K ≤ nm.2 ∧ nm.1 % τ = c0.1 ∧ nm.2 % τ = c0.2}
    with hgood
  -- what holds for a good pair
  have hfacts : ∀ nm ∈ good, (ν - θ * (q : ℝ) ^ nm.2 + φ * (p : ℝ) ^ nm.1 = κ nm) ∧
      (∃ U : ℤ, α nm - ν / ((p : ℝ) ^ nm.1 * (q : ℝ) ^ nm.2) = (U + φ) / (q : ℝ) ^ nm.2) ∧
      G * α nm - Nz * xt nm = kk nm := by
    rintro ⟨n, m⟩ ⟨hn, hm, hnc, hmc⟩
    obtain ⟨z, hz⟩ := hclass n m hn hm hnc hmc
    have hκz : κ (n, m) = z := by
      simp only [hκdef]
      rw [hz, Int.floor_eq_iff]
      constructor <;> linarith
    have hκR : ν - θ * (q : ℝ) ^ m + φ * (p : ℝ) ^ n = (κ (n, m) : ℝ) := by rw [hκz]; exact hz
    have hpn : (p : ℝ) ^ n ≠ 0 := pow_ne_zero _ hp0.ne'
    have hqmm : (q : ℝ) ^ m ≠ 0 := pow_ne_zero _ hq0.ne'
    have hpz : ((p : ZMod (p ^ n))) ^ n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    have hinv : (ur (n, m) : ZMod (p ^ n)) * (q : ZMod (p ^ n)) ^ m = 1 := by
      simpa using hurinv (n, m)
    have hTz : (T (n, m) : ZMod (p ^ n)) = (κ (n, m) : ZMod (p ^ n)) * (ur (n, m) : ZMod (p ^ n)) := by
      have e2 : ((p : ℤ) ^ n) = ((p ^ n : ℕ) : ℤ) := by push_cast; ring
      simp only [hTdef]
      rw [e2, ZMod.intCast_mod]
      push_cast
      ring
    have hTq : (((p ^ n : ℕ)) : ℤ) ∣ T (n, m) * (q : ℤ) ^ m - κ (n, m) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hTz]
      linear_combination (κ (n, m) : ZMod (p ^ n)) * hinv
    obtain ⟨U, hU⟩ := hTq
    have hUR : (T (n, m) : ℝ) * (q : ℝ) ^ m - κ (n, m) = (p : ℝ) ^ n * U := by exact_mod_cast hU
    refine ⟨hκR, ⟨U, ?_⟩, ?_⟩
    · have hν' : ν = κ (n, m) + θ * (q : ℝ) ^ m - φ * (p : ℝ) ^ n := by linarith
      simp only [hαdef]
      rw [div_sub_div _ _ hpn (mul_ne_zero hpn hqmm), div_eq_div_iff
        (mul_ne_zero hpn (mul_ne_zero hpn hqmm)) hqmm, hν']
      linear_combination ((p : ℝ) ^ n * (q : ℝ) ^ m) * hUR
    · have hNnm : (Nz : ℝ) = G * (κ (n, m) + θ * (q : ℝ) ^ m - φ * (p : ℝ) ^ n) := by
        rw [hNR]; congr 1; linarith
      have hNint : Nz = ((p : ℤ) - 1) * ((q : ℤ) - 1) * κ (n, m) + d * ((q : ℤ) - 1) * (q : ℤ) ^ m
          - e * ((p : ℤ) - 1) * (p : ℤ) ^ n := by
        have : (Nz : ℝ) = ((((p : ℤ) - 1) * ((q : ℤ) - 1) * κ (n, m)
            + d * ((q : ℤ) - 1) * (q : ℤ) ^ m - e * ((p : ℤ) - 1) * (p : ℤ) ^ n : ℤ) : ℝ) := by
          rw [hNnm, hG, hθ, hφ]
          push_cast
          field_simp
        exact_mod_cast this
      have hdiv : (((p ^ n : ℕ)) : ℤ) ∣ ((p : ℤ) - 1) * ((q : ℤ) - 1) * T (n, m)
          + d * ((q : ℤ) - 1) - Nz * ur (n, m) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hNint]
        push_cast
        rw [hTz, hpz]
        linear_combination (-((d : ZMod (p ^ n)) * ((q : ZMod (p ^ n)) - 1))) * hinv
      obtain ⟨w, hw⟩ := hdiv
      have hwR : ((p : ℝ) - 1) * ((q : ℝ) - 1) * T (n, m) + d * ((q : ℝ) - 1) - Nz * ur (n, m)
          = (p : ℝ) ^ n * w := by exact_mod_cast hw
      have hGα : G * α (n, m) - Nz * xt (n, m) = w := by
        have e1 : G * α (n, m) = (((p : ℝ) - 1) * ((q : ℝ) - 1) * T (n, m) + d * ((q : ℝ) - 1))
            / (p : ℝ) ^ n := by
          simp only [hαdef]
          rw [hG, hθ]
          field_simp
        have e2 : (Nz : ℝ) * xt (n, m) = (Nz : ℝ) * ur (n, m) / (p : ℝ) ^ n := by
          simp only [hxtdef]; ring
        rw [e1, e2, ← sub_div, div_eq_iff hpn]
        linear_combination hwR
      have hk : kk (n, m) = w := by
        simp only [hkkdef]
        rw [hGα, Int.floor_eq_iff]
        constructor <;> linarith
      rw [hk]; exact hGα
  -- sort by the index
  set R : ℤ := ⌈2 * G + |(Nz : ℝ)|⌉ + 1 with hRdef
  set Ks : Finset ℤ := Finset.Icc (-R) R with hKs
  have hkbound : ∀ nm ∈ good, kk nm ∈ Ks := by
    intro nm hnm
    obtain ⟨-, -, hk⟩ := hfacts nm hnm
    have hpn : (0 : ℝ) < (p : ℝ) ^ nm.1 := by positivity
    have hpn1 : (1 : ℝ) ≤ (p : ℝ) ^ nm.1 := one_le_pow₀ (by linarith)
    have hxt0 : 0 ≤ xt nm := div_nonneg (by exact_mod_cast hur0 nm) hpn.le
    have hxt1 : xt nm < 1 := by
      simp only [hxtdef]
      rw [div_lt_one hpn]; exact_mod_cast hur1 nm
    have hT0 : 0 ≤ T nm := Int.emod_nonneg _ (by positivity)
    have hT1 : T nm ≤ (p : ℤ) ^ nm.1 - 1 := by
      have := Int.emod_lt_of_pos (κ nm * ur nm) (show (0 : ℤ) < (p : ℤ) ^ nm.1 by positivity)
      simp only [hTdef]; omega
    have hα0 : 0 ≤ α nm := div_nonneg (add_nonneg (by exact_mod_cast hT0) hθ0) hpn.le
    have hα2 : α nm ≤ 2 := by
      simp only [hαdef]
      rw [div_le_iff₀ hpn]
      have : (T nm : ℝ) ≤ (p : ℝ) ^ nm.1 - 1 := by exact_mod_cast hT1
      linarith
    have habs : |(kk nm : ℝ)| ≤ 2 * G + |(Nz : ℝ)| := by
      rw [← hk]
      have h1 : |G * α nm| ≤ 2 * G := by
        rw [abs_of_nonneg (mul_nonneg hG0.le hα0)]
        nlinarith
      have h2 : |(Nz : ℝ) * xt nm| ≤ |(Nz : ℝ)| := by
        rw [abs_mul, abs_of_nonneg hxt0]
        exact mul_le_of_le_one_right (abs_nonneg _) hxt1.le
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    have h3 : |(kk nm : ℝ)| ≤ (R : ℝ) := by
      refine habs.trans ?_
      rw [hRdef]
      push_cast
      linarith [Int.le_ceil (2 * G + |(Nz : ℝ)|)]
    exact Finset.mem_Icc.2 (abs_le.1 (by exact_mod_cast h3))
  set F : Filter (ℕ × ℕ) := atTop ⊓ 𝓟 (cls τ c0) with hF
  have hgoodev : ∀ᶠ nm in F, nm ∈ good := by
    have h1 : ∀ᶠ nm : ℕ × ℕ in F, K ≤ nm.1 ∧ K ≤ nm.2 := by
      refine mem_inf_of_left ?_
      filter_upwards [eventually_ge_atTop ((K, K) : ℕ × ℕ)] with nm hnm
      exact Prod.le_def.1 hnm
    have h2 : ∀ᶠ nm : ℕ × ℕ in F, nm ∈ cls τ c0 := mem_inf_of_right (mem_principal_self _)
    filter_upwards [h1, h2] with nm a b
    exact ⟨a.1, a.2, b.1, b.2⟩
  set W : Set ℝ := Icc (δ0 - η / 2) (δ0 + η / 2) with hW
  set E : ℤ → Set UnitAddCircle := fun k =>
    {z | ∃ t ∈ W, MapClusterPt (z, t) (F ⊓ 𝓟 {nm | kk nm = k}) (TwoPrimesTwoDichotomy.f p q)}
    with hE
  have hcover : (univ : Set UnitAddCircle) ⊆ ⋃ k ∈ Ks, E k := by
    intro z _
    have hz : z ∈ Λc p q τ c0 W := by rw [hΛ]; exact mem_univ _
    obtain ⟨t, ht, hcl⟩ := hz
    have hcov : ∀ᶠ nm in F, ∃ k ∈ Ks, nm ∈ {nm | kk nm = k} := by
      filter_upwards [hgoodev] with nm hnm
      exact ⟨kk nm, hkbound nm hnm, rfl⟩
    obtain ⟨k, hk, hcl'⟩ := cluster_split Ks (fun k => {nm | kk nm = k}) hcov hcl
    exact mem_biUnion hk ⟨t, ht, hcl'⟩
  obtain ⟨k, -, hint⟩ := finite_cover_interior Ks E
    (fun k _ => isClosed_limits _ _ isCompact_Icc) isOpen_univ univ_nonempty hcover
  -- an interval in the interior, away from 0
  obtain ⟨t0, r, hr, hr0, hr1, hmemE⟩ : ∃ t0 r : ℝ, 0 < r ∧ 0 ≤ t0 - r ∧ t0 + r ≤ 1 ∧
      ∀ s : ℝ, |s - t0| < r → (s : UnitAddCircle) ∈ E k := by
    obtain ⟨z0, hz0⟩ := hint
    obtain ⟨s0, rfl⟩ := QuotientAddGroup.mk_surjective z0
    have hU' : IsOpen ((fun s : ℝ => (s : UnitAddCircle)) ⁻¹' interior (E k)) :=
      isOpen_interior.preimage (AddCircle.continuous_mk' 1)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU' s0 hz0
    -- move into (0,1) and avoid the end points
    set f0 : ℝ := Int.fract s0 with hf0
    have hf00 : 0 ≤ f0 := Int.fract_nonneg _
    have hf01 : f0 < 1 := Int.fract_lt_one _
    set s1 : ℝ := f0 + min (ε / 2) ((1 - f0) / 2) with hs1
    have hm0 : 0 < min (ε / 2) ((1 - f0) / 2) := lt_min (by linarith) (by linarith)
    have hm1 := min_le_left (ε / 2) ((1 - f0) / 2)
    have hm2 := min_le_right (ε / 2) ((1 - f0) / 2)
    set r : ℝ := min (min (s1 / 2) ((1 - s1) / 2)) ((ε - min (ε / 2) ((1 - f0) / 2)) / 2) with hr
    have hs10 : 0 < s1 := by rw [hs1]; linarith
    have hs11 : s1 < 1 := by rw [hs1]; linarith
    have hr0 : 0 < r := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    have hra : r ≤ s1 / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hrb : r ≤ (1 - s1) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hrc : r ≤ (ε - min (ε / 2) ((1 - f0) / 2)) / 2 := min_le_right _ _
    refine ⟨s1, r, hr0, by linarith, by linarith, fun s hs => ?_⟩
    have hmem : (s - f0 + s0 : ℝ) ∈ Metric.ball s0 ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_right]
      have h1 : |s - f0| ≤ |s - s1| + |s1 - f0| := abs_sub_le _ _ _
      have h2 : |s1 - f0| = min (ε / 2) ((1 - f0) / 2) := by
        rw [hs1, add_sub_cancel_left, abs_of_pos hm0]
      linarith
    have h3 := interior_subset (hball hmem)
    have e : ((s - f0 + s0 : ℝ) : UnitAddCircle) = (s : UnitAddCircle) := by
      have e1 : (s - f0 + s0 : ℝ) = s + (⌊s0⌋ : ℝ) := by
        rw [hf0, Int.fract]; ring
      rw [e1, AddCircle.coe_add, coe_int_zero, add_zero]
    change ((s - f0 + s0 : ℝ) : UnitAddCircle) ∈ E k at h3
    rwa [e] at h3
  -- the interval V where the numbers α are dense
  set V : Set ℝ := (fun a : ℝ => (G * a - k) / Nz) ⁻¹' Metric.ball t0 r with hV
  have hVo : IsOpen V := Metric.isOpen_ball.preimage (by fun_prop)
  have hVne : V.Nonempty := by
    refine ⟨(Nz * t0 + k) / G, ?_⟩
    have e : (G * ((Nz * t0 + k) / G) - k) / Nz = t0 := by
      have := hNpos.ne'
      field_simp
      ring
    rw [hV, mem_preimage, e]
    exact Metric.mem_ball_self hr
  set L1 : ℕ → ℝ := fun n => 1 / (p : ℝ) ^ (2 * n + 1) with hL1
  set L2 : ℕ → ℝ := fun m => 1 / (q : ℝ) ^ (2 * m + 1) with hL2
  set β : ℕ × ℕ → ℝ := fun nm => α nm - ν / ((p : ℝ) ^ nm.1 * (q : ℝ) ^ nm.2) with hβ
  set lo : ℕ × ℕ → ℝ := fun nm => max (α nm - θ * L1 nm.1) (β nm - φ * L2 nm.2) with hlo
  set hi : ℕ × ℕ → ℝ := fun nm => min (α nm + (1 - θ) * L1 nm.1) (β nm + (1 - φ) * L2 nm.2) with hhi
  set U : ℕ → Set ℝ := fun N0 => ⋃ nm ∈ {nm : ℕ × ℕ | nm ∈ good ∧ N0 ≤ nm.1 ∧
    |TwoPrimesTwoDichotomy.δ p q nm.1 nm.2 - δ0| ≤ η}, Ioo (lo nm) (hi nm) with hU
  have hUo : ∀ N0, IsOpen (U N0) := fun N0 => isOpen_biUnion (fun _ _ => isOpen_Ioo)
  -- numbers of these intervals have no change
  have hnochange : ∀ (N0 : ℕ) (ξ : ℝ), (N0 : ℝ) / A ≤ (N0 : ℝ) / A → ∀ N1 : ℕ,
      (N0 : ℝ) / A ≤ N1 → ξ ∈ U N1 → ∃ Y : ℝ, (N0 : ℝ) ≤ Y ∧ NoChange p ξ Y ∧ NoChange q ξ Y := by
    intro N0 ξ _ N1 hN1 hξ
    obtain ⟨nm, ⟨hg, hnN, hδ⟩, hI⟩ := mem_iUnion₂.1 hξ
    obtain ⟨-, ⟨Uz, hUz⟩, -⟩ := hfacts nm hg
    obtain ⟨n, m⟩ := nm
    simp only at hnN hδ
    set Y : ℝ := (n + u) * A with hY
    set t := TwoPrimesTwoDichotomy.δ p q n m with ht
    obtain ⟨hv'0, hv'1, -⟩ := hηwin t hδ
    set v' : ℝ := (t + u * A) / B with hv'
    have hYq : Y = (m + v') * B := by
      have e1 : v' * B = t + u * A := by rw [hv']; field_simp
      have e2 : t = n * A - m * B := rfl
      rw [hY]
      linarith [e1, e2, show (n + u) * A = n * A + u * A by ring,
        show (m + v') * B = m * B + v' * B by ring]
    have hNY : (N0 : ℝ) ≤ Y := by
      have h1 : (N0 : ℝ) ≤ n * A := by
        have h2 : (N0 : ℝ) / A ≤ n := le_trans hN1 (by exact_mod_cast hnN)
        rwa [div_le_iff₀ hLp] at h2
      have h3 : (0 : ℝ) ≤ u * A := mul_nonneg hu0.le hLp.le
      rw [hY, add_mul]; linarith
    have hnc : ∀ (l nn e' : ℕ) (T' : ℤ) (w : ℝ), 2 ≤ l → e' ≤ l - 1 → 0 < w → w < 1 / 2 →
        Y = (nn + w) * Real.log l →
        (T' + (e' : ℝ) / ((l : ℝ) - 1)) / (l : ℝ) ^ nn
          - (e' : ℝ) / ((l : ℝ) - 1) / (l : ℝ) ^ (2 * nn + 1) < ξ →
        ξ < (T' + (e' : ℝ) / ((l : ℝ) - 1)) / (l : ℝ) ^ nn
          + (1 - (e' : ℝ) / ((l : ℝ) - 1)) / (l : ℝ) ^ (2 * nn + 1) → NoChange l ξ Y := by
      intro l nn e' T' w hl he' hw0 hw1 hYl h1 h2 k' hk1 hk2
      have hL : 0 < Real.log l := Real.log_pos (by exact_mod_cast (by omega : 1 < l))
      have a1 : nn < k' := by
        have h3 : (nn : ℝ) * Real.log l < k' * Real.log l := by
          have h4 : (0 : ℝ) < w * Real.log l := mul_pos hw0 hL
          rw [hYl, add_mul] at hk1; linarith
        exact_mod_cast lt_of_mul_lt_mul_right h3 hL.le
      have a2 : k' < 2 * nn + 1 := by
        have h3 : (k' : ℝ) * Real.log l < ((2 * nn + 1 : ℕ) : ℝ) * Real.log l := by
          have h4 : w * Real.log l < 1 / 2 * Real.log l := mul_lt_mul_of_pos_right hw1 hL
          rw [hYl] at hk2
          push_cast
          nlinarith
        exact_mod_cast lt_of_mul_lt_mul_right h3 hL.le
      have hM : nn ≤ 2 * nn + 1 := by omega
      rw [digits_const hl he' hM T' ξ h1.le h2 a1 (by omega),
        digits_const hl he' hM T' ξ h1.le h2 (by omega : nn < k' + 1) (by omega)]
    have hlo1 := lt_of_le_of_lt (le_max_left _ _) hI.1
    have hlo2 := lt_of_le_of_lt (le_max_right _ _) hI.1
    have hhi1 := lt_of_lt_of_le hI.2 (min_le_left _ _)
    have hhi2 := lt_of_lt_of_le hI.2 (min_le_right _ _)
    simp only [hL1, hL2, mul_one_div] at hlo1 hlo2 hhi1 hhi2
    refine ⟨Y, hNY, hnc p n d (T (n, m)) u hp hdp hu0 hu1 hY hlo1 hhi1,
      hnc q m e Uz v' hq heq hv'0 hv'1 hYq ?_ ?_⟩
    · have : β (n, m) = (Uz + φ) / (q : ℝ) ^ m := hUz
      rw [this] at hlo2; exact hlo2
    · have : β (n, m) = (Uz + φ) / (q : ℝ) ^ m := hUz
      rw [this] at hhi2; exact hhi2
  -- density in V
  have hUd : ∀ (N0 : ℕ) (O : Set ℝ), IsOpen O → O ⊆ V → O.Nonempty → (O ∩ U N0).Nonempty := by
    intro N0 O hO hOV ⟨a, ha⟩
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hO a ha
    set ta : ℝ := (G * a - k) / Nz with hta
    have htaB : ta ∈ Metric.ball t0 r := hOV ha
    rw [Metric.mem_ball, Real.dist_eq] at htaB
    set σ : ℝ := min (r - |ta - t0|) (ρ / 4 * G / Nz) with hσ
    have hσ0 : 0 < σ := lt_min (by linarith) (div_pos (mul_pos (by linarith) hG0) hNpos)
    have hmem : (ta : UnitAddCircle) ∈ E k := hmemE ta htaB
    obtain ⟨τ0, hτ0, hcl⟩ := hmem
    set O1 : Set UnitAddCircle := (fun s : ℝ => (s : UnitAddCircle)) '' Metric.ball ta σ with hO1
    have hO1o : IsOpen O1 := QuotientAddGroup.isOpenMap_coe _ Metric.isOpen_ball
    have hnhds : O1 ×ˢ Ioo (δ0 - η) (δ0 + η) ∈ 𝓝 ((ta : UnitAddCircle), τ0) :=
      prod_mem_nhds (hO1o.mem_nhds ⟨ta, Metric.mem_ball_self hσ0, rfl⟩)
        (Ioo_mem_nhds (by linarith [hτ0.1]) (by linarith [hτ0.2]))
    have hfreq := hcl.frequently hnhds
    -- large n
    have hlarge : ∀ᶠ nm : ℕ × ℕ in atTop, N0 ≤ nm.1 ∧ L1 nm.1 < ρ / 2 := by
      have h1 : Tendsto (fun n : ℕ => L1 n) atTop (𝓝 0) := by
        have h2 : Tendsto (fun n : ℕ => (p : ℝ) ^ (2 * n + 1)) atTop atTop := by
          refine (tendsto_pow_atTop_atTop_of_one_lt (by linarith : (1 : ℝ) < p)).comp ?_
          exact tendsto_atTop_mono (fun n => show n ≤ 2 * n + 1 by omega) tendsto_id
        refine h2.inv_tendsto_atTop.congr (fun n => ?_)
        simp only [hL1, one_div, Pi.inv_apply]
      have h3 : ∀ᶠ n : ℕ in atTop, N0 ≤ n ∧ L1 n < ρ / 2 :=
        (eventually_ge_atTop N0).and (h1.eventually (gt_mem_nhds (by linarith)))
      have h4 : Tendsto (fun nm : ℕ × ℕ => nm.1) atTop atTop := by
        rw [← prod_atTop_atTop_eq]; exact tendsto_fst
      exact h4.eventually h3
    have hev : ∀ᶠ nm in F ⊓ 𝓟 {nm | kk nm = k},
        nm ∈ good ∧ kk nm = k ∧ N0 ≤ nm.1 ∧ L1 nm.1 < ρ / 2 := by
      have h1 : ∀ᶠ nm in F ⊓ 𝓟 {nm | kk nm = k}, nm ∈ good := hgoodev.filter_mono inf_le_left
      have h2 : ∀ᶠ nm in F ⊓ 𝓟 {nm | kk nm = k}, kk nm = k :=
        mem_inf_of_right (mem_principal_self _)
      have h3 : ∀ᶠ nm in F ⊓ 𝓟 {nm | kk nm = k}, N0 ≤ nm.1 ∧ L1 nm.1 < ρ / 2 :=
        hlarge.filter_mono (le_trans inf_le_left inf_le_left)
      filter_upwards [h1, h2, h3] with nm a b c
      exact ⟨a, b, c⟩
    obtain ⟨nm, hf, hg, hk, hnN, hsmall⟩ := (hfreq.and_eventually hev).exists
    obtain ⟨hxO, hdel⟩ := hf
    obtain ⟨-, -, hkk⟩ := hfacts nm hg
    obtain ⟨s, hs, hse⟩ := hxO
    have hpn : (0 : ℝ) < (p : ℝ) ^ nm.1 := by positivity
    have hxt0 : 0 ≤ xt nm := div_nonneg (by exact_mod_cast hur0 nm) hpn.le
    have hxt1 : xt nm < 1 := by
      simp only [hxtdef]
      rw [div_lt_one hpn]; exact_mod_cast hur1 nm
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have hsr : |s - t0| < r := by
      have h1 : |s - t0| ≤ |s - ta| + |ta - t0| := abs_sub_le _ _ _
      have h2 := min_le_left (r - |ta - t0|) (ρ / 4 * G / Nz)
      linarith
    rw [abs_lt] at hsr
    have hsx : s = xt nm := by
      have hcoe : (s : UnitAddCircle) = (xt nm : UnitAddCircle) := by
        exact hse.trans (hurx nm)
      have hsI : s ∈ Ico (0 : ℝ) (0 + 1) := ⟨by linarith [hsr.1], by linarith [hsr.2]⟩
      have hxI : xt nm ∈ Ico (0 : ℝ) (0 + 1) := ⟨hxt0, by linarith⟩
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico hsI hxI).1 hcoe
    have hαa : |α nm - a| < ρ / 2 := by
      have e1 : α nm - a = (Nz : ℝ) * (xt nm - ta) / G := by
        have h1 : G * α nm = Nz * xt nm + k := by rw [← hk]; linarith
        have h2 : G * a = Nz * ta + k := by
          have := hNpos.ne'
          rw [hta]; field_simp; ring
        rw [eq_div_iff hG0.ne']
        linear_combination h1 - h2
      rw [e1, abs_div, abs_mul, abs_of_pos hNpos, abs_of_pos hG0, div_lt_iff₀ hG0]
      have h3 : |xt nm - ta| < ρ / 4 * G / Nz := by
        rw [← hsx]
        exact lt_of_lt_of_le hs (min_le_right _ _)
      rw [lt_div_iff₀ hNpos] at h3
      nlinarith
    have hδ : |TwoPrimesTwoDichotomy.δ p q nm.1 nm.2 - δ0| ≤ η := by
      have h1 : δ0 - η < TwoPrimesTwoDichotomy.δ p q nm.1 nm.2 := hdel.1
      have h2 : TwoPrimesTwoDichotomy.δ p q nm.1 nm.2 < δ0 + η := hdel.2
      rw [abs_le]; constructor <;> linarith
    -- the two intervals meet
    obtain ⟨hv'0, hv'1, hlt'⟩ := hηwin _ hδ
    set t := TwoPrimesTwoDichotomy.δ p q nm.1 nm.2 with ht
    set v' : ℝ := (t + u * A) / B with hv'
    have hmeet : ν / ((p : ℝ) ^ nm.1 * (q : ℝ) ^ nm.2) < θ * L1 nm.1 + (1 - φ) * L2 nm.2 := by
      set Y : ℝ := (nm.1 + u) * A with hY
      have hYq : Y = (nm.2 + v') * B := by
        have e1 : v' * B = t + u * A := by rw [hv']; field_simp
        have e2 : t = nm.1 * A - nm.2 * B := rfl
        rw [hY]
        linarith [e1, e2, show (nm.1 + u) * A = nm.1 * A + u * A by ring,
          show (nm.2 + v') * B = nm.2 * B + v' * B by ring]
      have powp : ∀ j : ℕ, (p : ℝ) ^ j = Real.exp (j * A) := by
        intro j; rw [hAdef, Real.exp_nat_mul, Real.exp_log hp0]
      have powq : ∀ j : ℕ, (q : ℝ) ^ j = Real.exp (j * B) := by
        intro j; rw [hBdef, Real.exp_nat_mul, Real.exp_log hq0]
      have l1 : Real.exp (2 * Y) * L1 nm.1 = Real.exp ((2 * u - 1) * A) := by
        simp only [hL1]
        rw [powp, mul_one_div, ← Real.exp_sub]
        congr 1; rw [hY]; push_cast; ring
      have l2 : Real.exp (2 * Y) * L2 nm.2 = Real.exp ((2 * v' - 1) * B) := by
        simp only [hL2]
        rw [powq, mul_one_div, ← Real.exp_sub]
        congr 1; rw [hYq]; push_cast; ring
      have l3 : Real.exp (2 * Y) * (ν / ((p : ℝ) ^ nm.1 * (q : ℝ) ^ nm.2))
          = ν * Real.exp (u * A + v' * B) := by
        rw [powp, powq, ← Real.exp_add, mul_div_assoc', mul_comm (Real.exp (2 * Y)), mul_div_assoc,
          ← Real.exp_sub]
        congr 2
        have : 2 * Y = (nm.1 + u) * A + (nm.2 + v') * B := by rw [← hY, ← hYq]; ring
        rw [this]; ring
      have h5 : Real.exp (2 * Y) * (ν / ((p : ℝ) ^ nm.1 * (q : ℝ) ^ nm.2))
          < Real.exp (2 * Y) * (θ * L1 nm.1 + (1 - φ) * L2 nm.2) := by
        have r : Real.exp (2 * Y) * (θ * L1 nm.1 + (1 - φ) * L2 nm.2)
            = θ * (Real.exp (2 * Y) * L1 nm.1) + (1 - φ) * (Real.exp (2 * Y) * L2 nm.2) := by ring
        rw [l3, r, l1, l2]
        exact hlt'
      exact lt_of_mul_lt_mul_left h5 (Real.exp_pos _).le
    have hL1pos : 0 < L1 nm.1 := by simp only [hL1]; positivity
    have hL2pos : 0 < L2 nm.2 := by simp only [hL2]; positivity
    have hDpos : 0 < ν / ((p : ℝ) ^ nm.1 * (q : ℝ) ^ nm.2) := div_pos hν0 (by positivity)
    have hlohi : lo nm < hi nm := by
      have b1 : β nm = α nm - ν / ((p : ℝ) ^ nm.1 * (q : ℝ) ^ nm.2) := rfl
      have s1 : 0 ≤ θ * L1 nm.1 := mul_nonneg hθ0 hL1pos.le
      have s2 : 0 ≤ (1 - φ) * L2 nm.2 := mul_nonneg (by linarith) hL2pos.le
      have s3 : 0 ≤ φ * L2 nm.2 := mul_nonneg hφ0 hL2pos.le
      have s4 : 0 ≤ (1 - θ) * L1 nm.1 := mul_nonneg (by linarith) hL1pos.le
      have s5 : θ * L1 nm.1 + (1 - θ) * L1 nm.1 = L1 nm.1 := by ring
      have s6 : φ * L2 nm.2 + (1 - φ) * L2 nm.2 = L2 nm.2 := by ring
      simp only [hlo, hhi]
      refine max_lt (lt_min ?_ ?_) (lt_min ?_ ?_)
      · linarith
      · rw [b1]; linarith
      · rw [b1]; linarith
      · rw [b1]; linarith
    set ξ : ℝ := (lo nm + hi nm) / 2 with hξ
    have hξI : ξ ∈ Ioo (lo nm) (hi nm) := ⟨by rw [hξ]; linarith, by rw [hξ]; linarith⟩
    refine ⟨ξ, hball ?_, mem_iUnion₂.2 ⟨nm, ⟨hg, hnN, hδ⟩, hξI⟩⟩
    have h1 : α nm - L1 nm.1 ≤ ξ := by
      have : α nm - θ * L1 nm.1 ≤ lo nm := le_max_left _ _
      have h2 : θ * L1 nm.1 ≤ L1 nm.1 := mul_le_of_le_one_left hL1pos.le hθ1
      linarith [hξI.1]
    have h2 : ξ ≤ α nm + L1 nm.1 := by
      have : hi nm ≤ α nm + (1 - θ) * L1 nm.1 := min_le_left _ _
      have h3 : (1 - θ) * L1 nm.1 ≤ L1 nm.1 := mul_le_of_le_one_left hL1pos.le (by linarith)
      linarith [hξI.2]
    rw [Metric.mem_ball, Real.dist_eq]
    rw [abs_lt] at hαa ⊢
    constructor <;> linarith [hαa.1, hαa.2]
  -- Baire
  intro hmeag
  have hres1 : ∀ᶠ ξ in residual ℝ, ¬ (Irrational ξ ∧ ∀ N : ℕ, ∃ Y : ℝ, (N : ℝ) ≤ Y ∧
      NoChange p ξ Y ∧ NoChange q ξ Y) := hmeag
  have hres2 : ∀ᶠ ξ in residual ℝ, Irrational ξ := eventually_residual_irrational
  have hres3 : ∀ᶠ ξ in residual ℝ, ∀ N0 : ℕ, ξ ∈ U N0 ∪ (closure V)ᶜ := by
    rw [eventually_countable_forall]
    intro N0
    refine residual_of_dense_open ((hUo N0).union isClosed_closure.isOpen_compl) ?_
    rw [dense_iff_inter_open]
    intro O hO hOne
    by_cases h : (O ∩ V).Nonempty
    · obtain ⟨y, hy1, hy2⟩ := hUd N0 (O ∩ V) (hO.inter hVo) inter_subset_right h
      exact ⟨y, hy1.1, Or.inl hy2⟩
    · obtain ⟨y, hy⟩ := hOne
      refine ⟨y, hy, Or.inr (fun hc => ?_)⟩
      obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hc O hO hy
      exact h ⟨w, hw1, hw2⟩
  have hdense := dense_of_mem_residual ((hres1.and (hres2.and hres3)))
  obtain ⟨ξ, hξV, h1, h2, h3⟩ := hdense.inter_open_nonempty V hVo hVne
  apply h1
  refine ⟨h2, fun N => ?_⟩
  obtain ⟨N1, hN1⟩ := exists_nat_gt ((N : ℝ) / A)
  have hmemU : ξ ∈ U N1 := by
    rcases h3 N1 with h | h
    · exact h
    · exact absurd (subset_closure hξV) h
  exact hnochange N ξ le_rfl N1 hN1.le hmemU

end TwoPrimesTwoExact
