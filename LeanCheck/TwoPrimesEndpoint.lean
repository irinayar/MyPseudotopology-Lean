import LeanCheck.TwoPrimesSharp

/-!
# What happens at the ratio 2

For coprime bases `p`, `q`; the position of the index `k` of the base `l` is `k log l`.

* `one_mark_sharp`: every irrational has, in every late window `(Y, 2Y + C]` with
  `C = log((p+q)(p-1)(q-1))`, a mark (elementary).
* `FurstenbergTimes`: Furstenberg's theorem (H. Furstenberg, Math. Systems Theory 1 (1967)):
  a closed subset of the circle invariant under `×p` and `×q` is finite or the whole circle.
  It is a **hypothesis** here.
* `dense_inverse_points`: hence the points `u/p^n`, `u q^m ≡ 1 mod p^n`, with `n log p` and
  `m log q` at bounded distance (the bound depending on the interval) are dense.
* `generic_endpoint`: hence for every `g → ∞` a generic real number has arbitrarily late windows
  `(Y, 2Y - g Y]` with no non-zero digit and no digit change in either base.
-/

namespace TwoPrimesEndpoint

open Finset Real Filter TwoPrimesDigits TwoPrimesSharp

/-! ## Just above 2Y there is always a mark -/

/-- **One mark in every late window `(Y, 2Y + C]`.** -/
theorem one_mark_sharp {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q) {ξ C : ℝ}
    (hξ : Irrational ξ) {α β : ℕ → ℚ} (hα : Approx p ξ α) (hβ : Approx q ξ β)
    (hC : C = log (((p : ℝ) + q) * (((p : ℝ) - 1) * ((q : ℝ) - 1)))) :
    ∃ Y1 : ℝ, 0 < Y1 ∧ ∀ Y, Y1 ≤ Y →
      1 ≤ (marksIn p α Y (2 * Y + C)).card + (marksIn q β Y (2 * Y + C)).card := by
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set G : ℝ := ((p : ℝ) - 1) * ((q : ℝ) - 1) with hG
  have hG1 : 1 ≤ G := by
    have h1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have h2 : (1 : ℝ) ≤ (q : ℝ) - 1 := by linarith
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hG0 : 0 < G := by linarith
  obtain ⟨δ, hδ, hdist⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℤ, δ ≤ |ξ - z / G| := by
    set k : ℕ := (p - 1) * (q - 1) with hk
    have hkG : (k : ℝ) = G := by
      rw [hk, hG]
      push_cast [Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_sub (show 1 ≤ q by omega)]
      ring
    have hk0 : k ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
    have hirr : Irrational (ξ * k) := hξ.mul_natCast hk0
    have hpos : 0 < |ξ * k - round (ξ * k)| :=
      abs_pos.mpr (sub_ne_zero.mpr (hirr.ne_int _))
    refine ⟨|ξ * k - round (ξ * k)| / G, div_pos hpos hG0, fun z => ?_⟩
    have e : ξ - z / G = (ξ * k - z) / G := by rw [hkG]; field_simp
    rw [e, abs_div, abs_of_pos hG0]
    exact div_le_div_of_nonneg_right (round_le _ _) hG0.le
  set qq : ℝ := (p : ℝ) + q with hqq
  have hqq0 : 0 < qq := by positivity
  have hC0 : 0 ≤ C := by
    rw [hC]
    exact log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) hG1)
  have hCe : exp C = qq * G := by rw [hC, exp_log (mul_pos hqq0 hG0)]
  set B : ℝ := log (qq / δ) with hB
  set Y1 : ℝ := |B| + 1 with hY1
  have hY1pos : 0 < Y1 := by
    have := abs_nonneg B
    linarith
  refine ⟨Y1, hY1pos, fun Y hY => ?_⟩
  have hY0 : 0 < Y := lt_of_lt_of_le hY1pos hY
  have hBY : |B| < Y := by linarith
  by_contra hcon
  rw [not_le, Nat.lt_one_iff, Nat.add_eq_zero_iff, card_eq_zero, card_eq_zero] at hcon
  set d : ℝ := 2 * Y + C with hd
  have hYd : Y ≤ d := by linarith
  have hd0 : 0 ≤ d := le_trans hY0.le hYd
  have free : ∀ (l : ℕ) (hl : 2 ≤ l) (γ : ℕ → ℚ) (hγ : Approx l ξ γ),
      marksIn l γ Y d = ∅ → |ξ - (γ ⌊Y / log l⌋₊ : ℝ)| < l * exp (-d) := by
    intro l hl γ hγ hem
    refine free_close hl hγ hY0.le hYd (fun n hn h1 h2 => ?_)
    by_contra hne
    have : n ∈ marksIn l γ Y d := (mem_marksIn hl hd0).mpr ⟨hn, hne, h1, h2⟩
    rw [hem] at this
    exact absurd this (notMem_empty n)
  have e1 := free p hp α hα hcon.1
  have e2 := free q hq β hβ hcon.2
  set n := ⌊Y / log p⌋₊ with hn
  set m := ⌊Y / log q⌋₊ with hm
  have pn : (p : ℝ) ^ n ≤ exp Y := (floor_pos_bounds hp hY0.le).2.2
  have qm : (q : ℝ) ^ m ≤ exp Y := (floor_pos_bounds hq hY0.le).2.2
  obtain ⟨r, hr⟩ := hα.num n
  obtain ⟨s, hs⟩ := hβ.num m
  obtain ⟨N, hN⟩ := anchor_int hp hq hr hs
  have hNr : (N : ℝ) = G * (p : ℝ) ^ n * (q : ℝ) ^ m * ((α n : ℝ) - (β m : ℝ)) := by
    have := congrArg (fun t : ℚ => (t : ℝ)) hN
    push_cast at this
    rw [this, hG]
  have hdiff : |(α n : ℝ) - (β m : ℝ)| < qq * exp (-d) := by
    have : (α n : ℝ) - (β m : ℝ) = (ξ - (β m : ℝ)) - (ξ - (α n : ℝ)) := by ring
    rw [this]
    refine lt_of_le_of_lt (abs_sub _ _) ?_
    rw [hqq]
    linarith
  have hN0 : N = 0 := by
    have hlt : |(N : ℝ)| < 1 := by
      have hGpq : 0 < G * (p : ℝ) ^ n * (q : ℝ) ^ m := by positivity
      rw [hNr, abs_mul, abs_of_pos hGpq]
      have h1 : G * (p : ℝ) ^ n * (q : ℝ) ^ m ≤ G * exp Y * exp Y := by gcongr
      have h2 : G * exp Y * exp Y * (qq * exp (-d)) = 1 := by
        have e : exp Y * exp Y * exp C = exp d := by
          rw [← exp_add, ← exp_add, hd]; ring_nf
        calc G * exp Y * exp Y * (qq * exp (-d))
            = (exp Y * exp Y * (qq * G)) * exp (-d) := by ring
          _ = exp d * exp (-d) := by rw [← hCe, e]
          _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      calc G * (p : ℝ) ^ n * (q : ℝ) ^ m * |(α n : ℝ) - (β m : ℝ)|
          ≤ G * exp Y * exp Y * |(α n : ℝ) - (β m : ℝ)| :=
            mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ < G * exp Y * exp Y * (qq * exp (-d)) := mul_lt_mul_of_pos_left hdiff (by positivity)
        _ = 1 := h2
    have : |N| < 1 := by exact_mod_cast hlt
    exact Int.abs_lt_one_iff.mp this
  have heq : α n = β m := by
    rw [hN0, Int.cast_zero] at hN
    have h : ((p : ℚ) - 1) * ((q : ℚ) - 1) * (p : ℚ) ^ n * (q : ℚ) ^ m ≠ 0 := by
      have a1 : (2 : ℚ) ≤ p := by exact_mod_cast hp
      have a2 : (2 : ℚ) ≤ q := by exact_mod_cast hq
      have b1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
      have b2 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
      have b3 : (0 : ℚ) < p := by linarith
      have b4 : (0 : ℚ) < q := by linarith
      exact (by positivity : (0 : ℚ) < _).ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hN.symm).resolve_left h)
  obtain ⟨z, hz⟩ := common_value hp hq hpq hr (heq ▸ hs)
  have hzr : (α n : ℝ) = z / G := by
    have := congrArg (fun t : ℚ => (t : ℝ)) hz
    push_cast at this
    rw [this, hG]
  have h1 := hdist z
  rw [← hzr] at h1
  have h2 : (p : ℝ) * exp (-d) < δ := by
    have h3 : B < d := lt_of_le_of_lt (le_abs_self _) (lt_of_lt_of_le hBY hYd)
    have h4 : qq / δ < exp d := by
      rw [← exp_log (div_pos hqq0 hδ), ← hB]
      exact exp_lt_exp.mpr h3
    have h5 : (p : ℝ) < δ * exp d := by
      rw [div_lt_iff₀ hδ, mul_comm] at h4
      have : (p : ℝ) ≤ qq := by
        rw [hqq]
        have : (0 : ℝ) ≤ q := Nat.cast_nonneg _
        linarith
      linarith
    rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
    exact h5
  linarith

/-! ## Furstenberg's theorem and the inverse points -/

/-- **Furstenberg's theorem** (a hypothesis): a closed subset of the circle which `×p` and `×q`
map into itself is finite or the whole circle. -/
def FurstenbergTimes (p q : ℕ) : Prop :=
  ∀ F : Set (AddCircle (1 : ℝ)), IsClosed F → (∀ y ∈ F, p • y ∈ F) → (∀ y ∈ F, q • y ∈ F) →
    F.Finite ∨ F = Set.univ

/-- A solution `u` of `u q^m ≡ 1 (mod p^n)`. -/
def inv (p q n m : ℕ) : ℤ := Nat.gcdA (q ^ m) (p ^ n)

/-- The complementary coefficient. -/
def cof (p q n m : ℕ) : ℤ := Nat.gcdB (q ^ m) (p ^ n)

lemma bezout {p q : ℕ} (hpq : Nat.Coprime p q) (n m : ℕ) :
    inv p q n m * (q : ℤ) ^ m + cof p q n m * (p : ℤ) ^ n = 1 := by
  have h := Nat.gcd_eq_gcd_ab (q ^ m) (p ^ n)
  have h1 : Nat.gcd (q ^ m) (p ^ n) = 1 := (Nat.Coprime.pow m n hpq.symm).gcd_eq_one
  rw [h1] at h
  push_cast at h
  unfold inv cof
  linear_combination -h

/-- The point `u/p^n` of the circle. -/
noncomputable def pt (p q n m : ℕ) : AddCircle (1 : ℝ) :=
  (((inv p q n m : ℝ) / (p : ℝ) ^ n : ℝ) : AddCircle (1 : ℝ))

lemma coe_eq {a b : ℝ} (k : ℤ) (h : a - b = k) :
    ((a : ℝ) : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ)) := by
  have : ((a - b : ℝ) : AddCircle (1 : ℝ)) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨k, by rw [zsmul_eq_mul, mul_one, h]⟩
  rwa [AddCircle.coe_sub, sub_eq_zero] at this

lemma exists_int_of_coe_eq {a b : ℝ} (h : (a : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ))) :
    ∃ k : ℤ, a - b = k := by
  have : ((a - b : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [AddCircle.coe_sub, h, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff 1).mp this
  refine ⟨k, ?_⟩
  rw [← hk, zsmul_eq_mul, mul_one]

lemma smul_coe (k : ℕ) (a : ℝ) :
    k • (a : AddCircle (1 : ℝ)) = (((k : ℝ) * a : ℝ) : AddCircle (1 : ℝ)) := by
  rw [← nsmul_eq_mul]
  rfl

lemma step_p {p q : ℕ} (hp : 2 ≤ p) (hpq : Nat.Coprime p q) (n m : ℕ) :
    p • pt p q (n + 1) m = pt p q n m := by
  have p0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hdvd : (p : ℤ) ^ n ∣ inv p q (n + 1) m - inv p q n m := by
    have h1 := bezout hpq (n + 1) m
    have h2 := bezout hpq n m
    have h3 : (p : ℤ) ^ n ∣ (inv p q (n + 1) m - inv p q n m) * (q : ℤ) ^ m := by
      refine ⟨cof p q n m - cof p q (n + 1) m * p, ?_⟩
      rw [pow_succ] at h1
      linear_combination h1 - h2
    have hco : IsCoprime ((p : ℤ) ^ n) ((q : ℤ) ^ m) := (Nat.isCoprime_iff_coprime.mpr hpq).pow
    exact hco.dvd_of_dvd_mul_right h3
  obtain ⟨j, hj⟩ := hdvd
  unfold pt
  rw [smul_coe]
  refine coe_eq j ?_
  have h : (inv p q (n + 1) m : ℝ) - (inv p q n m : ℝ) = (p : ℝ) ^ n * j := by exact_mod_cast hj
  rw [pow_succ]
  field_simp
  linear_combination h

lemma step_q {p q : ℕ} (hp : 2 ≤ p) (hpq : Nat.Coprime p q) (n m : ℕ) :
    q • pt p q n (m + 1) = pt p q n m := by
  have p0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hdvd : (p : ℤ) ^ n ∣ (q : ℤ) * inv p q n (m + 1) - inv p q n m := by
    have h1 := bezout hpq n (m + 1)
    have h2 := bezout hpq n m
    have h3 : (p : ℤ) ^ n ∣ ((q : ℤ) * inv p q n (m + 1) - inv p q n m) * (q : ℤ) ^ m := by
      refine ⟨cof p q n m - cof p q n (m + 1), ?_⟩
      rw [pow_succ] at h1
      linear_combination h1 - h2
    have hco : IsCoprime ((p : ℤ) ^ n) ((q : ℤ) ^ m) := (Nat.isCoprime_iff_coprime.mpr hpq).pow
    exact hco.dvd_of_dvd_mul_right h3
  obtain ⟨j, hj⟩ := hdvd
  unfold pt
  rw [smul_coe]
  refine coe_eq j ?_
  have h : (q : ℝ) * (inv p q n (m + 1) : ℝ) - (inv p q n m : ℝ) = (p : ℝ) ^ n * j := by
    exact_mod_cast hj
  field_simp
  linear_combination h

/-- The pairs whose two positions differ by at most `C`. -/
def Bal (p q : ℕ) (C : ℝ) (n m : ℕ) : Prop := |(n : ℝ) * log p - (m : ℝ) * log q| ≤ C

/-- Limit points of the inverse points along balanced pairs. -/
def Lam (p q : ℕ) : Set (AddCircle (1 : ℝ)) :=
  {y | ∃ C : ℝ, ∀ N : ℕ, ∀ U : Set (AddCircle (1 : ℝ)), IsOpen U → y ∈ U →
    ∃ n m : ℕ, N ≤ n ∧ N ≤ m ∧ Bal p q C n m ∧ pt p q n m ∈ U}

lemma lam_p {p q : ℕ} (hp : 2 ≤ p) (hpq : Nat.Coprime p q) :
    ∀ y ∈ Lam p q, p • y ∈ Lam p q := by
  rintro y ⟨C, h⟩
  refine ⟨C + log p, fun N U hU hy => ?_⟩
  have hc : Continuous (fun z : AddCircle (1 : ℝ) => p • z) := continuous_nsmul p
  obtain ⟨n, m, hn, hm, hb, hx⟩ := h (N + 1) _ (hU.preimage hc) hy
  refine ⟨n - 1, m, by omega, by omega, ?_, ?_⟩
  · have hlp : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
    have e : ((n - 1 : ℕ) : ℝ) * log p - m * log q = (n * log p - m * log q) - log p := by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
    unfold Bal
    rw [e]
    refine le_trans (abs_sub _ _) ?_
    rw [abs_of_nonneg hlp]
    exact add_le_add hb le_rfl
  · have := step_p (p := p) (q := q) hp hpq (n - 1) m
    rw [show n - 1 + 1 = n by omega] at this
    rw [← this]
    exact hx

lemma lam_q {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q) :
    ∀ y ∈ Lam p q, q • y ∈ Lam p q := by
  rintro y ⟨C, h⟩
  refine ⟨C + log q, fun N U hU hy => ?_⟩
  have hc : Continuous (fun z : AddCircle (1 : ℝ) => q • z) := continuous_nsmul q
  obtain ⟨n, m, hn, hm, hb, hx⟩ := h (N + 1) _ (hU.preimage hc) hy
  refine ⟨n, m - 1, by omega, by omega, ?_, ?_⟩
  · have hlq : 0 ≤ log (q : ℝ) := log_nonneg (by exact_mod_cast (by omega : 1 ≤ q))
    have e : (n : ℝ) * log p - ((m - 1 : ℕ) : ℝ) * log q = (n * log p - m * log q) + log q := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]; push_cast; ring
    unfold Bal
    rw [e]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_of_nonneg hlq]
    exact add_le_add hb le_rfl
  · have := step_q (p := p) (q := q) hp hpq n (m - 1)
    rw [show m - 1 + 1 = m by omega] at this
    rw [← this]
    exact hx

/-- The staircase through the balanced pairs. -/
noncomputable def path (p q n0 m0 : ℕ) : ℕ → ℕ × ℕ
  | 0 => (n0, m0)
  | k + 1 =>
    let w := path p q n0 m0 k
    if (w.1 : ℝ) * log p ≤ (w.2 : ℝ) * log q then (w.1 + 1, w.2) else (w.1, w.2 + 1)

lemma path_step (p q n0 m0 k : ℕ) :
    ((path p q n0 m0 (k + 1)).1 = (path p q n0 m0 k).1 + 1 ∧
        (path p q n0 m0 (k + 1)).2 = (path p q n0 m0 k).2 ∧
        ((path p q n0 m0 k).1 : ℝ) * log p ≤ ((path p q n0 m0 k).2 : ℝ) * log q) ∨
    ((path p q n0 m0 (k + 1)).1 = (path p q n0 m0 k).1 ∧
        (path p q n0 m0 (k + 1)).2 = (path p q n0 m0 k).2 + 1 ∧
        ((path p q n0 m0 k).2 : ℝ) * log q < ((path p q n0 m0 k).1 : ℝ) * log p) := by
  by_cases h : ((path p q n0 m0 k).1 : ℝ) * log p ≤ ((path p q n0 m0 k).2 : ℝ) * log q
  · refine Or.inl ?_
    have e : path p q n0 m0 (k + 1) = ((path p q n0 m0 k).1 + 1, (path p q n0 m0 k).2) := by
      simp only [path, if_pos h]
    rw [e]
    exact ⟨rfl, rfl, h⟩
  · refine Or.inr ?_
    have e : path p q n0 m0 (k + 1) = ((path p q n0 m0 k).1, (path p q n0 m0 k).2 + 1) := by
      simp only [path, if_neg h]
    rw [e]
    exact ⟨rfl, rfl, not_le.mp h⟩

/-- **The limit points are not finitely many.** -/
lemma lam_infinite {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q) :
    ¬ (closure (Lam p q)).Finite := by
  classical
  intro hfin
  set F := closure (Lam p q) with hF
  have hLp : 0 < log (p : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < p))
  have hLq : 0 < log (q : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < q))
  have p0 : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have q0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have invp : ∀ y ∈ F, p • y ∈ F := fun y hy =>
    map_mem_closure (continuous_nsmul p) hy (fun z hz => lam_p hp hpq z hz)
  have invq : ∀ y ∈ F, q • y ∈ F := fun y hy =>
    map_mem_closure (continuous_nsmul q) hy (fun z hz => lam_q hp hq hpq z hz)
  set C : ℝ := log p + log q with hC
  -- separation of the finitely many points
  obtain ⟨δ, hδ, hsep⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ F, ∀ b ∈ F, dist a b < δ → a = b := by
    set S := (hfin.toFinset ×ˢ hfin.toFinset).filter (fun w => w.1 ≠ w.2) with hS
    by_cases hne : S.Nonempty
    · obtain ⟨w, hw, hmin⟩ := S.exists_min_image (fun w => dist w.1 w.2) hne
      have hw' := (mem_filter.mp hw).2
      refine ⟨dist w.1 w.2, dist_pos.mpr hw', fun a ha b hb hab => ?_⟩
      by_contra h
      have : (a, b) ∈ S := mem_filter.mpr
        ⟨mem_product.mpr ⟨hfin.mem_toFinset.mpr ha, hfin.mem_toFinset.mpr hb⟩, h⟩
      exact absurd (hmin _ this) (not_le.mpr hab)
    · refine ⟨1, one_pos, fun a ha b hb _ => ?_⟩
      by_contra h
      exact hne ⟨(a, b), mem_filter.mpr
        ⟨mem_product.mpr ⟨hfin.mem_toFinset.mpr ha, hfin.mem_toFinset.mpr hb⟩, h⟩⟩
  set mx : ℝ := (p : ℝ) + q with hmx
  set eps : ℝ := min (δ / (2 * mx)) (1 / (4 * mx)) with heps
  have mx4 : 4 ≤ mx := by linarith
  have eps0 : 0 < eps := lt_min (div_pos hδ (by linarith)) (div_pos one_pos (by linarith))
  have eps1 : eps * (2 * mx) ≤ δ := by
    have := min_le_left (δ / (2 * mx)) (1 / (4 * mx))
    rw [← heps, le_div_iff₀ (by linarith)] at this
    exact this
  have eps2 : eps * (4 * mx) ≤ 1 := by
    have := min_le_right (δ / (2 * mx)) (1 / (4 * mx))
    rw [← heps, le_div_iff₀ (by linarith)] at this
    exact this
  -- late balanced points are near `F`
  have near : ∃ N : ℕ, ∀ n m : ℕ, N ≤ n → N ≤ m → Bal p q C n m →
      ∃ y ∈ F, dist (pt p q n m) y < eps := by
    set K : Set (AddCircle (1 : ℝ)) := (⋃ y ∈ F, Metric.ball y eps)ᶜ with hK
    have hKc : IsCompact K :=
      (isOpen_biUnion (fun _ _ => Metric.isOpen_ball)).isClosed_compl.isCompact
    have loc : ∀ z ∈ K, ∃ U : Set (AddCircle (1 : ℝ)), IsOpen U ∧ z ∈ U ∧ ∃ N : ℕ,
        ∀ n m : ℕ, N ≤ n → N ≤ m → Bal p q C n m → pt p q n m ∉ U := by
      intro z hz
      have hzL : z ∉ Lam p q := by
        intro h
        refine hz ?_
        exact Set.mem_biUnion (subset_closure h) (Metric.mem_ball_self eps0)
      by_contra hno
      refine hzL ⟨C, fun N U hU hzU => ?_⟩
      by_contra h2
      exact hno ⟨U, hU, hzU, N, fun n m hn hm hb hx => h2 ⟨n, m, hn, hm, hb, hx⟩⟩
    choose U hUo hzU Nz hNz using loc
    obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun z : K => U z.1 z.2)
      (fun z => hUo z.1 z.2) (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hzU z hz⟩)
    refine ⟨t.sup (fun z => Nz z.1 z.2), fun n m hn hm hb => ?_⟩
    by_contra hcon
    have hxK : pt p q n m ∈ K := by
      rw [hK, Set.mem_compl_iff]
      intro h
      obtain ⟨y, hy, hball⟩ := Set.mem_iUnion₂.mp h
      exact hcon ⟨y, hy, Metric.mem_ball.mp hball⟩
    obtain ⟨z, hzt, hxz⟩ := Set.mem_iUnion₂.mp (ht hxK)
    have hle : Nz z.1 z.2 ≤ t.sup (fun z => Nz z.1 z.2) :=
      Finset.le_sup (f := fun z : K => Nz z.1 z.2) hzt
    exact hNz z.1 z.2 n m (le_trans hle hn) (le_trans hle hm) hb hxz
  obtain ⟨N, hN⟩ := near
  -- the staircase
  set n0 : ℕ := N + 1 + ⌈((N : ℝ) + 2) * log q / log p⌉₊ with hn0
  set m0 : ℕ := ⌊(n0 : ℝ) * log p / log q⌋₊ with hm0
  have hn0N : N + 1 ≤ n0 := by omega
  have hm0N : N + 1 ≤ m0 := by
    rw [hm0]
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hLq]
    have h1 : ((N : ℝ) + 2) * log q / log p ≤ n0 := by
      refine le_trans (Nat.le_ceil _) ?_
      exact_mod_cast (by omega : ⌈((N : ℝ) + 2) * log q / log p⌉₊ ≤ n0)
    rw [div_le_iff₀ hLp] at h1
    push_cast
    nlinarith
  have start : Bal p q C n0 m0 := by
    have h1 : (m0 : ℝ) * log q ≤ n0 * log p := by
      have := Nat.floor_le (div_nonneg (mul_nonneg (Nat.cast_nonneg n0) hLp.le) hLq.le)
      rw [← hm0, le_div_iff₀ hLq] at this
      exact this
    have h2 : (n0 : ℝ) * log p < (m0 + 1) * log q := by
      have := Nat.lt_floor_add_one ((n0 : ℝ) * log p / log q)
      rw [← hm0, div_lt_iff₀ hLq] at this
      exact this
    unfold Bal
    rw [abs_of_nonneg (by linarith)]
    linarith
  set P : ℕ → ℕ := fun k => (path p q n0 m0 k).1 with hP
  set Q : ℕ → ℕ := fun k => (path p q n0 m0 k).2 with hQ
  have st : ∀ k, (P (k + 1) = P k + 1 ∧ Q (k + 1) = Q k ∧ (P k : ℝ) * log p ≤ Q k * log q) ∨
      (P (k + 1) = P k ∧ Q (k + 1) = Q k + 1 ∧ (Q k : ℝ) * log q < P k * log p) :=
    fun k => path_step p q n0 m0 k
  have mono : ∀ j k, j ≤ k → P j ≤ P k ∧ Q j ≤ Q k := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => exact ⟨le_rfl, le_rfl⟩
    | succ k _ ih => rcases st k with ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> omega
  have total : ∀ k, P k + Q k = n0 + m0 + k := by
    intro k
    induction k with
    | zero => simp [hP, hQ, path]
    | succ k ih => rcases st k with ⟨a, b, _⟩ | ⟨a, b, _⟩ <;> omega
  have bal : ∀ k, Bal p q C (P k) (Q k) := by
    intro k
    induction k with
    | zero => simpa [hP, hQ, path] using start
    | succ k ih =>
      unfold Bal at ih ⊢
      rw [abs_le] at ih ⊢
      rcases st k with ⟨a, b, c⟩ | ⟨a, b, c⟩
      · rw [a, b]; push_cast
        constructor <;> nlinarith [ih.1, ih.2]
      · rw [a, b]; push_cast
        constructor <;> nlinarith [ih.1, ih.2]
  have late : ∀ k, N ≤ P k ∧ N ≤ Q k := by
    intro k
    have h := mono 0 k (Nat.zero_le k)
    have e1 : P 0 = n0 := by simp [hP, path]
    have e2 : Q 0 = m0 := by simp [hQ, path]
    omega
  have hy : ∀ k, ∃ y ∈ F, dist (pt p q (P k) (Q k)) y < eps :=
    fun k => hN _ _ (late k).1 (late k).2 (bal k)
  choose y hyF hyd using hy
  have rep : ∀ z : AddCircle (1 : ℝ), ∃ r : ℝ, (r : AddCircle (1 : ℝ)) = z ∧ |r| = ‖z‖ := by
    intro z
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective z
    refine ⟨a - round a, coe_eq (-round a) (by push_cast; ring), ?_⟩
    rw [AddCircle.norm_eq]
    simp
  have he : ∀ k, ∃ r : ℝ, (r : AddCircle (1 : ℝ)) = pt p q (P k) (Q k) - y k ∧ |r| < eps := by
    intro k
    obtain ⟨r, h1, h2⟩ := rep (pt p q (P k) (Q k) - y k)
    refine ⟨r, h1, ?_⟩
    rw [h2, ← dist_eq_norm]
    exact hyd k
  choose e hecoe hesmall using he
  -- one step of the recursion
  have rec1 : ∀ (l : ℕ), 2 ≤ l → (l : ℝ) ≤ mx → ∀ k : ℕ,
      l • pt p q (P (k + 1)) (Q (k + 1)) = pt p q (P k) (Q k) → l • y (k + 1) ∈ F →
      l • y (k + 1) = y k ∧ (l : ℝ) * e (k + 1) = e k := by
    intro l hl hlm k hx hF'
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    have hle : (l : ℝ) * eps ≤ mx * eps := mul_le_mul_of_nonneg_right hlm eps0.le
    have h1 : l • y (k + 1) = y k := by
      refine hsep _ hF' _ (hyF k) ?_
      have e1 : l • y (k + 1) - y k
          = (pt p q (P k) (Q k) - y k) - l • (pt p q (P (k + 1)) (Q (k + 1)) - y (k + 1)) := by
        rw [nsmul_sub, hx]; abel
      rw [dist_eq_norm, e1, ← hecoe k, ← hecoe (k + 1), smul_coe]
      refine lt_of_le_of_lt (norm_sub_le _ _) ?_
      have n1 : ‖((e k : ℝ) : AddCircle (1 : ℝ))‖ ≤ |e k| := by
        rw [AddCircle.norm_eq]
        simpa using round_le (e k) 0
      have n2 : ‖(((l : ℝ) * e (k + 1) : ℝ) : AddCircle (1 : ℝ))‖ ≤ |(l : ℝ) * e (k + 1)| := by
        rw [AddCircle.norm_eq]
        simpa using round_le ((l : ℝ) * e (k + 1)) 0
      rw [abs_mul, abs_of_nonneg hl0] at n2
      have a1 := hesmall k
      have a2 := mul_le_mul_of_nonneg_left (hesmall (k + 1)).le hl0
      have a3 : eps + mx * eps < δ := by
        have : eps + mx * eps < eps * (2 * mx) := by
          have h := mul_lt_mul_of_pos_left (show (1 : ℝ) < mx by linarith) eps0
          nlinarith
        linarith
      linarith
    refine ⟨h1, ?_⟩
    have h2 : (((l : ℝ) * e (k + 1) : ℝ) : AddCircle (1 : ℝ)) = ((e k : ℝ) : AddCircle (1 : ℝ)) := by
      rw [← smul_coe, hecoe (k + 1), nsmul_sub, hx, h1, hecoe k]
    obtain ⟨j, hj⟩ := exists_int_of_coe_eq h2
    have hlt : |(l : ℝ) * e (k + 1) - e k| < 1 := by
      refine lt_of_le_of_lt (abs_sub _ _) ?_
      rw [abs_mul, abs_of_nonneg hl0]
      have a1 := (hesmall k).le
      have a2 := mul_le_mul_of_nonneg_left (hesmall (k + 1)).le hl0
      have a3 : eps ≤ mx * eps := le_mul_of_one_le_left eps0.le (by linarith)
      linarith
    rw [hj] at hlt
    have : |j| < 1 := by exact_mod_cast hlt
    have j0 := Int.abs_lt_one_iff.mp this
    rw [j0, Int.cast_zero, sub_eq_zero] at hj
    exact hj
  have rec2 : ∀ k, (e (k + 1) * (p : ℝ) ^ P (k + 1) * (q : ℝ) ^ Q (k + 1)
        = e k * (p : ℝ) ^ P k * (q : ℝ) ^ Q k) ∧
      (p ^ (P (k + 1) - P k) * q ^ (Q (k + 1) - Q k)) • y (k + 1) = y k := by
    intro k
    rcases st k with ⟨a, b, _⟩ | ⟨a, b, _⟩
    · have hx : p • pt p q (P (k + 1)) (Q (k + 1)) = pt p q (P k) (Q k) := by
        rw [a, b]; exact step_p hp hpq (P k) (Q k)
      obtain ⟨h1, h2⟩ := rec1 p hp (by rw [hmx]; linarith) k hx (invp _ (hyF (k + 1)))
      constructor
      · rw [a, b, pow_succ, ← h2]; ring
      · rw [a, b, show P k + 1 - P k = 1 by omega, Nat.sub_self, pow_one, pow_zero, mul_one]
        exact h1
    · have hx : q • pt p q (P (k + 1)) (Q (k + 1)) = pt p q (P k) (Q k) := by
        rw [a, b]; exact step_q hp hpq (P k) (Q k)
      obtain ⟨h1, h2⟩ := rec1 q hq (by rw [hmx]; linarith) k hx (invq _ (hyF (k + 1)))
      constructor
      · rw [a, b, pow_succ, ← h2]; ring
      · rw [a, b, show Q k + 1 - Q k = 1 by omega, Nat.sub_self, pow_zero, pow_one, one_mul]
        exact h1
  set E : ℝ := e 0 * (p : ℝ) ^ P 0 * (q : ℝ) ^ Q 0 with hE
  have eE : ∀ k, e k * (p : ℝ) ^ P k * (q : ℝ) ^ Q k = E := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [(rec2 k).1, ih]
  have orbit : ∀ j k, j ≤ k → (p ^ (P k - P j) * q ^ (Q k - Q j)) • y k = y j := by
    intro j k hjk
    induction k, hjk using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have m1 := mono j k hk
      have m2 := mono k (k + 1) (Nat.le_succ k)
      have e1 : P (k + 1) - P j = (P k - P j) + (P (k + 1) - P k) := by omega
      have e2 : Q (k + 1) - Q j = (Q k - Q j) + (Q (k + 1) - Q k) := by omega
      have e3 : p ^ (P (k + 1) - P j) * q ^ (Q (k + 1) - Q j)
          = (p ^ (P k - P j) * q ^ (Q k - Q j))
            * (p ^ (P (k + 1) - P k) * q ^ (Q (k + 1) - Q k)) := by
        rw [e1, e2, pow_add, pow_add]; ring
      rw [e3, mul_nsmul', (rec2 k).2, ih]
  -- a value taken infinitely often
  obtain ⟨ys, hys⟩ : ∃ ys, {k : ℕ | y k = ys}.Infinite := by
    by_contra h
    have hfin' : ∀ ys ∈ F, {k : ℕ | y k = ys}.Finite := fun ys _ =>
      Set.not_infinite.mp (fun hi => h ⟨ys, hi⟩)
    have : (Set.univ : Set ℕ).Finite := by
      refine Set.Finite.subset (hfin.biUnion hfin') (fun k _ => ?_)
      exact Set.mem_biUnion (hyF k) rfl
    exact Set.infinite_univ this
  have later : ∀ M : ℕ, ∃ k, y k = ys ∧ M ≤ P k ∧ M ≤ Q k := by
    intro M
    have grow : ∀ M : ℕ, ∃ K : ℕ, ∀ k, K ≤ k → M ≤ P k ∧ M ≤ Q k := by
      intro M
      have step : ∀ M : ℕ, ∃ K : ℕ, M ≤ P K ∧ M ≤ Q K := by
        intro M
        have M0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
        have C0 : 0 ≤ C := by rw [hC]; linarith
        set u : ℝ := (M : ℝ) + (M * log p + C) / log q with hu
        set v : ℝ := (M : ℝ) + (M * log q + C) / log p with hv
        have u0 : 0 ≤ u := add_nonneg M0 (div_nonneg (add_nonneg (mul_nonneg M0 hLp.le) C0) hLq.le)
        have v0 : 0 ≤ v := add_nonneg M0 (div_nonneg (add_nonneg (mul_nonneg M0 hLq.le) C0) hLp.le)
        set K : ℕ := ⌈u + v⌉₊ + 1 with hK
        have hKuv : u + v < (K : ℝ) := by
          rw [hK]
          push_cast
          have := Nat.le_ceil (u + v)
          linarith
        have ht := total K
        have hb := bal K
        unfold Bal at hb
        rw [abs_le] at hb
        have hsum : (K : ℝ) ≤ (P K : ℝ) + Q K := by exact_mod_cast (by omega : K ≤ P K + Q K)
        refine ⟨K, ?_, ?_⟩
        · by_contra h
          have h' : (P K : ℝ) ≤ M := by exact_mod_cast (by omega : P K ≤ M)
          have a1 := mul_le_mul_of_nonneg_right h' hLp.le
          have a2 : (Q K : ℝ) ≤ (M * log p + C) / log q := by
            rw [le_div_iff₀ hLq]; linarith [hb.1]
          rw [hu] at hKuv u0
          linarith
        · by_contra h
          have h' : (Q K : ℝ) ≤ M := by exact_mod_cast (by omega : Q K ≤ M)
          have a1 := mul_le_mul_of_nonneg_right h' hLq.le
          have a2 : (P K : ℝ) ≤ (M * log q + C) / log p := by
            rw [le_div_iff₀ hLp]; linarith [hb.2]
          rw [hv] at hKuv v0
          linarith
      obtain ⟨K, h1, h2⟩ := step M
      exact ⟨K, fun k hk => ⟨le_trans h1 (mono K k hk).1, le_trans h2 (mono K k hk).2⟩⟩
    obtain ⟨K, hK⟩ := grow M
    obtain ⟨k, hk, hkK⟩ := hys.exists_gt K
    exact ⟨k, hk, hK k hkK.le⟩
  -- the value is periodic
  obtain ⟨j, hj, _, _⟩ := later 0
  obtain ⟨k, hk, hkP, hkQ⟩ := later (P j + Q j + 1)
  have hjk : j ≤ k := by
    have t1 := total j
    have t2 := total k
    omega
  set a : ℕ := P k - P j with ha
  set b : ℕ := Q k - Q j with hb
  have a1 : 1 ≤ a := by omega
  have b1 : 1 ≤ b := by omega
  set D : ℕ := p ^ a * q ^ b - 1 with hD
  have hpa : 2 ≤ p ^ a := le_trans hp (Nat.le_self_pow (by omega) p)
  have hqb : 2 ≤ q ^ b := le_trans hq (Nat.le_self_pow (by omega) q)
  have big : 4 ≤ p ^ a * q ^ b := Nat.mul_le_mul hpa hqb
  have D1 : D + 1 = p ^ a * q ^ b := by omega
  have D0 : D ≠ 0 := by omega
  have hper : D • ys = 0 := by
    have h := orbit j k hjk
    rw [← ha, ← hb, ← D1, hj, hk, succ_nsmul] at h
    exact add_eq_right.mp h
  obtain ⟨t, ht, _⟩ := rep ys
  have hDt : (((D : ℝ) * t : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← smul_coe, ht, hper]
    rfl
  obtain ⟨c, hc⟩ := exists_int_of_coe_eq hDt
  rw [sub_zero] at hc
  have hDq : Nat.Coprime D q := by
    have h1 : Nat.Coprime D (D + 1) := by simp
    refine Nat.Coprime.coprime_dvd_right ?_ h1
    rw [D1]
    exact Dvd.dvd.mul_left (dvd_pow_self q (by omega)) _
  -- the identity at the late indices
  have key : ∀ k', y k' = ys → ∃ w : ℤ, (D : ℝ) * E = D - (p : ℝ) ^ P k' * (w : ℝ) := by
    intro k' hk'
    have h1 : (e k' : AddCircle (1 : ℝ))
        = ((((inv p q (P k') (Q k') : ℝ) / (p : ℝ) ^ P k') - t : ℝ) : AddCircle (1 : ℝ)) := by
      rw [hecoe k', hk', AddCircle.coe_sub, ht]
      rfl
    obtain ⟨z, hz⟩ := exists_int_of_coe_eq h1
    refine ⟨(D : ℤ) * cof p q (P k') (Q k') + c * (q : ℤ) ^ Q k'
      - (D : ℤ) * (q : ℤ) ^ Q k' * z, ?_⟩
    have hb' : (inv p q (P k') (Q k') : ℝ) * (q : ℝ) ^ Q k'
        + (cof p q (P k') (Q k') : ℝ) * (p : ℝ) ^ P k' = 1 := by
      exact_mod_cast bezout hpq (P k') (Q k')
    have pn0 : (p : ℝ) ^ P k' ≠ 0 := pow_ne_zero _ p0
    have hu : (inv p q (P k') (Q k') : ℝ) / (p : ℝ) ^ P k' * (p : ℝ) ^ P k'
        = (inv p q (P k') (Q k') : ℝ) := div_mul_cancel₀ _ pn0
    have hee : e k' = (inv p q (P k') (Q k') : ℝ) / (p : ℝ) ^ P k' - t + z := by linarith
    have hE' := eE k'
    rw [hee] at hE'
    rw [← hE']
    push_cast
    have e1 : (D : ℝ) * (((inv p q (P k') (Q k') : ℝ) / (p : ℝ) ^ P k' - t + z)
          * (p : ℝ) ^ P k' * (q : ℝ) ^ Q k')
        = D * (((inv p q (P k') (Q k') : ℝ) / (p : ℝ) ^ P k' * (p : ℝ) ^ P k') * (q : ℝ) ^ Q k')
          - (D * t) * ((p : ℝ) ^ P k' * (q : ℝ) ^ Q k')
          + D * z * ((p : ℝ) ^ P k' * (q : ℝ) ^ Q k') := by ring
    rw [e1, hu, hc]
    have e2 : (inv p q (P k') (Q k') : ℝ) * (q : ℝ) ^ Q k'
        = 1 - (cof p q (P k') (Q k') : ℝ) * (p : ℝ) ^ P k' := by linarith
    rw [e2]
    ring
  -- `E = 1`
  have hDE : ∃ g : ℤ, (D : ℝ) * E = g := by
    obtain ⟨w, hw⟩ := key j hj
    exact ⟨(D : ℤ) - (p : ℤ) ^ P j * w, by rw [hw]; push_cast; ring⟩
  obtain ⟨g, hg⟩ := hDE
  have hgD : g = D := by
    by_contra hne
    have h0 : (D : ℤ) - g ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    obtain ⟨k', hk', hP', _⟩ := later (((D : ℤ) - g).natAbs)
    obtain ⟨w, hw⟩ := key k' hk'
    have hdvd : (p : ℤ) ^ P k' ∣ (D : ℤ) - g := by
      refine ⟨w, ?_⟩
      have : (D : ℝ) - g = (p : ℝ) ^ P k' * w := by rw [← hg, hw]; ring
      exact_mod_cast this
    have h1 := Int.natAbs_dvd_natAbs.mpr hdvd
    rw [Int.natAbs_pow, Int.natAbs_natCast] at h1
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr h0) h1
    have h3 : ((D : ℤ) - g).natAbs < p ^ P k' :=
      lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < p))
        (Nat.pow_le_pow_right (by omega) hP')
    omega
  have E1 : E = 1 := by
    have h : (D : ℝ) * E = D * 1 := by rw [hg, hgD, mul_one]; push_cast; rfl
    exact mul_left_cancel₀ (by exact_mod_cast D0) h
  -- contradiction
  have hbad : ∀ k', y k' = ys → 1 ≤ Q k' → False := by
    intro k' hk' hQ1
    have h1 : (e k' : AddCircle (1 : ℝ))
        = ((((inv p q (P k') (Q k') : ℝ) / (p : ℝ) ^ P k') - t : ℝ) : AddCircle (1 : ℝ)) := by
      rw [hecoe k', hk', AddCircle.coe_sub, ht]
      rfl
    obtain ⟨z, hz⟩ := exists_int_of_coe_eq h1
    have pn0 : (p : ℝ) ^ P k' ≠ 0 := pow_ne_zero _ p0
    have hee : e k' = (inv p q (P k') (Q k') : ℝ) / (p : ℝ) ^ P k' - t + z := by linarith
    have hE' := eE k'
    rw [hee, E1] at hE'
    have hb' : (inv p q (P k') (Q k') : ℝ) * (q : ℝ) ^ Q k'
        + (cof p q (P k') (Q k') : ℝ) * (p : ℝ) ^ P k' = 1 := by
      exact_mod_cast bezout hpq (P k') (Q k')
    have hu : (inv p q (P k') (Q k') : ℝ) / (p : ℝ) ^ P k' * (p : ℝ) ^ P k'
        = (inv p q (P k') (Q k') : ℝ) := div_mul_cancel₀ _ pn0
    have h2 : (inv p q (P k') (Q k') : ℝ) * (q : ℝ) ^ Q k'
        - t * ((p : ℝ) ^ P k' * (q : ℝ) ^ Q k') + z * ((p : ℝ) ^ P k' * (q : ℝ) ^ Q k') = 1 := by
      have e1 : ((inv p q (P k') (Q k') : ℝ) / (p : ℝ) ^ P k' - t + z)
            * (p : ℝ) ^ P k' * (q : ℝ) ^ Q k'
          = ((inv p q (P k') (Q k') : ℝ) / (p : ℝ) ^ P k' * (p : ℝ) ^ P k') * (q : ℝ) ^ Q k'
            - t * ((p : ℝ) ^ P k' * (q : ℝ) ^ Q k') + z * ((p : ℝ) ^ P k' * (q : ℝ) ^ Q k') := by
        ring
      rw [e1, hu] at hE'
      exact hE'
    have h3 : (p : ℝ) ^ P k' * ((D : ℝ) * cof p q (P k') (Q k')
        + (c : ℝ) * (q : ℝ) ^ Q k' - (D : ℝ) * z * (q : ℝ) ^ Q k') = 0 := by
      have h4 := congrArg (fun r : ℝ => (D : ℝ) * r) h2
      simp only [mul_one] at h4
      linear_combination (-1 : ℝ) * h4 + (D : ℝ) * hb'
        + (-(p : ℝ) ^ P k' * (q : ℝ) ^ Q k') * hc
    have h5 := (mul_eq_zero.mp h3).resolve_left pn0
    have h6 : (D : ℤ) * cof p q (P k') (Q k') + c * (q : ℤ) ^ Q k'
        - (D : ℤ) * z * (q : ℤ) ^ Q k' = 0 := by exact_mod_cast h5
    have h7 : (q : ℤ) ^ Q k' ∣ (D : ℤ) * cof p q (P k') (Q k') :=
      ⟨(D : ℤ) * z - c, by linear_combination h6⟩
    have hco : IsCoprime ((q : ℤ) ^ Q k') (D : ℤ) :=
      (Nat.isCoprime_iff_coprime.mpr hDq.symm).pow_left
    have h8 : (q : ℤ) ^ Q k' ∣ cof p q (P k') (Q k') := hco.dvd_of_dvd_mul_left h7
    have h9 : (q : ℤ) ^ Q k' ∣ 1 := by
      rw [← bezout hpq (P k') (Q k')]
      exact dvd_add (Dvd.dvd.mul_left (dvd_refl _) _) (Dvd.dvd.mul_right h8 _)
    have h10 : (q : ℤ) ^ Q k' ≤ 1 := Int.le_of_dvd one_pos h9
    have h11 : (2 : ℤ) ≤ (q : ℤ) ^ Q k' := by
      have : q ≤ q ^ Q k' := Nat.le_self_pow (by omega) q
      exact_mod_cast le_trans hq this
    omega
  obtain ⟨k', hk', _, hQ'⟩ := later 1
  exact hbad k' hk' hQ'

/-- **The inverse points are dense along balanced pairs.** -/
theorem dense_inverse_points {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q)
    (hF : FurstenbergTimes p q) (j0 j1 : ℝ) (hj : j0 < j1) :
    ∃ C : ℝ, ∀ N : ℕ, ∃ n m : ℕ, N ≤ n ∧ N ≤ m ∧ Bal p q C n m ∧
      ∃ z : ℤ, (inv p q n m : ℝ) / (p : ℝ) ^ n + z ∈ Set.Ioo j0 j1 := by
  have invp : ∀ y ∈ closure (Lam p q), p • y ∈ closure (Lam p q) := fun y hy =>
    map_mem_closure (continuous_nsmul p) hy (fun z hz => lam_p hp hpq z hz)
  have invq : ∀ y ∈ closure (Lam p q), q • y ∈ closure (Lam p q) := fun y hy =>
    map_mem_closure (continuous_nsmul q) hy (fun z hz => lam_q hp hq hpq z hz)
  have hall : closure (Lam p q) = Set.univ :=
    (hF _ isClosed_closure invp invq).resolve_left (lam_infinite hp hq hpq)
  set U : Set (AddCircle (1 : ℝ)) := (fun a : ℝ => (a : AddCircle (1 : ℝ))) '' Set.Ioo j0 j1 with hU
  have hUo : IsOpen U := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hUne : U.Nonempty := ⟨(((j0 + j1) / 2 : ℝ) : AddCircle (1 : ℝ)),
    ⟨(j0 + j1) / 2, ⟨by linarith, by linarith⟩, rfl⟩⟩
  have hd : Dense (Lam p q) := dense_iff_closure_eq.mpr hall
  obtain ⟨y, hyU, hyL⟩ := hd.inter_open_nonempty U hUo hUne
  obtain ⟨C, hC⟩ := hyL
  refine ⟨C, fun N => ?_⟩
  obtain ⟨n, m, hn, hm, hb, a, ha, hax⟩ := hC N U hUo hyU
  refine ⟨n, m, hn, hm, hb, ?_⟩
  obtain ⟨k, hk⟩ := exists_int_of_coe_eq (show (a : AddCircle (1 : ℝ))
    = (((inv p q n m : ℝ) / (p : ℝ) ^ n : ℝ) : AddCircle (1 : ℝ)) from hax)
  refine ⟨k, ?_⟩
  have : (inv p q n m : ℝ) / (p : ℝ) ^ n + k = a := by linarith
  rw [this]
  exact ha

/-! ## Free windows up to the ratio 2 -/

/-- No non-zero digit and no digit change of the base `l` with position in `(a, b]`. -/
def FreeIn (l : ℕ) (ξ a b : ℝ) : Prop :=
  ∀ k : ℕ, a < (k : ℝ) * log l → (k : ℝ) * log l ≤ b → digit l ξ k = 0 ∧ digit l ξ (k + 1) = 0

/-- **Free windows `(Y, 2Y - C]`** on a subinterval of any interval, `C` depending on it. -/
theorem endpoint_windows {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q)
    (hF : FurstenbergTimes p q) (j0 j1 : ℝ) (hj : j0 < j1) :
    ∃ C : ℝ, ∀ N : ℝ, ∃ a b Y : ℝ, j0 < a ∧ a < b ∧ b < j1 ∧ N ≤ Y ∧
      ∀ ξ ∈ Set.Ioo a b, FreeIn p ξ Y (2 * Y - C) ∧ FreeIn q ξ Y (2 * Y - C) := by
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hLp : 0 < log (p : ℝ) := log_pos (by linarith)
  have hLq : 0 < log (q : ℝ) := log_pos (by linarith)
  set w : ℝ := j1 - j0 with hw
  have w0 : 0 < w := by linarith
  obtain ⟨C, hC⟩ := dense_inverse_points hp hq hpq hF (j0 + w / 4) (j1 - w / 4) (by linarith)
  set mx : ℝ := max (p : ℝ) q with hmx
  have mxp : (p : ℝ) ≤ mx := le_max_left _ _
  have mxq : (q : ℝ) ≤ mx := le_max_right _ _
  have mx0 : 0 < mx := by linarith
  have lmx : 0 ≤ log mx := log_nonneg (by linarith)
  set c0 : ℝ := log 2 + 2 * log mx with hc0
  refine ⟨C + c0, fun N => ?_⟩
  set M : ℕ := ⌈|N| / log p⌉₊ + ⌈4 / w⌉₊ + p + 2 * q + 1 with hM
  obtain ⟨n, m, hn, hm, hb, z, hz⟩ := hC M
  set P : ℝ := (p : ℝ) ^ n with hP
  set Q : ℝ := (q : ℝ) ^ m with hQ
  have P0 : 0 < P := pow_pos (by linarith) _
  have Q0 : 0 < Q := pow_pos (by linarith) _
  set Y : ℝ := max ((n : ℝ) * log p) ((m : ℝ) * log q) with hY
  set a : ℝ := (inv p q n m : ℝ) / P + z with ha
  set δ : ℝ := 1 / (P * Q) with hδ
  have δ0 : 0 < δ := div_pos one_pos (mul_pos P0 Q0)
  have δw : δ < w / 4 := by
    have h1 : (M : ℝ) ≤ P := by
      have : M ≤ p ^ n := le_trans hn (le_of_lt (Nat.lt_pow_self (by omega : 1 < p)))
      rw [hP]; exact_mod_cast this
    have h2 : 4 / w < M := by
      refine lt_of_le_of_lt (Nat.le_ceil _) ?_
      exact_mod_cast (by omega : ⌈4 / w⌉₊ < M)
    have h3 : 4 / w < P * Q := by
      have : P ≤ P * Q := le_mul_of_one_le_right P0.le (one_le_pow₀ (by linarith))
      linarith
    rw [hδ, div_lt_div_iff₀ (mul_pos P0 Q0) (by norm_num)]
    rw [div_lt_iff₀ w0] at h3
    linarith
  have hNY : N ≤ Y := by
    have h1 : |N| / log p ≤ n := by
      refine le_trans (Nat.le_ceil _) ?_
      exact_mod_cast (by omega : ⌈|N| / log p⌉₊ ≤ n)
    rw [div_le_iff₀ hLp] at h1
    exact le_trans (le_abs_self _) (le_trans h1 (le_max_left _ _))
  refine ⟨a, a + δ, Y, by linarith [hz.1], by linarith, by linarith [hz.2], hNY, ?_⟩
  intro ξ hξ
  set r : ℤ := inv p q n m + z * (p : ℤ) ^ n with hr
  set s : ℤ := z * (q : ℤ) ^ m - cof p q n m with hs
  have har : a = (r : ℝ) / P := by
    rw [ha, hr, hP]; push_cast
    have : (p : ℝ) ^ n ≠ 0 := P0.ne'
    field_simp
  have hbs : (s : ℝ) / Q = a - δ := by
    have hb' : (inv p q n m : ℝ) * Q + (cof p q n m : ℝ) * P = 1 := by
      rw [hP, hQ]; exact_mod_cast bezout hpq n m
    have es : (s : ℝ) = z * Q - cof p q n m := by rw [hs, hQ]; push_cast; ring
    rw [es, ha, hδ]
    have P0' := P0.ne'
    have Q0' := Q0.ne'
    field_simp
    linear_combination -hb'
  have eL : exp ((n : ℝ) * log p + (m : ℝ) * log q) = P * Q := by
    rw [exp_add, hP, hQ, ← log_pow, ← log_pow, exp_log (pow_pos (by linarith) _),
      exp_log (pow_pos (by linarith) _)]
  set L : ℝ := (n : ℝ) * log p + (m : ℝ) * log q with hL
  have hL2 : 2 * Y - C ≤ L := by
    unfold Bal at hb
    rw [abs_le] at hb
    rcases le_total ((n : ℝ) * log p) ((m : ℝ) * log q) with h | h
    · rw [hY, max_eq_right h]; linarith [hb.1]
    · rw [hY, max_eq_left h]; linarith [hb.2]
  -- a base `l` with its rational `t / l^k` below `ξ`
  have zero : ∀ (l k0 : ℕ), 2 ≤ l → (l : ℝ) ≤ mx → (k0 : ℝ) * log l ≤ Y →
      ∀ (t : ℤ) (c : ℝ), 0 ≤ c → c ≤ log 2 → (t : ℝ) / (l : ℝ) ^ k0 ≤ ξ →
      ξ - t / (l : ℝ) ^ k0 < exp c / (P * Q) → (k0 : ℝ) * log l + c + log l ≤ L →
      FreeIn l ξ Y (2 * Y - (C + c0)) := by
    intro l k0 hl hlm hk0 t c c0' c2 g1 g2 g3 k k1 k2
    have l0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
    have hL0 : 0 < log (l : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < l))
    have llm : log (l : ℝ) ≤ log mx := log_le_log l0 hlm
    set Mk : ℕ := ⌊(L - c) / log l⌋₊ with hMk
    have hLc : 0 ≤ L - c := by
      have : 0 ≤ (k0 : ℝ) * log l := mul_nonneg (Nat.cast_nonneg _) hL0.le
      linarith
    have hMle : (Mk : ℝ) * log l ≤ L - c := by
      have := Nat.floor_le (div_nonneg hLc hL0.le)
      rwa [← hMk, le_div_iff₀ hL0] at this
    have hMgt : L - c < ((Mk : ℝ) + 1) * log l := by
      have := Nat.lt_floor_add_one ((L - c) / log l)
      rwa [← hMk, div_lt_iff₀ hL0] at this
    have hcyl : exp c / (P * Q) ≤ 1 / (l : ℝ) ^ Mk := by
      have h1 : (l : ℝ) ^ Mk ≤ exp (L - c) := by
        rw [← exp_log (pow_pos l0 Mk), log_pow]
        exact exp_le_exp.mpr hMle
      rw [div_le_div_iff₀ (mul_pos P0 Q0) (pow_pos l0 _), one_mul, ← eL]
      have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos c).le
      rwa [← exp_add, show c + (L - c) = L by ring] at h2
    have g4 : ξ < t / (l : ℝ) ^ k0 + 1 / (l : ℝ) ^ Mk := by linarith
    have hk1 : k0 < k := by
      have : (k0 : ℝ) * log l < k * log l := lt_of_le_of_lt hk0 k1
      exact_mod_cast lt_of_mul_lt_mul_right this hL0.le
    have hk2 : k + 1 ≤ Mk := by
      have h1 : ((k : ℝ) + 1) * log l < ((Mk : ℝ) + 1) * log l := by
        have : (2 : ℝ) * Y - (C + c0) + log l ≤ L - c := by
          rw [hc0]
          linarith
        nlinarith
      have h2 := lt_of_mul_lt_mul_right h1 hL0.le
      have : (k : ℝ) + 1 < (Mk : ℝ) + 1 := h2
      have : k + 1 < Mk + 1 := by exact_mod_cast this
      omega
    exact ⟨digit_zero hl g1 g4 hk1 (by omega), digit_zero hl g1 g4 (by omega) hk2⟩
  have hln2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  have e1 : 1 / (P * Q) = δ := rfl
  constructor
  · refine zero p n hp mxp (le_max_left _ _) r 0 le_rfl hln2 ?_ ?_ ?_
    · rw [← hP, ← har]; exact hξ.1.le
    · rw [← hP, ← har, exp_zero, e1]; linarith [hξ.2]
    · have h4 : p ≤ q ^ m := le_trans (by omega : p ≤ m) (Nat.lt_pow_self (by omega : 1 < q)).le
      have h10 : (p : ℝ) ≤ (q : ℝ) ^ m := by exact_mod_cast h4
      have h3 := log_le_log (by linarith : (0 : ℝ) < p) h10
      rw [log_pow] at h3
      rw [hL]
      linarith
  · refine zero q m hq mxq (le_max_right _ _) s (log 2) hln2 le_rfl ?_ ?_ ?_
    · rw [← hQ, hbs]; linarith [hξ.1]
    · rw [← hQ, hbs, exp_log (by norm_num : (0 : ℝ) < 2)]
      have : (2 : ℝ) / (P * Q) = δ + δ := by rw [hδ]; ring
      linarith [hξ.2]
    · have h4 : 2 * q ≤ p ^ n := le_trans (by omega : 2 * q ≤ n) (Nat.lt_pow_self (by omega : 1 < p)).le
      have h10 : (2 : ℝ) * q ≤ (p : ℝ) ^ n := by exact_mod_cast h4
      have h3 := log_le_log (by linarith : (0 : ℝ) < 2 * q) h10
      rw [log_pow, log_mul (by norm_num) (by linarith : (q : ℝ) ≠ 0)] at h3
      rw [hL]
      linarith

/-- **A generic real number** has arbitrarily late free windows `(Y, 2Y - g Y]`, for every
`g → ∞`. -/
theorem generic_endpoint {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q)
    (hF : FurstenbergTimes p q) {g : ℝ → ℝ} (hg : Tendsto g atTop atTop) :
    ∀ᶠ ξ in residual ℝ, Irrational ξ ∧ ∀ N : ℕ, ∃ Y : ℝ, (N : ℝ) ≤ Y ∧
      FreeIn p ξ Y (2 * Y - g Y) ∧ FreeIn q ξ Y (2 * Y - g Y) := by
  have main : ∀ N : ℕ, ∀ᶠ ξ in residual ℝ, ∃ Y : ℝ, (N : ℝ) ≤ Y ∧
      FreeIn p ξ Y (2 * Y - g Y) ∧ FreeIn q ξ Y (2 * Y - g Y) := by
    intro N
    set U : Set ℝ := ⋃₀ {I : Set ℝ | IsOpen I ∧ ∃ Y : ℝ, (N : ℝ) ≤ Y ∧
      ∀ ξ ∈ I, FreeIn p ξ Y (2 * Y - g Y) ∧ FreeIn q ξ Y (2 * Y - g Y)} with hU
    have hopen : IsOpen U := isOpen_sUnion (fun I hI => hI.1)
    have hdense : Dense U := by
      rw [dense_iff_inter_open]
      intro V hV hne
      obtain ⟨v, hv⟩ := hne
      obtain ⟨j0, j1, hvj, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hV.mem_nhds hv)
      obtain ⟨C, hC⟩ := endpoint_windows hp hq hpq hF j0 j1 (lt_trans hvj.1 hvj.2)
      obtain ⟨Y0, hY0⟩ := eventually_atTop.mp (hg.eventually_ge_atTop C)
      obtain ⟨a, b, Y, ha, hab, hb, hY, hfree⟩ := hC (max Y0 N)
      have hgY : C ≤ g Y := hY0 Y (le_trans (le_max_left _ _) hY)
      refine ⟨(a + b) / 2, hsub ⟨by linarith, by linarith⟩, ?_⟩
      refine Set.mem_sUnion.mpr ⟨Set.Ioo a b, ⟨isOpen_Ioo, Y, le_trans (le_max_right _ _) hY,
        fun ξ hξ => ?_⟩, ⟨by linarith, by linarith⟩⟩
      obtain ⟨f1, f2⟩ := hfree ξ hξ
      exact ⟨fun k k1 k2 => f1 k k1 (by linarith), fun k k1 k2 => f2 k k1 (by linarith)⟩
    filter_upwards [residual_of_dense_open hopen hdense] with ξ hξ
    obtain ⟨I, ⟨_, Y, hY, hfree⟩, hξI⟩ := Set.mem_sUnion.mp hξ
    exact ⟨Y, hY, hfree ξ hξI⟩
  filter_upwards [eventually_residual_irrational, eventually_countable_forall.mpr main] with ξ h1 h2
  exact ⟨h1, h2⟩

/-- The free windows below the ratio `2`, now without Evertse's corollary. -/
theorem generic_below_two {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q)
    (hF : FurstenbergTimes p q) {R : ℝ} (hR2 : R < 2) :
    ∀ᶠ ξ in residual ℝ, Irrational ξ ∧ ∀ N : ℕ, ∃ Y : ℝ, (N : ℝ) ≤ Y ∧
      TwoPrimesSharp.Free p ξ R Y ∧ TwoPrimesSharp.Free q ξ R Y := by
  have hg : Tendsto (fun Y : ℝ => (2 - R) * Y) atTop atTop :=
    Tendsto.const_mul_atTop (by linarith) tendsto_id
  filter_upwards [generic_endpoint hp hq hpq hF hg] with ξ h
  refine ⟨h.1, fun N => ?_⟩
  obtain ⟨Y, hY, f1, f2⟩ := h.2 N
  have e : 2 * Y - (2 - R) * Y = R * Y := by ring
  rw [e] at f1 f2
  exact ⟨Y, hY, f1, f2⟩

/-! ## At exactly 2 -/

lemma free_two_close {l : ℕ} (hl : 2 ≤ l) {ξ Y : ℝ} (hY : 0 < Y) (hbig : log l < Y)
    (h : TwoPrimesSharp.Free l ξ 2 Y) :
    ξ - (⌊ξ * (l : ℝ) ^ ⌊Y / log l⌋₊⌋ : ℝ) / (l : ℝ) ^ ⌊Y / log l⌋₊ < exp (-(2 * Y)) := by
  have l0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have hL : 0 < log (l : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < l))
  set n := ⌊Y / log l⌋₊ with hn
  set M := ⌊2 * Y / log l⌋₊ with hM
  have h2Y : 0 ≤ 2 * Y := by linarith
  have hnle : (n : ℝ) * log l ≤ Y := (floor_pos_bounds hl hY.le).1
  have hngt : Y < ((n : ℝ) + 1) * log l := (floor_pos_bounds hl hY.le).2.1
  have hMle : (M : ℝ) * log l ≤ 2 * Y := (floor_pos_bounds hl h2Y).1
  have hMgt : 2 * Y < ((M : ℝ) + 1) * log l := (floor_pos_bounds hl h2Y).2.1
  have hnM : n + 1 ≤ M := by
    have h1 : ((n : ℝ) + 1) * log l < ((M : ℝ) + 1) * log l := by nlinarith
    have h2 := lt_of_mul_lt_mul_right h1 hL.le
    have h3 : n + 1 < M + 1 := by exact_mod_cast h2
    omega
  have zeros : ∀ k, n < k → k ≤ M + 1 → digit l ξ k = 0 := by
    intro k hk1 hk2
    have pos : ∀ j : ℕ, n < j → j ≤ M → Y < (j : ℝ) * log l ∧ (j : ℝ) * log l ≤ 2 * Y := by
      intro j j1 j2
      have a : (n : ℝ) + 1 ≤ j := by exact_mod_cast j1
      have b : (j : ℝ) ≤ M := by exact_mod_cast j2
      exact ⟨lt_of_lt_of_le hngt (mul_le_mul_of_nonneg_right a hL.le),
        le_trans (mul_le_mul_of_nonneg_right b hL.le) hMle⟩
    rcases Nat.lt_or_ge k (M + 1) with hk | hk
    · obtain ⟨a, b⟩ := pos k hk1 (by omega)
      exact (h k a b).1
    · have e : k = M + 1 := by omega
      obtain ⟨a, b⟩ := pos M (by omega) le_rfl
      rw [e]; exact (h M a b).2
  have floors : ∀ j, j ≤ M + 1 - n →
      ⌊ξ * (l : ℝ) ^ (n + j)⌋ = (l : ℤ) ^ j * ⌊ξ * (l : ℝ) ^ n⌋ := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have e := floor_succ l ξ (n + (j + 1)) (by omega)
      have z := zeros (n + (j + 1)) (by omega) (by omega)
      have e1 : n + (j + 1) - 1 = n + j := by omega
      rw [z, add_zero, e1, ih (by omega)] at e
      rw [e, pow_succ']; ring
  set A := ⌊ξ * (l : ℝ) ^ n⌋ with hA
  have hF := floors (M + 1 - n) le_rfl
  have eN : n + (M + 1 - n) = M + 1 := by omega
  rw [eN] at hF
  have pn : (0 : ℝ) < (l : ℝ) ^ n := pow_pos l0 _
  have pM : (0 : ℝ) < (l : ℝ) ^ (M + 1) := pow_pos l0 _
  have key : ξ * (l : ℝ) ^ (M + 1) < (l : ℝ) ^ (M + 1 - n) * A + 1 := by
    have := Int.lt_floor_add_one (ξ * (l : ℝ) ^ (M + 1))
    rw [hF] at this
    push_cast at this
    exact this
  have split : (l : ℝ) ^ (M + 1) = (l : ℝ) ^ (M + 1 - n) * (l : ℝ) ^ n := by
    rw [← pow_add]; congr 1; omega
  have h1 : ξ - (A : ℝ) / (l : ℝ) ^ n < 1 / (l : ℝ) ^ (M + 1) := by
    rw [lt_div_iff₀ pM]
    have e : (ξ - (A : ℝ) / (l : ℝ) ^ n) * (l : ℝ) ^ (M + 1)
        = ξ * (l : ℝ) ^ (M + 1) - (l : ℝ) ^ (M + 1 - n) * A := by
      rw [sub_mul, split]
      field_simp
    rw [e]; linarith
  refine lt_of_lt_of_le h1 ?_
  rw [exp_neg, one_div]
  refine inv_anti₀ (exp_pos _) ?_
  rw [← exp_log pM, log_pow]
  refine exp_le_exp.mpr ?_
  push_cast
  linarith

/-- **At exactly 2 there is nothing**: an irrational number cannot have, in both bases, arbitrarily
late windows `(Y, 2Y]` with `a_k = a_{k+1} = 0`. -/
theorem none_at_two {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q) {ξ : ℝ}
    (hξ : Irrational ξ) :
    ∃ Y1 : ℝ, ∀ Y, Y1 ≤ Y →
      ¬ (TwoPrimesSharp.Free p ξ 2 Y ∧ TwoPrimesSharp.Free q ξ 2 Y) := by
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hLp : 0 < log (p : ℝ) := log_pos (by linarith)
  have hLq : 0 < log (q : ℝ) := log_pos (by linarith)
  set δ : ℝ := |ξ - round ξ| with hδ
  have δ0 : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr (hξ.ne_int _))
  refine ⟨log p + log q + |log δ| + 1, fun Y hY h => ?_⟩
  have ad := abs_nonneg (log δ)
  have hY0 : 0 < Y := by linarith
  have e1 := free_two_close hp hY0 (by linarith) h.1
  have e2 := free_two_close hq hY0 (by linarith) h.2
  set n := ⌊Y / log p⌋₊ with hn
  set m := ⌊Y / log q⌋₊ with hm
  set A := ⌊ξ * (p : ℝ) ^ n⌋ with hA
  set B := ⌊ξ * (q : ℝ) ^ m⌋ with hB
  have pn0 : (0 : ℝ) < (p : ℝ) ^ n := pow_pos (by linarith) _
  have qm0 : (0 : ℝ) < (q : ℝ) ^ m := pow_pos (by linarith) _
  have pn : (p : ℝ) ^ n ≤ exp Y := (floor_pos_bounds hp hY0.le).2.2
  have qm : (q : ℝ) ^ m ≤ exp Y := (floor_pos_bounds hq hY0.le).2.2
  have l1 : (A : ℝ) / (p : ℝ) ^ n ≤ ξ := by
    rw [div_le_iff₀ pn0]; exact Int.floor_le _
  have l2 : (B : ℝ) / (q : ℝ) ^ m ≤ ξ := by
    rw [div_le_iff₀ qm0]; exact Int.floor_le _
  have hdiff : |(A : ℝ) / (p : ℝ) ^ n - B / (q : ℝ) ^ m| < exp (-(2 * Y)) := by
    rw [abs_lt]; constructor <;> linarith
  set t : ℤ := A * (q : ℤ) ^ m - B * (p : ℤ) ^ n with ht
  have htr : (t : ℝ) = ((A : ℝ) / (p : ℝ) ^ n - B / (q : ℝ) ^ m)
      * ((p : ℝ) ^ n * (q : ℝ) ^ m) := by
    rw [ht]; push_cast; field_simp
  have ht0 : t = 0 := by
    have hlt : |(t : ℝ)| < 1 := by
      rw [htr, abs_mul, abs_of_pos (mul_pos pn0 qm0)]
      have h1 : (p : ℝ) ^ n * (q : ℝ) ^ m ≤ exp (2 * Y) := by
        have := mul_le_mul pn qm qm0.le (exp_pos _).le
        rwa [← exp_add, show Y + Y = 2 * Y by ring] at this
      have h2 := mul_lt_mul hdiff h1 (mul_pos pn0 qm0) (exp_pos _).le
      rwa [← exp_add, neg_add_cancel, exp_zero] at h2
    have : |t| < 1 := by exact_mod_cast hlt
    exact Int.abs_lt_one_iff.mp this
  have hcross : A * (q : ℤ) ^ m = B * (p : ℤ) ^ n := by
    rw [ht] at ht0; exact sub_eq_zero.mp ht0
  have hdvd : (p : ℤ) ^ n ∣ A := by
    have h1 : (p : ℤ) ^ n ∣ A * (q : ℤ) ^ m := by rw [hcross]; exact dvd_mul_left _ _
    have hco : IsCoprime ((p : ℤ) ^ n) ((q : ℤ) ^ m) := (Nat.isCoprime_iff_coprime.mpr hpq).pow
    exact hco.dvd_of_dvd_mul_right h1
  obtain ⟨z, hz⟩ := hdvd
  have hAz : (A : ℝ) / (p : ℝ) ^ n = z := by
    rw [hz]; push_cast; field_simp
  have h1 : δ ≤ |ξ - z| := round_le ξ z
  have h2 : |ξ - z| < exp (-(2 * Y)) := by
    rw [← hAz, abs_of_nonneg (by linarith)]; exact e1
  have h3 : exp (-(2 * Y)) < δ := by
    rw [← exp_log δ0]
    refine exp_lt_exp.mpr ?_
    have := neg_abs_le (log δ)
    linarith
  linarith

end TwoPrimesEndpoint
