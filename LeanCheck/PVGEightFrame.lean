import LeanCheck.PVGEightCount

/-!
# There is no frame with `4 ν + 4` vectors in dimension `5`

`frame_false`: vectors `t x` with integer products, the frame identity and
`4 ν + 4` members do not exist in a space of dimension at most `5` if `ν ≥ 4`.
The vectors of length `1` are split into groups, and what is left is the situation of
`PVGEightCount`.
-/

open Finset Module

namespace PVGEight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {κ : Type*} [DecidableEq κ] [Fintype κ]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

omit [DecidableEq κ] in
/-- The vectors obtained from a boundary law on `4 ν` sites with `4 ν + 4` patterns. -/
structure Frame (ν : ℕ) (t : κ → E) (ω : E) : Prop where
  int : ∀ x y, x ≠ y → ∃ z : ℤ, ⟪t x, t y⟫ = z
  frame : ∀ v w, ∑ x, ⟪v, t x⟫ * ⟪w, t x⟫ * wt ν t x = ⟪v, w⟫
  one : ∀ x, ⟪t x, ω⟫ = 1
  norm : ⟪ω, ω⟫ = 4 - 1 / ν
  card : Fintype.card κ = 4 * ν + 4
  par : ∀ A : Finset κ, (∀ x ∈ A, ∀ y ∈ A, x ≠ y → ⟪t x, t y⟫ = 1) → A.card = ν + 1 → Odd ν

variable {ν : ℕ} {t : κ → E} {ω : E}

omit [DecidableEq κ] in
theorem Frame.mean (h : Frame ν t ω) (v : E) : ∑ x, ⟪v, t x⟫ * wt ν t x = ⟪v, ω⟫ := by
  rw [← h.frame v ω]
  refine sum_congr rfl fun x _ => ?_
  rw [real_inner_comm (t x) ω, h.one x, mul_one]

omit [DecidableEq κ] in
theorem Frame.mass (h : Frame ν t ω) : ∑ x, wt ν t x = 4 - 1 / ν := by
  rw [← h.norm, ← h.mean ω]
  refine sum_congr rfl fun x _ => ?_
  rw [real_inner_comm (t x) ω, h.one x, one_mul]

omit [DecidableEq κ] [Fintype κ] in
theorem wt_pos' (hν : 0 < ν) (x : κ) : 0 < wt ν t x := by
  have : (0 : ℝ) < ν := by exact_mod_cast hν
  have : 0 ≤ ⟪t x, t x⟫ := real_inner_self_nonneg
  unfold wt; positivity

/-- The second moments of the products with one vector. -/
theorem Frame.exc (h : Frame ν t ω) (hν : 0 < ν) : Exc ν t := by
  intro x
  have n0 : (0 : ℝ) < ν := by exact_mod_cast hν
  have a0 : 0 ≤ ⟪t x, t x⟫ := real_inner_self_nonneg
  have f := h.frame (t x) (t x)
  have m := h.mean (t x)
  rw [h.one x] at m
  have : ∑ y, wt ν t y * (⟪t y, t x⟫ * (⟪t y, t x⟫ - 1)) = ⟪t x, t x⟫ - 1 := by
    conv_rhs => rw [← f, ← m]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    rw [real_inner_comm (t x) (t y)]; ring
  rw [← add_sum_erase _ _ (mem_univ x)] at this
  have e : wt ν t x * (⟪t x, t x⟫ * (⟪t x, t x⟫ - 1)) + ν * (1 - ((ν : ℝ) + 1) * wt ν t x)
      = ⟪t x, t x⟫ - 1 := by
    rw [wt]
    have : (ν : ℝ) + ⟪t x, t x⟫ ≠ 0 := by positivity
    field_simp; ring
  linarith

omit [Fintype κ] [DecidableEq κ] in
theorem pred_nonneg {v w : E} (h : ∃ z : ℤ, ⟪v, w⟫ = z) : 0 ≤ ⟪v, w⟫ * (⟪v, w⟫ - 1) := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨k, hk, k0⟩ := int_pred z
  rw [hz]
  have : (0 : ℝ) ≤ 2 * k := by exact_mod_cast (by omega : 0 ≤ 2 * k)
  calc (0 : ℝ) ≤ 2 * k := this
    _ = _ := by exact_mod_cast hk.symm

theorem Frame.len (h : Frame ν t ω) (hν : 0 < ν) (x : κ) : 1 ≤ ⟪t x, t x⟫ := by
  have n0 : (0 : ℝ) < ν := by exact_mod_cast hν
  have a0 : 0 ≤ ⟪t x, t x⟫ := real_inner_self_nonneg
  have e := h.exc hν x
  have p : 0 ≤ ∑ y ∈ univ.erase x, wt ν t y * (⟪t y, t x⟫ * (⟪t y, t x⟫ - 1)) :=
    sum_nonneg fun y hy => mul_nonneg (wt_pos' hν y).le (pred_nonneg (h.int y x (ne_of_mem_erase hy)))
  rw [e] at p
  have := nonneg_of_mul_nonneg_right p n0
  rw [wt, mul_one_div, sub_nonneg, div_le_one (by positivity)] at this
  linarith

theorem Frame.wt_le (h : Frame ν t ω) (hν : 0 < ν) (x : κ) : wt ν t x ≤ 1 / ((ν : ℝ) + 1) :=
  one_div_le_one_div_of_le (by positivity) (by linarith [h.len hν x])

/-- A vector of length `1` has products `0` and `1` only. -/
theorem Frame.flat (h : Frame ν t ω) (hν : 0 < ν) {b : κ} (hb : ⟪t b, t b⟫ = 1) (x : κ) :
    ⟪t x, t b⟫ = 0 ∨ ⟪t x, t b⟫ = 1 := by
  by_cases hx : x = b
  · right; rw [hx]; exact hb
  have e := h.exc hν b
  have : 1 - ((ν : ℝ) + 1) * wt ν t b = 0 := by
    rw [wt, hb]; have : (ν : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  rw [this, mul_zero] at e
  have := (sum_eq_zero_iff_of_nonneg fun y hy => mul_nonneg (wt_pos' hν y).le
    (pred_nonneg (h.int y b (ne_of_mem_erase hy)))).mp e x (mem_erase.mpr ⟨hx, mem_univ _⟩)
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' (wt_pos' hν x).ne'
  · rcases mul_eq_zero.mp h' with h' | h'
    · left; exact h'
    · right; linarith

/-- A largest family of pairwise orthogonal vectors of length `1`. -/
theorem exists_max (t : κ → E) : ∃ B : Finset κ, (∀ b ∈ B, ⟪t b, t b⟫ = 1) ∧
    (∀ b ∈ B, ∀ c ∈ B, b ≠ c → ⟪t b, t c⟫ = 0) ∧
    ∀ x, ⟪t x, t x⟫ = 1 → ∃ b ∈ B, ⟪t x, t b⟫ ≠ 0 := by
  classical
  let P := (univ : Finset (Finset κ)).filter fun B =>
    (∀ b ∈ B, ⟪t b, t b⟫ = 1) ∧ ∀ b ∈ B, ∀ c ∈ B, b ≠ c → ⟪t b, t c⟫ = 0
  obtain ⟨B, hB, mx⟩ := P.exists_max_image card ⟨∅, by simp [P]⟩
  obtain ⟨-, h1, h2⟩ := mem_filter.mp hB
  refine ⟨B, h1, h2, fun x hx => ?_⟩
  by_contra hc
  push Not at hc
  have nx : x ∉ B := fun hh => by
    have := hc x hh; rw [hx] at this; norm_num at this
  have : insert x B ∈ P := by
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · exact hx
      · exact h1 b hb
    · intro b hb c hc' hbc
      rcases mem_insert.mp hb with rfl | hb1 <;> rcases mem_insert.mp hc' with rfl | hc1
      · exact absurd rfl hbc
      · exact hc c hc1
      · rw [real_inner_comm]; exact hc b hb1
      · exact h2 b hb1 c hc1 hbc
  have := mx _ this
  rw [card_insert_of_notMem nx] at this
  omega

/-- **The frame does not exist.** -/
theorem frame_false (h : Frame ν t ω) [FiniteDimensional ℝ E] (hν : 4 ≤ ν)
    (hE : finrank ℝ E ≤ 5) : False := by
  classical
  have hn : 0 < ν := by omega
  have n4 : (4 : ℝ) ≤ ν := by exact_mod_cast hν
  obtain ⟨B, h1, h2, h3⟩ := exists_max t
  have ip : ∀ b ∈ B, ∀ c ∈ B, ⟪t b, t c⟫ = if b = c then 1 else 0 := by
    intro b hb c hc
    split_ifs with e
    · rw [← e]; exact h1 b hb
    · exact h2 b hb c hc e
  set ω' : E := ω - ∑ b ∈ B, t b with hω'
  have bω : ∀ b ∈ B, ⟪t b, ω'⟫ = 0 := by
    intro b hb
    rw [hω', inner_sub_right, h.one b, inner_sum, sum_congr rfl fun c hc => ip b hb c hc]
    simp [hb]
  have nω : ⟪ω', ω'⟫ = 4 - 1 / ν - B.card := by
    have : ⟪ω', ω'⟫ = ⟪ω, ω'⟫ := by
      conv_lhs => rw [hω', inner_sub_left, sum_inner, ← hω']
      rw [sum_eq_zero fun b hb => bω b hb, sub_zero]
    rw [this, hω', inner_sub_right, h.norm, inner_sum]
    rw [sum_congr rfl fun b _ => (real_inner_comm (t b) ω).trans (h.one b)]
    simp
  have ip0 : 0 < 1 / (ν : ℝ) := by positivity
  have q3 : B.card ≤ 3 := by
    by_contra hc
    have : (4 : ℝ) ≤ B.card := by exact_mod_cast (by omega : 4 ≤ B.card)
    have : 0 ≤ ⟪ω', ω'⟫ := real_inner_self_nonneg
    linarith
  -- a vector has product `1` with at most one member of `B`
  have dis : ∀ x, ∀ b ∈ B, ∀ c ∈ B, b ≠ c → ⟪t x, t b⟫ = 1 → ⟪t x, t c⟫ = 0 := by
    intro x b hb c hc hbc e
    have f := h.frame (t b) (t c)
    rw [h2 b hb c hc hbc] at f
    have nn : ∀ y ∈ (univ : Finset κ), 0 ≤ ⟪t b, t y⟫ * ⟪t c, t y⟫ * wt ν t y := by
      intro y _
      rw [real_inner_comm (t y) (t b), real_inner_comm (t y) (t c)]
      refine mul_nonneg ?_ (wt_pos' hn y).le
      rcases h.flat hn (h1 b hb) y with u | u <;> rcases h.flat hn (h1 c hc) y with v | v <;>
        rw [u, v] <;> norm_num
    have z := (sum_eq_zero_iff_of_nonneg nn).mp f x (mem_univ _)
    rw [real_inner_comm (t x) (t b), real_inner_comm (t x) (t c), e, one_mul] at z
    exact (mul_eq_zero.mp z).resolve_right (wt_pos' hn x).ne'
  have ind : ∀ x, ∑ b ∈ B, ⟪t x, t b⟫ = if ∀ b ∈ B, ⟪t x, t b⟫ = 0 then 0 else 1 := by
    intro x
    split_ifs with e
    · exact sum_eq_zero e
    · push Not at e
      obtain ⟨b, hb, e⟩ := e
      have e := (h.flat hn (h1 b hb) x).resolve_left e
      rw [sum_eq_single b (fun c hc hcb => dis x b hb c hc hcb.symm e) (fun hh => absurd hb hh), e]
  -- the groups
  let T : κ → Finset κ := fun b => univ.filter fun x => ⟪t x, t b⟫ = 1
  have ind1 : ∀ b ∈ B, ∀ x, ⟪t x, t b⟫ = if x ∈ T b then 1 else 0 := by
    intro b hb x
    rcases h.flat hn (h1 b hb) x with e | e <;> simp [T, e]
  have Tm : ∀ b ∈ B, ∑ x ∈ T b, wt ν t x = 1 := by
    intro b hb
    have := h.mean (t b)
    rw [h.one b] at this
    rw [← this, ← sum_filter_add_sum_filter_not univ (fun x => x ∈ T b)
      (fun x => ⟪t b, t x⟫ * wt ν t x)]
    rw [sum_eq_zero (s := univ.filter fun x => x ∉ T b), add_zero]
    · have : univ.filter (fun x => x ∈ T b) = T b := by ext; simp
      rw [this]
      refine sum_congr rfl fun x hx => ?_
      rw [real_inner_comm, ind1 b hb x, ite_eq_left hx, one_mul]
    · intro x hx
      rw [real_inner_comm, ind1 b hb x, ite_eq_right (mem_filter.mp hx).2, zero_mul]
  have Tc : ∀ b ∈ B, ν + 1 ≤ (T b).card := by
    intro b hb
    have : ∑ x ∈ T b, wt ν t x ≤ ∑ _x ∈ T b, 1 / ((ν : ℝ) + 1) :=
      sum_le_sum fun x _ => h.wt_le hn x
    rw [Tm b hb, sum_const, nsmul_eq_mul, mul_one_div, le_div_iff₀ (by positivity), one_mul] at this
    exact_mod_cast this
  have Te : ∀ b ∈ B, (T b).card = ν + 1 → ∀ x ∈ T b, t x = t b := by
    intro b hb hc x hx
    have eq : ∑ x ∈ T b, wt ν t x = ∑ _x ∈ T b, 1 / ((ν : ℝ) + 1) := by
      rw [Tm b hb, sum_const, nsmul_eq_mul, hc]; push_cast; field_simp
    have := (sum_eq_sum_iff_of_le fun x _ => h.wt_le hn x).mp eq x hx
    have l := h.len hn x
    rw [wt, one_div, one_div, inv_inj] at this
    have a1 : ⟪t x, t x⟫ = 1 := by linarith
    have g : ⟪t x, t b⟫ = 1 := (mem_filter.mp hx).2
    have : ⟪t x - t b, t x - t b⟫ = 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm (t x) (t b), g, a1,
        h1 b hb]; ring
    exact sub_eq_zero.mp (inner_self_eq_zero.mp this)
  -- the other vectors
  let κ0 := {x : κ // ∀ b ∈ B, ⟪t x, t b⟫ = 0}
  have sub : ∀ f : κ → ℝ, ∑ x : κ0, f x = ∑ x, f x * (1 - ∑ b ∈ B, ⟪t x, t b⟫) := by
    intro f
    rw [← sum_subtype (univ.filter fun x => ∀ b ∈ B, ⟪t x, t b⟫ = 0) (by simp) f, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [ind x]
    split_ifs <;> simp
  have c0 : (Fintype.card κ0 : ℝ) + ∑ b ∈ B, ((T b).card : ℝ) = 4 * ν + 4 := by
    have a := sub fun _ => 1
    simp only [one_mul, sum_const, nsmul_eq_mul, mul_one, sum_sub_distrib] at a
    rw [card_univ, card_univ, h.card, sum_comm] at a
    have : ∀ b ∈ B, ∑ x, ⟪t x, t b⟫ = (T b).card := by
      intro b hb
      rw [sum_congr rfl fun x _ => ind1 b hb x]; simp
    rw [sum_congr rfl this] at a
    push_cast at a; linarith
  have c1 : Fintype.card κ0 + ∑ b ∈ B, (T b).card = 4 * ν + 4 := by exact_mod_cast c0
  have m0 : ∑ x : κ0, wt ν t x = 4 - 1 / ν - B.card := by
    rw [sub (wt ν t)]
    simp only [mul_sub, mul_one, sum_sub_distrib, h.mass, mul_sum]
    rw [sum_comm]
    congr 1
    have : ∀ b ∈ B, ∑ x, wt ν t x * ⟪t x, t b⟫ = 1 := by
      intro b hb
      rw [← h.one b, ← h.mean (t b)]
      exact sum_congr rfl fun x _ => by rw [real_inner_comm (t x) (t b), mul_comm]
    rw [sum_congr rfl this]; simp
  -- the space of these vectors
  let K : Submodule ℝ E := (Submodule.span ℝ (Set.range fun b : B => t b))ᗮ
  have mK : ∀ v : E, (∀ b ∈ B, ⟪t b, v⟫ = 0) → v ∈ K := by
    intro v hv
    refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨b, rfl⟩ := hx; exact hv b b.2
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [real_inner_smul_left, hx, mul_zero]
  have Kb : ∀ v ∈ K, ∀ b ∈ B, ⟪t b, v⟫ = 0 := fun v hv b hb =>
    (Submodule.mem_orthogonal _ _).mp hv _ (Submodule.subset_span ⟨⟨b, hb⟩, rfl⟩)
  have dK : finrank ℝ K + B.card ≤ 5 := by
    have on : Orthonormal ℝ (fun b : B => t b) := by
      rw [orthonormal_iff_ite]
      intro b c
      rw [ip b b.2 c c.2]
      by_cases e : b = c
      · simp [e]
      · rw [ite_eq_right e, ite_eq_right fun h => e (Subtype.ext h)]
    have r1 := finrank_span_eq_card on.linearIndependent
    have r2 := Submodule.finrank_add_finrank_orthogonal
      (Submodule.span ℝ (Set.range fun b : B => t b))
    rw [r1, Fintype.card_coe] at r2
    show finrank ℝ (Submodule.span ℝ (Set.range fun b : B => t b))ᗮ + B.card ≤ 5
    omega
  let t0 : κ0 → K := fun x => ⟨t x, mK _ fun b hb => by rw [real_inner_comm]; exact x.2 b hb⟩
  let ω0 : K := ⟨ω', mK _ bω⟩
  have w0 : ∀ x : κ0, wt ν t0 x = wt ν t x := fun x => rfl
  obtain ⟨m, hm⟩ : ∃ m, m + B.card = 4 := ⟨4 - B.card, by omega⟩
  have hm' : (m : ℝ) = 4 - B.card := by
    have : (m : ℝ) + B.card = 4 := by exact_mod_cast hm
    linarith
  have red : Red ν m t0 ω0 := by
    refine ⟨fun x y hxy => h.int x y fun e => hxy (Subtype.ext e), fun x => ?_, ?_, fun x => ?_, ?_⟩
    · show ⟪t x, ω'⟫ = 1
      rw [hω', inner_sub_right, h.one x, inner_sum, sum_eq_zero fun b hb => x.2 b hb, sub_zero]
    · show ⟪ω', ω'⟫ = _
      rw [nω, hm']; ring
    · show 1 < ⟪t x, t x⟫
      refine lt_of_le_of_ne (h.len hn x) fun e => ?_
      obtain ⟨b, hb, g⟩ := h3 x e.symm
      exact g (x.2 b hb)
    · rw [sum_congr rfl fun x _ => w0 x, m0, hm']; ring
  have hle : B.card * (ν + 1) ≤ ∑ b ∈ B, (T b).card := by
    have := sum_le_sum Tc
    rwa [sum_const, smul_eq_mul] at this
  have hmn : m * (ν + 1) + B.card * (ν + 1) = 4 * ν + 4 := by rw [← add_mul, hm]; ring
  -- all groups full
  have full : Fintype.card κ0 = m * (ν + 1) → ∀ x, (∀ b ∈ B, ⟪t x, t b⟫ = 0) ∨ ∃ b ∈ B, t x = t b := by
    intro hc x
    by_cases e : ∀ b ∈ B, ⟪t x, t b⟫ = 0
    · left; exact e
    · right
      push Not at e
      obtain ⟨b, hb, e⟩ := e
      have e := (h.flat hn (h1 b hb) x).resolve_left e
      have eq : ∑ _b ∈ B, (ν + 1) = ∑ b ∈ B, (T b).card := by rw [sum_const, smul_eq_mul]; omega
      exact ⟨b, hb, Te b hb ((sum_eq_sum_iff_of_le Tc).mp eq b hb).symm x (by simp [T, e])⟩
  have odd : Fintype.card κ0 = m * (ν + 1) → 0 < B.card → Odd ν := by
    intro hc hB
    obtain ⟨b, hb⟩ := card_pos.mp hB
    have eq : ∑ _b ∈ B, (ν + 1) = ∑ b ∈ B, (T b).card := by rw [sum_const, smul_eq_mul]; omega
    have cb := ((sum_eq_sum_iff_of_le Tc).mp eq b hb).symm
    refine h.par (T b) (fun x hx y hy _ => ?_) cb
    rw [Te b hb cb x hx, Te b hb cb y hy, h1 b hb]
  have exc : Fintype.card κ0 = m * (ν + 1) → Exc ν t0 := by
    intro hc x
    have e := h.exc hn x
    show _ = (ν : ℝ) * (1 - ((ν : ℝ) + 1) * wt ν t x)
    rw [← e]
    have a := sub fun y => wt ν t y * (⟪t y, t x⟫ * (⟪t y, t x⟫ - 1))
    have b : ∀ y, wt ν t y * (⟪t y, t x⟫ * (⟪t y, t x⟫ - 1)) * (1 - ∑ b ∈ B, ⟪t y, t b⟫)
        = wt ν t y * (⟪t y, t x⟫ * (⟪t y, t x⟫ - 1)) := by
      intro y
      rcases full hc y with h' | ⟨b, hb, h'⟩
      · rw [sum_eq_zero h', sub_zero, mul_one]
      · rw [h', real_inner_comm (t x) (t b), x.2 b hb]; ring
    rw [sum_congr rfl fun y _ => b y, ← add_sum_erase _ _ (mem_univ x),
      ← add_sum_erase _ _ (mem_univ (x : κ))] at a
    exact add_left_cancel a
  have mean : Fintype.card κ0 = m * (ν + 1) → ∀ v : K, ∑ x, ⟪v, t0 x⟫ * wt ν t0 x = ⟪v, ω0⟫ := by
    intro hc v
    have a := sub fun y => ⟪(v : E), t y⟫ * wt ν t y
    have b : ∀ y, ⟪(v : E), t y⟫ * wt ν t y * (1 - ∑ b ∈ B, ⟪t y, t b⟫)
        = ⟪(v : E), t y⟫ * wt ν t y := by
      intro y
      rcases full hc y with h' | ⟨b, hb, h'⟩
      · rw [sum_eq_zero h', sub_zero, mul_one]
      · rw [h', real_inner_comm (t b) (v : E), Kb v v.2 b hb]; ring
    rw [sum_congr rfl fun y _ => b y, h.mean] at a
    show ∑ x : κ0, ⟪(v : E), t x⟫ * wt ν t x = ⟪(v : E), ω'⟫
    rw [a, hω', inner_sub_right, inner_sum, sum_eq_zero, sub_zero]
    intro b hb
    rw [real_inner_comm]; exact Kb v v.2 b hb
  have hKm : finrank ℝ K ≤ m + 1 := by omega
  have cle : Fintype.card κ0 ≤ m * (ν + 1) := by omega
  have five : Odd ν → 5 ≤ ν := by rintro ⟨k, hk⟩; omega
  rcases (by omega : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl | rfl
  · have := red.one_card hν
    have hc : Fintype.card κ0 = 1 * (ν + 1) := by omega
    have o := odd hc (by omega)
    exact red.one_false (five o) o hKm (by omega) (mean hc)
  · rcases lt_or_eq_of_le cle with hc | hc
    · exact red.unsat hν le_rfl (by norm_num) hKm hc
    · have o := odd hc (by omega)
      exact red.two (five o) o hKm hc (exc hc)
  · rcases lt_or_eq_of_le cle with hc | hc
    · exact red.unsat hν (by norm_num) le_rfl hKm hc
    · have o := odd hc (by omega)
      exact red.three (five o) o hKm hc (exc hc)
  · have hc : Fintype.card κ0 = 4 * (ν + 1) := by
      have : ∑ b ∈ B, (T b).card = 0 := by rw [card_eq_zero.mp (by omega : B.card = 0)]; rfl
      omega
    exact red.four hν hKm hc (exc hc)

end PVGEight
