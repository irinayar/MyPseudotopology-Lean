import LeanCheck.PVGFourStructures
import LeanCheck.PVGFourQuotients

/-!
# PVGfour: the join theorems for concrete sequences

`genAdm s` is the ideal of the sequence `s`: the subsets of the pieces
`[-m, m] + a₁ S + ... + a_k S`, where `S = {0} ∪ {±s n}`.

* `join_quotients`: sequences with dense quotients `t m / s n`: the finest PVG coarser than the
  two PVGs is the Bohr convergence.
* `join_geometric`: the same for `p ^ n` and `q ^ m` with `log p / log q` irrational
  (for instance `2 ^ n` and `3 ^ n`, `join_two_three`).
* `join_interval_dense`, `join_not_badly_approximable`: the same for `p ^ (n ^ 2)` and
  `q ^ (m ^ 2)`.
* `refinement_quotients`, `refinement_geometric`: some filter converges to `0` for both PVGs and
  not in the Euclidean sense.

Properness of the ideals (`ℝ` is not a member) is not formalized; it is not used.
-/

namespace PVGFour

open Filter Topology
open scoped Pointwise

/-- `{0} ∪ {±s n}`. -/
def S0 (s : ℕ → ℝ) : Set ℝ := insert 0 (Set.range s ∪ Set.range fun n => -s n)

/-- `a₁ S + ... + a_k S`. -/
def sumS (s : ℕ → ℝ) : List ℝ → Set ℝ
  | [] => {0}
  | a :: l => (fun x => a * x) '' S0 s + sumS s l

/-- The piece `[-m, m] + a₁ S + ... + a_k S`. -/
def piece (s : ℕ → ℝ) (m : ℝ) (l : List ℝ) : Set ℝ := Set.Icc (-m) m + sumS s l

lemma zero_mem_sumS (s : ℕ → ℝ) (l : List ℝ) : (0 : ℝ) ∈ sumS s l := by
  induction l with
  | nil => exact rfl
  | cons a l ih =>
    have h : a * 0 + 0 ∈ (fun x => a * x) '' S0 s + sumS s l :=
      Set.add_mem_add ⟨0, Set.mem_insert _ _, rfl⟩ ih
    simpa [sumS] using h

lemma sumS_append (s : ℕ → ℝ) (l l' : List ℝ) :
    sumS s (l ++ l') = sumS s l + sumS s l' := by
  induction l with
  | nil =>
    show sumS s l' = ({0} : Set ℝ) + sumS s l'
    rw [Set.singleton_zero, zero_add]
  | cons a l ih =>
    show (fun x => a * x) '' S0 s + sumS s (l ++ l')
      = ((fun x => a * x) '' S0 s + sumS s l) + sumS s l'
    rw [ih, add_assoc]

lemma dilate_sumS (s : ℕ → ℝ) (c : ℝ) (l : List ℝ) :
    (fun x => c * x) '' sumS s l ⊆ sumS s (l.map fun a => c * a) := by
  induction l with
  | nil =>
    rintro _ ⟨x, hx, rfl⟩
    have : x = 0 := hx
    show c * x ∈ ({0} : Set ℝ)
    rw [this, mul_zero]
    exact rfl
  | cons a l ih =>
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.1 hx
    obtain ⟨w, hw, rfl⟩ := hu
    show c * (a * w + v) ∈ (fun x => (c * a) * x) '' S0 s + sumS s (l.map fun a => c * a)
    rw [mul_add, ← mul_assoc]
    exact Set.add_mem_add ⟨w, hw, rfl⟩ (ih ⟨v, hv, rfl⟩)

/-- The ideal of the sequence `s`. -/
def genAdm (s : ℕ → ℝ) : Adm where
  I := {A | ∃ m : ℝ, ∃ l : List ℝ, A ⊆ piece s m l}
  mono _ _ hA hBA := by
    obtain ⟨m, l, h⟩ := hA
    exact ⟨m, l, hBA.trans h⟩
  union A hA B hB := by
    obtain ⟨m, l, h⟩ := hA
    obtain ⟨m', l', h'⟩ := hB
    refine ⟨max m m', l ++ l', Set.union_subset (h.trans ?_) (h'.trans ?_)⟩
    · intro x hx
      obtain ⟨t, ht, y, hy, rfl⟩ := Set.mem_add.1 hx
      refine Set.add_mem_add ⟨le_trans (neg_le_neg (le_max_left _ _)) ht.1,
        le_trans ht.2 (le_max_left _ _)⟩ ?_
      rw [sumS_append, ← add_zero y]
      exact Set.add_mem_add hy (zero_mem_sumS s l')
    · intro x hx
      obtain ⟨t, ht, y, hy, rfl⟩ := Set.mem_add.1 hx
      refine Set.add_mem_add ⟨le_trans (neg_le_neg (le_max_right _ _)) ht.1,
        le_trans ht.2 (le_max_right _ _)⟩ ?_
      rw [sumS_append, ← zero_add y]
      exact Set.add_mem_add (zero_mem_sumS s l) hy
  single x := by
    refine ⟨|x|, [], Set.singleton_subset_iff.2 ?_⟩
    show x ∈ Set.Icc (-|x|) |x| + ({0} : Set ℝ)
    rw [Set.singleton_zero, add_zero]
    exact ⟨neg_abs_le x, le_abs_self x⟩
  sum A hA B hB := by
    obtain ⟨m, l, h⟩ := hA
    obtain ⟨m', l', h'⟩ := hB
    refine ⟨m + m', l ++ l', (Set.add_subset_add h h').trans ?_⟩
    unfold piece
    rw [add_add_add_comm, sumS_append]
    refine Set.add_subset_add (fun x hx => ?_) le_rfl
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.1 hx
    exact ⟨by linarith [hu.1, hv.1], by linarith [hu.2, hv.2]⟩
  dilate c A hA := by
    obtain ⟨m, l, h⟩ := hA
    refine ⟨|c| * m, l.map fun a => c * a, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht, y, hy, rfl⟩ := Set.mem_add.1 (h hx)
    show c * (t + y) ∈ piece s (|c| * m) (l.map fun a => c * a)
    rw [mul_add]
    refine Set.add_mem_add ?_ (dilate_sumS s c l ⟨y, hy, rfl⟩)
    have h1 : |c * t| ≤ |c| * m := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨ht.1, ht.2⟩) (abs_nonneg c)
    exact abs_le.1 h1
  unit := by
    refine ⟨1, [], fun x hx => ?_⟩
    show x ∈ Set.Icc (-1 : ℝ) 1 + ({0} : Set ℝ)
    rw [Set.singleton_zero, add_zero]
    exact ⟨hx.1.le, hx.2.le⟩

/-- A set of numbers within `1` of `-r` times a term lies in the ideal. -/
lemma mem_genAdm_near (s : ℕ → ℝ) (r : ℝ) (A : Set ℝ)
    (hA : ∀ x ∈ A, ∃ n : ℕ, |x - r * s n| ≤ 1) : A ∈ (genAdm s).I := by
  refine ⟨1, [r], fun x hx => ?_⟩
  obtain ⟨n, hn⟩ := hA x hx
  have h1 : x = (x - r * s n) + (r * s n + 0) := by ring
  rw [h1]
  refine Set.add_mem_add (abs_le.1 hn) (Set.add_mem_add ⟨s n, ?_, rfl⟩ rfl)
  exact Set.mem_insert_of_mem _ (Or.inl ⟨n, rfl⟩)

/-- The terms themselves lie in the ideal. -/
lemma range_mem_genAdm (t : ℕ → ℝ) (B : Set ℝ) (hB : ∀ x ∈ B, ∃ m : ℕ, x = t m) :
    B ∈ (genAdm t).I := by
  refine mem_genAdm_near t 1 B fun x hx => ?_
  obtain ⟨m, hm⟩ := hB x hx
  exact ⟨m, by rw [hm, one_mul, sub_self, abs_zero]; exact zero_le_one⟩

/-- A covering of the line by `t m - r * s n` gives the join. -/
theorem join_of_cover (s t : ℕ → ℝ) (r : ℝ)
    (h : ∀ x : ℝ, ∃ n m : ℕ, |x - (t m - r * s n)| ≤ 1) :
    IsFinestCommonCoarsening bohr (ofIdeal (genAdm s)) (ofIdeal (genAdm t)) := by
  refine (finest_eq_bohr_iff _ _).2
    ⟨{a | ∃ n : ℕ, |a - (-r) * s n| ≤ 1}, mem_genAdm_near s (-r) _ fun x hx => hx,
      Set.range t, range_mem_genAdm t _ (fun x hx => ?_), fun x => ?_⟩
  · obtain ⟨m, hm⟩ := hx
    exact ⟨m, hm.symm⟩
  · obtain ⟨n, m, hnm⟩ := h x
    refine ⟨x - t m, ⟨n, ?_⟩, t m, ⟨m, rfl⟩, by ring⟩
    have e1 : x - t m - (-r) * s n = x - (t m - r * s n) := by ring
    rw [e1]
    exact hnm

/-- Dense quotients: the join is the Bohr convergence. -/
theorem join_quotients {s t : ℕ → ℝ} (hs : Tendsto s atTop atTop) (ht : Tendsto t atTop atTop)
    (hs0 : ∀ n, 0 < s n) {u v : ℝ} (hu : 0 < u) (huv : u < v)
    (hd : ∀ c d : ℝ, u ≤ c → c < d → d ≤ v → ∃ n m : ℕ, t m / s n ∈ Set.Ioo c d) :
    IsFinestCommonCoarsening bohr (ofIdeal (genAdm s)) (ofIdeal (genAdm t)) := by
  obtain ⟨r, _, H⟩ := cover_of_quotients hs ht hs0 hu huv hd
  exact join_of_cover s t r H

/-- Two geometric sequences with irrational quotient of logarithms. -/
theorem join_geometric {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hθ : Irrational (Real.log p / Real.log q)) :
    IsFinestCommonCoarsening bohr (ofIdeal (genAdm fun n => p ^ n))
      (ofIdeal (genAdm fun m => q ^ m)) := by
  obtain ⟨r, _, H⟩ := geometric_cover hp hq hθ
  exact join_of_cover _ _ r H

/-- The powers of `2` and of `3`. -/
theorem join_two_three :
    IsFinestCommonCoarsening bohr (ofIdeal (genAdm fun n => (2 : ℝ) ^ n))
      (ofIdeal (genAdm fun m => (3 : ℝ) ^ m)) := by
  refine join_geometric one_lt_two (by norm_num) ?_
  have h2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  have h3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  rintro ⟨x, hx⟩
  have hx0 : 0 < x := by
    have : (0 : ℝ) < (x : ℝ) := by rw [hx]; exact div_pos h2 h3
    exact_mod_cast this
  set a : ℕ := x.num.toNat with ha
  set b : ℕ := x.den with hb
  have hnum : 0 < x.num := Rat.num_pos.2 hx0
  have haZ : (a : ℤ) = x.num := Int.toNat_of_nonneg hnum.le
  have ha0 : a ≠ 0 := by omega
  have hbR : (b : ℝ) ≠ 0 := by rw [hb]; exact_mod_cast x.den_nz
  have hxab : (x : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [Rat.cast_def, ← haZ, hb]
    norm_cast
  have h1 : (b : ℝ) * Real.log 2 = (a : ℝ) * Real.log 3 := by
    rw [hxab, div_eq_div_iff hbR h3.ne'] at hx
    linear_combination -hx
  have h4 : ((2 : ℝ) ^ b) = (3 : ℝ) ^ a := by
    have e1 : Real.log ((2 : ℝ) ^ b) = Real.log ((3 : ℝ) ^ a) := by
      rw [Real.log_pow, Real.log_pow]; exact h1
    exact Real.log_injOn_pos (Set.mem_Ioi.2 (pow_pos two_pos b))
      (Set.mem_Ioi.2 (pow_pos (by norm_num) a)) e1
  have h5 : (2 : ℕ) ^ b = 3 ^ a := by exact_mod_cast h4
  have h6 : Odd (3 ^ a : ℕ) := Odd.pow (by decide)
  have h7 : Even (2 ^ b : ℕ) := (Nat.even_pow.2 ⟨even_two, x.den_nz⟩)
  rw [h5] at h7
  exact (Nat.not_even_iff_odd.2 h6) h7

/-- `p ^ (n ^ 2)` and `q ^ (m ^ 2)` when the numbers `m² - θ n²` are dense in an interval. -/
theorem join_interval_dense {p q θ u v : ℝ} (hp : 1 < p) (hq : 1 < q) (hθ : p = q ^ θ)
    (huv : u < v)
    (hd : ∀ (N0 : ℕ) (c d : ℝ), u ≤ c → c < d → d ≤ v →
      ∃ N M : ℕ, N0 < N ∧ N0 < M ∧ (M : ℝ) ^ 2 - θ * (N : ℝ) ^ 2 ∈ Set.Ioo c d) :
    IsFinestCommonCoarsening bohr (ofIdeal (genAdm fun n => p ^ (n ^ 2)))
      (ofIdeal (genAdm fun m => q ^ (m ^ 2))) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ℚ
  obtain ⟨r, _, H⟩ := targets_of_dense hp hq hθ huv hd (fun k => (f k : ℝ)) (fun _ => 1 / 2)
    (fun _ => by norm_num)
  refine join_of_cover _ _ r fun x => ?_
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (show x - 1 / 2 < x + 1 / 2 by linarith)
  obtain ⟨k, hk⟩ := hf y
  obtain ⟨n, m, _, _, h⟩ := H k
  rw [hk] at h
  refine ⟨n, m, ?_⟩
  have h1 := abs_le.1 h
  exact abs_le.2 ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩

/-- The same when `√θ` is irrational and not badly approximable. -/
theorem join_not_badly_approximable {p q θ α : ℝ} (hp : 1 < p) (hq : 1 < q) (hθ : p = q ^ θ)
    (hα : α ^ 2 = θ) (hα0 : 0 < α) (hirr : Irrational α)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ N0 : ℕ, ∃ Q P : ℕ, N0 < Q ∧ (Q : ℝ) * |(Q : ℝ) * α - P| < ε) :
    IsFinestCommonCoarsening bohr (ofIdeal (genAdm fun n => p ^ (n ^ 2)))
      (ofIdeal (genAdm fun m => q ^ (m ^ 2))) := by
  obtain ⟨f, hf⟩ := exists_surjective_nat ℚ
  obtain ⟨r, _, H⟩ := targets_of_well hp hq hθ hα hα0 hirr hw (fun k => (f k : ℝ))
    (fun _ => 1 / 2) (fun _ => by norm_num)
  refine join_of_cover _ _ r fun x => ?_
  obtain ⟨y, hy1, hy2⟩ := exists_rat_btwn (show x - 1 / 2 < x + 1 / 2 by linarith)
  obtain ⟨k, hk⟩ := hf y
  obtain ⟨n, m, _, _, h⟩ := H k
  rw [hk] at h
  refine ⟨n, m, ?_⟩
  have h1 := abs_le.1 h
  exact abs_le.2 ⟨by linarith [h1.1, h1.2], by linarith [h1.1, h1.2]⟩

/-- Dense quotients: the Euclidean convergence is not the coarsest common refinement. -/
theorem refinement_quotients {s t : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    (ht : Tendsto t atTop atTop) (hs0 : ∀ n, 0 < s n) {u v : ℝ} (hu : 0 < u) (huv : u < v)
    (hd : ∀ c d : ℝ, u ≤ c → c < d → d ≤ v → ∃ n m : ℕ, t m / s n ∈ Set.Ioo c d) :
    ∃ F : Filter ℝ, F.NeBot ∧ (ofIdeal (genAdm s)).conv F 0 ∧ (ofIdeal (genAdm t)).conv F 0 ∧
      ¬ euclid.conv F 0 := by
  obtain ⟨r, _, H⟩ := targets_of_quotients hs ht hs0 hu huv hd (fun _ => 0) (fun _ => 1)
    (fun _ => one_pos)
  set X : Set ℝ := {x | ∃ n m : ℕ, x = t m ∧ |t m - r * s n| ≤ 1} with hX
  refine not_euclid_of_unbounded _ _ X (mem_genAdm_near s r X ?_) (range_mem_genAdm t X ?_) ?_
  · rintro x ⟨n, m, rfl, h⟩
    exact ⟨n, h⟩
  · rintro x ⟨n, m, rfl, _⟩
    exact ⟨m, rfl⟩
  · intro R
    obtain ⟨M, hM⟩ := eventually_atTop.1 (ht.eventually_gt_atTop R)
    obtain ⟨n, m, _, hm, h⟩ := H M
    rw [sub_zero] at h
    exact ⟨t m, ⟨n, m, rfl, h⟩, lt_of_lt_of_le (hM m hm.le) (le_abs_self _)⟩

/-- Two geometric sequences with irrational quotient of logarithms: the Euclidean convergence is
not the coarsest common refinement. -/
theorem refinement_geometric {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hθ : Irrational (Real.log p / Real.log q)) :
    ∃ F : Filter ℝ, F.NeBot ∧ (ofIdeal (genAdm fun n => p ^ n)).conv F 0 ∧
      (ofIdeal (genAdm fun m => q ^ m)).conv F 0 ∧ ¬ euclid.conv F 0 := by
  have hq0 : 0 < q := lt_trans one_pos hq
  have hp0 : 0 < p := lt_trans one_pos hp
  have hLq : 0 < Real.log q := Real.log_pos hq
  have hLp : 0 < Real.log p := Real.log_pos hp
  set θ : ℝ := Real.log p / Real.log q with hθdef
  have hθ0 : 0 < θ := div_pos hLp hLq
  have hpθ : p = q ^ θ := by
    rw [Real.rpow_def_of_pos hq0, hθdef, mul_div_cancel₀ _ hLq.ne', Real.exp_log hp0]
  refine refinement_quotients (s := fun n => p ^ n) (t := fun m => q ^ m) (u := 1) (v := 2)
    (tendsto_pow_atTop_atTop_of_one_lt hp) (tendsto_pow_atTop_atTop_of_one_lt hq)
    (fun n => pow_pos hp0 n) one_pos one_lt_two ?_
  intro c d hc hcd _
  have hc0 : 0 < c := lt_of_lt_of_le one_pos hc
  have hlog : Real.logb q c < Real.logb q d := Real.logb_lt_logb hq hc0 hcd
  obtain ⟨n, m, h1, h2⟩ := dense_nat_combination hθ hθ0 _ _ hlog
  refine ⟨n, m, ?_⟩
  have hquot : q ^ m / p ^ n = q ^ ((m : ℝ) - n * θ) := by
    rw [Real.rpow_sub hq0, Real.rpow_natCast, mul_comm, Real.rpow_mul hq0.le, ← hpθ,
      Real.rpow_natCast]
  show q ^ m / p ^ n ∈ Set.Ioo c d
  rw [hquot]
  have hd0 : 0 < d := lt_trans hc0 hcd
  constructor
  · have := (Real.rpow_lt_rpow_left_iff hq).2 h1
    rwa [Real.rpow_logb hq0 hq.ne' hc0] at this
  · have := (Real.rpow_lt_rpow_left_iff hq).2 h2
    rwa [Real.rpow_logb hq0 hq.ne' hd0] at this

/-! ### A check that the statement is not empty -/

/-- The ideal of the bounded sets, given as the sets inside some interval. -/
def boundedAdm : Adm where
  I := {A | ∃ m : ℝ, ∀ x ∈ A, |x| ≤ m}
  mono _ _ hA hBA := by
    obtain ⟨m, h⟩ := hA
    exact ⟨m, fun x hx => h x (hBA hx)⟩
  union A hA B hB := by
    obtain ⟨m, h⟩ := hA
    obtain ⟨m', h'⟩ := hB
    refine ⟨max m m', fun x hx => ?_⟩
    rcases hx with hx | hx
    · exact le_trans (h x hx) (le_max_left _ _)
    · exact le_trans (h' x hx) (le_max_right _ _)
  single x := ⟨|x|, fun y hy => by rw [Set.mem_singleton_iff.1 hy]⟩
  sum A hA B hB := by
    obtain ⟨m, h⟩ := hA
    obtain ⟨m', h'⟩ := hB
    refine ⟨m + m', ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact le_trans (abs_add_le a b) (add_le_add (h a ha) (h' b hb))
  dilate c A hA := by
    obtain ⟨m, h⟩ := hA
    refine ⟨|c| * m, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    show |c * x| ≤ |c| * m
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg c)
  unit := ⟨1, fun x hx => abs_le.2 ⟨hx.1.le, hx.2.le⟩⟩

/-- For the bounded sets the finest common coarsening is **not** the Bohr convergence. -/
theorem not_join_bounded :
    ¬ IsFinestCommonCoarsening bohr (ofIdeal boundedAdm) (ofIdeal boundedAdm) := by
  rw [finest_eq_bohr_iff]
  rintro ⟨A, ⟨m, hm⟩, B, ⟨m', hm'⟩, h⟩
  obtain ⟨a, ha, b, hb, hab⟩ := h (m + m' + 1)
  have h1 := le_trans (le_abs_self a) (hm a ha)
  have h2 := le_trans (le_abs_self b) (hm' b hb)
  linarith

end PVGFour

#print axioms PVGFour.join_two_three
#print axioms PVGFour.join_quotients
#print axioms PVGFour.join_interval_dense
#print axioms PVGFour.refinement_quotients
#print axioms PVGFour.refinement_geometric
#print axioms PVGFour.not_join_bounded
