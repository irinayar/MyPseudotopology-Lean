import LeanCheck.ThreePrimesDigitsM60

/-!
# ThreePrimesParentsM62: certificate, resonance, parents, neighbouring radii

* `certificate`: `E ≤ sqrt W + β`, with `W = q ∑ ν^2 - 1` for the sum `S` of the top digits.
* `beta_le_geom`: `β ≤ 4 p^(-(2m+1)) / (r (1 - p^(-2)))` when `2 ≤ r p^(2m+1)`.
* `parents`: `Δ - β ≤ E ≤ Δ + β`, with `Δ` the distance for the lower ball plus `S`.
* `resonance_classes`, `resonance`: at `q = p^(2m+1) + 1` the sum `S` of `k` top digits occupies
  at most `2 ⌊(r p^(2m+1) + 1) M⌋ + 1` classes, so its distance from uniform stays away from `0`.
* `radius_dist`, `radius_ratio`, `radius_bound`: balls of two radii.
* `stability_left`, `stability`: a change of the radius by `o(1/N)`.
* `stability_E`: the same for the distance of the residues, uniformly in the modulus.
* `boundary_third`, `boundary_above`, `boundary_gap`: at `p = 3` the radius `1/3` is exceptional.
No `sorry`, no new axiom.
-/

namespace ThreePrimesParentsM62

open Finset Real Filter ThreePrimesAllBlocksM54 ThreePrimesAllModuliM55 ThreePrimesSegmentsM56
  ThreePrimesDigitsM60
open scoped Classical Topology

variable {q : ℕ} [NeZero q]

lemma d1_law_one (F : Finset ℕ) : d1 (law (q := q) F 1) = E F q := by
  unfold d1 E
  refine sum_congr rfl (fun a _ => ?_)
  unfold law prR
  simp only [Nat.cast_one, one_mul]

noncomputable def beta (r : ℝ) (p m N : ℕ) : ℝ := ∑ j ∈ Ioc m N, 4 / (2 * r * (T p j : ℝ) - 2)

/-- the distance of the lower ball plus the top digits -/
lemma ball_close (θ : ℕ → ℝ) (r : ℝ) (p m N : ℕ) (hp : 0 < p) (hr : r < 1 / 2) (hmN : m ≤ N)
    (hbase : (ball θ r p m).Nonempty) (hT : ∀ j ∈ Ioc m N, 1 < r * (T p j : ℝ)) :
    ThreePrimesAllBlocksM54.dist (ball θ r p N)
        (ThreePrimesAllBlocksM54.ext θ r p (ball θ r p m) m (N - m)) ≤ beta r p m N
      ∧ (ThreePrimesAllBlocksM54.ext θ r p {0} m (N - m)).Nonempty := by
  have hmi : m + (N - m) = N := by omega
  obtain ⟨hd, _, hJ⟩ := dist_ball_ext θ r p m hp hr hbase (N - m) (by rwa [hmi])
  rw [hmi] at hd hJ
  exact ⟨hd, ext_nonempty (singleton_nonempty 0) _ (by rwa [hmi])⟩

/-- **The parents kept**: `Δ - β ≤ E ≤ Δ + β`. -/
theorem parents (θ : ℕ → ℝ) (r : ℝ) (p m N : ℕ) (hp : 0 < p) (hr : r < 1 / 2) (hmN : m ≤ N)
    (hbase : (ball θ r p m).Nonempty) (hT : ∀ j ∈ Ioc m N, 1 < r * (T p j : ℝ)) :
    |E (ball θ r p N) q - E (ThreePrimesAllBlocksM54.ext θ r p (ball θ r p m) m (N - m)) q|
      ≤ beta r p m N := by
  have hd := (ball_close θ r p m N hp hr hmN hbase hT).1
  have h1 := E_le_E_add_dist (ball θ r p N)
    (ThreePrimesAllBlocksM54.ext θ r p (ball θ r p m) m (N - m)) q
  have h2 := E_le_E_add_dist (ThreePrimesAllBlocksM54.ext θ r p (ball θ r p m) m (N - m))
    (ball θ r p N) q
  rw [ThreePrimesAllBlocksM54.dist_comm] at h2
  rw [abs_le]
  constructor <;> linarith

/-- **The certificate** `E ≤ sqrt W + β`. -/
theorem certificate (θ : ℕ → ℝ) (r : ℝ) (p m N : ℕ) (hp : 0 < p) (hr : r < 1 / 2) (hmN : m ≤ N)
    (hbase : (ball θ r p m).Nonempty) (hT : ∀ j ∈ Ioc m N, 1 < r * (T p j : ℝ)) :
    E (ball θ r p N) q
      ≤ √(q * ∑ a : ZMod q, prR (ThreePrimesAllBlocksM54.ext θ r p {0} m (N - m)) q a ^ 2 - 1)
        + beta r p m N := by
  obtain ⟨hd, hSne⟩ := ball_close θ r p m N hp hr hmN hbase hT
  set Y := ball θ r p m with hY
  set S := ThreePrimesAllBlocksM54.ext θ r p {0} m (N - m) with hS
  set X' := ThreePrimesAllBlocksM54.ext θ r p Y m (N - m) with hX'
  have hYlt : ∀ y ∈ Y, y < Q p (m + 1) := ball_lt hp m
  have hSdvd : ∀ s ∈ S, Q p (m + 1) ∣ s := ext_zero_multiple θ r p m hp (N - m)
  have hX'eq : X' = (Y ×ˢ S).image (fun ys => ys.1 + 1 * ys.2) := by
    rw [hX', ext_eq_sums]
    simp only [one_mul]
    rfl
  have hinj : Set.InjOn (fun ys : ℕ × ℕ => ys.1 + 1 * ys.2) (Y ×ˢ S : Finset (ℕ × ℕ)) := by
    rintro ⟨y, s⟩ h ⟨y', s'⟩ h' heq
    rw [mem_coe, mem_product] at h h'
    simp only [one_mul] at heq
    obtain ⟨w, hw⟩ := hSdvd s h.2
    obtain ⟨w', hw'⟩ := hSdvd s' h'.2
    have h1 : y = y' := by
      have := congrArg (fun n => n % Q p (m + 1)) heq
      simp only [hw, hw', Nat.add_mul_mod_self_left] at this
      rwa [Nat.mod_eq_of_lt (hYlt y h.1), Nat.mod_eq_of_lt (hYlt y' h'.1)] at this
    have h2 : s = s' := by omega
    rw [h1, h2]
  have h1 : E X' q ≤ E S q := by
    rw [← d1_law_one, ← d1_law_one, law_sum Y S 1 X' 1 hX'eq hinj]
    have e : conv (law (q := q) Y 1) (law S (1 * 1)) = conv (law (q := q) S 1) (law Y 1) := by
      funext a
      rw [mul_one]
      unfold conv
      refine (Equiv.sum_comp (Equiv.subLeft a) (fun b => law (q := q) Y 1 b
        * law S 1 (a - b))).symm.trans (sum_congr rfl (fun c _ => ?_))
      simp only [Equiv.subLeft_apply]
      rw [mul_comm, sub_sub_cancel]
    rw [e]
    exact d1_conv_le_left _ _ (law_nonneg Y 1) (sum_law Y 1 hbase)
  have h2 : E S q ≤ √(q * ∑ a : ZMod q, prR S q a ^ 2 - 1) := by
    have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have hsum : ∑ a : ZMod q, prR S q a = 1 := by
      rw [← sum_law (q := q) S 1 hSne]
      refine sum_congr rfl (fun a _ => ?_)
      unfold law prR
      simp only [Nat.cast_one, one_mul]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod q)))
      (f := fun a => |prR S q a - 1 / q|)
    rw [card_univ, ZMod.card] at hcs
    simp only [sq_abs] at hcs
    have hexp : (q : ℝ) * ∑ a : ZMod q, (prR S q a - 1 / q) ^ 2
        = q * ∑ a : ZMod q, prR S q a ^ 2 - 1 := by
      have h3 : ∀ a : ZMod q, (prR S q a - 1 / q) ^ 2
          = prR S q a ^ 2 - 2 / q * prR S q a + (1 / q) ^ 2 := fun a => by ring
      rw [sum_congr rfl (fun a _ => h3 a), sum_add_distrib, sum_sub_distrib, ← mul_sum, hsum,
        sum_const, card_univ, ZMod.card, nsmul_eq_mul]
      field_simp
      ring
    rw [hexp] at hcs
    have h0 : 0 ≤ E S q := sum_nonneg (fun _ _ => abs_nonneg _)
    refine le_trans (le_of_eq (Real.sqrt_sq h0).symm) (Real.sqrt_le_sqrt hcs)
  have h3 := E_le_E_add_dist (ball θ r p N) X' q
  linarith

/-! ### The resonance at `q = p^(2m+1) + 1` -/

def Msum (p k : ℕ) : ℕ := ∑ l ∈ range k, p ^ (l * (l + 1))

lemma resonance_rep (r : ℝ) (p m : ℕ) (hp : 0 < p) (hr : r < 1 / 2) (k : ℕ) :
    ∀ x ∈ ThreePrimesAllBlocksM54.ext (fun _ => 0) r p {0} m k, ∃ z : ℤ,
      |(z : ℝ)| ≤ (r * (p : ℝ) ^ (2 * m + 1) + 1) * Msum p k
        ∧ (x : ZMod (p ^ (2 * m + 1) + 1))
          = (p : ZMod (p ^ (2 * m + 1) + 1)) ^ (m ^ 2) * z := by
  induction k with
  | zero =>
    intro x hx
    rw [ThreePrimesAllBlocksM54.ext, mem_singleton] at hx
    exact ⟨0, by simp [Msum], by simp [hx]⟩
  | succ k ih =>
    intro x hx
    rw [ThreePrimesAllBlocksM54.ext, mem_image] at hx
    obtain ⟨⟨y, t⟩, hyt, rfl⟩ := hx
    rw [mem_product] at hyt
    obtain ⟨z, hz, hzc⟩ := ih y hyt.1
    set R := p ^ (2 * m + 1) with hR
    set Tj := T p (m + k + 1) with hTj
    have hTR : Tj = R * p ^ (2 * k) := by
      rw [hTj, T, hR, ← pow_add]
      congr 1
      omega
    have hT0 : (0 : ℝ) < Tj := by exact_mod_cast T_pos hp
    have htJ := hyt.2
    rw [J, ← hTj, Win, mem_filter, mem_range] at htJ
    obtain ⟨htT, hnd⟩ := htJ
    obtain ⟨n, hn⟩ := (nd_lt_iff _ _).mp hnd
    simp only [add_zero, sub_zero] at hn
    have htr : (0 : ℝ) ≤ (t : ℝ) / Tj ∧ (t : ℝ) / Tj < 1 := by
      refine ⟨by positivity, ?_⟩
      rw [div_lt_one hT0]
      exact_mod_cast htT
    have hn01 : n = 0 ∨ n = 1 := by
      rw [abs_lt] at hn
      have h1 : (-1 : ℝ) < n := by linarith [hn.1, hn.2]
      have h2 : (n : ℝ) < 2 := by linarith [hn.1, hn.2]
      have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
      have h2' : n < (2 : ℤ) := by exact_mod_cast h2
      omega
    set v : ℤ := (t : ℤ) - n * Tj with hv
    have hvr : |(v : ℝ)| < r * Tj := by
      have h1 : (v : ℝ) = ((t : ℝ) / Tj - n) * Tj := by
        rw [hv]
        push_cast
        field_simp
      rw [h1, abs_mul, abs_of_pos hT0]
      exact mul_lt_mul_of_pos_right hn hT0
    set w : ℤ := v - n * (p : ℤ) ^ (2 * k) with hw
    have hwr : |(w : ℝ)| ≤ (r * (R : ℝ) + 1) * (p : ℝ) ^ (2 * k) := by
      have h1 : |(w : ℝ)| ≤ |(v : ℝ)| + (p : ℝ) ^ (2 * k) := by
        have h2 : (w : ℝ) = (v : ℝ) + -((n : ℝ) * (p : ℝ) ^ (2 * k)) := by
          rw [hw]
          push_cast
          ring
        rw [h2]
        refine le_trans (abs_add_le _ _) (add_le_add le_rfl ?_)
        rw [abs_neg, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (p : ℝ) ^ (2 * k) by positivity)]
        refine mul_le_of_le_one_left (pow_nonneg (Nat.cast_nonneg p) _) ?_
        rcases hn01 with h | h <;> simp [h]
      have h3 : r * (Tj : ℝ) = r * R * (p : ℝ) ^ (2 * k) := by
        rw [hTR]
        push_cast
        ring
      have e : (r * (R : ℝ) + 1) * (p : ℝ) ^ (2 * k)
          = r * R * (p : ℝ) ^ (2 * k) + (p : ℝ) ^ (2 * k) := by ring
      linarith
    refine ⟨z + (-1) ^ k * (p : ℤ) ^ (k * (k - 1)) * w, ?_, ?_⟩
    · have h1 : (p : ℝ) ^ (k * (k - 1)) * (p : ℝ) ^ (2 * k) = (p : ℝ) ^ (k * (k + 1)) := by
        rw [← pow_add]
        congr 1
        rcases Nat.eq_zero_or_pos k with h | h
        · simp [h]
        · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
          rw [Nat.add_sub_cancel]
          ring
      have h2 : |((-1 : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1)) * (w : ℝ))|
          ≤ (r * (R : ℝ) + 1) * (p : ℝ) ^ (k * (k + 1)) := by
        rw [abs_mul, abs_mul, abs_neg_one_pow, one_mul,
          abs_of_nonneg (pow_nonneg (Nat.cast_nonneg p) _)]
        refine le_trans (mul_le_mul_of_nonneg_left hwr (pow_nonneg (Nat.cast_nonneg p) _))
          (le_of_eq ?_)
        rw [← h1]
        ring
      have h3 : (Msum p (k + 1) : ℝ) = Msum p k + (p : ℝ) ^ (k * (k + 1)) := by
        rw [Msum, sum_range_succ, Nat.cast_add, Nat.cast_pow]
        rfl
      have h4 : ((z + (-1) ^ k * (p : ℤ) ^ (k * (k - 1)) * w : ℤ) : ℝ)
          = (z : ℝ) + (-1 : ℝ) ^ k * (p : ℝ) ^ (k * (k - 1)) * (w : ℝ) := by
        push_cast
        ring
      have hRc : ((R : ℕ) : ℝ) = (p : ℝ) ^ (2 * m + 1) := by
        rw [hR]
        push_cast
        rfl
      rw [h4, h3, ← hRc]
      rw [← hRc] at hz
      refine le_trans (abs_add_le _ _) ?_
      rw [mul_add]
      exact add_le_add hz h2
    · have hR1 : ((p : ZMod (R + 1))) ^ (2 * m + 1) = -1 := by
        have h1 : ((R + 1 : ℕ) : ZMod (R + 1)) = 0 := ZMod.natCast_self _
        rw [Nat.cast_add, Nat.cast_one, hR, Nat.cast_pow] at h1
        exact eq_neg_of_add_eq_zero_left (hR ▸ h1)
      have hQ : ((Q p (m + k + 1) : ℕ) : ZMod (R + 1))
          = (p : ZMod (R + 1)) ^ (m ^ 2) * ((-1) ^ k * (p : ZMod (R + 1)) ^ (k * (k - 1))) := by
        have h1 : (m + k) ^ 2 = m ^ 2 + ((2 * m + 1) * k + k * (k - 1)) := by
          rcases Nat.eq_zero_or_pos k with h | h
          · simp [h]
          · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
            rw [Nat.add_sub_cancel]
            ring
        rw [Q_succ, Nat.cast_pow, h1, pow_add, pow_add, pow_mul (p : ZMod (R + 1)) (2 * m + 1), hR1]
      have ht : (t : ZMod (R + 1)) = (w : ZMod (R + 1)) := by
        have h1 : (t : ℤ) = v + n * (Tj : ℤ) := by
          rw [hv]
          ring
        have h2 : (t : ZMod (R + 1)) = (v : ZMod (R + 1)) + (n : ZMod (R + 1)) * (Tj : ZMod (R + 1)) := by
          have h3 := congrArg (fun a : ℤ => (a : ZMod (R + 1))) h1
          simpa using h3
        have h4 : (Tj : ZMod (R + 1)) = -(p : ZMod (R + 1)) ^ (2 * k) := by
          rw [hTR, Nat.cast_mul, Nat.cast_pow, hR, Nat.cast_pow, ← hR, hR1, neg_one_mul]
        rw [h2, h4, hw]
        push_cast
        ring
      push_cast
      rw [hzc]
      have h5 : ((Q p (m + k + 1) : ℕ) : ZMod (R + 1)) * (t : ZMod (R + 1))
          = (p : ZMod (R + 1)) ^ (m ^ 2) * ((-1) ^ k * (p : ZMod (R + 1)) ^ (k * (k - 1)) * w) := by
        rw [hQ, ht]
        ring
      rw [h5]
      ring

/-- `S` occupies few classes. -/
theorem resonance_classes (r : ℝ) (p m k : ℕ) (hp : 0 < p) (_hr0 : 0 < r) (hr : r < 1 / 2) :
    ((ThreePrimesAllBlocksM54.ext (fun _ => 0) r p {0} m k).image
        (fun x : ℕ => (x : ZMod (p ^ (2 * m + 1) + 1)))).card
      ≤ 2 * ⌊(r * (p : ℝ) ^ (2 * m + 1) + 1) * Msum p k⌋₊ + 1 := by
  set F := ⌊(r * (p : ℝ) ^ (2 * m + 1) + 1) * Msum p k⌋₊ with hF
  have hsub : (ThreePrimesAllBlocksM54.ext (fun _ => 0) r p {0} m k).image
        (fun x : ℕ => (x : ZMod (p ^ (2 * m + 1) + 1)))
      ⊆ (Icc (-(F : ℤ)) F).image (fun z : ℤ =>
          (p : ZMod (p ^ (2 * m + 1) + 1)) ^ (m ^ 2) * (z : ZMod (p ^ (2 * m + 1) + 1))) := by
    intro a ha
    rw [mem_image] at ha
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨z, hz, hzc⟩ := resonance_rep r p m hp hr k x hx
    rw [mem_image]
    refine ⟨z, mem_Icc.mpr ?_, hzc.symm⟩
    have h1 : z.natAbs ≤ F := by
      rw [hF]
      refine Nat.le_floor ?_
      have : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
        rw [Nat.cast_natAbs, Int.cast_abs]
      rw [this]
      exact hz
    omega
  refine le_trans (card_le_card hsub) (le_trans card_image_le ?_)
  rw [Int.card_Icc]
  omega

/-- a distribution carried by `s` classes -/
lemma carried (F : Finset ℕ) (hF : F.Nonempty) (s : ℕ)
    (hs : (F.image (fun x : ℕ => (x : ZMod q))).card ≤ s) :
    2 * (1 - (s : ℝ) / q) ≤ E F q ∧ (q : ℝ) / s ≤ q * ∑ a : ZMod q, prR F q a ^ 2 := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  set Z := F.image (fun x : ℕ => (x : ZMod q)) with hZ
  have hZne : Z.Nonempty := hF.image _
  have hZc : (0 : ℝ) < Z.card := by exact_mod_cast hZne.card_pos
  have hout : ∀ a : ZMod q, a ∉ Z → prR F q a = 0 := by
    intro a ha
    unfold prR
    have : F.filter (fun x : ℕ => (x : ZMod q) = a) = ∅ := by
      rw [filter_eq_empty_iff]
      intro x hx hc
      exact ha (hc ▸ mem_image_of_mem _ hx)
    rw [this]
    simp
  have hsum : ∑ a : ZMod q, prR F q a = 1 := by
    rw [← sum_law (q := q) F 1 hF]
    refine sum_congr rfl (fun a _ => ?_)
    unfold law prR
    simp only [Nat.cast_one, one_mul]
  have hsumZ : ∑ a ∈ Z, prR F q a = 1 := by
    rw [← hsum]
    exact sum_subset (subset_univ _) (fun a _ ha => hout a ha)
  have hs' : (Z.card : ℝ) ≤ s := by exact_mod_cast hs
  constructor
  · have h1 : ∑ a ∈ Z, (prR F q a - 1 / q) ≤ ∑ a ∈ Z, |prR F q a - 1 / q| :=
      sum_le_sum (fun a _ => le_abs_self _)
    have h2 : ∑ a ∈ Zᶜ, |prR F q a - 1 / q| = ∑ _a ∈ Zᶜ, (1 / (q : ℝ)) := by
      refine sum_congr rfl (fun a ha => ?_)
      rw [hout a (mem_compl.mp ha), zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    have h3 := sum_add_sum_compl Z (fun a => |prR F q a - 1 / q|)
    have h4 : ((Zᶜ).card : ℝ) = (q : ℝ) - Z.card := by
      rw [card_compl, ZMod.card, Nat.cast_sub]
      have := card_le_univ Z
      rwa [ZMod.card] at this
    rw [sum_sub_distrib, hsumZ, sum_const, nsmul_eq_mul] at h1
    rw [h2, sum_const, nsmul_eq_mul, h4] at h3
    unfold E
    have e : (1 : ℝ) - (Z.card : ℝ) * (1 / q) + ((q : ℝ) - Z.card) * (1 / q)
        = 2 * (1 - (Z.card : ℝ) / q) := by
      field_simp
      ring
    have h5 : (Z.card : ℝ) / q ≤ (s : ℝ) / q := div_le_div_of_nonneg_right hs' hqr.le
    linarith
  · have hcs := sq_sum_le_card_mul_sum_sq (s := Z) (f := fun a => prR F q a)
    rw [hsumZ, one_pow] at hcs
    have h1 : ∑ a ∈ Z, prR F q a ^ 2 ≤ ∑ a : ZMod q, prR F q a ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    have h2 : 1 ≤ (s : ℝ) * ∑ a : ZMod q, prR F q a ^ 2 :=
      le_trans hcs (mul_le_mul hs' h1 (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _))
    have hs0 : (0 : ℝ) < s := lt_of_lt_of_le hZc hs'
    rw [div_le_iff₀ hs0]
    have := mul_le_mul_of_nonneg_left h2 hqr.le
    have e : (q : ℝ) * ((s : ℝ) * ∑ a : ZMod q, prR F q a ^ 2)
        = (q : ℝ) * (∑ a : ZMod q, prR F q a ^ 2) * s := by ring
    linarith

/-- **The resonance**: the sum of `k` top digits stays away from uniform. -/
theorem resonance (r : ℝ) (p k : ℕ) (hp : 2 ≤ p) (hk : 1 ≤ k) (hr0 : 0 < r)
    (hr : r < 1 / (2 * Msum p k)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      2 * (1 - 2 * r * Msum p k) - ε
          ≤ E (ThreePrimesAllBlocksM54.ext (fun _ => 0) r p {0} m k) (p ^ (2 * m + 1) + 1)
        ∧ 1 / (2 * r * Msum p k) - 1 - ε
          ≤ ((p ^ (2 * m + 1) + 1 : ℕ) : ℝ) * (∑ a : ZMod (p ^ (2 * m + 1) + 1),
              prR (ThreePrimesAllBlocksM54.ext (fun _ => 0) r p {0} m k) (p ^ (2 * m + 1) + 1) a ^ 2)
            - 1 := by
  have hp0 : 0 < p := by omega
  have hpr : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  set M : ℝ := (Msum p k : ℝ) with hM
  have hM1 : 1 ≤ M := by
    have h1 : 1 ≤ Msum p k := by
      refine le_trans ?_ (single_le_sum (f := fun l => p ^ (l * (l + 1))) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr hk))
      simp
    rw [hM]
    exact_mod_cast h1
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM1
  have hrM : 2 * r * M < 1 := by
    rw [lt_div_iff₀ (by positivity)] at hr
    linarith
  have hr2 : r < 1 / 2 := by
    have h1 : r * 1 ≤ r * M := mul_le_mul_of_nonneg_left hM1 hr0.le
    linarith
  set x0 := 2 * r * M with hx0
  have hx00 : 0 < x0 := by positivity
  set η := min (ε / 2) (ε * x0 ^ 2 / 2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by positivity)
  have hlim : Tendsto (fun m : ℕ => (p : ℝ) ^ (2 * m + 1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hpr).comp (tendsto_atTop_mono (fun m => by simp only [id]; omega) tendsto_id)
  filter_upwards [hlim.eventually_ge_atTop ((2 * M + 1) / η)] with m hm
  set R : ℝ := (p : ℝ) ^ (2 * m + 1) with hR
  have hR0 : 0 < R := pow_pos (lt_trans one_pos hpr) _
  have hqc : ((p ^ (2 * m + 1) + 1 : ℕ) : ℝ) = R + 1 := by
    rw [hR]
    push_cast
    rfl
  have hne : (ThreePrimesAllBlocksM54.ext (fun _ => 0) r p {0} m k).Nonempty := by
    refine ext_nonempty (singleton_nonempty 0) _ (fun j _ => ⟨0, ?_⟩)
    rw [J, Win, mem_filter, mem_range]
    refine ⟨T_pos hp0, ?_⟩
    have : nd (0 : ℝ) = 0 := by simp [nd]
    simpa [this] using hr0
  set F := ⌊(r * R + 1) * M⌋₊ with hF
  have hcl := resonance_classes r p m k hp0 hr0 hr2
  rw [← hR, ← hM, ← hF] at hcl
  have h := carried (q := p ^ (2 * m + 1) + 1) _ hne (2 * F + 1) hcl
  rw [hqc] at h
  have hFle : (F : ℝ) ≤ (r * R + 1) * M := Nat.floor_le (by positivity)
  set s : ℝ := ((2 * F + 1 : ℕ) : ℝ) with hs
  have hs1 : 0 < s := by
    rw [hs]
    positivity
  have hsle : s ≤ (x0 + η) * (R + 1) := by
    have h1 : s ≤ x0 * R + (2 * M + 1) := by
      have e : x0 * R + (2 * M + 1) = 2 * ((r * R + 1) * M) + 1 := by
        rw [hx0]
        ring
      rw [hs, e]
      push_cast
      linarith
    rw [div_le_iff₀ hη0] at hm
    have e : (x0 + η) * (R + 1) = x0 * R + x0 + R * η + η := by ring
    linarith
  have hsq : s / (R + 1) ≤ x0 + η := by
    rw [div_le_iff₀ (by positivity)]
    exact hsle
  have hη1 : η ≤ ε / 2 := min_le_left _ _
  have hη2 : η ≤ ε * x0 ^ 2 / 2 := min_le_right _ _
  constructor
  · refine le_trans ?_ h.1
    linarith
  · rw [hqc]
    refine le_trans ?_ (sub_le_sub_right h.2 1)
    have h1 : 1 / (x0 + η) ≤ (R + 1) / s := by
      rw [div_le_div_iff₀ (by positivity) hs1, one_mul, mul_comm]
      exact hsle
    have h2 : 1 / x0 - ε ≤ 1 / (x0 + η) := by
      have h3 : 1 / x0 - 1 / (x0 + η) = η / (x0 * (x0 + η)) := by
        field_simp
        ring
      have h4 : η / (x0 * (x0 + η)) ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        have h5 : x0 ^ 2 ≤ x0 * (x0 + η) := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (by linarith) hx00.le
        have h6 := mul_le_mul_of_nonneg_left h5 hε.le
        have : 0 ≤ ε * x0 ^ 2 := by positivity
        linarith
      linarith
    linarith

/-! ### Balls of two radii -/

lemma ball_mono (θ : ℕ → ℝ) {r s : ℝ} (hrs : r ≤ s) (p n : ℕ) (hp : 0 < p) :
    ball θ r p n ⊆ ball θ s p n := by
  intro x hx
  rw [mem_ball_iff θ r p hp] at hx
  rw [mem_ball_iff θ s p hp]
  exact ⟨hx.1, fun j hj => lt_of_lt_of_le (hx.2 j hj) hrs⟩

lemma dist_subset {F G : Finset ℕ} (h : F ⊆ G) (hF : F.Nonempty) :
    ThreePrimesAllBlocksM54.dist F G = 2 * (1 - (F.card : ℝ) / G.card) := by
  have hf : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  have hfg : (F.card : ℝ) ≤ G.card := by exact_mod_cast card_le_card h
  have hg : (0 : ℝ) < G.card := lt_of_lt_of_le hf hfg
  rw [ThreePrimesAllBlocksM54.dist_eq_sum F G G (union_subset h subset_rfl),
    ← sum_sdiff h]
  have h1 : ∑ x ∈ G \ F, |prob F x - prob G x| = ∑ _x ∈ G \ F, 1 / (G.card : ℝ) := by
    refine sum_congr rfl (fun x hx => ?_)
    rw [Finset.mem_sdiff] at hx
    simp [prob, hx.1, hx.2]
  have h2 : ∑ x ∈ F, |prob F x - prob G x| = ∑ _x ∈ F, (1 / (F.card : ℝ) - 1 / G.card) := by
    refine sum_congr rfl (fun x hx => ?_)
    simp only [prob, ite_eq_left hx, ite_eq_left (h hx)]
    rw [abs_of_nonneg]
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le hf hfg
  rw [h1, h2, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_sdiff_of_subset h,
    Nat.cast_sub (card_le_card h)]
  field_simp
  ring

/-- (a) the exact distance between the balls of two radii -/
theorem radius_dist (θ : ℕ → ℝ) {r s : ℝ} (hrs : r ≤ s) (p N : ℕ) (hp : 0 < p)
    (hne : (ball θ r p N).Nonempty) :
    ThreePrimesAllBlocksM54.dist (ball θ r p N) (ball θ s p N)
        = 2 * (1 - ((ball θ r p N).card : ℝ) / (ball θ s p N).card)
      ∧ |E (ball θ r p N) q - E (ball θ s p N) q|
        ≤ ThreePrimesAllBlocksM54.dist (ball θ r p N) (ball θ s p N) := by
  refine ⟨dist_subset (ball_mono θ hrs p N hp) hne, ?_⟩
  have h1 := E_le_E_add_dist (ball θ r p N) (ball θ s p N) q
  have h2 := E_le_E_add_dist (ball θ s p N) (ball θ r p N) q
  rw [ThreePrimesAllBlocksM54.dist_comm (ball θ s p N)] at h2
  rw [abs_le]
  constructor <;> linarith

lemma card_ball_succ_le (θ : ℕ → ℝ) (r : ℝ) (p m : ℕ) (hp : 0 < p) (hr0 : 0 < r) (hr : r < 1 / 2) :
    ((ball θ r p (m + 1)).card : ℝ) ≤ (ball θ r p m).card * (2 * r * (T p (m + 1) : ℝ) + 1) := by
  set A := ball θ r p m with hA
  set Sg := (A ×ˢ range (T p (m + 1))).filter (fun yt => yt.2 ∈ H θ r p (m + 1) yt.1) with hSg
  have h1 : (ball θ r p (m + 1)).card ≤ Sg.card := by
    have h2 : ball θ r p (m + 1) = Sg.image (fun yt => yt.1 + Q p (m + 1) * yt.2) := rfl
    rw [h2]
    exact card_image_le
  have hfib : ∀ y ∈ A, (Sg.filter (fun yt => yt.1 = y)) = ({y} ×ˢ H θ r p (m + 1) y) := by
    intro y hy
    ext ⟨a, t⟩
    simp only [hSg, mem_filter, mem_product, mem_singleton, mem_range]
    constructor
    · rintro ⟨⟨_, ht⟩, rfl⟩
      exact ⟨rfl, ht⟩
    · rintro ⟨rfl, ht⟩
      exact ⟨⟨⟨hy, mem_H_lt ht⟩, ht⟩, rfl⟩
  have hScard : Sg.card = ∑ y ∈ A, (H θ r p (m + 1) y).card := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := A)
      (fun yt hyt => (mem_product.mp (filter_subset _ _ hyt)).1)]
    refine sum_congr rfl (fun y hy => ?_)
    rw [hfib y hy, card_product, card_singleton, one_mul]
  have h3 : ((ball θ r p (m + 1)).card : ℝ) ≤ ∑ y ∈ A, ((H θ r p (m + 1) y).card : ℝ) := by
    rw [hScard] at h1
    exact_mod_cast h1
  refine le_trans h3 ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum (fun y _ => ?_)
  have := (abs_le.mp (last_block_card θ r p m y hp hr0 hr)).2
  linarith

/-- (b) the ratio of the sizes -/
theorem radius_ratio (r s : ℝ) (p m N : ℕ) (hp : 0 < p) (hrs : r ≤ s) (hs : s < 1 / 2)
    (hr0 : 0 < r) (hmN : m ≤ N) (hT : 1 < r * (T p (m + 1) : ℝ)) :
    ((ball (fun _ => 0) r p m).card : ℝ) / (ball (fun _ => 0) s p m).card
        * ∏ j ∈ Ioc m N, (r * (T p j : ℝ) - 1) / (s * (T p j : ℝ) + 1)
      ≤ ((ball (fun _ => 0) r p N).card : ℝ) / (ball (fun _ => 0) s p N).card := by
  have hs0 : 0 < s := lt_of_lt_of_le hr0 hrs
  have hr : r < 1 / 2 := lt_of_le_of_lt hrs hs
  have hne : ∀ t : ℝ, 0 < t → ∀ n, (0 : ℝ) < (ball (fun _ => 0) t p n).card := fun t ht n => by
    have : (ball (fun _ => 0) t p n).Nonempty := ⟨0, zero_mem_ball t p hp ht n⟩
    exact_mod_cast this.card_pos
  induction N, hmN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hTn : 1 < r * (T p (n + 1) : ℝ) :=
      lt_of_lt_of_le hT (mul_T_mono hr0.le hp (by omega))
    have hTr : (0 : ℝ) < T p (n + 1) := by exact_mod_cast T_pos hp
    have h1 := card_ball_succ_ge (fun _ => 0) r p n hp hr hTn
    have h2 := card_ball_succ_le (fun _ => 0) s p n hp hs0 hs
    rw [prod_Ioc_succ_top hn, ← mul_assoc]
    set f := (r * (T p (n + 1) : ℝ) - 1) / (s * (T p (n + 1) : ℝ) + 1) with hf
    have hf0 : 0 ≤ f := div_nonneg (by linarith) (by positivity)
    refine le_trans (mul_le_mul_of_nonneg_right ih hf0) ?_
    have h3 : ((ball (fun _ => 0) r p n).card : ℝ) * (2 * (r * (T p (n + 1) : ℝ) - 1))
        ≤ (ball (fun _ => 0) r p (n + 1)).card :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) h1
    have h4 : ((ball (fun _ => 0) s p (n + 1)).card : ℝ)
        ≤ (ball (fun _ => 0) s p n).card * (2 * (s * (T p (n + 1) : ℝ) + 1)) :=
      le_trans h2 (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
    have e : ((ball (fun _ => 0) r p n).card : ℝ) / (ball (fun _ => 0) s p n).card * f
        = (((ball (fun _ => 0) r p n).card : ℝ) * (2 * (r * (T p (n + 1) : ℝ) - 1)))
          / (((ball (fun _ => 0) s p n).card : ℝ) * (2 * (s * (T p (n + 1) : ℝ) + 1))) := by
      rw [hf]
      have h5 : ((ball (fun _ => 0) s p n).card : ℝ) ≠ 0 := (hne s hs0 n).ne'
      have h6 : s * (T p (n + 1) : ℝ) + 1 ≠ 0 := by
        have : 0 < s * (T p (n + 1) : ℝ) + 1 := by positivity
        exact this.ne'
      field_simp
    rw [e]
    refine div_le_div₀ (Nat.cast_nonneg _) h3 (hne s hs0 (n + 1)) h4

/-- `∑_{m < j ≤ N} 1 / T j` -/
lemma sum_inv_T (p m N : ℕ) (hp : 2 ≤ p) (hmN : m ≤ N) :
    ∑ j ∈ Ioc m N, 1 / (T p j : ℝ) ≤ ((p : ℝ)⁻¹) ^ (2 * m + 1) / (1 - ((p : ℝ)⁻¹) ^ 2) := by
  have hpr : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  set w : ℝ := (p : ℝ)⁻¹ with hw
  have hw0 : 0 < w := inv_pos.mpr (lt_trans one_pos hpr)
  have hw1 : w < 1 := inv_lt_one_of_one_lt₀ hpr
  have hden : 0 < 1 - w ^ 2 := by nlinarith
  have hterm : ∀ j ∈ Ioc m N, 1 / (T p j : ℝ) = w ^ (2 * j - 1) := by
    intro j _
    rw [T, hw, inv_pow, one_div, Nat.cast_pow]
  have key : ∀ n, m ≤ n → (∑ j ∈ Ioc m n, w ^ (2 * j - 1)) * (1 - w ^ 2)
      = w ^ (2 * m + 1) - w ^ (2 * n + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Ioc_succ_top hn, add_mul, ih]
      have e1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
      have e2 : w ^ (2 * (n + 1) + 1) = w ^ (2 * n + 1) * w ^ 2 := by
        rw [← pow_add]
        congr 1
      rw [e1, e2]
      ring
  rw [sum_congr rfl hterm, le_div_iff₀ hden, key N hmN]
  have := pow_nonneg hw0.le (2 * N + 1)
  linarith

/-- (c) the bound for the distance between the two balls -/
theorem radius_bound (r s : ℝ) (p m N : ℕ) (hp : 2 ≤ p) (hrs : r ≤ s) (hs : s < 1 / 2)
    (hr0 : 0 < r) (hmN : m ≤ N) (hT : 1 < r * (T p (m + 1) : ℝ)) :
    ThreePrimesAllBlocksM54.dist (ball (fun _ => 0) r p N) (ball (fun _ => 0) s p N)
      ≤ 2 * (1 - ((ball (fun _ => 0) r p m).card : ℝ) / (ball (fun _ => 0) s p m).card
          + ((N - m : ℕ) : ℝ) * (s - r) / s
          + 2 * ((p : ℝ)⁻¹) ^ (2 * m + 1) / (s * (1 - ((p : ℝ)⁻¹) ^ 2))) := by
  have hp0 : 0 < p := by omega
  have hs0 : 0 < s := lt_of_lt_of_le hr0 hrs
  have hne : (ball (fun _ => 0) r p N).Nonempty := ⟨0, zero_mem_ball r p hp0 hr0 N⟩
  rw [(radius_dist (q := 1) (fun _ => 0) hrs p N hp0 hne).1]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have hratio := radius_ratio r s p m N hp0 hrs hs hr0 hmN hT
  set α := ((ball (fun _ => 0) r p m).card : ℝ) / (ball (fun _ => 0) s p m).card with hα
  set f : ℕ → ℝ := fun j => (r * (T p j : ℝ) - 1) / (s * (T p j : ℝ) + 1) with hf
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hα1 : α ≤ 1 := by
    refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
    exact_mod_cast card_le_card (ball_mono (fun _ => 0) hrs p m hp0)
  have hTj : ∀ j ∈ Ioc m N, 1 < r * (T p j : ℝ) := fun j hj =>
    lt_of_lt_of_le hT (mul_T_mono hr0.le hp0 (by rw [mem_Ioc] at hj; omega))
  have hfj : ∀ j ∈ Ioc m N, 0 ≤ f j ∧ f j ≤ 1 ∧ 1 - f j ≤ (s - r) / s + 2 / s * (1 / (T p j : ℝ)) := by
    intro j hj
    have h1 := hTj j hj
    have hTr : (0 : ℝ) < T p j := by exact_mod_cast T_pos hp0
    have hden : (0 : ℝ) < s * (T p j : ℝ) + 1 := by positivity
    have h2 : r * (T p j : ℝ) ≤ s * (T p j : ℝ) := mul_le_mul_of_nonneg_right hrs hTr.le
    refine ⟨div_nonneg (by linarith) hden.le, ?_, ?_⟩
    · rw [hf]
      dsimp only
      rw [div_le_one hden]
      linarith
    · have h3 : 1 - f j = ((s - r) * (T p j : ℝ) + 2) / (s * (T p j : ℝ) + 1) := by
        rw [hf]
        dsimp only
        field_simp
        ring
      have h4 : (s - r) / s + 2 / s * (1 / (T p j : ℝ))
          = ((s - r) * (T p j : ℝ) + 2) / (s * (T p j : ℝ)) := by
        field_simp
      rw [h3, h4]
      have h5 : 0 ≤ (s - r) * (T p j : ℝ) := mul_nonneg (by linarith) hTr.le
      exact div_le_div_of_nonneg_left (by linarith) (mul_pos hs0 hTr) (by linarith)
  have hprod : ∀ I : Finset ℕ, I ⊆ Ioc m N → 1 - ∑ j ∈ I, (1 - f j) ≤ ∏ j ∈ I, f j := by
    intro I hI
    induction I using Finset.induction with
    | empty => simp
    | insert a I ha ih =>
      have haN := hI (mem_insert_self a I)
      have hIN : I ⊆ Ioc m N := fun x hx => hI (mem_insert_of_mem hx)
      have h1 := ih hIN
      have h2 := hfj a haN
      rw [sum_insert ha, prod_insert ha]
      have h3 : 0 ≤ ∑ j ∈ I, (1 - f j) :=
        sum_nonneg (fun j hj => by linarith [(hfj j (hIN hj)).2.1])
      have h4 : ∏ j ∈ I, f j ≤ 1 :=
        prod_le_one₀ (fun j hj => (hfj j (hIN hj)).1) (fun j hj => (hfj j (hIN hj)).2.1)
      have h5 := mul_le_mul_of_nonneg_left h1 h2.1
      have h6 : 0 ≤ (1 - f a) * ∑ j ∈ I, (1 - f j) := mul_nonneg (by linarith [h2.2.1]) h3
      have e1 : f a * (1 - ∑ j ∈ I, (1 - f j))
          = f a - ∑ j ∈ I, (1 - f j) + (1 - f a) * ∑ j ∈ I, (1 - f j) := by ring
      linarith
  have hP := hprod (Ioc m N) subset_rfl
  have hP1 : ∏ j ∈ Ioc m N, f j ≤ 1 :=
    prod_le_one₀ (fun j hj => (hfj j hj).1) (fun j hj => (hfj j hj).2.1)
  have hsum : ∑ j ∈ Ioc m N, (1 - f j)
      ≤ ((N - m : ℕ) : ℝ) * (s - r) / s
        + 2 * ((p : ℝ)⁻¹) ^ (2 * m + 1) / (s * (1 - ((p : ℝ)⁻¹) ^ 2)) := by
    refine le_trans (sum_le_sum (fun j hj => (hfj j hj).2.2)) ?_
    rw [sum_add_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul, ← mul_sum]
    refine add_le_add (le_of_eq (by ring)) ?_
    refine le_trans (mul_le_mul_of_nonneg_left (sum_inv_T p m N hp hmN) (by positivity))
      (le_of_eq ?_)
    rw [div_mul_div_comm]
  have h7 : 1 - α * ∏ j ∈ Ioc m N, f j ≤ (1 - α) + ∑ j ∈ Ioc m N, (1 - f j) := by
    have h8 : α * (1 - ∏ j ∈ Ioc m N, f j) ≤ 1 * (1 - ∏ j ∈ Ioc m N, f j) :=
      mul_le_mul_of_nonneg_right hα1 (by linarith)
    have e : α * (1 - ∏ j ∈ Ioc m N, f j) = α - α * ∏ j ∈ Ioc m N, f j := by ring
    linarith
  linarith

/-- the second statement of part (a) of the certificate: the size of `β` -/
theorem beta_le_geom (r : ℝ) (p m N : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hmN : m ≤ N)
    (hT : 2 ≤ r * (T p (m + 1) : ℝ)) :
    beta r p m N ≤ 4 * ((p : ℝ)⁻¹) ^ (2 * m + 1) / (r * (1 - ((p : ℝ)⁻¹) ^ 2)) := by
  have hp0 : 0 < p := by omega
  have h1 : ∀ j ∈ Ioc m N, 4 / (2 * r * (T p j : ℝ) - 2) ≤ 4 / r * (1 / (T p j : ℝ)) := by
    intro j hj
    have h2 : 2 ≤ r * (T p j : ℝ) :=
      le_trans hT (mul_T_mono hr0.le hp0 (by rw [mem_Ioc] at hj; omega))
    have hTr : (0 : ℝ) < T p j := by exact_mod_cast T_pos hp0
    have e : 4 / r * (1 / (T p j : ℝ)) = 4 / (r * (T p j : ℝ)) := by
      rw [div_mul_div_comm, mul_one]
    rw [e]
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hr0 hTr) (by linarith)
  unfold beta
  refine le_trans (sum_le_sum h1) ?_
  rw [← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left (sum_inv_T p m N hp hmN) (by positivity))
    (le_of_eq ?_)
  rw [div_mul_div_comm]

/-! ### A change of the radius by `o(1/N)` -/

lemma stability_aux (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2) (h : ℕ → ℝ)
    (hh : Tendsto (fun N : ℕ => (N : ℝ) * |h N|) atTop (𝓝 0))
    (hsame : ∀ M, ∀ᶠ N in atTop, ball (fun _ => 0) (r + h N) p M = ball (fun _ => 0) r p M) :
    Tendsto (fun N => ThreePrimesAllBlocksM54.dist (ball (fun _ => 0) (r + h N) p N)
      (ball (fun _ => 0) r p N)) atTop (𝓝 0) := by
  have hp0 : 0 < p := by omega
  have hpr : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  set w : ℝ := (p : ℝ)⁻¹ with hw
  have hw0 : 0 < w := inv_pos.mpr (lt_trans one_pos hpr)
  have hw1 : w < 1 := inv_lt_one_of_one_lt₀ hpr
  have hden : 0 < 1 - w ^ 2 := by nlinarith
  have habs : Tendsto (fun N => |h N|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall (fun N => abs_nonneg _)) ?_ hh
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hN)
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- choose the depth
  set C := 4 / (r / 2 * (1 - w ^ 2)) with hC
  have hC0 : 0 < C := by positivity
  have hwlim : Tendsto (fun M : ℕ => C * w ^ (2 * M + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun M : ℕ => 2 * M + 1) atTop atTop :=
      tendsto_atTop_mono (fun M => by simp only [id]; omega) tendsto_id
    have h2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hw0.le hw1).comp h1).const_mul C
    rw [mul_zero] at h2
    exact h2
  have hTlim : Tendsto (fun M : ℕ => (r / 2) * (p : ℝ) ^ M) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hpr).const_mul_atTop (by positivity)
  obtain ⟨M, hM1, hM2⟩ := ((hwlim.eventually_lt_const (show 0 < ε / 2 by linarith)).and
    (hTlim.eventually_gt_atTop 1)).exists
  have hTM : 1 < r / 2 * (T p (M + 1) : ℝ) := by
    refine lt_of_lt_of_le hM2 (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : p ^ M ≤ T p (M + 1) := Nat.pow_le_pow_right hp0 (by omega)
    exact_mod_cast this
  have hsmall : ∀ᶠ N in atTop, |h N| < min (r / 2) (1 / 2 - r) :=
    habs.eventually_lt_const (lt_min (by linarith) (by linarith))
  have hNh : ∀ᶠ N : ℕ in atTop, 2 * ((N : ℝ) * |h N|) / (r / 2) < ε / 2 := by
    have h1 := (hh.const_mul 2).div_const (r / 2)
    rw [mul_zero, zero_div] at h1
    exact h1.eventually_lt_const (by linarith)
  filter_upwards [hsame M, hsmall, hNh, eventually_ge_atTop M] with N hs1 hs2 hs3 hMN
  have hh1 : |h N| < r / 2 := lt_of_lt_of_le hs2 (min_le_left _ _)
  have hh2 : |h N| < 1 / 2 - r := lt_of_lt_of_le hs2 (min_le_right _ _)
  rw [abs_lt] at hh1 hh2
  set a := min r (r + h N) with ha
  set b := max r (r + h N) with hb
  have hab : a ≤ b := min_le_max
  have har : r / 2 < a := lt_min (by linarith) (by linarith [hh1.1])
  have hbr : b < 1 / 2 := max_lt hr (by linarith [hh2.2])
  have hrb : r ≤ b := le_max_left _ _
  have hba : b - a = |h N| := by
    rw [ha, hb, max_sub_min_eq_abs, add_sub_cancel_left]
  have ha0 : 0 < a := lt_trans (by positivity) har
  have haT : 1 < a * (T p (M + 1) : ℝ) :=
    lt_of_lt_of_le hTM (mul_le_mul_of_nonneg_right har.le (Nat.cast_nonneg _))
  have hsameab : ball (fun _ => 0) a p M = ball (fun _ => 0) b p M := by
    rcases le_total r (r + h N) with hc | hc
    · rw [ha, hb, min_eq_left hc, max_eq_right hc]
      exact hs1.symm
    · rw [ha, hb, min_eq_right hc, max_eq_left hc]
      exact hs1
  have hdist : ThreePrimesAllBlocksM54.dist (ball (fun _ => 0) (r + h N) p N)
      (ball (fun _ => 0) r p N)
      = ThreePrimesAllBlocksM54.dist (ball (fun _ => 0) a p N) (ball (fun _ => 0) b p N) := by
    rcases le_total r (r + h N) with hc | hc
    · rw [ha, hb, min_eq_left hc, max_eq_right hc, ThreePrimesAllBlocksM54.dist_comm]
    · rw [ha, hb, min_eq_right hc, max_eq_left hc]
  have h1 := radius_bound a b p M N hp hab hbr ha0 hMN haT
  have hKb : (0 : ℝ) < (ball (fun _ => 0) b p M).card := by
    have : (ball (fun _ => 0) b p M).Nonempty :=
      ⟨0, zero_mem_ball b p hp0 (lt_of_lt_of_le ha0 hab) M⟩
    exact_mod_cast this.card_pos
  rw [hsameab, div_self hKb.ne', sub_self, zero_add, hba, ← hw] at h1
  have hnonneg : 0 ≤ ThreePrimesAllBlocksM54.dist (ball (fun _ => 0) (r + h N) p N)
      (ball (fun _ => 0) r p N) := sum_nonneg (fun _ _ => abs_nonneg _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg, hdist]
  refine lt_of_le_of_lt h1 ?_
  have hb2 : r / 2 ≤ b := le_trans (by linarith) hrb
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb2
  have t1 : ((N - M : ℕ) : ℝ) * |h N| / b ≤ (N : ℝ) * |h N| / (r / 2) := by
    refine div_le_div₀ (by positivity) ?_ (by positivity) hb2
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    exact_mod_cast Nat.sub_le N M
  have t2 : 2 * w ^ (2 * M + 1) / (b * (1 - w ^ 2))
      ≤ 2 * w ^ (2 * M + 1) / (r / 2 * (1 - w ^ 2)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right hb2 hden.le)
  have e1 : 2 * ((N : ℝ) * |h N|) / (r / 2) = 2 * ((N : ℝ) * |h N| / (r / 2)) := by ring
  have e2 : C * w ^ (2 * M + 1) = 2 * (2 * w ^ (2 * M + 1) / (r / 2 * (1 - w ^ 2))) := by
    rw [hC]
    ring
  linarith

/-- **Stability from below**, and from above when `r` is not of the form `a / p^k`. -/
theorem stability (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2) (h : ℕ → ℝ)
    (hh : Tendsto (fun N : ℕ => (N : ℝ) * |h N|) atTop (𝓝 0))
    (hside : (∀ N, h N ≤ 0) ∨ ∀ (a : ℤ) (k : ℕ), r ≠ (a : ℝ) / (p : ℝ) ^ k) :
    Tendsto (fun N => ThreePrimesAllBlocksM54.dist (ball (fun _ => 0) (r + h N) p N)
      (ball (fun _ => 0) r p N)) atTop (𝓝 0) := by
  have hp0 : 0 < p := by omega
  refine stability_aux r p hp hr0 hr h hh (fun M => ?_)
  have habs : Tendsto (fun N => |h N|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall (fun N => abs_nonneg _)) ?_ hh
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hN)
  -- every element of the ball of radius `r` stays inside
  have hin : ∀ᶠ N in atTop, ball (fun _ => 0) r p M ⊆ ball (fun _ => 0) (r + h N) p M := by
    have h1 : ∀ x ∈ ball (fun _ => 0) r p M, ∀ᶠ N in atTop, ∀ j ∈ Icc 1 M,
        nd ((x : ℝ) / (p : ℝ) ^ (j ^ 2) - 0) < r + h N := by
      intro x hx
      rw [eventually_all_finset]
      intro j hj
      have h2 := ((mem_ball_iff _ _ _ hp0 _ _).mp hx).2 j hj
      filter_upwards [habs.eventually_lt_const (sub_pos.mpr h2)] with N hN
      have := (abs_lt.mp hN).1
      linarith
    rw [← eventually_all_finset] at h1
    filter_upwards [h1] with N hN x hx
    rw [mem_ball_iff _ _ _ hp0]
    exact ⟨((mem_ball_iff _ _ _ hp0 _ _).mp hx).1, hN x hx⟩
  -- and nothing new enters
  have hout : ∀ᶠ N in atTop, ball (fun _ => 0) (r + h N) p M ⊆ ball (fun _ => 0) r p M := by
    rcases hside with hneg | hform
    · exact Eventually.of_forall (fun N =>
        ball_mono _ (by linarith [hneg N]) p M hp0)
    have h1 : ∀ x ∈ range (p ^ (M ^ 2)), ∀ᶠ N in atTop,
        x ∈ ball (fun _ => 0) (r + h N) p M → x ∈ ball (fun _ => 0) r p M := by
      intro x hx
      by_cases hxb : x ∈ ball (fun _ => 0) r p M
      · exact Eventually.of_forall (fun _ _ => hxb)
      have h2 : ∃ j ∈ Icc 1 M, r < nd ((x : ℝ) / (p : ℝ) ^ (j ^ 2) - 0) := by
        by_contra hc
        push Not at hc
        refine hxb ((mem_ball_iff _ _ _ hp0 _ _).mpr ⟨mem_range.mp hx, fun j hj => ?_⟩)
        refine lt_of_le_of_ne (hc j hj) (fun heq => ?_)
        have hpj : (p : ℝ) ^ (j ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp0.ne')
        set y := (x : ℝ) / (p : ℝ) ^ (j ^ 2) - 0 with hy
        set n := round y with hn
        have h3 : nd y = |y - n| := rfl
        have h4 : ∃ a : ℤ, y - n = (a : ℝ) / (p : ℝ) ^ (j ^ 2) := by
          refine ⟨(x : ℤ) - n * (p : ℤ) ^ (j ^ 2), ?_⟩
          rw [hy, sub_zero]
          push_cast
          field_simp
        obtain ⟨a, ha⟩ := h4
        rw [h3, ha] at heq
        refine hform |a| (j ^ 2) ?_
        rw [← heq, abs_div,
          abs_of_nonneg (show (0 : ℝ) ≤ (p : ℝ) ^ (j ^ 2) by positivity), Int.cast_abs]
      obtain ⟨j, hj, hlt⟩ := h2
      filter_upwards [habs.eventually_lt_const (sub_pos.mpr hlt)] with N hN hmem
      have h3 := ((mem_ball_iff _ _ _ hp0 _ _).mp hmem).2 j hj
      have := (abs_lt.mp hN).2
      linarith
    rw [← eventually_all_finset] at h1
    filter_upwards [h1] with N hN x hx
    exact hN x (mem_range.mpr ((mem_ball_iff _ _ _ hp0 _ _).mp hx).1) hx
  filter_upwards [hin, hout] with N h1 h2
  exact Finset.Subset.antisymm h2 h1

/-! ### The radius `1/3` for `p = 3` -/

lemma d1_three (ν : ZMod 3 → ℝ) (a : ℝ) (ha : ∀ x, a ≤ ν x) (hs : ∑ x, ν x = 1) :
    ∑ x : ZMod 3, |ν x - 1 / 3| ≤ 4 / 3 * (1 - 3 * a) := by
  have h3 : ∀ f : ZMod 3 → ℝ, ∑ x : ZMod 3, f x = f 0 + f 1 + f 2 := fun f =>
    Fin.sum_univ_three f
  rw [h3] at hs ⊢
  have h0 := ha 0
  have h1 := ha 1
  have h2 := ha 2
  rcases abs_cases (ν 0 - 1 / 3) with ⟨e0, _⟩ | ⟨e0, _⟩ <;>
    rcases abs_cases (ν 1 - 1 / 3) with ⟨e1, _⟩ | ⟨e1, _⟩ <;>
    rcases abs_cases (ν 2 - 1 / 3) with ⟨e2, _⟩ | ⟨e2, _⟩ <;>
    rw [e0, e1, e2] <;> linarith

/-- at the radius `1/3` the residue modulo `3` is constant -/
theorem boundary_third (N : ℕ) (hN : 1 ≤ N) : E (ball (fun _ => 0) (1 / 3) 3 N) 3 = 4 / 3 := by
  set A := ball (fun _ => 0) (1 / 3 : ℝ) 3 N with hA
  have hne : A.Nonempty := ⟨0, zero_mem_ball _ 3 (by norm_num) (by norm_num) N⟩
  have hzero : ∀ x ∈ A, (x : ZMod 3) = 0 := by
    intro x hx
    have h1 := ((mem_ball_iff _ _ 3 (by norm_num) _ _).mp hx).2 1 (mem_Icc.mpr ⟨le_rfl, hN⟩)
    obtain ⟨n, hn⟩ := (nd_lt_iff _ _).mp h1
    simp only [one_pow, pow_one, sub_zero, Nat.cast_ofNat] at hn
    rw [abs_lt] at hn
    have h2 : (-1 : ℝ) < (x : ℝ) - 3 * n := by linarith [hn.1]
    have h3 : (x : ℝ) - 3 * n < 1 := by linarith [hn.2]
    have h2' : (-1 : ℤ) < (x : ℤ) - 3 * n := by exact_mod_cast h2
    have h3' : (x : ℤ) - 3 * n < 1 := by exact_mod_cast h3
    have h4 : (3 : ℕ) ∣ x := by omega
    exact (ZMod.natCast_eq_zero_iff x 3).mpr h4
  have hAc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  have hpr : ∀ a : ZMod 3, prR A 3 a = if a = 0 then 1 else 0 := by
    intro a
    unfold prR
    split_ifs with h
    · rw [filter_true_of_mem (fun x hx => by rw [h]; exact hzero x hx), div_self hAc]
    · have : A.filter (fun x : ℕ => (x : ZMod 3) = a) = ∅ := by
        rw [filter_eq_empty_iff]
        intro x hx hc
        exact h (by rw [← hc]; exact hzero x hx)
      rw [this]
      simp
  unfold E
  have h3 : ∀ f : ZMod 3 → ℝ, ∑ x : ZMod 3, f x = f 0 + f 1 + f 2 := fun f =>
    Fin.sum_univ_three f
  rw [h3, hpr, hpr, hpr, ite_eq_left rfl, ite_eq_right (by decide : (1 : ZMod 3) ≠ 0),
    ite_eq_right (by decide : (2 : ZMod 3) ≠ 0)]
  norm_num [abs_of_nonneg, abs_of_nonpos]

/-- just above `1/3` the residues modulo `3` are nearly uniform -/
theorem boundary_above (N : ℕ) (hN : 1 ≤ N) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 6) :
    E (ball (fun _ => 0) (1 / 3 + δ) 3 N) 3 ≤ 1 / 3 + 4 * ((N - 1 : ℕ) : ℝ) * δ := by
  set s : ℝ := 1 / 3 + δ with hs
  have hs0 : 0 < s := by linarith
  have hs2 : s < 1 / 2 := by linarith
  set c : ℕ → ZMod 3 → ℕ := fun n a =>
    ((ball (fun _ => 0) s 3 n).filter (fun x : ℕ => (x : ZMod 3) = a)).card with hc
  set K : ℕ → ℝ := fun n => ((ball (fun _ => 0) s 3 n).card : ℝ) with hK
  have hKpos : ∀ n, 0 < K n := fun n => by
    have : (ball (fun _ => 0) s 3 n).Nonempty := ⟨0, zero_mem_ball _ 3 (by norm_num) hs0 n⟩
    change (0 : ℝ) < ((ball (fun _ => 0) s 3 n).card : ℝ)
    exact_mod_cast this.card_pos
  have hbase : ball (fun _ => 0) s 3 1 = range 3 := by
    ext x
    rw [mem_ball_iff _ _ 3 (by norm_num), mem_range]
    constructor
    · intro h
      simpa using h.1
    · intro h
      refine ⟨by simpa using h, fun j hj => ?_⟩
      rw [Icc_self, mem_singleton] at hj
      subst hj
      rw [nd_lt_iff]
      simp only [one_pow, pow_one, sub_zero, Nat.cast_ofNat]
      interval_cases x
      · exact ⟨0, by simpa using hs0⟩
      · refine ⟨0, ?_⟩
        norm_num [abs_of_nonneg]
        linarith
      · refine ⟨1, ?_⟩
        norm_num [abs_of_nonpos]
        linarith
  have hc1 : ∀ a : ZMod 3, c 1 a = 1 := by
    intro a
    rw [hc]
    dsimp only
    rw [hbase]
    revert a
    decide
  have hK1 : K 1 = 3 := by
    rw [hK]
    dsimp only
    rw [hbase]
    norm_num
  -- one level up
  have hstep : ∀ n, 1 ≤ n → ∀ a : ZMod 3,
      (c n a : ℝ) * (2 * s * (T 3 (n + 1) : ℝ) - 1) ≤ c (n + 1) a := by
    intro n hn a
    set A := ball (fun _ => 0) s 3 n with hAd
    set Sg := (A ×ˢ range (T 3 (n + 1))).filter
      (fun yt => yt.2 ∈ H (fun _ => 0) s 3 (n + 1) yt.1) with hSg
    have hAlt : ∀ y ∈ A, y < Q 3 (n + 1) := ball_lt (by norm_num) n
    have hinj : Set.InjOn (fun yt : ℕ × ℕ => yt.1 + Q 3 (n + 1) * yt.2) (Sg : Set (ℕ × ℕ)) :=
      (injOn_digit (Q_pos (by norm_num)) A (range (T 3 (n + 1))) hAlt).mono
        (coe_subset.mpr (filter_subset _ _))
    have hQ0 : ((Q 3 (n + 1) : ℕ) : ZMod 3) = 0 := by
      rw [ZMod.natCast_eq_zero_iff, Q_succ]
      exact dvd_pow_self 3 (pow_ne_zero 2 (by omega))
    have hcls : c (n + 1) a = ∑ y ∈ A.filter (fun y : ℕ => (y : ZMod 3) = a),
        (H (fun _ => 0) s 3 (n + 1) y).card := by
      have h1 : ball (fun _ => 0) s 3 (n + 1)
          = Sg.image (fun yt => yt.1 + Q 3 (n + 1) * yt.2) := rfl
      rw [hc]
      dsimp only
      rw [h1, filter_image, card_image_of_injOn (hinj.mono (coe_subset.mpr (filter_subset _ _))),
        card_filter, hSg, sum_filter, sum_product, sum_filter]
      refine sum_congr rfl (fun y _ => ?_)
      have h2 : ∀ t : ℕ, ((y + Q 3 (n + 1) * t : ℕ) : ZMod 3) = (y : ZMod 3) := by
        intro t
        rw [Nat.cast_add, Nat.cast_mul, hQ0, zero_mul, add_zero]
      simp only [h2]
      have h3 : (range (T 3 (n + 1))).filter (fun t => t ∈ H (fun _ => 0) s 3 (n + 1) y)
          = H (fun _ => 0) s 3 (n + 1) y := by
        ext t
        rw [mem_filter, mem_range]
        exact ⟨fun h => h.2, fun h => ⟨mem_H_lt h, h⟩⟩
      split_ifs with hy
      · rw [← sum_filter, h3, card_eq_sum_ones]
      · exact sum_eq_zero (fun _ _ => ite_self 0)
    rw [hcls, hc]
    dsimp only
    push_cast
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum (fun y _ => ?_)
    have := (abs_le.mp (last_block_card (fun _ => 0) s 3 n y (by norm_num) hs0 hs2)).1
    linarith
  have hKstep : ∀ n, K (n + 1) ≤ K n * (2 * s * (T 3 (n + 1) : ℝ) + 1) := fun n =>
    card_ball_succ_le (fun _ => 0) s 3 n (by norm_num) hs0 hs2
  -- the proportion of each class
  have hprop : ∀ n, 1 ≤ n → n ≤ N → ∀ a : ZMod 3,
      1 / 3 * (1 - 3 * ((n - 1 : ℕ) : ℝ) * δ - 6 * (1 / 24 - 1 / 24 * (1 / 9) ^ (n - 1)))
        ≤ (c n a : ℝ) / K n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro _ a
      rw [hc1, hK1]
      norm_num
    | succ n hn ih =>
      intro hnN a
      have hih := ih (by omega) a
      set τ : ℝ := (T 3 (n + 1) : ℝ) with hτ
      have hτ27 : (27 : ℝ) ≤ τ := by
        have : 3 ^ 3 ≤ T 3 (n + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [hτ]
        exact_mod_cast this
      have hτ0 : 0 < τ := by linarith
      have h2s : 2 / 3 * τ ≤ 2 * s * τ := mul_le_mul_of_nonneg_right (by linarith) hτ0.le
      set f : ℝ := (2 * s * τ - 1) / (2 * s * τ + 1) with hf
      have hden : 0 < 2 * s * τ + 1 := by linarith
      have hf0 : 0 ≤ f := div_nonneg (by linarith) hden.le
      have hf1 : f ≤ 1 := by
        rw [hf, div_le_one hden]
        linarith
      -- one minus the factor
      have h1f : 1 - f ≤ 6 * (1 / τ) := by
        have h3 : 1 - f = 2 / (2 * s * τ + 1) := by
          rw [hf]
          field_simp
          ring
        rw [h3, mul_one_div, div_le_div_iff₀ hden hτ0]
        have : 6 * (2 / 3 * τ) ≤ 6 * (2 * s * τ) := mul_le_mul_of_nonneg_left h2s (by norm_num)
        linarith
      have h4 : (c n a : ℝ) / K n * f ≤ (c (n + 1) a : ℝ) / K (n + 1) := by
        have h5 := hstep n hn a
        have h6 := hKstep n
        rw [← hτ] at h5 h6
        have e : (c n a : ℝ) / K n * f
            = ((c n a : ℝ) * (2 * s * τ - 1)) / (K n * (2 * s * τ + 1)) := by
          rw [hf, div_mul_div_comm]
        rw [e]
        exact div_le_div₀ (Nat.cast_nonneg _) h5 (hKpos (n + 1)) h6
      refine le_trans ?_ h4
      have hTpow : 1 / τ = 1 / 27 * (1 / 9) ^ (n - 1) := by
        have h7 : T 3 (n + 1) = 27 * 9 ^ (n - 1) := by
          rw [T, show (27 : ℕ) = 3 ^ 3 by norm_num, show (9 : ℕ) = 3 ^ 2 by norm_num, ← pow_mul,
            ← pow_add]
          congr 1
          omega
        rw [hτ, h7, Nat.cast_mul, Nat.cast_pow, div_pow, one_pow]
        simp only [Nat.cast_ofNat]
        ring
      set Z : ℝ := 1 - 3 * ((n - 1 : ℕ) : ℝ) * δ - 6 * (1 / 24 - 1 / 24 * (1 / 9) ^ (n - 1)) with hZ
      have hZ1 : Z ≤ 1 := by
        have h8 : 0 ≤ 3 * ((n - 1 : ℕ) : ℝ) * δ := by positivity
        have h9 : ((1 : ℝ) / 9) ^ (n - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have h10 : Z * f ≤ (c n a : ℝ) / K n * f * 3 := by
        have := mul_le_mul_of_nonneg_right hih hf0
        have e : 1 / 3 * Z * f * 3 = Z * f := by ring
        linarith
      have h11 : Z - 6 * (1 / τ) ≤ Z * f := by
        have h12 : Z * (1 - f) ≤ 1 * (1 - f) := mul_le_mul_of_nonneg_right hZ1 (by linarith)
        have e : Z * (1 - f) = Z - Z * f := by ring
        linarith
      have e1 : n + 1 - 1 = (n - 1) + 1 := by omega
      have e2 : 1 - 3 * ((n + 1 - 1 : ℕ) : ℝ) * δ - 6 * (1 / 24 - 1 / 24 * (1 / 9) ^ (n + 1 - 1))
          ≤ Z - 6 * (1 / τ) := by
        rw [e1, Nat.cast_add, Nat.cast_one, pow_succ, hTpow, hZ]
        have h13 : (0 : ℝ) ≤ (1 / 9) ^ (n - 1) := by positivity
        linarith
      linarith
  have hbound : ∀ a : ZMod 3, 1 / 4 - ((N - 1 : ℕ) : ℝ) * δ ≤ prR (ball (fun _ => 0) s 3 N) 3 a := by
    intro a
    have h1 := hprop N hN le_rfl a
    have h2 : (0 : ℝ) ≤ (1 / 9) ^ (N - 1) := by positivity
    have h3 : prR (ball (fun _ => 0) s 3 N) 3 a = (c N a : ℝ) / K N := rfl
    rw [h3]
    linarith
  have hne : (ball (fun _ => 0) s 3 N).Nonempty := ⟨0, zero_mem_ball _ 3 (by norm_num) hs0 N⟩
  have hsum : ∑ a : ZMod 3, prR (ball (fun _ => 0) s 3 N) 3 a = 1 := by
    rw [← sum_law (q := 3) (ball (fun _ => 0) s 3 N) 1 hne]
    refine sum_congr rfl (fun a _ => ?_)
    unfold law prR
    simp only [Nat.cast_one, one_mul]
  have h := d1_three _ _ hbound hsum
  unfold E
  refine le_trans h (le_of_eq ?_)
  ring

/-- hence the radius `1/3` is not a limit from above -/
theorem boundary_gap (δ : ℕ → ℝ) (hδ : ∀ N, 0 < δ N)
    (hlim : Tendsto (fun N : ℕ => (N : ℝ) * δ N) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, 1 - ε ≤ E (ball (fun _ => 0) (1 / 3) 3 N) 3
      - E (ball (fun _ => 0) (1 / 3 + δ N) 3 N) 3 := by
  filter_upwards [hlim.eventually_lt_const (show 0 < min (ε / 4) (1 / 6) from
    lt_min (by linarith) (by norm_num)), eventually_ge_atTop 1] with N h1 h2
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast h2
  have h3 : δ N ≤ (N : ℝ) * δ N := le_mul_of_one_le_left (hδ N).le hNr
  have h4 : δ N < 1 / 6 := lt_of_le_of_lt h3 (lt_of_lt_of_le h1 (min_le_right _ _))
  have h5 : ((N - 1 : ℕ) : ℝ) * δ N ≤ (N : ℝ) * δ N :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) (hδ N).le
  have h6 : (N : ℝ) * δ N < ε / 4 := lt_of_lt_of_le h1 (min_le_left _ _)
  rw [boundary_third N h2]
  have h7 := boundary_above N h2 (δ N) (hδ N) h4
  have e : 4 * ((N - 1 : ℕ) : ℝ) * δ N = 4 * (((N - 1 : ℕ) : ℝ) * δ N) := by ring
  linarith

/-- the stability of the radius gives that of the distances, uniformly in the modulus -/
theorem stability_E (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2) (h : ℕ → ℝ)
    (hh : Tendsto (fun N : ℕ => (N : ℝ) * |h N|) atTop (𝓝 0))
    (hside : (∀ N, h N ≤ 0) ∨ ∀ (a : ℤ) (k : ℕ), r ≠ (a : ℝ) / (p : ℝ) ^ k) (ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (q : ℕ) [NeZero q],
      |E (ball (fun _ => 0) (r + h N) p N) q - E (ball (fun _ => 0) r p N) q| < ε := by
  filter_upwards [(stability r p hp hr0 hr h hh hside).eventually_lt_const hε] with N hN q _
  refine lt_of_le_of_lt ?_ hN
  have h1 := E_le_E_add_dist (ball (fun _ => 0) (r + h N) p N) (ball (fun _ => 0) r p N) q
  have h2 := E_le_E_add_dist (ball (fun _ => 0) r p N) (ball (fun _ => 0) (r + h N) p N) q
  rw [ThreePrimesAllBlocksM54.dist_comm (ball (fun _ => 0) r p N)] at h2
  rw [abs_le]
  constructor <;> linarith

end ThreePrimesParentsM62
