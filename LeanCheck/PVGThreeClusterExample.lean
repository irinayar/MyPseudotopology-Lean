import Mathlib

/-!
# PVGthree, Section 6.2: growth of the quotients alone does not bound the clusters

For `t ≥ 2` put `i = t^t`, `M_i = 2^(4 i^2)` (written `Mi t`), and `P_i = {M_i h : 1 ≤ h ≤ i}`.
Let `X` be the set of the numbers `M_i t^j`, `t ≥ 2`, `0 ≤ j ≤ t`.

* `Xset_superlacunary`: for every `B` there is `N` such that `B x ≤ y` whenever `x < y` lie in `X` and
  `x ≥ N`. Equivalently, the increasing enumeration `s` of `X` has `s (n+1) / s n → ∞`
  (the equivalence of the two forms is not formalized).
* `cluster_example`: for every `t ≥ 2` the set `X` has at least `t + 1` points in `P_{t^t}`.

Since `X` contains the numbers `s_n`, the set `S_s ∈ 𝓘_s` meets `P_i`, for `i = t^t`, in at least `t+1`
points, which is unbounded. So the hypothesis on the windows in `cluster_bound` cannot be replaced by the
growth of the quotients.
-/

namespace PVG
namespace Three

/-- `M_i` for `i = t^t`. -/
def Mi (t : ℕ) : ℕ := 2 ^ (4 * (t ^ t) ^ 2)

/-- The numbers `M_i t^j`, `t ≥ 2`, `0 ≤ j ≤ t`. -/
def Xset : Set ℕ := {x | ∃ t j : ℕ, 2 ≤ t ∧ j ≤ t ∧ x = Mi t * t ^ j}

lemma tt_lt {u t : ℕ} (hu : 1 ≤ u) (hut : u < t) : u ^ u < t ^ t :=
  calc u ^ u < t ^ u := Nat.pow_lt_pow_left hut (by omega)
    _ ≤ t ^ t := Nat.pow_le_pow_right (by omega) hut.le

lemma Mi_pos (t : ℕ) : 0 < Mi t := by unfold Mi; positivity

lemma Mi_lt {u t : ℕ} (hu : 2 ≤ u) (hut : u < t) : Mi u * u ^ u < Mi t := by
  have hi : u ^ u < t ^ t := tt_lt (by omega) hut
  set i := u ^ u with hidef
  set i' := t ^ t with hi'def
  have h1 : i < 2 ^ i := Nat.lt_two_pow_self
  have h2 : 2 ^ (4 * i ^ 2) * i < 2 ^ (4 * i ^ 2) * 2 ^ i :=
    Nat.mul_lt_mul_of_pos_left h1 (by positivity)
  have h3 : 4 * i ^ 2 + i ≤ 4 * i' ^ 2 := by nlinarith
  calc Mi u * u ^ u = 2 ^ (4 * i ^ 2) * i := rfl
    _ < 2 ^ (4 * i ^ 2) * 2 ^ i := h2
    _ = 2 ^ (4 * i ^ 2 + i) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (4 * i' ^ 2) := Nat.pow_le_pow_right (by norm_num) h3
    _ = Mi t := rfl

lemma Mi_cross {t u B : ℕ} (ht : 2 ≤ t) (htu : t < u) (hB : B ≤ t) :
    B * (Mi t * t ^ t) ≤ Mi u := by
  have hi : t ^ t < u ^ u := tt_lt (by omega) htu
  set i := t ^ t with hidef
  set i' := u ^ u with hi'def
  have hBi : B ≤ i := le_trans hB (Nat.le_self_pow (by omega) t)
  have h1 : i < 2 ^ i := Nat.lt_two_pow_self
  have h2 : B * i ≤ 2 ^ (8 * i + 4) := by
    have : B * i ≤ i * i := Nat.mul_le_mul_right i hBi
    have h3 : i * i < 2 ^ i * 2 ^ i := Nat.mul_lt_mul'' h1 h1
    have h4 : 2 ^ i * 2 ^ i = 2 ^ (2 * i) := by rw [← pow_add]; ring_nf
    have h5 : 2 ^ (2 * i) ≤ 2 ^ (8 * i + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h3 : 4 * i ^ 2 + (8 * i + 4) ≤ 4 * i' ^ 2 := by nlinarith
  calc B * (Mi t * t ^ t) = 2 ^ (4 * i ^ 2) * (B * i) := by unfold Mi; ring
    _ ≤ 2 ^ (4 * i ^ 2) * 2 ^ (8 * i + 4) := Nat.mul_le_mul_left _ h2
    _ = 2 ^ (4 * i ^ 2 + (8 * i + 4)) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (4 * i' ^ 2) := Nat.pow_le_pow_right (by norm_num) h3
    _ = Mi u := rfl

/-- The increasing enumeration of `X` has quotients tending to infinity (in the form: for every `B`
there is `N` with `B x ≤ y` for `x < y` in `X`, `x ≥ N`). -/
theorem Xset_superlacunary (B : ℕ) :
    ∃ N : ℕ, ∀ x ∈ Xset, ∀ y ∈ Xset, N ≤ x → x < y → B * x ≤ y := by
  refine ⟨(Finset.range (B + 1)).sum (fun t => Mi t * t ^ t) + 1, ?_⟩
  intro x hx y hy hN hxy
  obtain ⟨t, j, ht, hj, rfl⟩ := hx
  obtain ⟨u, l, hu, hl, rfl⟩ := hy
  have hBt : B ≤ t := by
    by_contra hlt
    have hlt' : t < B + 1 := by omega
    have h1 : Mi t * t ^ t ≤ (Finset.range (B + 1)).sum (fun t => Mi t * t ^ t) :=
      Finset.single_le_sum (f := fun t => Mi t * t ^ t) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hlt')
    have h2 : Mi t * t ^ j ≤ Mi t * t ^ t :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hj)
    omega
  have hMt : Mi t ≤ Mi t * t ^ j := Nat.le_mul_of_pos_right _ (by positivity)
  rcases lt_trichotomy t u with htu | htu | htu
  · -- `t < u`
    have h1 : B * (Mi t * t ^ j) ≤ B * (Mi t * t ^ t) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hj))
    have h2 := Mi_cross ht htu hBt
    have h3 : Mi u ≤ Mi u * u ^ l := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  · -- `t = u`
    subst htu
    have hjl : j < l := by
      by_contra hle
      have : t ^ l ≤ t ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      have : Mi t * t ^ l ≤ Mi t * t ^ j := Nat.mul_le_mul_left _ this
      omega
    have h1 : t ^ (j + 1) ≤ t ^ l := Nat.pow_le_pow_right (by omega) hjl
    have h2 : t * (Mi t * t ^ j) ≤ Mi t * t ^ l := by
      calc t * (Mi t * t ^ j) = Mi t * t ^ (j + 1) := by ring
        _ ≤ Mi t * t ^ l := Nat.mul_le_mul_left _ h1
    have h3 : B * (Mi t * t ^ j) ≤ t * (Mi t * t ^ j) := Nat.mul_le_mul_right _ hBt
    omega
  · -- `u < t` is impossible
    exfalso
    have h1 : Mi u * u ^ l ≤ Mi u * u ^ u :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hl)
    have h2 := Mi_lt hu htu
    omega

open Classical in
/-- For every `t ≥ 2` the set `X` has at least `t + 1` points in `P_{t^t} = {M_i h : 1 ≤ h ≤ t^t}`. -/
theorem cluster_example (t : ℕ) (ht : 2 ≤ t) :
    t + 1 ≤ ((Finset.Icc 1 (t ^ t)).filter (fun h : ℕ => Mi t * h ∈ Xset)).card := by
  classical
  have hinj : Set.InjOn (fun j : ℕ => t ^ j) (Finset.range (t + 1) : Set ℕ) := by
    intro a _ b _ hab
    exact Nat.pow_right_injective ht hab
  have hmaps : ∀ j ∈ Finset.range (t + 1),
      (fun j : ℕ => t ^ j) j ∈ (Finset.Icc 1 (t ^ t)).filter (fun h : ℕ => Mi t * h ∈ Xset) := by
    intro j hj
    have hj' : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.one_le_pow _ _ (by omega), Nat.pow_le_pow_right (by omega) hj'⟩,
      ⟨t, j, ht, hj', rfl⟩⟩
  have := Finset.card_le_card_of_injOn _ hmaps hinj
  simpa using this

end Three
end PVG
