import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# ThreePrimesEliminationM71: the elementary steps of the elimination (ThreePrimesIII, 3.15)

Claude, Tuesday 2026-12-08 (Phoenix).  The steps of the lower bounds for the eventual constant `K`
(Theorem 3.41, Lemma 3.44, Proposition 3.43 of ThreePrimesIII) that do not use transcendence:

* `dead_zone`: if `(m + r) q ≤ x ≤ (m + 1 - r) q` then `r q ≤ |x - n q|` for every integer `n`
  (the dead zone of order `m` of a level `q`).
* `zone_cover`: if `m + r ≤ (1 - r) u` and `r u ≤ 1 - r`, then every `y` with `r q ≤ y ≤ (m+1-r) q`
  lies in a dead zone of the level `q` or of the level `u q`.
* `no_witness_window`: with `K r ≤ m + 1 - r`, the whole window `[r q, K r q]` is covered so,
  which is the step from one good pair of levels to `K ≥ (m+1-r)/r`.
* `candidate_identity`: for `b = m q_k + l q_{k-1}`, `a = m p_k + l p_{k-1}`, with
  `β (α q_k + q_{k-1}) = α p_k + p_{k-1}`, `|q_k p_{k-1} - p_k q_{k-1}| = 1` and `x = q_{k-1}/q_k`:
  `|b| |b β - a| = |m + l x| |m - l α| / (α + x)`.
* `pruning_periodic`: the graph step of Lemma 3.44.  If a sequence `f` in a finite type follows the
  edges of a relation `E` from some index on, and `P` contains every set in which each vertex has a
  predecessor and a successor (so `P` contains the pruned graph's vertex set computed by repeated
  removal), and `E` has at most one successor inside `P`, then `f` is eventually periodic.
* `pruning_nonempty`: under the same hypotheses on `f`, `P` is not empty.
* `infinitely_many_good`: if `f` is not eventually periodic, `f` leaves the bad edges infinitely often.

The transcendence step (the continued fraction of `√(log p'/log p)` is not eventually periodic, by
Lagrange and Gelfond--Schneider) is not in Mathlib and enters `infinitely_many_good` as a hypothesis.
The exact certificates (which windows are bad) are computations, not formalised here.
No `sorry`, no new axiom.
-/

namespace ThreePrimesEliminationM71

/-! ### Dead zones and the covering of the window -/

theorem dead_zone {q r x : ℝ} {m : ℕ} (hq : 0 < q) (h1 : ((m : ℝ) + r) * q ≤ x)
    (h2 : x ≤ ((m : ℝ) + 1 - r) * q) (n : ℤ) : r * q ≤ |x - n * q| := by
  rcases le_or_gt n (m : ℤ) with hn | hn
  · have hn' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hn
    have hmul : (n : ℝ) * q ≤ (m : ℝ) * q := mul_le_mul_of_nonneg_right hn' hq.le
    have : r * q ≤ x - n * q := by nlinarith
    exact this.trans (le_abs_self _)
  · have hn1 : (m : ℤ) + 1 ≤ n := hn
    have hn' : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn1
    have hmul : ((m : ℝ) + 1) * q ≤ (n : ℝ) * q := mul_le_mul_of_nonneg_right hn' hq.le
    have : r * q ≤ -(x - n * q) := by nlinarith
    exact this.trans (neg_le_abs _)

theorem zone_cover {q r u y : ℝ} {m : ℕ} (hq : 0 < q) (hr0 : 0 < r) (hr1 : r < 1)
    (hu1 : (m : ℝ) + r ≤ (1 - r) * u) (hu2 : r * u ≤ 1 - r)
    (hy1 : r * q ≤ y) (hy2 : y ≤ ((m : ℝ) + 1 - r) * q) :
    (∀ n : ℤ, r * q ≤ |y - n * q|) ∨ (∀ n : ℤ, r * (u * q) ≤ |y - n * (u * q)|) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hu : 0 < u := by
    by_contra h
    push Not at h
    nlinarith
  by_cases hA : y ≤ (1 - r) * q
  · left
    intro n
    have := dead_zone (m := 0) hq (by simpa using hy1) (by simpa using hA) n
    simpa using this
  by_cases hB : ((m : ℝ) + r) * q ≤ y
  · left
    exact dead_zone hq hB hy2
  · right
    push Not at hA hB
    have huq : 0 < u * q := mul_pos hu hq
    have c1 : ((0 : ℕ) + r) * (u * q) ≤ y := by
      have : r * u * q ≤ (1 - r) * q := mul_le_mul_of_nonneg_right hu2 hq.le
      push_cast
      nlinarith
    have c2 : y ≤ ((0 : ℕ) + 1 - r) * (u * q) := by
      have : ((m : ℝ) + r) * q ≤ (1 - r) * u * q := mul_le_mul_of_nonneg_right hu1 hq.le
      push_cast
      nlinarith
    exact dead_zone huq c1 c2

/-- One good pair of levels `q < u q` empties the whole window `[r q, K r q]` when `K r ≤ m + 1 - r`:
every point of it is in a dead zone of `q` or of `u q`. -/
theorem no_witness_window {q r u K : ℝ} {m : ℕ} (hq : 0 < q) (hr0 : 0 < r) (hr1 : r < 1)
    (hu1 : (m : ℝ) + r ≤ (1 - r) * u) (hu2 : r * u ≤ 1 - r) (hK : K * r ≤ (m : ℝ) + 1 - r)
    {y : ℝ} (hy1 : r * q ≤ y) (hy2 : y ≤ K * (r * q)) :
    (∀ n : ℤ, r * q ≤ |y - n * q|) ∨ (∀ n : ℤ, r * (u * q) ≤ |y - n * (u * q)|) := by
  have : K * (r * q) ≤ ((m : ℝ) + 1 - r) * q := by
    have := mul_le_mul_of_nonneg_right hK hq.le
    nlinarith
  exact zone_cover hq hr0 hr1 hu1 hu2 hy1 (hy2.trans this)

/-! ### The candidate identity -/

theorem candidate_identity {β α x qk qk1 pk pk1 m l : ℝ} (hqk : 0 < qk) (hx : x = qk1 / qk)
    (hα : 0 < α) (hx0 : 0 ≤ x) (hβ : β * (α * qk + qk1) = α * pk + pk1)
    (hdet : |qk * pk1 - pk * qk1| = 1) :
    |m * qk + l * qk1| * |(m * qk + l * qk1) * β - (m * pk + l * pk1)| =
      |m + l * x| * |m - l * α| / (α + x) := by
  have hq1 : qk1 = x * qk := by rw [hx]; field_simp
  have hD : 0 < α * qk + qk1 := by rw [hq1]; positivity
  have hε : (α * qk + qk1) * (qk * β - pk) = qk * pk1 - pk * qk1 := by
    linear_combination qk * hβ
  have hab : (m * qk + l * qk1) * β - (m * pk + l * pk1) = (qk * β - pk) * (m - l * α) := by
    linear_combination l * hβ
  have hεabs : |qk * β - pk| = 1 / (α * qk + qk1) := by
    have h := congrArg abs hε
    rw [abs_mul, abs_of_pos hD, hdet] at h
    rw [eq_div_iff hD.ne', mul_comm]
    exact h
  have hb : m * qk + l * qk1 = qk * (m + l * x) := by rw [hq1]; ring
  have hax : 0 < α + x := by positivity
  rw [hab, abs_mul, hεabs, hb, abs_mul, abs_of_pos hqk]
  rw [hq1]
  field_simp

/-! ### The graph step -/

section Graph

variable {V : Type*} [Fintype V]

/-- A set in which every vertex has a predecessor and a successor (for the relation `E`). -/
def Closed (E : V → V → Prop) (T : Set V) : Prop :=
  ∀ v ∈ T, (∃ w ∈ T, E v w) ∧ (∃ u ∈ T, E u v)

/-- The vertices visited infinitely often. -/
def Recurrent (f : ℕ → V) : Set V := {v | ∀ M, ∃ n ≥ M, f n = v}

lemma eventually_recurrent (f : ℕ → V) : ∃ M, ∀ n ≥ M, f n ∈ Recurrent f := by
  classical
  have h : ∀ v : V, ∃ M, v ∉ Recurrent f → ∀ n ≥ M, f n ≠ v := by
    intro v
    by_cases hv : v ∈ Recurrent f
    · exact ⟨0, fun h => absurd hv h⟩
    · simp only [Recurrent, Set.mem_ofPred_eq, not_forall, not_exists, not_and] at hv
      obtain ⟨M, hM⟩ := hv
      exact ⟨M, fun _ n hn => hM n hn⟩
  choose M hM using h
  refine ⟨Finset.univ.sup M, fun n hn => ?_⟩
  by_contra hnot
  exact hM (f n) hnot n (le_trans (Finset.le_sup (Finset.mem_univ (f n))) hn) rfl

lemma recurrent_closed (E : V → V → Prop) (f : ℕ → V) (N : ℕ)
    (hE : ∀ n ≥ N, E (f n) (f (n + 1))) : Closed E (Recurrent f) := by
  obtain ⟨M, hM⟩ := eventually_recurrent f
  intro v hv
  constructor
  · obtain ⟨n, hn, hfn⟩ := hv (max N M)
    refine ⟨f (n + 1), hM _ (by omega), ?_⟩
    rw [← hfn]
    exact hE n (by omega)
  · obtain ⟨n, hn, hfn⟩ := hv (max N M + 1)
    refine ⟨f (n - 1), hM _ (by omega), ?_⟩
    have h := hE (n - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n), hfn] at h

/-- The graph step of Lemma 3.44: unique successors inside the pruned set force eventual periodicity. -/
theorem pruning_periodic (E : V → V → Prop) (f : ℕ → V) (N : ℕ)
    (hE : ∀ n ≥ N, E (f n) (f (n + 1)))
    (P : Set V) (hP : ∀ T, Closed E T → T ⊆ P)
    (huniq : ∀ v ∈ P, ∀ w ∈ P, ∀ w' ∈ P, E v w → E v w' → w = w') :
    ∃ K p, 0 < p ∧ ∀ n ≥ K, f (n + p) = f n := by
  obtain ⟨M, hM⟩ := eventually_recurrent f
  have hsub := hP _ (recurrent_closed E f N hE)
  set K0 := max N M with hK0
  have hinP : ∀ n ≥ K0, f n ∈ P := fun n hn => hsub (hM n (by omega))
  have hstep : ∀ i j, K0 ≤ i → K0 ≤ j → f i = f j → f (i + 1) = f (j + 1) := by
    intro i j hi hj hij
    apply huniq (f i) (hinP i hi) _ (hinP (i + 1) (by omega)) _ (hinP (j + 1) (by omega))
      (hE i (by omega))
    rw [hij]
    exact hE j (by omega)
  have hcard : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by simp
  obtain ⟨i, j, hij, hfij⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (Fintype.card V + 1) => f (K0 + t)) hcard
  have key : ∀ a b : ℕ, a < b → f (K0 + a) = f (K0 + b) →
      ∃ K p, 0 < p ∧ ∀ n ≥ K, f (n + p) = f n := by
    intro a b hab hfab
    refine ⟨K0 + a, b - a, by omega, ?_⟩
    have ht : ∀ t, f (K0 + a + t) = f (K0 + b + t) := by
      intro t
      induction t with
      | zero => simpa using hfab
      | succ t ih =>
        have := hstep (K0 + a + t) (K0 + b + t) (by omega) (by omega) ih
        simpa [Nat.add_assoc] using this
    intro n hn
    have h1 := ht (n - (K0 + a))
    have e1 : K0 + a + (n - (K0 + a)) = n := by omega
    have e2 : K0 + b + (n - (K0 + a)) = n + (b - a) := by omega
    rw [e1, e2] at h1
    exact h1.symm
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
  · exact key i j h hfij
  · exact key j i h hfij.symm

theorem pruning_nonempty (E : V → V → Prop) (f : ℕ → V) (N : ℕ)
    (hE : ∀ n ≥ N, E (f n) (f (n + 1)))
    (P : Set V) (hP : ∀ T, Closed E T → T ⊆ P) : P.Nonempty := by
  obtain ⟨M, hM⟩ := eventually_recurrent f
  exact ⟨f M, hP _ (recurrent_closed E f N hE) (hM M le_rfl)⟩

/-- The conclusion used in ThreePrimesIII: if the windows of partial quotients are not eventually
periodic (Lagrange and Gelfond--Schneider, taken here as the hypothesis `hnp`), and the pruned set has
unique successors, then infinitely many indices leave the bad edges, i.e. are good. -/
theorem infinitely_many_good (E : V → V → Prop) (f : ℕ → V)
    (hnp : ¬ ∃ K p, 0 < p ∧ ∀ n ≥ K, f (n + p) = f n)
    (P : Set V) (hP : ∀ T, Closed E T → T ⊆ P)
    (huniq : ∀ v ∈ P, ∀ w ∈ P, ∀ w' ∈ P, E v w → E v w' → w = w') :
    ∀ N, ∃ n ≥ N, ¬ E (f n) (f (n + 1)) := by
  intro N
  by_contra h
  push Not at h
  exact hnp (pruning_periodic E f N h P hP huniq)

end Graph

end ThreePrimesEliminationM71
