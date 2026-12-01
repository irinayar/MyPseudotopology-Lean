import LeanCheck.TwoPrimesEffective

/-!
# ThreePrimesCoverM49: density from a large set of shifts by covering and walking

Chains `p 0, ..., p m`.  `Small q s k` says every `k / q ^ n ^ 2` is within less than `s`
of an integer.  `g j` are pairwise coprime positive integers, small for the chain `j`.
If `W` is a set of at least `Y ^ m / K` shifts in `[-2Y, 2Y] ^ m`, each realised with
radius `eps` and witness of absolute value at most `Y`, and `4 * g j ≤ Y`, then every `t`
with `|t i| ≤ Y / 2` is realised with radius `5 * 7 ^ m * K * eps` and a witness of
absolute value at most `5 * 7 ^ m * K * Y`.

* `cover_walk_M49`: any pairwise coprime small steps.
* `cover_prime_M49`: the steps are the powers `p j ^ (n j ^ 2)`.
-/

namespace ThreePrimesCoverM49

open Finset TwoPrimesEffective

variable {m : ℕ}

/-- An integer tuple which realises `v` with radius `eps` and size `Y`. -/
def Atom (p : Fin (m + 1) → ℕ) (eps : ℝ) (Y : ℤ) (v : Fin m → ℤ) : Prop :=
  ∃ k : ℤ, |k| ≤ Y ∧ Small (p 0) eps k ∧ ∀ i : Fin m, Small (p i.succ) eps (k - v i)

/-- `v` is a sum of at most `n` atoms. -/
def Rep (p : Fin (m + 1) → ℕ) (eps : ℝ) (Y : ℤ) (n : ℕ) (v : Fin m → ℤ) : Prop :=
  ∃ l : List (Fin m → ℤ), l.length ≤ n ∧ (∀ a ∈ l, Atom p eps Y a) ∧ l.sum = v

variable {p : Fin (m + 1) → ℕ} {eps : ℝ} {Y : ℤ}

lemma small_zero (q : ℕ) {s : ℝ} (hs : 0 < s) : Small q s 0 := by
  intro n; simpa using hs

lemma small_mono {q : ℕ} {s t : ℝ} {k : ℤ} (h : Small q s k) (hst : s ≤ t) : Small q t k :=
  fun n => lt_of_lt_of_le (h n) hst

lemma Atom.neg {v : Fin m → ℤ} (h : Atom p eps Y v) : Atom p eps Y (-v) := by
  obtain ⟨k, hk, h0, hi⟩ := h
  refine ⟨-k, by rwa [abs_neg], h0.neg, fun i => ?_⟩
  have e : -k - (-v) i = -(k - v i) := by simp only [Pi.neg_apply]; ring
  rw [e]; exact (hi i).neg

lemma Rep.zero : Rep p eps Y 0 0 := ⟨[], by simp, by simp, by simp⟩

lemma Rep.atom {v : Fin m → ℤ} (h : Atom p eps Y v) : Rep p eps Y 1 v :=
  ⟨[v], by simp, by simpa using h, by simp⟩

lemma Rep.add {a b : ℕ} {u v : Fin m → ℤ} (h1 : Rep p eps Y a u) (h2 : Rep p eps Y b v) :
    Rep p eps Y (a + b) (u + v) := by
  obtain ⟨l1, n1, m1, s1⟩ := h1
  obtain ⟨l2, n2, m2, s2⟩ := h2
  refine ⟨l1 ++ l2, by rw [List.length_append]; omega, ?_, by rw [List.sum_append, s1, s2]⟩
  intro x hx
  rcases List.mem_append.1 hx with h | h
  · exact m1 x h
  · exact m2 x h

lemma Rep.mono {a b : ℕ} {v : Fin m → ℤ} (h : Rep p eps Y a v) (hab : a ≤ b) :
    Rep p eps Y b v := by
  obtain ⟨l, n, mm, s⟩ := h
  exact ⟨l, n.trans hab, mm, s⟩

/-- A sum of atoms is realised by a single integer. -/
lemma realise (heps : 0 < eps) (l : List (Fin m → ℤ)) (h : ∀ a ∈ l, Atom p eps Y a) :
    ∃ k : ℤ, |k| ≤ l.length * Y ∧ ∀ B : ℝ, (l.length : ℝ) * eps ≤ B → 0 < B →
      Small (p 0) B k ∧ ∀ i : Fin m, Small (p i.succ) B (k - l.sum i) := by
  induction l with
  | nil =>
    refine ⟨0, by simp, fun B _ hB => ⟨small_zero _ hB, fun i => ?_⟩⟩
    simpa using small_zero (p i.succ) hB
  | cons a l ih =>
    obtain ⟨k, hk, hs⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨c, hc, c0, ci⟩ := h a (List.mem_cons_self ..)
    refine ⟨c + k, ?_, fun B hB hB0 => ?_⟩
    · have := abs_add_le c k
      have e : ((a :: l).length : ℤ) * Y = Y + (l.length : ℤ) * Y := by
        rw [List.length_cons]; push_cast; ring
      rw [e]; linarith
    · have hlen : (((a :: l).length : ℕ) : ℝ) * eps = eps + (l.length : ℝ) * eps := by
        rw [List.length_cons]; push_cast; ring
      rw [hlen] at hB
      rcases Nat.eq_zero_or_pos l.length with h0 | hpos
      · have hl : l = [] := List.length_eq_zero_iff.1 h0
        subst hl
        have hk0 : k = 0 := by
          simp at hk
          exact hk
        have heB : eps ≤ B := by simpa using hB
        refine ⟨by rw [hk0, add_zero]; exact small_mono c0 heB, fun i => ?_⟩
        have e : c + k - ([a] : List (Fin m → ℤ)).sum i = c - a i := by
          rw [hk0, add_zero]; simp
        rw [e]; exact small_mono (ci i) heB
      · have hpos' : 0 < (l.length : ℝ) * eps := mul_pos (by exact_mod_cast hpos) heps
        obtain ⟨s0, si⟩ := hs ((l.length : ℝ) * eps) le_rfl hpos'
        refine ⟨small_mono (c0.add s0) hB, fun i => ?_⟩
        have e : c + k - (a :: l).sum i = (c - a i) + (k - l.sum i) := by
          rw [List.sum_cons, Pi.add_apply]; ring
        rw [e]; exact small_mono ((ci i).add (si i)) hB

/-- Splitting a list at the last element with a given property. -/
lemma split_last {α : Type*} (P : α → Prop) [DecidablePred P] :
    ∀ (l : List α), (∃ x ∈ l, P x) →
      ∃ pre w suf, l = pre ++ w :: suf ∧ P w ∧ ∀ y ∈ suf, ¬ P y := by
  intro l
  induction l with
  | nil => rintro ⟨x, hx, _⟩; exact absurd hx (List.not_mem_nil)
  | cons a l ih =>
    intro h
    by_cases hl : ∃ x ∈ l, P x
    · obtain ⟨pre, w, suf, e, hw, hs⟩ := ih hl
      exact ⟨a :: pre, w, suf, by rw [e]; rfl, hw, hs⟩
    · have ha : P a := by
        obtain ⟨x, hx, px⟩ := h
        rcases List.mem_cons.1 hx with rfl | hx
        · exact px
        · exact absurd ⟨x, hx, px⟩ hl
      exact ⟨[], a, l, rfl, ha, fun y hy py => hl ⟨y, hy, py⟩⟩

/-- The shortcut argument: along a walk, points of equal colour are joined by four atoms. -/
lemma shortcut {J : Type*} [DecidableEq J] (col : (Fin m → ℤ) → J) (box : (Fin m → ℤ) → Prop)
    (hjump : ∀ a b, box a → box b → col a = col b → Rep p eps Y 4 (b - a))
    (step : (Fin m → ℤ) → (Fin m → ℤ) → Prop)
    (hstep : ∀ a b, step a b → Rep p eps Y 1 (b - a)) (t : Fin m → ℤ) :
    ∀ (n : ℕ) (C : Finset J), C.card ≤ n → ∀ (z : Fin m → ℤ) (l : List (Fin m → ℤ)),
      List.IsChain step (z :: l) → (∀ x ∈ z :: l, box x ∧ col x ∈ C) →
      (z :: l).getLast (by simp) = t → Rep p eps Y (5 * n) (t - z) := by
  intro n
  induction n with
  | zero =>
    intro C hC z l _ hbox _
    have hz := (hbox z (List.mem_cons_self ..)).2
    have : C = ∅ := Finset.card_eq_zero.1 (by omega)
    rw [this] at hz
    exact absurd hz (Finset.notMem_empty _)
  | succ n ih =>
    intro C hC z l hch hbox hlast
    obtain ⟨pre, w, suf, e, hw, hs⟩ :=
      split_last (fun x => col x = col z) (z :: l) ⟨z, List.mem_cons_self .., rfl⟩
    have hzbox := (hbox z (List.mem_cons_self ..)).1
    have hwmem : w ∈ z :: l := by rw [e]; simp
    have hwbox := (hbox w hwmem).1
    have h4 : Rep p eps Y 4 (w - z) := hjump z w hzbox hwbox hw.symm
    cases suf with
    | nil =>
      have hwt : w = t := by
        have h2 : (z :: l).getLast (by simp) = w := by
          simp only [e]
          simp
        rw [h2] at hlast
        exact hlast
      rw [← hwt]
      exact h4.mono (by omega)
    | cons z' suf' =>
      have hch' : List.IsChain step (pre ++ w :: z' :: suf') := by rwa [e] at hch
      have hch2 : List.IsChain step (w :: z' :: suf') := (List.isChain_append.1 hch').2.1
      rw [List.isChain_cons_cons] at hch2
      obtain ⟨hwz, hrest⟩ := hch2
      have hmem : ∀ x ∈ z' :: suf', x ∈ z :: l := by
        intro x hx
        rw [e]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ hx)
      have hC' : (C.erase (col z)).card ≤ n := by
        have hzC := (hbox z (List.mem_cons_self ..)).2
        rw [Finset.card_erase_of_mem hzC]; omega
      have hbox' : ∀ x ∈ z' :: suf', box x ∧ col x ∈ C.erase (col z) := by
        intro x hx
        have h := hbox x (hmem x hx)
        exact ⟨h.1, Finset.mem_erase.2 ⟨hs x hx, h.2⟩⟩
      have hlast' : (z' :: suf').getLast (by simp) = t := by
        have h2 : (z :: l).getLast (by simp) = (z' :: suf').getLast (by simp) := by
          simp only [e]
          rw [List.getLast_append_of_ne_nil _ (by simp)]
          rw [List.getLast_cons (by simp)]
        rw [h2] at hlast
        exact hlast
      have hrec := ih (C.erase (col z)) hC' z' suf' hrest hbox' hlast'
      have h1 := hstep w z' hwz
      have hsum : t - z = (w - z) + (z' - w) + (t - z') := by abel
      rw [hsum]
      exact ((h4.add h1).add hrec).mono (by omega)

/-- A walk: a chain of steps inside the box. -/
def Walk (box : (Fin m → ℤ) → Prop) (step : (Fin m → ℤ) → (Fin m → ℤ) → Prop)
    (a b : Fin m → ℤ) : Prop :=
  ∃ l : List (Fin m → ℤ), List.IsChain step (a :: l) ∧ (∀ x ∈ a :: l, box x) ∧
    (a :: l).getLast (by simp) = b

lemma Walk.refl {box : (Fin m → ℤ) → Prop} {step} {a : Fin m → ℤ} (ha : box a) :
    Walk box step a a :=
  ⟨[], List.isChain_singleton _, by simpa using ha, rfl⟩

lemma Walk.head {box : (Fin m → ℤ) → Prop} {step} {a b c : Fin m → ℤ} (ha : box a)
    (hab : step a b) (h : Walk box step b c) : Walk box step a c := by
  obtain ⟨l, hc, hb, hl⟩ := h
  refine ⟨b :: l, List.isChain_cons_cons.2 ⟨hab, hc⟩, ?_, ?_⟩
  · intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ha
    · exact hb x hx
  · rw [List.getLast_cons (by simp)]; exact hl

theorem cover_walk_M49 (p : Fin (m + 1) → ℕ) (eps : ℝ) (heps : 0 < eps) (K : ℝ) (hK : 1 ≤ K)
    (Y : ℤ) (hY : 1 ≤ Y) (g : Fin (m + 1) → ℤ) (hg : ∀ j, 0 < g j)
    (hgco : ∀ i j, i ≠ j → IsCoprime (g i) (g j))
    (hgs : ∀ j, Small (p j) eps (g j)) (hgY : ∀ j, 4 * g j ≤ Y)
    (W : Finset (Fin m → ℤ)) (hWbox : ∀ w ∈ W, ∀ i, |w i| ≤ 2 * Y)
    (hWcard : (Y : ℝ) ^ m / K ≤ W.card)
    (hW : ∀ w ∈ W, Atom p eps Y w)
    (t : Fin m → ℤ) (ht : ∀ i, 2 * |t i| ≤ Y) :
    ∃ k : ℤ, (|k| : ℝ) ≤ 5 * 7 ^ m * K * Y ∧ Small (p 0) (5 * 7 ^ m * K * eps) k ∧
      ∀ i : Fin m, Small (p i.succ) (5 * 7 ^ m * K * eps) (k - t i) := by
  classical
  have hK0 : 0 < K := by linarith
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hWne : W.Nonempty := by
    have h1 : (0 : ℝ) < (W.card : ℝ) := lt_of_lt_of_le (by positivity) hWcard
    have h2 : 0 < W.card := by exact_mod_cast h1
    exact Finset.card_pos.1 h2
  -- the boxes
  set box : (Fin m → ℤ) → Prop := fun x => ∀ i, |x i| ≤ Y with hbox
  set B : Finset (Fin m → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-Y) Y) with hB
  set B3 : Finset (Fin m → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-(3 * Y)) (3 * Y)) with hB3
  have memB : ∀ x, x ∈ B ↔ box x := by
    intro x
    simp only [hB, hbox, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  -- a largest family of points with disjoint translates
  set good : Finset (Finset (Fin m → ℤ)) := B.powerset.filter (fun X =>
    ∀ x ∈ X, ∀ x' ∈ X, ∀ w ∈ W, ∀ w' ∈ W, x + w = x' + w' → x = x') with hgood
  have hne : good.Nonempty := ⟨∅, by simp [hgood]⟩
  obtain ⟨X, hX, hmax⟩ := Finset.exists_max_image good Finset.card hne
  rw [hgood, Finset.mem_filter, Finset.mem_powerset] at hX
  obtain ⟨hXB, hXd⟩ := hX
  -- the size of the family
  have hprod : X.card * W.card ≤ B3.card := by
    rw [← Finset.card_product]
    refine Finset.card_le_card_of_injOn (fun z => z.1 + z.2) ?_ ?_
    · intro z hz
      rw [Finset.mem_coe, Finset.mem_product] at hz
      have h1 := (memB _).1 (hXB hz.1)
      rw [Finset.mem_coe, hB3, Fintype.mem_piFinset]
      intro i
      have h2 := abs_le.1 (h1 i)
      have h3 := abs_le.1 (hWbox _ hz.2 i)
      show z.1 i + z.2 i ∈ Finset.Icc (-(3 * Y)) (3 * Y)
      rw [Finset.mem_Icc]
      omega
    · intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_product] at ha hb
      have h1 := hXd _ ha.1 _ hb.1 _ ha.2 _ hb.2 hab
      refine Prod.ext h1 ?_
      have h2 : a.1 + a.2 = b.1 + b.2 := hab
      rw [h1] at h2
      exact add_left_cancel h2
  have hB3card : (B3.card : ℝ) ≤ (7 * (Y : ℝ)) ^ m := by
    have e : B3.card = (6 * Y + 1).toNat ^ m := by
      rw [hB3, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Int.card_Icc]
      congr 2
      omega
    rw [e]
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ m
    have h1 : (((6 * Y + 1).toNat : ℕ) : ℤ) = 6 * Y + 1 := Int.toNat_of_nonneg (by omega)
    have h2 : (((6 * Y + 1).toNat : ℕ) : ℝ) = 6 * (Y : ℝ) + 1 := by exact_mod_cast h1
    have h3 : (1 : ℝ) ≤ Y := by exact_mod_cast hY
    rw [h2]; linarith
  have hXcard : (X.card : ℝ) ≤ 7 ^ m * K := by
    have h1 : (X.card : ℝ) * W.card ≤ (7 * (Y : ℝ)) ^ m := by
      have : (X.card : ℝ) * W.card ≤ B3.card := by exact_mod_cast hprod
      exact this.trans hB3card
    have h2 : (X.card : ℝ) * ((Y : ℝ) ^ m / K) ≤ (7 * (Y : ℝ)) ^ m :=
      le_trans (mul_le_mul_of_nonneg_left hWcard (Nat.cast_nonneg _)) h1
    have hYm : (0 : ℝ) < (Y : ℝ) ^ m := by positivity
    have h3 : (X.card : ℝ) * (Y : ℝ) ^ m ≤ (7 ^ m * K) * (Y : ℝ) ^ m := by
      have := mul_le_mul_of_nonneg_right h2 hK0.le
      have e1 : (X.card : ℝ) * ((Y : ℝ) ^ m / K) * K = X.card * (Y : ℝ) ^ m := by
        field_simp
      have e2 : (7 * (Y : ℝ)) ^ m * K = (7 ^ m * K) * (Y : ℝ) ^ m := by
        rw [mul_pow]; ring
      rwa [e1, e2] at this
    exact le_of_mul_le_mul_right h3 hYm
  -- every point of the box is a point of the family plus a difference of shifts
  have hcov : ∀ x, box x → ∃ c ∈ X, ∃ w ∈ W, ∃ w' ∈ W, x = c + w' - w := by
    intro x hx
    by_contra hno
    have hno' : ∀ c ∈ X, ∀ w ∈ W, ∀ w' ∈ W, x ≠ c + w' - w := by
      intro c hc w hw w' hw' e
      exact hno ⟨c, hc, w, hw, w', hw', e⟩
    have hxX : x ∉ X := by
      intro h
      obtain ⟨w, hw⟩ := hWne
      exact hno' x h w hw w hw (by abel)
    have hins : insert x X ∈ good := by
      rw [hgood, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨?_, ?_⟩
      · intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hy
        · exact (memB _).2 hx
        · exact hXB hy
      · intro a ha b hb w hw w' hw' e
        rcases Finset.mem_insert.1 ha with ha' | ha'
        · rcases Finset.mem_insert.1 hb with hb' | hb'
          · rw [ha', hb']
          · rw [ha'] at e
            exact absurd (eq_sub_of_add_eq e) (hno' b hb' w hw w' hw')
        · rcases Finset.mem_insert.1 hb with hb' | hb'
          · rw [hb'] at e
            exact absurd (eq_sub_of_add_eq e.symm) (hno' a ha' w' hw' w hw)
          · exact hXd a ha' b hb' w hw w' hw' e
    have := hmax _ hins
    rw [Finset.card_insert_of_notMem hxX] at this
    omega
  -- colours
  have hXne : X.Nonempty := by
    obtain ⟨c, hc, _⟩ := hcov 0 (fun i => by simp; omega)
    exact ⟨c, hc⟩
  obtain ⟨c0, hc0⟩ := hXne
  have hcol : ∀ x : Fin m → ℤ, ∃ c, c ∈ X ∧ (box x → ∃ w ∈ W, ∃ w' ∈ W, x = c + w' - w) := by
    intro x
    by_cases h : box x
    · obtain ⟨c, hc, w, hw, w', hw', e⟩ := hcov x h
      exact ⟨c, hc, fun _ => ⟨w, hw, w', hw', e⟩⟩
    · exact ⟨c0, hc0, fun h' => absurd h' h⟩
  choose col hcolX hcolrep using hcol
  -- jumps
  have hjump : ∀ a b, box a → box b → col a = col b → Rep p eps Y 4 (b - a) := by
    intro a b ha hb hab
    obtain ⟨w, hw, w', hw', ea⟩ := hcolrep a ha
    obtain ⟨u, hu, u', hu', eb⟩ := hcolrep b hb
    have e : b - a = u' + (-u) + (-w') + w := by
      calc b - a = (col b + u' - u) - (col a + w' - w) := by rw [← eb, ← ea]
        _ = u' + (-u) + (-w') + w := by rw [hab]; abel
    rw [e]
    exact (((Rep.atom (hW u' hu')).add (Rep.atom ((hW u hu).neg))).add
      (Rep.atom ((hW w' hw').neg))).add (Rep.atom (hW w hw))
  -- the steps
  have hgjY : ∀ j, g j ≤ Y := fun j => by have := hgY j; have := hg j; omega
  set stepv : Fin m → (Fin m → ℤ) := fun i => Pi.single i (g i.succ) with hstepv
  set diag : Fin m → ℤ := fun _ => g 0 with hdiag
  have hstepA : ∀ i, Atom p eps Y (stepv i) := by
    intro i
    refine ⟨0, by simp; omega, small_zero _ heps, fun j => ?_⟩
    rw [zero_sub]
    refine Small.neg ?_
    by_cases hji : j = i
    · subst hji
      simpa [hstepv] using hgs j.succ
    · simpa [hstepv, Pi.single_eq_of_ne hji] using small_zero (p j.succ) heps
  have hdiagA : Atom p eps Y diag := by
    refine ⟨g 0, by rw [abs_of_pos (hg 0)]; exact hgjY 0, hgs 0, fun j => ?_⟩
    simpa [hdiag] using small_zero (p j.succ) heps
  set step : (Fin m → ℤ) → (Fin m → ℤ) → Prop := fun a b =>
    Atom p eps Y (b - a) with hstep
  have hsR : ∀ a b, step a b → Rep p eps Y 1 (b - a) := fun a b h => Rep.atom h
  -- reducing one coordinate after another into the window above the target
  set R : (Fin m → ℤ) → (Fin m → ℤ) → Prop := fun a b => Walk box step a b with hR
  have Rtrans : ∀ a b c, R a b → R b c → R a c := by
    intro a b c hab hbc
    obtain ⟨l1, c1, b1, e1⟩ := hab
    obtain ⟨l2, c2, b2, e2⟩ := hbc
    refine ⟨l1 ++ l2, ?_, ?_, ?_⟩
    · rw [← List.cons_append]
      refine List.isChain_append.2 ⟨c1, c2.tail, fun x hx y hy => ?_⟩
      have hxb : x = b := by
        rw [List.getLast?_eq_getLast_of_ne_nil (by simp)] at hx
        rw [Option.mem_def, Option.some.injEq] at hx
        rw [← hx]; exact e1
      cases l2 with
      | nil => simp at hy
      | cons z l2 =>
        rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        rw [List.isChain_cons_cons] at c2
        rw [hxb, ← hy]; exact c2.1
    · intro x hx
      rw [← List.cons_append] at hx
      rcases List.mem_append.1 hx with h | h
      · exact b1 x h
      · exact b2 x (List.mem_cons_of_mem _ h)
    · cases l2 with
      | nil =>
        have hbc : b = c := by simpa using e2
        simp only [List.append_nil]
        rw [e1]; exact hbc
      | cons z l2 =>
        have h3 : (a :: (l1 ++ z :: l2)).getLast (by simp) = (z :: l2).getLast (by simp) := by
          simp only [← List.cons_append]
          rw [List.getLast_append_of_ne_nil _ (by simp)]
        rw [h3]
        rw [List.getLast_cons (by simp)] at e2
        exact e2
  -- the window above the target
  set win : (Fin m → ℤ) → Fin m → Prop := fun x i => t i ≤ x i ∧ x i < t i + g i.succ with hwin
  -- a coordinate can be moved into its window without leaving the box
  have hone : ∀ (i : Fin m) (n : ℕ) (x : Fin m → ℤ), box x →
      (t i - x i).natAbs + (x i - t i).natAbs ≤ n →
      (-(Y : ℤ) ≤ x i ∧ x i ≤ Y) →
      ∃ y, R x y ∧ box y ∧ win y i ∧ ∀ j, j ≠ i → y j = x j := by
    intro i n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hx hn hxi
      have hgi := hg i.succ
      have h4 := hgY i.succ
      have hti := abs_le.1 (show |t i| ≤ Y / 2 by have := ht i; omega)
      by_cases hin : win x i
      · exact ⟨x, Walk.refl hx, hx, hin, fun _ _ => rfl⟩
      rcases lt_or_ge (x i) (t i) with hlt | hge
      · -- step up
        set x' : Fin m → ℤ := x + stepv i with hx'
        have hx'i : x' i = x i + g i.succ := by simp [hx', hstepv]
        have hx'j : ∀ j, j ≠ i → x' j = x j := by
          intro j hj; simp [hx', hstepv, Pi.single_eq_of_ne hj]
        have hbx' : box x' := by
          intro j
          by_cases hj : j = i
          · subst hj
            rw [hx'i, abs_le]; omega
          · rw [hx'j j hj]; exact hx j
        have hstp : step x x' := by
          have : x' - x = stepv i := by rw [hx']; abel
          simp only [hstep, this]; exact hstepA i
        by_cases h : x i + g i.succ < t i
        · have hn' : (t i - x' i).natAbs + (x' i - t i).natAbs < n := by
            rw [hx'i]; omega
          obtain ⟨y, hy1, hy2, hy3, hy4⟩ := ih _ hn' x' hbx' le_rfl (abs_le.1 (hbx' i))
          refine ⟨y, Rtrans _ _ _ (Walk.head hx hstp (Walk.refl hbx')) hy1, hy2, hy3, ?_⟩
          intro j hj; rw [hy4 j hj, hx'j j hj]
        · have hw' : win x' i := by
            refine ⟨?_, ?_⟩ <;> rw [hx'i] <;> omega
          exact ⟨x', Walk.head hx hstp (Walk.refl hbx'), hbx', hw', hx'j⟩
      · -- step down
        have hge' : t i + g i.succ ≤ x i := by
          by_contra h
          exact hin ⟨hge, by omega⟩
        set x' : Fin m → ℤ := x - stepv i with hx'
        have hx'i : x' i = x i - g i.succ := by simp [hx', hstepv]
        have hx'j : ∀ j, j ≠ i → x' j = x j := by
          intro j hj; simp [hx', hstepv, Pi.single_eq_of_ne hj]
        have hbx' : box x' := by
          intro j
          by_cases hj : j = i
          · subst hj
            rw [hx'i, abs_le]; omega
          · rw [hx'j j hj]; exact hx j
        have hstp : step x x' := by
          have : x' - x = -(stepv i) := by rw [hx']; abel
          simp only [hstep, this]; exact (hstepA i).neg
        have hn' : (t i - x' i).natAbs + (x' i - t i).natAbs < n := by
          rw [hx'i]; omega
        obtain ⟨y, hy1, hy2, hy3, hy4⟩ := ih _ hn' x' hbx' le_rfl (abs_le.1 (hbx' i))
        refine ⟨y, Rtrans _ _ _ (Walk.head hx hstp (Walk.refl hbx')) hy1, hy2, hy3, ?_⟩
        intro j hj; rw [hy4 j hj, hx'j j hj]
  -- all coordinates
  have hall : ∀ (s : Finset (Fin m)) (x : Fin m → ℤ), box x →
      ∃ y, R x y ∧ box y ∧ (∀ i ∈ s, win y i) ∧ ∀ j, j ∉ s → y j = x j := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro x hx
      exact ⟨x, Walk.refl hx, hx, by simp, fun _ _ => rfl⟩
    | insert a s ha ih =>
      intro x hx
      obtain ⟨y, y1, y2, y3, y4⟩ := ih x hx
      obtain ⟨z, z1, z2, z3, z4⟩ := hone a _ y y2 le_rfl (abs_le.1 (y2 a))
      refine ⟨z, Rtrans _ _ _ y1 z1, z2, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi
        · exact z3
        · have hia : i ≠ a := fun h => ha (h ▸ hi)
          have e : z i = y i := z4 i hia
          have h := y3 i hi
          simp only [hwin] at h ⊢
          rw [e]; exact h
      · intro j hj
        rw [Finset.mem_insert, not_or] at hj
        rw [z4 j hj.1, y4 j hj.2]
  have h0 : box 0 := fun i => by simp; omega
  obtain ⟨y0, y01, y02, y03, _⟩ := hall Finset.univ 0 h0
  have y0w : ∀ i, win y0 i := fun i => y03 i (Finset.mem_univ i)
  -- diagonal steps keeping the window
  have hdiagstep : ∀ x, (∀ i, win x i) → box x →
      ∃ x', R x x' ∧ box x' ∧ (∀ i, win x' i) ∧
        ∀ i : Fin m, (g i.succ) ∣ (x' i - (x i + g 0)) := by
    intro x hxw hx
    set z : Fin m → ℤ := x + diag with hz
    have hzi : ∀ i, z i = x i + g 0 := fun i => by simp [hz, hdiag]
    have hbz : box z := by
      intro i
      have h1 := hxw i
      simp only [hwin] at h1
      have h2 := hgY i.succ
      have h3 := hgY 0
      have h4 := hg 0
      have h5 := hg i.succ
      have h6 := abs_le.1 (show |t i| ≤ Y / 2 by have := ht i; omega)
      rw [hzi, abs_le]; omega
    have hstp : step x z := by
      have : z - x = diag := by rw [hz]; abel
      simp only [hstep, this]; exact hdiagA
    -- reduce the coordinates back
    have hred : ∀ (n : ℕ) (u : Fin m → ℤ), box u →
        (∀ i, t i ≤ u i) → (∑ i, (u i - t i).toNat) ≤ n →
        ∃ v, R u v ∧ box v ∧ (∀ i, win v i) ∧ ∀ i : Fin m, (g i.succ) ∣ (v i - u i) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro u hu hlow hsum
        by_cases hdone : ∀ i, win u i
        · exact ⟨u, Walk.refl hu, hu, hdone, fun i => by simp⟩
        obtain ⟨i, hi⟩ := not_forall.1 hdone
        have hge : t i + g i.succ ≤ u i := by
          by_contra h
          exact hi ⟨hlow i, by omega⟩
        set u' : Fin m → ℤ := u - stepv i with hu'
        have hu'i : u' i = u i - g i.succ := by simp [hu', hstepv]
        have hu'j : ∀ j, j ≠ i → u' j = u j := by
          intro j hj; simp [hu', hstepv, Pi.single_eq_of_ne hj]
        have hbu' : box u' := by
          intro j
          by_cases hj : j = i
          · subst hj
            have h1 := abs_le.1 (hu j)
            have h2 := abs_le.1 (show |t j| ≤ Y / 2 by have := ht j; omega)
            have h3 := hg j.succ
            rw [hu'i, abs_le]; omega
          · rw [hu'j j hj]; exact hu j
        have hlow' : ∀ j, t j ≤ u' j := by
          intro j
          by_cases hj : j = i
          · subst hj; rw [hu'i]; omega
          · rw [hu'j j hj]; exact hlow j
        have hlt : (∑ j, (u' j - t j).toNat) < n := by
          refine lt_of_lt_of_le ?_ hsum
          refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
          · by_cases hj : j = i
            · subst hj
              have := hg j.succ
              rw [hu'i]; omega
            · rw [hu'j j hj]
          · have := hg i.succ
            rw [hu'i]; omega
        have hstp' : step u u' := by
          have : u' - u = -(stepv i) := by rw [hu']; abel
          simp only [hstep, this]; exact (hstepA i).neg
        obtain ⟨v, v1, v2, v3, v4⟩ := ih _ hlt u' hbu' hlow' le_rfl
        refine ⟨v, Rtrans _ _ _ (Walk.head hu hstp' (Walk.refl hbu')) v1, v2, v3, fun j => ?_⟩
        have h1 := v4 j
        by_cases hj : j = i
        · subst hj
          have e : v j - u j = (v j - u' j) - g j.succ := by rw [hu'i]; ring
          rw [e]; exact dvd_sub h1 dvd_rfl
        · rw [hu'j j hj] at h1; exact h1
    have hlowz : ∀ i, t i ≤ z i := by
      intro i
      have h1 := (hxw i).1
      have h2 := hg 0
      rw [hzi]; omega
    obtain ⟨v, v1, v2, v3, v4⟩ := hred _ z hbz hlowz le_rfl
    refine ⟨v, Rtrans _ _ _ (Walk.head hx hstp (Walk.refl hbz)) v1, v2, v3, fun i => ?_⟩
    have h := v4 i
    rwa [hzi] at h
  have hiter : ∀ N : ℕ, ∃ x, R y0 x ∧ box x ∧ (∀ i, win x i) ∧
      ∀ i : Fin m, (g i.succ) ∣ (x i - (y0 i + N * g 0)) := by
    intro N
    induction N with
    | zero => exact ⟨y0, Walk.refl y02, y02, y0w, fun i => by simp⟩
    | succ N ih =>
      obtain ⟨x, x1, x2, x3, x4⟩ := ih
      obtain ⟨x', z1, z2, z3, z4⟩ := hdiagstep x x3 x2
      refine ⟨x', Rtrans _ _ _ x1 z1, z2, z3, fun i => ?_⟩
      have e : x' i - (y0 i + ((N + 1 : ℕ) : ℤ) * g 0)
          = (x' i - (x i + g 0)) + (x i - (y0 i + (N : ℤ) * g 0)) := by push_cast; ring
      rw [e]; exact dvd_add (z4 i) (x4 i)
  -- the number of diagonal steps
  have hN : ∃ N : ℕ, ∀ i : Fin m, (g i.succ) ∣ (t i - (y0 i + N * g 0)) := by
    set P : ℤ := ∏ i : Fin m, g i.succ with hP
    have hP0 : 0 < P := Finset.prod_pos (fun i _ => hg i.succ)
    have hsolve : ∀ s : Finset (Fin m), ∃ N : ℤ, ∀ i ∈ s,
        (g i.succ) ∣ (t i - (y0 i + N * g 0)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by simp⟩
      | insert a s ha ih =>
        obtain ⟨N, hN⟩ := ih
        set Q : ℤ := ∏ i ∈ s, g i.succ with hQ
        have hco : IsCoprime (Q * g 0) (g a.succ) := by
          refine IsCoprime.mul_left ?_ (hgco 0 a.succ (Fin.succ_ne_zero a).symm)
          refine IsCoprime.prod_left (fun i hi => hgco _ _ ?_)
          intro h
          exact ha (Fin.succ_injective _ h ▸ hi)
        obtain ⟨u, v, huv⟩ := hco
        set d : ℤ := t a - (y0 a + N * g 0) with hd
        refine ⟨N + d * u * Q, fun i hi => ?_⟩
        rcases Finset.mem_insert.1 hi with rfl | hi
        · have e : t i - (y0 i + (N + d * u * Q) * g 0) = d * v * g i.succ := by
            have h1 : u * (Q * g 0) = 1 - v * g i.succ := by linear_combination huv
            have h2 : t i - (y0 i + (N + d * u * Q) * g 0) = d - d * (u * (Q * g 0)) := by
              rw [hd]; ring
            rw [h2, h1]; ring
          rw [e]; exact dvd_mul_left _ _
        · have e : t i - (y0 i + (N + d * u * Q) * g 0)
              = (t i - (y0 i + N * g 0)) - d * u * g 0 * Q := by ring
          rw [e]
          exact dvd_sub (hN i hi) (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hi) _)
    obtain ⟨N, hN⟩ := hsolve Finset.univ
    refine ⟨(N % P).toNat, fun i => ?_⟩
    have h1 : (((N % P).toNat : ℕ) : ℤ) = N % P := Int.toNat_of_nonneg (Int.emod_nonneg _ hP0.ne')
    have h2 : (g i.succ) ∣ (N - N % P) :=
      dvd_trans (Finset.dvd_prod_of_mem (fun i : Fin m => g i.succ) (Finset.mem_univ i))
        (Int.dvd_self_sub_of_emod_eq rfl)
    have e : t i - (y0 i + (((N % P).toNat : ℕ) : ℤ) * g 0)
        = (t i - (y0 i + N * g 0)) + (N - N % P) * g 0 := by rw [h1]; ring
    rw [e]
    exact dvd_add (hN i (Finset.mem_univ i)) (dvd_mul_of_dvd_left h2 _)
  obtain ⟨N, hN⟩ := hN
  obtain ⟨x, x1, x2, x3, x4⟩ := hiter N
  have hxt : x = t := by
    funext i
    have h1 : (g i.succ) ∣ (x i - t i) := by
      have e : x i - t i = (x i - (y0 i + N * g 0)) - (t i - (y0 i + N * g 0)) := by ring
      rw [e]; exact dvd_sub (x4 i) (hN i)
    have h2 := x3 i
    simp only [hwin] at h2
    have h3 : |x i - t i| < g i.succ := by rw [abs_lt]; omega
    have h4 := Int.eq_zero_of_abs_lt_dvd h1 h3
    omega
  have hwalk : R 0 t := by
    rw [← hxt]; exact Rtrans _ _ _ y01 x1
  obtain ⟨l, lc, lb, le⟩ := hwalk
  have hrep : Rep p eps Y (5 * X.card) (t - 0) :=
    shortcut col box hjump step hsR t X.card X le_rfl 0 l lc
      (fun z hz => ⟨lb z hz, hcolX z⟩) le
  rw [sub_zero] at hrep
  obtain ⟨L, Llen, Latom, Lsum⟩ := hrep
  obtain ⟨k, hk, hs⟩ := realise heps L Latom
  have hlen : (L.length : ℝ) ≤ 5 * 7 ^ m * K := by
    have h1 : (L.length : ℝ) ≤ 5 * X.card := by exact_mod_cast Llen
    nlinarith [hXcard]
  have hbig : 0 < 5 * 7 ^ m * K * eps := by positivity
  obtain ⟨s0, si⟩ := hs (5 * 7 ^ m * K * eps) (mul_le_mul_of_nonneg_right hlen heps.le) hbig
  refine ⟨k, ?_, s0, fun i => ?_⟩
  · have h1 : ((|k| : ℤ) : ℝ) ≤ (L.length : ℝ) * Y := by exact_mod_cast hk
    push_cast at h1
    exact h1.trans (mul_le_mul_of_nonneg_right hlen hY0.le)
  · have h := si i
    rwa [Lsum] at h

/-- A prime-square power with a small first gap is small at every level. -/
lemma small_power {p n : ℕ} (hp : 2 ≤ p) {eps : ℝ} (heps : 0 < eps)
    (h : 1 / (p : ℝ) ^ (2 * n + 1) < eps) : Small p eps ((p : ℤ) ^ (n ^ 2)) := by
  intro k
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hp0 : (0 : ℝ) < p := by linarith
  have hx : ((((p : ℤ) ^ (n ^ 2) : ℤ)) : ℝ) = (p : ℝ) ^ (n ^ 2) := by push_cast; ring
  rw [hx]
  rcases le_or_gt k n with hk | hk
  · have hk2 : k ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hk 2
    have e : (p : ℝ) ^ (n ^ 2) / (p : ℝ) ^ (k ^ 2) = ((p ^ (n ^ 2 - k ^ 2) : ℕ) : ℝ) := by
      rw [div_eq_iff (pow_ne_zero _ hp0.ne')]
      push_cast
      rw [← pow_add, Nat.sub_add_cancel hk2]
    rw [e, round_natCast]
    simpa using heps
  · have hsq : n ^ 2 + (2 * n + 1) ≤ k ^ 2 := by
      have h2 : (n + 1) ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hk 2
      have h3 : (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) := by ring
      omega
    set x : ℝ := (p : ℝ) ^ (n ^ 2) / (p : ℝ) ^ (k ^ 2) with hxd
    have hx0 : 0 ≤ x := by positivity
    have hxle : x ≤ 1 / (p : ℝ) ^ (2 * n + 1) := by
      rw [hxd, div_le_div_iff₀ (pow_pos hp0 _) (pow_pos hp0 _), one_mul, ← pow_add]
      exact pow_le_pow_right₀ hp1 hsq
    have h1 : |x - round x| ≤ |x - ((0 : ℤ) : ℝ)| := round_le x 0
    rw [Int.cast_zero, sub_zero, abs_of_nonneg hx0] at h1
    exact lt_of_le_of_lt (h1.trans hxle) h

/-- The covering theorem with the prime-square powers as the steps. -/
theorem cover_prime_M49 (p : Fin (m + 1) → ℕ) (hp : ∀ j, 2 ≤ p j)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (eps : ℝ) (heps : 0 < eps)
    (K : ℝ) (hK : 1 ≤ K) (Y : ℤ) (hY : 1 ≤ Y) (n : Fin (m + 1) → ℕ)
    (hn : ∀ j, 1 / (p j : ℝ) ^ (2 * n j + 1) < eps)
    (hnY : ∀ j, 4 * (p j : ℤ) ^ (n j ^ 2) ≤ Y)
    (W : Finset (Fin m → ℤ)) (hWbox : ∀ w ∈ W, ∀ i, |w i| ≤ 2 * Y)
    (hWcard : (Y : ℝ) ^ m / K ≤ W.card)
    (hW : ∀ w ∈ W, ∃ u : ℤ, |u| ≤ Y ∧ Small (p 0) eps u ∧
      ∀ i : Fin m, Small (p i.succ) eps (u - w i))
    (t : Fin m → ℤ) (ht : ∀ i, 2 * |t i| ≤ Y) :
    ∃ k : ℤ, (|k| : ℝ) ≤ 5 * 7 ^ m * K * Y ∧ Small (p 0) (5 * 7 ^ m * K * eps) k ∧
      ∀ i : Fin m, Small (p i.succ) (5 * 7 ^ m * K * eps) (k - t i) := by
  refine cover_walk_M49 p eps heps K hK Y hY (fun j => (p j : ℤ) ^ (n j ^ 2))
    (fun j => ?_) (fun i j hij => ?_) (fun j => small_power (hp j) heps (hn j)) hnY
    W hWbox hWcard hW t ht
  · have : (0 : ℤ) < p j := by exact_mod_cast (show 0 < p j by have := hp j; omega)
    exact pow_pos this _
  · exact ((Nat.isCoprime_iff_coprime.2 (hco i j hij)).pow)

end ThreePrimesCoverM49
