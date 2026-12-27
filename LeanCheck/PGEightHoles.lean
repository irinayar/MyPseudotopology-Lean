import Mathlib

/-!
# PGeight: recurring hole differences and the pattern form of test (II)

Let `G` be an abelian group, `E ⊆ G`, `A = E ∪ {0}` and `B = G \ A` (the *holes*).
Test (II) of Theorem `thm:selectivevicinity` says that there are no injective sequences
`x i`, `y j` in `E` with `x i + y j ∉ A` for all `i ≤ j`.

This module formalizes the combinatorial results of PGeight around this test:

* `pattern_of_not_testII`, `recurring_of_not_testII`, `not_testII_of_pattern`,
  `not_testII_iff_pattern`: Proposition `prop:holesgeneral` and Corollary `cor:patternsII`
  (first statement): (II) fails iff some injective sequence `x` in `E` has, for every `k`,
  infinitely many `y ∈ E` with `x 0 + y, ..., x (k-1) + y` all holes; the differences
  `x i - x i'` are then recurring differences of the holes.
* `testII_of_no_clique`, `testII_of_Uk`, `Uk_succ`: the "hence" part of
  Proposition `prop:holesgeneral` (no infinite clique in the gap graph, or `(U_k)` for some
  `k`, gives (II)) and the monotonicity `(U_k) → (U_{k+1})`.
* `recurring_neg`, `recurring_mul`, `not_recurring_of_finite`, `CP_mul_mem`,
  `not_recurring_CP_of_finite`: Proposition `prop:recurringgaps` (the recurring differences
  are symmetric and stable under multiplication by `C(P)`, so for `P ≠ ∅` they are empty or
  infinite).
* `translates_finite_of_not_dvd`: Proposition `prop:Rmodn` (if no recurring difference is
  divisible by `n`, then every set of more than `n` integers has only finitely many
  translates inside the holes).
* `parity_split`: the parity reduction of Corollary `cor:patternsII` for
  `E ∪ {0} = 2ℤ ∪ T`.
* `finiteQ_array`: the explicit violating array of Remark `rem:polyholesII` for finite `Q`.

The analytic results (polynomial holes, sieve and Maynard-type statements) are not
formalized here.
-/

set_option autoImplicit false

namespace PG
namespace EightHoles

section General

variable {G : Type*} [AddCommGroup G]

/-- Test (II) of Theorem `thm:selectivevicinity` for `E`, with `A = E ∪ {0}`. -/
def TestII (E : Set G) : Prop :=
  ¬ ∃ x y : ℕ → G, Function.Injective x ∧ Function.Injective y ∧
    (∀ i, x i ∈ E) ∧ (∀ j, y j ∈ E) ∧ ∀ i j, i ≤ j → x i + y j ∉ insert (0 : G) E

/-- The holes `B = G \ (E ∪ {0})`. -/
def holes (E : Set G) : Set G := (insert (0 : G) E)ᶜ

/-- `δ` is a recurring difference of `B`: `δ ≠ 0` and `b, b + δ ∈ B` for infinitely many `b`. -/
def Recurring (B : Set G) (δ : G) : Prop :=
  δ ≠ 0 ∧ {b : G | b ∈ B ∧ b + δ ∈ B}.Infinite

/-- The translates `y` with `S + y ⊆ B`. -/
def translates (B : Set G) (S : Finset G) : Set G := {y : G | ∀ s ∈ S, s + y ∈ B}

/-- Two distinct points of a pattern with infinitely many translates in `B` differ by a
recurring difference of `B`. -/
theorem recurring_of_translates {B : Set G} {s s' : G} (hne : s ≠ s') {T : Set G}
    (hT : T.Infinite) (hs : ∀ y ∈ T, s + y ∈ B) (hs' : ∀ y ∈ T, s' + y ∈ B) :
    Recurring B (s - s') := by
  refine ⟨sub_ne_zero.mpr hne, ?_⟩
  have hinj : Set.InjOn (fun y => s' + y) T := fun a _ b _ h => by simpa using h
  refine Set.Infinite.mono ?_ ((Set.infinite_image_iff hinj).mpr hT)
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨hs' y hy, ?_⟩
  have : s' + y + (s - s') = s + y := by abel
  simp only [this]
  exact hs y hy

/-- Proposition `prop:holesgeneral`, pattern part: a violation of (II) gives an injective
sequence in `E` whose initial segments have infinitely many translates (by elements of `E`)
inside the holes. -/
theorem pattern_of_not_testII {E : Set G} (h : ¬ TestII E) :
    ∃ x : ℕ → G, Function.Injective x ∧ (∀ i, x i ∈ E) ∧
      ∀ k, {y : G | y ∈ E ∧ ∀ i < k, x i + y ∈ holes E}.Infinite := by
  obtain ⟨x, y, hx, hy, hxE, hyE, hxy⟩ := not_not.mp h
  refine ⟨x, hx, hxE, fun k => ?_⟩
  have hsub : Set.range (fun j => y (j + k)) ⊆
      {y' : G | y' ∈ E ∧ ∀ i < k, x i + y' ∈ holes E} := by
    rintro _ ⟨j, rfl⟩
    exact ⟨hyE _, fun i hi => hxy i (j + k) (by omega)⟩
  refine Set.Infinite.mono hsub (Set.infinite_range_of_injective ?_)
  intro a b hab
  have := hy hab
  omega

/-- Proposition `prop:holesgeneral`, clique part: in a violation of (II) all differences
`x i - x i'` (`i ≠ i'`) are recurring differences of the holes. -/
theorem recurring_of_not_testII {E : Set G} (h : ¬ TestII E) :
    ∃ x : ℕ → G, Function.Injective x ∧ (∀ i, x i ∈ E) ∧
      (∀ i i', i ≠ i' → Recurring (holes E) (x i - x i')) ∧
      ∀ k, {y : G | y ∈ E ∧ ∀ i < k, x i + y ∈ holes E}.Infinite := by
  obtain ⟨x, hx, hxE, hT⟩ := pattern_of_not_testII h
  refine ⟨x, hx, hxE, fun i i' hii' => ?_, hT⟩
  exact recurring_of_translates (hx.ne hii') (hT (i + i' + 1))
    (fun y hy => hy.2 i (by omega)) (fun y hy => hy.2 i' (by omega))

/-- Corollary `cor:patternsII`, converse direction: such a pattern sequence violates (II). -/
theorem not_testII_of_pattern {E : Set G} (x : ℕ → G) (hx : Function.Injective x)
    (hxE : ∀ i, x i ∈ E)
    (hT : ∀ k, {y : G | y ∈ E ∧ ∀ i < k, x i + y ∈ holes E}.Infinite) : ¬ TestII E := by
  classical
  have hex : ∀ (k : ℕ) (s : Finset G), ∃ a,
      a ∈ {y : G | y ∈ E ∧ ∀ i < k + 1, x i + y ∈ holes E} ∧ a ∉ s :=
    fun k s => (hT (k + 1)).exists_notMem_finset s
  choose pick hpick hpick' using hex
  let g : ℕ → Finset G := fun n => Nat.rec ∅ (fun k s => insert (pick k s) s) n
  let y : ℕ → G := fun k => pick k (g k)
  have hg : ∀ k j, j < k → y j ∈ g k := by
    intro k
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      intro j hj
      show y j ∈ insert (pick k (g k)) (g k)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact Finset.mem_insert_of_mem (ih j h)
      · subst h; exact Finset.mem_insert_self _ _
  have hy : Function.Injective y := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have h1 := hg b a h
      rw [hab] at h1
      exact hpick' b (g b) h1
    · have h1 := hg a b h
      rw [← hab] at h1
      exact hpick' a (g a) h1
  intro hII
  exact hII ⟨x, y, hx, hy, hxE, fun j => (hpick j (g j)).1,
    fun i j hij => (hpick j (g j)).2 i (by omega)⟩

/-- Corollary `cor:patternsII`, first statement. -/
theorem not_testII_iff_pattern (E : Set G) :
    ¬ TestII E ↔ ∃ x : ℕ → G, Function.Injective x ∧ (∀ i, x i ∈ E) ∧
      ∀ k, {y : G | y ∈ E ∧ ∀ i < k, x i + y ∈ holes E}.Infinite :=
  ⟨pattern_of_not_testII, fun ⟨x, hx, hxE, hT⟩ => not_testII_of_pattern x hx hxE hT⟩

/-- Proposition `prop:holesgeneral`: if the gap graph `Cay(G, R(B))` has no infinite clique
(every injective sequence has two terms whose difference is not recurring), (II) holds. -/
theorem testII_of_no_clique {E : Set G}
    (h : ∀ x : ℕ → G, Function.Injective x →
      ∃ i i', i ≠ i' ∧ ¬ Recurring (holes E) (x i - x i')) : TestII E := by
  by_contra hII
  obtain ⟨x, hx, -, hrec, -⟩ := recurring_of_not_testII hII
  obtain ⟨i, i', hii', hn⟩ := h x hx
  exact hn (hrec i i' hii')

/-- Proposition `prop:holesgeneral`: if every `k`-element set has only finitely many
translates inside the holes (`(U_k)`), (II) holds. -/
theorem testII_of_Uk {E : Set G} (k : ℕ)
    (h : ∀ S : Finset G, S.card = k → (translates (holes E) S).Finite) : TestII E := by
  classical
  by_contra hII
  obtain ⟨x, hx, -, hT⟩ := pattern_of_not_testII hII
  have hcard : ((Finset.range k).image x).card = k := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_range]
  refine hT k (Set.Finite.subset (h _ hcard) ?_)
  intro y hy s hs
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hs
  exact hy.2 i (Finset.mem_range.mp hi)

/-- `(U_k)` implies `(U_{k+1})`. -/
theorem Uk_succ {B : Set G} (k : ℕ)
    (h : ∀ S : Finset G, S.card = k → (translates B S).Finite) :
    ∀ S : Finset G, S.card = k + 1 → (translates B S).Finite := by
  intro S hS
  obtain ⟨t, htS, htc⟩ := Finset.exists_subset_card_eq (show k ≤ S.card by omega)
  exact (h t htc).subset (fun y hy s hs => hy s (htS hs))

/-- Recurring differences are symmetric. -/
theorem recurring_neg {B : Set G} {δ : G} (h : Recurring B δ) : Recurring B (-δ) := by
  refine ⟨neg_ne_zero.mpr h.1, ?_⟩
  have hinj : Set.InjOn (fun b => b + δ) {b : G | b ∈ B ∧ b + δ ∈ B} :=
    fun a _ b _ hab => by simpa using hab
  refine Set.Infinite.mono ?_ ((Set.infinite_image_iff hinj).mpr h.2)
  rintro _ ⟨b, hb, rfl⟩
  refine ⟨hb.2, ?_⟩
  simpa using hb.1

end General

section Integers

/-- Proposition `prop:recurringgaps`: if `B ⊆ ℤ` is stable under multiplication by `c ≠ 0`,
then so are its recurring differences. -/
theorem recurring_mul {B : Set ℤ} {δ c : ℤ} (hc : c ≠ 0) (hB : ∀ b ∈ B, c * b ∈ B)
    (h : Recurring B δ) : Recurring B (c * δ) := by
  refine ⟨mul_ne_zero hc h.1, ?_⟩
  have hinj : Set.InjOn (fun b => c * b) {b : ℤ | b ∈ B ∧ b + δ ∈ B} :=
    fun a _ b _ hab => mul_left_cancel₀ hc hab
  refine Set.Infinite.mono ?_ ((Set.infinite_image_iff hinj).mpr h.2)
  rintro _ ⟨b, hb, rfl⟩
  refine ⟨hB b hb.1, ?_⟩
  have : c * b + c * δ = c * (b + δ) := by ring
  simp only [this]
  exact hB _ hb.2

/-- Proposition `prop:recurringgaps`: if `B ⊆ ℤ` is stable under multiplication by some `c`
with `|c| ≥ 2` and has only finitely many recurring differences, it has none. -/
theorem not_recurring_of_finite {B : Set ℤ} {c : ℤ} (hc : 2 ≤ c.natAbs)
    (hB : ∀ b ∈ B, c * b ∈ B) (hfin : {δ : ℤ | Recurring B δ}.Finite) (δ : ℤ) :
    ¬ Recurring B δ := by
  intro hδ
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0] at hc; simp at hc
  have hall : ∀ n : ℕ, Recurring B (c ^ n * δ) := by
    intro n
    induction n with
    | zero => simpa using hδ
    | succ n ih =>
      have : c ^ (n + 1) * δ = c * (c ^ n * δ) := by ring
      rw [this]
      exact recurring_mul hc0 hB ih
  have hinj : Function.Injective (fun n : ℕ => c ^ n * δ) := by
    intro m n hmn
    have h1 : c ^ m = c ^ n := mul_right_cancel₀ hδ.1 hmn
    have h2 : c.natAbs ^ m = c.natAbs ^ n := by
      rw [← Int.natAbs_pow, ← Int.natAbs_pow, h1]
    exact Nat.pow_right_injective hc h2
  exact (Set.infinite_range_of_injective hinj).mono (by
    rintro _ ⟨n, rfl⟩; exact hall n) hfin

/-- The set `C(P)` of the nonzero integers all of whose prime factors lie in `P`. -/
def CP (P : Set ℕ) : Set ℤ := {z : ℤ | z ≠ 0 ∧ ∀ q : ℕ, q.Prime → (q : ℤ) ∣ z → q ∈ P}

/-- `C(P)` is stable under multiplication by every `p ∈ P` (for `P` a set of primes). -/
theorem CP_mul_mem {P : Set ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P) {z : ℤ}
    (hz : z ∈ CP P) : (p : ℤ) * z ∈ CP P := by
  refine ⟨mul_ne_zero (by exact_mod_cast hp.ne_zero) hz.1, fun q hq hdvd => ?_⟩
  rcases (Nat.prime_iff_prime_int.mp hq).dvd_or_dvd hdvd with h | h
  · have : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd_natCast.mp h)
    rw [this]; exact hpP
  · exact hz.2 q hq h

/-- Proposition `prop:recurringgaps`: for `P` containing a prime, `R(C(P))` is empty or
infinite. -/
theorem not_recurring_CP_of_finite {P : Set ℕ} {p : ℕ} (hp : p.Prime)
    (hpP : p ∈ P) (hfin : {δ : ℤ | Recurring (CP P) δ}.Finite) (δ : ℤ) :
    ¬ Recurring (CP P) δ := by
  have hc : 2 ≤ (p : ℤ).natAbs := by
    rw [Int.natAbs_natCast]; have := hp.two_le; omega
  exact not_recurring_of_finite hc (fun b hb => CP_mul_mem hp hpP hb) hfin δ

/-- Proposition `prop:Rmodn`: if no recurring difference of `B ⊆ ℤ` is divisible by `n ≥ 1`,
every set of more than `n` integers has only finitely many translates inside `B`. -/
theorem translates_finite_of_not_dvd {B : Set ℤ} {n : ℕ} (hn : 0 < n)
    (h : ∀ δ, Recurring B δ → ¬ (n : ℤ) ∣ δ) (S : Finset ℤ) (hS : n < S.card) :
    (translates B S).Finite := by
  by_contra hinf
  have hmaps : ∀ a ∈ S, (fun s : ℤ => (s % (n : ℤ)).toNat) a ∈ Finset.range n := by
    intro a _
    have h1 := Int.emod_nonneg a (show (n : ℤ) ≠ 0 by exact_mod_cast hn.ne')
    have h2 := Int.emod_lt_of_pos a (show (0 : ℤ) < n by exact_mod_cast hn)
    simp only [Finset.mem_range]
    omega
  obtain ⟨a, ha, b, hb, hab, hfab⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by simpa using hS) hmaps
  have hmod : a % (n : ℤ) = b % (n : ℤ) := by
    have h1 := Int.emod_nonneg a (show (n : ℤ) ≠ 0 by exact_mod_cast hn.ne')
    have h2 := Int.emod_nonneg b (show (n : ℤ) ≠ 0 by exact_mod_cast hn.ne')
    have hfab' : (a % (n : ℤ)).toNat = (b % (n : ℤ)).toNat := hfab
    omega
  have hdvd : (n : ℤ) ∣ b - a := Int.ModEq.dvd hmod
  have hrec := recurring_of_translates (B := B) (Ne.symm hab) hinf
    (fun y hy => hy b hb) (fun y hy => hy a ha)
  exact h _ hrec hdvd

/-- Corollary `cor:patternsII`, parity reduction: if all holes are odd, a pattern `x 0, x 1,
...` of one parity can only be translated into the holes by `y` of the other parity. -/
theorem parity_split {B : Set ℤ} (hB : ∀ b ∈ B, Odd b) {s y : ℤ} (h : s + y ∈ B) :
    (Even s ↔ Odd y) := by
  have := hB _ h
  constructor
  · intro hs
    by_contra hy
    rw [Int.not_odd_iff_even] at hy
    exact (Int.not_even_iff_odd.mpr this) (hs.add hy)
  · intro hy
    by_contra hs
    rw [Int.not_even_iff_odd] at hs
    exact (Int.not_even_iff_odd.mpr this) (hs.add_odd hy)

/-- Remark `rem:polyholesII`, finite `Q`: with `M` odd, `x i = M (2i+1)` is odd and divisible
by every divisor of `M`, `y j = 2 M j + M + 1` is even, and every `x i + y j` is odd and
prime to `M` (every common divisor is a unit). -/
theorem finiteQ_array {M : ℤ} (hM : Odd M) (i j : ℤ) :
    Odd (M * (2 * i + 1)) ∧ Even (2 * M * j + M + 1) ∧
      Odd (M * (2 * i + 1) + (2 * M * j + M + 1)) ∧
      ∀ q : ℤ, q ∣ M → q ∣ M * (2 * i + 1) + (2 * M * j + M + 1) → IsUnit q := by
  refine ⟨hM.mul (odd_two_mul_add_one i), ?_, ⟨M * (i + j + 1), by ring⟩, ?_⟩
  · obtain ⟨m, hm⟩ := hM
    exact ⟨M * j + m + 1, by rw [hm]; ring⟩
  · intro q hqM hq
    have h1 : q ∣ M * (2 * i + 2 * j + 2) := Dvd.dvd.mul_right hqM _
    have h2 : M * (2 * i + 1) + (2 * M * j + M + 1) = M * (2 * i + 2 * j + 2) + 1 := by ring
    rw [h2] at hq
    exact isUnit_of_dvd_one ((Int.dvd_add_right h1).mp hq)

end Integers

end EightHoles
end PG
