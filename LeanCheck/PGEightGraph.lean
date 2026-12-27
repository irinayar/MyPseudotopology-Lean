import LeanCheck.PGEightHoles

/-!
# PGeight, Theorem `thm:graphholes`: missing weight-two vectors

Let `G = ⊕_{n ∈ ℕ} ℤ/2`, modelled as `ℕ →₀ ZMod 2`, with unit vectors `e n`. For a simple graph
`Γ` on `ℕ` let `T_Γ = {e u + e v : u v adjacent}` and `E_Γ = G \ (T_Γ ∪ {0})`.

`not_testII_iff_halfGraph` (Theorem `thm:graphholes`, test (II) part): test (II) fails for
`E_Γ` iff `Γ` contains an infinite half graph, that is injective sequences `u i`, `v j` of
vertices with `u i` adjacent to `v j` for all `i ≤ j`.

`no_halfGraph_of_locallyFinite`, `no_halfGraph_of_star`: the "in particular" part (graphs of
finite degree and stars have no infinite half graph).

The statement that test (I) holds for `E_Γ` is not formalized here.
The proof is pointwise: instead of weights it evaluates the vectors at single coordinates.
-/

set_option autoImplicit false

namespace PG
namespace EightGraph

open PG.EightHoles

/-- The group `⊕_{n ∈ ℕ} ℤ/2`. -/
abbrev V := ℕ →₀ ZMod 2

/-- The unit vector `e a`. -/
noncomputable def e (a : ℕ) : V := Finsupp.single a 1

/-- `T_Γ`: the weight-two vectors `e a + e b` with `a b` an edge. -/
def Tset (Γ : SimpleGraph ℕ) : Set V := {z | ∃ a b, Γ.Adj a b ∧ z = e a + e b}

/-- `E_Γ = G \ (T_Γ ∪ {0})`. -/
def Egr (Γ : SimpleGraph ℕ) : Set V := {z | z ≠ 0 ∧ z ∉ Tset Γ}

/-- An infinite half graph in `Γ`. -/
def HalfGraph (Γ : SimpleGraph ℕ) : Prop :=
  ∃ u v : ℕ → ℕ, Function.Injective u ∧ Function.Injective v ∧
    ∀ i j, i ≤ j → Γ.Adj (u i) (v j)

theorem e_apply (a c : ℕ) : e a c = if a = c then 1 else 0 := by
  simp [e, Finsupp.single_apply]

theorem e_injective : Function.Injective e :=
  Finsupp.single_left_injective (one_ne_zero : (1 : ZMod 2) ≠ 0)

theorem e_ne_zero (a : ℕ) : e a ≠ 0 := by simp [e]

theorem add_self_V (f : V) : f + f = 0 := by
  ext c
  rw [Finsupp.add_apply, Finsupp.zero_apply]
  generalize f c = t
  revert t
  decide

theorem solve {f g h : V} (H : f + g = h) : g = f + h := by
  rw [← H, ← add_assoc, add_self_V, zero_add]

theorem pair_apply_ne {a b c : ℕ} (h : (e a + e b) c ≠ 0) : c = a ∨ c = b := by
  rw [Finsupp.add_apply, e_apply, e_apply] at h
  by_contra hc
  push_neg at hc
  rw [if_neg (Ne.symm hc.1), if_neg (Ne.symm hc.2)] at h
  exact h (add_zero 0)

theorem pair_apply_left {a b : ℕ} (hab : a ≠ b) : (e a + e b) a = 1 := by
  rw [Finsupp.add_apply, e_apply, e_apply, if_pos rfl, if_neg (Ne.symm hab), add_zero]

theorem pair_apply_right {a b : ℕ} (hab : a ≠ b) : (e a + e b) b = 1 := by
  rw [add_comm]; exact pair_apply_left hab.symm

theorem pair_apply_off {a b c : ℕ} (ha : c ≠ a) (hb : c ≠ b) : (e a + e b) c = 0 := by
  rw [Finsupp.add_apply, e_apply, e_apply, if_neg (Ne.symm ha), if_neg (Ne.symm hb), add_zero]

theorem pair_ne_zero {a b : ℕ} (hab : a ≠ b) : e a + e b ≠ 0 := fun h => by
  have h1 := pair_apply_left hab
  rw [h, Finsupp.zero_apply] at h1
  exact zero_ne_one h1

variable {Γ : SimpleGraph ℕ}

theorem zero_notMem_T : (0 : V) ∉ Tset Γ := by
  rintro ⟨a, b, hab, h⟩
  exact pair_ne_zero hab.ne h.symm

theorem e_notMem_T (u : ℕ) : e u ∉ Tset Γ := by
  rintro ⟨a, b, hab, h⟩
  have h1 := pair_apply_left hab.ne
  have h2 := pair_apply_right hab.ne
  rw [← h, e_apply] at h1 h2
  have hua : u = a := by
    by_contra hne; rw [if_neg hne] at h1; exact zero_ne_one h1
  have hub : u = b := by
    by_contra hne; rw [if_neg hne] at h2; exact zero_ne_one h2
  exact hab.ne (hua.symm.trans hub)

theorem adj_of_mem_T {u v : ℕ} (h : e u + e v ∈ Tset Γ) : Γ.Adj u v := by
  obtain ⟨a, b, hab, hz⟩ := h
  have hne := hab.ne
  have huv : u ≠ v := by
    rintro rfl
    rw [add_self_V] at hz
    exact pair_ne_zero hne hz.symm
  have ha : (e u + e v) a ≠ 0 := by rw [hz, pair_apply_left hne]; exact one_ne_zero
  have hb : (e u + e v) b ≠ 0 := by rw [hz, pair_apply_right hne]; exact one_ne_zero
  rcases pair_apply_ne ha with ha' | ha' <;> rcases pair_apply_ne hb with hb' | hb'
  · exact absurd (ha'.trans hb'.symm) hne
  · rw [← ha', ← hb']; exact hab
  · rw [← ha', ← hb']; exact hab.symm
  · exact absurd (ha'.trans hb'.symm) hne

/-- A half graph gives a violation of test (II). -/
theorem not_testII_of_halfGraph (h : HalfGraph Γ) : ¬ TestII (Egr Γ) := by
  obtain ⟨u, v, hu, hv, huv⟩ := h
  intro hII
  apply hII
  refine ⟨fun i => e (u i), fun j => e (v j), e_injective.comp hu, e_injective.comp hv,
    fun i => ⟨e_ne_zero _, e_notMem_T _⟩, fun j => ⟨e_ne_zero _, e_notMem_T _⟩,
    fun i j hij hin => ?_⟩
  have hT : e (u i) + e (v j) ∈ Tset Γ := ⟨_, _, huv i j hij, rfl⟩
  rcases Set.mem_insert_iff.mp hin with h0 | hE
  · exact zero_notMem_T (h0 ▸ hT)
  · exact hE.2 hT

/-- A violation of test (II) gives a half graph (the converse in Theorem `thm:graphholes`). -/
theorem halfGraph_of_not_testII (h : ¬ TestII (Egr Γ)) : HalfGraph Γ := by
  classical
  obtain ⟨x, y, hx, hy, hxE, hyE, hxy⟩ := not_not.mp h
  have hT : ∀ i j, i ≤ j → x i + y j ∈ Tset Γ := by
    intro i j hij
    by_contra hn
    apply hxy i j hij
    by_cases h0 : x i + y j = 0
    · rw [h0]; exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨h0, hn⟩
  choose a b hab hab' using fun j => hT 0 j (Nat.zero_le j)
  obtain ⟨w, hw⟩ : ∃ w : V, w = x 0 + x 1 := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := by
    intro h0
    rw [hw] at h0
    have h1 := solve h0
    rw [add_zero] at h1
    exact absurd (hx h1.symm) (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c, w c ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hw0 (Finsupp.ext fun k => by rw [hcon k, Finsupp.zero_apply])
  -- for `j ≥ 1` one vertex of `t_{0j}` lies in the support of `w`
  have hone : ∀ j, 1 ≤ j → w (a j) ≠ 0 ∨ w (b j) ≠ 0 := by
    intro j hj
    by_contra hcon
    push_neg at hcon
    obtain ⟨a', b', -, h1⟩ := hT 1 j hj
    have hrel : x 1 + y j = e (a j) + e (b j) + w := by
      rw [← hab' j, hw,
        show x 0 + y j + (x 0 + x 1) = (x 0 + x 0) + (x 1 + y j) by abel, add_self_V, zero_add]
    rw [h1] at hrel
    have hne : a j ≠ b j := (hab j).ne
    have hca : c ≠ a j := fun h => hc (h ▸ hcon.1)
    have hcb : c ≠ b j := fun h => hc (h ▸ hcon.2)
    have v1 : (e a' + e b') (a j) ≠ 0 := by
      rw [hrel, Finsupp.add_apply, hcon.1, add_zero, pair_apply_left hne]; exact one_ne_zero
    have v2 : (e a' + e b') (b j) ≠ 0 := by
      rw [hrel, Finsupp.add_apply, hcon.2, add_zero, pair_apply_right hne]; exact one_ne_zero
    have v3 : (e a' + e b') c ≠ 0 := by
      rw [hrel, Finsupp.add_apply, pair_apply_off hca hcb, zero_add]; exact hc
    have g1 := pair_apply_ne v1
    have g2 := pair_apply_ne v2
    have g3 := pair_apply_ne v3
    omega
  -- only finitely many `j` have both vertices in the support of `w`
  have hfinboth : {j | a j ∈ w.support ∧ b j ∈ w.support}.Finite := by
    have hinj : Set.InjOn (fun j => (a j, b j)) {j | a j ∈ w.support ∧ b j ∈ w.support} := by
      intro j _ j' _ hjj
      simp only [Prod.mk.injEq] at hjj
      apply hy
      have h1 := hab' j
      have h2 := hab' j'
      rw [hjj.1, hjj.2, ← h2] at h1
      exact add_left_cancel h1
    refine Set.Finite.of_finite_image ?_ hinj
    refine (w.support.finite_toSet.prod w.support.finite_toSet).subset ?_
    rintro _ ⟨j, hj, rfl⟩
    exact Set.mk_mem_prod hj.1 hj.2
  -- normal form `x 0 + y j = e (q j) + e (r j)` with `q j` in the support of `w`
  have hqr : ∀ j, ∃ qq rr : ℕ, (1 ≤ j ∧ ¬ (a j ∈ w.support ∧ b j ∈ w.support)) →
      qq ∈ w.support ∧ x 0 + y j = e qq + e rr := by
    intro j
    by_cases hG : 1 ≤ j ∧ ¬ (a j ∈ w.support ∧ b j ∈ w.support)
    · rcases hone j hG.1 with h | h
      · exact ⟨a j, b j, fun _ => ⟨Finsupp.mem_support_iff.mpr h, hab' j⟩⟩
      · exact ⟨b j, a j, fun _ => ⟨Finsupp.mem_support_iff.mpr h, by rw [hab' j, add_comm]⟩⟩
    · exact ⟨0, 0, fun h => absurd h hG⟩
  choose q r hqr' using hqr
  have hJ0 : {j | 1 ≤ j ∧ ¬ (a j ∈ w.support ∧ b j ∈ w.support)}.Infinite := by
    refine ((Set.finite_lt_nat 1).infinite_compl.sdiff hfinboth).mono ?_
    intro j hj
    have h1 := hj.1
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq] at h1
    exact ⟨by omega, hj.2⟩
  -- pigeonhole on the finite support of `w`
  obtain ⟨p, hpJ⟩ : ∃ p, {j | (1 ≤ j ∧ ¬ (a j ∈ w.support ∧ b j ∈ w.support)) ∧
      q j = p}.Infinite := by
    by_contra hcon
    simp only [not_exists, Set.not_infinite] at hcon
    apply hJ0
    refine (w.support.finite_toSet.biUnion fun p _ => hcon p).subset ?_
    intro j hj
    exact Set.mem_biUnion (hqr' j hj).1 ⟨hj, rfl⟩
  have hJe : ∀ j ∈ {j | (1 ≤ j ∧ ¬ (a j ∈ w.support ∧ b j ∈ w.support)) ∧ q j = p},
      x 0 + y j = e p + e (r j) := by
    intro j hj
    rw [(hqr' j hj.1).2, hj.2]
  generalize {j | (1 ≤ j ∧ ¬ (a j ∈ w.support ∧ b j ∈ w.support)) ∧ q j = p} = J at hpJ hJe
  have hrinj : Set.InjOn r J := by
    intro j hj j' hj' hrr
    apply hy
    have h1 := hJe j hj
    have h2 := hJe j' hj'
    rw [hrr, ← h2] at h1
    exact add_left_cancel h1
  have hyJ : ∀ j ∈ J, y j = x 0 + (e p + e (r j)) := fun j hj => solve (hJe j hj)
  -- the left vertices
  have hu : ∀ i, ∃ uu, x i + x 0 + e p = e uu := by
    intro i
    obtain ⟨z, hz⟩ : ∃ z : V, z = x i + x 0 + e p := ⟨_, rfl⟩
    rw [← hz]
    have hfin : {j | j ∈ J ∧ (j < i ∨ r j ∈ z.support)}.Finite := by
      have h1 : {j | j ∈ J ∧ r j ∈ z.support}.Finite :=
        Set.Finite.of_finite_image
          (z.support.finite_toSet.subset (by rintro _ ⟨j, hj, rfl⟩; exact hj.2))
          (hrinj.mono fun j hj => hj.1)
      refine ((Set.finite_lt_nat i).union h1).subset ?_
      rintro j ⟨hj, h | h⟩
      · exact Or.inl h
      · exact Or.inr ⟨hj, h⟩
    obtain ⟨j, hjJ, hjn⟩ := (hpJ.sdiff hfin).nonempty
    have hij : i ≤ j := by
      by_contra h
      exact hjn ⟨hjJ, Or.inl (by omega)⟩
    have hrz : z (r j) = 0 := by
      by_contra h
      exact hjn ⟨hjJ, Or.inr (Finsupp.mem_support_iff.mpr h)⟩
    obtain ⟨c', d', -, hcd'⟩ := hT i j hij
    have hxy' : x i + y j = z + e (r j) := by rw [hyJ j hjJ, hz]; abel
    rw [hcd'] at hxy'
    have hzf : z = e c' + e d' + e (r j) := by rw [hxy', add_assoc, add_self_V, add_zero]
    have hv : (e c' + e d') (r j) ≠ 0 := by
      rw [hxy', Finsupp.add_apply, hrz, zero_add, e_apply, if_pos rfl]; exact one_ne_zero
    rcases pair_apply_ne hv with h | h
    · refine ⟨d', ?_⟩
      rw [hzf, ← h, add_comm (e (r j)) (e d'), add_assoc, add_self_V, add_zero]
    · refine ⟨c', ?_⟩
      rw [hzf, ← h, add_assoc, add_self_V, add_zero]
  choose u hu' using hu
  have huinj : Function.Injective u := by
    intro i i' h
    apply hx
    have h1 := hu' i
    have h2 := hu' i'
    rw [h, ← h2] at h1
    exact add_right_cancel (add_right_cancel h1)
  have hadj : ∀ i j, j ∈ J → i ≤ j → Γ.Adj (u i) (r j) := by
    intro i j hj hij
    apply adj_of_mem_T
    have h1 : x i + y j = e (u i) + e (r j) := by rw [← hu' i, hyJ j hj]; abel
    rw [← h1]
    exact hT i j hij
  have hJinf : (Set.ofPred (· ∈ J)).Infinite := hpJ
  refine ⟨u, fun k => r (Nat.nth (· ∈ J) k), huinj, ?_, ?_⟩
  · intro k k' h
    exact Nat.nth_injective hJinf
      (hrinj (Nat.nth_mem_of_infinite hJinf k) (Nat.nth_mem_of_infinite hJinf k') h)
  · intro i k hik
    exact hadj i _ (Nat.nth_mem_of_infinite hJinf k)
      (hik.trans (Nat.nth_strictMono hJinf).le_apply)

/-- Theorem `thm:graphholes`, test (II) part. -/
theorem not_testII_iff_halfGraph : ¬ TestII (Egr Γ) ↔ HalfGraph Γ :=
  ⟨halfGraph_of_not_testII, not_testII_of_halfGraph⟩

/-- A graph in which every vertex has finite degree has no infinite half graph. -/
theorem no_halfGraph_of_locallyFinite (h : ∀ a, (Γ.neighborSet a).Finite) : ¬ HalfGraph Γ := by
  rintro ⟨u, v, -, hv, huv⟩
  apply Set.infinite_range_of_injective hv
  exact (h (u 0)).subset (by rintro _ ⟨j, rfl⟩; exact huv 0 j (Nat.zero_le j))

/-- A star (every edge contains the centre `c`) has no infinite half graph. -/
theorem no_halfGraph_of_star (c : ℕ) (h : ∀ a b, Γ.Adj a b → a = c ∨ b = c) :
    ¬ HalfGraph Γ := by
  rintro ⟨u, v, hu, hv, huv⟩
  have key : ∀ i, u i ≠ c → ∀ j, i ≤ j → v j = c :=
    fun i hi j hij => (h _ _ (huv i j hij)).resolve_left hi
  by_cases h0 : u 0 = c
  · have h1 : u 1 ≠ c := fun h1 => absurd (hu (h0.trans h1.symm)) (by norm_num)
    exact absurd (hv ((key 1 h1 1 le_rfl).trans (key 1 h1 2 (by norm_num)).symm))
      (by norm_num)
  · exact absurd (hv ((key 0 h0 1 (by norm_num)).trans (key 0 h0 2 (by norm_num)).symm))
      (by norm_num)

end EightGraph
end PG
