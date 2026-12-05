import Mathlib
import LeanCheck.PVGFourCountable

/-!
# Local quasi-convexity and reflexivity for countably many coefficients (Lean check)

`s n > 0` is a monotone sequence with `s n / s (n+1) → 0`, and `α : ℕ → ℝ` enumerates a countable
additive subgroup `A ≠ 0` of `ℝ`. Characters are written as maps `ℝ → ℝ/ℤ` with the product topology.

* `C s α m`: the compact sets `e([-m,m]) + m (D_{α 0} K_S + … + D_{α (m-1)} K_S)`;
* `Coh s α`: the union `G_A` of these sets, with the topology coherent with them;
* `Rnu s α`: the line with the topology `ν_A`, given at `0` by the sets `V s α k`.

Statements:

* `continuous_iff_mem`: the continuous characters of `Rnu` are exactly the elements of `G_A`;
* `quasi_convex`: `G_A` is locally quasi-convex;
* `isEmbedding_Coh`: the topology of `G_A` is the compact-open topology of the characters of `Rnu`;
* `character_Coh`: the continuous characters of `G_A` are exactly the evaluations at real numbers;
* `isEmbedding_Rnu`: `ν_A` is the compact-open topology of the characters of `G_A`.

The first, third, fourth and fifth statements together say that `G_A` and `Rnu` are the character
groups of each other, with the canonical maps; so both are reflexive.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires mathematical review.
-/

namespace PVGFour
namespace Duality

open Filter Topology Set
open PVGFour.Reflexive

variable (s α : ℕ → ℝ)

/-! ## The compact sets -/

/-- `e t`: the character `y ↦ t y`. -/
def E (t : ℝ) : ℝ → T := fun y => ((t * y : ℝ) : T)

def Sset : Set ℝ := insert 0 (range s ∪ range (fun n => -s n))

/-- The closure of `e(S)` among all maps. -/
def KS : Set (ℝ → T) := closure (E '' Sset s)

def comb (m : ℕ) (p : ℝ × (ℕ → ℕ → ℝ → T)) : ℝ → T :=
  fun y => E p.1 y + ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range m, p.2 j i (α i * y)

def dom (m : ℕ) : Set (ℝ × (ℕ → ℕ → ℝ → T)) :=
  Icc (-(m : ℝ)) m ×ˢ univ.pi (fun _ => univ.pi (fun _ => KS s))

def C (m : ℕ) : Set (ℝ → T) := comb α m '' dom s m

lemma E_zero : E 0 = 0 := by
  funext y
  simp [E]

lemma E_add (t u : ℝ) : E (t + u) = E t + E u := by
  funext y
  simp only [E, Pi.add_apply]
  rw [← AddCircle.coe_add, add_mul]

lemma E_neg (t : ℝ) : E (-t) = -E t := by
  funext y
  simp only [E, Pi.neg_apply]
  rw [← AddCircle.coe_neg, neg_mul]

lemma zero_mem_Sset : (0 : ℝ) ∈ Sset s := mem_insert _ _

lemma neg_mem_Sset {x : ℝ} (h : x ∈ Sset s) : -x ∈ Sset s := by
  rcases h with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · rw [neg_zero]; exact zero_mem_Sset s
  · exact Or.inr (Or.inr ⟨n, rfl⟩)
  · exact Or.inr (Or.inl ⟨n, (neg_neg _).symm⟩)

lemma zero_mem_KS : (0 : ℝ → T) ∈ KS s :=
  subset_closure ⟨0, zero_mem_Sset s, E_zero⟩

lemma neg_mem_KS {h : ℝ → T} (hh : h ∈ KS s) : -h ∈ KS s := by
  refine map_mem_closure (f := fun g : ℝ → T => -g) continuous_neg hh ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨-x, neg_mem_Sset s hx, E_neg x⟩

lemma add_of_mem_KS {h : ℝ → T} (hh : h ∈ KS s) : ∀ x y, h (x + y) = h x + h y := by
  have hcl : IsClosed {g : ℝ → T | ∀ x y, g (x + y) = g x + g y} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (continuous_apply _) ((continuous_apply x).add (continuous_apply y))
  refine closure_minimal ?_ hcl hh
  rintro _ ⟨t, -, rfl⟩ x y
  simp only [E]
  rw [← AddCircle.coe_add, mul_add]

lemma norm_le_of_mem_KS {h : ℝ → T} (hh : h ∈ KS s) (x δ : ℝ) (hδ : 0 ≤ δ)
    (hx : ∀ n, ‖((x * s n : ℝ) : T)‖ ≤ δ) : ‖h x‖ ≤ δ := by
  have hcl : IsClosed {g : ℝ → T | ‖g x‖ ≤ δ} :=
    isClosed_le (continuous_apply x).norm continuous_const
  refine closure_minimal ?_ hcl hh
  rintro _ ⟨t, ht, rfl⟩
  show ‖((t * x : ℝ) : T)‖ ≤ δ
  rcases ht with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩
  · simpa using hδ
  · rw [mul_comm]
    exact hx n
  · have h1 : ((-s n * x : ℝ) : T) = -((x * s n : ℝ) : T) := by
      rw [← AddCircle.coe_neg]
      congr 1
      ring
    rw [h1, norm_neg]
    exact hx n

lemma isCompact_KS : IsCompact (KS s) := isClosed_closure.isCompact

lemma continuous_comb (m : ℕ) : Continuous (comb α m) := by
  refine continuous_pi fun y => ?_
  have h1 : Continuous fun p : ℝ × (ℕ → ℕ → ℝ → T) => ((p.1 * y : ℝ) : T) :=
    (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_fst.mul continuous_const)
  refine h1.add (continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => ?_)
  exact (continuous_apply (α i * y)).comp
    ((continuous_apply i).comp ((continuous_apply j).comp continuous_snd))

lemma isCompact_dom (m : ℕ) : IsCompact (dom s m) :=
  isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_KS s)

lemma isCompact_C (m : ℕ) : IsCompact (C s α m) :=
  (isCompact_dom s m).image (continuous_comb α m)

lemma mem_dom {m : ℕ} {t : ℝ} {k : ℕ → ℕ → ℝ → T} (ht : |t| ≤ m) (hk : ∀ j i, k j i ∈ KS s) :
    (t, k) ∈ dom s m :=
  ⟨abs_le.1 ht, fun j _ i _ => hk j i⟩

lemma of_mem_dom {m : ℕ} {p : ℝ × (ℕ → ℕ → ℝ → T)} (h : p ∈ dom s m) :
    |p.1| ≤ m ∧ ∀ j i, p.2 j i ∈ KS s :=
  ⟨abs_le.2 h.1, fun j i => h.2 j (mem_univ _) i (mem_univ _)⟩

lemma add_mem_C {m n : ℕ} {f g : ℝ → T} (hf : f ∈ C s α m) (hg : g ∈ C s α n) :
    f + g ∈ C s α (m + n) := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  obtain ⟨hp1, hp2⟩ := of_mem_dom s hp
  obtain ⟨hq1, hq2⟩ := of_mem_dom s hq
  let k : ℕ → ℕ → ℝ → T := fun j i =>
    if j < m then (if i < m then p.2 j i else 0) else (if i < n then q.2 (j - m) i else 0)
  refine ⟨(p.1 + q.1, k), mem_dom s ?_ fun j i => ?_, ?_⟩
  · push_cast
    exact (abs_add_le _ _).trans (add_le_add hp1 hq1)
  · simp only [k]
    split_ifs
    · exact hp2 _ _
    · exact zero_mem_KS s
    · exact hq2 _ _
    · exact zero_mem_KS s
  · funext y
    have h1 : ∀ j ∈ Finset.range m,
        ∑ i ∈ Finset.range (m + n), k j i (α i * y)
          = ∑ i ∈ Finset.range m, p.2 j i (α i * y) := by
      intro j hj
      rw [Finset.mem_range] at hj
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (Nat.le_add_right m n))
        (fun i hi => ?_) fun i hi => ?_
      · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
        simp only [k]
        rw [if_pos hj, if_neg hi.2]
        rfl
      · rw [Finset.mem_range] at hi
        simp only [k]
        rw [if_pos hj, if_pos hi]
    have h2 : ∀ j ∈ Finset.range n,
        ∑ i ∈ Finset.range (m + n), k (m + j) i (α i * y)
          = ∑ i ∈ Finset.range n, q.2 j i (α i * y) := by
      intro j _
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (Nat.le_add_left n m))
        (fun i hi => ?_) fun i hi => ?_
      · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hi
        simp only [k]
        rw [if_neg (by omega), if_neg hi.2]
        rfl
      · rw [Finset.mem_range] at hi
        simp only [k]
        rw [if_neg (by omega), if_pos hi, Nat.add_sub_cancel_left]
    simp only [comb, Pi.add_apply]
    rw [Finset.sum_range_add, Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, E_add,
      Pi.add_apply]
    abel

lemma E_mem_C {m : ℕ} {t : ℝ} (ht : |t| ≤ m) : E t ∈ C s α m := by
  refine ⟨(t, fun _ _ => 0), mem_dom s ht fun _ _ => zero_mem_KS s, ?_⟩
  funext y
  simp [comb]

lemma zero_mem_C (m : ℕ) : (0 : ℝ → T) ∈ C s α m := by
  have := E_mem_C s α (m := m) (t := 0) (by simp)
  rwa [E_zero] at this

lemma C_mono {m n : ℕ} (h : m ≤ n) : C s α m ⊆ C s α n := by
  intro f hf
  have := add_mem_C s α hf (zero_mem_C s α (n - m))
  rwa [add_zero, Nat.add_sub_cancel' h] at this

lemma neg_mem_C {m : ℕ} {f : ℝ → T} (hf : f ∈ C s α m) : -f ∈ C s α m := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨hp1, hp2⟩ := of_mem_dom s hp
  refine ⟨(-p.1, fun j i => -p.2 j i), mem_dom s (by rwa [abs_neg])
    fun j i => neg_mem_KS s (hp2 j i), ?_⟩
  funext y
  simp only [comb, Pi.neg_apply, E_neg, Finset.sum_neg_distrib, neg_add]

lemma additive_of_mem_C {m : ℕ} {f : ℝ → T} (hf : f ∈ C s α m) :
    ∀ x y, f (x + y) = f x + f y := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨-, hp2⟩ := of_mem_dom s hp
  intro x y
  have h1 : ∀ j i, p.2 j i (α i * (x + y)) = p.2 j i (α i * x) + p.2 j i (α i * y) :=
    fun j i => by rw [mul_add, add_of_mem_KS s (hp2 j i)]
  have h2 : E p.1 (x + y) = E p.1 x + E p.1 y := by
    simp only [E]
    rw [← AddCircle.coe_add, mul_add]
  simp only [comb, h1, h2, Finset.sum_add_distrib]
  abel

lemma term_mem_C (i : ℕ) {h : ℝ → T} (hh : h ∈ KS s) :
    (fun y => h (α i * y)) ∈ C s α (i + 1) := by
  let k : ℕ → ℕ → ℝ → T := fun j i' => if j = 0 ∧ i' = i then h else 0
  refine ⟨(0, k), mem_dom s (by rw [abs_zero]; positivity) fun j i' => ?_, ?_⟩
  · simp only [k]
    split_ifs
    · exact hh
    · exact zero_mem_KS s
  · funext y
    have h1 : ∑ j ∈ Finset.range (i + 1), ∑ i' ∈ Finset.range (i + 1), k j i' (α i' * y)
        = h (α i * y) := by
      rw [Finset.sum_eq_single 0, Finset.sum_eq_single i]
      · simp [k]
      · intro b _ hb
        simp [k, hb]
      · intro hi
        exact absurd (Finset.mem_range.2 (Nat.lt_succ_self i)) hi
      · intro b _ hb
        exact Finset.sum_eq_zero fun i' _ => by simp [k, hb]
      · intro h0
        exact absurd (Finset.mem_range.2 (Nat.succ_pos i)) h0
    simp only [comb, h1, E_zero, Pi.zero_apply, zero_add]

lemma sum_mem_C {ι : Type*} (F : Finset ι) (f : ι → ℝ → T) (n : ι → ℕ)
    (h : ∀ x ∈ F, f x ∈ C s α (n x)) : ∑ x ∈ F, f x ∈ C s α (∑ x ∈ F, n x) := by
  classical
  induction F using Finset.induction with
  | empty => simpa using zero_mem_C s α 0
  | insert a F ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact add_mem_C s α (h a (Finset.mem_insert_self _ _))
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

lemma zsmul_mem_C {m : ℕ} {f : ℝ → T} (hf : f ∈ C s α m) (z : ℤ) :
    z • f ∈ C s α (z.natAbs * m) := by
  have hn : ∀ k : ℕ, k • f ∈ C s α (k * m) := by
    intro k
    induction k with
    | zero => simpa using zero_mem_C s α 0
    | succ k ih =>
      rw [succ_nsmul, Nat.succ_mul]
      exact add_mem_C s α ih hf
  rcases Int.natAbs_eq z with h | h
  · have : z • f = z.natAbs • f := by
      conv_lhs => rw [h]
      exact natCast_zsmul f z.natAbs
    rw [this]
    exact hn _
  · have : z • f = -(z.natAbs • f) := by
      conv_lhs => rw [h]
      rw [neg_zsmul, natCast_zsmul]
    rw [this]
    exact neg_mem_C s α (hn _)

/-! ## The group `G_A` -/

def Gsub : AddSubgroup (ℝ → T) where
  carrier := ⋃ m, C s α m
  zero_mem' := mem_iUnion.2 ⟨0, zero_mem_C s α 0⟩
  add_mem' := by
    intro a b ha hb
    obtain ⟨m, hm⟩ := mem_iUnion.1 ha
    obtain ⟨n, hn⟩ := mem_iUnion.1 hb
    exact mem_iUnion.2 ⟨m + n, add_mem_C s α hm hn⟩
  neg_mem' := by
    intro a ha
    obtain ⟨m, hm⟩ := mem_iUnion.1 ha
    exact mem_iUnion.2 ⟨m, neg_mem_C s α hm⟩

lemma mem_Gsub {f : ℝ → T} : f ∈ Gsub s α ↔ ∃ m, f ∈ C s α m := mem_iUnion

/-- `G_A` as a type of its own; its topology is the coherent one. -/
def Coh : Type := Gsub s α

instance : AddCommGroup (Coh s α) := inferInstanceAs (AddCommGroup (Gsub s α))

variable {s α}

def Coh.val (g : Coh s α) : ℝ → T := Subtype.val (p := fun f => f ∈ Gsub s α) g

def Coh.mk (f : ℝ → T) (h : f ∈ Gsub s α) : Coh s α := (⟨f, h⟩ : Gsub s α)

variable (s α)

def incl (m : ℕ) : C s α m → Coh s α := fun f => Coh.mk f.1 ((mem_Gsub s α).2 ⟨m, f.2⟩)

instance : TopologicalSpace (Coh s α) :=
  ⨆ m, TopologicalSpace.coinduced (incl s α m) inferInstance

variable {s α}

lemma isOpen_Coh {U : Set (Coh s α)} : IsOpen U ↔ ∀ m, IsOpen (incl s α m ⁻¹' U) := by
  rw [isOpen_iSup_iff]
  exact forall_congr' fun _ => isOpen_coinduced

lemma isClosed_Coh {F : Set (Coh s α)} : IsClosed F ↔ ∀ m, IsClosed (incl s α m ⁻¹' F) := by
  rw [← isOpen_compl_iff, isOpen_Coh]
  exact forall_congr' fun m => by rw [preimage_compl, isOpen_compl_iff]

lemma continuous_Coh {X : Type*} [TopologicalSpace X] {f : Coh s α → X} :
    Continuous f ↔ ∀ m, Continuous (f ∘ incl s α m) := by
  rw [continuous_iSup_dom]
  exact forall_congr' fun _ => continuous_coinduced_dom

lemma continuous_incl (m : ℕ) : Continuous (incl s α m) :=
  (continuous_Coh.1 continuous_id) m

lemma continuous_eval (y : ℝ) : Continuous fun g : Coh s α => g.val y :=
  continuous_Coh.2 fun _ => (continuous_apply y).comp continuous_subtype_val

lemma val_add (g h : Coh s α) : (g + h).val = g.val + h.val := rfl

lemma val_sub (g h : Coh s α) : (g - h).val = g.val - h.val := rfl

lemma val_zero : (0 : Coh s α).val = 0 := rfl

lemma val_injective : Function.Injective (Coh.val (s := s) (α := α)) := fun _ _ h => Subtype.ext h

lemma exists_mem_C (g : Coh s α) : ∃ m, g.val ∈ C s α m :=
  (mem_Gsub s α).1 (Subtype.property (p := fun f => f ∈ Gsub s α) g)

lemma additive_Coh (g : Coh s α) : ∀ x y, g.val (x + y) = g.val x + g.val y := by
  obtain ⟨m, hm⟩ := exists_mem_C g
  exact additive_of_mem_C s α hm

lemma continuous_add_const (g0 : Coh s α) : Continuous fun g : Coh s α => g + g0 := by
  obtain ⟨n, hn⟩ := exists_mem_C g0
  refine continuous_Coh.2 fun m => ?_
  have h1 : ∀ f : C s α m, f.1 + g0.val ∈ C s α (m + n) := fun f => add_mem_C s α f.2 hn
  have h2 : (fun g : Coh s α => g + g0) ∘ incl s α m
      = incl s α (m + n) ∘ fun f => ⟨f.1 + g0.val, h1 f⟩ := by
    funext f
    exact val_injective rfl
  rw [h2]
  refine (continuous_incl _).comp (Continuous.subtype_mk ?_ _)
  exact continuous_subtype_val.add continuous_const

/-! ## The topology `ν_A` on the line -/

variable (s α)

def V (k : ℕ) : Set ℝ :=
  {y | |y| ≤ 1 / ((k : ℝ) + 1) ∧ ∀ i ≤ k, ∀ n, ‖((α i * y * s n : ℝ) : T)‖ ≤ 1 / ((k : ℝ) + 1)}

lemma V_anti : Antitone (V s α) := by
  intro a b hab y hy
  have h : (1 : ℝ) / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)
  exact ⟨hy.1.trans h, fun i hi n => (hy.2 i (hi.trans hab) n).trans h⟩

lemma zero_mem_V (k : ℕ) : (0 : ℝ) ∈ V s α k := by
  have h : (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) := by positivity
  exact ⟨by simpa using h, fun i _ n => by simpa using h⟩

lemma neg_mem_V {k : ℕ} {y : ℝ} (hy : y ∈ V s α k) : -y ∈ V s α k := by
  refine ⟨by rw [abs_neg]; exact hy.1, fun i hi n => ?_⟩
  have h1 : ((α i * -y * s n : ℝ) : T) = -((α i * y * s n : ℝ) : T) := by
    rw [← AddCircle.coe_neg]
    congr 1
    ring
  rw [h1, norm_neg]
  exact hy.2 i hi n

lemma add_mem_V {k : ℕ} {x y : ℝ} (hx : x ∈ V s α (2 * k + 1)) (hy : y ∈ V s α (2 * k + 1)) :
    x + y ∈ V s α k := by
  have h : (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) + 1 / (((2 * k + 1 : ℕ) : ℝ) + 1)
      = 1 / ((k : ℝ) + 1) := by
    push_cast
    field_simp
    ring
  refine ⟨(abs_add_le _ _).trans (h ▸ add_le_add hx.1 hy.1), fun i hi n => ?_⟩
  have h1 : ((α i * (x + y) * s n : ℝ) : T)
      = ((α i * x * s n : ℝ) : T) + ((α i * y * s n : ℝ) : T) := by
    rw [← AddCircle.coe_add]
    congr 1
    ring
  rw [h1]
  refine (norm_add_le _ _).trans (h ▸ add_le_add ?_ ?_)
  · exact hx.2 i (by omega) n
  · exact hy.2 i (by omega) n

/-- The line, to carry the topology `ν_A`. -/
def Rnu (_s _α : ℕ → ℝ) : Type := ℝ

instance : AddCommGroup (Rnu s α) := inferInstanceAs (AddCommGroup ℝ)

def basisNu : AddGroupFilterBasis (Rnu s α) :=
  addGroupFilterBasisOfComm (range fun k => (V s α k : Set (Rnu s α))) (range_nonempty _)
    (by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨_, ⟨max a b, rfl⟩, subset_inter (V_anti s α (le_max_left _ _))
        (V_anti s α (le_max_right _ _))⟩)
    (by
      rintro _ ⟨a, rfl⟩
      exact zero_mem_V s α a)
    (by
      rintro _ ⟨a, rfl⟩
      refine ⟨_, ⟨2 * a + 1, rfl⟩, ?_⟩
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact add_mem_V s α hx hy)
    (by
      rintro _ ⟨a, rfl⟩
      exact ⟨_, ⟨a, rfl⟩, fun x hx => neg_mem_V s α hx⟩)

instance : TopologicalSpace (Rnu s α) := (basisNu s α).topology

instance : IsTopologicalAddGroup (Rnu s α) := (basisNu s α).isTopologicalAddGroup

lemma nhds_zero_nu : (𝓝 (0 : Rnu s α)).HasBasis (fun _ : ℕ => True)
    (fun k => (V s α k : Set (Rnu s α))) := by
  refine (basisNu s α).nhds_zero_hasBasis.to_hasBasis ?_ fun k _ => ⟨_, ⟨k, rfl⟩, subset_rfl⟩
  rintro _ ⟨k, rfl⟩
  exact ⟨k, trivial, subset_rfl⟩

def Rnu.val {s α : ℕ → ℝ} (y : Rnu s α) : ℝ := y

def Rnu.mk {s α : ℕ → ℝ} (y : ℝ) : Rnu s α := y

lemma nhds_nu (y0 : Rnu s α) (k : ℕ) : {y : Rnu s α | y.val - y0.val ∈ V s α k} ∈ 𝓝 y0 := by
  have h1 : Tendsto (fun y : Rnu s α => y - y0) (𝓝 y0) (𝓝 0) := by
    have h2 : Continuous (fun y : Rnu s α => y - y0) := continuous_id.sub continuous_const
    have h3 := h2.tendsto y0
    rwa [sub_self] at h3
  exact h1 ((nhds_zero_nu s α).mem_of_mem (i := k) trivial)

/-! ## Equicontinuity of the compact sets -/

variable {s α}

lemma C_small (m N : ℕ) : ∃ k : ℕ, ∀ f ∈ C s α m, ∀ y ∈ V s α k, ‖f y‖ ≤ 1 / ((N : ℝ) + 1) := by
  refine ⟨(m + m * m) * (N + 1) + m, fun f hf y hy => ?_⟩
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨hp1, hp2⟩ := of_mem_dom s hp
  obtain ⟨k, hk⟩ : ∃ k : ℕ, k = (m + m * m) * (N + 1) + m := ⟨_, rfl⟩
  rw [← hk] at hy
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = 1 / ((k : ℝ) + 1) := ⟨_, rfl⟩
  have hδ0 : 0 ≤ δ := by rw [hδ]; positivity
  have h1 : ‖E p.1 y‖ ≤ (m : ℝ) * δ := by
    refine (norm_coe_le _).trans ?_
    rw [abs_mul, hδ]
    exact mul_le_mul hp1 hy.1 (abs_nonneg _) (Nat.cast_nonneg _)
  have h2 : ‖∑ j ∈ Finset.range m, ∑ i ∈ Finset.range m, p.2 j i (α i * y)‖
      ≤ (m : ℝ) * ((m : ℝ) * δ) := by
    refine (norm_sum_le _ _).trans ?_
    have h3 : ∀ j ∈ Finset.range m, ‖∑ i ∈ Finset.range m, p.2 j i (α i * y)‖ ≤ (m : ℝ) * δ := by
      intro j _
      refine (norm_sum_le _ _).trans ?_
      have h4 : ∀ i ∈ Finset.range m, ‖p.2 j i (α i * y)‖ ≤ δ := by
        intro i hi
        rw [Finset.mem_range] at hi
        refine norm_le_of_mem_KS s (hp2 j i) _ δ hδ0 fun n => ?_
        rw [hδ]
        exact hy.2 i (by omega) n
      refine (Finset.sum_le_sum h4).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine (Finset.sum_le_sum h3).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have h5 : (m : ℝ) * δ + (m : ℝ) * ((m : ℝ) * δ) = ((m : ℝ) + m * m) * δ := by ring
  rw [h5, hδ, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h6 : (m + m * m) * (N + 1) ≤ k + 1 := by omega
  exact_mod_cast h6

lemma C_subset_Q (m : ℕ) : ∃ k, C s α m ⊆ Q (V s α) k := by
  obtain ⟨k, hk⟩ := C_small (s := s) (α := α) m 3
  refine ⟨k, fun f hf => ⟨additive_of_mem_C s α hf, fun y hy => ?_⟩⟩
  refine (hk f hf y hy).trans ?_
  norm_num

/-- An element of `G_A` is a continuous character of `ν_A`. -/
lemma continuous_nu (g : Coh s α) : Continuous fun y : Rnu s α => g.val y.val := by
  obtain ⟨m, hm⟩ := exists_mem_C g
  let φ : Rnu s α →+ T := AddMonoidHom.mk' (fun y => g.val y.val)
    (fun a b => additive_Coh g a.val b.val)
  show Continuous φ
  refine continuous_of_continuousAt_zero φ ?_
  rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
  intro e he
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt he
  obtain ⟨k, hk⟩ := C_small (s := s) (α := α) m N
  filter_upwards [(nhds_zero_nu s α).mem_of_mem (i := k) trivial] with y hy
  rw [dist_zero_right]
  exact lt_of_le_of_lt (hk _ hm _ hy) hN

/-! ## The characters of `ν_A` -/

variable (A : AddSubgroup ℝ)

/-- Every `Q k` lies in one of the compact sets. -/
theorem Q_subset_C (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0))
    (hα : range α = (A : Set ℝ)) (hA : A ≠ ⊥) (k : ℕ) : ∃ m, Q (V s α) k ⊆ C s α m := by
  classical
  obtain ⟨⟨a0, ha0⟩, ha0ne'⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.1 hA
  have ha0ne : a0 ≠ 0 := fun h => ha0ne' (Subtype.ext h)
  obtain ⟨i0, hi0⟩ : a0 ∈ range α := by rw [hα]; exact ha0
  suffices h : ∀ k, i0 ≤ k → ∃ m, Q (V s α) k ⊆ C s α m by
    obtain ⟨m, hm⟩ := h (max k i0) (le_max_right _ _)
    refine ⟨m, fun g hg => hm ⟨hg.1, fun y hy => hg.2 y (V_anti s α (le_max_left _ _) hy)⟩⟩
  intro k hk
  obtain ⟨M, hM⟩ : ∃ M : Submodule ℤ ℝ, M = Submodule.span ℤ (α '' Iic k) := ⟨_, rfl⟩
  have hfin : Module.Finite ℤ M := by
    rw [hM]
    exact Module.Finite.span_of_finite ℤ ((finite_Iic k).image α)
  have hmemM : ∀ i ≤ k, α i ∈ M := fun i hi => by
    rw [hM]
    exact Submodule.subset_span ⟨i, hi, rfl⟩
  have hMA : ∀ x ∈ M, x ∈ A := by
    intro x hx
    rw [hM] at hx
    have : Submodule.span ℤ (α '' Iic k) ≤ A.toIntSubmodule := by
      rw [Submodule.span_le]
      rintro _ ⟨i, -, rfl⟩
      show α i ∈ A
      rw [← SetLike.mem_coe, ← hα]
      exact mem_range_self i
    exact this hx
  have : Module.Free ℤ M := by infer_instance
  have hrank : 0 < Module.finrank ℤ M := by
    refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨α i0, hmemM i0 hk⟩, fun h => ?_⟩
    apply ha0ne
    rw [← hi0]
    exact congrArg Subtype.val h
  obtain ⟨d, hd⟩ : ∃ d, Module.finrank ℤ M = d + 1 := ⟨Module.finrank ℤ M - 1, by omega⟩
  let bs : Module.Basis (Fin (d + 1)) ℤ M := (Module.finBasis ℤ M).reindex (finCongr hd)
  let b : Fin (d + 1) → ℝ := fun j => (bs j : ℝ)
  have hbZ : LinearIndependent ℤ b := by
    have := bs.linearIndependent.map' M.subtype (Submodule.ker_subtype M)
    exact this
  have hbQ : LinearIndependent ℚ b := (LinearIndependent.iff_fractionRing ℤ ℚ).1 hbZ
  have hbidx : ∀ j, ∃ i, α i = b j := by
    intro j
    have : b j ∈ range α := by
      rw [hα]
      exact hMA _ (bs j).2
    exact this
  choose idx hidx using hbidx
  let w : ℕ → Fin (d + 1) → ℤ := fun i j =>
    if h : α i ∈ M then bs.repr ⟨α i, h⟩ j else 0
  have hw : ∀ i ≤ k, α i = ∑ j, (w i j : ℝ) * b j := by
    intro i hi
    have h1 := congrArg Subtype.val (bs.sum_repr ⟨α i, hmemM i hi⟩)
    rw [AddSubmonoidClass.coe_finsetSum] at h1
    refine h1.symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    simp only [w, dif_pos (hmemM i hi), b]
    rw [Submodule.coe_smul_of_tower, zsmul_eq_mul]
  obtain ⟨Wt, hWt⟩ : ∃ x : ℝ, x = 1 + ∑ i ∈ Finset.range (k + 1), ∑ j, |(w i j : ℝ)| := ⟨_, rfl⟩
  have hWt1 : 1 ≤ Wt := by
    have : (0 : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), ∑ j, |(w i j : ℝ)| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  obtain ⟨η, hη⟩ : ∃ x : ℝ, x = 1 / (2 * ((k : ℝ) + 1) * Wt) := ⟨_, rfl⟩
  have hηpos : 0 < η := by
    rw [hη]
    have : 0 < Wt := by linarith
    positivity
  have h2η : 2 * η * Wt = 1 / ((k : ℝ) + 1) := by
    rw [hη]
    have : Wt ≠ 0 := by linarith
    field_simp
  have h2ηk : 2 * η ≤ 1 / ((k : ℝ) + 1) := by
    rw [← h2η]
    exact le_mul_of_one_le_right (by linarith) hWt1
  have hηhalf : η ≤ 1 / 2 := by
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hk1]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      linarith
    linarith
  obtain ⟨Mb, hMb⟩ := PVGFour.Countable.characters b hbQ s hpos hmono hq η hηpos hηhalf
  obtain ⟨Mn, hMn⟩ := exists_nat_ge Mb
  refine ⟨Mn + ∑ i, Mn * (idx i + 1), fun g hg => ?_⟩
  have hnorm : ∀ y : ℝ, (∀ i n, ‖((b i * y * s n : ℝ) : T)‖ ≤ η) →
      ∀ i ≤ k, ∀ n, ‖((α i * y * s n : ℝ) : T)‖ ≤ Wt * η := by
    intro y hyb i hi n
    have h1 : ((α i * y * s n : ℝ) : T) = ∑ j, w i j • ((b j * y * s n : ℝ) : T) := by
      let φ : ℝ →+ T := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
      have h0 : α i * y * s n = ∑ j, (w i j) • (b j * y * s n) := by
        rw [hw i hi, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [zsmul_eq_mul]
        ring
      change φ (α i * y * s n) = ∑ j, w i j • φ (b j * y * s n)
      rw [h0, map_sum]
      exact Finset.sum_congr rfl fun j _ => map_zsmul φ _ _
    rw [h1]
    refine (norm_sum_le _ _).trans ?_
    have h2 : ∀ j ∈ (Finset.univ : Finset (Fin (d + 1))),
        ‖w i j • ((b j * y * s n : ℝ) : T)‖ ≤ |(w i j : ℝ)| * η := by
      intro j _
      refine (norm_zsmul_le _ _).trans ?_
      rw [Int.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hyb j n) (abs_nonneg _)
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ hηpos.le
    have h3 : ∑ j, |(w i j : ℝ)| ≤ ∑ i ∈ Finset.range (k + 1), ∑ j, |(w i j : ℝ)| :=
      Finset.single_le_sum (f := fun i => ∑ j, |(w i j : ℝ)|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
    linarith
  let g' : ℝ →+ T := AddMonoidHom.mk' g hg.1
  have hsmall : ∀ y : ℝ, |y| ≤ η → (∀ i n, ‖((b i * y * s n : ℝ) : T)‖ ≤ η) → ‖g' y‖ ≤ 1 / 8 := by
    intro y hy hyb
    have hWη : 0 ≤ Wt * η := mul_nonneg (by linarith) hηpos.le
    have h2 : Wt * η + Wt * η = 1 / ((k : ℝ) + 1) := by
      rw [← h2η]
      ring
    have hy1 : y ∈ V s α k := by
      refine ⟨by linarith, fun i hi n => ?_⟩
      have := hnorm y hyb i hi n
      linarith
    have hy2 : y + y ∈ V s α k := by
      refine ⟨(abs_add_le _ _).trans (by linarith), fun i hi n => ?_⟩
      have h3 : ((α i * (y + y) * s n : ℝ) : T)
          = ((α i * y * s n : ℝ) : T) + ((α i * y * s n : ℝ) : T) := by
        rw [← AddCircle.coe_add]
        congr 1
        ring
      rw [h3, ← h2]
      exact (norm_add_le _ _).trans (add_le_add (hnorm y hyb i hi n) (hnorm y hyb i hi n))
    have h4 := norm_le_of_multiples (g y) 2 (by norm_num) (fun j hj1 hj2 => by
      rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
      · rw [one_smul]
        exact hg.2 y hy1
      · rw [two_nsmul, ← hg.1]
        exact hg.2 _ hy2)
    refine h4.trans ?_
    norm_num
  obtain ⟨t, J, Wf, σ, ht, hσ, hrep⟩ := hMb g' hsmall
  have hKS : ∀ W : Ultrafilter ℕ,
      (fun x => limUnder (W : Filter ℕ) (fun n => ((x * s n : ℝ) : T))) ∈ KS s := by
    intro W
    have h1 : Tendsto (fun n => E (s n)) (W : Filter ℕ)
        (𝓝 (fun x => limUnder (W : Filter ℕ) (fun n => ((x * s n : ℝ) : T)))) := by
      refine tendsto_pi_nhds.2 fun x => ?_
      obtain ⟨z, -, hz⟩ := (isCompact_univ (X := T)).ultrafilter_le_nhds
        (W.map fun n => ((x * s n : ℝ) : T)) (by simp)
      have h2 : Tendsto (fun n => ((x * s n : ℝ) : T)) (W : Filter ℕ) (𝓝 z) := hz
      have h3 : (fun n => E (s n) x) = fun n => ((x * s n : ℝ) : T) := by
        funext n
        simp only [E]
        rw [mul_comm]
      rw [h3, h2.limUnder_eq]
      exact h2
    exact mem_closure_of_tendsto h1
      (Eventually.of_forall fun n => ⟨s n, Or.inr (Or.inl ⟨n, rfl⟩), rfl⟩)
  let term : (i : Fin (d + 1)) → Fin (J i) → ℝ → T := fun i j y =>
    limUnder (Wf i j : Filter ℕ) (fun n => ((α (idx i) * y * s n : ℝ) : T))
  have hterm : ∀ i j, term i j ∈ C s α (idx i + 1) := fun i j =>
    term_mem_C s α (idx i) (hKS (Wf i j))
  have hgeq : g = E t + ∑ i, ∑ j, σ i j • term i j := by
    funext y
    have h1 := hrep y
    have h2 : g' y = g y := rfl
    rw [h2] at h1
    rw [h1, Pi.add_apply, Finset.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, term, hidx]
  have hMbn : Mb ≤ (Mn : ℝ) := hMn
  have hσn : ∀ i, ∑ j, (σ i j).natAbs ≤ Mn := by
    intro i
    have h1 : ∑ j, |(σ i j : ℝ)| ≤ (Mn : ℝ) := by
      refine le_trans ?_ (hσ.trans hMbn)
      exact Finset.single_le_sum (f := fun i => ∑ j, |(σ i j : ℝ)|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : ((∑ j, (σ i j).natAbs : ℕ) : ℝ) = ∑ j, |(σ i j : ℝ)| := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Nat.cast_natAbs, Int.cast_abs]
    exact_mod_cast h2 ▸ h1
  have hmem : g ∈ C s α (Mn + ∑ i, ∑ j, (σ i j).natAbs * (idx i + 1)) := by
    rw [hgeq]
    refine add_mem_C s α (E_mem_C s α (ht.trans hMbn)) ?_
    refine sum_mem_C s α Finset.univ _ _ fun i _ => ?_
    exact sum_mem_C s α Finset.univ _ _ fun j _ => zsmul_mem_C s α (hterm i j) (σ i j)
  refine C_mono s α (Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ?_) _) hmem
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ (hσn i)

/-- The continuous characters of `ν_A` are exactly the elements of `G_A`. -/
theorem continuous_iff_mem (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0))
    (hα : range α = (A : Set ℝ)) (hA : A ≠ ⊥) (g : ℝ → T) :
    ((∀ x y, g (x + y) = g x + g y) ∧ Continuous fun y : Rnu s α => g y.val)
      ↔ g ∈ Gsub s α := by
  constructor
  · rintro ⟨hadd, hcont⟩
    have h0 : g 0 = 0 := by
      have := hadd 0 0
      rw [add_zero] at this
      exact left_eq_add.1 this
    have h1 : ∀ᶠ y : Rnu s α in 𝓝 0, ‖g y.val‖ < 1 / 4 := by
      have h2 := (hcont.tendsto (0 : Rnu s α))
      have h3 : g (Rnu.val (0 : Rnu s α)) = 0 := h0
      rw [h3] at h2
      have h4 := Metric.tendsto_nhds.1 h2 (1 / 4) (by norm_num)
      simpa [dist_zero_right] using h4
    obtain ⟨k, -, hk⟩ := (nhds_zero_nu s α).mem_iff.1 h1
    obtain ⟨m, hm⟩ := Q_subset_C A hpos hmono hq hα hA k
    exact (mem_Gsub s α).2 ⟨m, hm ⟨hadd, fun y hy => le_of_lt (hk hy)⟩⟩
  · intro hg
    exact ⟨additive_Coh (Coh.mk g hg), continuous_nu (Coh.mk g hg)⟩

/-! ## Local quasi-convexity of `G_A` -/

/-- Every neighbourhood of `0` in `G_A` contains the polar of a compact subset of `(ℝ, ν_A)`, and the
open polar of that set is open. -/
theorem quasi_convex (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0))
    (hα : range α = (A : Set ℝ)) (hA : A ≠ ⊥)
    (O : Set (Coh s α)) (hO : IsOpen O) (h0 : (0 : Coh s α) ∈ O) :
    ∃ Y : Set (Rnu s α), IsCompact Y ∧
      (∀ g : Coh s α, (∀ y ∈ Y, ‖g.val y.val‖ ≤ 1 / 4) → g ∈ O) ∧
      IsOpen {g : Coh s α | ∀ y ∈ Y, ‖g.val y.val‖ < 1 / 4} := by
  classical
  have hQ := Q_subset_C A hpos hmono hq hα hA
  have hW : ∀ k, ∃ O' : Set (ℝ → T), IsOpen O' ∧
      (Coh.val '' O) ∩ Q (V s α) k = O' ∩ Q (V s α) k := by
    intro k
    obtain ⟨m, hm⟩ := hQ k
    obtain ⟨O', hO', hpre⟩ := isOpen_induced_iff.1 (isOpen_Coh.1 hO m)
    refine ⟨O', hO', ?_⟩
    ext f
    refine and_congr_left fun hf => ?_
    have h1 : incl s α m ⟨f, hm hf⟩ ∈ O ↔ f ∈ O' := by
      have := Set.ext_iff.1 hpre ⟨f, hm hf⟩
      exact this.symm
    rw [← h1]
    constructor
    · rintro ⟨g, hg, hgf⟩
      have : g = incl s α m ⟨f, hm hf⟩ := val_injective hgf
      rwa [this] at hg
    · intro h
      exact ⟨_, h, rfl⟩
  obtain ⟨Z, hZ, hZg⟩ := polar_sequence (V s α) (V_anti s α) (Coh.val '' O) ⟨0, h0, rfl⟩ hW
  let Y : Set (Rnu s α) := {y | y.val = 0 ∨ ∃ j, y.val ∈ Z j}
  have hfar : ∀ k, ∀ y ∈ Y, y.val ∈ V s α k ∨ y.val ∈ (Finset.range (k + 1)).biUnion Z := by
    rintro k y (hy | ⟨j, hj⟩)
    · exact Or.inl (hy ▸ zero_mem_V s α k)
    · rcases le_or_gt j k with h | h
      · exact Or.inr (Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 (by omega), hj⟩)
      · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        exact Or.inl (V_anti s α (by omega : k ≤ j') (hZ j' hj))
  have hYc : IsCompact Y := by
    refine isCompact_of_finite_subcover fun {ι} U hU hcov => ?_
    obtain ⟨i0, hi0⟩ := mem_iUnion.1 (hcov (show (0 : Rnu s α) ∈ Y from Or.inl rfl))
    obtain ⟨k, -, hk⟩ := (nhds_zero_nu s α).mem_iff.1 ((hU i0).mem_nhds hi0)
    let F : Finset ℝ := ((Finset.range (k + 1)).biUnion Z).filter
      (fun z => (Rnu.mk z : Rnu s α) ∈ Y)
    have hF : ∀ z ∈ F, ∃ i, (Rnu.mk z : Rnu s α) ∈ U i := fun z hz =>
      mem_iUnion.1 (hcov (Finset.mem_filter.1 hz).2)
    choose f hf using hF
    refine ⟨insert i0 (F.attach.image fun z => f z.1 z.2), fun y hy => ?_⟩
    rcases hfar k y hy with h | h
    · exact mem_iUnion₂.2 ⟨i0, Finset.mem_insert_self _ _, hk h⟩
    · have hyF : y.val ∈ F := Finset.mem_filter.2 ⟨h, hy⟩
      refine mem_iUnion₂.2 ⟨f y.val hyF, Finset.mem_insert_of_mem ?_, hf y.val hyF⟩
      exact Finset.mem_image.2 ⟨⟨y.val, hyF⟩, Finset.mem_attach _ _, rfl⟩
  refine ⟨Y, hYc, fun g hg => ?_, ?_⟩
  · have hgG : g.val ∈ Gsub s α := (mem_Gsub s α).2 (exists_mem_C g)
    obtain ⟨hadd, hcont⟩ := (continuous_iff_mem A hpos hmono hq hα hA g.val).2 hgG
    have h0g : g.val 0 = 0 := by
      have := hadd 0 0
      rw [add_zero] at this
      exact left_eq_add.1 this
    have h1 : ∀ᶠ y : Rnu s α in 𝓝 0, ‖g.val y.val‖ < 1 / 4 := by
      have h2 := (hcont.tendsto (0 : Rnu s α))
      have h3 : g.val (Rnu.val (0 : Rnu s α)) = 0 := h0g
      rw [h3] at h2
      have h4 := Metric.tendsto_nhds.1 h2 (1 / 4) (by norm_num)
      simpa [dist_zero_right] using h4
    obtain ⟨k, -, hk⟩ := (nhds_zero_nu s α).mem_iff.1 h1
    have hgQ : g.val ∈ Q (V s α) k := ⟨hadd, fun y hy => le_of_lt (hk hy)⟩
    obtain ⟨g1, hg1, he⟩ := hZg k g.val hgQ fun j y hy =>
      hg (Rnu.mk y) (Or.inr ⟨j, hy⟩)
    rwa [val_injective he] at hg1
  · refine isOpen_Coh.2 fun m => ?_
    obtain ⟨k, hk⟩ := C_small (s := s) (α := α) m 7
    let F : Finset ℝ := ((Finset.range (k + 1)).biUnion Z).filter
      (fun z => (Rnu.mk z : Rnu s α) ∈ Y)
    have h1 : incl s α m ⁻¹' {g : Coh s α | ∀ y ∈ Y, ‖g.val y.val‖ < 1 / 4}
        = ⋂ z ∈ F, {f : C s α m | ‖f.1 z‖ < 1 / 4} := by
      ext f
      simp only [mem_preimage, mem_setOf_eq, mem_iInter]
      constructor
      · intro h z hz
        exact h (Rnu.mk z) (Finset.mem_filter.1 hz).2
      · intro h y hy
        rcases hfar k y hy with hV | hZk
        · refine lt_of_le_of_lt (hk f.1 f.2 y.val hV) ?_
          norm_num
        · exact h y.val (Finset.mem_filter.2 ⟨hZk, hy⟩)
    rw [h1]
    exact isOpen_biInter_finset fun z _ =>
      isOpen_lt ((continuous_apply z).comp continuous_subtype_val).norm continuous_const

/-! ## The topology of `G_A` is the compact-open topology -/

def toNu (g : Coh s α) : C(Rnu s α, T) := ⟨fun y => g.val y.val, continuous_nu g⟩

theorem isEmbedding_Coh (hpos : ∀ n, 0 < s n) (hmono : Monotone s)
    (hq : Tendsto (fun n => s n / s (n + 1)) atTop (𝓝 0))
    (hα : range α = (A : Set ℝ)) (hA : A ≠ ⊥) :
    IsEmbedding (toNu (s := s) (α := α)) := by
  have hcont : Continuous (toNu (s := s) (α := α)) := by
    refine ContinuousMap.continuous_compactOpen.2 fun K hK U hU => ?_
    refine isOpen_Coh.2 fun m => isOpen_iff_mem_nhds.2 fun f0 hf0 => ?_
    have h0 : MapsTo (fun y : Rnu s α => f0.1 y.val) K U := hf0
    have hcf : Continuous fun y : Rnu s α => f0.1 y.val := continuous_nu (incl s α m f0)
    obtain ⟨δ, hδ, hth⟩ := (hK.image hcf).exists_thickening_subset_open hU h0.image_subset
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hδ)
    obtain ⟨k, hk⟩ := C_small (s := s) (α := α) (m + m) N
    obtain ⟨F, hFK, hF⟩ := hK.elim_nhds_subcover
      (fun y => {z : Rnu s α | z.val - y.val ∈ V s α k}) (fun y _ => nhds_nu s α y k)
    have hnb : (⋂ y ∈ F, {f : C s α m | dist (f.1 y.val) (f0.1 y.val) < δ / 2}) ∈ 𝓝 f0 := by
      refine (isOpen_biInter_finset fun y _ => ?_).mem_nhds (mem_iInter₂.2 fun y _ => ?_)
      · exact isOpen_lt (((continuous_apply y.val).comp continuous_subtype_val).dist
          continuous_const) continuous_const
      · show dist (f0.1 y.val) (f0.1 y.val) < δ / 2
        rw [dist_self]
        exact half_pos hδ
    refine Filter.mem_of_superset hnb fun f hf z hz => ?_
    obtain ⟨y, hyF, hzy⟩ := mem_iUnion₂.1 (hF hz)
    have h1 : dist (f.1 y.val) (f0.1 y.val) < δ / 2 := mem_iInter₂.1 hf y hyF
    have h2 : ‖(f.1 + -f0.1) (z.val - y.val)‖ ≤ 1 / ((N : ℝ) + 1) :=
      hk _ (add_mem_C s α f.2 (neg_mem_C s α f0.2)) _ hzy
    have hsplit : ∀ f' : C s α m, f'.1 z.val = f'.1 y.val + f'.1 (z.val - y.val) := by
      intro f'
      rw [← additive_of_mem_C s α f'.2, add_sub_cancel]
    refine hth (Metric.mem_thickening_iff.2 ⟨f0.1 z.val, mem_image_of_mem _ hz, ?_⟩)
    show dist (f.1 z.val) (f0.1 z.val) < δ
    rw [dist_eq_norm] at h1 ⊢
    have h3 : f.1 z.val - f0.1 z.val
        = (f.1 y.val - f0.1 y.val) + (f.1 + -f0.1) (z.val - y.val) := by
      rw [hsplit f, hsplit f0, Pi.add_apply, Pi.neg_apply]
      abel
    rw [h3]
    refine lt_of_le_of_lt (norm_add_le _ _) ?_
    linarith
  refine ⟨isInducing_iff_nhds.2 fun g0 => le_antisymm (hcont.tendsto g0).le_comap ?_, ?_⟩
  · intro S hS
    obtain ⟨O, hOS, hO, hg0⟩ := mem_nhds_iff.1 hS
    have hO' : IsOpen ((fun g : Coh s α => g + g0) ⁻¹' O) := hO.preimage (continuous_add_const g0)
    have h0 : (0 : Coh s α) ∈ (fun g : Coh s α => g + g0) ⁻¹' O := by
      show 0 + g0 ∈ O
      rwa [zero_add]
    obtain ⟨Y, hY, hpol, -⟩ := quasi_convex A hpos hmono hq hα hA _ hO' h0
    have hWo : IsOpen ((fun F : C(Rnu s α, T) => F - toNu g0) ⁻¹'
        {F | MapsTo F Y (Metric.ball (0 : T) (1 / 4))}) :=
      (ContinuousMap.isOpen_setOf_mapsTo hY Metric.isOpen_ball).preimage
        (continuous_id.sub continuous_const)
    have hWg : toNu g0 ∈ (fun F : C(Rnu s α, T) => F - toNu g0) ⁻¹'
        {F | MapsTo F Y (Metric.ball (0 : T) (1 / 4))} := by
      intro y _
      simp
    refine mem_comap.2 ⟨_, hWo.mem_nhds hWg, fun g hg => hOS ?_⟩
    have h1 : g - g0 ∈ (fun g : Coh s α => g + g0) ⁻¹' O := by
      refine hpol _ fun y hy => ?_
      have h2 := hg hy
      rw [Metric.mem_ball, dist_zero_right] at h2
      exact le_of_lt h2
    have h3 : g - g0 + g0 ∈ O := h1
    rwa [sub_add_cancel] at h3
  · intro g h hgh
    refine val_injective (funext fun y => ?_)
    exact congrArg (fun F : C(Rnu s α, T) => F (Rnu.mk y)) hgh

/-! ## The characters of `G_A` -/

lemma compact_mem_C {K : Set (Coh s α)} (hK : IsCompact K) :
    ∃ m, ∀ g ∈ K, g.val ∈ C s α m := by
  classical
  by_contra hcon
  push Not at hcon
  choose x hxK hxC using hcon
  have hclosed : ∀ F ⊆ range x, IsClosed F := by
    intro F hF
    refine isClosed_Coh.2 fun m => ?_
    have hfin : (incl s α m ⁻¹' F).Finite := by
      have h1 : incl s α m ⁻¹' F ⊆ incl s α m ⁻¹' (x '' Iio m) := by
        intro f hf
        obtain ⟨n, hn⟩ := hF hf
        refine ⟨n, ?_, hn⟩
        show n < m
        by_contra hnm
        apply hxC n
        rw [hn]
        exact C_mono s α (not_lt.1 hnm) f.2
      refine (((finite_Iio m).image x).preimage ?_).subset h1
      intro a _ b _ hab
      exact Subtype.ext (congrArg Coh.val hab)
    exact hfin.isClosed
  have hD : IsCompact (range x) :=
    hK.of_isClosed_subset (hclosed _ subset_rfl) (range_subset_iff.2 hxK)
  have : CompactSpace (range x) := isCompact_iff_compactSpace.1 hD
  have : DiscreteTopology (range x) := by
    refine discreteTopology_iff_forall_isClosed.2 fun F => ?_
    have h1 : IsClosed (Subtype.val '' F) := hclosed _ (by
      rintro _ ⟨a, -, rfl⟩
      exact a.2)
    have h2 := h1.preimage (continuous_subtype_val (p := fun g => g ∈ range x))
    rwa [preimage_image_eq _ Subtype.val_injective] at h2
  have hfin : (range x).Finite := by
    have : Finite (range x) := finite_of_compact_of_discrete
    exact Set.toFinite _
  have hidx : ∀ g : Coh s α, ∃ m, g.val ∈ C s α m := exists_mem_C
  choose mg hmg using hidx
  obtain ⟨M, hM⟩ := (hfin.image mg).bddAbove
  exact hxC M (C_mono s α (hM (mem_image_of_mem _ (mem_range_self M))) (hmg (x M)))

/-- The continuous characters of `G_A` are exactly the evaluations at real numbers. -/
theorem character_Coh (χ : Coh s α →+ T) (hχ : Continuous χ) :
    ∃! μ : ℝ, ∀ g : Coh s α, χ g = g.val μ := by
  have hEG : ∀ x : ℝ, E x ∈ Gsub s α := by
    intro x
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact (mem_Gsub s α).2 ⟨n, E_mem_C s α hn⟩
  let e : ℝ → Coh s α := fun x => Coh.mk (E x) (hEG x)
  have headd : ∀ x y, e (x + y) = e x + e y := fun x y => val_injective (E_add x y)
  let ψ : ℝ →+ T := AddMonoidHom.mk' (fun x => χ (e x)) (fun x y => by rw [headd, map_add])
  have hψc : ContinuousAt ψ 0 := by
    have h1 : ∀ x : Icc (-1 : ℝ) 1, E x.1 ∈ C s α 1 := fun x =>
      E_mem_C s α (by rw [Nat.cast_one]; exact abs_le.2 x.2)
    have h2 : Continuous fun x : Icc (-1 : ℝ) 1 => χ (incl s α 1 ⟨E x.1, h1 x⟩) := by
      refine hχ.comp ((continuous_incl 1).comp (Continuous.subtype_mk ?_ _))
      refine continuous_pi fun y => ?_
      exact (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_subtype_val.mul continuous_const)
    have h3 : ContinuousOn ψ (Icc (-1 : ℝ) 1) := by
      rw [continuousOn_iff_continuous_restrict]
      exact h2
    exact h3.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ > 0, ∀ y : ℝ, |y| ≤ δ → ‖ψ y‖ ≤ 1 / 4 := by
    have h1 := Metric.continuousAt_iff.1 hψc (1 / 4) (by norm_num)
    obtain ⟨δ, hδ, h2⟩ := h1
    refine ⟨δ / 2, half_pos hδ, fun y hy => ?_⟩
    have h3 := h2 (x := y) (by rw [Real.dist_0_eq_abs]; linarith)
    rw [map_zero, dist_zero_right] at h3
    exact le_of_lt h3
  obtain ⟨μ, -, hμ⟩ := PVGFour.Countable.small_character ψ δ hδ hsmall
  have hreal : ∀ x, χ (e x) = E x μ := by
    intro x
    show ψ x = ((x * μ : ℝ) : T)
    rw [hμ, mul_comm]
  have hall : ∀ g : Coh s α, χ g = g.val μ := by
    intro g
    obtain ⟨m, hm⟩ := exists_mem_C g
    let F1 : dom s m → T := fun p =>
      χ (incl s α m ⟨comb α m p.1, mem_image_of_mem _ p.2⟩)
    let F2 : dom s m → T := fun p => comb α m p.1 μ
    have hF1 : Continuous F1 :=
      hχ.comp ((continuous_incl m).comp
        (Continuous.subtype_mk ((continuous_comb α m).comp continuous_subtype_val) _))
    have hF2 : Continuous F2 :=
      (continuous_apply μ).comp ((continuous_comb α m).comp continuous_subtype_val)
    let D0 : Set (ℝ × (ℕ → ℕ → ℝ → T)) :=
      Icc (-(m : ℝ)) m ×ˢ univ.pi (fun _ => univ.pi (fun _ => E '' Sset s))
    have hD0 : D0 ⊆ dom s m :=
      prod_mono subset_rfl (pi_mono fun _ _ => pi_mono fun _ _ => subset_closure)
    have hdense : Dense {p : dom s m | p.1 ∈ D0} := by
      rw [Subtype.dense_iff]
      intro p hp
      have h1 : Subtype.val '' {p : dom s m | p.1 ∈ D0} = D0 := by
        ext q
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ha
        · intro hq
          exact ⟨⟨q, hD0 hq⟩, hq, rfl⟩
      rw [h1]
      have h2 : closure D0 = dom s m := by
        simp only [D0, dom, KS, closure_prod_eq, closure_pi_set, isClosed_Icc.closure_eq]
      rw [h2]
      exact hp
    have heq : EqOn F1 F2 {p : dom s m | p.1 ∈ D0} := by
      intro p hp
      have h1 : ∀ j i, ∃ x : ℝ, E x = p.1.2 j i := by
        intro j i
        obtain ⟨x, -, hx⟩ := hp.2 j (mem_univ _) i (mem_univ _)
        exact ⟨x, hx⟩
      choose x hx using h1
      obtain ⟨z, hz⟩ : ∃ z : ℝ,
          z = p.1.1 + ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range m, α i * x j i := ⟨_, rfl⟩
      have hcomb : comb α m p.1 = E z := by
        funext y
        let φ : ℝ →+ T := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
        have h2 : z * y = p.1.1 * y
            + ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range m, x j i * (α i * y) := by
          rw [hz, add_mul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
        show E p.1.1 y + ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range m, p.1.2 j i (α i * y)
          = φ (z * y)
        rw [h2, map_add, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hx j i]
        rfl
      have h3 : incl s α m ⟨comb α m p.1, mem_image_of_mem _ p.2⟩ = e z := val_injective hcomb
      show χ (incl s α m ⟨comb α m p.1, mem_image_of_mem _ p.2⟩) = comb α m p.1 μ
      rw [h3, hreal, hcomb]
    have hF := Continuous.ext_on hdense hF1 hF2 heq
    obtain ⟨p, hp, hpg⟩ := hm
    have h4 := congrFun hF ⟨p, hp⟩
    have h5 : incl s α m ⟨comb α m p, mem_image_of_mem _ hp⟩ = g := val_injective hpg
    simp only [F1, F2] at h4
    rw [h5, hpg] at h4
    exact h4
  refine ⟨μ, hall, fun ν hν => ?_⟩
  by_contra hne
  have hsub : ν - μ ≠ 0 := sub_ne_zero.2 hne
  have h1 : ∀ x : ℝ, ((x * (ν - μ) : ℝ) : T) = 0 := by
    intro x
    have h2 : E x ν = E x μ := (hν (e x)).symm.trans (hall (e x))
    simp only [E] at h2
    rw [mul_sub, AddCircle.coe_sub, h2, sub_self]
  have h3 := h1 ((1 / 2) / (ν - μ))
  rw [div_mul_cancel₀ _ hsub] at h3
  have h4 := eq_zero_of_coe h3 (by norm_num [abs_of_pos])
  norm_num at h4

/-! ## `ν_A` is the compact-open topology of the characters of `G_A` -/

def toCoh (y : Rnu s α) : C(Coh s α, T) := ⟨fun g => g.val y.val, continuous_eval y.val⟩

theorem isEmbedding_Rnu : IsEmbedding (toCoh (s := s) (α := α)) := by
  have hcont : Continuous (toCoh (s := s) (α := α)) := by
    refine ContinuousMap.continuous_compactOpen.2 fun K hK U hU => ?_
    refine isOpen_iff_mem_nhds.2 fun y0 hy0 => ?_
    have h0 : MapsTo (fun g : Coh s α => g.val y0.val) K U := hy0
    obtain ⟨δ, hδ, hth⟩ := (hK.image (continuous_eval y0.val)).exists_thickening_subset_open hU
      h0.image_subset
    obtain ⟨m, hm⟩ := compact_mem_C hK
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    obtain ⟨k, hk⟩ := C_small (s := s) (α := α) m N
    refine Filter.mem_of_superset (nhds_nu s α y0 k) fun y hy g hg => ?_
    refine hth (Metric.mem_thickening_iff.2 ⟨g.val y0.val, mem_image_of_mem _ hg, ?_⟩)
    show dist (g.val y.val) (g.val y0.val) < δ
    have h1 : g.val y.val = g.val y0.val + g.val (y.val - y0.val) := by
      rw [← additive_Coh, add_sub_cancel]
    rw [dist_eq_norm, h1, add_sub_cancel_left]
    exact lt_of_le_of_lt (hk _ (hm g hg) _ hy) hN
  refine ⟨isInducing_iff_nhds.2 fun y0 => le_antisymm (hcont.tendsto y0).le_comap ?_, ?_⟩
  · intro S hS
    have h1 : (fun x : Rnu s α => y0 + x) ⁻¹' S ∈ 𝓝 (0 : Rnu s α) := by
      rw [← map_add_left_nhds_zero y0] at hS
      exact hS
    obtain ⟨k, -, hk⟩ := (nhds_zero_nu s α).mem_iff.1 h1
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 1 / ((k : ℝ) + 3) := ⟨_, rfl⟩
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hρ0 : 0 < ρ := by rw [hρ]; positivity
    have hρk : ρ ≤ 1 / ((k : ℝ) + 1) := by
      rw [hρ]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hρhalf : ρ ≤ 1 / 2 := by
      rw [hρ]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hKc : IsCompact (range (incl s α (k + 2))) := by
      have : CompactSpace (C s α (k + 2)) :=
        isCompact_iff_compactSpace.1 (isCompact_C s α (k + 2))
      exact isCompact_range (continuous_incl (k + 2))
    have hWo : IsOpen ((fun F : C(Coh s α, T) => F - toCoh y0) ⁻¹'
        {F | MapsTo F (range (incl s α (k + 2))) (Metric.ball (0 : T) ρ)}) :=
      (ContinuousMap.isOpen_setOf_mapsTo hKc Metric.isOpen_ball).preimage
        (continuous_id.sub continuous_const)
    have hWy : toCoh y0 ∈ (fun F : C(Coh s α, T) => F - toCoh y0) ⁻¹'
        {F | MapsTo F (range (incl s α (k + 2))) (Metric.ball (0 : T) ρ)} := by
      intro g _
      simpa using hρ0
    refine mem_comap.2 ⟨_, hWo.mem_nhds hWy, fun y hy => ?_⟩
    obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = y.val - y0.val := ⟨_, rfl⟩
    have hsmall : ∀ f ∈ C s α (k + 2), ‖f ν‖ < ρ := by
      intro f hf
      have h2 := hy (mem_range_self (f := incl s α (k + 2)) ⟨f, hf⟩)
      rw [Metric.mem_ball, dist_zero_right] at h2
      have h3 : f y.val = f y0.val + f ν := by
        rw [← additive_of_mem_C s α hf, hν, add_sub_cancel]
      have h4 : f y.val - f y0.val = f ν := by rw [h3, add_sub_cancel_left]
      rw [← h4]
      exact h2
    have hV : ν ∈ V s α k := by
      refine ⟨?_, fun i hi n => ?_⟩
      · by_contra hlt
        rw [not_le] at hlt
        have hνpos : 0 < |ν| := lt_trans (by positivity) hlt
        have hν0 : ν ≠ 0 := abs_pos.1 hνpos
        have ht : |ρ / ν| ≤ ((k + 2 : ℕ) : ℝ) := by
          rw [abs_div, abs_of_pos hρ0, div_le_iff₀ hνpos]
          have h2 : 1 < |ν| * ((k : ℝ) + 1) := by
            rwa [div_lt_iff₀ (by positivity)] at hlt
          have h3 : ρ ≤ 1 := hρhalf.trans (by norm_num)
          have h4 : |ν| * ((k : ℝ) + 1) ≤ ((k + 2 : ℕ) : ℝ) * |ν| := by
            push_cast
            nlinarith
          linarith
        have h5 := hsmall _ (E_mem_C s α ht)
        have h6 : E (ρ / ν) ν = (ρ : T) := by
          simp only [E]
          rw [div_mul_cancel₀ _ hν0]
        rw [h6, norm_rep (by rw [abs_of_pos hρ0]; exact hρhalf), abs_of_pos hρ0] at h5
        exact lt_irrefl _ h5
      · have hmem : (fun z => E (s n) (α i * z)) ∈ C s α (k + 2) :=
          C_mono s α (by omega) (term_mem_C s α i
            (subset_closure ⟨s n, Or.inr (Or.inl ⟨n, rfl⟩), rfl⟩))
        have h2 := hsmall _ hmem
        have h3 : E (s n) (α i * ν) = ((α i * ν * s n : ℝ) : T) := by
          simp only [E]
          rw [mul_comm]
        rw [h3] at h2
        exact (le_of_lt h2).trans hρk
    have h7 : ν ∈ (fun x : Rnu s α => y0 + x) ⁻¹' S := hk hV
    have h8 : (y0 + Rnu.mk ν : Rnu s α) = y := by
      show y0.val + ν = y.val
      rw [hν, add_sub_cancel]
    have h9 : (y0 + Rnu.mk ν : Rnu s α) ∈ S := h7
    rwa [h8] at h9
  · intro y y' h
    show y.val = y'.val
    by_contra hne
    have hsub : y.val - y'.val ≠ 0 := sub_ne_zero.2 hne
    have hEG : ∀ x : ℝ, E x ∈ Gsub s α := by
      intro x
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      exact (mem_Gsub s α).2 ⟨n, E_mem_C s α hn⟩
    have h1 : ∀ x : ℝ, ((x * (y.val - y'.val) : ℝ) : T) = 0 := by
      intro x
      have h2 : E x y.val = E x y'.val :=
        congrArg (fun F : C(Coh s α, T) => F (Coh.mk (E x) (hEG x))) h
      simp only [E] at h2
      rw [mul_sub, AddCircle.coe_sub, h2, sub_self]
    have h3 := h1 ((1 / 2) / (y.val - y'.val))
    rw [div_mul_cancel₀ _ hsub] at h3
    have h4 := eq_zero_of_coe h3 (by norm_num [abs_of_pos])
    norm_num at h4

end Duality
end PVGFour
