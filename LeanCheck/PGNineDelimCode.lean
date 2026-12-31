import Mathlib

/-!
# PGnine, analytic test families: the delimiter code and the node code

`blk s = 0^{s_1} 1 0^{s_2} 1 ⋯ 0^{s_k} 1` codes a finite string of natural numbers
by a binary word.  It turns concatenation into concatenation (`blk_append`), the number
of ones is the length (`count_true_blk`), and it is injective (`blk_injective`), so a
binary path with infinitely many ones decodes to one infinite string.
The node code grows strictly along every branch (`code_lt`).
-/

namespace PG
namespace NineDelimCode

/-- The delimiter code of a finite string of natural numbers. -/
def blk (s : List ℕ) : List Bool := s.flatMap (fun n => List.replicate n false ++ [true])

theorem blk_nil : blk [] = [] := rfl

theorem blk_cons (n : ℕ) (s : List ℕ) :
    blk (n :: s) = List.replicate n false ++ true :: blk s := by
  simp [blk]

theorem blk_append (s t : List ℕ) : blk (s ++ t) = blk s ++ blk t := by
  simp [blk, List.flatMap_append]

theorem count_true_blk (s : List ℕ) : (blk s).count true = s.length := by
  induction s with
  | nil => rfl
  | cons n s ih =>
    rw [blk_cons, List.count_append, List.count_cons, ih, List.count_replicate]
    simp

theorem head_split (n m : ℕ) (X Y : List Bool)
    (h : List.replicate n false ++ true :: X = List.replicate m false ++ true :: Y) :
    n = m ∧ X = Y := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simpa using h
    | succ m => simp [List.replicate_succ] at h
  | succ n ih =>
    cases m with
    | zero => simp [List.replicate_succ] at h
    | succ m =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      have := ih m h
      exact ⟨by omega, this.2⟩

theorem blk_injective : Function.Injective blk := by
  intro s
  induction s with
  | nil =>
    intro t h
    cases t with
    | nil => rfl
    | cons m t => simp [blk_nil, blk_cons] at h
  | cons n s ih =>
    intro t h
    cases t with
    | nil => simp [blk_nil, blk_cons] at h
    | cons m t =>
      rw [blk_cons, blk_cons] at h
      obtain ⟨h1, h2⟩ := head_split n m _ _ h
      rw [h1, ih h2]

/-- The node code `e(v·c) = e(v) p^(c+1)` is strictly larger than `e(v)`. -/
theorem code_lt (E p c : ℕ) (hE : 0 < E) (hp : 2 ≤ p) : E < E * p ^ (c + 1) := by
  have : 1 < p ^ (c + 1) := Nat.one_lt_pow (Nat.succ_ne_zero c) (by omega)
  calc E = E * 1 := (mul_one E).symm
    _ < E * p ^ (c + 1) := Nat.mul_lt_mul_of_pos_left this hE

end NineDelimCode
end PG
