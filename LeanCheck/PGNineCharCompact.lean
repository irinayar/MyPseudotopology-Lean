import Mathlib

/-!
# PGnine, Remark `rem:weightedmetric`(9),(10): separated restrictions

For nonnegative weights `w` and finite sets `X`, `Y`, if the symmetric difference
contains a coordinate of weight at least `a`, then `d(X,Y) = ∑_{X ∆ Y} w ≥ a`
(`sep_of_mem`).  So points of a compact set with different traces on `{w ≥ a}` are
`a`-separated, and a compact set has only finitely many such traces.
-/

namespace PG
namespace NineCharCompact

theorem sep_of_mem (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (X Y : Finset ℕ) (a : ℝ) (n : ℕ)
    (hn : n ∈ symmDiff X Y) (ha : a ≤ w n) : a ≤ ∑ i ∈ symmDiff X Y, w i :=
  ha.trans (Finset.single_le_sum (fun i _ => hw i) hn)

/-- Different traces on a set `D` give a coordinate of `D` in the symmetric difference. -/
theorem trace_ne (X Y D : Finset ℕ) (h : X ∩ D ≠ Y ∩ D) : ∃ n ∈ D, n ∈ symmDiff X Y := by
  by_contra hc
  simp only [not_exists, not_and] at hc
  apply h
  ext n
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨hx, hd⟩
    by_contra hy
    exact hc n hd (Finset.mem_symmDiff.2 (Or.inl ⟨hx, fun h' => hy ⟨h', hd⟩⟩))
  · rintro ⟨hy, hd⟩
    by_contra hx
    exact hc n hd (Finset.mem_symmDiff.2 (Or.inr ⟨hy, fun h' => hx ⟨h', hd⟩⟩))

theorem sep_of_trace (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (X Y D : Finset ℕ) (a : ℝ)
    (hD : ∀ n ∈ D, a ≤ w n) (h : X ∩ D ≠ Y ∩ D) : a ≤ ∑ i ∈ symmDiff X Y, w i := by
  obtain ⟨n, hnD, hn⟩ := trace_ne X Y D h
  exact sep_of_mem w hw X Y a n hn (hD n hnD)

end NineCharCompact
end PG
