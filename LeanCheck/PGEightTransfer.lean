import LeanCheck.PGEightHoles

/-!
# PGeight, Theorem `thm:transferII`: test (II) and translation-finite holes

Let `G` be an abelian group, `E ⊆ G`, `A = E ∪ {0}`, `H ≤ G`, `D = E ∩ H` and
`B = H \ A`. Call `B` translation-finite in `H` if there are no injective sequences `u i`,
`v j` in `H` with `u i + v j ∈ B` for all `i ≤ j` (Definition `def:translationfinite`).

`testII_iff_transFinite` (Theorem `thm:transferII`): if `E \ H` is finite, finitely many
translates of `D` cover `H`, and every `c ∈ H` has infinitely many representations
`c = d + e` with `d, e ∈ D`, then test (II) holds for `E` iff `B` is translation-finite in `H`.
The article's diagonal stabilization is replaced here by a nonprincipal ultrafilter on `ℕ`
(`Filter.hyperfilter ℕ`), which gives the same eventual constancy at once.

`evenOdd_testII_iff` (Corollary `cor:transferII`, part (1)): for `E ∪ {0} = 2ℤ ∪ T` with
`T` an infinite set of odd integers, test (II) holds iff the holes are translation-finite in
`ℤ`. Parts (2) and (3) of the corollary use Theorems `thm:selectivevicinity` and
`thm:vicinitysubgroup`, which are not formalized here.
-/

set_option autoImplicit false

namespace PG
namespace EightTransfer

open PG.EightHoles Filter

/-- Choosing pairwise distinct points `f j ∈ S j` from infinite sets. -/
theorem exists_injective_mem {α : Type*} (S : ℕ → Set α) (h : ∀ j, (S j).Infinite) :
    ∃ f : ℕ → α, Function.Injective f ∧ ∀ j, f j ∈ S j := by
  classical
  have hex : ∀ (k : ℕ) (s : Finset α), ∃ a ∈ S k, a ∉ s :=
    fun k s => (h k).exists_notMem_finset s
  choose pick hpick hpick' using hex
  let g : ℕ → Finset α := fun n => Nat.rec ∅ (fun k s => insert (pick k s) s) n
  let f : ℕ → α := fun k => pick k (g k)
  have hg : ∀ k j, j < k → f j ∈ g k := by
    intro k
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      intro j hj
      show f j ∈ insert (pick k (g k)) (g k)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | h
      · exact Finset.mem_insert_of_mem (ih j h)
      · subst h; exact Finset.mem_insert_self _ _
  refine ⟨f, ?_, fun j => hpick j (g j)⟩
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h1 := hg b a h
    rw [hab] at h1
    exact hpick' b (g b) h1
  · have h1 := hg a b h
    rw [← hab] at h1
    exact hpick' a (g a) h1

/-- A member of the hyperfilter on `ℕ` is infinite. -/
theorem infinite_of_mem_hyper {s : Set ℕ} (hs : s ∈ hyperfilter ℕ) : s.Infinite :=
  fun hf => notMem_hyperfilter_of_finite hf hs

/-- An infinite set of naturals has an element `≥ m`. -/
theorem exists_ge_of_infinite {U : Set ℕ} (hU : U.Infinite) (m : ℕ) : ∃ n ∈ U, m ≤ n := by
  obtain ⟨n, hn, hn'⟩ := hU.exists_notMem_finset (Finset.range m)
  exact ⟨n, hn, by simpa using hn'⟩

variable {G : Type*} [AddCommGroup G]

/-- `B` is translation-finite in `H` (Definition `def:translationfinite`). -/
def TransFinite (H : AddSubgroup G) (B : Set G) : Prop :=
  ¬ ∃ u v : ℕ → G, Function.Injective u ∧ Function.Injective v ∧
    (∀ i, u i ∈ H) ∧ (∀ j, v j ∈ H) ∧ ∀ i j, i ≤ j → u i + v j ∈ B

/-- The holes of `E` inside `H`: `B = H \ (E ∪ {0})`. -/
def Bset (E : Set G) (H : AddSubgroup G) : Set G := (H : Set G) \ insert (0 : G) E

/-- Easy direction of Theorem `thm:transferII` (uses only that `E \ H` is finite). -/
theorem testII_of_transFinite {E : Set G} {H : AddSubgroup G} (ha : (E \ (H : Set G)).Finite)
    (h : TransFinite H (Bset E H)) : TestII E := by
  rintro ⟨x, y, hx, hy, hxE, hyE, hxy⟩
  have hfx : {i | x i ∉ H}.Finite :=
    (ha.preimage (fun a _ b _ hab => hx hab)).subset (fun i hi => ⟨hxE i, hi⟩)
  have hfy : {j | y j ∉ H}.Finite :=
    (ha.preimage (fun a _ b _ hab => hy hab)).subset (fun j hj => ⟨hyE j, hj⟩)
  obtain ⟨N, hN⟩ := (hfx.union hfy).bddAbove
  have hxH : ∀ i, x (i + N + 1) ∈ H := by
    intro i; by_contra hc
    have := hN (show i + N + 1 ∈ {i | x i ∉ H} ∪ {j | y j ∉ H} from Or.inl hc); omega
  have hyH : ∀ j, y (j + N + 1) ∈ H := by
    intro j; by_contra hc
    have := hN (show j + N + 1 ∈ {i | x i ∉ H} ∪ {j | y j ∉ H} from Or.inr hc); omega
  apply h
  refine ⟨fun i => x (i + N + 1), fun j => y (j + N + 1), ?_, ?_, hxH, hyH, ?_⟩
  · intro a b hab; have := hx hab; omega
  · intro a b hab; have := hy hab; omega
  · intro i j hij
    exact ⟨H.add_mem (hxH i) (hyH j), hxy _ _ (by omega)⟩

/-- The claim in the proof of Theorem `thm:transferII`: for an injective `z` eventually in
`D` (along the hyperfilter), only finitely many `t ∈ D` have `z n + t ∉ D` eventually. -/
theorem bad_finite {E : Set G} {H : AddSubgroup G} (hII : TestII E) (z : ℕ → G)
    (hz : Function.Injective z)
    (hzD : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), z n ∈ E ∧ z n ∈ H) :
    {t : G | (t ∈ E ∧ t ∈ H) ∧
      ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ¬ (z n + t ∈ E ∧ z n + t ∈ H)}.Finite := by
  by_contra hinf
  let emb := Set.Infinite.natEmbedding _ hinf
  let t : ℕ → G := fun i => (emb i : G)
  have ht : Function.Injective t := Subtype.val_injective.comp emb.injective
  have htmem : ∀ i, (t i ∈ E ∧ t i ∈ H) ∧
      ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ¬ (z n + t i ∈ E ∧ z n + t i ∈ H) :=
    fun i => (emb i).2
  let S : ℕ → Set ℕ := fun j => {n | (z n ∈ E ∧ z n ∈ H) ∧
    ∀ i ∈ {i : ℕ | i ≤ j}, ¬ (z n + t i ∈ E ∧ z n + t i ∈ H) ∧ z n + t i ≠ 0}
  have hS : ∀ j, S j ∈ hyperfilter ℕ := by
    intro j
    have h1 : ∀ i ∈ {i : ℕ | i ≤ j}, ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
        ¬ (z n + t i ∈ E ∧ z n + t i ∈ H) ∧ z n + t i ≠ 0 := by
      intro i _
      refine (htmem i).2.and ?_
      have hfin : {n | z n = -t i}.Finite :=
        Set.Subsingleton.finite (fun a ha b hb => hz (ha.trans hb.symm))
      filter_upwards [compl_mem_hyperfilter_of_finite hfin] with n hn h0
      exact hn (eq_neg_of_add_eq_zero_left h0)
    exact hzD.and ((eventually_all_finite (Set.finite_le_nat j)).mpr h1)
  obtain ⟨nseq, hninj, hnS⟩ := exists_injective_mem S (fun j => infinite_of_mem_hyper (hS j))
  apply hII
  refine ⟨t, fun j => z (nseq j), ht, hz.comp hninj, fun i => (htmem i).1.1,
    fun j => (hnS j).1.1, fun i j hij => ?_⟩
  have hmem := (hnS j).2 i hij
  intro hin
  rcases Set.mem_insert_iff.mp hin with h0 | hE
  · exact hmem.2 (by rw [add_comm]; exact h0)
  · apply hmem.1
    rw [add_comm]
    exact ⟨hE, H.add_mem (htmem i).1.2 (hnS j).1.2⟩

/-- Hard direction of Theorem `thm:transferII`. -/
theorem transFinite_of_testII {E : Set G} {H : AddSubgroup G}
    (hb : ∃ F : Finset G, ∀ h ∈ H, ∃ c ∈ F, h + c ∈ E ∧ h + c ∈ H)
    (hc : ∀ c ∈ H, {d : G | (d ∈ E ∧ d ∈ H) ∧ (c - d ∈ E ∧ c - d ∈ H)}.Infinite)
    (hII : TestII E) : TransFinite H (Bset E H) := by
  rintro ⟨u, v, hu, hv, huH, hvH, huv⟩
  obtain ⟨F, hF⟩ := hb
  -- a common translate for an ultrafilter-large set of indices
  have hua : ∃ a ∈ (F : Set G), ∀ᶠ i in (hyperfilter ℕ : Filter ℕ),
      u i + a ∈ E ∧ u i + a ∈ H := by
    refine (Ultrafilter.eventually_exists_mem_iff (f := hyperfilter ℕ)
      (P := fun a i => u i + a ∈ E ∧ u i + a ∈ H) F.finite_toSet).mp ?_
    exact Filter.Eventually.of_forall (fun i => by
      obtain ⟨c, hcF, h⟩ := hF (u i) (huH i); exact ⟨c, hcF, h⟩)
  have hvb : ∃ b ∈ (F : Set G), ∀ᶠ j in (hyperfilter ℕ : Filter ℕ),
      v j + b ∈ E ∧ v j + b ∈ H := by
    refine (Ultrafilter.eventually_exists_mem_iff (f := hyperfilter ℕ)
      (P := fun b j => v j + b ∈ E ∧ v j + b ∈ H) F.finite_toSet).mp ?_
    exact Filter.Eventually.of_forall (fun j => by
      obtain ⟨c, hcF, h⟩ := hF (v j) (hvH j); exact ⟨c, hcF, h⟩)
  obtain ⟨a, -, ha⟩ := hua
  obtain ⟨b, -, hb'⟩ := hvb
  have haH : a ∈ H := by
    obtain ⟨i, hi⟩ := ha.exists
    have := H.sub_mem hi.2 (huH i)
    simpa using this
  have hbH : b ∈ H := by
    obtain ⟨j, hj⟩ := hb'.exists
    have := H.sub_mem hj.2 (hvH j)
    simpa using this
  -- the two finite exceptional sets
  have hBu := bad_finite hII (fun i => u i + a)
    (fun i i' h => hu (add_right_cancel h)) ha
  have hBv := bad_finite hII (fun j => v j + b)
    (fun j j' h => hv (add_right_cancel h)) hb'
  set Xu := {t : G | (t ∈ E ∧ t ∈ H) ∧ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      ¬ ((fun i => u i + a) n + t ∈ E ∧ (fun i => u i + a) n + t ∈ H)} with hXu
  set Xv := {t : G | (t ∈ E ∧ t ∈ H) ∧ ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
      ¬ ((fun j => v j + b) n + t ∈ E ∧ (fun j => v j + b) n + t ∈ H)} with hXv
  -- a representation -a-b = d + e avoiding them
  have hrep := hc (-a - b) (H.sub_mem (H.neg_mem haH) hbH)
  have hpre : ((fun d => -a - b - d) ⁻¹' Xv).Finite :=
    hBv.preimage (fun d _ d' _ h => by simpa using h)
  obtain ⟨d, ⟨hdD, heD⟩, hdXu⟩ := ((hrep.sdiff (hBu.union hpre))).nonempty
  have hdu : d ∉ Xu := fun h => hdXu (Or.inl h)
  have hev : -a - b - d ∉ Xv := fun h => hdXu (Or.inr h)
  have hU : ∀ᶠ i in (hyperfilter ℕ : Filter ℕ), u i + a + d ∈ E ∧ u i + a + d ∈ H := by
    by_contra hcon
    exact hdu ⟨hdD, Ultrafilter.eventually_not.mpr hcon⟩
  have hV : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ),
      v j + b + (-a - b - d) ∈ E ∧ v j + b + (-a - b - d) ∈ H := by
    by_contra hcon
    exact hev ⟨heD, Ultrafilter.eventually_not.mpr hcon⟩
  have hUi := infinite_of_mem_hyper hU
  have hVi := infinite_of_mem_hyper hV
  -- interleaving i_1 < j_1 < i_2 < j_2 < ...
  choose fU hfU hfU' using exists_ge_of_infinite hUi
  choose fV hfV hfV' using exists_ge_of_infinite hVi
  let r : ℕ → ℕ × ℕ := fun k => Nat.rec (fU 0, fV (fU 0))
    (fun _ pr => (fU (pr.2 + 1), fV (fU (pr.2 + 1)))) k
  let p : ℕ → ℕ := fun k => (r k).1
  let q : ℕ → ℕ := fun k => (r k).2
  have hq_eq : ∀ k, q k = fV (p k) := by
    intro k; cases k <;> rfl
  have hp_succ : ∀ k, p (k + 1) = fU (q k + 1) := fun k => rfl
  have hpU : ∀ k, p k ∈ {i | u i + a + d ∈ E ∧ u i + a + d ∈ H} := by
    intro k; cases k with
    | zero => exact hfU 0
    | succ k => rw [hp_succ]; exact hfU _
  have hqV : ∀ k, q k ∈ {j | v j + b + (-a - b - d) ∈ E ∧ v j + b + (-a - b - d) ∈ H} := by
    intro k; rw [hq_eq]; exact hfV _
  have hpq : ∀ k, p k ≤ q k := by intro k; rw [hq_eq]; exact hfV' _
  have hqp : ∀ k, q k < p (k + 1) := by
    intro k; rw [hp_succ]; have := hfU' (q k + 1); omega
  have hpmono : StrictMono p :=
    strictMono_nat_of_lt_succ (fun k => lt_of_le_of_lt (hpq k) (hqp k))
  have hqmono : StrictMono q :=
    strictMono_nat_of_lt_succ (fun k => lt_of_lt_of_le (hqp k) (hpq (k + 1)))
  apply hII
  refine ⟨fun k => u (p k) + a + d, fun l => v (q l) + b + (-a - b - d), ?_, ?_,
    fun k => (hpU k).1, fun l => (hqV l).1, ?_⟩
  · intro k l h
    exact hpmono.injective (hu (add_right_cancel (add_right_cancel h)))
  · intro k l h
    exact hqmono.injective (hv (add_right_cancel (add_right_cancel h)))
  · intro k l hkl
    have hle : p k ≤ q l := (hpq k).trans (hqmono.monotone hkl)
    have hsum : u (p k) + a + d + (v (q l) + b + (-a - b - d)) = u (p k) + v (q l) := by abel
    rw [hsum]
    exact (huv (p k) (q l) hle).2

/-- Theorem `thm:transferII`. -/
theorem testII_iff_transFinite {E : Set G} {H : AddSubgroup G}
    (ha : (E \ (H : Set G)).Finite)
    (hb : ∃ F : Finset G, ∀ h ∈ H, ∃ c ∈ F, h + c ∈ E ∧ h + c ∈ H)
    (hc : ∀ c ∈ H, {d : G | (d ∈ E ∧ d ∈ H) ∧ (c - d ∈ E ∧ c - d ∈ H)}.Infinite) :
    TestII E ↔ TransFinite H (Bset E H) :=
  ⟨transFinite_of_testII hb hc, testII_of_transFinite ha⟩

/-- Corollary `cor:transferII`, part (1): for `E ∪ {0} = 2ℤ ∪ T` with `T` an infinite set of
odd integers, test (II) holds iff the holes are translation-finite in `ℤ`. -/
theorem evenOdd_testII_iff (T : Set ℤ) (hTodd : ∀ t ∈ T, Odd t) (hT : T.Infinite) :
    TestII {z : ℤ | z ≠ 0 ∧ (Even z ∨ z ∈ T)} ↔
      TransFinite (⊤ : AddSubgroup ℤ) (Bset {z : ℤ | z ≠ 0 ∧ (Even z ∨ z ∈ T)} ⊤) := by
  apply testII_iff_transFinite
  · convert Set.finite_empty
    ext z; simp
  · refine ⟨{0, 1, 2, 3}, fun h _ => ?_⟩
    rcases Int.even_or_odd h with he | ho
    · by_cases h0 : h = 0
      · refine ⟨2, by simp, ⟨by omega, Or.inl ?_⟩, AddSubgroup.mem_top _⟩
        rw [h0]; decide
      · exact ⟨0, by simp, ⟨by simpa using h0, Or.inl (by simpa using he)⟩,
          AddSubgroup.mem_top _⟩
    · obtain ⟨m, hm⟩ := ho
      by_cases h1 : h = -1
      · refine ⟨3, by simp, ⟨by omega, Or.inl ⟨1, by omega⟩⟩, AddSubgroup.mem_top _⟩
      · exact ⟨1, by simp, ⟨by omega, Or.inl ⟨m + 1, by omega⟩⟩, AddSubgroup.mem_top _⟩
  · intro c _
    rcases Int.even_or_odd c with he | ho
    · obtain ⟨m, hm⟩ := he
      have hsub : Set.range (fun k : ℕ => 2 * |c| + 2 * ((k : ℤ) + 1)) ⊆
          {d : ℤ | (d ∈ {z : ℤ | z ≠ 0 ∧ (Even z ∨ z ∈ T)} ∧ d ∈ (⊤ : AddSubgroup ℤ)) ∧
            (c - d ∈ {z : ℤ | z ≠ 0 ∧ (Even z ∨ z ∈ T)} ∧ c - d ∈ (⊤ : AddSubgroup ℤ))} := by
        rintro _ ⟨k, rfl⟩
        dsimp only
        have habs := abs_nonneg c
        have hcle := le_abs_self c
        refine ⟨⟨⟨by omega, Or.inl ⟨|c| + (k : ℤ) + 1, by ring⟩⟩, AddSubgroup.mem_top _⟩,
          ⟨⟨by omega, Or.inl ⟨m - |c| - (k : ℤ) - 1, by omega⟩⟩, AddSubgroup.mem_top _⟩⟩
      refine Set.Infinite.mono hsub (Set.infinite_range_of_injective ?_)
      intro k l hkl
      have : (k : ℤ) = l := by simp only at hkl; omega
      exact_mod_cast this
    · refine Set.Infinite.mono ?_ (hT.sdiff (Set.finite_singleton c))
      rintro d ⟨hdT, hdc⟩
      have hdodd := hTodd d hdT
      obtain ⟨m, hm⟩ := hdodd
      obtain ⟨m', hm'⟩ := ho
      have hne : d ≠ c := hdc
      refine ⟨⟨⟨by omega, Or.inr hdT⟩, AddSubgroup.mem_top _⟩,
        ⟨⟨by omega, Or.inl ⟨m' - m, by omega⟩⟩, AddSubgroup.mem_top _⟩⟩

end EightTransfer
end PG
