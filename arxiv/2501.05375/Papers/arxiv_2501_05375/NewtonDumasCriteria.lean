module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishu Garg, Jitender Singh, "Some
   factorization results for formal power series", arXiv:2501.05375,
   https://arxiv.org/abs/2501.05375, DOI: https://doi.org/10.1080/00927872.2025.2561963.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_05375.Defs
public import Papers.arxiv_2501_05375.IntroductionAndPID
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.RingTheory.PowerSeries.Order

import Mathlib.Data.Nat.Prime.Int
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.Analysis.Convex.Sequence.Face
import TauCeti.Analysis.Convex.Sequence.Vertex
import TauCeti.NumberTheory.NewtonPolygon.Mul

/-!
# Newton–Dumas Irreducibility and Factorization Criteria for `arXiv:2501.05375v2`

Formalization of Hoffmann's product theorem (`th:E`), the power-series Dumas irreducibility
criterion (`th:6`) and its ceiling remark, the localization descent lemma (`L:1`), and the
resulting irreducibility and multi-factorization criteria (`th:3`, `th:4`, `c:2`, `th:8`, `th:7`,
`th:9`) from Section 2 of *Some factorization results for formal power series*
(`arXiv:2501.05375v2`, Rishu Garg and Jitender Singh), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_05375.theoremE_part1`,
  `Papers.arxiv_2501_05375.theoremE_part2`,
  `Papers.arxiv_2501_05375.theoremE_part3`: Hoffmann's product theorem (`th:E`) for field
  valuations.
* `Papers.arxiv_2501_05375.dumas_powerSeries_counterexample`,
  `Papers.arxiv_2501_05375.hoffmann_zero_counterexample`,
  `Papers.arxiv_2501_05375.hoffmann_vertical_line_inadmissible_example`: Dumas product
  counterexample and errata counterexamples for `th:E` and the vertical boundary remark.
* `Papers.arxiv_2501_05375.theorem6`,
  `Papers.arxiv_2501_05375.remark_theorem6_ceil_bound`,
  `Papers.arxiv_2501_05375.remark_theorem6_ceil_eq`: generalized Dumas irreducibility
  criterion over a DVR (`th:6`) and its ceiling remark.
* `Papers.arxiv_2501_05375.lemma1`,
  `Papers.arxiv_2501_05375.theorem3`,
  `Papers.arxiv_2501_05375.theorem4`,
  `Papers.arxiv_2501_05375.corollary2`: localization descent (`L:1`) and integer power
  series irreducibility criteria (`th:3`, `th:4`, `c:2`).
* `Papers.arxiv_2501_05375.theorem8`,
  `Papers.arxiv_2501_05375.theorem7`,
  `Papers.arxiv_2501_05375.theorem9`: multi-factorization criteria over a PID (`th:8`,
  `th:7`, `th:9`).

## Source correspondence

* `POWERSERIES2025v4.tex`:
  - Section 2 (`th:3`, lines 214–221): `theorem3`.
  - Section 2 (`th:4`, lines 225–227): `theorem4`.
  - Section 2 (`c:2`, lines 230–232): `corollary2`.
  - Section 2 (`th:E` and Dumas counterexample, lines 233–263): `theoremE_part1`,
    `theoremE_part2`, `theoremE_part3`, `dumas_powerSeries_counterexample`.
  - Section 2 (`th:6` and remark, lines 266–323): `theorem6`, `remark_theorem6_ceil_bound`,
    `remark_theorem6_ceil_eq`.
  - Section 2 (`L:1`, lines 324–328): `lemma1`.
  - Section 2 (`th:8`, `th:7`, `th:9`, lines 330–362): `theorem8`, `theorem7`, `theorem9`.

## Formalization Notes

* `th:E` (`POWERSERIES2025v4.tex`, line 256) omits `f ≠ 0` and `g ≠ 0`; `f = 0, g = 1` over `ℚ`
  gives `S(0) = ⊥ ≤ ⊤ = S(1)` with `(0 * 1)*(⊥) = 0 ≠ ⊤` (`hoffmann_zero_counterexample`).
* The definition at line 241 describes `f*(-∞) = ∞` as "NP(f) consists of only y-axis";
  for `f = X * ∑ p^{-n^2} X^n`, `f` is inadmissible with `S(f) = ⊥` and `f*(⊥) = ⊤`, while
  `f.order = 1` puts its vertical boundary at `x = 1` rather than `x = 0`
  (`hoffmann_vertical_line_inadmissible_example`).
-/

public section

open scoped PowerSeries
open TauCeti

namespace Papers.arxiv_2501_05375

section RationalPadicValuation

/-- Real-extended `p`-adic additive valuation on `ℚ`. -/
noncomputable def ratPadicRealVal {p : ℕ} (hp : p.Prime) : AddValuation ℚ (WithTop ℝ) :=
  let hfact : Fact p.Prime := ⟨hp⟩
  AddValuation.of
    (fun q : ℚ ↦ if q = 0 then (⊤ : WithTop ℝ) else ((padicValRat p q : ℝ) : WithTop ℝ))
    (by simp)
    (by simp)
    (fun x y ↦ by
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      by_cases hxy : x + y = 0
      · simp [hxy]
      simp only [hx, hy, hxy, ↓reduceIte]
      have hmin : min (padicValRat p x) (padicValRat p y) ≤ padicValRat p (x + y) :=
        padicValRat.min_le_padicValRat_add hxy
      rcases le_total (padicValRat p x) (padicValRat p y) with hle | hle
      · rw [min_eq_left hle] at hmin
        exact le_trans (min_le_left _ _) (WithTop.coe_le_coe.mpr (by exact_mod_cast hmin))
      · rw [min_eq_right hle] at hmin
        exact le_trans (min_le_right _ _) (WithTop.coe_le_coe.mpr (by exact_mod_cast hmin)))
    (fun x y ↦ by
      by_cases hx : x = 0
      · simp [hx]
      by_cases hy : y = 0
      · simp [hy]
      have hxy : x * y ≠ 0 := mul_ne_zero hx hy
      simp only [hx, hy, hxy, ↓reduceIte, ← WithTop.coe_add, WithTop.coe_inj]
      have hm := @padicValRat.mul p hfact x y hx hy
      exact_mod_cast hm)

/-- Definitional evaluation of `ratPadicRealVal` on a nonzero rational. -/
theorem ratPadicRealVal_of_ne_zero {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : q ≠ 0) :
    ratPadicRealVal hp q = ((padicValRat p q : ℝ) : WithTop ℝ) := by
  rw [ratPadicRealVal, AddValuation.of_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hq]

/-- `ratPadicRealVal hp q = ⊤ ↔ q = 0`. -/
theorem ratPadicRealVal_eq_top_iff {p : ℕ} (hp : p.Prime) {q : ℚ} :
    ratPadicRealVal hp q = ⊤ ↔ q = 0 := by
  constructor
  · intro h
    by_contra hq
    rw [ratPadicRealVal_of_ne_zero hp hq] at h
    exact WithTop.coe_ne_top h
  · rintro rfl
    exact (ratPadicRealVal hp).map_zero

end RationalPadicValuation

section HoffmannTheoremAndCounterexamples

private lemma field_addVal_eq_top_iff {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℝ)) {x : K} :
    v x = ⊤ → x = 0 := by
  intro hx
  by_contra hx0
  have h1 : v (x * x⁻¹) = v (1 : K) := by rw [mul_inv_cancel₀ hx0]
  rw [v.map_mul, v.map_one, hx, WithTop.top_add] at h1
  exact WithTop.top_ne_zero h1

/-- **Hoffmann's Product Theorem, part (i) (`th:E`)**: for nonzero power series `f, g : K⟦X⟧`
over a field `K` with valuation `v` satisfying `S(f) ≤ S(g)`, `(f * g)*(t) = f*(t) + g*(t)`
for all `t < S(f)`. -/
theorem theoremE_part1 {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))
    {f g : K⟦X⟧} (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hS : f.hoffmannMaxSlope v ≤ g.hoffmannMaxSlope v)
    {t : EReal} (ht : t < f.hoffmannMaxSlope v) :
    (f * g).hoffmannSlopeWidth v t =
      f.hoffmannSlopeWidth v t + g.hoffmannSlopeWidth v t :=
  PowerSeries.hoffmannSlopeWidth_mul_of_lt (fun _ ↦ field_addVal_eq_top_iff v) hf0 hg0 hS ht

/-- **Hoffmann's Product Theorem, part (ii) (`th:E`)**: if `f*(t) + g*(t) ≠ 0` for infinitely
many `t < S(f)`, then `(f * g)*(t) = 0` for all `t ≥ S(f)`. -/
theorem theoremE_part2 {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))
    {f g : K⟦X⟧} (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hS : f.hoffmannMaxSlope v ≤ g.hoffmannMaxSlope v)
    (hinf : {t : EReal | t < f.hoffmannMaxSlope v ∧
      f.hoffmannSlopeWidth v t + g.hoffmannSlopeWidth v t ≠ 0}.Infinite)
    {t : EReal} (ht : f.hoffmannMaxSlope v ≤ t) :
    (f * g).hoffmannSlopeWidth v t = 0 :=
  PowerSeries.hoffmannSlopeWidth_mul_ge_of_infinite (fun _ ↦ field_addVal_eq_top_iff v)
    hf0 hg0 hS hinf ht

/-- **Hoffmann's Product Theorem, part (iii) (`th:E`)**: if `f*(t) + g*(t) ≠ 0` for only
finitely many `t < S(f)` and `(S(f) < ⊤ ∧ f*(S(f)) ≠ 0) → g*(S(f)) = 0`, then
`(f * g)*(S(f)) = ⊤` and `(f * g)*(t) = 0` for all `t > S(f)`. -/
theorem theoremE_part3 {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))
    {f g : K⟦X⟧} (hf0 : f ≠ 0) (hg0 : g ≠ 0)
    (hS : f.hoffmannMaxSlope v ≤ g.hoffmannMaxSlope v)
    (hfin : {t : EReal | t < f.hoffmannMaxSlope v ∧
      f.hoffmannSlopeWidth v t + g.hoffmannSlopeWidth v t ≠ 0}.Finite)
    (hguard : f.hoffmannMaxSlope v < ⊤ →
      f.hoffmannSlopeWidth v (f.hoffmannMaxSlope v) ≠ 0 →
      g.hoffmannSlopeWidth v (f.hoffmannMaxSlope v) = 0) :
    (f * g).hoffmannSlopeWidth v (f.hoffmannMaxSlope v) = ⊤ ∧
      ∀ t : EReal, f.hoffmannMaxSlope v < t → (f * g).hoffmannSlopeWidth v t = 0 :=
  PowerSeries.hoffmannSlopeWidth_mul_of_finite (fun _ ↦ field_addVal_eq_top_iff v)
    hf0 hg0 hS hfin hguard

/-- **Dumas power series counterexample**: over `ℚ` with the `p`-adic valuation,
`g = p - p X` and `h = p + ∑_{i ≥ 1} p(1 - p) X^i` satisfy `g * h = p^2 - p^3 X`, with
`g*(0) = 1`, `h*(0) = ⊤`, and `(g * h)*(0) = 0`. -/
theorem dumas_powerSeries_counterexample {p : ℕ} (hp : p.Prime) :
    let v := ratPadicRealVal hp
    let g : ℚ⟦X⟧ := PowerSeries.C (p : ℚ) - PowerSeries.C (p : ℚ) * PowerSeries.X
    let h : ℚ⟦X⟧ := PowerSeries.C (p : ℚ) +
      PowerSeries.mk (fun n ↦ if n = 0 then 0 else ((p : ℚ) * (1 - (p : ℚ))))
    g * h = PowerSeries.C ((p : ℚ) ^ 2) - PowerSeries.C ((p : ℚ) ^ 3) * PowerSeries.X ∧
      g.hoffmannSlopeWidth v 0 = 1 ∧
      h.hoffmannSlopeWidth v 0 = ⊤ ∧
      (g * h).hoffmannSlopeWidth v 0 = 0 := by
  intro v g h
  have hfact : Fact p.Prime := ⟨hp⟩
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h1p_ne : (1 - (p : ℚ)) ≠ 0 := by
    intro heq
    have hp1 : (p : ℚ) = 1 := by linarith
    exact hp.ne_one (by exact_mod_cast hp1)
  have hg_coeff : ∀ n : ℕ, PowerSeries.coeff n g =
      if n = 0 then (p : ℚ) else if n = 1 then -(p : ℚ) else 0 := by
    intro n
    simp only [g, map_sub, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    rcases n with _ | _ | n <;> simp
  have hh_coeff : ∀ n : ℕ, PowerSeries.coeff n h =
      if n = 0 then (p : ℚ) else (p : ℚ) * (1 - (p : ℚ)) := by
    intro n
    simp only [h, map_add, PowerSeries.coeff_C, PowerSeries.coeff_mk]
    cases n <;> simp
  have hmul : g * h =
      PowerSeries.C ((p : ℚ) ^ 2) - PowerSeries.C ((p : ℚ) ^ 3) * PowerSeries.X := by
    ext n
    rw [PowerSeries.coeff_mul, map_sub, PowerSeries.coeff_C, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X]
    rcases n with _ | _ | n
    · simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hg_coeff, hh_coeff]
      norm_num; ring
    · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i g * PowerSeries.coeff j h),
        Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
      simp only [hg_coeff, hh_coeff]
      norm_num; ring
    · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i g * PowerSeries.coeff j h),
        ← Finset.sum_range_add_sum_Ico _ (by omega : 2 ≤ n + 2 + 1)]
      have htail : ∑ i ∈ Finset.Ico 2 (n + 2 + 1),
          PowerSeries.coeff i g * PowerSeries.coeff (n + 2 - i) h = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hi2 := (Finset.mem_Ico.mp hi).1
          rw [hg_coeff i, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
      rw [htail, add_zero, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
        hg_coeff 0, hg_coeff 1, hh_coeff (n + 1 + 1 - 0), hh_coeff (n + 1 + 1 - 1)]
      simp
  have hv_p : v (p : ℚ) = 1 := by
    rw [ratPadicRealVal_of_ne_zero hp hp_ne, padicValRat.self hp.one_lt, Int.cast_one,
      WithTop.coe_one]
  have hv_negp : v (-(p : ℚ)) = 1 := by rw [v.map_neg, hv_p]
  have hv_p1p : v ((p : ℚ) * (1 - (p : ℚ))) = 1 := by
    rw [v.map_mul, hv_p]
    have hcast : (1 - (p : ℚ)) = ((1 - (p : ℤ) : ℤ) : ℚ) := by push_cast; ring
    have hndvd : ¬ (p : ℤ) ∣ (1 - (p : ℤ)) := fun ⟨k, hk⟩ ↦ by
      have hdvd1 : ((p : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ) := ⟨k + 1, by norm_num; linarith⟩
      exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hdvd1)
    have hv_1p : v (1 - (p : ℚ)) = 0 := by
      rw [ratPadicRealVal_of_ne_zero hp h1p_ne, hcast, padicValRat.of_int,
        (padicValInt.eq_zero_iff.mpr (Or.inr (Or.inr hndvd)))]
      simp
    rw [hv_1p, add_zero]
  have hg0 : g ≠ 0 := fun h0 ↦
    hp_ne (by simpa [hg_coeff 0] using congrArg (PowerSeries.coeff 0) h0)
  have hh0 : h ≠ 0 := fun h0 ↦
    hp_ne (by simpa [hh_coeff 0] using congrArg (PowerSeries.coeff 0) h0)
  have hgh0 : g * h ≠ 0 := fun h0 ↦ by
    have := congrArg (PowerSeries.coeff 0) h0
    rw [hmul] at this
    simp [hp_ne] at this
  have hline_g : IsSupportingLine (fun n ↦ v (PowerSeries.coeff n g)) 0 1 := by
    rw [isSupportingLine_iff_forall]
    intro n
    rcases n with _ | _ | n
    · simp [hg_coeff, hv_p]
    · simp [hg_coeff, hv_negp]
    · simp [hg_coeff]
  have ha_g : IsAdmissible (fun n ↦ v (PowerSeries.coeff n g)) := hline_g.isAdmissible
  have hnp_g_ge1 : ∀ n : ℕ, (1 : WithTop ℝ) ≤ g.newtonPolygon v n := fun n ↦ by
    simpa using PowerSeries.le_newtonPolygon (isConvexSeq_affine 1 0) (fun m ↦ by
      simpa using isSupportingLine_iff_forall.mp hline_g m) n
  have hnp_g0 : g.newtonPolygon v 0 = 1 :=
    le_antisymm ((PowerSeries.newtonPolygon_le ha_g 0).trans_eq (by simp [hg_coeff, hv_p]))
      (hnp_g_ge1 0)
  have hnp_g1 : g.newtonPolygon v 1 = 1 :=
    le_antisymm ((PowerSeries.newtonPolygon_le ha_g 1).trans_eq (by simp [hg_coeff, hv_negp]))
      (hnp_g_ge1 1)
  have hnp_g_gt : ∀ n : ℕ, 1 < n → g.newtonPolygon v n = ⊤ := fun n hn ↦ by
    by_contra hnt
    change g.newtonPolygon v n ≠ ⊤ at hnt
    rw [PowerSeries.newtonPolygon_def, lowerConvexEnvelope_ne_top_iff ha_g] at hnt
    obtain ⟨_, _, k, hnk, _, hk⟩ := hnt
    have hk_le : k ≤ 1 := by
      by_contra hk1
      rw [hg_coeff k, ite_eq_right (by omega), ite_eq_right (by omega)] at hk
      exact hk rfl
    omega
  have hface_g : IsFiniteFace (g.newtonPolygon v) 0 0 1 := by
    rw [isFiniteFace_iff]
    refine ⟨by omega, 1, ?_, ?_⟩
    · rw [isSupportingLine_iff_forall]
      intro n
      simpa using hnp_g_ge1 n
    · ext n
      simp only [mem_supportingFace, zero_mul, add_zero, Set.mem_Icc]
      constructor
      · intro hn
        rcases lt_or_ge 1 n with h1n | hn1
        · simp [hnp_g_gt n h1n] at hn
        · exact ⟨Nat.zero_le n, hn1⟩
      · rintro ⟨_, hn1⟩
        rcases n with _ | _ | n
        · simp [hnp_g0]
        · simp [hnp_g1]
        · omega
  have hgw0 : g.hoffmannSlopeWidth v 0 = 1 :=
    EReal.coe_zero ▸ (PowerSeries.hoffmannSlopeWidth_coe_eq_of_isFiniteFace hg0 ha_g
      hface_g).trans (by norm_num)
  have hh_val : ∀ n : ℕ, v (PowerSeries.coeff n h) = 1 := fun n ↦ by
    rw [hh_coeff n]
    split_ifs <;> assumption
  have ha_h : IsAdmissible (fun n ↦ v (PowerSeries.coeff n h)) :=
    isAdmissible_iff.mpr ⟨1, 0, fun n ↦ by simp [hh_val n]⟩
  have hnp_h : h.newtonPolygon v = fun _ ↦ (1 : WithTop ℝ) := by
    ext n
    refine le_antisymm ((PowerSeries.newtonPolygon_le ha_h n).trans_eq (hh_val n)) ?_
    simpa using PowerSeries.le_newtonPolygon (isConvexSeq_affine 1 0)
      (fun m ↦ by simp [hh_val m]) n
  have hface_h_inf : (supportingFace (h.newtonPolygon v) 0 1).Infinite := by
    have huniv : supportingFace (h.newtonPolygon v) 0 1 = Set.univ := by
      ext n; simp [mem_supportingFace, hnp_h]
    rw [huniv]
    exact Set.infinite_univ
  have hhw0 : h.hoffmannSlopeWidth v 0 = ⊤ :=
    EReal.coe_zero ▸ PowerSeries.hoffmannSlopeWidth_coe_eq_top_of_infinite hh0 ha_h
      (isSupportingLine_iff_forall.mpr fun n ↦ by simp [hnp_h]) hface_h_inf
  have hgh_coeff : ∀ n : ℕ, PowerSeries.coeff n (g * h) =
      if n = 0 then (p : ℚ) ^ 2 else if n = 1 then -((p : ℚ) ^ 3) else 0 := by
    intro n
    rw [hmul, map_sub, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    rcases n with _ | _ | n <;> simp
  have hv_p2 : v ((p : ℚ) ^ 2) = ((2 : ℝ) : WithTop ℝ) := by
    rw [v.map_pow, hv_p, nsmul_one]; norm_cast
  have hv_np3 : v (-((p : ℚ) ^ 3)) = ((3 : ℝ) : WithTop ℝ) := by
    rw [v.map_neg, v.map_pow, hv_p, nsmul_one]; norm_cast
  have hline_gh : IsSupportingLine (fun n ↦ v (PowerSeries.coeff n (g * h))) 0 2 := by
    rw [isSupportingLine_iff_forall]
    intro n
    rcases n with _ | _ | n
    · simp [hgh_coeff, hv_p2]
    · rw [hgh_coeff 1, ite_eq_right one_ne_zero, ite_eq_left rfl, hv_np3]
      simpa using WithTop.coe_le_coe.mpr (by norm_num : (2 : ℝ) ≤ 3)
    · simp [hgh_coeff]
  have ha_gh : IsAdmissible (fun n ↦ v (PowerSeries.coeff n (g * h))) := hline_gh.isAdmissible
  have hnp_gh_ge2 : ∀ n : ℕ, (2 : WithTop ℝ) ≤ (g * h).newtonPolygon v n := fun n ↦ by
    simpa using PowerSeries.le_newtonPolygon (isConvexSeq_affine 2 0) (fun m ↦ by
      simpa using isSupportingLine_iff_forall.mp hline_gh m) n
  have hnp_gh_lin : ∀ n : ℕ, ((2 + 1 * n : ℝ) : WithTop ℝ) ≤ (g * h).newtonPolygon v n :=
    fun n ↦ PowerSeries.le_newtonPolygon (isConvexSeq_affine 2 1) (fun m ↦ by
      rcases m with _ | _ | m
      · simp [hgh_coeff, hv_p2]
      · rw [hgh_coeff 1, ite_eq_right one_ne_zero, ite_eq_left rfl, hv_np3]
        exact WithTop.coe_le_coe.mpr (by norm_num)
      · simp [hgh_coeff]) n
  have hnp_gh0 : (g * h).newtonPolygon v 0 = 2 :=
    le_antisymm ((PowerSeries.newtonPolygon_le ha_gh 0).trans_eq (by simp [hgh_coeff, hv_p2]))
      (hnp_gh_ge2 0)
  have hnp_gh1 : (g * h).newtonPolygon v 1 = 3 :=
    le_antisymm ((PowerSeries.newtonPolygon_le ha_gh 1).trans_eq (by simp [hgh_coeff, hv_np3]))
      (by have := hnp_gh_lin 1; norm_num at this; exact this)
  have hnp_gh_gt : ∀ n : ℕ, 1 < n → (g * h).newtonPolygon v n = ⊤ := fun n hn ↦ by
    by_contra hnt
    change (g * h).newtonPolygon v n ≠ ⊤ at hnt
    rw [PowerSeries.newtonPolygon_def, lowerConvexEnvelope_ne_top_iff ha_gh] at hnt
    obtain ⟨_, _, k, hnk, _, hk⟩ := hnt
    have hk_le : k ≤ 1 := by
      by_contra hk1
      rw [hgh_coeff k, ite_eq_right (by omega), ite_eq_right (by omega)] at hk
      exact hk rfl
    omega
  have hface_gh : IsFiniteFace ((g * h).newtonPolygon v) 0 0 0 := by
    rw [isFiniteFace_iff]
    refine ⟨le_rfl, 2, ?_, ?_⟩
    · rw [isSupportingLine_iff_forall]
      intro n
      simpa using hnp_gh_ge2 n
    · ext n
      simp only [mem_supportingFace, zero_mul, add_zero, Set.mem_Icc]
      constructor
      · intro hn
        rcases n with _ | _ | n
        · exact ⟨le_rfl, le_rfl⟩
        · rw [hnp_gh1] at hn
          exfalso
          exact (by norm_num : (3 : WithTop ℝ) ≠ 2) hn
        · simp [hnp_gh_gt (n + 2) (by omega)] at hn
      · rintro ⟨_, hn0⟩
        obtain rfl : n = 0 := by omega
        simpa using hnp_gh0
  have hghw0 : (g * h).hoffmannSlopeWidth v 0 = 0 :=
    EReal.coe_zero ▸ (PowerSeries.hoffmannSlopeWidth_coe_eq_of_isFiniteFace hgh0 ha_gh
      hface_gh).trans (by norm_num)
  exact ⟨hmul, hgw0, hhw0, hghw0⟩

/-- **Erratum counterexample for `th:E`**: `f = 0`, `g = 1` over `ℚ` with the `p`-adic valuation
satisfy `S(0) = ⊥ ≤ ⊤ = S(1)` and the finiteness/guard hypotheses of `th:E` (iii), yet
`(f * g)*(S(f)) = 0 ≠ ⊤`, showing `f ≠ 0` is required in `th:E`. -/
theorem hoffmann_zero_counterexample {p : ℕ} (hp : p.Prime) :
    let v := ratPadicRealVal hp
    let f : ℚ⟦X⟧ := 0
    let g : ℚ⟦X⟧ := 1
    f.hoffmannMaxSlope v = ⊥ ∧ g.hoffmannMaxSlope v = ⊤ ∧
      f.hoffmannMaxSlope v ≤ g.hoffmannMaxSlope v ∧
      {t : EReal | t < f.hoffmannMaxSlope v ∧
        f.hoffmannSlopeWidth v t + g.hoffmannSlopeWidth v t ≠ 0}.Finite ∧
      (f * g).hoffmannSlopeWidth v (f.hoffmannMaxSlope v) = 0 ∧
      (f * g).hoffmannSlopeWidth v (f.hoffmannMaxSlope v) ≠ ⊤ := by
  intro v f g
  have hfS : f.hoffmannMaxSlope v = ⊥ := PowerSeries.hoffmannMaxSlope_zero v
  have hgS : g.hoffmannMaxSlope v = ⊤ := PowerSeries.hoffmannMaxSlope_C one_ne_zero
  have hemp : {t : EReal | t < f.hoffmannMaxSlope v ∧
      f.hoffmannSlopeWidth v t + g.hoffmannSlopeWidth v t ≠ 0} = ∅ := by
    ext t; simp [hfS]
  have hw0 : (f * g).hoffmannSlopeWidth v (f.hoffmannMaxSlope v) = 0 := by simp [f]
  refine ⟨hfS, hgS, hfS ▸ bot_le, hemp ▸ Set.finite_empty, hw0, hw0 ▸ ENat.zero_ne_top⟩

/-- **Erratum counterexample for the vertical Newton polygon description**: over `ℚ` with the
`p`-adic valuation, `f = X * ∑ p^{-n^2} X^n` is inadmissible (`S(f) = ⊥`, `f*(⊥) = ⊤`), yet
`f.order = 1` (the vertical boundary lies along `x = 1`, not the `y`-axis `x = 0`). -/
theorem hoffmann_vertical_line_inadmissible_example {p : ℕ} (hp : p.Prime) :
    let v := ratPadicRealVal hp
    let f : ℚ⟦X⟧ := PowerSeries.X * PowerSeries.mk (fun n ↦ (p : ℚ) ^ (-(n : ℤ) ^ 2))
    ¬ IsAdmissible (fun n ↦ v (PowerSeries.coeff n f)) ∧
      f.hoffmannMaxSlope v = ⊥ ∧
      f.hoffmannSlopeWidth v ⊥ = ⊤ ∧
      f.order = 1 := by
  intro v f
  have hfact : Fact p.Prime := ⟨hp⟩
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hf0 : f ≠ 0 := fun h0 ↦ by
    have := congrArg (PowerSeries.coeff 1) h0
    simp [f] at this
  have hna : ¬ IsAdmissible (fun n ↦ v (PowerSeries.coeff n f)) := by
    intro ha
    obtain ⟨c, σ, hlin⟩ := isAdmissible_iff.mp ha
    obtain ⟨k, hk⟩ := exists_nat_gt (|c| + |σ| + 1)
    have hcoeff : PowerSeries.coeff (k + 1) f = (p : ℚ) ^ (-(k : ℤ) ^ 2) := by simp [f]
    have hne : PowerSeries.coeff (k + 1) f ≠ 0 := hcoeff ▸ zpow_ne_zero _ hp_ne
    have hval : v (PowerSeries.coeff (k + 1) f) = ((-(k : ℝ) ^ 2 : ℝ) : WithTop ℝ) := by
      rw [ratPadicRealVal_of_ne_zero hp hne, hcoeff, padicValRat.zpow,
        padicValRat.self hp.one_lt, mul_one]
      push_cast; rfl
    have hle := hlin (k + 1)
    rw [hval, WithTop.coe_le_coe] at hle
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hle
    have hc_le : -|c| ≤ c := neg_abs_le c
    have hσ_le : -|σ| ≤ σ := neg_abs_le σ
    have h1 : (0 : ℝ) ≤ |c| := abs_nonneg c
    have h2 : (0 : ℝ) ≤ |σ| := abs_nonneg σ
    have h3 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have hmul : -|σ| * ((k : ℝ) + 1) ≤ σ * ((k : ℝ) + 1) := mul_le_mul_of_nonneg_right hσ_le h3
    nlinarith
  have hord : f.order = 1 := by
    change f.order = ((1 : ℕ) : ℕ∞)
    rw [PowerSeries.order_eq_nat]
    refine ⟨by simp [f], fun i hi ↦ ?_⟩
    obtain rfl : i = 0 := by omega
    simp [f]
  exact ⟨hna, PowerSeries.hoffmannMaxSlope_eq_bot_of_not_isAdmissible hf0 hna,
    PowerSeries.hoffmannSlopeWidth_bot_eq_top_of_not_isAdmissible hf0 hna, hord⟩

end HoffmannTheoremAndCounterexamples

section Theorem6AndRemark

private lemma exists_nat_eq_dvrRealVal {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {x : R} (hx : x ≠ 0) :
    ∃ m : ℕ, dvrRealVal R x = ((m : ℝ) : WithTop ℝ) := by
  have hnt : IsDiscreteValuationRing.addVal R x ≠ ⊤ :=
    IsDiscreteValuationRing.addVal_eq_top_iff.not.mpr hx
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hnt
  exact ⟨m, dvrRealVal_eq_natCast_iff.mpr hm.symm⟩

private lemma one_le_nat_of_dvrRealVal_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {x : R} (hnu : ¬ IsUnit x) {m : ℕ}
    (hm : dvrRealVal R x = ((m : ℝ) : WithTop ℝ)) : 1 ≤ m := by
  by_contra hm0
  have h0 : m = 0 := by omega
  subst h0
  rw [Nat.cast_zero, WithTop.coe_zero, dvrRealVal_eq_zero_iff] at hm
  exact hnu hm

private lemma coprime_mul_add_one (k m : ℕ) : Nat.Coprime k (k * m + 1) := by
  refine Nat.coprime_of_dvd fun p hp hpk hpm ↦ ?_
  have hp1 : p ∣ 1 := (Nat.dvd_add_right (hpk.mul_right m)).mp hpm
  exact hp.not_dvd_one hp1

private lemma div_mul_sub_lt_self {k n t : ℕ} (hk : 0 < k) (ht1 : 1 ≤ t) (htn : t < n) :
    (k : ℝ) / n * (n - t : ℝ) < k := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have ht_pos : (1 : ℝ) ≤ t := by exact_mod_cast ht1
  have hfrac : (n - t : ℝ) / n < 1 := by rw [div_lt_one hn_pos]; linarith
  calc (k : ℝ) / n * (n - t : ℝ) = k * ((n - t : ℝ) / n) := by ring
    _ < k * 1 := mul_lt_mul_of_pos_left hfrac hk_pos
    _ = k := mul_one _

/-- **Theorem 6 (`th:6`)**: Let `R` be a discrete valuation ring with uniformizing parameter `π`.
If `f ∈ R⟦X⟧` satisfies `f(0) = u * π^k` (`u` a unit, `k > 0`), `v(a_n) = 0` (`n > 0`),
`gcd(k, n) = 1`, and `k/n < v(a_i)/(n - i)` for all `1 ≤ i < n`, then `f` is irreducible in
`R⟦X⟧`. -/
theorem theorem6 {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} (hπ : Irreducible π) (f : R⟦X⟧) {u : R} (hu : IsUnit u)
    {k : ℕ} (hk : 0 < k) (ha0 : PowerSeries.constantCoeff f = u * π ^ k)
    {n : ℕ} (hn : 0 < n) (han : dvrRealVal R (PowerSeries.coeff n f) = 0)
    (hcop : Nat.Coprime k n)
    (hlt : ∀ i : ℕ, 1 ≤ i → i < n →
      (((k : ℝ) / n * (n - i : ℝ) : ℝ) : WithTop ℝ) < dvrRealVal R (PowerSeries.coeff i f)) :
    Irreducible f := by
  let v := dvrRealVal R
  have hv : ∀ x : R, v x = ⊤ → x = 0 := fun _ h ↦ dvrRealVal_eq_top_iff.mp h
  have hv_nn : ∀ h : R⟦X⟧, ∀ m : ℕ, 0 ≤ v (PowerSeries.coeff m h) :=
    fun h m ↦ dvrRealVal_nonneg (PowerSeries.coeff m h)
  have hf_nu : ¬ IsUnit f := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ha0]
    exact fun hunit ↦ hπ.not_isUnit (isUnit_of_dvd_unit
      (dvd_mul_of_dvd_right (dvd_pow_self π hk.ne') u) hunit)
  have ha0_val : v (PowerSeries.coeff 0 f) = ((k : ℝ) : WithTop ℝ) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, ha0]
    exact dvrRealVal_unit_mul_uniformizer_pow hu hπ k
  let η : ℝ := -((k : ℝ) / n)
  have hη_neg : η < 0 := by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    dsimp [η]; linarith [div_pos hk_pos hn_pos]
  have ha_f : IsAdmissible (fun m ↦ v (PowerSeries.coeff m f)) :=
    isAdmissible_iff.mpr ⟨0, 0, fun m ↦ by simpa using hv_nn f m⟩
  have hline_f : IsSupportingLine (fun m ↦ v (PowerSeries.coeff m f)) η k := by
    rw [isSupportingLine_iff_forall]
    intro m
    rcases m with _ | m
    · rw [PowerSeries.coeff_zero_eq_constantCoeff] at ha0_val
      simpa using ha0_val.ge
    · rcases lt_trichotomy (m + 1) n with hlt_n | hn_eq | hgt_n
      · have h1 := hlt (m + 1) (by omega) hlt_n
        have heq : ((k : ℝ) + η * ((m + 1 : ℕ) : ℝ)) =
            (k : ℝ) / n * (n - ((m + 1 : ℕ) : ℝ)) := by
          have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
          dsimp [η]; field_simp; ring
        rw [heq]; exact h1.le
      · rw [hn_eq, han]
        have heq : (k : ℝ) + η * (n : ℝ) = 0 := by
          have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
          dsimp [η]; field_simp; ring
        rw [heq, WithTop.coe_zero]
      · refine le_trans ?_ (hv_nn f (m + 1))
        rw [← WithTop.coe_zero, WithTop.coe_le_coe]
        have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
        have heq : (k : ℝ) + η * ((m + 1 : ℕ) : ℝ) =
            (k : ℝ) / n * ((n : ℝ) - ((m + 1 : ℕ) : ℝ)) := by
          dsimp [η]; field_simp; ring
        rw [heq]
        have hneg : (n : ℝ) - ((m + 1 : ℕ) : ℝ) < 0 := by
          have : (n : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hgt_n
          linarith
        exact (mul_neg_of_pos_of_neg (div_pos hk_pos hn_pos) hneg).le
  have hline_np_f : IsSupportingLine (f.newtonPolygon v) η k :=
    (PowerSeries.isLowerConvexEnvelope_newtonPolygon ha_f).isSupportingLine_iff.mpr hline_f
  have hnp_f_ge0 : ∀ m : ℕ, (0 : WithTop ℝ) ≤ f.newtonPolygon v m := fun m ↦ by
    simpa using PowerSeries.le_newtonPolygon (isConvexSeq_affine 0 0)
      (fun t ↦ by simpa using hv_nn f t) m
  have hnp_f0 : f.newtonPolygon v 0 = ((k : ℝ) : WithTop ℝ) :=
    le_antisymm ((PowerSeries.newtonPolygon_le ha_f 0).trans_eq ha0_val)
      (by simpa using isSupportingLine_iff_forall.mp hline_np_f 0)
  have hnp_fn : f.newtonPolygon v n = 0 :=
    le_antisymm ((PowerSeries.newtonPolygon_le ha_f n).trans_eq han) (hnp_f_ge0 n)
  have hface_f : IsFiniteFace (f.newtonPolygon v) η 0 n := by
    rw [isFiniteFace_iff]
    refine ⟨Nat.zero_le n, k, hline_np_f, ?_⟩
    ext m
    simp only [mem_supportingFace, Set.mem_Icc, Nat.zero_le, true_and]
    constructor
    · intro hm
      by_contra hgt
      have hm_gt : n < m := Nat.lt_of_not_le hgt
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
      have heq : (k : ℝ) + η * m = (k : ℝ) / n * (n - m) := by dsimp [η]; field_simp; ring
      have hnm : (n : ℝ) - m < 0 := by
        have : (n : ℝ) < m := by exact_mod_cast hm_gt
        linarith
      have hlt0 : (k : ℝ) + η * m < 0 := by
        rw [heq]; exact mul_neg_of_pos_of_neg (div_pos hk_pos hn_pos) hnm
      have hcontra := (hnp_f_ge0 m).trans_eq hm
      rw [← WithTop.coe_zero, WithTop.coe_le_coe] at hcontra
      linarith
    · intro hmn
      have h0_mem : 0 ∈ supportingFace (f.newtonPolygon v) η k := by
        rw [mem_supportingFace]; simpa using hnp_f0
      have hn_mem : n ∈ supportingFace (f.newtonPolygon v) η k := by
        rw [mem_supportingFace, hnp_fn]
        have heq : (k : ℝ) + η * n = 0 := by
          have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
          dsimp [η]; field_simp; ring
        rw [heq, WithTop.coe_zero]
      exact mem_supportingFace.mp
        ((PowerSeries.isConvexSeq_newtonPolygon f v).ordConnected_supportingFace
          hline_np_f |>.out h0_mem hn_mem ⟨Nat.zero_le m, hmn⟩)
  refine irreducible_iff.mpr ⟨hf_nu, fun g h hmul ↦ ?_⟩
  by_contra hnot
  rw [not_or] at hnot
  rcases hnot with ⟨hg_nu, hh_nu⟩
  have hg_c0_nu : ¬ IsUnit (PowerSeries.constantCoeff g) := by
    rwa [← PowerSeries.isUnit_iff_constantCoeff]
  have hh_c0_nu : ¬ IsUnit (PowerSeries.constantCoeff h) := by
    rwa [← PowerSeries.isUnit_iff_constantCoeff]
  have hmul_c0 : PowerSeries.constantCoeff g * PowerSeries.constantCoeff h =
      PowerSeries.constantCoeff f := by
    rw [hmul, map_mul]
  have hf_c0_ne : PowerSeries.constantCoeff f ≠ 0 := by
    rw [ha0]; exact mul_ne_zero hu.ne_zero (pow_ne_zero k hπ.ne_zero)
  have hg_c0_ne : PowerSeries.constantCoeff g ≠ 0 := fun h0 ↦
    hf_c0_ne (by rw [← hmul_c0, h0, zero_mul])
  have hh_c0_ne : PowerSeries.constantCoeff h ≠ 0 := fun h0 ↦
    hf_c0_ne (by rw [← hmul_c0, h0, mul_zero])
  have hg0 : g ≠ 0 := fun h0 ↦ hg_c0_ne (by simp [h0])
  have hh0 : h ≠ 0 := fun h0 ↦ hh_c0_ne (by simp [h0])
  obtain ⟨l_g, hl_g⟩ := exists_nat_eq_dvrRealVal hg_c0_ne
  obtain ⟨l_h, hl_h⟩ := exists_nat_eq_dvrRealVal hh_c0_ne
  have hl_g_pos : 1 ≤ l_g := one_le_nat_of_dvrRealVal_ne_zero hg_c0_nu hl_g
  have hl_h_pos : 1 ≤ l_h := one_le_nat_of_dvrRealVal_ne_zero hh_c0_nu hl_h
  have hsum_l : l_g + l_h = k := by
    have hv_mul : v (PowerSeries.constantCoeff f) =
        v (PowerSeries.constantCoeff g) + v (PowerSeries.constantCoeff h) := by
      rw [← hmul_c0, v.map_mul]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff] at hv_mul
    rw [ha0_val, PowerSeries.coeff_zero_eq_constantCoeff, hl_g, hl_h, ← WithTop.coe_add,
      WithTop.coe_inj] at hv_mul
    exact_mod_cast hv_mul.symm
  have hη_lt_g : (η : EReal) < g.hoffmannMaxSlope v :=
    (EReal.coe_lt_coe_iff.mpr hη_neg).trans_le
      (EReal.coe_zero ▸ PowerSeries.zero_le_hoffmannMaxSlope_of_nonneg hv hg0 (hv_nn g))
  have hη_lt_h : (η : EReal) < h.hoffmannMaxSlope v :=
    (EReal.coe_lt_coe_iff.mpr hη_neg).trans_le
      (EReal.coe_zero ▸ PowerSeries.zero_le_hoffmannMaxSlope_of_nonneg hv hh0 (hv_nn h))
  obtain ⟨l₁, u₁, hface_g⟩ :=
    PowerSeries.exists_isFiniteFace_of_coe_lt_hoffmannMaxSlope hv hg0 hη_lt_g
  obtain ⟨l₂, u₂, hface_h⟩ :=
    PowerSeries.exists_isFiniteFace_of_coe_lt_hoffmannMaxSlope hv hh0 hη_lt_h
  have hface_mul := PowerSeries.isFiniteFace_newtonPolygon_mul v hface_g hface_h
  rw [← hmul] at hface_mul
  obtain ⟨hl_eq, hu_eq⟩ := hface_mul.unique hface_f
  have hl₁ : l₁ = 0 := by omega
  have hl₂ : l₂ = 0 := by omega
  subst hl₁; subst hl₂
  have ha_g : IsAdmissible (fun m ↦ v (PowerSeries.coeff m g)) :=
    isAdmissible_iff.mpr ⟨0, 0, fun m ↦ by simpa using hv_nn g m⟩
  have ha_h : IsAdmissible (fun m ↦ v (PowerSeries.coeff m h)) :=
    isAdmissible_iff.mpr ⟨0, 0, fun m ↦ by simpa using hv_nn h m⟩
  have hLCE_g := PowerSeries.isLowerConvexEnvelope_newtonPolygon ha_g
  have hLCE_h := PowerSeries.isLowerConvexEnvelope_newtonPolygon ha_h
  have hg_np0 : g.newtonPolygon v 0 = v (PowerSeries.coeff 0 g) :=
    hLCE_g.eq_left_of_isFiniteFace hface_g
  have hh_np0 : h.newtonPolygon v 0 = v (PowerSeries.coeff 0 h) :=
    hLCE_h.eq_left_of_isFiniteFace hface_h
  have hg_npu : g.newtonPolygon v u₁ = v (PowerSeries.coeff u₁ g) :=
    hLCE_g.eq_right_of_isFiniteFace hface_g
  have hh_npu : h.newtonPolygon v u₂ = v (PowerSeries.coeff u₂ h) :=
    hLCE_h.eq_right_of_isFiniteFace hface_h
  have hgu_ne : PowerSeries.coeff u₁ g ≠ 0 := fun h0 ↦
    hface_g.right_ne_top (by rw [hg_npu, h0, v.map_zero])
  have hhu_ne : PowerSeries.coeff u₂ h ≠ 0 := fun h0 ↦
    hface_h.right_ne_top (by rw [hh_npu, h0, v.map_zero])
  obtain ⟨m₁, hm₁⟩ := exists_nat_eq_dvrRealVal hgu_ne
  obtain ⟨m₂, hm₂⟩ := exists_nat_eq_dvrRealVal hhu_ne
  have hslope_g : η * (u₁ : ℝ) = (m₁ : ℝ) - l_g := by
    have hmul_g := hface_g.mul_width_eq_sub
    rwa [Nat.sub_zero, hg_npu, hg_np0, hm₁, PowerSeries.coeff_zero_eq_constantCoeff, hl_g,
      WithTop.untop₀_coe, WithTop.untop₀_coe] at hmul_g
  have hslope_h : η * (u₂ : ℝ) = (m₂ : ℝ) - l_h := by
    have hmul_h := hface_h.mul_width_eq_sub
    rwa [Nat.sub_zero, hh_npu, hh_np0, hm₂, PowerSeries.coeff_zero_eq_constantCoeff, hl_h,
      WithTop.untop₀_coe, WithTop.untop₀_coe] at hmul_h
  have hm_sum : (m₁ : ℝ) + m₂ = 0 := by
    have hadd := congrArg₂ (· + ·) hslope_g hslope_h
    have hu_cast : (u₁ : ℝ) + u₂ = n := by exact_mod_cast hu_eq
    have hl_cast : (l_g : ℝ) + l_h = k := by exact_mod_cast hsum_l
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hLHS : η * u₁ + η * u₂ = -(k : ℝ) := by
      calc η * u₁ + η * u₂ = η * (u₁ + u₂) := by ring
        _ = -((k : ℝ) / n) * n := by rw [hu_cast]
        _ = -(k : ℝ) := by field_simp
    rw [hLHS] at hadd; linarith
  have hm₁_0 : m₁ = 0 := by
    have h1 : (0 : ℝ) ≤ m₁ := Nat.cast_nonneg m₁
    have h2 : (0 : ℝ) ≤ m₂ := Nat.cast_nonneg m₂
    exact_mod_cast (by linarith : (m₁ : ℝ) = 0)
  have hm₂_0 : m₂ = 0 := by
    have h1 : (0 : ℝ) ≤ m₁ := Nat.cast_nonneg m₁
    have h2 : (0 : ℝ) ≤ m₂ := Nat.cast_nonneg m₂
    exact_mod_cast (by linarith : (m₂ : ℝ) = 0)
  rw [hm₁_0, Nat.cast_zero, zero_sub] at hslope_g
  rw [hm₂_0, Nat.cast_zero, zero_sub] at hslope_h
  have hku₁ : k * u₁ = l_g * n := by
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hreal : (k : ℝ) * u₁ = l_g * n := by
      dsimp [η] at hslope_g; field_simp at hslope_g; linarith
    exact_mod_cast hreal
  have hndvd : n ∣ u₁ := hcop.symm.dvd_of_dvd_mul_left ⟨l_g, by rw [hku₁, mul_comm]⟩
  have hu₁_pos : 0 < u₁ := by
    by_contra hu0
    have h0 : u₁ = 0 := by omega
    rw [h0, mul_zero] at hku₁
    have : 0 < l_g * n := Nat.mul_pos (by omega) hn
    omega
  have hn_le_u₁ : n ≤ u₁ := Nat.le_of_dvd hu₁_pos hndvd
  have hu₂_0 : u₂ = 0 := by omega
  rw [hu₂_0, Nat.cast_zero, mul_zero] at hslope_h
  have hl_h0 : l_h = 0 := by exact_mod_cast (by linarith : (l_h : ℝ) = 0)
  omega

/-- **Remark following Theorem 6 (equivalence with ceiling bound)**: when `Nat.Coprime k n`
and `1 ≤ i < n`, strict inequality `(k / n) * (n - i) < v(x)` is equivalent to
`⌈(k / n) * (n - i)⌉ ≤ v(x)`. -/
theorem remark_theorem6_ceil_bound {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {k n i : ℕ} (hi : 1 ≤ i) (hin : i < n)
    (hcop : Nat.Coprime k n) (x : R) :
    (((k : ℝ) / n * (n - i : ℝ) : ℝ) : WithTop ℝ) < dvrRealVal R x ↔
      ((Nat.ceil ((k : ℝ) / n * (n - i : ℝ)) : ℝ) : WithTop ℝ) ≤ dvrRealVal R x := by
  by_cases hx : x = 0
  · subst hx
    rw [(dvrRealVal R).map_zero]
    exact ⟨fun _ ↦ le_top, fun _ ↦ WithTop.coe_lt_top _⟩
  obtain ⟨m, hm⟩ := exists_nat_eq_dvrRealVal hx
  rw [hm, WithTop.coe_lt_coe, WithTop.coe_le_coe]
  have hne : (k : ℝ) / n * (n - i : ℝ) ≠ (m : ℝ) := by
    intro heq
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hmul : (k : ℝ) * (n - i : ℝ) = (m : ℝ) * n := by
      field_simp at heq; linarith
    have hnat : k * (n - i) = m * n := by
      have hcast : ((k * (n - i) : ℕ) : ℝ) = (m * n : ℕ) := by
        push_cast [Nat.cast_sub hin.le]; exact hmul
      exact_mod_cast hcast
    have hdvd : n ∣ n - i := hcop.symm.dvd_of_dvd_mul_left ⟨m, by rw [hnat, mul_comm]⟩
    have hle : n ≤ n - i := Nat.le_of_dvd (by omega) hdvd
    omega
  constructor
  · intro hlt; exact_mod_cast Nat.ceil_le.mpr (le_of_lt hlt)
  · intro hle
    exact lt_of_le_of_ne ((Nat.le_ceil _).trans hle) hne

/-- **Remark following Theorem 6 (exact ceiling formula for `n = k * m + 1`)**: for
`0 < k`, `0 < m`, `1 ≤ ℓ ≤ k`, and `1 ≤ i ≤ m`, the ceiling
`⌈(k / (k * m + 1)) * (k * m + 1 - ((k - ℓ) * m + i))⌉` equals `ℓ`, and the expression inside
the ceiling is strictly below `ℓ`. -/
theorem remark_theorem6_ceil_eq {k m ℓ i : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hi1 : 1 ≤ i) (him : i ≤ m) :
    Nat.ceil ((k : ℝ) / (k * m + 1 : ℕ) *
        (((k * m + 1 : ℕ) : ℝ) - (((k - ℓ) * m + i : ℕ) : ℝ))) = ℓ ∧
      ((k : ℝ) / (k * m + 1 : ℕ) *
        (((k * m + 1 : ℕ) : ℝ) - (((k - ℓ) * m + i : ℕ) : ℝ)) < ℓ) := by
  have hden_pos : (0 : ℝ) < ((k * m + 1 : ℕ) : ℝ) := by positivity
  have hsub_eq : (((k * m + 1 : ℕ) : ℝ) - (((k - ℓ) * m + i : ℕ) : ℝ)) =
      (ℓ : ℝ) * m + 1 - i := by
    push_cast [Nat.cast_sub hℓk]; ring
  have hlt_ℓ : (k : ℝ) / (k * m + 1 : ℕ) *
      (((k * m + 1 : ℕ) : ℝ) - (((k - ℓ) * m + i : ℕ) : ℝ)) < ℓ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos, hsub_eq]
    have hcast : ((k * m + 1 : ℕ) : ℝ) = (k : ℝ) * m + 1 := by push_cast; ring
    rw [hcast]
    have hki : (k : ℝ) ≤ (k : ℝ) * i := by
      have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
      nlinarith [show (0 : ℝ) ≤ k by positivity]
    have hℓ_pos : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ1
    nlinarith
  have hgt_pred : (ℓ - 1 : ℕ) < (k : ℝ) / (k * m + 1 : ℕ) *
      (((k * m + 1 : ℕ) : ℝ) - (((k - ℓ) * m + i : ℕ) : ℝ)) := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ hden_pos, hsub_eq, Nat.cast_sub hℓ1, Nat.cast_one]
    have hcast : ((k * m + 1 : ℕ) : ℝ) = (k : ℝ) * m + 1 := by push_cast; ring
    rw [hcast]
    have him_r : (i : ℝ) ≤ m := by exact_mod_cast him
    have hℓk_r : (ℓ : ℝ) ≤ k := by exact_mod_cast hℓk
    have hk_pos : (1 : ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  exact ⟨(Nat.ceil_eq_iff (by omega : ℓ ≠ 0)).mpr ⟨hgt_pred, hlt_ℓ.le⟩, hlt_ℓ⟩

/-- Equivalence of the `n = k * m + 1` slope inequality with
`(ℓ : WithTop ℝ) ≤ dvrRealVal R x`. -/
theorem remark_theorem6_ceil_le_iff {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {k m ℓ i : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hℓ1 : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hi1 : 1 ≤ i) (him : i ≤ m) (x : R) :
    (((k : ℝ) / (k * m + 1 : ℕ) *
        (((k * m + 1 : ℕ) : ℝ) - (((k - ℓ) * m + i : ℕ) : ℝ)) : ℝ) : WithTop ℝ) <
      dvrRealVal R x ↔ ((ℓ : ℝ) : WithTop ℝ) ≤ dvrRealVal R x := by
  have hidx_lt : (k - ℓ) * m + i < k * m + 1 := by
    have : (k - ℓ) * m ≤ (k - 1) * m := Nat.mul_le_mul_right m (by omega)
    have hkm : (k - 1) * m + m = k * m := by
      calc (k - 1) * m + m = (k - 1 + 1) * m := by ring
        _ = k * m := by rw [Nat.sub_add_cancel hk]
    omega
  have hce := (remark_theorem6_ceil_eq hk hm hℓ1 hℓk hi1 him).1
  have hbd := remark_theorem6_ceil_bound (by omega : 1 ≤ (k - ℓ) * m + i) hidx_lt
    (coprime_mul_add_one k m) x
  simpa only [hce] using hbd

end Theorem6AndRemark

section LocalizationAndIntegerCriteria

private lemma prime_dvd_of_dvd_prime_pow_nu {R : Type*} [CommRing R] [IsDomain R]
    {p x : R} (k : ℕ) (hp : Prime p) (hnu : ¬ IsUnit x) (hx : x ∣ p ^ k) : p ∣ x := by
  obtain ⟨i, _, hi⟩ := (dvd_prime_pow hp k).mp hx
  have hi0 : i ≠ 0 := by
    rintro rfl; rw [pow_zero] at hi; exact hnu (hi.symm.isUnit isUnit_one)
  exact (dvd_pow_self p hi0).trans hi.symm.dvd

private lemma not_isUnit_algebraMap_atPrime {R : Type*} [CommRing R] [IsDomain R]
    {p : R} (hp : Prime p) (Rₚ : Type*) [CommRing Rₚ] [Algebra R Rₚ]
    [@IsLocalization.AtPrime R _ Rₚ _ _ (Ideal.span ({p} : Set R))
      (isPrime_span_singleton_prime hp).1] :
    ¬ IsUnit (algebraMap R Rₚ p) := by
  have : (Ideal.span ({p} : Set R)).IsPrime := (isPrime_span_singleton_prime hp).1
  intro hu
  obtain ⟨q, hq⟩ := isUnit_iff_exists_inv.mp hu
  obtain ⟨⟨b, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (Ideal.span ({p} : Set R)).primeCompl q
  have hmul : algebraMap R Rₚ (p * b) = algebraMap R Rₚ s.1 := by
    have hs_eq : IsLocalization.mk' Rₚ b s * algebraMap R Rₚ s.1 = algebraMap R Rₚ b :=
      IsLocalization.mk'_spec Rₚ b s
    calc algebraMap R Rₚ (p * b)
        = algebraMap R Rₚ p * algebraMap R Rₚ b := map_mul _ _ _
      _ = algebraMap R Rₚ p * (IsLocalization.mk' Rₚ b s * algebraMap R Rₚ s.1) := by rw [hs_eq]
      _ = (algebraMap R Rₚ p * IsLocalization.mk' Rₚ b s) * algebraMap R Rₚ s.1 := by ring
      _ = algebraMap R Rₚ s.1 := by rw [hq, one_mul]
  have heq : p * b = s.1 := IsLocalization.injective Rₚ
    (Ideal.span ({p} : Set R)).primeCompl_le_nonZeroDivisors hmul
  exact s.2 (Ideal.mem_span_singleton.mpr ⟨b, heq.symm⟩)

private lemma dvrRealVal_eq_pidAtPrimeRealVal {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {p : R} (hp : Prime p)
    (x : @Localization.AtPrime R _ (Ideal.span ({p} : Set R))
      (isPrime_span_singleton_prime hp).1) :
    @dvrRealVal (@Localization.AtPrime R _ (Ideal.span ({p} : Set R))
      (isPrime_span_singleton_prime hp).1) _ _ (isDiscreteValuationRing_atPrime hp) x =
      pidAtPrimeRealVal hp x := by
  have hP := isPrime_span_singleton_prime hp
  have : (Ideal.span ({p} : Set R)).IsPrime := hP.1
  let Rₚ := Localization.AtPrime (Ideal.span ({p} : Set R))
  let : IsDiscreteValuationRing Rₚ := isDiscreteValuationRing_atPrime hp
  let φ : R →+* Rₚ := algebraMap R Rₚ
  have hπ : Irreducible (φ p) := irreducible_algebraMap_atPrime hp
  have halg : ∀ a : R, dvrRealVal Rₚ (φ a) = pidAtPrimeRealVal hp (φ a) := by
    intro a
    by_cases ha0 : a = 0
    · subst ha0; simp [(dvrRealVal Rₚ).map_zero, (pidAtPrimeRealVal hp).map_zero]
    have hφa0 : φ a ≠ 0 := fun h0 ↦ ha0 (IsLocalization.injective Rₚ
      (Ideal.span ({p} : Set R)).primeCompl_le_nonZeroDivisors (h0.trans (map_zero φ).symm))
    obtain ⟨m, hm⟩ := exists_nat_eq_dvrRealVal hφa0
    have hm_add : IsDiscreteValuationRing.addVal Rₚ (φ a) = m := dvrRealVal_eq_natCast_iff.mp hm
    have hdvd_loc : (φ p) ^ m ∣ φ a := by
      rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, hπ.addVal_pow m, hm_add]
    have hndvd_loc : ¬ (φ p) ^ (m + 1) ∣ φ a := by
      intro h
      rw [← IsDiscreteValuationRing.addVal_le_iff_dvd, hπ.addVal_pow (m + 1), hm_add] at h
      have : m + 1 ≤ m := ENat.natCast_le_natCast.mp h
      omega
    have hdvd_R : ∀ (k : ℕ) (z : R), (φ p) ^ k ∣ φ z → p ^ k ∣ z := by
      intro k z hk
      rw [← map_pow] at hk
      obtain ⟨q, hq⟩ := hk
      obtain ⟨⟨b, s⟩, rfl⟩ :=
        IsLocalization.mk'_surjective (Ideal.span ({p} : Set R)).primeCompl q
      have hmul : φ (z * s.1) = φ (p ^ k * b) := by
        have hs_eq : IsLocalization.mk' Rₚ b s * φ s.1 = φ b := IsLocalization.mk'_spec Rₚ b s
        calc φ (z * s.1) = φ z * φ s.1 := map_mul _ _ _
          _ = (φ (p ^ k) * IsLocalization.mk' Rₚ b s) * φ s.1 := by rw [hq]
          _ = φ (p ^ k) * (IsLocalization.mk' Rₚ b s * φ s.1) := by ring
          _ = φ (p ^ k * b) := by rw [hs_eq, map_mul]
      have heq : z * s.1 = p ^ k * b := IsLocalization.injective Rₚ
        (Ideal.span ({p} : Set R)).primeCompl_le_nonZeroDivisors hmul
      have hs_ndvd : ¬ p ∣ s.1 := fun hd ↦ s.2 (Ideal.mem_span_singleton.mpr hd)
      clear hq hmul
      induction k generalizing z b with
      | zero => simp
      | succ k ih =>
        have hpz : p ∣ z * s.1 := ⟨p ^ k * b, by rw [heq, pow_succ']; ring⟩
        obtain ⟨z', rfl⟩ := (hp.dvd_or_dvd hpz).resolve_right hs_ndvd
        have heq' : z' * s.1 = p ^ k * b := mul_left_cancel₀ hp.ne_zero (by
          calc p * (z' * s.1) = p * z' * s.1 := by ring
            _ = p ^ (k + 1) * b := heq
            _ = p * (p ^ k * b) := by rw [pow_succ']; ring)
        obtain ⟨c, rfl⟩ := ih z' b heq'
        exact ⟨c, by rw [pow_succ']; ring⟩
    have hdvd : p ^ m ∣ a := hdvd_R m a hdvd_loc
    have hndvd : ¬ p ^ (m + 1) ∣ a := fun h ↦
      hndvd_loc (by rw [← map_pow]; exact map_dvd φ h)
    rw [hm, ((pidAtPrimeRealVal_algebraMap_eq_iff hp a m).mpr ⟨hdvd, hndvd⟩).symm]
  obtain ⟨⟨a, s⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (Ideal.span ({p} : Set R)).primeCompl x
  have hs_ndvd : ¬ p ∣ s.1 := fun hd ↦ s.2 (Ideal.mem_span_singleton.mpr hd)
  have hs_pid : pidAtPrimeRealVal hp (φ s.1) = 0 :=
    (pidAtPrimeRealVal_algebraMap_eq_zero_iff hp s.1).mpr hs_ndvd
  have hs_dvr : dvrRealVal Rₚ (φ s.1) = 0 := by rw [halg s.1, hs_pid]
  have hx_mul : IsLocalization.mk' Rₚ a s * φ s.1 = φ a := IsLocalization.mk'_spec Rₚ a s
  have h1 : dvrRealVal Rₚ (IsLocalization.mk' Rₚ a s) = dvrRealVal Rₚ (φ a) := by
    have := congrArg (dvrRealVal Rₚ) hx_mul
    rwa [(dvrRealVal Rₚ).map_mul, hs_dvr, add_zero] at this
  have h2 : pidAtPrimeRealVal hp (IsLocalization.mk' Rₚ a s) = pidAtPrimeRealVal hp (φ a) := by
    have := congrArg (pidAtPrimeRealVal hp) hx_mul
    rwa [(pidAtPrimeRealVal hp).map_mul, hs_pid, add_zero] at this
  rw [h1, h2, halg a]

/-- **Lemma 1 (`L:1`)**: over an integral domain `R`, if `f(0)` is associate to `p ^ k` for a
prime `p` and `k > 0`, and `f` maps to an irreducible power series over `R_{(p)}`, then `f` is
irreducible in `R⟦X⟧`. -/
theorem lemma1 {R : Type*} [CommRing R] [IsDomain R] {p : R} (hp : Prime p)
    (f : R⟦X⟧) {k : ℕ} (hk : 0 < k)
    (ha0 : Associated (PowerSeries.constantCoeff f) (p ^ k))
    {Rₚ : Type*} [CommRing Rₚ] [Algebra R Rₚ]
    [@IsLocalization.AtPrime R _ Rₚ _ _ (Ideal.span ({p} : Set R))
      (isPrime_span_singleton_prime hp).1]
    (hirr : Irreducible (f.map (algebraMap R Rₚ))) :
    Irreducible f := by
  have hf_nu : ¬ IsUnit f := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    exact fun hu ↦ hp.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self p hk.ne') (ha0.isUnit hu))
  refine irreducible_iff.mpr ⟨hf_nu, fun g h hmul ↦ ?_⟩
  by_contra hnot
  rw [not_or] at hnot
  rcases hnot with ⟨hg_nu, hh_nu⟩
  rw [PowerSeries.isUnit_iff_constantCoeff] at hg_nu hh_nu
  have hmul0 : PowerSeries.constantCoeff g * PowerSeries.constantCoeff h =
      PowerSeries.constantCoeff f := by rw [hmul, map_mul]
  have hgp : p ∣ PowerSeries.constantCoeff g :=
    prime_dvd_of_dvd_prime_pow_nu k hp hg_nu ((dvd_mul_right _ _).trans (hmul0.symm ▸ ha0.dvd))
  have hhp : p ∣ PowerSeries.constantCoeff h :=
    prime_dvd_of_dvd_prime_pow_nu k hp hh_nu ((dvd_mul_left _ _).trans (hmul0.symm ▸ ha0.dvd))
  have hmap_mul : f.map (algebraMap R Rₚ) =
      g.map (algebraMap R Rₚ) * h.map (algebraMap R Rₚ) := by rw [hmul, map_mul]
  have hp_nu : ¬ IsUnit (algebraMap R Rₚ p) := not_isUnit_algebraMap_atPrime hp Rₚ
  rcases hirr.isUnit_or_isUnit hmap_mul with hg_u | hh_u
  · rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff] at hg_u
    exact hp_nu (isUnit_of_dvd_unit (map_dvd (algebraMap R Rₚ) hgp) hg_u)
  · rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff] at hh_u
    exact hp_nu (isUnit_of_dvd_unit (map_dvd (algebraMap R Rₚ) hhp) hh_u)

private lemma int_atPrime_irreducible {p : ℕ} (hp : p.Prime) (f : ℤ⟦X⟧) {k n : ℕ}
    (hk : 0 < k) (hn : 0 < n)
    (ha0 : PowerSeries.constantCoeff f = (p : ℤ) ^ k ∨
      PowerSeries.constantCoeff f = -((p : ℤ) ^ k))
    (hndvd : ¬ (p : ℤ) ∣ PowerSeries.coeff n f) (hcop : Nat.Coprime k n)
    (hlt : ∀ i : ℕ, 1 ≤ i → i < n →
      (((k : ℝ) / n * (n - i : ℝ) : ℝ) : WithTop ℝ) <
        pidAtPrimeRealVal (Nat.prime_iff_prime_int.mp hp)
          (algebraMap ℤ _ (PowerSeries.coeff i f))) :
    Irreducible f := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hP := isPrime_span_singleton_prime hp_int
  have : (Ideal.span ({(p : ℤ)} : Set ℤ)).IsPrime := hP.1
  let Rₚ := Localization.AtPrime (Ideal.span ({(p : ℤ)} : Set ℤ))
  let : IsDiscreteValuationRing Rₚ := isDiscreteValuationRing_atPrime hp_int
  let φ : ℤ →+* Rₚ := algebraMap ℤ Rₚ
  have hπ : Irreducible (φ (p : ℤ)) := irreducible_algebraMap_atPrime hp_int
  let uₚ : Rₚ := if PowerSeries.constantCoeff f = (p : ℤ) ^ k then 1 else -1
  have huₚ : IsUnit uₚ := by
    dsimp [uₚ]; split_ifs
    · exact isUnit_one
    · exact isUnit_one.neg
  have ha0_map : PowerSeries.constantCoeff (f.map φ) = uₚ * (φ (p : ℤ)) ^ k := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, ← map_pow]
    dsimp [uₚ]
    split_ifs with h
    · rw [h, one_mul]
    · have h' : PowerSeries.constantCoeff f = -((p : ℤ) ^ k) := ha0.resolve_left h
      rw [h', map_neg, neg_one_mul]
  have han : dvrRealVal Rₚ (PowerSeries.coeff n (f.map φ)) = 0 := by
    rw [PowerSeries.coeff_map, dvrRealVal_eq_pidAtPrimeRealVal hp_int]
    exact (pidAtPrimeRealVal_algebraMap_eq_zero_iff hp_int _).mpr hndvd
  have hlt_loc : ∀ i : ℕ, 1 ≤ i → i < n →
      (((k : ℝ) / n * (n - i : ℝ) : ℝ) : WithTop ℝ) <
        dvrRealVal Rₚ (PowerSeries.coeff i (f.map φ)) := by
    intro i hi1 hin
    rw [PowerSeries.coeff_map, dvrRealVal_eq_pidAtPrimeRealVal hp_int]
    exact hlt i hi1 hin
  have hirr_loc : Irreducible (f.map φ) :=
    theorem6 hπ (f.map φ) huₚ hk ha0_map hn han hcop hlt_loc
  have ha0_ass : Associated (PowerSeries.constantCoeff f) ((p : ℤ) ^ k) := by
    rcases ha0 with h | h
    · rw [h]
    · rw [h]; exact ⟨-1, by simp⟩
  exact lemma1 hp_int f hk ha0_ass hirr_loc

private lemma index_decomp_km {k m t : ℕ} (hm : 1 ≤ m) (ht1 : 1 ≤ t) (htn : t < k * m + 1) :
    ∃ ℓ i : ℕ, 1 ≤ ℓ ∧ ℓ ≤ k ∧ 1 ≤ i ∧ i ≤ m ∧ (k - ℓ) * m + i = t := by
  let q := (t - 1) / m
  let r := (t - 1) % m
  have hr_lt : r < m := Nat.mod_lt _ (by omega)
  have hdecomp : q * m + r = t - 1 := by
    have := Nat.div_add_mod (t - 1) m
    dsimp [q, r]; linarith
  have hq_lt : q < k := by
    by_contra hqk
    have hge : k ≤ q := Nat.le_of_not_lt hqk
    have hmul_le : k * m ≤ q * m := Nat.mul_le_mul_right m hge
    omega
  refine ⟨k - q, r + 1, by omega, Nat.sub_le k q, by omega, by omega, ?_⟩
  have hkl : k - (k - q) = q := Nat.sub_sub_self hq_lt.le
  rw [hkl]
  omega

/-- **Theorem 3 (`th:3`)**: over `ℤ⟦X⟧`, if `f(0) = ± p ^ k` (`p` prime, `2 ≤ k`), there is
`1 ≤ m` such that `p ^ ℓ ∣ a_{(k - ℓ) m + i}` and `p ^ (ℓ + 1) ∤ a_{(k - ℓ) m + i}` for all
`1 ≤ i ≤ m` and `1 ≤ ℓ ≤ k`, and `p ∤ a_{k m + 1}`, then `f` is irreducible in `ℤ⟦X⟧`. -/
theorem theorem3 (f : ℤ⟦X⟧) {p : ℕ} (hp : p.Prime) {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (ha0 : PowerSeries.constantCoeff f = (p : ℤ) ^ k ∨
      PowerSeries.constantCoeff f = -((p : ℤ) ^ k))
    (hdvd : ∀ i : ℕ, 1 ≤ i → i ≤ m → ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k →
      (p : ℤ) ^ ℓ ∣ PowerSeries.coeff ((k - ℓ) * m + i) f ∧
        ¬ (p : ℤ) ^ (ℓ + 1) ∣ PowerSeries.coeff ((k - ℓ) * m + i) f)
    (hndvd : ¬ (p : ℤ) ∣ PowerSeries.coeff (k * m + 1) f) :
    Irreducible f := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine int_atPrime_irreducible hp f (by omega) (by omega) ha0 hndvd
    (coprime_mul_add_one k m) fun t ht1 htn ↦ ?_
  obtain ⟨ℓ, i, hℓ1, hℓk, hi1, him, ht_eq⟩ := index_decomp_km hm ht1 htn
  have hval_t : pidAtPrimeRealVal hp_int (algebraMap ℤ _ (PowerSeries.coeff t f)) =
      ((ℓ : ℝ) : WithTop ℝ) := by
    rw [pidAtPrimeRealVal_algebraMap_eq_iff, ← ht_eq]
    exact hdvd i hi1 him ℓ hℓ1 hℓk
  rw [hval_t, WithTop.coe_lt_coe, ← ht_eq]
  exact (remark_theorem6_ceil_eq (by omega) hm hℓ1 hℓk hi1 him).2

/-- **Theorem 4 (`th:4`)**: over `ℤ⟦X⟧`, if `f(0) = ± p ^ k` (`p` prime, `2 ≤ k`), and there is
`1 ≤ j` with `gcd(k, j) = 1`, `p ^ k ∣ gcd(a₁, …, a_{j-1})`, and `p ∤ a_j`, then `f` is
irreducible in `ℤ⟦X⟧`. -/
theorem theorem4 (f : ℤ⟦X⟧) {p : ℕ} (hp : p.Prime) {k j : ℕ} (hk : 2 ≤ k) (hj : 1 ≤ j)
    (ha0 : PowerSeries.constantCoeff f = (p : ℤ) ^ k ∨
      PowerSeries.constantCoeff f = -((p : ℤ) ^ k))
    (hgcd : (p : ℤ) ^ k ∣ Finset.gcd (Finset.Ico 1 j) (fun i ↦ PowerSeries.coeff i f))
    (hndvd : ¬ (p : ℤ) ∣ PowerSeries.coeff j f) (hcop : Nat.Coprime k j) :
    Irreducible f := by
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  refine int_atPrime_irreducible hp f (by omega) hj ha0 hndvd hcop fun i hi1 hij ↦ ?_
  have hdvd_i : (p : ℤ) ^ k ∣ PowerSeries.coeff i f :=
    Finset.dvd_gcd_iff.mp hgcd i (Finset.mem_Ico.mpr ⟨hi1, hij⟩)
  have hle_i : ((k : ℝ) : WithTop ℝ) ≤
      pidAtPrimeRealVal hp_int (algebraMap ℤ _ (PowerSeries.coeff i f)) :=
    (natCast_le_pidAtPrimeRealVal_iff hp_int _ k).mpr hdvd_i
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (div_mul_sub_lt_self (by omega) hi1 hij)) hle_i

/-- **Corollary 2 (`c:2`)**: Eisenstein–Dumas irreducibility criterion in `ℤ⟦X⟧`. If
`f(0) = ± p ^ k` (`p` prime, `1 ≤ k`), `n ≥ 1` satisfies `gcd(k, n) = 1`, `p ^ k ∣ a_i` for
`1 ≤ i < n`, and `p ∤ a_n`, then `f` is irreducible in `ℤ⟦X⟧`. -/
theorem corollary2 (f : ℤ⟦X⟧) {p : ℕ} (hp : p.Prime) {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (ha0 : PowerSeries.constantCoeff f = (p : ℤ) ^ k ∨
      PowerSeries.constantCoeff f = -((p : ℤ) ^ k))
    (hcop : Nat.Coprime k n)
    (hdvd : ∀ i : ℕ, 1 ≤ i → i < n → (p : ℤ) ^ k ∣ PowerSeries.coeff i f)
    (hndvd : ¬ (p : ℤ) ∣ PowerSeries.coeff n f) :
    Irreducible f := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have ha0_ass : Associated (PowerSeries.constantCoeff f) ((p : ℤ) ^ 1) := by
      rcases ha0 with h | h
      · rw [h]
      · rw [h]; exact ⟨-1, by simp⟩
    exact theoremB f (p : ℤ) 1 hp_int one_pos ha0_ass (Or.inl rfl)
  · have hgcd : (p : ℤ) ^ k ∣ Finset.gcd (Finset.Ico 1 n) (fun i ↦ PowerSeries.coeff i f) :=
      Finset.dvd_gcd fun i hi ↦ hdvd i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2
    exact theorem4 f hp hk2 hn ha0 hgcd hndvd hcop

end LocalizationAndIntegerCriteria

section MultiFactorCriteria

private lemma addVal_lt_sum {R ι : Type*} [Ring R] (v : AddValuation R (WithTop ℝ))
    (s : Finset ι) (g : ι → R) {r : ℝ} (hg : ∀ x ∈ s, (r : WithTop ℝ) < v (g x)) :
    (r : WithTop ℝ) < v (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, v.map_zero]; exact WithTop.coe_lt_top r
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_lt_of_le (lt_min (hg a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ hg x (Finset.mem_insert_of_mem hx))) (v.map_add _ _)

/-- **Theorem 8 (`th:8`)**: over a PID `R`, suppose `a₀ = u ∏ᵢ pᵢ^{kᵢ}` (`|ι| ≥ 2`) with
pairwise nonassociate primes `pᵢ`, `kᵢ > 0`, and for each `i` there is `nᵢ > 0` with
`gcd(kᵢ, nᵢ) = 1`, `vᵢ(a_{nᵢ}) = 0`, and `kᵢ/nᵢ < vᵢ(a_t)/(nᵢ - t)` for `1 ≤ t < nᵢ`.
Then `f` is a product of exactly `|ι|` irreducible factors in `R⟦X⟧`. -/
theorem theorem8 {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {ι : Type*} [Fintype ι] (hr : 2 ≤ Fintype.card ι) (f : R⟦X⟧)
    {u : R} (hu : IsUnit u) (p : ι → R) (k : ι → ℕ)
    (hp : ∀ i, Prime (p i)) (hpair : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
    (hk : ∀ i, 0 < k i)
    (ha0 : PowerSeries.constantCoeff f = u * ∏ i, p i ^ k i)
    (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (han : ∀ i, pidAtPrimeRealVal (hp i) (algebraMap R _ (PowerSeries.coeff (n i) f)) = 0)
    (hcop : ∀ i, Nat.Coprime (k i) (n i))
    (hlt : ∀ (i : ι) (t : ℕ), 1 ≤ t → t < n i →
      (((k i : ℝ) / n i * (n i - t : ℝ) : ℝ) : WithTop ℝ) <
        pidAtPrimeRealVal (hp i) (algebraMap R _ (PowerSeries.coeff t f))) :
    f ≠ 0 ∧ ¬ IsUnit f ∧ seriesFactorCount f = Fintype.card ι ∧
      ∃ g : ι → R⟦X⟧, (∀ i, Irreducible (g i)) ∧ f = ∏ i, g i := by
  classical
  have hnonempty : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let i₀ : ι := Classical.arbitrary ι
  have hP0 : (∏ i, p i ^ k i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (k i) (hp i).ne_zero
  have hf0 : f ≠ 0 := fun h0 ↦ by
    have hc : PowerSeries.constantCoeff f = 0 := by simp [h0]
    rw [ha0] at hc
    exact mul_ne_zero hu.ne_zero hP0 hc
  have hf_nu : ¬ IsUnit f := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ha0]
    intro hu_prod
    have hdvd : p i₀ ∣ u * ∏ i, p i ^ k i :=
      (dvd_pow_self (p i₀) (hk i₀).ne').trans
        ((Finset.dvd_prod_of_mem (fun i ↦ p i ^ k i) (Finset.mem_univ i₀)).trans
          (dvd_mul_left _ _))
    exact (hp i₀).not_isUnit (isUnit_of_dvd_unit hdvd hu_prod)
  let c : ι → R := fun i ↦ if i = i₀ then u * p i ^ k i else p i ^ k i
  have hprod_c : PowerSeries.constantCoeff f = ∏ i, c i := by
    rw [ha0, ← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ p i ^ k i) (Finset.mem_univ i₀)]
    have hc_i0 : c i₀ = u * p i₀ ^ k i₀ := by simp [c]
    have hc_rest : ∏ i ∈ Finset.univ.erase i₀, c i =
        ∏ i ∈ Finset.univ.erase i₀, p i ^ k i :=
      Finset.prod_congr rfl fun i hi ↦ by simp [c, Finset.ne_of_mem_erase hi]
    rw [hc_i0, hc_rest, mul_assoc]
  have hcop_p : ∀ {i j}, i ≠ j → IsCoprime (p i) (p j) := fun hij ↦
    isCoprime_of_irreducible_dvd (fun h ↦ (hp _).ne_zero h.1) fun z hz hzi hzj ↦
      hpair _ _ hij ((hz.associated_of_dvd (hp _).irreducible hzi).symm.trans
        (hz.associated_of_dvd (hp _).irreducible hzj))
  have hpair_c : Pairwise (fun i j ↦ IsCoprime (c i) (c j)) := by
    intro i j hij
    have hcop_pow : IsCoprime (p i ^ k i) (p j ^ k j) := (hcop_p hij).pow
    obtain ⟨u_unit, rfl⟩ := hu
    dsimp only [c]
    split_ifs with hi hj hj
    · exact absurd (hi.trans hj.symm) hij
    · obtain ⟨a, b, hab⟩ := hcop_pow
      refine ⟨a * (u_unit⁻¹ : Rˣ), b, ?_⟩
      calc a * (u_unit⁻¹ : Rˣ) * ((u_unit : R) * p i ^ k i) + b * p j ^ k j
          = a * ((u_unit⁻¹ : Rˣ) * (u_unit : R)) * p i ^ k i + b * p j ^ k j := by ring
        _ = 1 := by simp [hab]
    · obtain ⟨a, b, hab⟩ := hcop_pow
      refine ⟨a, b * (u_unit⁻¹ : Rˣ), ?_⟩
      calc a * p i ^ k i + b * (u_unit⁻¹ : Rˣ) * ((u_unit : R) * p j ^ k j)
          = a * p i ^ k i + b * ((u_unit⁻¹ : Rˣ) * (u_unit : R)) * p j ^ k j := by ring
        _ = 1 := by simp [hab]
    · exact hcop_pow
  have hnu_c : ∀ i, ¬ IsUnit (c i) := by
    intro i huc
    have hdvd : p i ∣ c i := by
      dsimp only [c]; split_ifs
      · exact (dvd_pow_self (p i) (hk i).ne').trans (dvd_mul_left _ _)
      · exact dvd_pow_self (p i) (hk i).ne'
    exact (hp i).not_isUnit (isUnit_of_dvd_unit hdvd huc)
  obtain ⟨g, hfg, hgc⟩ := theoremA_finset_factorization f c hprod_c hpair_c hnu_c
  have hirr : ∀ i : ι, Irreducible (g i) := by
    intro i
    have hP := isPrime_span_singleton_prime (hp i)
    have : (Ideal.span ({p i} : Set R)).IsPrime := hP.1
    let Rᵢ := Localization.AtPrime (Ideal.span ({p i} : Set R))
    let : IsDiscreteValuationRing Rᵢ := isDiscreteValuationRing_atPrime (hp i)
    let φ : R →+* Rᵢ := algebraMap R Rᵢ
    let vᵢ := dvrRealVal Rᵢ
    have hπᵢ : Irreducible (φ (p i)) := irreducible_algebraMap_atPrime (hp i)
    let G : R⟦X⟧ := ∏ j ∈ Finset.univ.erase i, g j
    have hf_split : f = g i * G := by
      rw [hfg, ← Finset.mul_prod_erase Finset.univ g (Finset.mem_univ i)]
    have hG_c0 : PowerSeries.constantCoeff G = ∏ j ∈ Finset.univ.erase i, c j := by
      dsimp [G]; rw [map_prod]; exact Finset.prod_congr rfl fun j _ ↦ hgc j
    have hp_ndvd_G : ¬ p i ∣ PowerSeries.constantCoeff G := by
      rw [hG_c0]
      intro hdvd
      obtain ⟨j, hj, hjdvd⟩ := (Prime.dvd_finsetProd_iff (hp i) _).mp hdvd
      have hij : i ≠ j := Ne.symm (Finset.ne_of_mem_erase hj)
      have hpj : p i ∣ p j ^ k j := by
        dsimp only [c] at hjdvd; split_ifs at hjdvd
        · exact ((hp i).dvd_or_dvd hjdvd).resolve_left fun hpu ↦
            (hp i).not_isUnit (isUnit_of_dvd_unit hpu hu)
        · exact hjdvd
      exact hpair i j hij ((hp i).irreducible.associated_of_dvd (hp j).irreducible
        ((hp i).dvd_of_dvd_pow hpj))
    have hG_unit : IsUnit (G.map φ) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
        ← dvrRealVal_eq_zero_iff (R := Rᵢ), dvrRealVal_eq_pidAtPrimeRealVal (hp i)]
      exact (pidAtPrimeRealVal_algebraMap_eq_zero_iff (hp i) _).mpr hp_ndvd_G
    obtain ⟨U_unit, hU_unit⟩ := hG_unit
    let U : Rᵢ⟦X⟧ := (U_unit⁻¹ : Rᵢ⟦X⟧ˣ)
    have hgi_eq : (g i).map φ = f.map φ * U := by
      have hmap : f.map φ = (g i).map φ * G.map φ := by rw [hf_split, map_mul]
      calc (g i).map φ = (g i).map φ * ((U_unit : Rᵢ⟦X⟧) * U) := by simp [U]
        _ = ((g i).map φ * G.map φ) * U := by rw [← hU_unit]; ring
        _ = f.map φ * U := by rw [← hmap]
    have hU_c0_val : vᵢ (PowerSeries.coeff 0 U) = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, dvrRealVal_eq_zero_iff,
        ← PowerSeries.isUnit_iff_constantCoeff]
      exact U_unit⁻¹.isUnit
    have hf_val_0 : vᵢ (PowerSeries.coeff 0 (f.map φ)) = ((k i : ℝ) : WithTop ℝ) := by
      rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff,
        dvrRealVal_eq_pidAtPrimeRealVal (hp i)]
      have hc0_eq : PowerSeries.constantCoeff f =
          (u * ∏ j ∈ Finset.univ.erase i, p j ^ k j) * p i ^ k i := by
        rw [ha0, ← Finset.mul_prod_erase Finset.univ (fun j ↦ p j ^ k j) (Finset.mem_univ i)]
        ring
      have hp_ndvd_rest : ¬ p i ∣ u * ∏ j ∈ Finset.univ.erase i, p j ^ k j := by
        intro hdvd
        rcases (hp i).dvd_or_dvd hdvd with hpu | hprod
        · exact (hp i).not_isUnit (isUnit_of_dvd_unit hpu hu)
        · obtain ⟨j, hj, hjdvd⟩ := (Prime.dvd_finsetProd_iff (hp i) _).mp hprod
          exact hpair i j (Ne.symm (Finset.ne_of_mem_erase hj))
            ((hp i).irreducible.associated_of_dvd (hp j).irreducible
              ((hp i).dvd_of_dvd_pow hjdvd))
      have hv_rest : pidAtPrimeRealVal (hp i)
          (φ (u * ∏ j ∈ Finset.univ.erase i, p j ^ k j)) = 0 :=
        (pidAtPrimeRealVal_algebraMap_eq_zero_iff (hp i) _).mpr hp_ndvd_rest
      rw [hc0_eq, map_mul, (pidAtPrimeRealVal (hp i)).map_mul, hv_rest, zero_add,
        pidAtPrimeRealVal_algebraMap_pow (hp i) (k i)]
    have hf_val_lt : ∀ t : ℕ, 1 ≤ t → t < n i →
        (((k i : ℝ) / n i * (n i - t : ℝ) : ℝ) : WithTop ℝ) <
          vᵢ (PowerSeries.coeff t (f.map φ)) := fun t ht1 htn ↦ by
      rw [PowerSeries.coeff_map, dvrRealVal_eq_pidAtPrimeRealVal (hp i)]
      exact hlt i t ht1 htn
    have hf_val_n : vᵢ (PowerSeries.coeff (n i) (f.map φ)) = 0 := by
      rw [PowerSeries.coeff_map, dvrRealVal_eq_pidAtPrimeRealVal (hp i)]
      exact han i
    have hgi_hlt : ∀ t : ℕ, 1 ≤ t → t < n i →
        (((k i : ℝ) / n i * (n i - t : ℝ) : ℝ) : WithTop ℝ) <
          vᵢ (PowerSeries.coeff t ((g i).map φ)) := by
      intro t ht1 htn
      rw [hgi_eq, PowerSeries.coeff_mul]
      refine addVal_lt_sum vᵢ (Finset.antidiagonal t)
        (fun x ↦ PowerSeries.coeff x.1 (f.map φ) * PowerSeries.coeff x.2 U) fun x hx ↦ ?_
      have hx_sum : x.1 + x.2 = t := Finset.mem_antidiagonal.mp hx
      rw [vᵢ.map_mul]
      have hU_nn : (0 : WithTop ℝ) ≤ vᵢ (PowerSeries.coeff x.2 U) := dvrRealVal_nonneg _
      rcases eq_or_ne x.1 0 with h0 | hpos
      · rw [h0, hf_val_0]
        refine lt_of_lt_of_le ?_ (add_le_add le_rfl hU_nn)
        rw [add_zero, WithTop.coe_lt_coe]
        exact div_mul_sub_lt_self (hk i) ht1 htn
      · have hx1_lt : x.1 < n i := by omega
        have hx1_le : x.1 ≤ t := by omega
        have hmono : ((k i : ℝ) / n i * (n i - t : ℝ) : ℝ) ≤
            (k i : ℝ) / n i * (n i - x.1 : ℝ) := by
          have hn_pos : (0 : ℝ) < n i := by exact_mod_cast hn i
          have hk_pos : (0 : ℝ) ≤ k i := by positivity
          have hle : (x.1 : ℝ) ≤ t := by exact_mod_cast hx1_le
          exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hk_pos hn_pos.le)
        refine lt_of_lt_of_le ((WithTop.coe_le_coe.mpr hmono).trans_lt
          (hf_val_lt x.1 (Nat.pos_of_ne_zero hpos) hx1_lt)) ?_
        simpa only [add_zero] using add_le_add le_rfl hU_nn
    have hgi_han : vᵢ (PowerSeries.coeff (n i) ((g i).map φ)) = 0 := by
      rw [hgi_eq, PowerSeries.coeff_mul]
      have hmem : (n i, 0) ∈ Finset.antidiagonal (n i) := Finset.mem_antidiagonal.mpr rfl
      rw [← Finset.add_sum_erase _ _ hmem]
      have hmain : vᵢ (PowerSeries.coeff (n i) (f.map φ) * PowerSeries.coeff 0 U) = 0 := by
        rw [vᵢ.map_mul, hf_val_n, hU_c0_val, zero_add]
      have hlt_sum : vᵢ (PowerSeries.coeff (n i) (f.map φ) * PowerSeries.coeff 0 U) <
          vᵢ (∑ x ∈ (Finset.antidiagonal (n i)).erase (n i, 0),
            PowerSeries.coeff x.1 (f.map φ) * PowerSeries.coeff x.2 U) := by
        rw [hmain, ← WithTop.coe_zero]
        refine addVal_lt_sum vᵢ _ _ fun x hx ↦ ?_
        obtain ⟨hx_ne, hx_mem⟩ := Finset.mem_erase.mp hx
        have hx_sum : x.1 + x.2 = n i := Finset.mem_antidiagonal.mp hx_mem
        have hx1_lt : x.1 < n i := by
          have : x.1 ≠ n i := fun h ↦ hx_ne (Prod.ext h (by omega))
          omega
        rw [vᵢ.map_mul]
        have hU_nn : (0 : WithTop ℝ) ≤ vᵢ (PowerSeries.coeff x.2 U) := dvrRealVal_nonneg _
        rcases eq_or_ne x.1 0 with h0 | hpos
        · rw [h0, hf_val_0]
          refine lt_of_lt_of_le ?_ (add_le_add le_rfl hU_nn)
          rw [add_zero, WithTop.coe_lt_coe]
          exact_mod_cast hk i
        · have hpos_r : (0 : ℝ) < (k i : ℝ) / n i * (n i - x.1 : ℝ) := by
            have hk_pos : (0 : ℝ) < k i := by exact_mod_cast hk i
            have hn_pos : (0 : ℝ) < n i := by exact_mod_cast hn i
            have hx_r : (x.1 : ℝ) < n i := by exact_mod_cast hx1_lt
            exact mul_pos (div_pos hk_pos hn_pos) (by linarith)
          refine lt_of_lt_of_le ((WithTop.coe_lt_coe.mpr hpos_r).trans
            (hf_val_lt x.1 (Nat.pos_of_ne_zero hpos) hx1_lt)) ?_
          simpa only [add_zero] using add_le_add le_rfl hU_nn
      rw [AddValuation.map_add_eq_of_lt_left vᵢ hlt_sum, hmain]
    let uᵢ : Rᵢ := if i = i₀ then φ u else 1
    have huᵢ : IsUnit uᵢ := by
      dsimp [uᵢ]; split_ifs
      · exact hu.map φ
      · exact isUnit_one
    have hgi_c0 : PowerSeries.constantCoeff ((g i).map φ) = uᵢ * (φ (p i)) ^ k i := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, hgc i, ← map_pow]
      dsimp only [c, uᵢ]; split_ifs
      · rw [map_mul]
      · rw [one_mul]
    have hirr_loc : Irreducible ((g i).map φ) :=
      theorem6 hπᵢ ((g i).map φ) huᵢ (hk i) hgi_c0 (hn i) hgi_han (hcop i) hgi_hlt
    have hass_gi : Associated (PowerSeries.constantCoeff (g i)) (p i ^ k i) := by
      rw [hgc i]; dsimp only [c]; split_ifs
      · obtain ⟨u_unit, rfl⟩ := hu
        exact ⟨u_unit⁻¹, by rw [mul_comm, ← mul_assoc, Units.inv_mul, one_mul]⟩
      · exact Associated.rfl
    exact lemma1 (hp i) (g i) (hk i) hass_gi hirr_loc
  have hcount : seriesFactorCount f = Fintype.card ι := by
    let s : Multiset R⟦X⟧ := Finset.univ.val.map g
    have hs_irr : ∀ q ∈ s, Irreducible q := fun q hq ↦ by
      obtain ⟨t, _, rfl⟩ := Multiset.mem_map.mp hq; exact hirr t
    have hs_prod : s.prod = f := by rw [hfg]; rfl
    rw [seriesFactorCount_eq_card_of_prod_associated hs_irr (hs_prod ▸ Associated.rfl)]
    simp [s]
  exact ⟨hf0, hf_nu, hcount, g, hirr, hfg⟩

/-- **Theorem 7 (`th:7`)**: over a PID `R`, suppose `a₀ = u ∏ᵢ pᵢ^{kᵢ}` (`|ι| ≥ 2`) with
pairwise nonassociate primes `pᵢ`, `kᵢ > 0`, and for each `i` there is `nᵢ > 0` with
`gcd(kᵢ, nᵢ) = 1`, `pᵢ^{kᵢ} ∣ a_t` for `1 ≤ t < nᵢ`, and `pᵢ ∤ a_{nᵢ}`. Then `f` is a product
of exactly `|ι|` irreducible factors in `R⟦X⟧`. -/
theorem theorem7 {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {ι : Type*} [Fintype ι] (hr : 2 ≤ Fintype.card ι) (f : R⟦X⟧)
    {u : R} (hu : IsUnit u) (p : ι → R) (k : ι → ℕ)
    (hp : ∀ i, Prime (p i)) (hpair : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
    (hk : ∀ i, 0 < k i)
    (ha0 : PowerSeries.constantCoeff f = u * ∏ i, p i ^ k i)
    (n : ι → ℕ) (hn : ∀ i, 0 < n i)
    (hdvd : ∀ (i : ι) (t : ℕ), 1 ≤ t → t < n i → p i ^ k i ∣ PowerSeries.coeff t f)
    (hndvd : ∀ i, ¬ p i ∣ PowerSeries.coeff (n i) f)
    (hcop : ∀ i, Nat.Coprime (k i) (n i)) :
    f ≠ 0 ∧ ¬ IsUnit f ∧ seriesFactorCount f = Fintype.card ι ∧
      ∃ g : ι → R⟦X⟧, (∀ i, Irreducible (g i)) ∧ f = ∏ i, g i := by
  refine theorem8 hr f hu p k hp hpair hk ha0 n hn
    (fun i ↦ (pidAtPrimeRealVal_algebraMap_eq_zero_iff (hp i) _).mpr (hndvd i)) hcop
    fun i t ht1 htn ↦ ?_
  have hle : ((k i : ℝ) : WithTop ℝ) ≤
      pidAtPrimeRealVal (hp i) (algebraMap R _ (PowerSeries.coeff t f)) :=
    (natCast_le_pidAtPrimeRealVal_iff (hp i) _ (k i)).mpr (hdvd i t ht1 htn)
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (div_mul_sub_lt_self (hk i) ht1 htn)) hle

/-- **Theorem 9 (`th:9`)**: over a PID `R`, suppose `a₀ = u ∏ᵢ pᵢ^{kᵢ}` (`|ι| ≥ 2`) with
pairwise nonassociate primes `pᵢ`, `kᵢ > 0`, and for each `j` there is `m_j ≥ 1` such that
`p_j^ℓ ∣ a_{(k_j - ℓ) m_j + i}` and `p_j^{ℓ + 1} ∤ a_{(k_j - ℓ) m_j + i}` for all `1 ≤ i ≤ m_j`,
`1 ≤ ℓ ≤ k_j`, and `p_j ∤ a_{k_j m_j + 1}`. Then `f` is a product of exactly `|ι|` irreducible
factors in `R⟦X⟧`. -/
theorem theorem9 {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {ι : Type*} [Fintype ι] (hr : 2 ≤ Fintype.card ι) (f : R⟦X⟧)
    {u : R} (hu : IsUnit u) (p : ι → R) (k : ι → ℕ)
    (hp : ∀ i, Prime (p i)) (hpair : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
    (hk : ∀ i, 0 < k i)
    (ha0 : PowerSeries.constantCoeff f = u * ∏ i, p i ^ k i)
    (m : ι → ℕ) (hm : ∀ j, 1 ≤ m j)
    (hdvd : ∀ (j : ι) (i : ℕ), 1 ≤ i → i ≤ m j → ∀ ℓ : ℕ, 1 ≤ ℓ → ℓ ≤ k j →
      p j ^ ℓ ∣ PowerSeries.coeff ((k j - ℓ) * m j + i) f ∧
        ¬ p j ^ (ℓ + 1) ∣ PowerSeries.coeff ((k j - ℓ) * m j + i) f)
    (hndvd : ∀ j, ¬ p j ∣ PowerSeries.coeff (k j * m j + 1) f) :
    f ≠ 0 ∧ ¬ IsUnit f ∧ seriesFactorCount f = Fintype.card ι ∧
      ∃ g : ι → R⟦X⟧, (∀ i, Irreducible (g i)) ∧ f = ∏ i, g i := by
  let n : ι → ℕ := fun j ↦ k j * m j + 1
  refine theorem8 hr f hu p k hp hpair hk ha0 n (fun j ↦ by dsimp [n]; omega)
    (fun j ↦ (pidAtPrimeRealVal_algebraMap_eq_zero_iff (hp j) _).mpr (hndvd j))
    (fun j ↦ coprime_mul_add_one (k j) (m j)) fun j t ht1 htn ↦ ?_
  have htn' : t < k j * m j + 1 := htn
  obtain ⟨ℓ, i, hℓ1, hℓk, hi1, him, ht_eq⟩ := index_decomp_km (hm j) ht1 htn'
  have hval_t : pidAtPrimeRealVal (hp j) (algebraMap R _ (PowerSeries.coeff t f)) =
      ((ℓ : ℝ) : WithTop ℝ) := by
    rw [pidAtPrimeRealVal_algebraMap_eq_iff, ← ht_eq]
    exact hdvd j i hi1 him ℓ hℓ1 hℓk
  rw [hval_t, WithTop.coe_lt_coe, ← ht_eq]
  dsimp only [n]
  exact (remark_theorem6_ceil_eq (hk j) (hm j) hℓ1 hℓk hi1 him).2

end MultiFactorCriteria

end Papers.arxiv_2501_05375
