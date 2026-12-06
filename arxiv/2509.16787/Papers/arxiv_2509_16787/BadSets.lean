module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Han, Moises Gomez Solis, "On the
   Ballistic Transport for limit-periodic Jacobi Matrices", arXiv:2509.16787 (v1),
   https://arxiv.org/abs/2509.16787. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16787.LastSlopeBounds
public import Papers.arxiv_2509_16787.FoldedSpectrum
public import PaperLib.Probability.AntiConcentration.LeastCommonDenom
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Floquet Bad Sets and Last–Fillman–Han–Gomez-Solis Measure Estimates

Sections 2.3 and 3 of Rui Han and Moises Gomez Solis, *On the Ballistic Transport for
limit-periodic Jacobi Matrices* (`arXiv:2509.16787v1`), proved under standard Lean axioms:
- The Floquet bad set $\mathcal{B}_{q,\varepsilon} \subseteq [0, 1)$ of phases with near-degenerate
  eigenvalues $|\lambda_{q,j}(\theta) - \lambda_{q,k}(\theta)| \le \varepsilon$ (`j < k`) and
  its Lebesgue measure.
- Jordan's inequality on $\mathbb{R}/\mathbb{Z}$: $2\|x\|_{\mathbb{T}} \le |\sin(\pi x)|$.
- Lemma 2.4: Fillman's upper bound
  $\mathrm{mes}(\mathcal{B}_{q,\varepsilon}) \le 4 e^{c_1(R) q / 2} \sqrt{\varepsilon}$ via
  Last's slope estimate and non-overlapping spectral bands.
- Theorem 3.2: the improved estimate
  $\mathrm{mes}(\mathcal{B}_{q_2,\varepsilon}) \le q_2 e^{c_1(R) q_1 / 2} \sqrt{\varepsilon}$
  for `q₁ ∣ q₂`, `q₁ ≠ q₂`, and $\gamma < \varepsilon$, together with its asymptotic form for
  exponential-class approximants.

## Main declarations

- `badSet`, `badSetMeasure`: the Floquet bad set $\mathcal{B}_{q,\varepsilon}$ and its Lebesgue
  measure on $[0, 1)$.
- `mem_badSet_iff`, `badSet_subset_Ico`, `measurableSet_badSet`, `badSetMeasure_def`,
  `badSetMeasure_nonneg`, `badSetMeasure_le_one`: measurability and basic measure bounds.
- `two_mul_torusDist_le_abs_sin_pi`: $2 \|x\|_{\mathbb{T}} \le |\sin(\pi x)|$.
- `badSetMeasure_le_last`: Lemma 2.4.
- `badSetMeasure_le_improved`, `eventually_badSetMeasure_le_improved`: Theorem 3.2 and its
  `EC(η)` asymptotic wrapper.

## Source correspondence

Corresponds to `Ballistic_paper.tex` (`arXiv:2509.16787v1`):
- Section 2.2: `badSet`, `badSetMeasure`, `measurableSet_badSet`.
- Section 2.3: `badSetMeasure_le_last`.
- Section 3 (Theorem 3.2, lines 520–554):
  `two_mul_torusDist_le_abs_sin_pi`, `badSetMeasure_le_improved`,
  `eventually_badSetMeasure_le_improved`.

## Formalization notes

None in this module; see `Papers/arxiv_2509_16787/README.md` (`## Formalization Notes`) for
paper-wide notes.
-/

public section

noncomputable section

open Filter Topology MeasureTheory
open scoped BigOperators ENNReal Real

namespace Papers.arxiv_2509_16787

/-! ### Bad Set $\mathcal{B}_{q,\varepsilon}$ and Basic Measure Properties -/

/-- The Floquet bad set $\mathcal{B}_{q,\varepsilon} = \{\theta \in [0, 1) :
\exists j < k,\, |\lambda_{q,j}(\theta) - \lambda_{q,k}(\theta)| \le \varepsilon\}$. -/
@[nolint defsWithUnderscore]
def badSet (q : ℕ) (a b : LInftyReal) (ε : ℝ) : Set ℝ :=
  {θ ∈ Set.Ico (0 : ℝ) 1 |
    ∃ j k : Fin q, j < k ∧ |floquetEigenvalue q a b θ j - floquetEigenvalue q a b θ k| ≤ ε}

/-- Lebesgue measure $\mathrm{mes}(\mathcal{B}_{q,\varepsilon})$ on $[0, 1)$. -/
@[nolint defsWithUnderscore]
def badSetMeasure (q : ℕ) (a b : LInftyReal) (ε : ℝ) : ℝ :=
  (MeasureTheory.volume (badSet q a b ε)).toReal

/-- Membership characterization for `badSet`. -/
@[simp]
lemma mem_badSet_iff (q : ℕ) (a b : LInftyReal) (ε θ : ℝ) :
    θ ∈ badSet q a b ε ↔
      θ ∈ Set.Ico (0 : ℝ) 1 ∧
        ∃ j k : Fin q, j < k ∧
          |floquetEigenvalue q a b θ j - floquetEigenvalue q a b θ k| ≤ ε := by
  rfl

/-- `badSet q a b ε` is contained in `[0, 1)`. -/
lemma badSet_subset_Ico (q : ℕ) (a b : LInftyReal) (ε : ℝ) :
    badSet q a b ε ⊆ Set.Ico (0 : ℝ) 1 :=
  fun _ h ↦ h.1

/-- Measurability of `badSet q a b ε`. -/
lemma measurableSet_badSet (q : ℕ) (a b : LInftyReal) (ε : ℝ) :
    MeasurableSet (badSet q a b ε) := by
  have heq : badSet q a b ε = Set.Ico (0 : ℝ) 1 ∩
      ⋃ (j : Fin q) (k : Fin q) (_ : j < k),
        {θ : ℝ | |floquetEigenvalue q a b θ j - floquetEigenvalue q a b θ k| ≤ ε} := by
    ext θ
    simp [badSet]
  rw [heq]
  refine measurableSet_Ico.inter (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun k ↦
    MeasurableSet.iUnion fun _ ↦ ?_)
  have hcont : Continuous (fun θ : ℝ ↦
      |floquetEigenvalue q a b θ j - floquetEigenvalue q a b θ k|) :=
    ((continuous_floquetEigenvalue q a b j).sub (continuous_floquetEigenvalue q a b k)).abs
  exact (isClosed_le hcont continuous_const).measurableSet

/-- Definitional formula for `badSetMeasure`. -/
lemma badSetMeasure_def (q : ℕ) (a b : LInftyReal) (ε : ℝ) :
    badSetMeasure q a b ε = (MeasureTheory.volume (badSet q a b ε)).toReal := by
  rfl

/-- `badSetMeasure` is nonnegative. -/
lemma badSetMeasure_nonneg (q : ℕ) (a b : LInftyReal) (ε : ℝ) :
    0 ≤ badSetMeasure q a b ε :=
  ENNReal.toReal_nonneg

/-- `badSetMeasure` is bounded above by `1`. -/
lemma badSetMeasure_le_one (q : ℕ) (a b : LInftyReal) (ε : ℝ) :
    badSetMeasure q a b ε ≤ 1 := by
  rw [badSetMeasure_def]
  have hle : volume (badSet q a b ε) ≤ volume (Set.Ico (0 : ℝ) 1) :=
    measure_mono (badSet_subset_Ico q a b ε)
  have hvol : volume (Set.Ico (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa [hvol] using hle)

/-! ### Jordan's Inequality on $\mathbb{R}/\mathbb{Z}$ -/

private lemma abs_sin_add_int_mul_pi (u : ℝ) (m : ℤ) :
    |Real.sin (u + (m : ℝ) * Real.pi)| = |Real.sin u| := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h : u + ((k + 1 : ℤ) : ℝ) * Real.pi = (u + ((k : ℤ) : ℝ) * Real.pi) + Real.pi := by
      push_cast; ring
    rw [h, Real.sin_add_pi, abs_neg]
    exact ih
  | pred k ih =>
    have h : (u + ((-k - 1 : ℤ) : ℝ) * Real.pi) + Real.pi = u + ((-k : ℤ) : ℝ) * Real.pi := by
      push_cast; ring
    have hsin := Real.sin_add_pi (u + ((-k - 1 : ℤ) : ℝ) * Real.pi)
    rw [h] at hsin
    have habs := congrArg abs hsin
    rw [abs_neg] at habs
    rw [← ih, habs]

/-- Jordan's inequality on $\mathbb{R}/\mathbb{Z}$ (`line 553`):
$2 \|x\|_{\mathbb{T}} \le |\sin(\pi x)|$ for all $x \in \mathbb{R}$. -/
theorem two_mul_torusDist_le_abs_sin_pi (x : ℝ) :
    2 * ProbabilityTheory.torusDist x ≤ |Real.sin (Real.pi * x)| := by
  let t : ℝ := x - (round x : ℝ)
  have ht_abs : |t| = ProbabilityTheory.torusDist x :=
    (ProbabilityTheory.torusDist_def x).symm
  have ht_le : |t| ≤ 1 / 2 := abs_sub_round x
  have hx : Real.pi * x = Real.pi * t + (round x : ℝ) * Real.pi := by
    dsimp only [t]; ring
  rw [hx, abs_sin_add_int_mul_pi]
  have hpi_le : Real.pi * |t| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, ht_le]
  have hsin_eq : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
    rcases le_total 0 t with ht0 | ht0
    · rw [abs_of_nonneg ht0] at hpi_le ⊢
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le ht0)
        (by linarith [Real.pi_pos, hpi_le]))
    · have hnt : 0 ≤ -t := neg_nonneg.mpr ht0
      rw [abs_of_nonpos ht0] at hpi_le ⊢
      rw [show Real.pi * t = -(Real.pi * (-t)) by ring, Real.sin_neg, abs_neg]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hnt)
        (by linarith [Real.pi_pos, hpi_le]))
  rw [hsin_eq, ← ht_abs]
  have hmul := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (abs_nonneg t)) hpi_le
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  calc 2 * |t| = 2 / Real.pi * (Real.pi * |t|) := by field_simp [hpi_ne]
    _ ≤ Real.sin (Real.pi * |t|) := hmul

private lemma torusDist_eq_self_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ProbabilityTheory.torusDist x = x := by
  have hle : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  exact (ProbabilityTheory.torusDist_eq_abs_of_abs_le_half hle).trans (abs_of_nonneg hx.1)

/-! ### Common Derivative-Barrier Bad-Set Measure Engine -/

private lemma deriv_nonneg_of_strictMonoOn_Icc {f : ℝ → ℝ}
    (hf : StrictMonoOn f (Set.Icc (0 : ℝ) (1 / 2))) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hdiff : DifferentiableAt ℝ f s) :
    0 ≤ deriv f s := by
  have htend : Tendsto (slope f s) (𝓝[>] s) (𝓝 (deriv f s)) :=
    (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).mono_left
      (nhdsWithin_mono s fun _ hx ↦ ne_of_gt hx)
  have hev : ∀ᶠ t in 𝓝[>] s, 0 ≤ slope f s t := by
    have hmem : Set.Ioo s (1 / 2) ∈ 𝓝[>] s := Ioo_mem_nhdsGT hs.2
    filter_upwards [hmem] with t ht
    rw [slope_def_field]
    have hs_mem : s ∈ Set.Icc (0 : ℝ) (1 / 2) := Set.Ioo_subset_Icc_self hs
    have ht_mem : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨(hs.1.trans ht.1).le, ht.2.le⟩
    exact div_nonneg (sub_nonneg.mpr (hf.monotoneOn hs_mem ht_mem ht.1.le))
      (sub_pos.mpr ht.1).le
  exact ge_of_tendsto htend hev

private lemma deriv_nonpos_of_strictAntiOn_Icc {f : ℝ → ℝ}
    (hf : StrictAntiOn f (Set.Icc (0 : ℝ) (1 / 2))) {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hdiff : DifferentiableAt ℝ f s) :
    deriv f s ≤ 0 := by
  have htend : Tendsto (slope f s) (𝓝[>] s) (𝓝 (deriv f s)) :=
    (hasDerivAt_iff_tendsto_slope.mp hdiff.hasDerivAt).mono_left
      (nhdsWithin_mono s fun _ hx ↦ ne_of_gt hx)
  have hev : ∀ᶠ t in 𝓝[>] s, slope f s t ≤ 0 := by
    have hmem : Set.Ioo s (1 / 2) ∈ 𝓝[>] s := Ioo_mem_nhdsGT hs.2
    filter_upwards [hmem] with t ht
    rw [slope_def_field]
    have hs_mem : s ∈ Set.Icc (0 : ℝ) (1 / 2) := Set.Ioo_subset_Icc_self hs
    have ht_mem : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨(hs.1.trans ht.1).le, ht.2.le⟩
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hf.antitoneOn hs_mem ht_mem ht.1.le)) (sub_pos.mpr ht.1).le
  exact le_of_tendsto htend hev

private lemma sin_two_pi_ne_zero_of_mem_Ioo {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    Real.sin (2 * Real.pi * s) ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hs.1])
    (by nlinarith [Real.pi_pos, hs.2])).ne'

private lemma badSet_subset_union_of_slope_bound {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hε_lt : ε < C / 16)
    (hslope : ∀ (k : Fin q) (s : ℝ), s ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      C * ProbabilityTheory.torusDist (2 * s) ≤
        |deriv (fun x : ℝ ↦ floquetEigenvalue q a b x k) s|) :
    let δ : ℝ := Real.sqrt (ε / C)
    badSet q a b ε ⊆
      Set.Icc (0 : ℝ) δ ∪ Set.Icc (1 / 2 - δ) (1 / 2 + δ) ∪ Set.Icc (1 - δ) 1 := by
  intro δ θ hθ
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos hε hC)
  have hδ_sq : C * δ ^ 2 = ε := by
    rw [Real.sq_sqrt (div_nonneg hε.le hC.le)]
    field_simp [hC.ne']
  obtain ⟨⟨hθ0, hθ1⟩, j, k, hjk, hdiff_jk⟩ := hθ
  let θ₀ : ℝ := if θ ≤ 1 / 2 then θ else 1 - θ
  have hθ₀_mem : θ₀ ∈ Set.Icc (0 : ℝ) (1 / 2) := by
    dsimp only [θ₀]
    split_ifs with hle
    · exact ⟨hθ0, hle⟩
    · exact ⟨by linarith, by linarith⟩
  have hdiff_θ₀ : |floquetEigenvalue q a b θ₀ j - floquetEigenvalue q a b θ₀ k| ≤ ε := by
    dsimp only [θ₀]
    split_ifs
    · exact hdiff_jk
    · simpa only [floquetEigenvalue_one_sub] using hdiff_jk
  have hk_sub : ∀ s : ℝ, floquetEigenvalue q a b θ₀ k - floquetEigenvalue q a b s k ≤ ε := by
    intro s
    have h1 : floquetEigenvalue q a b θ₀ k - floquetEigenvalue q a b θ₀ j ≤ ε :=
      (le_abs_self _).trans (by rw [abs_sub_comm]; exact hdiff_θ₀)
    have h2 : floquetEigenvalue q a b θ₀ j ≤ floquetEigenvalue q a b s k :=
      floquetEigenvalue_le_of_lt (b := b) hq ha hjk θ₀ s
    linarith
  have hθ₀_loc : θ₀ ≤ δ ∨ 1 / 2 - δ ≤ θ₀ := by
    rcases floquetEigenvalue_strictMono_or_strictAnti_Icc_zero_half (b := b) hq ha k with
        hmono | hanti
    · left
      let u : ℝ := min θ₀ (1 / 4)
      have hu_mem : u ∈ Set.Icc (0 : ℝ) (1 / 2) :=
        ⟨le_min hθ₀_mem.1 (by norm_num), (min_le_right _ _).trans (by norm_num)⟩
      have hu_le : u ≤ 1 / 4 := min_le_right _ _
      have hu_quad : C * u ^ 2 ≤ ε := by
        by_cases hu0 : u = 0
        · simp [hu0, hε.le]
        have hu_pos : 0 < u := lt_of_le_of_ne hu_mem.1 (Ne.symm hu0)
        let g : ℝ → ℝ := fun s ↦ floquetEigenvalue q a b s k - C * s ^ 2
        have hg_cont : ContinuousOn g (Set.Icc 0 u) :=
          ((continuous_floquetEigenvalue q a b k).sub
            (continuous_const.mul (continuous_pow 2))).continuousOn
        have hg_deriv : ∀ s ∈ interior (Set.Icc 0 u), 0 ≤ deriv g s := by
          intro s hs
          rw [interior_Icc] at hs
          have hs_oo : s ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
            ⟨hs.1, hs.2.trans_le (hu_le.trans (by norm_num))⟩
          have hsin : Real.sin (2 * Real.pi * s) ≠ 0 := sin_two_pi_ne_zero_of_mem_Ioo hs_oo
          have hd_eig : HasDerivAt (fun x ↦ floquetEigenvalue q a b x k)
              (deriv (fun x ↦ floquetEigenvalue q a b x k) s) s := by
            have hd := hasDerivAt_floquetEigenvalue (b := b) hq ha hsin k
            rw [← hd.deriv] at hd
            exact hd
          have hd_nonneg : 0 ≤ deriv (fun x ↦ floquetEigenvalue q a b x k) s :=
            deriv_nonneg_of_strictMonoOn_Icc hmono hs_oo hd_eig.differentiableAt
          have hd_sq : HasDerivAt (fun x : ℝ ↦ C * x ^ 2) (2 * C * s) s := by
            have h1 := ((hasDerivAt_pow 2 s).const_mul C)
            exact h1.congr_deriv (by ring)
          have hg_hd : HasDerivAt g
              (deriv (fun x ↦ floquetEigenvalue q a b x k) s - 2 * C * s) s :=
            hd_eig.fun_sub hd_sq
          rw [hg_hd.deriv]
          have htd : ProbabilityTheory.torusDist (2 * s) = 2 * s :=
            torusDist_eq_self_of_mem_Icc ⟨by linarith [hs.1], by linarith [hs.2, hu_le]⟩
          have hlb := hslope k s hs_oo
          rw [htd, abs_of_nonneg hd_nonneg] at hlb
          linarith
        have hg_mono : MonotoneOn g (Set.Icc 0 u) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hg_cont ?_ hg_deriv
          intro s hs
          rw [interior_Icc] at hs
          have hs_oo : s ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
            ⟨hs.1, hs.2.trans_le (hu_le.trans (by norm_num))⟩
          have hd_eig := (hasDerivAt_floquetEigenvalue (b := b) hq ha
            (sin_two_pi_ne_zero_of_mem_Ioo hs_oo) k).differentiableAt
          have hd_sq : DifferentiableAt ℝ (fun x : ℝ ↦ C * x ^ 2) s :=
            (differentiableAt_const C).fun_mul ((differentiableAt_id (𝕜 := ℝ)).pow 2)
          exact (hd_eig.fun_sub hd_sq).differentiableWithinAt
        have h0u := hg_mono ⟨le_rfl, hu_pos.le⟩ ⟨hu_pos.le, le_rfl⟩ hu_pos.le
        have hfu : floquetEigenvalue q a b u k ≤ floquetEigenvalue q a b θ₀ k :=
          hmono.monotoneOn hu_mem hθ₀_mem (min_le_left _ _)
        have hfu0 : floquetEigenvalue q a b u k - floquetEigenvalue q a b 0 k ≤ ε :=
          by linarith [hk_sub 0]
        dsimp only [g] at h0u
        norm_num at h0u
        linarith
      have hθ₀_le : θ₀ ≤ 1 / 4 := by
        by_contra hgt
        push Not at hgt
        have hu_eq : u = 1 / 4 := min_eq_right hgt.le
        rw [hu_eq] at hu_quad
        linarith [show C * (1 / 4 : ℝ) ^ 2 = C / 16 by ring]
      have hu_eq : u = θ₀ := min_eq_left hθ₀_le
      rw [hu_eq, ← hδ_sq] at hu_quad
      have hsq : θ₀ ^ 2 ≤ δ ^ 2 := le_of_mul_le_mul_left hu_quad hC
      exact le_of_sq_le_sq hsq hδ_pos.le
    · right
      let v : ℝ := max θ₀ (1 / 4)
      have hv_mem : v ∈ Set.Icc (0 : ℝ) (1 / 2) :=
        ⟨(by norm_num : (0 : ℝ) ≤ 1 / 4).trans (le_max_right _ _),
          max_le hθ₀_mem.2 (by norm_num)⟩
      have hv_ge : 1 / 4 ≤ v := le_max_right _ _
      have hv_quad : C * (1 / 2 - v) ^ 2 ≤ ε := by
        by_cases hv_half : v = 1 / 2
        · simp [hv_half, hε.le]
        have hv_lt : v < 1 / 2 := lt_of_le_of_ne hv_mem.2 hv_half
        let h : ℝ → ℝ := fun s ↦ floquetEigenvalue q a b s k - C * (1 / 2 - s) ^ 2
        have hh_cont : ContinuousOn h (Set.Icc v (1 / 2)) :=
          ((continuous_floquetEigenvalue q a b k).sub
            (continuous_const.mul ((continuous_const.sub continuous_id).pow 2))).continuousOn
        have hh_deriv : ∀ s ∈ interior (Set.Icc v (1 / 2)), deriv h s ≤ 0 := by
          intro s hs
          rw [interior_Icc] at hs
          have hs_oo : s ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
            ⟨(by norm_num : (0 : ℝ) < 1 / 4).trans_le (hv_ge.trans hs.1.le), hs.2⟩
          have hsin : Real.sin (2 * Real.pi * s) ≠ 0 := sin_two_pi_ne_zero_of_mem_Ioo hs_oo
          have hd_eig : HasDerivAt (fun x ↦ floquetEigenvalue q a b x k)
              (deriv (fun x ↦ floquetEigenvalue q a b x k) s) s := by
            have hd := hasDerivAt_floquetEigenvalue (b := b) hq ha hsin k
            rw [← hd.deriv] at hd
            exact hd
          have hd_nonpos : deriv (fun x ↦ floquetEigenvalue q a b x k) s ≤ 0 :=
            deriv_nonpos_of_strictAntiOn_Icc hanti hs_oo hd_eig.differentiableAt
          have hd_sq : HasDerivAt (fun x : ℝ ↦ C * (1 / 2 - x) ^ 2) (-2 * C * (1 / 2 - s)) s := by
            have hlin : HasDerivAt (fun x : ℝ ↦ 1 / 2 - x) (-1) s :=
              (hasDerivAt_id s).const_sub (1 / 2 : ℝ)
            have h1 := (((hasDerivAt_pow 2 (1 / 2 - s)).comp s hlin).const_mul C)
            exact h1.congr_deriv (by ring)
          have hh_hd : HasDerivAt h
              (deriv (fun x ↦ floquetEigenvalue q a b x k) s - -2 * C * (1 / 2 - s)) s :=
            hd_eig.fun_sub hd_sq
          rw [hh_hd.deriv]
          have h12s : 2 * s = -(1 - 2 * s) + ((1 : ℤ) : ℝ) := by push_cast; ring
          have htd : ProbabilityTheory.torusDist (2 * s) = 2 * (1 / 2 - s) := by
            rw [h12s, ProbabilityTheory.torusDist_add_int, ProbabilityTheory.torusDist_neg,
              torusDist_eq_self_of_mem_Icc ⟨by linarith [hs.2], by linarith [hs.1, hv_ge]⟩]
            ring
          have hlb := hslope k s hs_oo
          rw [htd, abs_of_nonpos hd_nonpos] at hlb
          linarith
        have hh_anti : AntitoneOn h (Set.Icc v (1 / 2)) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc v (1 / 2)) hh_cont ?_ hh_deriv
          intro s hs
          rw [interior_Icc] at hs
          have hs_oo : s ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
            ⟨(by norm_num : (0 : ℝ) < 1 / 4).trans_le (hv_ge.trans hs.1.le), hs.2⟩
          have hd_eig := (hasDerivAt_floquetEigenvalue (b := b) hq ha
            (sin_two_pi_ne_zero_of_mem_Ioo hs_oo) k).differentiableAt
          have hdiff_sq : DifferentiableAt ℝ (fun x : ℝ ↦ C * (1 / 2 - x) ^ 2) s :=
            (differentiableAt_const C).fun_mul
              (((differentiableAt_const (1 / 2 : ℝ)).fun_sub differentiableAt_id).pow 2)
          exact (hd_eig.fun_sub hdiff_sq).differentiableWithinAt
        have hv12 := hh_anti ⟨le_rfl, hv_lt.le⟩ ⟨hv_lt.le, le_rfl⟩ hv_lt.le
        have hfv : floquetEigenvalue q a b v k ≤ floquetEigenvalue q a b θ₀ k :=
          hanti.antitoneOn hθ₀_mem hv_mem (le_max_left _ _)
        have hfv12 : floquetEigenvalue q a b v k - floquetEigenvalue q a b (1 / 2) k ≤ ε :=
          by linarith [hk_sub (1 / 2)]
        dsimp only [h] at hv12
        norm_num at hv12
        linarith
      have hθ₀_ge : 1 / 4 ≤ θ₀ := by
        by_contra hlt
        push Not at hlt
        have hv_eq : v = 1 / 4 := max_eq_right hlt.le
        rw [hv_eq] at hv_quad
        linarith [show C * (1 / 2 - 1 / 4 : ℝ) ^ 2 = C / 16 by ring]
      have hv_eq : v = θ₀ := max_eq_left hθ₀_ge
      rw [hv_eq, ← hδ_sq] at hv_quad
      have hsq : (1 / 2 - θ₀) ^ 2 ≤ δ ^ 2 := le_of_mul_le_mul_left hv_quad hC
      have hsub_le : 1 / 2 - θ₀ ≤ δ := le_of_sq_le_sq hsq hδ_pos.le
      linarith
  rcases hθ₀_loc with h1 | h2
  · by_cases hle : θ ≤ 1 / 2
    · left; left
      have hθ_eq : θ₀ = θ := ite_eq_left_iff.mpr (fun h ↦ absurd hle h)
      exact ⟨hθ0, hθ_eq ▸ h1⟩
    · right
      have hθ_eq : θ₀ = 1 - θ := ite_eq_right_iff.mpr (fun h ↦ absurd h hle)
      rw [hθ_eq] at h1
      exact ⟨by linarith, hθ1.le⟩
  · left; right
    by_cases hle : θ ≤ 1 / 2
    · have hθ_eq : θ₀ = θ := ite_eq_left_iff.mpr (fun h ↦ absurd hle h)
      rw [hθ_eq] at h2
      exact ⟨h2, by linarith⟩
    · have hθ_eq : θ₀ = 1 - θ := ite_eq_right_iff.mpr (fun h ↦ absurd h hle)
      rw [hθ_eq] at h2
      exact ⟨by linarith, by linarith⟩

private lemma badSetMeasure_le_four_mul_sqrt {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hε_lt : ε < C / 16)
    (hslope : ∀ (k : Fin q) (s : ℝ), s ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      C * ProbabilityTheory.torusDist (2 * s) ≤
        |deriv (fun x : ℝ ↦ floquetEigenvalue q a b x k) s|) :
    badSetMeasure q a b ε ≤ 4 * Real.sqrt (ε / C) := by
  let δ : ℝ := Real.sqrt (ε / C)
  have hδ : 0 ≤ δ := Real.sqrt_nonneg _
  have hsub := badSet_subset_union_of_slope_bound hq ha hC hε hε_lt hslope
  have hvol_le : volume (badSet q a b ε) ≤
      volume (Set.Icc (0 : ℝ) δ) + volume (Set.Icc (1 / 2 - δ) (1 / 2 + δ)) +
        volume (Set.Icc (1 - δ) 1) := by
    calc volume (badSet q a b ε)
        ≤ volume (Set.Icc (0 : ℝ) δ ∪ Set.Icc (1 / 2 - δ) (1 / 2 + δ) ∪
            Set.Icc (1 - δ) 1) := measure_mono hsub
      _ ≤ volume (Set.Icc (0 : ℝ) δ ∪ Set.Icc (1 / 2 - δ) (1 / 2 + δ)) +
            volume (Set.Icc (1 - δ) 1) := measure_union_le _ _
      _ ≤ volume (Set.Icc (0 : ℝ) δ) + volume (Set.Icc (1 / 2 - δ) (1 / 2 + δ)) +
            volume (Set.Icc (1 - δ) 1) := add_le_add (measure_union_le _ _) le_rfl
  have hvol1 : volume (Set.Icc (0 : ℝ) δ) = ENNReal.ofReal δ := by
    rw [Real.volume_Icc, sub_zero]
  have hvol2 : volume (Set.Icc (1 / 2 - δ) (1 / 2 + δ)) = ENNReal.ofReal (2 * δ) := by
    rw [Real.volume_Icc]
    congr 1; ring
  have hvol3 : volume (Set.Icc (1 - δ) 1) = ENNReal.ofReal δ := by
    rw [Real.volume_Icc]
    congr 1; ring
  rw [hvol1, hvol2, hvol3, ← ENNReal.ofReal_add hδ (by linarith),
    ← ENNReal.ofReal_add (by linarith) hδ] at hvol_le
  have hsum : δ + 2 * δ + δ = 4 * δ := by ring
  rw [hsum] at hvol_le
  rw [badSetMeasure_def]
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) hvol_le

/-! ### Lemma 2.4 -/

/-- Fillman's bad-set measure bound using Last's slope estimate:
$\mathrm{mes}(\mathcal{B}_{q,\varepsilon}) \le 4 e^{c_1(R) q / 2} \sqrt{\varepsilon}$. -/
theorem badSetMeasure_le_last {q : ℕ} {R : ℝ} {a b : LInftyReal}
    (hR : isPeriodicRBounded q R a b) {ε : ℝ} (hε : 0 < ε) :
    badSetMeasure q a b ε ≤ 4 * Real.exp (c1Last R * (q : ℝ) / 2) * Real.sqrt ε := by
  by_cases hbig : 1 ≤ 4 * Real.exp (c1Last R * (q : ℝ) / 2) * Real.sqrt ε
  · exact (badSetMeasure_le_one q a b ε).trans hbig
  push Not at hbig
  have hR_pos : 0 < R := hR.1.1
  have hq : 0 < q := hR.2.1
  have ha : ∀ n : ℤ, 0 < a n := fun n ↦ lt_of_lt_of_le (by positivity) (hR.1.2 n).1
  let C : ℝ := 2 * Real.exp (-c1Last R * (q : ℝ))
  have hC : 0 < C := by positivity
  have hε_lt : ε < C / 16 := by
    have hsq : (4 * Real.exp (c1Last R * (q : ℝ) / 2) * Real.sqrt ε) ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ hbig (by positivity) (by norm_num)
    have hsq_eq : (4 * Real.exp (c1Last R * (q : ℝ) / 2) * Real.sqrt ε) ^ 2 =
        16 * Real.exp (c1Last R * (q : ℝ)) * ε := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hε.le, ← Real.exp_nat_mul]
      push_cast
      ring_nf
    rw [hsq_eq, one_pow] at hsq
    have hexp_pos : 0 < Real.exp (c1Last R * (q : ℝ)) := Real.exp_pos _
    have hexp_neg : Real.exp (-c1Last R * (q : ℝ)) = (Real.exp (c1Last R * (q : ℝ)))⁻¹ := by
      rw [neg_mul, Real.exp_neg]
    dsimp only [C]
    rw [hexp_neg]
    nlinarith [mul_inv_cancel₀ hexp_pos.ne']
  have hslope : ∀ (k : Fin q) (s : ℝ), s ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      C * ProbabilityTheory.torusDist (2 * s) ≤
        |deriv (fun x : ℝ ↦ floquetEigenvalue q a b x k) s| := by
    intro k s _
    have hlast := abs_deriv_floquetEigenvalue_ge_last hR s k
    have hjor := two_mul_torusDist_le_abs_sin_pi (2 * s)
    rw [show Real.pi * (2 * s) = 2 * Real.pi * s by ring] at hjor
    dsimp only [C]
    calc 2 * Real.exp (-c1Last R * (q : ℝ)) * ProbabilityTheory.torusDist (2 * s)
        = Real.exp (-c1Last R * (q : ℝ)) *
            (2 * ProbabilityTheory.torusDist (2 * s)) := by ring
      _ ≤ Real.exp (-c1Last R * (q : ℝ)) * |Real.sin (2 * Real.pi * s)| :=
          mul_le_mul_of_nonneg_left hjor (Real.exp_pos _).le
      _ ≤ |deriv (fun x : ℝ ↦ floquetEigenvalue q a b x k) s| := hlast
  have hmeas := badSetMeasure_le_four_mul_sqrt hq ha hC hε hε_lt hslope
  have hsqrt_le : Real.sqrt (ε / C) ≤ Real.exp (c1Last R * (q : ℝ) / 2) * Real.sqrt ε := by
    have hdiv : ε / C = (1 / 2 : ℝ) * (Real.exp (c1Last R * (q : ℝ) / 2) * Real.sqrt ε) ^ 2 := by
      dsimp only [C]
      rw [mul_pow, Real.sq_sqrt hε.le, ← Real.exp_nat_mul]
      push_cast
      have hexp : Real.exp (-c1Last R * (q : ℝ)) = (Real.exp (c1Last R * (q : ℝ)))⁻¹ := by
        rw [neg_mul, Real.exp_neg]
      rw [hexp, show (2 : ℝ) * (c1Last R * (q : ℝ) / 2) = c1Last R * (q : ℝ) by ring]
      field_simp [(Real.exp_pos (c1Last R * (q : ℝ))).ne']
    rw [hdiv, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have hle1 : Real.sqrt (1 / 2 : ℝ) ≤ 1 := by
      rw [Real.sqrt_le_one]
      norm_num
    nlinarith [show 0 ≤ Real.exp (c1Last R * (q : ℝ) / 2) * Real.sqrt ε by positivity]
  calc badSetMeasure q a b ε ≤ 4 * Real.sqrt (ε / C) := hmeas
    _ ≤ 4 * (Real.exp (c1Last R * (q : ℝ) / 2) * Real.sqrt ε) := by gcongr
    _ = 4 * Real.exp (c1Last R * (q : ℝ) / 2) * Real.sqrt ε := by ring

/-! ### Theorem 3.2 -/

private lemma floquetEigenvalue_congr_period {q q' : ℕ} (hq : q = q') (a b : LInftyReal)
    (θ : ℝ) (k : Fin q) :
    floquetEigenvalue q a b θ k = floquetEigenvalue q' a b θ (k.cast hq) := by
  subst hq; rfl

private lemma sin_two_pi_folded_ne_zero' {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {ℓ : ℕ} (hℓ : 0 < ℓ) (r : Fin ℓ) :
    Real.sin (2 * Real.pi * ((s + (r.1 : ℝ)) / (ℓ : ℝ))) ≠ 0 := by
  intro hsin
  rw [Real.sin_eq_zero_iff] at hsin
  rcases hsin with ⟨z, hz⟩
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  have h1 : (s + (r.1 : ℝ)) / (ℓ : ℝ) = (z : ℝ) / 2 :=
    mul_left_cancel₀ hpi (by rw [← hz]; ring)
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  have h2s : 2 * s = ((z * (ℓ : ℤ) - 2 * (r.1 : ℤ) : ℤ) : ℝ) := by
    field_simp [hℓ_ne] at h1
    push_cast; linarith
  have hgt_r : (0 : ℝ) < ((z * (ℓ : ℤ) - 2 * (r.1 : ℤ) : ℤ) : ℝ) := by linarith [hs.1]
  have hlt_r : ((z * (ℓ : ℤ) - 2 * (r.1 : ℤ) : ℤ) : ℝ) < 1 := by linarith [hs.2]
  have hgt : (0 : ℤ) < z * (ℓ : ℤ) - 2 * (r.1 : ℤ) := by exact_mod_cast hgt_r
  have hlt : z * (ℓ : ℤ) - 2 * (r.1 : ℤ) < 1 := by exact_mod_cast hlt_r
  omega

/-- Improved bad-set measure bound:
for `q₁ ∣ q₂` with `q₁ ≠ q₂`, `(a₁, b₁) ∈ 𝓙_{q₁}(R)`, `(a₂, b₂)` `q₂`-periodic with
$\|\mathfrak{J}_{a_2,b_2} - \mathfrak{J}_{a_1,b_1}\| \le \gamma < \varepsilon$,
$\mathrm{mes}(\mathcal{B}_{q_2,\varepsilon}) \le q_2 e^{c_1(R) q_1 / 2} \sqrt{\varepsilon}$. -/
theorem badSetMeasure_le_improved {q₁ q₂ : ℕ} {R γ ε : ℝ} {a₁ b₁ a₂ b₂ : LInftyReal}
    (hR₁ : isPeriodicRBounded q₁ R a₁ b₁) (hp₂ : isPeriodic q₂ a₂ b₂)
    (hdvd : q₁ ∣ q₂) (hne : q₁ ≠ q₂)
    (hdist : ‖JacobiOperator.jacobiOperator a₂ b₂ - JacobiOperator.jacobiOperator a₁ b₁‖ ≤ γ)
    (hγ0 : 0 ≤ γ) (hγε : γ < ε) :
    badSetMeasure q₂ a₂ b₂ ε ≤ (q₂ : ℝ) * Real.exp (c1Last R * (q₁ : ℝ) / 2) * Real.sqrt ε := by
  have hε : 0 < ε := hγ0.trans_lt hγε
  by_cases hbig : 1 ≤ (q₂ : ℝ) * Real.exp (c1Last R * (q₁ : ℝ) / 2) * Real.sqrt ε
  · exact (badSetMeasure_le_one q₂ a₂ b₂ ε).trans hbig
  push Not at hbig
  have hR_pos : 0 < R := hR₁.1.1
  have hq₁ : 0 < q₁ := hR₁.2.1
  have hq₂ : 0 < q₂ := hp₂.1
  have ha₁ : ∀ n : ℤ, 0 < a₁ n := fun n ↦ lt_of_lt_of_le (by positivity) (hR₁.1.2 n).1
  let ℓ : ℕ := q₂ / q₁
  have hq₂_eq : q₂ = ℓ * q₁ := (Nat.div_mul_cancel hdvd).symm
  have hℓ_gt : 1 < ℓ := by
    by_contra hle
    have hℓ_le : ℓ ≤ 1 := Nat.le_of_not_lt hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hℓ_le with h0 | h1
    · rw [h0, zero_mul] at hq₂_eq
      exact hq₂.ne' hq₂_eq
    · rw [h1, one_mul] at hq₂_eq
      exact hne hq₂_eq.symm
  have hℓ : 0 < ℓ := Nat.zero_lt_of_lt hℓ_gt
  have hsub : badSet q₂ a₂ b₂ ε ⊆ badSet q₂ a₁ b₁ (3 * ε) := by
    intro θ hθ
    obtain ⟨hθIco, j, k, hjk, hdiff⟩ := hθ
    refine ⟨hθIco, j, k, hjk, ?_⟩
    have hj := abs_floquetEigenvalue_sub_le_of_telescoping hR₁.2 hp₂ hdvd hdist θ j
    have hk := abs_floquetEigenvalue_sub_le_of_telescoping hR₁.2 hp₂ hdvd hdist θ k
    have hsplit : floquetEigenvalue q₂ a₁ b₁ θ j - floquetEigenvalue q₂ a₁ b₁ θ k =
        (floquetEigenvalue q₂ a₁ b₁ θ j - floquetEigenvalue q₂ a₂ b₂ θ j) +
        ((floquetEigenvalue q₂ a₂ b₂ θ j - floquetEigenvalue q₂ a₂ b₂ θ k) +
         (floquetEigenvalue q₂ a₂ b₂ θ k - floquetEigenvalue q₂ a₁ b₁ θ k)) := by ring
    calc |floquetEigenvalue q₂ a₁ b₁ θ j - floquetEigenvalue q₂ a₁ b₁ θ k|
        ≤ |floquetEigenvalue q₂ a₁ b₁ θ j - floquetEigenvalue q₂ a₂ b₂ θ j| +
          |(floquetEigenvalue q₂ a₂ b₂ θ j - floquetEigenvalue q₂ a₂ b₂ θ k) +
           (floquetEigenvalue q₂ a₂ b₂ θ k - floquetEigenvalue q₂ a₁ b₁ θ k)| := by
            rw [hsplit]; exact abs_add_le _ _
      _ ≤ |floquetEigenvalue q₂ a₁ b₁ θ j - floquetEigenvalue q₂ a₂ b₂ θ j| +
          (|floquetEigenvalue q₂ a₂ b₂ θ j - floquetEigenvalue q₂ a₂ b₂ θ k| +
           |floquetEigenvalue q₂ a₂ b₂ θ k - floquetEigenvalue q₂ a₁ b₁ θ k|) := by
            gcongr; exact abs_add_le _ _
      _ ≤ γ + (ε + γ) := by
            rw [abs_sub_comm (floquetEigenvalue q₂ a₂ b₂ θ k)]
            gcongr
      _ ≤ 3 * ε := by linarith
  have hℓ_le_q₂ : (ℓ : ℝ) ≤ (q₂ : ℝ) := by
    have hq₁_one : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁
    have hmul : (q₂ : ℝ) = (ℓ : ℝ) * (q₁ : ℝ) := by exact_mod_cast hq₂_eq
    nlinarith
  have hℓ_bound : (ℓ : ℝ) * Real.exp (c1Last R * (q₁ : ℝ) / 2) * Real.sqrt ε < 1 := by
    have hpos : 0 ≤ Real.exp (c1Last R * (q₁ : ℝ) / 2) * Real.sqrt ε := by positivity
    calc (ℓ : ℝ) * Real.exp (c1Last R * (q₁ : ℝ) / 2) * Real.sqrt ε
        = (ℓ : ℝ) * (Real.exp (c1Last R * (q₁ : ℝ) / 2) * Real.sqrt ε) := by ring
      _ ≤ (q₂ : ℝ) * (Real.exp (c1Last R * (q₁ : ℝ) / 2) * Real.sqrt ε) :=
          mul_le_mul_of_nonneg_right hℓ_le_q₂ hpos
      _ = (q₂ : ℝ) * Real.exp (c1Last R * (q₁ : ℝ) / 2) * Real.sqrt ε := by ring
      _ < 1 := hbig
  let C : ℝ := (48 / (ℓ : ℝ) ^ 2) * Real.exp (-c1Last R * (q₁ : ℝ))
  have hC : 0 < C := by positivity
  have h3ε_lt : 3 * ε < C / 16 := by
    have hsq : ((ℓ : ℝ) * Real.exp (c1Last R * (q₁ : ℝ) / 2) * Real.sqrt ε) ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ hℓ_bound (by positivity) (by norm_num)
    have hsq_eq : ((ℓ : ℝ) * Real.exp (c1Last R * (q₁ : ℝ) / 2) * Real.sqrt ε) ^ 2 =
        (ℓ : ℝ) ^ 2 * Real.exp (c1Last R * (q₁ : ℝ)) * ε := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hε.le, ← Real.exp_nat_mul]
      push_cast
      ring_nf
    rw [hsq_eq, one_pow] at hsq
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) ^ 2 := by positivity
    have hexp_pos : 0 < Real.exp (c1Last R * (q₁ : ℝ)) := Real.exp_pos _
    have hinv : ε < ((ℓ : ℝ) ^ 2)⁻¹ * Real.exp (-c1Last R * (q₁ : ℝ)) := by
      rw [neg_mul, Real.exp_neg, ← mul_inv, ← one_div, lt_div_iff₀ (mul_pos hℓ_pos hexp_pos)]
      nlinarith
    have hC16 : C / 16 = 3 * (((ℓ : ℝ) ^ 2)⁻¹ * Real.exp (-c1Last R * (q₁ : ℝ))) := by
      dsimp only [C]; ring
    linarith
  have hslope : ∀ (k : Fin q₂) (s : ℝ), s ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      C * ProbabilityTheory.torusDist (2 * s) ≤
        |deriv (fun x : ℝ ↦ floquetEigenvalue q₂ a₁ b₁ x k) s| := by
    intro k s hs
    obtain ⟨r, m, hbr⟩ := exists_folded_branch_eq_on_Icc hR₁.2 ha₁ hℓ (k.cast hq₂_eq)
    have hfn_eq : Set.EqOn (fun x : ℝ ↦ floquetEigenvalue q₂ a₁ b₁ x k)
        (fun x : ℝ ↦ floquetEigenvalue q₁ a₁ b₁ ((x + (r.1 : ℝ)) / (ℓ : ℝ)) m)
        (Set.Ioo (0 : ℝ) (1 / 2)) := by
      intro x hx
      dsimp only
      rw [floquetEigenvalue_congr_period hq₂_eq a₁ b₁ x k]
      exact hbr x (Set.Ioo_subset_Icc_self hx)
    have hev_eq : (fun x : ℝ ↦ floquetEigenvalue q₂ a₁ b₁ x k) =ᶠ[𝓝 s]
        (fun x : ℝ ↦ floquetEigenvalue q₁ a₁ b₁ ((x + (r.1 : ℝ)) / (ℓ : ℝ)) m) :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) hfn_eq
    let y : ℝ := (s + (r.1 : ℝ)) / (ℓ : ℝ)
    have hsin_y : Real.sin (2 * Real.pi * y) ≠ 0 := sin_two_pi_folded_ne_zero' hs hℓ r
    have hd_y := hasDerivAt_floquetEigenvalue (b := b₁) hq₁ ha₁ hsin_y m
    have hd_arg : HasDerivAt (fun x : ℝ ↦ (x + (r.1 : ℝ)) / (ℓ : ℝ)) (ℓ : ℝ)⁻¹ s := by
      simpa using ((hasDerivAt_id s).add_const (r.1 : ℝ)).div_const (ℓ : ℝ)
    have hd_comp : HasDerivAt
        (fun x : ℝ ↦ floquetEigenvalue q₁ a₁ b₁ ((x + (r.1 : ℝ)) / (ℓ : ℝ)) m)
        (deriv (fun t ↦ floquetEigenvalue q₁ a₁ b₁ t m) y * (ℓ : ℝ)⁻¹) s := by
      have hd_y' : HasDerivAt (fun t ↦ floquetEigenvalue q₁ a₁ b₁ t m)
          (deriv (fun t ↦ floquetEigenvalue q₁ a₁ b₁ t m) y) y := by
        rw [hd_y.deriv]; exact hd_y
      exact hd_y'.comp s hd_arg
    have hderiv_eq : deriv (fun x : ℝ ↦ floquetEigenvalue q₂ a₁ b₁ x k) s =
        deriv (fun t ↦ floquetEigenvalue q₁ a₁ b₁ t m) y * (ℓ : ℝ)⁻¹ := by
      rw [hev_eq.deriv_eq, hd_comp.deriv]
    have hsharp := abs_deriv_floquetEigenvalue_ge_sharp hR₁ y m
    have hjor := two_mul_torusDist_le_abs_sin_pi (2 * y)
    rw [show Real.pi * (2 * y) = 2 * Real.pi * y by ring] at hjor
    have htorus : ProbabilityTheory.torusDist (2 * s) ≤
        (ℓ : ℝ) * ProbabilityTheory.torusDist (2 * y) := by
      have harg_eq : ((ℓ : ℤ) : ℝ) * (2 * y) = 2 * s + ((2 * (r.1 : ℤ) : ℤ) : ℝ) := by
        dsimp only [y]
        have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
        push_cast
        field_simp [hℓ_ne]
      have h1 : ProbabilityTheory.torusDist (((ℓ : ℤ) : ℝ) * (2 * y)) ≤
          |(ℓ : ℝ)| * ProbabilityTheory.torusDist (2 * y) := by
        calc ProbabilityTheory.torusDist (((ℓ : ℤ) : ℝ) * (2 * y))
            ≤ |((ℓ : ℤ) : ℝ) * (2 * y) - (((ℓ : ℤ) * round (2 * y) : ℤ) : ℝ)| :=
              ProbabilityTheory.torusDist_le_abs_sub_int _ _
          _ = |((ℓ : ℤ) : ℝ) * (2 * y - (round (2 * y) : ℝ))| := by
              push_cast; ring_nf
          _ = |(ℓ : ℝ)| * ProbabilityTheory.torusDist (2 * y) := by
              rw [abs_mul, ProbabilityTheory.torusDist_def]; rfl
      rw [harg_eq, ProbabilityTheory.torusDist_add_int] at h1
      simpa using h1
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
    have htorus_div :
        (ℓ : ℝ)⁻¹ * ProbabilityTheory.torusDist (2 * s) ≤
          ProbabilityTheory.torusDist (2 * y) := by
      rw [inv_mul_le_iff₀ hℓ_pos]
      exact htorus
    have hconst : (48 : ℝ) ≤ 8 * Real.pi * Real.exp (6 * (q₁ : ℝ)) := by
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hq₁_one : (1 : ℝ) ≤ (q₁ : ℝ) := by exact_mod_cast hq₁
      have hexp6 : (7 : ℝ) ≤ Real.exp (6 * (q₁ : ℝ)) := by
        calc (7 : ℝ) = 6 + 1 := by norm_num
          _ ≤ 6 * (q₁ : ℝ) + 1 := by linarith
          _ ≤ Real.exp (6 * (q₁ : ℝ)) := Real.add_one_le_exp _
      nlinarith
    have habs_eq : |deriv (fun x : ℝ ↦ floquetEigenvalue q₂ a₁ b₁ x k) s| =
        |deriv (fun t ↦ floquetEigenvalue q₁ a₁ b₁ t m) y| * (ℓ : ℝ)⁻¹ := by
      rw [hderiv_eq, abs_mul, abs_of_pos (inv_pos.mpr hℓ_pos)]
    rw [habs_eq]
    calc C * ProbabilityTheory.torusDist (2 * s)
        = (48 : ℝ) * ((ℓ : ℝ)⁻¹ * (ℓ : ℝ)⁻¹ * Real.exp (-c1Last R * (q₁ : ℝ)) *
            ProbabilityTheory.torusDist (2 * s)) := by dsimp only [C]; ring
      _ ≤ (8 * Real.pi * Real.exp (6 * (q₁ : ℝ))) *
            ((ℓ : ℝ)⁻¹ * (ℓ : ℝ)⁻¹ * Real.exp (-c1Last R * (q₁ : ℝ)) *
              ProbabilityTheory.torusDist (2 * s)) :=
          mul_le_mul_of_nonneg_right hconst
            (by have := ProbabilityTheory.torusDist_nonneg (2 * s); positivity)
      _ = (4 * Real.pi * Real.exp (6 * (q₁ : ℝ)) * Real.exp (-c1Last R * (q₁ : ℝ)) *
            (2 * ((ℓ : ℝ)⁻¹ * ProbabilityTheory.torusDist (2 * s)))) * (ℓ : ℝ)⁻¹ := by ring
      _ ≤ (4 * Real.pi * Real.exp (6 * (q₁ : ℝ)) * Real.exp (-c1Last R * (q₁ : ℝ)) *
            (2 * ProbabilityTheory.torusDist (2 * y))) * (ℓ : ℝ)⁻¹ := by
          gcongr
      _ ≤ (4 * Real.pi * Real.exp (6 * (q₁ : ℝ)) * Real.exp (-c1Last R * (q₁ : ℝ)) *
            |Real.sin (2 * Real.pi * y)|) * (ℓ : ℝ)⁻¹ := by
          gcongr
      _ ≤ |deriv (fun t ↦ floquetEigenvalue q₁ a₁ b₁ t m) y| * (ℓ : ℝ)⁻¹ := by
          gcongr
  have hmeas_a1 : badSetMeasure q₂ a₁ b₁ (3 * ε) ≤ 4 * Real.sqrt ((3 * ε) / C) :=
    badSetMeasure_le_four_mul_sqrt hq₂ ha₁ hC (by positivity) h3ε_lt hslope
  have hmeas_le : badSetMeasure q₂ a₂ b₂ ε ≤ badSetMeasure q₂ a₁ b₁ (3 * ε) := by
    simp only [badSetMeasure_def]
    exact ENNReal.toReal_mono (by
      have h1 : volume (badSet q₂ a₁ b₁ (3 * ε)) ≤ volume (Set.Ico (0 : ℝ) 1) :=
        measure_mono (badSet_subset_Ico q₂ a₁ b₁ (3 * ε))
      have h2 : volume (Set.Ico (0 : ℝ) 1) = 1 := by
        rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one]
      exact (h1.trans_eq h2).trans_lt ENNReal.one_lt_top |>.ne) (measure_mono hsub)
  have hsqrt_eq : 4 * Real.sqrt ((3 * ε) / C) =
      (ℓ : ℝ) * Real.exp (c1Last R * (q₁ : ℝ) / 2) * Real.sqrt ε := by
    have hdiv : (3 * ε) / C =
        ((1 / 4 : ℝ) * (ℓ : ℝ) * Real.exp (c1Last R * (q₁ : ℝ) / 2) * Real.sqrt ε) ^ 2 := by
      dsimp only [C]
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hε.le, ← Real.exp_nat_mul]
      push_cast
      have hexp : Real.exp (-c1Last R * (q₁ : ℝ)) = (Real.exp (c1Last R * (q₁ : ℝ)))⁻¹ := by
        rw [neg_mul, Real.exp_neg]
      rw [hexp, show (2 : ℝ) * (c1Last R * (q₁ : ℝ) / 2) = c1Last R * (q₁ : ℝ) by ring]
      have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
      field_simp [hℓ_ne, (Real.exp_pos (c1Last R * (q₁ : ℝ))).ne']
      ring
    rw [hdiv, Real.sqrt_sq (by positivity)]
    ring
  calc badSetMeasure q₂ a₂ b₂ ε
      ≤ badSetMeasure q₂ a₁ b₁ (3 * ε) := hmeas_le
    _ ≤ 4 * Real.sqrt ((3 * ε) / C) := hmeas_a1
    _ = (ℓ : ℝ) * Real.exp (c1Last R * (q₁ : ℝ) / 2) * Real.sqrt ε := hsqrt_eq
    _ ≤ (q₂ : ℝ) * Real.exp (c1Last R * (q₁ : ℝ) / 2) * Real.sqrt ε := by
        have hpos : 0 ≤ Real.exp (c1Last R * (q₁ : ℝ) / 2) * Real.sqrt ε := by positivity
        rw [mul_assoc, mul_assoc (q₂ : ℝ)]
        exact mul_le_mul_of_nonneg_right hℓ_le_q₂ hpos

/-- Asymptotic form of Theorem 3.2 for
exponential-class approximants: eventually for all `n` and all `ε > γ_{n+1}`,
$\mathrm{mes}(\mathcal{B}_{q_{n+1},\varepsilon}) \le
q_{n+1} e^{c_1(R) q_n / 2} \sqrt{\varepsilon}$. -/
theorem eventually_badSetMeasure_le_improved {η R : ℝ} {a b : LInftyReal}
    {q : ℕ → ℕ} {aPer bPer : ℕ → LInftyReal} (hη : 0 < η)
    (hq : ∀ n : ℕ, isPeriodic (q n) (aPer n) (bPer n) ∧ q n ∣ q (n + 1) ∧ q n ≠ q (n + 1))
    (hR : ∀ᶠ n : ℕ in atTop, isPeriodicRBounded (q n) R (aPer n) (bPer n))
    (hlim : Tendsto (fun n : ℕ ↦ (q (n + 1) : ℝ) ^ 3 * Real.exp (η * (q n : ℝ)) *
      ‖JacobiOperator.jacobiOperator a b - JacobiOperator.jacobiOperator (aPer n) (bPer n)‖)
      atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ ε : ℝ, gammaSeq η q n < ε →
      badSetMeasure (q (n + 1)) (aPer (n + 1)) (bPer (n + 1)) ε ≤
        (q (n + 1) : ℝ) * Real.exp (c1Last R * (q n : ℝ) / 2) * Real.sqrt ε := by
  filter_upwards [hR, norm_telescopingJacobiTerm_le hη hq hlim] with n hn_R hn_norm ε hγε
  rw [telescopingJacobiTerm_succ] at hn_norm
  rw [← gammaSeq_def] at hn_norm
  exact badSetMeasure_le_improved hn_R (hq (n + 1)).1 (hq n).2.1 (hq n).2.2 hn_norm
    (gammaSeq_pos η q n (hq (n + 1)).1.1).le hγε

end Papers.arxiv_2509_16787
