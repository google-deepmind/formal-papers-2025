module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Shuixin Fang, Tao Zhou, "Deep
   random difference method for high-dimensional quasilinear parabolic partial differential
   equations", arXiv:2506.20308 (v2), https://arxiv.org/abs/2506.20308v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20308.Assumptions
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.DirectionList

/-!
# Moment Bounds and Anisotropic `C^{2,4}` Regularity Helpers (`arXiv:2506.20308v2`)

This module formalizes reusable convexity, noise-moment, shifted-integrability, and anisotropic
`C^{2,4}` chain-rule estimates for Appendix A.1 of `arXiv:2506.20308v2` under standard Lean axioms.
These bounds support the local truncation error analysis (`Theorem 1` and `Corollary 2`) in
`LocalTruncation.lean`.

## Main declarations

- `Papers.arxiv_2506_20308.one_le_mpvConst`, `add_two_rpow_le_mpvConst`,
  `add_three_rpow_le_mpvConst`, `sum_abs_quad_prod_sq_eq_norm_pow_eight`, `one_le_noiseConstCxi`:
  convexity and noise-moment identities from `(eq_defSmu)` and `(eq_defCxi)`.
- `Papers.arxiv_2506_20308.PolyGrowthAssumptions.integrable_norm_noise_rpow`,
  `PolyGrowthAssumptions.noiseConstCxi_eq`,
  `PolyGrowthAssumptions.integral_norm_noise_pow_four_le`,
  `PolyGrowthAssumptions.integral_norm_noise_pow_four_mul_rpow_le`: moment bounds under
  `PolyGrowthAssumptions`.
- `Papers.arxiv_2506_20308.iteratedDeriv_spatial_line_one_zero`,
  `iteratedDeriv_spatial_line_two_zero`, `iteratedDeriv_spatial_line_three_zero`,
  `abs_iteratedDeriv_spatial_line_four_le`: spatial line-slice Taylor derivatives and fourth-order
  multi-index bound.
- `Papers.arxiv_2506_20308.IsC24On.hasDerivAt_time_space_line`,
  `IsC24On.abs_deriv_time_space_slope_le`, `IsC24On.abs_deriv_trace_hessian_line_le`: joint
  time-space chain-rule bounds for `R_2` and `R_3` on `IsC24On`.
- `Papers.arxiv_2506_20308.PolyGrowthAssumptions.integrable_shifted_v_pointwise`,
  `PolyGrowthAssumptions.integrable_shifted_v`, `PolyGrowthAssumptions.integrable_shifted_v_self`:
  Bochner integrability of random-difference shifted test functions.

## Source correspondence

- Assumption `assum_polygrow` and equations `(eq_lgrow_mu)`–`(eq_finite_moment)`
  (`manuscript_r1.tex:1536-1550`).
- Proof step `(i)`–`(iii)` derivative and moment estimates `(eq_defSmu)`, `(eq_defCxi)`,
  `(eq_estI1)`, `(eq_estI2)`, `(eq_PVPs)`, `(eq_estR2)`, `(eq_estR3)`
  (`manuscript_r1.tex:1606-1680`).

## Formalization Notes

Multi-index derivative sums use the repaired index set `multiIndexSet24`; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2506_20308

open MeasureTheory
open scoped Matrix.Norms.Frobenius Nat

/-! ### Convexity, Polynomial-Growth, and Noise Moment Helpers -/

section MomentHelpers

private lemma integrable_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {ℙ : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ℙ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) ℙ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero Ω ℝ ℙ
  | cons a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ Finset.cons a s ha, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω from funext fun _ ↦ Finset.sum_cons _]
    exact (hf a (Finset.mem_cons_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_sum_finset {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {ℙ : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) ℙ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂ℙ = ∑ i ∈ s, ∫ ω, f i ω ∂ℙ := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrest := integrable_sum_finset s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    rw [show (fun ω ↦ ∑ i ∈ Finset.cons a s ha, f i ω) =
        fun ω ↦ f a ω + ∑ i ∈ s, f i ω from funext fun _ ↦ Finset.sum_cons _,
      Finset.sum_cons, integral_add (hf a (Finset.mem_cons_self a s)) hrest,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-- Lower bound `1 ≤ M_{p_v}` for the convexity constant from Eq. (99). -/
theorem one_le_mpvConst (pv : ℝ) : 1 ≤ mpvConst pv := by
  rw [mpvConst_apply]; exact le_max_left 1 _

private lemma add_two_rpow_le_subadditive {a b pv : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpv0 : 0 < pv) (hpv1 : pv ≤ 1) : (a + b) ^ pv ≤ a ^ pv + b ^ pv := by
  by_cases hab : a + b = 0
  · simp [show a = 0 by linarith, show b = 0 by linarith, Real.zero_rpow hpv0.ne']
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab)
    have hpos_p : 0 < (a + b) ^ pv := Real.rpow_pos_of_pos hpos pv
    have hpart : ∀ c : ℝ, 0 ≤ c → c ≤ a + b → c / (a + b) ≤ (c / (a + b)) ^ pv := by
      intro c hc hcle
      by_cases hc0 : c = 0
      · simp [hc0, Real.zero_rpow hpv0.ne']
      · exact (Real.rpow_one _).symm.le.trans (Real.rpow_le_rpow_of_exponent_ge
          (div_pos (lt_of_le_of_ne hc (Ne.symm hc0)) hpos) ((div_le_one hpos).mpr hcle) hpv1)
    have hsum : 1 ≤ (a ^ pv + b ^ pv) / (a + b) ^ pv := by
      calc (1 : ℝ) = a / (a + b) + b / (a + b) := by rw [← add_div, div_self hpos.ne']
        _ ≤ (a / (a + b)) ^ pv + (b / (a + b)) ^ pv :=
          add_le_add (hpart a ha (by linarith)) (hpart b hb (by linarith))
        _ = (a ^ pv + b ^ pv) / (a + b) ^ pv := by
          rw [Real.div_rpow ha hpos.le, Real.div_rpow hb hpos.le, add_div]
    exact ((le_div_iff₀ hpos_p).mp hsum).trans_eq' (one_mul _)

/-- Two-term `p_v`-power inequality `(a + b)^{p_v} ≤ M_{p_v} (a^{p_v} + b^{p_v})`. -/
theorem add_two_rpow_le_mpvConst {a b pv : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hpv : 0 ≤ pv) :
    (a + b) ^ pv ≤ mpvConst pv * (a ^ pv + b ^ pv) := by
  rcases eq_or_lt_of_le hpv with rfl | hpv0
  · simp only [Real.rpow_zero]; linarith [one_le_mpvConst 0]
  · rcases le_or_gt pv 1 with hpv1 | hpv1
    · have hsub := add_two_rpow_le_subadditive ha hb hpv0 hpv1
      have hnn : 0 ≤ a ^ pv + b ^ pv := by positivity
      nlinarith [one_le_mpvConst pv]
    · have hmid := (convexOn_rpow hpv1.le).2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hmid
      rw [show (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 by ring,
        Real.div_rpow (add_nonneg ha hb) (by norm_num : (0 : ℝ) ≤ 2)] at hmid
      have h2pos : 0 < (2 : ℝ) ^ pv := Real.rpow_pos_of_pos (by norm_num) pv
      have hmul := mul_le_mul_of_nonneg_left hmid h2pos.le
      rw [mul_div_cancel₀ _ h2pos.ne'] at hmul
      have hpow : (2 : ℝ) ^ pv * (1 / 2) = (2 : ℝ) ^ (pv - 1) := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring
      have h23 : (2 : ℝ) ^ (pv - 1) ≤ mpvConst pv := by
        rw [mpvConst_apply]
        exact (Real.rpow_le_rpow (by norm_num) (by norm_num) (by linarith)).trans (le_max_right 1 _)
      calc (a + b) ^ pv ≤ (2 : ℝ) ^ pv * (1 / 2 * a ^ pv + 1 / 2 * b ^ pv) := hmul
        _ = ((2 : ℝ) ^ pv * (1 / 2)) * (a ^ pv + b ^ pv) := by ring
        _ = (2 : ℝ) ^ (pv - 1) * (a ^ pv + b ^ pv) := by rw [hpow]
        _ ≤ mpvConst pv * (a ^ pv + b ^ pv) := mul_le_mul_of_nonneg_right h23 (by positivity)

/-- Three-term `p_v`-power inequality `(a + b + c)^{p_v} ≤ M_{p_v} (a^{p_v} + b^{p_v} + c^{p_v})`
from Eq. (99). -/
theorem add_three_rpow_le_mpvConst {a b c pv : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hpv : 0 ≤ pv) : (a + b + c) ^ pv ≤ mpvConst pv * (a ^ pv + b ^ pv + c ^ pv) := by
  rcases eq_or_lt_of_le hpv with rfl | hpv0
  · simp only [Real.rpow_zero]; linarith [one_le_mpvConst 0]
  · rcases le_or_gt pv 1 with hpv1 | hpv1
    · have h12 := add_two_rpow_le_subadditive ha hb hpv0 hpv1
      have h123 := add_two_rpow_le_subadditive (add_nonneg ha hb) hc hpv0 hpv1
      have hnn : 0 ≤ a ^ pv + b ^ pv + c ^ pv := by positivity
      nlinarith [one_le_mpvConst pv]
    · have hconv := convexOn_rpow hpv1.le
      have hmid := hconv.2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have htri := hconv.2 (Set.mem_Ici.mpr (by positivity : 0 ≤ (1 / 2 : ℝ) * a + (1 / 2) * b))
        (Set.mem_Ici.mpr hc) (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num)
      simp only [smul_eq_mul] at hmid htri
      have hcomb : ((a + b + c) / 3) ^ pv ≤ (1 / 3 : ℝ) * (a ^ pv + b ^ pv + c ^ pv) := by
        rw [show (a + b + c) / 3 = (2 / 3 : ℝ) * ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) +
            (1 / 3 : ℝ) * c by ring]
        linarith
      rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 3)] at hcomb
      have h3pos : 0 < (3 : ℝ) ^ pv := Real.rpow_pos_of_pos (by norm_num) pv
      have hmul := mul_le_mul_of_nonneg_left hcomb h3pos.le
      rw [mul_div_cancel₀ _ h3pos.ne'] at hmul
      have hpow : (3 : ℝ) ^ pv * (1 / 3) = (3 : ℝ) ^ (pv - 1) := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one]; ring
      have h3le : (3 : ℝ) ^ (pv - 1) ≤ mpvConst pv := by
        rw [mpvConst_apply]; exact le_max_right 1 _
      calc (a + b + c) ^ pv ≤ (3 : ℝ) ^ pv * ((1 / 3 : ℝ) * (a ^ pv + b ^ pv + c ^ pv)) := hmul
        _ = ((3 : ℝ) ^ pv * (1 / 3)) * (a ^ pv + b ^ pv + c ^ pv) := by ring
        _ = (3 : ℝ) ^ (pv - 1) * (a ^ pv + b ^ pv + c ^ pv) := by rw [hpow]
        _ ≤ mpvConst pv * (a ^ pv + b ^ pv + c ^ pv) :=
          mul_le_mul_of_nonneg_right h3le (by positivity)

/-- Exact fourth-tensor Euclidean norm identity
`∑_{i,j,k,l=1}^q |z_i z_j z_k z_l|^2 = ‖z‖^8`. -/
theorem sum_abs_quad_prod_sq_eq_norm_pow_eight {q : ℕ} (z : EuclideanSpace ℝ (Fin q)) :
    (∑ i : Fin q, ∑ j : Fin q, ∑ k : Fin q, ∑ l : Fin q,
      |z i * z j * z k * z l| ^ 2) = ‖z‖ ^ 8 := by
  set S := ∑ i : Fin q, (z i) ^ 2
  have hsq : ‖z‖ ^ 2 = S := by
    rw [EuclideanSpace.norm_sq_eq]; simp [S, Real.norm_eq_abs, sq_abs]
  have hentry : ∀ i j k l : Fin q,
      |z i * z j * z k * z l| ^ 2 = (z i) ^ 2 * ((z j) ^ 2 * ((z k) ^ 2 * (z l) ^ 2)) := by
    intro i j k l; rw [sq_abs]; ring
  simp_rw [hentry, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [show ‖z‖ ^ 8 = (‖z‖ ^ 2) ^ 4 by ring, hsq]; ring

/-- Lower bound `1 ≤ C_ξ` for the noise constant from Eq. (101). -/
theorem one_le_noiseConstCxi {Ω : Type*} [MeasurableSpace Ω] {q : ℕ}
    (ℙ : Measure Ω) (ξ : Ω → EuclideanSpace ℝ (Fin q)) (pv : ℝ) :
    1 ≤ noiseConstCxi ℙ ξ pv := by
  rw [noiseConstCxi_def]
  have h1 : 0 ≤ Real.sqrt (∫ ω, ‖ξ ω‖ ^ (2 * pv) ∂ℙ) := by positivity
  have h2 : 0 ≤ Real.sqrt (∑ i : Fin q, ∑ j : Fin q, ∑ k : Fin q, ∑ l : Fin q,
      ∫ ω, |ξ ω i * ξ ω j * ξ ω k * ξ ω l| ^ 2 ∂ℙ) := by positivity
  nlinarith

private lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    {f g : Ω → ℝ} (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) ℙ)
    (hg2 : Integrable (fun ω ↦ (g ω) ^ 2) ℙ) (hfg : Integrable (fun ω ↦ f ω * g ω) ℙ) :
    ∫ ω, f ω * g ω ∂ℙ ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂ℙ) * Real.sqrt (∫ ω, (g ω) ^ 2 ∂ℙ) := by
  set A := ∫ ω, (f ω) ^ 2 ∂ℙ
  set B := ∫ ω, (g ω) ^ 2 ∂ℙ
  set I := ∫ ω, f ω * g ω ∂ℙ
  have hA : 0 ≤ A := integral_nonneg fun ω ↦ sq_nonneg (f ω)
  have hB : 0 ≤ B := integral_nonneg fun ω ↦ sq_nonneg (g ω)
  have hquad : ∀ s : ℝ, 0 ≤ A - 2 * s * I + s ^ 2 * B := fun s ↦ by
    have hnn : 0 ≤ ∫ ω, ((f ω - s * g ω) ^ 2) ∂ℙ := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : Integrable (fun ω ↦ (f ω) ^ 2 - 2 * s * (f ω * g ω)) ℙ :=
      hf2.sub (hfg.const_mul (2 * s))
    have h2 : Integrable (fun ω ↦ s ^ 2 * (g ω) ^ 2) ℙ := hg2.const_mul (s ^ 2)
    have heq : ∫ ω, ((f ω - s * g ω) ^ 2) ∂ℙ = A - 2 * s * I + s ^ 2 * B := by
      calc ∫ ω, ((f ω - s * g ω) ^ 2) ∂ℙ
          = ∫ ω, (((f ω) ^ 2 - 2 * s * (f ω * g ω)) + s ^ 2 * (g ω) ^ 2) ∂ℙ :=
            integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
        _ = (∫ ω, ((f ω) ^ 2 - 2 * s * (f ω * g ω)) ∂ℙ) + ∫ ω, s ^ 2 * (g ω) ^ 2 ∂ℙ :=
            integral_add h1 h2
        _ = A - 2 * s * I + s ^ 2 * B := by
            rw [integral_sub hf2 (hfg.const_mul (2 * s)), integral_const_mul, integral_const_mul]
    linarith
  rcases eq_or_lt_of_le hB with hB0 | hBpos
  · rw [← hB0, Real.sqrt_zero, mul_zero]
    by_contra! hIpos
    have hspec := hquad ((A + 1) / (2 * I))
    rw [← hB0, mul_zero, add_zero, show 2 * ((A + 1) / (2 * I)) * I = A + 1 by
      field_simp [hIpos.ne']] at hspec
    linarith
  · have hmul := mul_le_mul_of_nonneg_right (hquad (I / B)) hB
    rw [zero_mul, show (A - 2 * (I / B) * I + (I / B) ^ 2 * B) * B = A * B - I ^ 2 by
      field_simp [hBpos.ne']; ring] at hmul
    have hsq : I ^ 2 ≤ (Real.sqrt A * Real.sqrt B) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hB]; linarith
    exact (le_abs_self I).trans
      ((sq_le_sq₀ (abs_nonneg I) (by positivity)).mp (by simpa [sq_abs] using hsq))

private lemma norm_rpow_le_sum_coord_rpow {q : ℕ} (z : EuclideanSpace ℝ (Fin q))
    {m : ℝ} (hm : 0 < m) : ‖z‖ ^ m ≤ (Real.sqrt (q : ℝ)) ^ m * ∑ i : Fin q, |z i| ^ m := by
  by_cases hq : q = 0
  · subst hq; simp [Subsingleton.elim z 0, Real.zero_rpow hm.ne']
  · have : Nonempty (Fin q) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hq)
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_max_image Finset.univ (fun i : Fin q ↦ |z i|) Finset.univ_nonempty
    have hnorm_sq : ‖z‖ ^ 2 ≤ (Real.sqrt (q : ℝ) * |z i₀|) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
      calc ∑ i : Fin q, ‖z i‖ ^ 2 = ∑ i : Fin q, |z i| ^ 2 := by simp [Real.norm_eq_abs]
        _ ≤ ∑ _ : Fin q, |z i₀| ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hi₀ i (Finset.mem_univ i)) 2
        _ = (q : ℝ) * |z i₀| ^ 2 := by simp
    have hle : ‖z‖ ≤ Real.sqrt (q : ℝ) * |z i₀| :=
      (sq_le_sq₀ (norm_nonneg z) (by positivity)).mp hnorm_sq
    calc ‖z‖ ^ m ≤ (Real.sqrt (q : ℝ) * |z i₀|) ^ m := Real.rpow_le_rpow (norm_nonneg z) hle hm.le
      _ = (Real.sqrt (q : ℝ)) ^ m * |z i₀| ^ m := Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _)
      _ ≤ (Real.sqrt (q : ℝ)) ^ m * ∑ i : Fin q, |z i| ^ m :=
        mul_le_mul_of_nonneg_left (Finset.single_le_sum
          (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) m) (Finset.mem_univ i₀)) (by positivity)

section PolyGrowthNoise

variable {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
  {ℙ : Measure Ω} {ξ : Ω → EuclideanSpace ℝ (Fin q)}
  {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
  {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
  {T : ℝ} {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Cg pμ pσ pv : ℝ}

/-- Under `PolyGrowthAssumptions`, `‖ξ‖^r` is `ℙ`-integrable for every `0 ≤ r ≤ \bar{m}`. -/
theorem PolyGrowthAssumptions.integrable_norm_noise_rpow
    (hAssum : PolyGrowthAssumptions ℙ ξ μ σ T v vHat Cg pμ pσ pv)
    {r : ℝ} (hr0 : 0 ≤ r) (hr_le : r ≤ momentOrderBarM pv) :
    Integrable (fun ω ↦ ‖ξ ω‖ ^ r) ℙ := by
  have : IsProbabilityMeasure ℙ := hAssum.rdm_noise.isProb
  let barM := momentOrderBarM pv
  have hbarM_pos : 0 < barM := by
    have h8 : (8 : ℝ) ≤ barM := by dsimp [barM]; rw [momentOrderBarM_apply]; exact le_max_right _ 8
    linarith
  have hdom : Integrable
      (fun ω ↦ 1 + (Real.sqrt (q : ℝ)) ^ barM * ∑ i : Fin q, |ξ ω i| ^ barM) ℙ :=
    (integrable_const 1).add
      ((integrable_sum_finset Finset.univ fun i _ ↦ hAssum.integrable_barM i).const_mul _)
  refine hdom.mono' (hAssum.rdm_noise.measurable_ξ.norm.pow_const r).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)]
  have h1 : ‖ξ ω‖ ^ r ≤ 1 + ‖ξ ω‖ ^ barM := by
    rcases le_or_gt ‖ξ ω‖ 1 with hle1 | hgt1
    · linarith [Real.rpow_le_one (norm_nonneg _) hle1 hr0,
        Real.rpow_nonneg (norm_nonneg (ξ ω)) barM]
    · linarith [Real.rpow_le_rpow_of_exponent_le hgt1.le hr_le]
  linarith [norm_rpow_le_sum_coord_rpow (ξ ω) hbarM_pos]

/-- Under `PolyGrowthAssumptions`, the quadruple mixed-moment sum in `noiseConstCxi` collapses to
`∫ ω, ‖ξ ω‖^8 ∂ℙ`. -/
theorem PolyGrowthAssumptions.noiseConstCxi_eq
    (hAssum : PolyGrowthAssumptions ℙ ξ μ σ T v vHat Cg pμ pσ pv) :
    noiseConstCxi ℙ ξ pv =
      (1 + Real.sqrt (∫ ω, ‖ξ ω‖ ^ (2 * pv) ∂ℙ)) *
        (1 + Real.sqrt (∫ ω, ‖ξ ω‖ ^ (8 : ℕ) ∂ℙ)) := by
  have hint8 : Integrable (fun ω ↦ ‖ξ ω‖ ^ (8 : ℕ)) ℙ := by
    simpa [Real.rpow_natCast] using hAssum.integrable_norm_noise_rpow (r := 8) (by norm_num)
      (by rw [momentOrderBarM_apply]; exact le_max_right _ 8)
  have hint_prod : ∀ i j k l : Fin q,
      Integrable (fun ω ↦ |ξ ω i * ξ ω j * ξ ω k * ξ ω l| ^ 2) ℙ := fun i j k l ↦ by
    have hmc : ∀ m : Fin q, Measurable fun ω ↦ ξ ω m := fun m ↦
      (EuclideanSpace.proj m).continuous.measurable.comp hAssum.rdm_noise.measurable_ξ
    have hmeas : Measurable fun ω ↦ |ξ ω i * ξ ω j * ξ ω k * ξ ω l| ^ 2 :=
      (continuous_pow 2).measurable.comp (continuous_abs.measurable.comp
        ((((hmc i).mul (hmc j)).mul (hmc k)).mul (hmc l)))
    refine hint8.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hc : ∀ m : Fin q, |ξ ω m| ≤ ‖ξ ω‖ := fun m ↦ by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (ξ ω) m
    have hprod : |ξ ω i * ξ ω j * ξ ω k * ξ ω l| ≤ ‖ξ ω‖ ^ 4 := by
      rw [abs_mul, abs_mul, abs_mul, show ‖ξ ω‖ ^ 4 = ‖ξ ω‖ * ‖ξ ω‖ * ‖ξ ω‖ * ‖ξ ω‖ by ring]
      gcongr <;> exact hc _
    calc |ξ ω i * ξ ω j * ξ ω k * ξ ω l| ^ 2 ≤ (‖ξ ω‖ ^ 4) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hprod 2
      _ = ‖ξ ω‖ ^ 8 := by ring
  rw [noiseConstCxi_def]; congr 3
  calc (∑ i : Fin q, ∑ j : Fin q, ∑ k : Fin q, ∑ l : Fin q,
          ∫ ω, |ξ ω i * ξ ω j * ξ ω k * ξ ω l| ^ 2 ∂ℙ)
      = ∫ ω, (∑ i : Fin q, ∑ j : Fin q, ∑ k : Fin q, ∑ l : Fin q,
          |ξ ω i * ξ ω j * ξ ω k * ξ ω l| ^ 2) ∂ℙ := by
        simp_rw [← integral_sum_finset Finset.univ (fun l _ ↦ hint_prod _ _ _ l)]
        simp_rw [← integral_sum_finset Finset.univ (fun k _ ↦
          integrable_sum_finset Finset.univ fun l _ ↦ hint_prod _ _ k l)]
        simp_rw [← integral_sum_finset Finset.univ (fun j _ ↦
          integrable_sum_finset Finset.univ fun k _ ↦
            integrable_sum_finset Finset.univ fun l _ ↦ hint_prod _ j k l)]
        rw [← integral_sum_finset Finset.univ (fun i _ ↦
          integrable_sum_finset Finset.univ fun j _ ↦
            integrable_sum_finset Finset.univ fun k _ ↦
              integrable_sum_finset Finset.univ fun l _ ↦ hint_prod i j k l)]
    _ = ∫ ω, ‖ξ ω‖ ^ (8 : ℕ) ∂ℙ := by simp_rw [sum_abs_quad_prod_sq_eq_norm_pow_eight]

/-- Cauchy-Schwarz fourth-moment bound `𝔼[‖ξ‖^4] ≤ \sqrt{𝔼[‖ξ‖^8]}`. -/
theorem PolyGrowthAssumptions.integral_norm_noise_pow_four_le_sqrt
    (hAssum : PolyGrowthAssumptions ℙ ξ μ σ T v vHat Cg pμ pσ pv) :
    ∫ ω, ‖ξ ω‖ ^ (4 : ℕ) ∂ℙ ≤ Real.sqrt (∫ ω, ‖ξ ω‖ ^ (8 : ℕ) ∂ℙ) := by
  have : IsProbabilityMeasure ℙ := hAssum.rdm_noise.isProb
  have hint4 : Integrable (fun ω ↦ ‖ξ ω‖ ^ (4 : ℕ)) ℙ := by
    simpa [Real.rpow_natCast] using hAssum.integrable_norm_noise_rpow (r := 4) (by norm_num)
      (by rw [momentOrderBarM_apply]; exact le_trans (by norm_num) (le_max_right _ 8))
  have hint8 : Integrable (fun ω ↦ (‖ξ ω‖ ^ (4 : ℕ)) ^ 2) ℙ := by
    simpa [Real.rpow_natCast, show ∀ x : ℝ, (x ^ 4) ^ 2 = x ^ 8 by intro x; ring] using
      hAssum.integrable_norm_noise_rpow (r := 8) (by norm_num)
        (by rw [momentOrderBarM_apply]; exact le_max_right _ 8)
  have hcs := integral_mul_le_sqrt_mul_sqrt ℙ (f := fun ω ↦ ‖ξ ω‖ ^ (4 : ℕ))
    (g := fun _ ↦ (1 : ℝ)) hint8 (by simp) (by simpa using hint4)
  simpa [show ∀ x : ℝ, (x ^ 4) ^ 2 = x ^ 8 by intro x; ring] using hcs

/-- Fourth-moment bound `𝔼[‖ξ‖^4] ≤ C_ξ`. -/
theorem PolyGrowthAssumptions.integral_norm_noise_pow_four_le
    (hAssum : PolyGrowthAssumptions ℙ ξ μ σ T v vHat Cg pμ pσ pv) :
    ∫ ω, ‖ξ ω‖ ^ (4 : ℕ) ∂ℙ ≤ noiseConstCxi ℙ ξ pv := by
  refine hAssum.integral_norm_noise_pow_four_le_sqrt.trans ?_
  rw [hAssum.noiseConstCxi_eq]
  have h1 : 0 ≤ Real.sqrt (∫ ω, ‖ξ ω‖ ^ (2 * pv) ∂ℙ) := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt (∫ ω, ‖ξ ω‖ ^ (8 : ℕ) ∂ℙ) := Real.sqrt_nonneg _
  nlinarith

/-- Cauchy-Schwarz mixed-moment bound
`𝔼[‖ξ‖^4 ‖ξ‖^{p_v}] ≤ \sqrt{𝔼[‖ξ‖^8]} \sqrt{𝔼[‖ξ‖^{2 p_v}]}`. -/
theorem PolyGrowthAssumptions.integral_norm_noise_pow_four_mul_rpow_le_sqrt
    (hAssum : PolyGrowthAssumptions ℙ ξ μ σ T v vHat Cg pμ pσ pv) :
    ∫ ω, ‖ξ ω‖ ^ (4 : ℕ) * ‖ξ ω‖ ^ pv ∂ℙ ≤
      Real.sqrt (∫ ω, ‖ξ ω‖ ^ (8 : ℕ) ∂ℙ) * Real.sqrt (∫ ω, ‖ξ ω‖ ^ (2 * pv) ∂ℙ) := by
  have hpv := hAssum.pv_nonneg
  have hint8 : Integrable (fun ω ↦ (‖ξ ω‖ ^ (4 : ℕ)) ^ 2) ℙ := by
    simpa [Real.rpow_natCast, show ∀ x : ℝ, (x ^ 4) ^ 2 = x ^ 8 by intro x; ring] using
      hAssum.integrable_norm_noise_rpow (r := 8) (by norm_num)
        (by rw [momentOrderBarM_apply]; exact le_max_right _ 8)
  have h2pv_eq : ∀ ω, (‖ξ ω‖ ^ pv) ^ (2 : ℕ) = ‖ξ ω‖ ^ (2 * pv) := fun ω ↦ by
    rw [← Real.rpow_natCast (‖ξ ω‖ ^ pv) 2, ← Real.rpow_mul (norm_nonneg _)]
    congr 1; push_cast; ring
  have hint2pv : Integrable (fun ω ↦ (‖ξ ω‖ ^ pv) ^ (2 : ℕ)) ℙ := by
    simp_rw [h2pv_eq]
    exact hAssum.integrable_norm_noise_rpow (by positivity)
      (by rw [momentOrderBarM_apply]; exact le_max_left _ 8)
  have h4pv_eq : ∀ ω, ‖ξ ω‖ ^ (4 : ℕ) * ‖ξ ω‖ ^ pv = ‖ξ ω‖ ^ ((4 : ℝ) + pv) := fun ω ↦ by
    rcases eq_or_lt_of_le (norm_nonneg (ξ ω)) with h0 | hpos
    · rw [← h0, zero_pow (by norm_num), zero_mul, Real.zero_rpow (by linarith)]
    · rw [← Real.rpow_natCast ‖ξ ω‖ 4, ← Real.rpow_add hpos]; norm_num
  have hint_prod : Integrable (fun ω ↦ ‖ξ ω‖ ^ (4 : ℕ) * ‖ξ ω‖ ^ pv) ℙ := by
    simp_rw [h4pv_eq]
    exact hAssum.integrable_norm_noise_rpow (by linarith) (by
      rw [momentOrderBarM_apply]; linarith [le_max_left (2 * pv) 8, le_max_right (2 * pv) 8])
  simpa [show ∀ x : ℝ, (x ^ 4) ^ 2 = x ^ 8 by intro x; ring, h2pv_eq] using
    integral_mul_le_sqrt_mul_sqrt ℙ hint8 hint2pv hint_prod

/-- Mixed-moment bound `𝔼[‖ξ‖^4 ‖ξ‖^{p_v}] ≤ C_ξ`. -/
theorem PolyGrowthAssumptions.integral_norm_noise_pow_four_mul_rpow_le
    (hAssum : PolyGrowthAssumptions ℙ ξ μ σ T v vHat Cg pμ pσ pv) :
    ∫ ω, ‖ξ ω‖ ^ (4 : ℕ) * ‖ξ ω‖ ^ pv ∂ℙ ≤ noiseConstCxi ℙ ξ pv := by
  refine hAssum.integral_norm_noise_pow_four_mul_rpow_le_sqrt.trans ?_
  rw [hAssum.noiseConstCxi_eq]
  have h1 : 0 ≤ Real.sqrt (∫ ω, ‖ξ ω‖ ^ (2 * pv) ∂ℙ) := Real.sqrt_nonneg _
  have h2 : 0 ≤ Real.sqrt (∫ ω, ‖ξ ω‖ ^ (8 : ℕ) ∂ℙ) := Real.sqrt_nonneg _
  nlinarith

end PolyGrowthNoise

end MomentHelpers

/-! ### Multi-Index Partial Derivatives, Symmetry, and Shifted Integrability -/

section MultiIndexHelpers

private noncomputable def spatialDirList {d : ℕ} (β : Fin d → ℕ) :
    List (EuclideanSpace ℝ (Fin d)) :=
  (List.finRange d).flatMap fun i ↦ List.replicate (β i) (EuclideanSpace.single i 1)

private lemma spatialPartial_iterate_eq_iteratedFDerivAlong {d : ℕ} (i : Fin d) :
    ∀ (m : ℕ) (g : EuclideanSpace ℝ (Fin d) → ℝ),
      (spatialPartial i)^[m] g =
        TauCeti.iteratedFDerivAlong ℝ (List.replicate m (EuclideanSpace.single i 1)) g
  | 0, g => by simp [TauCeti.iteratedFDerivAlong_nil]
  | m + 1, g => by
    rw [Function.iterate_succ_apply', List.replicate_succ, TauCeti.iteratedFDerivAlong_cons,
      spatialPartial_iterate_eq_iteratedFDerivAlong i m g, spatialPartial_def]

private lemma fin_foldr_eq_iteratedFDerivAlong_aux :
    ∀ (k : ℕ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (dirs : Fin k → List E) (w : E → ℝ),
      Fin.foldr k (fun i g ↦ TauCeti.iteratedFDerivAlong ℝ (dirs i) g) w =
        TauCeti.iteratedFDerivAlong ℝ ((List.finRange k).flatMap dirs) w
  | 0, _, _, _, dirs, w => by simp [Fin.foldr_zero, TauCeti.iteratedFDerivAlong_nil]
  | k + 1, _, _, _, dirs, w => by
    rw [Fin.foldr_succ, List.finRange_succ, List.flatMap_cons, List.flatMap_map,
      TauCeti.iteratedFDerivAlong_append,
      fin_foldr_eq_iteratedFDerivAlong_aux k (fun i ↦ dirs i.succ) w]

private lemma iteratedSpatialPartial_eq_iteratedFDerivAlong {d : ℕ} (β : Fin d → ℕ)
    (w : EuclideanSpace ℝ (Fin d) → ℝ) :
    iteratedSpatialPartial β w = TauCeti.iteratedFDerivAlong ℝ (spatialDirList β) w := by
  rw [iteratedSpatialPartial_def]; simp_rw [spatialPartial_iterate_eq_iteratedFDerivAlong]
  exact fin_foldr_eq_iteratedFDerivAlong_aux d _ w

private def tupleMultiIndex {d k : ℕ} (j : Fin k → Fin d) : Fin d → ℕ :=
  fun i ↦ (Finset.univ.filter fun r : Fin k ↦ j r = i).card

private lemma sum_tupleMultiIndex {d k : ℕ} (j : Fin k → Fin d) :
    ∑ i : Fin d, tupleMultiIndex j i = k := by
  simp only [tupleMultiIndex]
  simpa using (Finset.card_eq_sum_card_fiberwise (f := j) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)).symm

private lemma mem_multiIndexSet24_tupleMultiIndex {d a₀ k : ℕ} (ha₀ : a₀ ≤ 2) (hk4 : k ≤ 4)
    (hpos : 1 ≤ a₀ + k) (j : Fin k → Fin d) :
    (a₀, tupleMultiIndex j) ∈ multiIndexSet24 d := by
  rw [mem_multiIndexSet24_iff, sum_tupleMultiIndex]; omega

private lemma count_flatMap_finRange_replicate {d : ℕ} (β : Fin d → ℕ) (a : Fin d) :
    List.count a ((List.finRange d).flatMap fun i ↦ List.replicate (β i) i) = β a := by
  have h : ∀ l : List (Fin d), l.Nodup →
      List.count a (l.flatMap fun i ↦ List.replicate (β i) i) =
        if a ∈ l then β a else 0 := by
    intro l hl; induction l with
    | nil => simp
    | cons b bs ih =>
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons, List.count_append, List.count_replicate, ih hl.2]
      by_cases hab : b = a
      · subst hab; simp [hl.1]
      · simp [hab, Ne.symm hab]
  simpa [List.mem_finRange a] using h (List.finRange d) (List.nodup_finRange d)

private lemma perm_ofFn_finRange_replicate {d k : ℕ} (j : Fin k → Fin d) :
    (List.ofFn j).Perm
      ((List.finRange d).flatMap fun i ↦ List.replicate (tupleMultiIndex j i) i) := by
  rw [List.perm_iff_count]; intro a
  rw [count_flatMap_finRange_replicate, List.count_ofFn]; simp only [tupleMultiIndex]

private lemma perm_ofFn_spatialDirList {d k : ℕ} (j : Fin k → Fin d) :
    (List.ofFn fun r : Fin k ↦ EuclideanSpace.single (j r) (1 : ℝ)).Perm
      (spatialDirList (tupleMultiIndex j)) := by
  simpa only [spatialDirList, List.ofFn_eq_map, List.map_map, Function.comp_def,
    List.map_flatMap, List.map_replicate] using
    (perm_ofFn_finRange_replicate j).map (fun i : Fin d ↦ EuclideanSpace.single i (1 : ℝ))

private lemma exists_equiv_of_list_perm {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₁.get i = l₂.get (e i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i ↦ i.elim0⟩
  | cons x _ ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨{
      toFun := Fin.cases 0 (fun i ↦ (e i).succ)
      invFun := Fin.cases 0 (fun i ↦ (e.symm i).succ)
      left_inv := fun i ↦ Fin.cases (by simp) (fun j ↦ by simp) i
      right_inv := fun i ↦ Fin.cases (by simp) (fun j ↦ by simp) i
    }, fun i ↦ Fin.cases rfl (fun j ↦ he j) i⟩
  | swap x y l =>
    refine ⟨Equiv.swap (0 : Fin (l.length + 2)) (1 : Fin (l.length + 2)), fun i ↦ ?_⟩
    refine Fin.cases (by simp) (fun j ↦ Fin.cases (by simp) (fun m ↦ ?_) j) i
    have h0 : m.succ.succ ≠ (0 : Fin (l.length + 2)) := Fin.succ_ne_zero _
    have h1 : m.succ.succ ≠ (1 : Fin (l.length + 2)) := fun h ↦
      Fin.succ_ne_zero m (Fin.succ_inj.mp h)
    simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁; obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i ↦ (he₁ i).trans (he₂ (e₁ i))⟩

private lemma card_fiber_tupleMultiIndex_le {d k : ℕ} (β : Fin d → ℕ) :
    (Finset.univ.filter fun j : Fin k → Fin d ↦ tupleMultiIndex j = β).card ≤ k ! := by
  by_cases hne : (Finset.univ.filter fun j : Fin k → Fin d ↦ tupleMultiIndex j = β).Nonempty
  · obtain ⟨j₀, hj₀⟩ := hne
    rw [Finset.mem_filter] at hj₀
    have hsub : (Finset.univ.filter fun j : Fin k → Fin d ↦ tupleMultiIndex j = β) ⊆
        Finset.univ.image (fun σ : Equiv.Perm (Fin k) ↦ j₀ ∘ σ) := by
      intro j hj
      rw [Finset.mem_filter] at hj
      have hperm : (List.ofFn j).Perm (List.ofFn j₀) :=
        (perm_ofFn_finRange_replicate j).trans
          (by rw [hj.2, ← hj₀.2]; exact (perm_ofFn_finRange_replicate j₀).symm)
      obtain ⟨e, he⟩ := exists_equiv_of_list_perm hperm
      let σ : Equiv.Perm (Fin k) :=
        (finCongr (List.length_ofFn (f := j))).symm.trans
          (e.trans (finCongr (List.length_ofFn (f := j₀))))
      refine Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, funext fun r ↦ ?_⟩
      have hr := he ((finCongr (List.length_ofFn (f := j))).symm r)
      simp only [List.get_ofFn] at hr
      simpa [σ] using hr.symm
    exact (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (by simp [Fintype.card_perm]))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma sum_tuple_multiDeriv_sq_le {d a₀ k : ℕ} (ha₀ : a₀ ≤ 2) (hk4 : k ≤ 4)
    (hpos : 1 ≤ a₀ + k) (v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    (∑ j : Fin k → Fin d, (multiDeriv (a₀, tupleMultiIndex j) v s y) ^ 2) ≤
      (k ! : ℝ) * (∑ α ∈ multiIndexSet24 d, |multiDeriv α v s y|) ^ 2 := by
  let g : (Fin k → Fin d) → ℕ × (Fin d → ℕ) := fun j ↦ (a₀, tupleMultiIndex j)
  rw [← Finset.sum_fiberwise_of_maps_to'
    (fun j _ ↦ mem_multiIndexSet24_tupleMultiIndex ha₀ hk4 hpos j)
    (fun α ↦ (multiDeriv α v s y) ^ 2)]
  calc ∑ α ∈ multiIndexSet24 d, ∑ j ∈ Finset.univ with g j = α, (multiDeriv α v s y) ^ 2
      ≤ ∑ α ∈ multiIndexSet24 d, (k ! : ℝ) * (|multiDeriv α v s y|) ^ 2 := by
        refine Finset.sum_le_sum fun α _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul, sq_abs]
        have hsub : (Finset.univ.filter fun j : Fin k → Fin d ↦ g j = α) ⊆
            Finset.univ.filter fun j : Fin k → Fin d ↦ tupleMultiIndex j = α.2 := by
          intro j hj; rw [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, congr_arg Prod.snd hj.2⟩
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr ((Finset.card_le_card hsub).trans (card_fiber_tupleMultiIndex_le α.2)))
          (sq_nonneg _)
    _ = (k ! : ℝ) * ∑ α ∈ multiIndexSet24 d, (|multiDeriv α v s y|) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (k ! : ℝ) * (∑ α ∈ multiIndexSet24 d, |multiDeriv α v s y|) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_sq_le_sq_sum _ fun _ _ ↦ abs_nonneg _) (Nat.cast_nonneg _)

private lemma iteratedSpatialPartial_ofFn_eq {d k : ℕ} (hk4 : k ≤ 4)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContDiff ℝ 4 w) (j : Fin k → Fin d) :
    TauCeti.iteratedFDerivAlong ℝ (List.ofFn fun r : Fin k ↦ EuclideanSpace.single (j r) 1) w =
      iteratedSpatialPartial (tupleMultiIndex j) w := by
  have hlen :
      ((List.ofFn fun r : Fin k ↦ EuclideanSpace.single (j r) (1 : ℝ)).length :
        WithTop ℕ∞) ≤ 4 := by
    rw [List.length_ofFn]; exact_mod_cast hk4
  rw [(perm_ofFn_spatialDirList j).iteratedFDerivAlong_eq hw hlen,
    iteratedSpatialPartial_eq_iteratedFDerivAlong]

private lemma iteratedFDeriv_spatial_eq_multiDeriv {d k : ℕ} (hk4 : k ≤ 4)
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {s : ℝ}
    (hs : ContDiff ℝ 4 (v s)) (y : EuclideanSpace ℝ (Fin d)) (j : Fin k → Fin d) :
    iteratedFDeriv ℝ k (v s) y (fun r ↦ EuclideanSpace.single (j r) 1) =
      multiDeriv (0, tupleMultiIndex j) v s y := by
  have hsk : ContDiff ℝ k (v s) := hs.of_le (by exact_mod_cast hk4)
  rw [← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hsk,
    congr_fun (iteratedSpatialPartial_ofFn_eq hk4 hs j) y, multiDeriv_apply, iteratedDeriv_zero]

private lemma iteratedDeriv_spatial_line_eq_sum {d k : ℕ} (hk4 : k ≤ 4)
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {s : ℝ} (hs : ContDiff ℝ 4 (v s))
    (y₀ u : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    iteratedDeriv k (fun r : ℝ ↦ v s (y₀ + r • u)) τ =
      ∑ j : Fin k → Fin d, (∏ r : Fin k, u (j r)) *
        multiDeriv (0, tupleMultiIndex j) v s (y₀ + τ • u) := by
  have hsk : ContDiff ℝ k (v s) := hs.of_le (by exact_mod_cast hk4)
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  have hφ : ∀ r : ℝ, HasFDerivAt (fun r' : ℝ ↦ y₀ + r' • u) L r := fun r ↦
    ((hasFDerivAt_id r).smul_const u).const_add y₀
  have hcomp : ContDiff ℝ k (fun r : ℝ ↦ v s (y₀ + r • u)) :=
    hsk.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hlen : ((List.ofFn fun _ : Fin k ↦ (1 : ℝ)).length : WithTop ℕ∞) ≤ 4 := by
    rw [List.length_ofFn]; exact_mod_cast hk4
  rw [iteratedDeriv_eq_iteratedFDeriv,
    ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hcomp,
    TauCeti.iteratedFDerivAlong_comp_of_hasFDerivAt hφ hs (List.ofFn fun _ : Fin k ↦ (1 : ℝ))
      hlen τ, show List.map L (List.ofFn fun _ : Fin k ↦ (1 : ℝ)) = List.ofFn (fun _ : Fin k ↦ u) by
      simp [L, List.ofFn_eq_map],
    TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv hsk,
    show (fun _ : Fin k ↦ u) = fun _ : Fin k ↦
      ∑ i ∈ (Finset.univ : Finset (Fin d)), u i • EuclideanSpace.single i (1 : ℝ) by
      ext _ m; simp [Finset.sum_apply, Pi.single_apply]]
  change (iteratedFDeriv ℝ k (v s) (y₀ + τ • u)).toMultilinearMap _ = _
  rw [(iteratedFDeriv ℝ k (v s) (y₀ + τ • u)).toMultilinearMap.map_sum_finset,
    Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(iteratedFDeriv ℝ k (v s) (y₀ + τ • u)).toMultilinearMap.map_smul_univ, smul_eq_mul]
  congr 1; exact iteratedFDeriv_spatial_eq_multiDeriv hk4 hs (y₀ + τ • u) j

/-- First derivative at `0` of a spatial line slice `r ↦ v s (y₀ + r • u)`. -/
theorem iteratedDeriv_spatial_line_one_zero {d : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {s : ℝ} (hs : ContDiff ℝ 4 (v s))
    (y₀ u : EuclideanSpace ℝ (Fin d)) :
    iteratedDeriv 1 (fun r : ℝ ↦ v s (y₀ + r • u)) 0 =
      ∑ i : Fin d, u i * partialX i v s y₀ := by
  rw [iteratedDeriv_spatial_line_eq_sum (by norm_num : 1 ≤ 4) hs y₀ u 0, zero_smul, add_zero]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ fun j ↦ ?_
  simp only [Equiv.funUnique_apply, Fin.prod_univ_one]
  congr 1
  rw [← iteratedFDeriv_spatial_eq_multiDeriv (by norm_num : 1 ≤ 4) hs y₀ j,
    iteratedFDeriv_one_apply, partialX_apply]
  rfl

/-- Second derivative at `0` of a spatial line slice `r ↦ v s (y₀ + r • u)`. -/
theorem iteratedDeriv_spatial_line_two_zero {d : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {s : ℝ} (hs : ContDiff ℝ 4 (v s))
    (y₀ u : EuclideanSpace ℝ (Fin d)) :
    iteratedDeriv 2 (fun r : ℝ ↦ v s (y₀ + r • u)) 0 =
      ∑ i : Fin d, ∑ j : Fin d, u i * u j * hessianX v s y₀ i j := by
  rw [iteratedDeriv_spatial_line_eq_sum (by norm_num : 2 ≤ 4) hs y₀ u 0, zero_smul, add_zero,
    ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finTwoArrowEquiv (Fin d)) _ _ fun m ↦ ?_
  simp only [finTwoArrowEquiv_apply, Fin.prod_univ_two, Fin.isValue]
  congr 1
  rw [← iteratedFDeriv_spatial_eq_multiDeriv (by norm_num : 2 ≤ 4) hs y₀ m,
    ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (hs.of_le (by norm_num))]
  simp [List.ofFn_succ, TauCeti.iteratedFDerivAlong_cons, TauCeti.iteratedFDerivAlong_nil,
    hessianX_apply, spatialPartial_def]

/-- Third derivative at `0` of a spatial line slice `r ↦ v s (y₀ + r • u)`. -/
theorem iteratedDeriv_spatial_line_three_zero {d : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {s : ℝ} (hs : ContDiff ℝ 4 (v s))
    (y₀ u : EuclideanSpace ℝ (Fin d)) :
    iteratedDeriv 3 (fun r : ℝ ↦ v s (y₀ + r • u)) 0 =
      ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, u i * u j * u k *
        spatialPartial i (spatialPartial j (spatialPartial k (v s))) y₀ := by
  rw [iteratedDeriv_spatial_line_eq_sum (by norm_num : 3 ≤ 4) hs y₀ u 0, zero_smul, add_zero]
  have heq : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, u i * u j * u k *
      spatialPartial i (spatialPartial j (spatialPartial k (v s))) y₀) =
        ∑ p : Fin d × Fin d × Fin d, u p.1 * u p.2.1 * u p.2.2 *
          spatialPartial p.1 (spatialPartial p.2.1 (spatialPartial p.2.2 (v s))) y₀ := by
    simp_rw [← Fintype.sum_prod_type']
  rw [heq]
  let e : (Fin 3 → Fin d) ≃ Fin d × Fin d × Fin d :=
    (Fin.consEquiv _).symm.trans (Equiv.prodCongrRight fun _ ↦ finTwoArrowEquiv (Fin d))
  refine Fintype.sum_equiv e _ _ fun m ↦ ?_
  have hp : (∏ r : Fin 3, u (m r)) = u (m 0) * u (m 1) * u (m 2) := Fin.prod_univ_three _
  have he_m : e m = (m 0, m 1, m 2) := rfl
  rw [hp, he_m]
  congr 1
  rw [← iteratedFDeriv_spatial_eq_multiDeriv (by norm_num : 3 ≤ 4) hs y₀ m,
    ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (hs.of_le (by norm_num))]
  simp [List.ofFn_succ, TauCeti.iteratedFDerivAlong_cons, TauCeti.iteratedFDerivAlong_nil,
    spatialPartial_def]

private lemma sum_prod_tuple_sq_eq_norm_pow {d k : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    (∑ j : Fin k → Fin d, (∏ r : Fin k, u (j r)) ^ 2) = (‖u‖ ^ k) ^ 2 := by
  have hnorm : ‖u‖ ^ 2 = ∑ i : Fin d, (u i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  calc ∑ j : Fin k → Fin d, (∏ r : Fin k, u (j r)) ^ 2
      = ∑ j : Fin k → Fin d, ∏ r : Fin k, (u (j r)) ^ 2 := by simp_rw [Finset.prod_pow]
    _ = ∏ _ : Fin k, ∑ i : Fin d, (u i) ^ 2 :=
        (Fintype.prod_sum fun (_ : Fin k) (i : Fin d) ↦ (u i) ^ 2).symm
    _ = (‖u‖ ^ 2) ^ k := by simp [hnorm]
    _ = (‖u‖ ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]

/-- Fourth directional derivative bound along a spatial line slice `r ↦ v s (y₀ + r • u)` in terms
of the repaired multi-index sum `\mathcal{M}_{2,4}`. -/
theorem abs_iteratedDeriv_spatial_line_four_le {d : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {s : ℝ} (hs : ContDiff ℝ 4 (v s))
    (y₀ u : EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    |iteratedDeriv 4 (fun r : ℝ ↦ v s (y₀ + r • u)) τ| ≤
      6 * ‖u‖ ^ 4 * ∑ α ∈ multiIndexSet24 d, |multiDeriv α v s (y₀ + τ • u)| := by
  set y := y₀ + τ • u
  set S := ∑ α ∈ multiIndexSet24 d, |multiDeriv α v s y|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [iteratedDeriv_spatial_line_eq_sum (le_refl 4) hs y₀ u τ]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j : Fin 4 → Fin d ↦ ∏ r : Fin 4, u (j r))
    (fun j : Fin 4 → Fin d ↦ multiDeriv (0, tupleMultiIndex j) v s y)
  have hd_sq := (sum_tuple_multiDeriv_sq_le (a₀ := 0) (k := 4) (by norm_num) (le_refl 4)
    (by norm_num) v s y).trans (mul_le_mul_of_nonneg_right (by norm_num : (4 ! : ℝ) ≤ 36)
      (sq_nonneg S))
  refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
  rw [sq_abs]
  calc (∑ j : Fin 4 → Fin d, (∏ r : Fin 4, u (j r)) *
          multiDeriv (0, tupleMultiIndex j) v s y) ^ 2
      ≤ (‖u‖ ^ 4) ^ 2 * (36 * S ^ 2) := by
        rw [sum_prod_tuple_sq_eq_norm_pow] at hcs
        exact hcs.trans (mul_le_mul_of_nonneg_left hd_sq (sq_nonneg _))
    _ = (6 * ‖u‖ ^ 4 * S) ^ 2 := by ring

/-- Euclidean spatial gradient bound `‖\partial_x v(s, y)‖ ≤ ∑_{α ∈ \mathcal{M}_{2,4}} |D^α v|`. -/
theorem norm_gradX_le_sum_multiDeriv {d : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {s : ℝ} (hs : ContDiff ℝ 4 (v s)) (y : EuclideanSpace ℝ (Fin d)) :
    ‖gradX v s y‖ ≤ ∑ α ∈ multiIndexSet24 d, |multiDeriv α v s y| := by
  set S := ∑ α ∈ multiIndexSet24 d, |multiDeriv α v s y|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcoord : ∀ i : Fin d,
      gradX v s y i = multiDeriv (0, tupleMultiIndex (fun _ : Fin 1 ↦ i)) v s y := fun i ↦ by
    rw [← iteratedFDeriv_spatial_eq_multiDeriv (by norm_num : 1 ≤ 4) hs y (fun _ : Fin 1 ↦ i),
      iteratedFDeriv_one_apply, gradX_apply]
  refine (sq_le_sq₀ (norm_nonneg _) hS_nn).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  have heq : ∑ i : Fin d, ‖gradX v s y i‖ ^ 2 =
      ∑ j : Fin 1 → Fin d, (multiDeriv (0, tupleMultiIndex j) v s y) ^ 2 := by
    simp_rw [Real.norm_eq_abs, sq_abs, hcoord]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)).symm _ _ fun _ ↦ rfl
  rw [heq]
  have h1 := sum_tuple_multiDeriv_sq_le (a₀ := 0) (k := 1) (by norm_num) (by norm_num)
    (by norm_num) v s y
  simpa [S] using h1

private lemma pair_one_vec_decomp {d : ℕ} (μ₀ : EuclideanSpace ℝ (Fin d)) :
    ((1 : ℝ), μ₀) =
      (1, 0) + ∑ i : Fin d, μ₀ i • ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) := by
  ext
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum, Pi.single_apply]

private lemma hasDerivAt_time_slice {d : ℕ} (s : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r : ℝ ↦ (r, y)) (1, 0) s := by
  simpa using ((hasFDerivAt_id s).prodMk (hasFDerivAt_const y s)).hasDerivAt

private lemma hasDerivAt_time_space_path {d : ℕ} (t s : ℝ) (x μ₀ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r : ℝ ↦ (t + r, x + r • μ₀)) (1, μ₀) s := by
  have h1 : HasDerivAt (fun r : ℝ ↦ t + r) 1 s := by simpa using (hasDerivAt_id s).const_add t
  have h2 : HasDerivAt (fun r : ℝ ↦ x + r • μ₀) μ₀ s := by
    simpa using ((hasDerivAt_id s).smul_const μ₀).const_add x
  simpa using (h1.hasFDerivAt.prodMk h2.hasFDerivAt).hasDerivAt

private lemma hasDerivAt_finset_sum {ι : Type*} (u : Finset ι) {f : ι → ℝ → ℝ} {f' : ι → ℝ}
    {s : ℝ} (hf : ∀ i ∈ u, HasDerivAt (f i) (f' i) s) :
    HasDerivAt (fun r ↦ ∑ i ∈ u, f i r) (∑ i ∈ u, f' i) s := by
  classical
  induction u using Finset.induction with
  | empty => simpa using hasDerivAt_const s (0 : ℝ)
  | insert a u ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a u)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma fderiv_uncurry_time {d : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {s : ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hdiff : DifferentiableAt ℝ (Function.uncurry v) (s, y)) :
    fderiv ℝ (Function.uncurry v) (s, y) (1, 0) = partialT v s y := by
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_time_slice s y)
  simpa [Function.comp_def, partialT_apply] using hcomp.deriv.symm

private lemma fderiv_uncurry_space_single {d : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {s : ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hdiff : DifferentiableAt ℝ (Function.uncurry v) (s, y)) (i : Fin d) :
    fderiv ℝ (Function.uncurry v) (s, y) (0, EuclideanSpace.single i 1) =
      spatialPartial i (v s) y := by
  have hι : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (s, z))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) y :=
    (hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)
  have hcomp := (hdiff.hasFDerivAt.comp y hι).fderiv
  have happ := DFunLike.congr_fun hcomp (EuclideanSpace.single i 1)
  simpa [Function.comp_def, spatialPartial_apply] using happ.symm

private lemma fderiv_uncurry_time_space {d : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {s : ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hdiff : DifferentiableAt ℝ (Function.uncurry v) (s, y)) (μ₀ : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (Function.uncurry v) (s, y) (1, μ₀) =
      partialT v s y + inner ℝ μ₀ (gradX v s y) := by
  rw [pair_one_vec_decomp μ₀, map_add, map_sum, fderiv_uncurry_time hdiff]
  congr 1
  simp only [map_smul, smul_eq_mul, fderiv_uncurry_space_single hdiff,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, gradX_apply,
    spatialPartial_apply, mul_comm]

/-- First time-space directional derivative of `r ↦ v(t + r, x + r • μ₀)` (Eq. (107)). -/
theorem IsC24On.hasDerivAt_time_space_line {d : ℕ} {T : ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hv : IsC24On T v)
    {t s : ℝ} (hts : t + s ∈ Set.Icc 0 T) (x μ₀ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun r : ℝ ↦ v (t + r) (x + r • μ₀))
      (partialT v (t + s) (x + s • μ₀) + inner ℝ μ₀ (gradX v (t + s) (x + s • μ₀))) s := by
  have hF : DifferentiableAt ℝ (Function.uncurry v) (t + s, x + s • μ₀) :=
    ((hv.joint_contDiffAt2 (t + s) hts (x + s • μ₀)).of_le (by norm_num)).differentiableAt
      one_ne_zero
  rw [← fderiv_uncurry_time_space hF μ₀]
  simpa [Function.comp_def] using hF.hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_time_space_path t s x μ₀)

private lemma hasDerivAt_time_space_slope_aux {d : ℕ} {T : ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hv : IsC24On T v)
    {t s : ℝ} (hts : t + s ∈ Set.Ioo 0 T) (x μ₀ : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt
      (fun r : ℝ ↦ partialT v (t + r) (x + r • μ₀) + inner ℝ μ₀ (gradX v (t + r) (x + r • μ₀)))
      (fderiv ℝ (fderiv ℝ (Function.uncurry v)) (t + s, x + s • μ₀) (1, μ₀) (1, μ₀)) s := by
  let F := Function.uncurry v
  have hts_mem : t + s ∈ Set.Icc 0 T := ⟨hts.1.le, hts.2.le⟩
  have hF2 : ContDiffAt ℝ 2 F (t + s, x + s • μ₀) := hv.joint_contDiffAt2 (t + s) hts_mem _
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) (t + s, x + s • μ₀) :=
    (hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have happly : HasFDerivAt (fun p ↦ fderiv ℝ F p (1, μ₀))
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), μ₀)).comp
        (fderiv ℝ (fderiv ℝ F) (t + s, x + s • μ₀))) (t + s, x + s • μ₀) :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), μ₀)).hasFDerivAt.comp _ hDF.hasFDerivAt
  have hcomp : HasDerivAt (fun r : ℝ ↦ fderiv ℝ F (t + r, x + r • μ₀) (1, μ₀))
      (fderiv ℝ (fderiv ℝ F) (t + s, x + s • μ₀) (1, μ₀) (1, μ₀)) s := by
    simpa [Function.comp_def] using happly.comp_hasDerivAt s (hasDerivAt_time_space_path t s x μ₀)
  have hev : ∀ᶠ r in nhds s, t + r ∈ Set.Ioo 0 T :=
    (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds hts.1 hts.2)
  refine hcomp.congr_of_eventuallyEq (hev.mono fun r hr ↦ ?_)
  have hdiff : DifferentiableAt ℝ F (t + r, x + r • μ₀) :=
    ((hv.joint_contDiffAt2 (t + r) ⟨hr.1.le, hr.2.le⟩ _).of_le (by norm_num)).differentiableAt
      one_ne_zero
  exact (fderiv_uncurry_time_space hdiff μ₀).symm

/-- Differentiability of the first time-space directional derivative along
`r ↦ (t + r, x + r • μ₀)` at interior times `t + s ∈ (0, T)`. -/
theorem IsC24On.differentiableAt_time_space_slope {d : ℕ} {T : ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hv : IsC24On T v)
    {t s : ℝ} (hts : t + s ∈ Set.Ioo 0 T) (x μ₀ : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ
      (fun r : ℝ ↦ partialT v (t + r) (x + r • μ₀) + inner ℝ μ₀ (gradX v (t + r) (x + r • μ₀)))
      s :=
  (hasDerivAt_time_space_slope_aux hv hts x μ₀).differentiableAt

/-- Second time-space directional derivative bound for `R_2` (Eq. (108)) at interior times
`t + s ∈ (0, T)`. -/
theorem IsC24On.abs_deriv_time_space_slope_le {d : ℕ} {T : ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hv : IsC24On T v)
    {t s : ℝ} (hts : t + s ∈ Set.Ioo 0 T) (x μ₀ : EuclideanSpace ℝ (Fin d)) :
    |deriv
      (fun r : ℝ ↦ partialT v (t + r) (x + r • μ₀) + inner ℝ μ₀ (gradX v (t + r) (x + r • μ₀)))
      s| ≤ 2 * (1 + ‖μ₀‖) ^ 2 *
        ∑ α ∈ multiIndexSet24 d, |multiDeriv α v (t + s) (x + s • μ₀)| := by
  set s' := t + s
  set y := x + s • μ₀
  let F := Function.uncurry v
  have hs'_mem : s' ∈ Set.Icc 0 T := ⟨hts.1.le, hts.2.le⟩
  have hs4 : ContDiff ℝ 4 (v s') := hv.spatial_contDiff4 s' hs'_mem
  have hF2 : ContDiffAt ℝ 2 F (s', y) := hv.joint_contDiffAt2 s' hs'_mem y
  have hDF : DifferentiableAt ℝ (fderiv ℝ F) (s', y) :=
    (hF2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  set B := fderiv ℝ (fderiv ℝ F) (s', y)
  rw [(hasDerivAt_time_space_slope_aux hv hts x μ₀).deriv]
  have hsymm : ∀ u w, B u w = B w u := fun u w ↦
    (hF2.isSymmSndFDerivAt (by simp)).eq u w
  have hev_s : ∀ᶠ r in nhds s', r ∈ Set.Ioo 0 T := Ioo_mem_nhds hts.1 hts.2
  have hB_tt : B (1, 0) (1, 0) = multiDeriv (2, 0) v s' y := by
    have happly : HasFDerivAt (fun p ↦ fderiv ℝ F p (1, 0))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))).comp B)
        (s', y) :=
      (ContinuousLinearMap.apply ℝ ℝ
        ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))).hasFDerivAt.comp _ hDF.hasFDerivAt
    have hcomp : HasDerivAt (fun r : ℝ ↦ fderiv ℝ F (r, y) (1, 0)) (B (1, 0) (1, 0)) s' := by
      simpa [Function.comp_def] using happly.comp_hasDerivAt s' (hasDerivAt_time_slice s' y)
    have hcongr : HasDerivAt (fun r : ℝ ↦ deriv (fun τ ↦ v τ y) r) (B (1, 0) (1, 0)) s' :=
      hcomp.congr_of_eventuallyEq (hev_s.mono fun r hr ↦ by
        have hd : DifferentiableAt ℝ F (r, y) :=
          ((hv.joint_contDiffAt2 r ⟨hr.1.le, hr.2.le⟩ y).of_le (by norm_num)).differentiableAt
            one_ne_zero
        simpa [partialT_apply] using (fderiv_uncurry_time hd).symm)
    rw [← hcongr.deriv]
    simp only [multiDeriv_apply, iteratedSpatialPartial_zero, iteratedDeriv_succ,
      iteratedDeriv_zero]
  have hB_tx : ∀ i : Fin d,
      B (1, 0) (0, EuclideanSpace.single i 1) =
        multiDeriv (1, tupleMultiIndex (fun _ : Fin 1 ↦ i)) v s' y := fun i ↦ by
    have happly : HasFDerivAt (fun p ↦ fderiv ℝ F p (0, EuclideanSpace.single i 1))
        ((ContinuousLinearMap.apply ℝ ℝ
          ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))).comp B) (s', y) :=
      (ContinuousLinearMap.apply ℝ ℝ
        ((0 : ℝ), EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp _ hDF.hasFDerivAt
    have hcomp : HasDerivAt (fun r : ℝ ↦ fderiv ℝ F (r, y) (0, EuclideanSpace.single i 1))
        (B (1, 0) (0, EuclideanSpace.single i 1)) s' := by
      simpa [Function.comp_def] using happly.comp_hasDerivAt s' (hasDerivAt_time_slice s' y)
    have hsp_eq : ∀ r ∈ Set.Ioo 0 T,
        iteratedSpatialPartial (tupleMultiIndex (fun _ : Fin 1 ↦ i)) (v r) y =
          fderiv ℝ F (r, y) (0, EuclideanSpace.single i 1) := fun r hr ↦ by
      have hr4 : ContDiff ℝ 4 (v r) := hv.spatial_contDiff4 r ⟨hr.1.le, hr.2.le⟩
      have hd : DifferentiableAt ℝ F (r, y) :=
        ((hv.joint_contDiffAt2 r ⟨hr.1.le, hr.2.le⟩ y).of_le (by norm_num)).differentiableAt
          one_ne_zero
      rw [← congr_fun (iteratedSpatialPartial_ofFn_eq (by norm_num : 1 ≤ 4) hr4
        (fun _ : Fin 1 ↦ i)) y, fderiv_uncurry_space_single hd i]
      simp [List.ofFn_succ, TauCeti.iteratedFDerivAlong_nil]
    have hcongr := hcomp.congr_of_eventuallyEq (hev_s.mono fun r hr ↦ hsp_eq r hr)
    rw [← hcongr.deriv, multiDeriv_apply, iteratedDeriv_one]
  have hB_xx : ∀ i j : Fin d,
      B (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single j 1) =
        multiDeriv (0, tupleMultiIndex ![i, j]) v s' y := fun i j ↦ by
    have hι : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (s', z))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) y :=
      (hasFDerivAt_const s' y).prodMk (hasFDerivAt_id y)
    have hcomp : HasFDerivAt (fun z ↦ fderiv ℝ F (s', z) (0, EuclideanSpace.single j 1))
        (((ContinuousLinearMap.apply ℝ ℝ
          ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))).comp B).comp
          (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d)))) y :=
      ((ContinuousLinearMap.apply ℝ ℝ
        ((0 : ℝ), EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp _ hDF.hasFDerivAt).comp y hι
    have hfun : (fun z ↦ fderiv ℝ F (s', z) (0, EuclideanSpace.single j 1)) =
        spatialPartial j (v s') := by
      ext z
      exact fderiv_uncurry_space_single
        (((hv.joint_contDiffAt2 s' hs'_mem z).of_le (by norm_num)).differentiableAt one_ne_zero) j
    rw [hfun] at hcomp
    have happ := DFunLike.congr_fun hcomp.fderiv (EuclideanSpace.single i 1)
    have hval : B (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single j 1) =
        spatialPartial i (spatialPartial j (v s')) y := by
      simpa [spatialPartial_apply] using happ.symm
    rw [hval, ← iteratedFDeriv_spatial_eq_multiDeriv (by norm_num : 2 ≤ 4) hs4 y ![i, j],
      ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (hs4.of_le (by norm_num))]
    simp [List.ofFn_succ, TauCeti.iteratedFDerivAlong_cons, TauCeti.iteratedFDerivAlong_nil,
      spatialPartial_def]
  have hexpand : B (1, μ₀) (1, μ₀) =
      multiDeriv (2, 0) v s' y +
        2 * (∑ i : Fin d, μ₀ i * multiDeriv (1, tupleMultiIndex (fun _ : Fin 1 ↦ i)) v s' y) +
        ∑ i : Fin d, ∑ j : Fin d, μ₀ i * μ₀ j * multiDeriv (0, tupleMultiIndex ![i, j]) v s' y := by
    let e : Fin d → ℝ × EuclideanSpace ℝ (Fin d) := fun i ↦ (0, EuclideanSpace.single i 1)
    have hrow : ∀ u : ℝ × EuclideanSpace ℝ (Fin d),
        B u (1, μ₀) = B u (1, 0) + ∑ j : Fin d, μ₀ j * B u (e j) := fun u ↦ by
      rw [pair_one_vec_decomp μ₀, map_add, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    rw [hrow (1, μ₀), hsymm (1, μ₀) (1, 0), hrow (1, 0), hB_tt]
    have hsum1 : (∑ i : Fin d, μ₀ i * B (1, μ₀) (e i)) =
        (∑ i : Fin d, μ₀ i * B (1, 0) (e i)) +
          ∑ i : Fin d, ∑ j : Fin d, μ₀ i * μ₀ j * B (e i) (e j) := by
      have hterm : ∀ i : Fin d, μ₀ i * B (1, μ₀) (e i) =
          μ₀ i * B (1, 0) (e i) + ∑ j : Fin d, μ₀ i * μ₀ j * B (e i) (e j) := fun i ↦ by
        rw [hsymm (1, μ₀) (e i), hrow (e i), hsymm (e i) (1, 0), mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib]
    rw [hsum1]
    simp only [e, hB_tx, hB_xx]
    ring
  rw [hexpand]
  set S := ∑ α ∈ multiIndexSet24 d, |multiDeriv α v s' y|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h1 : |multiDeriv (2, 0) v s' y| ≤ S := by
    refine Finset.single_le_sum (f := fun α ↦ |multiDeriv α v s' y|) (fun _ _ ↦ abs_nonneg _) ?_
    rw [mem_multiIndexSet24_iff]; dsimp; simp
  have h2 : |∑ i : Fin d, μ₀ i * multiDeriv (1, tupleMultiIndex (fun _ : Fin 1 ↦ i)) v s' y| ≤
      ‖μ₀‖ * S := by
    refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
    rw [sq_abs, mul_pow, EuclideanSpace.norm_sq_eq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin d ↦ μ₀ i)
      (fun i : Fin d ↦ multiDeriv (1, tupleMultiIndex (fun _ : Fin 1 ↦ i)) v s' y)
    have hsum1 : ∑ i : Fin d, (multiDeriv (1, tupleMultiIndex (fun _ : Fin 1 ↦ i)) v s' y) ^ 2 ≤
        S ^ 2 := by
      rw [show (∑ i : Fin d, (multiDeriv (1, tupleMultiIndex (fun _ : Fin 1 ↦ i)) v s' y) ^ 2) =
          ∑ j : Fin 1 → Fin d, (multiDeriv (1, tupleMultiIndex j) v s' y) ^ 2 from
        Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)).symm _ _ fun _ ↦ rfl]
      simpa [S] using sum_tuple_multiDeriv_sq_le (a₀ := 1) (k := 1) (by norm_num) (by norm_num)
        (by norm_num) v s' y
    have hnorm : ∑ i : Fin d, (μ₀ i) ^ 2 = ∑ i : Fin d, ‖μ₀ i‖ ^ 2 := by
      simp [Real.norm_eq_abs, sq_abs]
    exact hcs.trans (by rw [hnorm]; exact mul_le_mul_of_nonneg_left hsum1 (by positivity))
  have h3 : |∑ i : Fin d, ∑ j : Fin d,
      μ₀ i * μ₀ j * multiDeriv (0, tupleMultiIndex ![i, j]) v s' y| ≤ 2 * ‖μ₀‖ ^ 2 * S := by
    have heq2 : (∑ i : Fin d, ∑ j : Fin d,
        μ₀ i * μ₀ j * multiDeriv (0, tupleMultiIndex ![i, j]) v s' y) =
          ∑ m : Fin 2 → Fin d, (∏ r : Fin 2, μ₀ (m r)) *
            multiDeriv (0, tupleMultiIndex m) v s' y := by
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (finTwoArrowEquiv (Fin d)).symm _ _ fun p ↦ ?_
      have hm : (fun r : Fin 2 ↦ (finTwoArrowEquiv (Fin d)).symm p r) = ![p.1, p.2] := by
        ext r; fin_cases r <;> rfl
      simp [Fin.prod_univ_two, hm]
    rw [heq2]
    refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
    rw [sq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun m : Fin 2 → Fin d ↦ ∏ r : Fin 2, μ₀ (m r))
      (fun m : Fin 2 → Fin d ↦ multiDeriv (0, tupleMultiIndex m) v s' y)
    rw [sum_prod_tuple_sq_eq_norm_pow] at hcs
    have hd_sq : (∑ m : Fin 2 → Fin d, (multiDeriv (0, tupleMultiIndex m) v s' y) ^ 2) ≤
        4 * S ^ 2 :=
      (sum_tuple_multiDeriv_sq_le (a₀ := 0) (k := 2) (by norm_num) (by norm_num) (by norm_num)
        v s' y).trans (mul_le_mul_of_nonneg_right (by norm_num : (2 ! : ℝ) ≤ 4) (sq_nonneg S))
    calc (∑ m : Fin 2 → Fin d, (∏ r : Fin 2, μ₀ (m r)) *
            multiDeriv (0, tupleMultiIndex m) v s' y) ^ 2
        ≤ (‖μ₀‖ ^ 2) ^ 2 * (4 * S ^ 2) :=
          hcs.trans (mul_le_mul_of_nonneg_left hd_sq (sq_nonneg _))
      _ = (2 * ‖μ₀‖ ^ 2 * S) ^ 2 := by ring
  have htri1 := abs_add_le
    (multiDeriv (2, 0) v s' y +
      2 * ∑ i : Fin d, μ₀ i * multiDeriv (1, tupleMultiIndex (fun _ : Fin 1 ↦ i)) v s' y)
    (∑ i : Fin d, ∑ j : Fin d, μ₀ i * μ₀ j * multiDeriv (0, tupleMultiIndex ![i, j]) v s' y)
  have htri2 := abs_add_le (multiDeriv (2, 0) v s' y)
    (2 * ∑ i : Fin d, μ₀ i * multiDeriv (1, tupleMultiIndex (fun _ : Fin 1 ↦ i)) v s' y)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri2
  have hmu_nn : 0 ≤ ‖μ₀‖ := norm_nonneg μ₀
  nlinarith

private lemma frobenius_norm_mul_transpose_le {d q : ℕ} (σ₀ : Matrix (Fin d) (Fin q) ℝ) :
    ‖σ₀ * σ₀.transpose‖ ≤ ‖σ₀‖ ^ 2 := by
  refine (sq_le_sq₀ (norm_nonneg _) (sq_nonneg _)).mp ?_
  rw [frobenius_norm_sq, show (‖σ₀‖ ^ 2) ^ 2 = ‖σ₀‖ ^ 2 * ‖σ₀‖ ^ 2 by ring, frobenius_norm_sq]
  calc ∑ i : Fin d, ∑ j : Fin d, ((σ₀ * σ₀.transpose) i j) ^ 2
      ≤ ∑ i : Fin d, ∑ j : Fin d,
          (∑ m : Fin q, (σ₀ i m) ^ 2) * (∑ m : Fin q, (σ₀ j m) ^ 2) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        simpa [Matrix.mul_apply, Matrix.transpose_apply] using
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun m ↦ σ₀ i m) (fun m ↦ σ₀ j m)
    _ = (∑ i : Fin d, ∑ m : Fin q, (σ₀ i m) ^ 2) *
          (∑ j : Fin d, ∑ m : Fin q, (σ₀ j m) ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

private lemma hasDerivAt_trace_hessian_line_aux {d q : ℕ} {T : ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hv : IsC24On T v)
    {t s : ℝ} (hts : t + s ∈ Set.Icc 0 T) (x μ₀ : EuclideanSpace ℝ (Fin d))
    (σ₀ : Matrix (Fin d) (Fin q) ℝ) :
    HasDerivAt
      (fun r : ℝ ↦ Matrix.trace (σ₀ * σ₀.transpose * hessianX v (t + r) (x + r • μ₀)))
      (∑ i : Fin d, ∑ j : Fin d, (σ₀ * σ₀.transpose) i j *
        fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ hessianX v p.1 p.2 j i)
          (t + s, x + s • μ₀) (1, μ₀)) s := by
  have htr : (fun r : ℝ ↦ Matrix.trace (σ₀ * σ₀.transpose * hessianX v (t + r) (x + r • μ₀))) =
      fun r : ℝ ↦ ∑ i : Fin d, ∑ j : Fin d,
        (σ₀ * σ₀.transpose) i j * hessianX v (t + r) (x + r • μ₀) j i := by
    ext r; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [htr]
  refine hasDerivAt_finset_sum Finset.univ fun i _ ↦
    hasDerivAt_finset_sum Finset.univ fun j _ ↦ ?_
  have hH : DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ hessianX v p.1 p.2 j i)
      (t + s, x + s • μ₀) :=
    (hv.hessian_contDiffAt1 j i (t + s) hts (x + s • μ₀)).differentiableAt one_ne_zero
  have hcomp : HasDerivAt (fun r : ℝ ↦ hessianX v (t + r) (x + r • μ₀) j i)
      (fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ hessianX v p.1 p.2 j i)
        (t + s, x + s • μ₀) (1, μ₀)) s := by
    simpa [Function.comp_def] using
      hH.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_time_space_path t s x μ₀)
  exact hcomp.const_mul ((σ₀ * σ₀.transpose) i j)

/-- Differentiability of the trace-Hessian line slice along `r ↦ (t + r, x + r • μ₀)` at times
`t + s ∈ [0, T]`. -/
theorem IsC24On.differentiableAt_trace_hessian_line {d q : ℕ} {T : ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hv : IsC24On T v)
    {t s : ℝ} (hts : t + s ∈ Set.Icc 0 T) (x μ₀ : EuclideanSpace ℝ (Fin d))
    (σ₀ : Matrix (Fin d) (Fin q) ℝ) :
    DifferentiableAt ℝ
      (fun r : ℝ ↦ Matrix.trace (σ₀ * σ₀.transpose * hessianX v (t + r) (x + r • μ₀))) s :=
  (hasDerivAt_trace_hessian_line_aux hv hts x μ₀ σ₀).differentiableAt

/-- First time-space directional derivative bound on the trace-Hessian slice for `R_3`
(Eq. (109)) at interior times `t + s ∈ (0, T)`. -/
theorem IsC24On.abs_deriv_trace_hessian_line_le {d q : ℕ} {T : ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hv : IsC24On T v)
    {t s : ℝ} (hts : t + s ∈ Set.Ioo 0 T) (x μ₀ : EuclideanSpace ℝ (Fin d))
    (σ₀ : Matrix (Fin d) (Fin q) ℝ) :
    |deriv
      (fun r : ℝ ↦ Matrix.trace (σ₀ * σ₀.transpose * hessianX v (t + r) (x + r • μ₀))) s| ≤
        4 * ‖σ₀‖ ^ 2 * (1 + ‖μ₀‖) *
          ∑ α ∈ multiIndexSet24 d, |multiDeriv α v (t + s) (x + s • μ₀)| := by
  set s' := t + s
  set y := x + s • μ₀
  set A := σ₀ * σ₀.transpose
  have hs'_mem : s' ∈ Set.Icc 0 T := ⟨hts.1.le, hts.2.le⟩
  have hs4 : ContDiff ℝ 4 (v s') := hv.spatial_contDiff4 s' hs'_mem
  rw [(hasDerivAt_trace_hessian_line_aux hv hs'_mem x μ₀ σ₀).deriv]
  have hev_s : ∀ᶠ r in nhds s', r ∈ Set.Ioo 0 T := Ioo_mem_nhds hts.1 hts.2
  have hH_t : ∀ i j : Fin d,
      fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ hessianX v p.1 p.2 j i) (s', y) (1, 0) =
        multiDeriv (1, tupleMultiIndex ![j, i]) v s' y := fun i j ↦ by
    have hH : DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ hessianX v p.1 p.2 j i)
        (s', y) :=
      (hv.hessian_contDiffAt1 j i s' hs'_mem y).differentiableAt one_ne_zero
    have hcomp : HasDerivAt (fun r : ℝ ↦ hessianX v r y j i)
        (fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ hessianX v p.1 p.2 j i) (s', y) (1, 0))
        s' := by
      simpa [Function.comp_def] using hH.hasFDerivAt.comp_hasDerivAt s' (hasDerivAt_time_slice s' y)
    have heq_ev : (fun r : ℝ ↦ iteratedSpatialPartial (tupleMultiIndex ![j, i]) (v r) y) =ᶠ[nhds s']
        fun r : ℝ ↦ hessianX v r y j i :=
      hev_s.mono fun r hr ↦ by
        have hr4 : ContDiff ℝ 4 (v r) := hv.spatial_contDiff4 r ⟨hr.1.le, hr.2.le⟩
        change iteratedSpatialPartial (tupleMultiIndex ![j, i]) (v r) y = hessianX v r y j i
        rw [← congr_fun (iteratedSpatialPartial_ofFn_eq (by norm_num : 2 ≤ 4) hr4 ![j, i]) y]
        simp [List.ofFn_succ, TauCeti.iteratedFDerivAlong_cons, TauCeti.iteratedFDerivAlong_nil,
          hessianX_apply, spatialPartial_def]
    have hcongr := hcomp.congr_of_eventuallyEq heq_ev
    rw [← hcongr.deriv, multiDeriv_apply, iteratedDeriv_one]
  have hH_x : ∀ i j l : Fin d,
      fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ hessianX v p.1 p.2 j i) (s', y)
        (0, EuclideanSpace.single l 1) =
        multiDeriv (0, tupleMultiIndex ![l, j, i]) v s' y := fun i j l ↦ by
    have hH : DifferentiableAt ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ hessianX v p.1 p.2 j i)
        (s', y) :=
      (hv.hessian_contDiffAt1 j i s' hs'_mem y).differentiableAt one_ne_zero
    have hι : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ (s', z))
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) y :=
      (hasFDerivAt_const s' y).prodMk (hasFDerivAt_id y)
    have happ := DFunLike.congr_fun (hH.hasFDerivAt.comp y hι).fderiv
      (EuclideanSpace.single l 1)
    have hval : fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ hessianX v p.1 p.2 j i) (s', y)
        (0, EuclideanSpace.single l 1) =
        spatialPartial l (spatialPartial j (spatialPartial i (v s'))) y := by
      have hfn : ((fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ hessianX v p.1 p.2 j i) ∘ Prod.mk s') =
          spatialPartial j (spatialPartial i (v s')) := by
        ext z; simp [hessianX_apply]
      rw [hfn] at happ
      simpa [spatialPartial_apply] using happ.symm
    rw [hval, ← iteratedFDeriv_spatial_eq_multiDeriv (by norm_num : 3 ≤ 4) hs4 y ![l, j, i],
      ← TauCeti.iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (hs4.of_le (by norm_num))]
    simp [List.ofFn_succ, TauCeti.iteratedFDerivAlong_cons, TauCeti.iteratedFDerivAlong_nil,
      spatialPartial_def]
  have hexpand : (∑ i : Fin d, ∑ j : Fin d, A i j *
      fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ hessianX v p.1 p.2 j i) (s', y) (1, μ₀)) =
        (∑ i : Fin d, ∑ j : Fin d, A i j * multiDeriv (1, tupleMultiIndex ![j, i]) v s' y) +
        (∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
          (A i j * μ₀ l) * multiDeriv (0, tupleMultiIndex ![l, j, i]) v s' y) := by
    conv_lhs => enter [2, i, 2, j, 2]; rw [pair_one_vec_decomp μ₀]
    simp_rw [map_add, map_sum, map_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum, hH_t, hH_x, mul_assoc]
  rw [hexpand]
  set S := ∑ α ∈ multiIndexSet24 d, |multiDeriv α v s' y|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hA_le : ‖A‖ ≤ ‖σ₀‖ ^ 2 := frobenius_norm_mul_transpose_le σ₀
  have hA_sq : ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 ≤ (‖σ₀‖ ^ 2) ^ 2 := by
    rw [← frobenius_norm_sq A]
    exact pow_le_pow_left₀ (norm_nonneg A) hA_le 2
  have hsum1 : |∑ i : Fin d, ∑ j : Fin d,
      A i j * multiDeriv (1, tupleMultiIndex ![j, i]) v s' y| ≤ 2 * ‖σ₀‖ ^ 2 * S := by
    have heq2 : (∑ i : Fin d, ∑ j : Fin d,
        A i j * multiDeriv (1, tupleMultiIndex ![j, i]) v s' y) =
          ∑ m : Fin 2 → Fin d, A (m 1) (m 0) * multiDeriv (1, tupleMultiIndex m) v s' y := by
      rw [← Fintype.sum_prod_type']
      let e₂ : Fin d × Fin d ≃ (Fin 2 → Fin d) :=
        (Equiv.prodComm _ _).trans (finTwoArrowEquiv (Fin d)).symm
      refine Fintype.sum_equiv e₂ _ _ fun p ↦ ?_
      have hm : (fun r : Fin 2 ↦ e₂ p r) = ![p.2, p.1] := by
        ext r; fin_cases r <;> rfl
      simp [e₂, hm]
    rw [heq2]
    refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
    rw [sq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun m : Fin 2 → Fin d ↦ A (m 1) (m 0))
      (fun m : Fin 2 → Fin d ↦ multiDeriv (1, tupleMultiIndex m) v s' y)
    have hA2 : (∑ m : Fin 2 → Fin d, (A (m 1) (m 0)) ^ 2) =
        ∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2 := by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ((finTwoArrowEquiv (Fin d)).trans (Equiv.prodComm _ _)) _ _
        fun _ ↦ rfl
    have hd_sq : (∑ m : Fin 2 → Fin d, (multiDeriv (1, tupleMultiIndex m) v s' y) ^ 2) ≤
        4 * S ^ 2 :=
      (sum_tuple_multiDeriv_sq_le (a₀ := 1) (k := 2) (by norm_num) (by norm_num) (by norm_num)
        v s' y).trans (mul_le_mul_of_nonneg_right (by norm_num : (2 ! : ℝ) ≤ 4) (sq_nonneg S))
    calc (∑ m : Fin 2 → Fin d, A (m 1) (m 0) * multiDeriv (1, tupleMultiIndex m) v s' y) ^ 2
        ≤ (‖σ₀‖ ^ 2) ^ 2 * (4 * S ^ 2) := by
          rw [hA2] at hcs
          exact hcs.trans (mul_le_mul hA_sq hd_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (by positivity))
      _ = (2 * ‖σ₀‖ ^ 2 * S) ^ 2 := by ring
  have hsum2 : |∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
      (A i j * μ₀ l) * multiDeriv (0, tupleMultiIndex ![l, j, i]) v s' y| ≤
        3 * ‖σ₀‖ ^ 2 * ‖μ₀‖ * S := by
    let e₃ : (Fin 3 → Fin d) ≃ Fin d × Fin d × Fin d :=
      (Fin.consEquiv _).symm.trans (Equiv.prodCongrRight fun _ ↦ finTwoArrowEquiv (Fin d))
    have heq3 : (∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
        (A i j * μ₀ l) * multiDeriv (0, tupleMultiIndex ![l, j, i]) v s' y) =
          ∑ m : Fin 3 → Fin d, (A (m 2) (m 1) * μ₀ (m 0)) *
            multiDeriv (0, tupleMultiIndex m) v s' y := by
      have hp3 : (∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
          (A i j * μ₀ l) * multiDeriv (0, tupleMultiIndex ![l, j, i]) v s' y) =
            ∑ p : Fin d × Fin d × Fin d,
              (A p.2.2 p.2.1 * μ₀ p.1) *
                multiDeriv (0, tupleMultiIndex ![p.1, p.2.1, p.2.2]) v s' y := by
        conv_lhs => enter [2, i]; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs => enter [2, l]; rw [Finset.sum_comm]
        simp_rw [← Fintype.sum_prod_type']
      rw [hp3]
      refine Fintype.sum_equiv e₃.symm _ _ fun p ↦ ?_
      have hm : e₃.symm p = ![p.1, p.2.1, p.2.2] := by
        ext r; fin_cases r <;> rfl
      rw [hm]; rfl
    rw [heq3]
    refine (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp ?_
    rw [sq_abs]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun m : Fin 3 → Fin d ↦ A (m 2) (m 1) * μ₀ (m 0))
      (fun m : Fin 3 → Fin d ↦ multiDeriv (0, tupleMultiIndex m) v s' y)
    have hcoeff : (∑ m : Fin 3 → Fin d, (A (m 2) (m 1) * μ₀ (m 0)) ^ 2) ≤
        (‖σ₀‖ ^ 2 * ‖μ₀‖) ^ 2 := by
      have he₃_m : ∀ m, e₃ m = (m 0, m 1, m 2) := fun _ ↦ rfl
      have heq_c : (∑ m : Fin 3 → Fin d, (A (m 2) (m 1) * μ₀ (m 0)) ^ 2) =
          (∑ l : Fin d, (μ₀ l) ^ 2) * (∑ j : Fin d, ∑ i : Fin d, (A i j) ^ 2) := by
        have h1 : (∑ m : Fin 3 → Fin d, (A (m 2) (m 1) * μ₀ (m 0)) ^ 2) =
            ∑ p : Fin d × Fin d × Fin d, (μ₀ p.1) ^ 2 * (A p.2.2 p.2.1) ^ 2 :=
          Fintype.sum_equiv e₃ _ _ fun m ↦ by rw [he₃_m m]; ring
        rw [h1]
        simp_rw [Fintype.sum_prod_type, ← Finset.mul_sum]
        rw [← Finset.sum_mul]
      rw [heq_c, Finset.sum_comm (s := Finset.univ) (t := Finset.univ), mul_pow]
      have hmu_sq : ∑ l : Fin d, (μ₀ l) ^ 2 = ‖μ₀‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      rw [hmu_sq, mul_comm]
      exact mul_le_mul_of_nonneg_right hA_sq (sq_nonneg _)
    have hd_sq : (∑ m : Fin 3 → Fin d, (multiDeriv (0, tupleMultiIndex m) v s' y) ^ 2) ≤
        9 * S ^ 2 :=
      (sum_tuple_multiDeriv_sq_le (a₀ := 0) (k := 3) (by norm_num) (by norm_num) (by norm_num)
        v s' y).trans (mul_le_mul_of_nonneg_right (by norm_num : (3 ! : ℝ) ≤ 9) (sq_nonneg S))
    calc (∑ m : Fin 3 → Fin d, (A (m 2) (m 1) * μ₀ (m 0)) *
            multiDeriv (0, tupleMultiIndex m) v s' y) ^ 2
        ≤ (‖σ₀‖ ^ 2 * ‖μ₀‖) ^ 2 * (9 * S ^ 2) :=
          hcs.trans (mul_le_mul hcoeff hd_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (by positivity))
      _ = (3 * ‖σ₀‖ ^ 2 * ‖μ₀‖ * S) ^ 2 := by ring
  have htri := abs_add_le
    (∑ i : Fin d, ∑ j : Fin d, A i j * multiDeriv (1, tupleMultiIndex ![j, i]) v s' y)
    (∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin d,
      (A i j * μ₀ l) * multiDeriv (0, tupleMultiIndex ![l, j, i]) v s' y)
  have h1' : 0 ≤ ‖σ₀‖ ^ 2 * S := mul_nonneg (sq_nonneg _) hS_nn
  have h2' : 0 ≤ ‖σ₀‖ ^ 2 * ‖μ₀‖ * S :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg μ₀)) hS_nn
  linarith

private lemma measurable_toEuclideanLin_comp {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    (σ₀ : Matrix (Fin d) (Fin q) ℝ) {g : Ω → EuclideanSpace ℝ (Fin q)} (hg : Measurable g) :
    Measurable fun ω ↦ σ₀.toEuclideanLin (g ω) := by
  have heq : (fun ω ↦ σ₀.toEuclideanLin (g ω)) =
      fun ω ↦ ∑ m : Fin q, (g ω m) • WithLp.toLp 2 (fun i : Fin d ↦ σ₀ i m) := by
    ext ω i; simp [toEuclideanLin_coord, Finset.sum_apply, mul_comm]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun m _ ↦ ?_
  exact ((EuclideanSpace.proj m).continuous.measurable.comp hg).smul_const _

/-- Under `PolyGrowthAssumptions`, for any fixed drift vector `μ₀` and diffusion matrix `σ₀`,
`ω ↦ v(t + h, x + h • μ₀ + σ₀ (√h • ξ(ω)))` is `ℙ`-integrable whenever `t ∈ [0, T)` and
`0 ≤ h ≤ T - t`. -/
theorem PolyGrowthAssumptions.integrable_shifted_v_pointwise {Ω : Type*} [MeasurableSpace Ω]
    {d q : ℕ} {ℙ : Measure Ω} {ξ : Ω → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {T : ℝ} {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Cg pμ pσ pv : ℝ}
    (hAssum : PolyGrowthAssumptions ℙ ξ μ σ T v vHat Cg pμ pσ pv)
    {t h : ℝ} (ht : t ∈ Set.Ico 0 T) (hh_nonneg : 0 ≤ h) (hh_le : h ≤ T - t)
    (x μ₀ : EuclideanSpace ℝ (Fin d)) (σ₀ : Matrix (Fin d) (Fin q) ℝ) :
    Integrable (fun ω ↦ v (t + h) (x + (h • μ₀ + σ₀.toEuclideanLin (Real.sqrt h • ξ ω)))) ℙ := by
  have : IsProbabilityMeasure ℙ := hAssum.rdm_noise.isProb
  have hth_mem : t + h ∈ Set.Icc 0 T := ⟨by linarith [ht.1], by linarith⟩
  have hw4 : ContDiff ℝ 4 (v (t + h)) := hAssum.reg_v.spatial_contDiff4 (t + h) hth_mem
  have hw1 : ContDiff ℝ 1 (v (t + h)) := hw4.of_le (by norm_num)
  set y₀ := x + h • μ₀
  let u : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ σ₀.toEuclideanLin (Real.sqrt h • ξ ω)
  have hu_meas : Measurable u :=
    measurable_toEuclideanLin_comp σ₀ (hAssum.rdm_noise.measurable_ξ.const_smul (Real.sqrt h))
  rw [show (fun ω ↦ v (t + h) (x + (h • μ₀ + σ₀.toEuclideanLin (Real.sqrt h • ξ ω)))) =
      fun ω ↦ v (t + h) (y₀ + u ω) by ext ω; congr 1; simp only [y₀, u, add_assoc]]
  have hmeas : AEStronglyMeasurable (fun ω ↦ v (t + h) (y₀ + u ω)) ℙ :=
    (hw1.continuous.measurable.comp (measurable_const.add hu_meas)).aestronglyMeasurable
  set K := ‖σ₀‖ * Real.sqrt h
  have hK_nn : 0 ≤ K := by positivity
  have hu_le : ∀ ω, ‖u ω‖ ≤ K * ‖ξ ω‖ := fun ω ↦
    (norm_toEuclideanLin_le σ₀ _).trans_eq (by
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg h)]; ring)
  have hpv := hAssum.pv_nonneg
  have hCg := hAssum.one_le_Cg
  have hint1 : Integrable (fun ω ↦ ‖ξ ω‖) ℙ := by
    simpa [Real.rpow_one] using hAssum.integrable_norm_noise_rpow (r := 1) (by norm_num)
      (by rw [momentOrderBarM_apply]; exact le_trans (by norm_num) (le_max_right _ 8))
  have h1pv_eq : ∀ ω, ‖ξ ω‖ * ‖ξ ω‖ ^ pv = ‖ξ ω‖ ^ (1 + pv) := fun ω ↦ by
    rcases eq_or_lt_of_le (norm_nonneg (ξ ω)) with h0 | hpos
    · rw [← h0, zero_mul, Real.zero_rpow (by linarith)]
    · rw [Real.rpow_add hpos 1 pv, Real.rpow_one]
  have hint1pv : Integrable (fun ω ↦ ‖ξ ω‖ * ‖ξ ω‖ ^ pv) ℙ := by
    simp_rw [h1pv_eq]
    exact hAssum.integrable_norm_noise_rpow (by linarith)
      (by rw [momentOrderBarM_apply]; linarith [le_max_left (2 * pv) 8, le_max_right (2 * pv) 8])
  set C₁ := Cg * (1 + mpvConst pv * ‖y₀‖ ^ pv) * K
  set C₂ := Cg * mpvConst pv * K * K ^ pv
  have hdom : Integrable
      (fun ω ↦ |v (t + h) y₀| + C₁ * ‖ξ ω‖ + C₂ * (‖ξ ω‖ * ‖ξ ω‖ ^ pv)) ℙ :=
    ((integrable_const _).add (hint1.const_mul C₁)).add (hint1pv.const_mul C₂)
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  let γ : ℝ → ℝ := fun τ ↦ v (t + h) (y₀ + τ • u ω)
  have hγ : ∀ τ : ℝ, HasDerivAt γ (fderiv ℝ (v (t + h)) (y₀ + τ • u ω) (u ω)) τ := fun τ ↦
    (hw1.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt τ
      (by simpa using ((hasDerivAt_id τ).smul_const (u ω)).const_add y₀)
  obtain ⟨τ, hτ, hslope⟩ := exists_deriv_eq_slope γ zero_lt_one
    (fun r _ ↦ (hγ r).continuousAt.continuousWithinAt)
    (fun r _ ↦ (hγ r).differentiableAt.differentiableWithinAt)
  rw [(hγ τ).deriv, sub_zero, div_one] at hslope
  have hval : v (t + h) (y₀ + u ω) = v (t + h) y₀ + fderiv ℝ (v (t + h)) (y₀ + τ • u ω) (u ω) := by
    simpa [γ] using eq_add_of_sub_eq' hslope.symm
  have hgrad : |fderiv ℝ (v (t + h)) (y₀ + τ • u ω) (u ω)| ≤
      (K * ‖ξ ω‖) * (Cg * (1 + ‖y₀ + τ • u ω‖ ^ pv)) := by
    rw [fderiv_spatial_eq_inner_gradX]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hu_le ω)
      ((norm_gradX_le_sum_multiDeriv hw4 _).trans (hAssum.growth_deriv_v (t + h) hth_mem _))
      (norm_nonneg _) (by positivity))
  have hynorm : ‖y₀ + τ • u ω‖ ≤ ‖y₀‖ + K * ‖ξ ω‖ := by
    calc ‖y₀ + τ • u ω‖ ≤ ‖y₀‖ + ‖τ • u ω‖ := norm_add_le _ _
      _ = ‖y₀‖ + τ * ‖u ω‖ := by rw [norm_smul, Real.norm_of_nonneg hτ.1.le]
      _ ≤ ‖y₀‖ + 1 * (K * ‖ξ ω‖) := by
        gcongr
        · exact hτ.2.le
        · exact hu_le ω
      _ = ‖y₀‖ + K * ‖ξ ω‖ := by ring
  have hrpow : ‖y₀ + τ • u ω‖ ^ pv ≤ mpvConst pv * (‖y₀‖ ^ pv + K ^ pv * ‖ξ ω‖ ^ pv) :=
    (Real.rpow_le_rpow (norm_nonneg _) hynorm hpv).trans
      ((add_two_rpow_le_mpvConst (norm_nonneg _) (by positivity) hpv).trans_eq
        (by rw [Real.mul_rpow hK_nn (norm_nonneg _)]))
  have habs : |v (t + h) (y₀ + u ω)| ≤
      |v (t + h) y₀| + |fderiv ℝ (v (t + h)) (y₀ + τ • u ω) (u ω)| := hval ▸ abs_add_le _ _
  have hprod : (K * ‖ξ ω‖) * (Cg * (1 + ‖y₀ + τ • u ω‖ ^ pv)) ≤
      C₁ * ‖ξ ω‖ + C₂ * (‖ξ ω‖ * ‖ξ ω‖ ^ pv) := by
    calc (K * ‖ξ ω‖) * (Cg * (1 + ‖y₀ + τ • u ω‖ ^ pv))
        ≤ (K * ‖ξ ω‖) * (Cg * (1 + mpvConst pv * (‖y₀‖ ^ pv + K ^ pv * ‖ξ ω‖ ^ pv))) := by
          gcongr
      _ = C₁ * ‖ξ ω‖ + C₂ * (‖ξ ω‖ * ‖ξ ω‖ ^ pv) := by simp only [C₁, C₂]; ring
  linarith

/-- Under `PolyGrowthAssumptions`, `ω ↦ v(t + h, x + \hat{ξ}_h(ω))` is `ℙ`-integrable for all
`t ∈ [0, T)`, `0 < h ≤ T - t`, and `x ∈ ℝ^d`. -/
theorem PolyGrowthAssumptions.integrable_shifted_v {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    {ℙ : Measure Ω} {ξ : Ω → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {T : ℝ} {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Cg pμ pσ pv : ℝ}
    (hAssum : PolyGrowthAssumptions ℙ ξ μ σ T v vHat Cg pμ pσ pv)
    {t h : ℝ} (ht : t ∈ Set.Ico 0 T) (hh_pos : 0 < h) (hh_le : h ≤ T - t)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ v (t + h) (x + rdmShift μ σ vHat h t x (ξ ω))) ℙ := by
  simp_rw [rdmShift_apply]
  exact hAssum.integrable_shifted_v_pointwise ht hh_pos.le hh_le x
    (μ t x (vHat t x)) (σ t x (vHat t x))

/-- Under `PolyGrowthAssumptions`, `ω ↦ v(t + h, x + ξ_h(ω))` (with drift and diffusion evaluated
at `v` itself) is `ℙ`-integrable for all `t ∈ [0, T)`, `0 < h ≤ T - t`, and `x ∈ ℝ^d`. -/
theorem PolyGrowthAssumptions.integrable_shifted_v_self {Ω : Type*} [MeasurableSpace Ω] {d q : ℕ}
    {ℙ : Measure Ω} {ξ : Ω → EuclideanSpace ℝ (Fin q)}
    {μ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → Matrix (Fin d) (Fin q) ℝ}
    {T : ℝ} {v vHat : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} {Cg pμ pσ pv : ℝ}
    (hAssum : PolyGrowthAssumptions ℙ ξ μ σ T v vHat Cg pμ pσ pv)
    {t h : ℝ} (ht : t ∈ Set.Ico 0 T) (hh_pos : 0 < h) (hh_le : h ≤ T - t)
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦ v (t + h) (x + rdmShift μ σ v h t x (ξ ω))) ℙ := by
  simp_rw [rdmShift_apply]
  exact hAssum.integrable_shifted_v_pointwise ht hh_pos.le hh_le x
    (μ t x (v t x)) (σ t x (v t x))

end MultiIndexHelpers

end Papers.arxiv_2506_20308
