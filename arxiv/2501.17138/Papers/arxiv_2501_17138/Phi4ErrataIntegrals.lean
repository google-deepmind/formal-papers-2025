module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovani Peruzzo, "Useful trick to compute
   correlation functions of composite operators", arXiv:2501.17138 (v3),
   https://arxiv.org/abs/2501.17138. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $\lambda\phi^4$ Momentum-Space Feynman Rules and Eq. (279)–(281) Errata Verification

Main declarations: `phiPropagator`, `bPropagator`, `vertexPhi4`, `vertexBPhi2`, `loopNorm`,
`alpha4_first_diagram_eq`, `bubbleIntegral`, `tadpoleBaseIntegral`, `tadpolePaperTerm`,
`tadpoleRepairedTerm`, `threeLoopPaperTerm`, `threeLoopChainTerm`, `threeLoopFig4Term`,
`twoPointRepairedThroughTwoLoop`, `errata_tadpole_coeff_counterexample`,
`errata_threeLoop_integral_counterexample`, under standard Lean axioms.
Source: Section 4 (Eqs. (256)–(257), (279)–(281), (303), (327)–(328), Fig. 4) of
`arXiv:2501.17138v3`.
-/

public section

namespace Papers.arxiv_2501_17138

open MeasureTheory Real Filter
open scoped Topology

/-! ### 1. `λφ⁴` Feynman Rules & `α⁴` First-Diagram Identity -/

/-- Momentum-space `φ`-propagator `Δ_{φφ}(p) = (‖p‖² + m²)⁻¹` (Eq. (256)). -/
noncomputable def phiPropagator {d : ℕ} (m : ℝ) (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖p‖ ^ 2 + m ^ 2)⁻¹
theorem phiPropagator_def {d : ℕ} (m : ℝ) :
    phiPropagator (d := d) m = fun p ↦ (‖p‖ ^ 2 + m ^ 2)⁻¹ := by funext p; rw [phiPropagator]
@[simp] theorem phiPropagator_apply {d : ℕ} (m : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    phiPropagator m p = (‖p‖ ^ 2 + m ^ 2)⁻¹ := by rw [phiPropagator]
theorem phiPropagator_neg {d : ℕ} (m : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    phiPropagator m (-p) = phiPropagator m p := by simp
theorem phiPropagator_nonneg {d : ℕ} (m : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    0 ≤ phiPropagator m p := by rw [phiPropagator_apply]; positivity
theorem phiPropagator_one_le_one {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    phiPropagator 1 p ≤ 1 := by
  rw [phiPropagator_apply, one_pow]; exact inv_le_one_of_one_le₀ (by linarith [sq_nonneg ‖p‖])

/-- Momentum-space `B`-propagator `Δ_{BB}(p) = 1` (Eq. (179)). -/
def bPropagator {d : ℕ} (_p : EuclideanSpace ℝ (Fin d)) : ℝ := 1
theorem bPropagator_def {d : ℕ} : bPropagator (d := d) = fun _ ↦ (1 : ℝ) := by
  funext p; rw [bPropagator]
@[simp] theorem bPropagator_apply {d : ℕ} (p : EuclideanSpace ℝ (Fin d)) :
    bPropagator p = 1 := by rw [bPropagator]

/-- Quartic `φ⁴` vertex factor `Γ_{φφφφ} = -λ` (Eq. (257)). -/
def vertexPhi4 (lam : ℝ) : ℝ := -lam
theorem vertexPhi4_def : vertexPhi4 = fun lam ↦ -lam := by funext lam; rw [vertexPhi4]
@[simp] theorem vertexPhi4_apply (lam : ℝ) : vertexPhi4 lam = -lam := by rw [vertexPhi4]

/-- Auxiliary `Bφ²` vertex factor `Γ_{Bφφ} = α` (Eq. (303)). -/
def vertexBPhi2 (α : ℝ) : ℝ := α
theorem vertexBPhi2_def : vertexBPhi2 = fun α ↦ α := by funext α; rw [vertexBPhi2]
@[simp] theorem vertexBPhi2_apply (α : ℝ) : vertexBPhi2 α = α := by rw [vertexBPhi2]

/-- Standard `d`-dimensional loop-integral normalization `(2π)⁻ᵈ`. -/
noncomputable def loopNorm (d : ℕ) : ℝ := (2 * π)⁻¹ ^ d
theorem loopNorm_def : loopNorm = fun d ↦ (2 * π)⁻¹ ^ d := by funext d; rw [loopNorm]
@[simp] theorem loopNorm_apply (d : ℕ) : loopNorm d = (2 * π)⁻¹ ^ d := by rw [loopNorm]

/-- `α⁴` first-diagram simplification (Eqs. (327)–(328)): `Δ_{BB}(p) = 1` kills all `B` lines. -/
theorem alpha4_first_diagram_eq {d : ℕ} (α : ℝ) (p : EuclideanSpace ℝ (Fin d)) (I : ℝ) :
    (α ^ 4 / 4) * bPropagator p * I * bPropagator p * I * bPropagator p =
      (α ^ 4 / 4) * I ^ 2 := by
  simp only [bPropagator_apply]; ring

/-! ### 2. Repaired `Eq. (279)–(281)` Momentum-Space Integrals -/

/-- One-loop bubble integral `(2π)⁻ᵈ ∫ Δ(k) Δ(p - k) dᵈk`. -/
noncomputable def bubbleIntegral (d : ℕ) (m : ℝ) (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  loopNorm d * ∫ k : EuclideanSpace ℝ (Fin d), phiPropagator m k * phiPropagator m (p - k)
theorem bubbleIntegral_def (d : ℕ) (m : ℝ) : bubbleIntegral d m = fun p ↦
    loopNorm d * ∫ k : EuclideanSpace ℝ (Fin d), phiPropagator m k * phiPropagator m (p - k) := by
  funext p; rw [bubbleIntegral]
@[simp] theorem bubbleIntegral_apply (d : ℕ) (m : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    bubbleIntegral d m p =
      loopNorm d * ∫ k : EuclideanSpace ℝ (Fin d), phiPropagator m k * phiPropagator m (p - k) := by
  rw [bubbleIntegral]

/-- Base integral `(2π)⁻ᵈ ∫ Δ(k)² Δ(k - p) dᵈk` appearing in the tadpole-on-bubble term. -/
noncomputable def tadpoleBaseIntegral (d : ℕ) (m : ℝ) (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  loopNorm d * ∫ k : EuclideanSpace ℝ (Fin d), phiPropagator m k ^ 2 * phiPropagator m (k - p)
theorem tadpoleBaseIntegral_def (d : ℕ) (m : ℝ) : tadpoleBaseIntegral d m = fun p ↦
    loopNorm d *
      ∫ k : EuclideanSpace ℝ (Fin d), phiPropagator m k ^ 2 * phiPropagator m (k - p) := by
  funext p; rw [tadpoleBaseIntegral]
@[simp] theorem tadpoleBaseIntegral_apply (d : ℕ) (m : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    tadpoleBaseIntegral d m p = loopNorm d *
      ∫ k : EuclideanSpace ℝ (Fin d), phiPropagator m k ^ 2 * phiPropagator m (k - p) := by
  rw [tadpoleBaseIntegral]

/-- Paper's tadpole-on-bubble term in Eq. (280) with coefficient `-λ / 4`. -/
noncomputable def tadpolePaperTerm (d : ℕ) (m lam : ℝ) (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(lam / 4) * tadpoleBaseIntegral d m p *
    (loopNorm d * ∫ l : EuclideanSpace ℝ (Fin d), phiPropagator m l)
theorem tadpolePaperTerm_def (d : ℕ) (m lam : ℝ) : tadpolePaperTerm d m lam = fun p ↦
    -(lam / 4) * tadpoleBaseIntegral d m p *
      (loopNorm d * ∫ l : EuclideanSpace ℝ (Fin d), phiPropagator m l) := by
  funext p; rw [tadpolePaperTerm]
@[simp] theorem tadpolePaperTerm_apply (d : ℕ) (m lam : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    tadpolePaperTerm d m lam p = -(lam / 4) * tadpoleBaseIntegral d m p *
      (loopNorm d * ∫ l : EuclideanSpace ℝ (Fin d), phiPropagator m l) := by rw [tadpolePaperTerm]

/-- Repaired tadpole-on-bubble term with exact Wick coefficient `-λ / 2`. -/
noncomputable def tadpoleRepairedTerm (d : ℕ) (m lam : ℝ) (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  -(lam / 2) * tadpoleBaseIntegral d m p *
    (loopNorm d * ∫ l : EuclideanSpace ℝ (Fin d), phiPropagator m l)
theorem tadpoleRepairedTerm_def (d : ℕ) (m lam : ℝ) : tadpoleRepairedTerm d m lam = fun p ↦
    -(lam / 2) * tadpoleBaseIntegral d m p *
      (loopNorm d * ∫ l : EuclideanSpace ℝ (Fin d), phiPropagator m l) := by
  funext p; rw [tadpoleRepairedTerm]
@[simp] theorem tadpoleRepairedTerm_apply (d : ℕ) (m lam : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    tadpoleRepairedTerm d m lam p = -(lam / 2) * tadpoleBaseIntegral d m p *
      (loopNorm d * ∫ l : EuclideanSpace ℝ (Fin d), phiPropagator m l) := by
  rw [tadpoleRepairedTerm]

/-- Paper's decoupled three-loop expression in Eq. (281). -/
noncomputable def threeLoopPaperTerm (d : ℕ) (m lam : ℝ) (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (lam ^ 2 / 8) * loopNorm d * ∫ k : EuclideanSpace ℝ (Fin d),
    phiPropagator m k * phiPropagator m (p - k) *
      (loopNorm d * ∫ l : EuclideanSpace ℝ (Fin d), phiPropagator m l * phiPropagator m (k - l)) *
      (loopNorm d * ∫ q : EuclideanSpace ℝ (Fin d), phiPropagator m q * phiPropagator m (p - q))
theorem threeLoopPaperTerm_def (d : ℕ) (m lam : ℝ) : threeLoopPaperTerm d m lam = fun p ↦
    (lam ^ 2 / 8) * loopNorm d * ∫ k : EuclideanSpace ℝ (Fin d), phiPropagator m k *
      phiPropagator m (p - k) * (loopNorm d * ∫ l : EuclideanSpace ℝ (Fin d),
        phiPropagator m l * phiPropagator m (k - l)) * (loopNorm d *
          ∫ q : EuclideanSpace ℝ (Fin d), phiPropagator m q * phiPropagator m (p - q)) := by
  funext p; rw [threeLoopPaperTerm]
@[simp] theorem threeLoopPaperTerm_apply (d : ℕ) (m lam : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    threeLoopPaperTerm d m lam p = (lam ^ 2 / 8) * loopNorm d * ∫ k : EuclideanSpace ℝ (Fin d),
      phiPropagator m k * phiPropagator m (p - k) * (loopNorm d * ∫ l : EuclideanSpace ℝ (Fin d),
        phiPropagator m l * phiPropagator m (k - l)) * (loopNorm d *
          ∫ q : EuclideanSpace ℝ (Fin d), phiPropagator m q * phiPropagator m (p - q)) := by
  rw [threeLoopPaperTerm]

/-- Omitted three-bubble chain term `(λ² / 8) * (bubbleIntegral d m p)³`. -/
noncomputable def threeLoopChainTerm (d : ℕ) (m lam : ℝ) (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (lam ^ 2 / 8) * bubbleIntegral d m p ^ 3
theorem threeLoopChainTerm_def (d : ℕ) (m lam : ℝ) : threeLoopChainTerm d m lam = fun p ↦
    (lam ^ 2 / 8) * bubbleIntegral d m p ^ 3 := by funext p; rw [threeLoopChainTerm]
@[simp] theorem threeLoopChainTerm_apply (d : ℕ) (m lam : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    threeLoopChainTerm d m lam p = (lam ^ 2 / 8) * bubbleIntegral d m p ^ 3 := by
  rw [threeLoopChainTerm]

/-- Coupled Fig. 4 bottom-right three-loop integral with exact coefficient `+λ² / 4`. -/
noncomputable def threeLoopFig4Term (d : ℕ) (m lam : ℝ) (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (lam ^ 2 / 4) * loopNorm d ^ 3 * ∫ k : EuclideanSpace ℝ (Fin d),
    ∫ q : EuclideanSpace ℝ (Fin d), ∫ l : EuclideanSpace ℝ (Fin d),
      phiPropagator m k * phiPropagator m (p - k) * phiPropagator m l *
        phiPropagator m (k - q - l) * phiPropagator m q * phiPropagator m (p - q)
theorem threeLoopFig4Term_def (d : ℕ) (m lam : ℝ) : threeLoopFig4Term d m lam = fun p ↦
    (lam ^ 2 / 4) * loopNorm d ^ 3 * ∫ k : EuclideanSpace ℝ (Fin d),
      ∫ q : EuclideanSpace ℝ (Fin d), ∫ l : EuclideanSpace ℝ (Fin d), phiPropagator m k *
        phiPropagator m (p - k) * phiPropagator m l * phiPropagator m (k - q - l) *
        phiPropagator m q * phiPropagator m (p - q) := by
  funext p; rw [threeLoopFig4Term]
@[simp] theorem threeLoopFig4Term_apply (d : ℕ) (m lam : ℝ) (p : EuclideanSpace ℝ (Fin d)) :
    threeLoopFig4Term d m lam p = (lam ^ 2 / 4) * loopNorm d ^ 3 * ∫ k : EuclideanSpace ℝ (Fin d),
      ∫ q : EuclideanSpace ℝ (Fin d), ∫ l : EuclideanSpace ℝ (Fin d), phiPropagator m k *
        phiPropagator m (p - k) * phiPropagator m l * phiPropagator m (k - q - l) *
        phiPropagator m q * phiPropagator m (p - q) := by
  rw [threeLoopFig4Term]

/-- Repaired perturbative expansion of `⟨O(p)O(-p)⟩_c^S` through `O(λ²)`. -/
noncomputable def twoPointRepairedThroughTwoLoop (d : ℕ) (m lam : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2) * bubbleIntegral d m p - (lam / 4) * bubbleIntegral d m p ^ 2 +
    tadpoleRepairedTerm d m lam p + threeLoopFig4Term d m lam p + threeLoopChainTerm d m lam p
theorem twoPointRepairedThroughTwoLoop_def (d : ℕ) (m lam : ℝ) :
    twoPointRepairedThroughTwoLoop d m lam = fun p ↦ (1 / 2) * bubbleIntegral d m p -
      (lam / 4) * bubbleIntegral d m p ^ 2 + tadpoleRepairedTerm d m lam p +
      threeLoopFig4Term d m lam p + threeLoopChainTerm d m lam p := by
  funext p; rw [twoPointRepairedThroughTwoLoop]
@[simp] theorem twoPointRepairedThroughTwoLoop_apply (d : ℕ) (m lam : ℝ)
    (p : EuclideanSpace ℝ (Fin d)) :
    twoPointRepairedThroughTwoLoop d m lam p = (1 / 2) * bubbleIntegral d m p -
      (lam / 4) * bubbleIntegral d m p ^ 2 + tadpoleRepairedTerm d m lam p +
      threeLoopFig4Term d m lam p + threeLoopChainTerm d m lam p := by
  rw [twoPointRepairedThroughTwoLoop]

/-! ### 3. Exact 1D Euclidean Counterexamples Refuting Eqs. (280)–(281) -/

private noncomputable def e1D : ℝ ≃ᵐ EuclideanSpace ℝ (Fin 1) :=
  (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 1 → ℝ))
private lemma e1D_mp : MeasurePreserving e1D volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 1)).symm.comp
    (volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)).symm
private lemma e1D_sub (x y : ℝ) : e1D (x - y) = e1D x - e1D y := by ext i; simp [e1D]
private lemma phiProp_e1D (x : ℝ) : phiPropagator 1 (e1D x) = (x ^ 2 + 1)⁻¹ := by
  rw [phiPropagator_apply, EuclideanSpace.norm_sq_eq]; simp [e1D]
private lemma phiProp_e1D_sub (x y : ℝ) :
    phiPropagator 1 (e1D x - e1D y) = ((x - y) ^ 2 + 1)⁻¹ := by
  rw [← e1D_sub, phiProp_e1D]
private lemma cont_inv_sq (c : ℝ) (hc : 0 < c) : Continuous (fun x : ℝ ↦ (x ^ 2 + c)⁻¹) :=
  Continuous.inv₀ (by fun_prop) fun x ↦ by positivity
private lemma integrable_inv_sq_add_one : Integrable (fun x : ℝ ↦ (x ^ 2 + 1)⁻¹) := by
  simpa [add_comm] using integrable_inv_one_add_sq
private lemma integrable_inv_sq_add_one_pow {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun x : ℝ ↦ (x ^ 2 + 1)⁻¹ ^ n) :=
  integrable_inv_sq_add_one.mono ((cont_inv_sq 1 zero_lt_one).pow n).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      have h0 : 0 ≤ (x ^ 2 + 1)⁻¹ := by positivity
      have h1 : (x ^ 2 + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])
      rw [Real.norm_of_nonneg (pow_nonneg h0 _), Real.norm_of_nonneg h0]
      exact pow_le_of_le_one h0 h1 (by omega))
private lemma tendsto_x_div_sq_pow {n : ℕ} (hn : 1 ≤ n) {F : Filter ℝ}
    (hinv : Tendsto (fun x : ℝ ↦ x⁻¹) F (𝓝 0)) (hne : ∀ᶠ x in F, x ≠ 0) :
    Tendsto (fun x : ℝ ↦ x / (x ^ 2 + 1) ^ n) F (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x⁻¹ ^ (2 * n - 1) / (1 + x⁻¹ ^ 2) ^ n) F (𝓝 0) := by
    have hlim : (0 : ℝ) ^ (2 * n - 1) / (1 + (0 : ℝ) ^ 2) ^ n = 0 := by
      rw [zero_pow (by omega), zero_div]
    rw [← hlim]
    exact (hinv.pow _).div ((tendsto_const_nhds.add (hinv.pow 2)).pow n) (by norm_num)
  refine h1.congr' (hne.mono fun x hx ↦ ?_)
  have hk : (2 * n - 1) + 1 = 2 * n := by omega
  have hden : (1 + x⁻¹ ^ 2) ^ n = (x ^ 2 + 1) ^ n / x ^ (2 * n) := by
    rw [show (1 + x⁻¹ ^ 2 : ℝ) = (x ^ 2 + 1) / x ^ 2 by field_simp, div_pow, ← pow_mul]
  rw [hden, div_div_eq_mul_div]; congr 1
  rw [show x ^ (2 * n) = x ^ (2 * n - 1) * x by rw [← pow_succ, hk], ← mul_assoc, ← mul_pow,
    inv_mul_cancel₀ hx, one_pow, one_mul]
private lemma integral_real_prop : ∫ x : ℝ, (x ^ 2 + 1)⁻¹ = π := by
  simpa [add_comm] using integral_univ_inv_one_add_sq
private lemma sqAntideriv_spec :
    let F₂ : ℝ → ℝ := fun x ↦ x / (2 * (x ^ 2 + 1)) + (1 / 2) * arctan x
    (∀ x, HasDerivAt F₂ ((x ^ 2 + 1)⁻¹ ^ 2) x) ∧
      Tendsto F₂ atBot (𝓝 (-(π / 4))) ∧ Tendsto F₂ atTop (𝓝 (π / 4)) := by
  intro F₂
  refine ⟨fun x ↦ ?_, ?_, ?_⟩
  · have hd1 := (hasDerivAt_id x).fun_div
      (((hasDerivAt_pow 2 x).add_const 1).const_mul 2) (by positivity)
    have hd2 := (hasDerivAt_id x).arctan.const_mul (1 / 2 : ℝ)
    refine (hd1.add hd2).congr_deriv ?_; simp; field_simp; ring
  · have hb : Tendsto (fun x : ℝ ↦ x / (2 * (x ^ 2 + 1))) atBot (𝓝 0) := by
      have h := (tendsto_x_div_sq_pow (n := 1) le_rfl tendsto_inv_atBot_zero
        (eventually_ne_atBot 0)).const_mul (1 / 2 : ℝ)
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    rw [show -(π / 4) = 0 + 1 / 2 * -(π / 2) by ring]
    exact hb.add ((tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).const_mul (1 / 2 : ℝ))
  · have ht : Tendsto (fun x : ℝ ↦ x / (2 * (x ^ 2 + 1))) atTop (𝓝 0) := by
      have h := (tendsto_x_div_sq_pow (n := 1) le_rfl tendsto_inv_atTop_zero
        (eventually_ne_atTop 0)).const_mul (1 / 2 : ℝ)
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    rw [show π / 4 = 0 + 1 / 2 * (π / 2) by ring]
    exact ht.add ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul (1 / 2 : ℝ))
private lemma integral_real_prop_sq : ∫ x : ℝ, (x ^ 2 + 1)⁻¹ ^ 2 = π / 2 := by
  have ⟨hd, hb, ht⟩ := sqAntideriv_spec
  rw [integral_of_hasDerivAt_of_tendsto hd (integrable_inv_sq_add_one_pow (by omega)) hb ht]; ring
private lemma integral_real_prop_cube : ∫ x : ℝ, (x ^ 2 + 1)⁻¹ ^ 3 = 3 * π / 8 := by
  have ⟨hd₂, hb₂, ht₂⟩ := sqAntideriv_spec
  let F₃ : ℝ → ℝ := fun x ↦ x / (4 * (x ^ 2 + 1) ^ 2) +
    (3 / 4) * (x / (2 * (x ^ 2 + 1)) + (1 / 2) * arctan x)
  have hd : ∀ x, HasDerivAt F₃ ((x ^ 2 + 1)⁻¹ ^ 3) x := fun x ↦ by
    have hd1 := (hasDerivAt_id x).fun_div
      ((((hasDerivAt_pow 2 x).add_const 1).pow 2).const_mul 4) (by dsimp; positivity)
    refine (hd1.add ((hd₂ x).const_mul (3 / 4 : ℝ))).congr_deriv ?_; simp; field_simp; ring
  have hb : Tendsto F₃ atBot (𝓝 (-(3 * π / 16))) := by
    have h0 : Tendsto (fun x : ℝ ↦ x / (4 * (x ^ 2 + 1) ^ 2)) atBot (𝓝 0) := by
      have h := (tendsto_x_div_sq_pow (n := 2) (by omega) tendsto_inv_atBot_zero
        (eventually_ne_atBot 0)).const_mul (1 / 4 : ℝ)
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    rw [show -(3 * π / 16) = 0 + 3 / 4 * -(π / 4) by ring]
    exact h0.add (hb₂.const_mul (3 / 4 : ℝ))
  have ht : Tendsto F₃ atTop (𝓝 (3 * π / 16)) := by
    have h0 : Tendsto (fun x : ℝ ↦ x / (4 * (x ^ 2 + 1) ^ 2)) atTop (𝓝 0) := by
      have h := (tendsto_x_div_sq_pow (n := 2) (by omega) tendsto_inv_atTop_zero
        (eventually_ne_atTop 0)).const_mul (1 / 4 : ℝ)
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
    rw [show 3 * π / 16 = 0 + 3 / 4 * (π / 4) by ring]
    exact h0.add (ht₂.const_mul (3 / 4 : ℝ))
  rw [integral_of_hasDerivAt_of_tendsto hd (integrable_inv_sq_add_one_pow (by omega)) hb ht]; ring
private lemma integral_real_prop_shift4 : ∫ x : ℝ, (x ^ 2 + 4)⁻¹ = π / 2 := by
  have heq : (fun x : ℝ ↦ (x ^ 2 + 4)⁻¹) = fun x : ℝ ↦ (1 / 4 : ℝ) * (1 + ((1 / 2) * x) ^ 2)⁻¹ := by
    ext x
    have h4 : x ^ 2 + 4 ≠ 0 := by positivity
    have h1 : 1 + (1 / 2 * x) ^ 2 ≠ 0 := by positivity
    field_simp; ring
  rw [heq, integral_const_mul, integral_univ_inv_one_add_mul_sq, abs_of_pos (by norm_num)]; ring
private lemma integral_real_prop_sq_mul_shift4 :
    ∫ x : ℝ, (x ^ 2 + 1)⁻¹ ^ 2 * (x ^ 2 + 4)⁻¹ = π / 9 := by
  have heq : (fun x : ℝ ↦ (x ^ 2 + 1)⁻¹ ^ 2 * (x ^ 2 + 4)⁻¹) = fun x : ℝ ↦
      ((1 / 3) * (x ^ 2 + 1)⁻¹ ^ 2 - (1 / 9) * (x ^ 2 + 1)⁻¹) + (1 / 9) * (x ^ 2 + 4)⁻¹ := by
    ext x
    have h1 : x ^ 2 + 1 ≠ 0 := by positivity
    have h4 : x ^ 2 + 4 ≠ 0 := by positivity
    field_simp; ring
  have hsub : Integrable (fun x : ℝ ↦ (1 / 3) * (x ^ 2 + 1)⁻¹ ^ 2 - (1 / 9) * (x ^ 2 + 1)⁻¹) :=
    ((integrable_inv_sq_add_one_pow (n := 2) (by omega)).const_mul _).sub
      (integrable_inv_sq_add_one.const_mul _)
  have hint4 : Integrable (fun x : ℝ ↦ (1 / 9 : ℝ) * (x ^ 2 + 4)⁻¹) :=
    (integrable_inv_sq_add_one.const_mul (1 / 9 : ℝ)).mono
      ((cont_inv_sq 4 (by norm_num)).const_mul _).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        gcongr; linarith)
  rw [heq, integral_add hsub hint4, integral_sub
    ((integrable_inv_sq_add_one_pow (n := 2) (by omega)).const_mul _)
    (integrable_inv_sq_add_one.const_mul _), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_real_prop_sq, integral_real_prop, integral_real_prop_shift4]; ring
private lemma integral_real_prop_conv (x : ℝ) :
    ∫ l : ℝ, (l ^ 2 + 1)⁻¹ * ((x - l) ^ 2 + 1)⁻¹ = 2 * π / (x ^ 2 + 4) := by
  by_cases hx : x = 0
  · subst x; simp only [zero_sub, neg_sq, zero_pow (by norm_num : 2 ≠ 0), zero_add, ← sq,
      integral_real_prop_sq]; ring
  · let G : ℝ → ℝ := fun l ↦
      (1 / (x * (x ^ 2 + 4))) * Real.log ((l ^ 2 + 1) / ((l - x) ^ 2 + 1)) +
        (1 / (x ^ 2 + 4)) * (arctan l + arctan (l - x))
    have hd : ∀ l : ℝ, HasDerivAt G ((l ^ 2 + 1)⁻¹ * ((x - l) ^ 2 + 1)⁻¹) l := fun l ↦ by
      have hG : G = fun t ↦ (1 / (x * (x ^ 2 + 4))) *
          (Real.log (t ^ 2 + 1) - Real.log ((t - x) ^ 2 + 1)) +
          (1 / (x ^ 2 + 4)) * (arctan t + arctan (t - x)) := by
        dsimp only [G]; ext t; rw [Real.log_div (by positivity) (by positivity)]
      have hl1 := ((hasDerivAt_pow 2 l).add_const 1).log (by positivity)
      have hl2 := ((((hasDerivAt_id l).sub_const x).pow 2).add_const 1).log
        (by dsimp; positivity)
      have hder := ((hl1.sub hl2).const_mul (1 / (x * (x ^ 2 + 4)))).add
        (((hasDerivAt_id l).arctan.add ((hasDerivAt_id l).sub_const x).arctan).const_mul
          (1 / (x ^ 2 + 4)))
      refine hG.symm ▸ hder.congr_deriv ?_
      have h1 : l ^ 2 + 1 ≠ 0 := by positivity
      have h2 : (l - x) ^ 2 + 1 ≠ 0 := by positivity
      have h3 : x ^ 2 + 4 ≠ 0 := by positivity
      have h4 : (x - l) ^ 2 + 1 ≠ 0 := by positivity
      simp only [one_div, mul_inv_rev, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq,
        mul_one, Pi.pow_apply]
      rw [show (x - l) ^ 2 = (l - x) ^ 2 by ring] at *; field_simp; ring
    have hlog : ∀ {F : Filter ℝ}, Tendsto (fun l : ℝ ↦ l⁻¹) F (𝓝 0) → (∀ᶠ l in F, l ≠ 0) →
        Tendsto (fun l : ℝ ↦ Real.log ((l ^ 2 + 1) / ((l - x) ^ 2 + 1))) F (𝓝 0) := by
      intro F hinv hne
      have hrat : Tendsto (fun l : ℝ ↦ (1 + l⁻¹ ^ 2) / ((1 - x * l⁻¹) ^ 2 + l⁻¹ ^ 2)) F (𝓝 1) := by
        have hlim : (1 : ℝ) = (1 + (0 : ℝ) ^ 2) / ((1 - x * 0) ^ 2 + (0 : ℝ) ^ 2) := by norm_num
        conv_rhs => rw [hlim]
        exact ((tendsto_const_nhds (x := (1 : ℝ))).add (hinv.pow 2)).div
          ((((tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.const_mul x)).pow 2).add
            (hinv.pow 2)) (by norm_num)
      have hq : Tendsto (fun l : ℝ ↦ (l ^ 2 + 1) / ((l - x) ^ 2 + 1)) F (𝓝 1) :=
        hrat.congr' (hne.mono fun l hl ↦ by
          have h2 : (l - x) ^ 2 + 1 ≠ 0 := by positivity
          have h3 : (1 - x * l⁻¹) ^ 2 + l⁻¹ ^ 2 ≠ 0 := by
            rw [show (1 - x * l⁻¹) ^ 2 + l⁻¹ ^ 2 = ((l - x) ^ 2 + 1) / l ^ 2 by field_simp]
            positivity
          field_simp)
      simpa [Function.comp_def, Real.log_one] using
        (Real.continuousAt_log one_ne_zero).tendsto.comp hq
    have hb : Tendsto G atBot (𝓝 (-(π / (x ^ 2 + 4)))) := by
      have ha1 := tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
      have ha2 : Tendsto (fun l : ℝ ↦ arctan (l - x)) atBot (𝓝 (-(π / 2))) := by
        simpa [Function.comp_def, sub_eq_add_neg] using
          (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
            (tendsto_atBot_add_const_right _ (-x) tendsto_id)
      have hl := (hlog tendsto_inv_atBot_zero (eventually_ne_atBot 0)).const_mul
        (1 / (x * (x ^ 2 + 4)))
      rw [show -(π / (x ^ 2 + 4)) =
        1 / (x * (x ^ 2 + 4)) * 0 + 1 / (x ^ 2 + 4) * (-(π / 2) + -(π / 2)) by ring]
      exact hl.add ((ha1.add ha2).const_mul (1 / (x ^ 2 + 4)))
    have ht : Tendsto G atTop (𝓝 (π / (x ^ 2 + 4))) := by
      have ha1 := tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
      have ha2 : Tendsto (fun l : ℝ ↦ arctan (l - x)) atTop (𝓝 (π / 2)) := by
        simpa [Function.comp_def, sub_eq_add_neg] using
          (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
            (tendsto_atTop_add_const_right _ (-x) tendsto_id)
      have hl := (hlog tendsto_inv_atTop_zero (eventually_ne_atTop 0)).const_mul
        (1 / (x * (x ^ 2 + 4)))
      rw [show π / (x ^ 2 + 4) =
        1 / (x * (x ^ 2 + 4)) * 0 + 1 / (x ^ 2 + 4) * (π / 2 + π / 2) by ring]
      exact hl.add ((ha1.add ha2).const_mul (1 / (x ^ 2 + 4)))
    have hint : Integrable (fun l : ℝ ↦ (l ^ 2 + 1)⁻¹ * ((x - l) ^ 2 + 1)⁻¹) :=
      integrable_inv_sq_add_one.mono
        (((cont_inv_sq 1 zero_lt_one).mul ((Continuous.inv₀ (by fun_prop)
          fun l ↦ by positivity))).aestronglyMeasurable)
        (Eventually.of_forall fun l ↦ by
          rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity)
            (inv_le_one_of_one_le₀ (by linarith [sq_nonneg (x - l)])))
    rw [integral_of_hasDerivAt_of_tendsto hd hint hb ht]; ring

private lemma bdd_inv_sq_conv (k q : ℝ) : 2 * π / ((k - q) ^ 2 + 4) ≤ π / 2 := by
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg (k - q), Real.pi_pos]

private lemma bubble_1d_zero : bubbleIntegral 1 1 0 = 1 / 4 := by
  rw [bubbleIntegral_apply, loopNorm_apply, pow_one, ← e1D_mp.integral_comp']
  simp_rw [zero_sub, phiPropagator_neg, phiProp_e1D, ← sq, integral_real_prop_sq]
  have hp : π ≠ 0 := pi_ne_zero; field_simp; ring

/-- Tadpole counterexample (`d = 1, m = 1, λ = 1, p = 0`): paper `-3/128` vs repaired `-3/64`. -/
theorem errata_tadpole_coeff_counterexample :
    tadpolePaperTerm 1 1 1 0 = -(3 / 128 : ℝ) ∧
      tadpoleRepairedTerm 1 1 1 0 = -(3 / 64 : ℝ) ∧
      tadpolePaperTerm 1 1 1 0 ≠ tadpoleRepairedTerm 1 1 1 0 := by
  have hb : tadpoleBaseIntegral 1 1 0 = 3 / 16 := by
    rw [tadpoleBaseIntegral_apply, loopNorm_apply, pow_one, ← e1D_mp.integral_comp']
    simp_rw [sub_zero, phiProp_e1D, show ∀ x : ℝ, (x ^ 2 + 1)⁻¹ ^ 2 * (x ^ 2 + 1)⁻¹ =
      (x ^ 2 + 1)⁻¹ ^ 3 from fun x ↦ by ring, integral_real_prop_cube]
    have hp : π ≠ 0 := pi_ne_zero; field_simp; ring
  have hl : loopNorm 1 * ∫ l : EuclideanSpace ℝ (Fin 1), phiPropagator 1 l = 1 / 2 := by
    rw [loopNorm_apply, pow_one, ← e1D_mp.integral_comp']
    simp_rw [phiProp_e1D, integral_real_prop]; have hp : π ≠ 0 := pi_ne_zero; field_simp
  have h1 : tadpolePaperTerm 1 1 1 0 = -(3 / 128 : ℝ) := by
    rw [tadpolePaperTerm_apply, hb, hl]; norm_num
  have h2 : tadpoleRepairedTerm 1 1 1 0 = -(3 / 64 : ℝ) := by
    rw [tadpoleRepairedTerm_apply, hb, hl]; norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Three-loop counterexample (`d = 1, m = 1, λ = 1, p = 0`): paper `1/576`, chain `1/512`,
Fig. 4 `≥ 9/4096`. -/
theorem errata_threeLoop_integral_counterexample :
    threeLoopPaperTerm 1 1 1 0 = (1 / 576 : ℝ) ∧
      threeLoopChainTerm 1 1 1 0 = (1 / 512 : ℝ) ∧
      (9 / 4096 : ℝ) ≤ threeLoopFig4Term 1 1 1 0 ∧
      threeLoopPaperTerm 1 1 1 0 ≠ threeLoopChainTerm 1 1 1 0 ∧
      threeLoopPaperTerm 1 1 1 0 ≠ threeLoopFig4Term 1 1 1 0 := by
  have hpi : π ≠ 0 := pi_ne_zero
  have hconv : ∀ k : ℝ, loopNorm 1 * ∫ l : EuclideanSpace ℝ (Fin 1),
      phiPropagator 1 l * phiPropagator 1 (e1D k - l) = (k ^ 2 + 4)⁻¹ := fun k ↦ by
    rw [loopNorm_apply, pow_one, ← e1D_mp.integral_comp']
    simp_rw [phiProp_e1D, phiProp_e1D_sub, integral_real_prop_conv]; field_simp
  have hpaper : threeLoopPaperTerm 1 1 1 0 = (1 / 576 : ℝ) := by
    rw [threeLoopPaperTerm_apply]
    have hq : loopNorm 1 * ∫ q : EuclideanSpace ℝ (Fin 1),
        phiPropagator 1 q * phiPropagator 1 q = 1 / 4 := by
      simpa [bubbleIntegral_apply, zero_sub, phiPropagator_neg] using bubble_1d_zero
    simp_rw [zero_sub, phiPropagator_neg, hq]
    rw [← e1D_mp.integral_comp']
    simp_rw [phiProp_e1D, hconv]
    rw [loopNorm_apply, pow_one,
      show (fun k : ℝ ↦ (k ^ 2 + 1)⁻¹ * (k ^ 2 + 1)⁻¹ * (k ^ 2 + 4)⁻¹ * (1 / 4 : ℝ)) =
        fun k ↦ (1 / 4 : ℝ) * ((k ^ 2 + 1)⁻¹ ^ 2 * (k ^ 2 + 4)⁻¹) from by ext k; ring,
      integral_const_mul, integral_real_prop_sq_mul_shift4]
    field_simp; ring
  have hchain : threeLoopChainTerm 1 1 1 0 = (1 / 512 : ℝ) := by
    rw [threeLoopChainTerm_apply, bubble_1d_zero]; norm_num
  have hfig4 : (9 / 4096 : ℝ) ≤ threeLoopFig4Term 1 1 1 0 := by
    rw [threeLoopFig4Term_apply, loopNorm_apply, pow_one]
    simp_rw [zero_sub, phiPropagator_neg, ← e1D_mp.integral_comp', ← e1D_sub, phiProp_e1D]
    let f : ℝ → ℝ → ℝ := fun k q ↦
      ((k ^ 2 + 1)⁻¹ ^ 2 * (q ^ 2 + 1)⁻¹ ^ 2) * (2 * π / ((k - q) ^ 2 + 4))
    have hinner : ∀ k q : ℝ,
        (∫ l : ℝ, (k ^ 2 + 1)⁻¹ * (k ^ 2 + 1)⁻¹ * (l ^ 2 + 1)⁻¹ * ((k - q - l) ^ 2 + 1)⁻¹ *
          (q ^ 2 + 1)⁻¹ * (q ^ 2 + 1)⁻¹) = f k q := fun k q ↦ by
      rw [show (fun l : ℝ ↦ (k ^ 2 + 1)⁻¹ * (k ^ 2 + 1)⁻¹ * (l ^ 2 + 1)⁻¹ *
          ((k - q - l) ^ 2 + 1)⁻¹ * (q ^ 2 + 1)⁻¹ * (q ^ 2 + 1)⁻¹) =
          fun l ↦ ((k ^ 2 + 1)⁻¹ ^ 2 * (q ^ 2 + 1)⁻¹ ^ 2) *
            ((l ^ 2 + 1)⁻¹ * ((k - q - l) ^ 2 + 1)⁻¹) from by ext l; ring,
        integral_const_mul, integral_real_prop_conv]
    simp_rw [hinner]
    have hf_int : ∀ k, Integrable (f k) := fun k ↦
      ((integrable_inv_sq_add_one_pow (n := 2) (by omega)).const_mul
        ((π / 2) * (k ^ 2 + 1)⁻¹ ^ 2)).mono
        ((((cont_inv_sq 1 zero_lt_one).pow 2).const_mul _ |>.mul
          (continuous_const.div (by fun_prop) fun q ↦ by positivity)).aestronglyMeasurable)
        (Eventually.of_forall fun q ↦ by
          have hb := bdd_inv_sq_conv k q
          rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
          calc f k q ≤ ((k ^ 2 + 1)⁻¹ ^ 2 * (q ^ 2 + 1)⁻¹ ^ 2) * (π / 2) := by
                dsimp only [f]; gcongr
            _ = π / 2 * (k ^ 2 + 1)⁻¹ ^ 2 * (q ^ 2 + 1)⁻¹ ^ 2 := by ring)
    have hlow : ∀ k q, (π / 2) * (k ^ 2 + 1)⁻¹ ^ 3 * (q ^ 2 + 1)⁻¹ ^ 3 ≤ f k q := fun k q ↦ by
      have hkq : (k - q) ^ 2 + 4 ≤ 4 * (k ^ 2 + 1) * (q ^ 2 + 1) := by
        nlinarith [sq_nonneg (2 * k * q), sq_nonneg (k + q)]
      have hinv : (π / 2) * (k ^ 2 + 1)⁻¹ * (q ^ 2 + 1)⁻¹ ≤ 2 * π / ((k - q) ^ 2 + 4) := by
        rw [show (π / 2) * (k ^ 2 + 1)⁻¹ * (q ^ 2 + 1)⁻¹ =
            2 * π / (4 * (k ^ 2 + 1) * (q ^ 2 + 1)) by
          have h1 : k ^ 2 + 1 ≠ 0 := by positivity
          have h2 : q ^ 2 + 1 ≠ 0 := by positivity
          field_simp; ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hkq
      calc (π / 2) * (k ^ 2 + 1)⁻¹ ^ 3 * (q ^ 2 + 1)⁻¹ ^ 3
          = ((k ^ 2 + 1)⁻¹ ^ 2 * (q ^ 2 + 1)⁻¹ ^ 2) *
              ((π / 2) * (k ^ 2 + 1)⁻¹ * (q ^ 2 + 1)⁻¹) := by ring
        _ ≤ ((k ^ 2 + 1)⁻¹ ^ 2 * (q ^ 2 + 1)⁻¹ ^ 2) * (2 * π / ((k - q) ^ 2 + 4)) := by gcongr
    have hq_low : ∀ k, (π / 2) * (3 * π / 8) * (k ^ 2 + 1)⁻¹ ^ 3 ≤ ∫ q, f k q := fun k ↦ by
      calc (π / 2) * (3 * π / 8) * (k ^ 2 + 1)⁻¹ ^ 3
          = ∫ q : ℝ, (π / 2) * (k ^ 2 + 1)⁻¹ ^ 3 * (q ^ 2 + 1)⁻¹ ^ 3 := by
            rw [show (fun q : ℝ ↦ (π / 2) * (k ^ 2 + 1)⁻¹ ^ 3 * (q ^ 2 + 1)⁻¹ ^ 3) =
              fun q ↦ ((π / 2) * (k ^ 2 + 1)⁻¹ ^ 3) * (q ^ 2 + 1)⁻¹ ^ 3 from by ext; ring,
              integral_const_mul, integral_real_prop_cube]; ring
        _ ≤ ∫ q : ℝ, f k q :=
            integral_mono ((integrable_inv_sq_add_one_pow (n := 3) (by omega)).const_mul _)
              (hf_int k) (hlow k)
    have hint_k : Integrable (fun k : ℝ ↦ ∫ q, f k q) := by
      have hcont : Continuous (fun k : ℝ ↦ ∫ q, f k q) :=
        continuous_of_dominated (fun k ↦ (hf_int k).aestronglyMeasurable)
          (fun k ↦ Eventually.of_forall fun q ↦ by
            have hk1 : (k ^ 2 + 1)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity)
              (inv_le_one_of_one_le₀ (by linarith [sq_nonneg k]))
            have hb := bdd_inv_sq_conv k q
            rw [Real.norm_of_nonneg (by positivity)]
            calc f k q ≤ (1 * (q ^ 2 + 1)⁻¹ ^ 2) * (π / 2) := by dsimp only [f]; gcongr
              _ = (π / 2) * (q ^ 2 + 1)⁻¹ ^ 2 := by ring)
          ((integrable_inv_sq_add_one_pow (n := 2) (by omega)).const_mul (π / 2))
          (Eventually.of_forall fun q ↦ (((cont_inv_sq 1 zero_lt_one).pow 2).mul
            continuous_const).mul (continuous_const.div (by fun_prop) fun x ↦ by positivity))
      refine ((integrable_inv_sq_add_one_pow (n := 2) (by omega)).const_mul (π ^ 2 / 4)).mono
        hcont.aestronglyMeasurable (Eventually.of_forall fun k ↦ ?_)
      have hnn : 0 ≤ ∫ q, f k q := integral_nonneg fun q ↦ by positivity
      have hub : ∫ q, f k q ≤ (π ^ 2 / 4) * (k ^ 2 + 1)⁻¹ ^ 2 := by
        calc ∫ q, f k q ≤ ∫ q : ℝ, ((π / 2) * (k ^ 2 + 1)⁻¹ ^ 2) * (q ^ 2 + 1)⁻¹ ^ 2 :=
              integral_mono (hf_int k)
                ((integrable_inv_sq_add_one_pow (n := 2) (by omega)).const_mul _)
                fun q ↦ by
                  have hb := bdd_inv_sq_conv k q
                  calc f k q ≤ ((k ^ 2 + 1)⁻¹ ^ 2 * (q ^ 2 + 1)⁻¹ ^ 2) * (π / 2) := by
                        dsimp only [f]; gcongr
                    _ = ((π / 2) * (k ^ 2 + 1)⁻¹ ^ 2) * (q ^ 2 + 1)⁻¹ ^ 2 := by ring
          _ = (π ^ 2 / 4) * (k ^ 2 + 1)⁻¹ ^ 2 := by
              rw [integral_const_mul, integral_real_prop_sq]; ring
      rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity)]; exact hub
    have hk_low : 9 * π ^ 3 / 128 ≤ ∫ k : ℝ, ∫ q : ℝ, f k q := by
      calc 9 * π ^ 3 / 128
          = ∫ k : ℝ, (π / 2) * (3 * π / 8) * (k ^ 2 + 1)⁻¹ ^ 3 := by
            rw [integral_const_mul, integral_real_prop_cube]; ring
        _ ≤ ∫ k : ℝ, ∫ q : ℝ, f k q :=
            integral_mono ((integrable_inv_sq_add_one_pow (n := 3) (by omega)).const_mul _)
              hint_k hq_low
    calc (9 / 4096 : ℝ) = (1 ^ 2 / 4) * (2 * π)⁻¹ ^ 3 * (9 * π ^ 3 / 128) := by field_simp; ring
      _ ≤ (1 ^ 2 / 4) * (2 * π)⁻¹ ^ 3 * ∫ k : ℝ, ∫ q : ℝ, f k q := by gcongr
  exact ⟨hpaper, hchain, hfig4, by rw [hpaper, hchain]; norm_num, fun heq ↦ by linarith⟩

end Papers.arxiv_2501_17138
