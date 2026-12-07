module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. Vega-Sánchez, V. H. Garzón Pacheco,
   N. V. Orozco Garzón, H. R. Carvajal Mora, F. J. López-Martínez, "Understanding the Role of
   Phase and Position Design in Fluid Reconfigurable Intelligent Surfaces", arXiv:2511.18663
   (v1), https://arxiv.org/abs/2511.18663. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2511_18663.PerformanceAnalysis
public import Papers.arxiv_2511_18663.SystemModel

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Nakagami.Moments

/-!
# Comparative Benchmark: FRIS vs. Conventional RIS (SPO & Joint BF+PS)

Formalization of the comparative benchmark findings (Abstract items (i)–(ii) and Section 5) of
J. D. Vega-Sánchez, V. H. Garzón Pacheco, N. V. Orozco Garzón, H. R. Carvajal Mora, and
F. J. López-Martínez, *Understanding the Role of Phase and Position Design in Fluid
Reconfigurable Intelligent Surfaces* (`main.tex`,
`arXiv:2511.18663v1`), proved under standard Lean axioms. Spatial correlation and diversity
collapse in Compact RIS (Abstract item (iii)) are formalized in
`Papers.arxiv_2511_18663.CorrelationDiversity`.

## Main declarations

* **Channel Selection & Coherent Magnitude**: `selectVector`, `selectRows`, `coherentChannelMag`,
  `coherentSNR`, `receivedSNR_le_coherentSNR`, `coherentSNR_attained`.
* **Finding (i) — Spatial Position Optimization (SPO) Without Phase Design**: `gridPointByIndex`,
  `conventionalRisSelector`, `spoMaxReceivedSNR`, `spo_dominates_conventionalRis_fixed_phase`,
  `spoMaxReceivedSNR_attained`, `snrOutageProb`,
  `snrOutageProb_spoMaxReceivedSNR_le_conventionalRis`,
  `outageProb_spoMaxReceivedSNR_le_conventionalRis`, `bestCandidateSNR`,
  `bestCandidateSNR_outage_eq_pow`, `bestCandidateSNR_outage_lt`, `rayleigh_subarea_selection_gain`.
* **Finding (ii) — Distributional Invariance Under Joint BF+PS & Array Gain**:
  `map_selectVector_properComplexGaussian`, `map_selectVector_frisUserChannelLaw`,
  `map_selectedChannels_eq_of_same_submatrix`, `outageProb_eq_of_same_submatrix`,
  `outageProb_eq_of_uncorrelated_injective`, `optChannelMag`, `receivedSNR_le_sq_optChannelMag`,
  `optChannelMag_attained`, `optChannelMag_eq_mrt`, `optChannelMag_eq_sSup_p2`,
  `outageProb_optChannelMag_eq_of_same_submatrix`, `outageProb_optChannelMag_jakes_eq_of_dist_eq`,
  `outageProb_optChannelMag_uncorrelated_eq`, `spoOptChannelMag`,
  `spoOptChannelMag_dominates_conventionalRis`, `outageProb_spoOptChannelMag_le_conventionalRis`,
  `integral_prod_nakagami_one`, `variance_prod_nakagami_one`,
  `variance_coherentChannelMag_uncorrelated`, `integral_sq_coherentChannelMag_uncorrelated`,
  `integral_coherentSNR_uncorrelated`, `integral_receivedSNR_noncoherent_uncorrelated`,
  `iIndepFun_eval_properComplexGaussianMeasure_one`,
  `variance_coherentChannelMag_uncorrelated_of_gaussianLaw`.

## Source correspondence

* `main.tex` (`arXiv:2511.18663v1`):
  - Abstract (i) & Section 5 (Fig. 2b): `spo_dominates_conventionalRis_fixed_phase`,
    `outageProb_spoMaxReceivedSNR_le_conventionalRis`, `bestCandidateSNR_outage_lt`,
    `rayleigh_subarea_selection_gain`.
  - Abstract (ii) & Section 5 (Fig. 2c, Fig. 3): `map_selectVector_frisUserChannelLaw`,
    `outageProb_eq_of_same_submatrix`, `optChannelMag`, `optChannelMag_attained`,
    `optChannelMag_eq_mrt`, `outageProb_optChannelMag_eq_of_same_submatrix`,
    `outageProb_optChannelMag_jakes_eq_of_dist_eq`, `outageProb_optChannelMag_uncorrelated_eq`,
    `spoOptChannelMag_dominates_conventionalRis`, `outageProb_spoOptChannelMag_le_conventionalRis`,
    `integral_coherentSNR_uncorrelated`, `variance_coherentChannelMag_uncorrelated_of_gaussianLaw`.

## Formalization notes

* None in Section 5; the repaired Proposition 1 formula (`proposition1_repaired`) used in the
  joint benchmark witness is documented in `Papers/arxiv_2511_18663/PerformanceAnalysis.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_18663

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology

/-! ### 1. Channel Selection & Coherent Magnitude Functional -/

/-- Restriction of a grid channel vector `h : Fin N → ℂ` to `M` selected indices
`sel : Fin M → Fin N`. -/
@[expose] def selectVector {N M : ℕ} (sel : Fin M → Fin N) (h : Fin N → ℂ) : Fin M → ℂ :=
  fun m ↦ h (sel m)

/-- Definitional unfolding of `selectVector`. -/
lemma selectVector_def {N M : ℕ} (sel : Fin M → Fin N) (h : Fin N → ℂ) :
    selectVector sel h = fun m ↦ h (sel m) := rfl

/-- Coordinate evaluation of `selectVector`. -/
@[simp, grind =]
lemma selectVector_apply {N M : ℕ} (sel : Fin M → Fin N) (h : Fin N → ℂ) (m : Fin M) :
    selectVector sel h m = h (sel m) := rfl

/-- Composing two index selectors corresponds to composing their `selectVector` maps. -/
lemma selectVector_comp {N M K : ℕ} (sel₁ : Fin M → Fin N) (sel₂ : Fin K → Fin M) (h : Fin N → ℂ) :
    selectVector sel₂ (selectVector sel₁ h) = selectVector (sel₁ ∘ sel₂) h := rfl

/-- `selectVector sel` is Borel measurable. -/
@[fun_prop]
lemma measurable_selectVector {N M : ℕ} (sel : Fin M → Fin N) :
    Measurable (selectVector (N := N) (M := M) sel) :=
  Measurable.of_eval fun m ↦ measurable_pi_apply (sel m)

/-- Row selection of a BS-to-grid channel matrix `G : Matrix (Fin N) (Fin L) ℂ` along
`sel : Fin M → Fin N`. -/
@[expose] def selectRows {N M L : ℕ} (sel : Fin M → Fin N) (G : Matrix (Fin N) (Fin L) ℂ) :
    Matrix (Fin M) (Fin L) ℂ := Matrix.of fun m l ↦ G (sel m) l

/-- Definitional unfolding of `selectRows`. -/
lemma selectRows_def {N M L : ℕ} (sel : Fin M → Fin N) (G : Matrix (Fin N) (Fin L) ℂ) :
    selectRows sel G = Matrix.of fun m l ↦ G (sel m) l := rfl

/-- Entry evaluation of `selectRows`. -/
@[simp, grind =]
lemma selectRows_apply {N M L : ℕ} (sel : Fin M → Fin N) (G : Matrix (Fin N) (Fin L) ℂ)
    (m : Fin M) (l : Fin L) : selectRows sel G m l = G (sel m) l := rfl

/-- Matrix-vector multiplication commutes with row selection. -/
@[simp]
lemma selectRows_mulVec_apply {N M L : ℕ} (sel : Fin M → Fin N)
    (G : Matrix (Fin N) (Fin L) ℂ) (w : Fin L → ℂ) (m : Fin M) :
    (selectRows sel G *ᵥ w) m = (G *ᵥ w) (sel m) := rfl

/-- `selectRows sel` is Borel measurable. -/
@[fun_prop]
lemma measurable_selectRows {N M L : ℕ} (sel : Fin M → Fin N) :
    Measurable (selectRows (N := N) (M := M) (L := L) sel) :=
  Measurable.of_eval_matrix _ fun m l ↦ (measurable_pi_apply l).comp (measurable_pi_apply (sel m))

/-- Coherent (phase-aligned) end-to-end channel magnitude `∑ m, ‖h m‖ * ‖(G *ᵥ w) m‖`. -/
@[expose] def coherentChannelMag {M L : ℕ} (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ)
    (w : Fin L → ℂ) : ℝ := ∑ m : Fin M, ‖h m‖ * ‖(G *ᵥ w) m‖

/-- Definitional unfolding of `coherentChannelMag`. -/
lemma coherentChannelMag_def {M L : ℕ} (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ)
    (w : Fin L → ℂ) : coherentChannelMag h G w = ∑ m : Fin M, ‖h m‖ * ‖(G *ᵥ w) m‖ := rfl

/-- `coherentChannelMag` is always nonnegative. -/
lemma coherentChannelMag_nonneg {M L : ℕ} (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ)
    (w : Fin L → ℂ) : 0 ≤ coherentChannelMag h G w :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)

/-- For a single-antenna BS (`L = 1`) with unit beamformer `w = fun _ ↦ 1`, `coherentChannelMag`
simplifies to `∑ m, ‖h m‖ * ‖G m 0‖`. -/
@[simp]
lemma coherentChannelMag_finOne {M : ℕ} (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin 1) ℂ) :
    coherentChannelMag h G (fun _ ↦ 1) = ∑ m : Fin M, ‖h m‖ * ‖G m 0‖ := by
  rw [coherentChannelMag_def]
  exact Finset.sum_congr rfl fun m _ ↦ by simp [Matrix.mulVec, dotProduct]

/-- Coherent (phase-aligned) received SNR `γ̄ * (∑ m, ‖h m‖ * ‖(G *ᵥ w) m‖)^2`. -/
@[expose] def coherentSNR {M L : ℕ} (γBar : ℝ) (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ)
    (w : Fin L → ℂ) : ℝ := γBar * (coherentChannelMag h G w) ^ 2

/-- Definitional unfolding of `coherentSNR`. -/
lemma coherentSNR_def {M L : ℕ} (γBar : ℝ) (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ)
    (w : Fin L → ℂ) : coherentSNR γBar h G w = γBar * (coherentChannelMag h G w) ^ 2 := rfl

/-- `coherentSNR` is nonnegative whenever `0 ≤ γBar`. -/
lemma coherentSNR_nonneg {M L : ℕ} {γBar : ℝ} (hγ : 0 ≤ γBar) (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) : 0 ≤ coherentSNR γBar h G w :=
  mul_nonneg hγ (sq_nonneg _)

/-- For any phase shifts `φ` and `0 ≤ γBar`, `receivedSNR` is bounded above by `coherentSNR`. -/
theorem receivedSNR_le_coherentSNR {M L : ℕ} {γBar : ℝ} (hγ : 0 ≤ γBar)
    (h : Fin M → ℂ) (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    receivedSNR γBar h φ G w ≤ coherentSNR γBar h G w :=
  receivedSNR_le_of_phase_alignment hγ h φ G w

/-- Co-phasing `φ m = -arg(h_m^*) - arg((G w)_m)` aligns every term of `effectiveChannel` to
the nonnegative real axis, yielding `coherentChannelMag h G w`. -/
theorem effectiveChannel_phase_aligned {M L : ℕ} (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    effectiveChannel h (fun m ↦ -Complex.arg (star (h m)) - Complex.arg ((G *ᵥ w) m)) G w =
      ((coherentChannelMag h G w : ℝ) : ℂ) := by
  rw [effectiveChannel_eq_single_sum, coherentChannelMag_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  set a : ℂ := star (h m); set b : ℂ := (G *ᵥ w) m
  have hexp : Complex.exp ((Complex.arg a : ℂ) * Complex.I) *
      Complex.exp (Complex.I * ((-Complex.arg a - Complex.arg b : ℝ) : ℂ)) *
      Complex.exp ((Complex.arg b : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, show (Complex.arg a : ℂ) * Complex.I +
      Complex.I * ((-Complex.arg a - Complex.arg b : ℝ) : ℂ) +
      (Complex.arg b : ℂ) * Complex.I =
        0 by simp only [Complex.ofReal_sub, Complex.ofReal_neg]; ring,
      Complex.exp_zero]
  calc a * Complex.exp (Complex.I * ((-Complex.arg a - Complex.arg b : ℝ) : ℂ)) * b
      = ((‖a‖ : ℂ) * Complex.exp ((Complex.arg a : ℂ) * Complex.I)) *
          Complex.exp (Complex.I * ((-Complex.arg a - Complex.arg b : ℝ) : ℂ)) *
          ((‖b‖ : ℂ) * Complex.exp ((Complex.arg b : ℂ) * Complex.I)) := by
        rw [Complex.norm_mul_exp_arg_mul_I a, Complex.norm_mul_exp_arg_mul_I b]
    _ = ((‖a‖ : ℂ) * (‖b‖ : ℂ)) * (Complex.exp ((Complex.arg a : ℂ) * Complex.I) *
          Complex.exp (Complex.I * ((-Complex.arg a - Complex.arg b : ℝ) : ℂ)) *
          Complex.exp ((Complex.arg b : ℂ) * Complex.I)) := by ring
    _ = ((‖h m‖ * ‖b‖ : ℝ) : ℂ) := by rw [hexp, mul_one, Complex.ofReal_mul]; simp [a]

/-- Co-phasing `φ m = -arg(h_m^*) - arg((G w)_m)` attains the coherent SNR upper bound
`coherentSNR γBar h G w`. -/
theorem coherentSNR_attained {M L : ℕ} (γBar : ℝ) (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    receivedSNR γBar h (fun m ↦ -Complex.arg (star (h m)) - Complex.arg ((G *ᵥ w) m)) G w =
      coherentSNR γBar h G w := by
  rw [receivedSNR_def, effectiveChannel_phase_aligned, Complex.norm_real,
    Real.norm_of_nonneg (coherentChannelMag_nonneg h G w), coherentSNR_def]

/-! ### 2. Finding (i): Spatial Position Optimization (SPO) Without Phase Design -/

/-- Row-major 2D grid position of linear index `n : Fin (Nh * Nv)` on an `Nh × Nv` preset grid. -/
@[expose] def gridPointByIndex (Nh Nv : ℕ) (dH dV : ℝ) (n : Fin (Nh * Nv)) :
    EuclideanSpace ℝ (Fin 2) :=
  gridPoint2D dH dV ((n : ℕ) / Nh) ((n : ℕ) % Nh)

/-- Definitional unfolding of `gridPointByIndex`. -/
lemma gridPointByIndex_def (Nh Nv : ℕ) (dH dV : ℝ) (n : Fin (Nh * Nv)) :
    gridPointByIndex Nh Nv dH dV n = gridPoint2D dH dV ((n : ℕ) / Nh) ((n : ℕ) % Nh) := rfl

/-- Every linearly indexed grid point belongs to `surfaceCandidateGrid Nh Nv dH dV`. -/
theorem gridPointByIndex_mem_surfaceCandidateGrid (Nh Nv : ℕ) (dH dV : ℝ) (n : Fin (Nh * Nv)) :
    gridPointByIndex Nh Nv dH dV n ∈ surfaceCandidateGrid Nh Nv dH dV := by
  have hn := n.isLt; have hNh : 0 < Nh := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hn
  exact gridPoint2D_mem_surfaceCandidateGrid dH dV (Nat.div_lt_of_lt_mul hn) (Nat.mod_lt n hNh)

/-- `gridPointByIndex Nh Nv dH dV` is injective whenever `0 < dH` and `0 < dV`. -/
theorem gridPointByIndex_injective (Nh Nv : ℕ) {dH dV : ℝ} (hdH : 0 < dH) (hdV : 0 < dV) :
    Function.Injective (gridPointByIndex Nh Nv dH dV) := by
  intro a b hab
  obtain ⟨hdiv, hmod⟩ := (gridPoint2D_eq_iff hdH.ne' hdV.ne' _ _ _ _).mp hab
  exact Fin.ext (by rw [← Nat.div_add_mod a Nh, ← Nat.div_add_mod b Nh, hdiv, hmod])

/-- Linear grid index selector `Fin (Mh * Mv) → Fin ((qh * Mh) * (qv * Mv))` corresponding to the
subarea-center Conventional RIS configuration. -/
def conventionalRisSelector (Mh Mv qh qv : ℕ) (hqh : 0 < qh) (hqv : 0 < qv)
    (m : Fin (Mh * Mv)) : Fin ((qh * Mh) * (qv * Mv)) :=
  have hm := m.isLt; have hMh : 0 < Mh := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hm
  have hc_lt : ((m : ℕ) % Mh) * qh + qh / 2 < qh * Mh := by
    have := Nat.div_lt_self hqh one_lt_two; have := Nat.mod_lt m hMh; nlinarith
  have hr_lt : ((m : ℕ) / Mh) * qv + qv / 2 < qv * Mv := by
    have := Nat.div_lt_self hqv one_lt_two; have := Nat.div_lt_of_lt_mul hm; nlinarith
  ⟨(((m : ℕ) / Mh) * qv + qv / 2) * (qh * Mh) + (((m : ℕ) % Mh) * qh + qh / 2), by
    calc _ < (((m : ℕ) / Mh) * qv + qv / 2) * (qh * Mh) + qh * Mh := Nat.add_lt_add_left hc_lt _
      _ = (((m : ℕ) / Mh) * qv + qv / 2 + 1) * (qh * Mh) := (Nat.succ_mul _ _).symm
      _ ≤ (qv * Mv) * (qh * Mh) := Nat.mul_le_mul_right (qh * Mh) hr_lt
      _ = (qh * Mh) * (qv * Mv) := mul_comm _ _⟩

/-- Composing `gridPointByIndex` with `conventionalRisSelector` recovers `conventionalRisConfig`. -/
theorem gridPointByIndex_conventionalRisSelector (Mh Mv qh qv : ℕ)
    (hqh : 0 < qh) (hqv : 0 < qv) (dH dV : ℝ) :
    gridPointByIndex (qh * Mh) (qv * Mv) dH dV ∘ conventionalRisSelector Mh Mv qh qv hqh hqv =
      conventionalRisConfig Mh Mv qh qv dH dV := by
  funext m; have hm := m.isLt
  have hMh : 0 < Mh := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hm
  have hNh : 0 < qh * Mh := Nat.mul_pos hqh hMh
  set c : ℕ := ((m : ℕ) % Mh) * qh + qh / 2; set r : ℕ := ((m : ℕ) / Mh) * qv + qv / 2
  have hc_lt : c < qh * Mh := by
    calc c < ((m : ℕ) % Mh) * qh + qh := Nat.add_lt_add_left (Nat.div_lt_self hqh one_lt_two) _
      _ = ((m : ℕ) % Mh + 1) * qh := (Nat.succ_mul _ qh).symm
      _ ≤ Mh * qh := Nat.mul_le_mul_right qh (Nat.mod_lt m hMh)
      _ = qh * Mh := mul_comm Mh qh
  change gridPoint2D dH dV ((r * (qh * Mh) + c) / (qh * Mh))
    ((r * (qh * Mh) + c) % (qh * Mh)) = conventionalRisConfig Mh Mv qh qv dH dV m
  rw [show (r * (qh * Mh) + c) / (qh * Mh) = r by
      rw [mul_comm r (qh * Mh), Nat.mul_add_div hNh, Nat.div_eq_of_lt hc_lt, add_zero],
    show (r * (qh * Mh) + c) % (qh * Mh) = c by
      rw [mul_comm r (qh * Mh), Nat.mul_add_mod, Nat.mod_eq_of_lt hc_lt],
    conventionalRisConfig_def]

/-- `conventionalRisSelector` is injective whenever `0 < qh` and `0 < qv`. -/
theorem conventionalRisSelector_injective (Mh Mv qh qv : ℕ) (hqh : 0 < qh) (hqv : 0 < qv) :
    Function.Injective (conventionalRisSelector Mh Mv qh qv hqh hqv) := by
  intro m₁ m₂ heq
  have hpos := congrArg (gridPointByIndex (qh * Mh) (qv * Mv) 1 1) heq
  have h1 := congrFun (gridPointByIndex_conventionalRisSelector Mh Mv qh qv hqh hqv 1 1) m₁
  have h2 := congrFun (gridPointByIndex_conventionalRisSelector Mh Mv qh qv hqh hqv 1 1) m₂
  dsimp only [Function.comp_apply] at h1 h2; rw [h1, h2] at hpos
  exact (isFeasiblePositionConfig_conventionalRisConfig hqh hqv zero_lt_one zero_lt_one
    (by simp; omega)).injective_of_pos zero_lt_one hpos

/-- `conventionalRisSelector` induces a feasible FRIS position configuration in `subareaByIndex`. -/
theorem isFeasiblePositionConfig_conventionalRisSelector {Mh Mv qh qv : ℕ}
    (hqh : 0 < qh) (hqv : 0 < qv) {dH dV D : ℝ} (hdH : 0 < dH) (hdV : 0 < dV)
    (hD : D ≤ min ((qh : ℝ) * dH) ((qv : ℝ) * dV)) :
    IsFeasiblePositionConfig (subareaByIndex Mh Mv qh qv dH dV) D
      (gridPointByIndex (qh * Mh) (qv * Mv) dH dV ∘
        conventionalRisSelector Mh Mv qh qv hqh hqv) := by
  rw [gridPointByIndex_conventionalRisSelector]
  exact isFeasiblePositionConfig_conventionalRisConfig hqh hqv hdH hdV hD

/-- Maximum received SNR achievable by feasible FRIS position selections on the
`(q_h M_h) × (q_v M_v)` preset grid for fixed phase shifts `φ` and beamforming vector `w`. -/
@[expose] def spoMaxReceivedSNR (Mh Mv qh qv L : ℕ) (dH dV D γBar : ℝ)
    (h_grid : Fin ((qh * Mh) * (qv * Mv)) → ℂ)
    (G_grid : Matrix (Fin ((qh * Mh) * (qv * Mv))) (Fin L) ℂ)
    (φ : Fin (Mh * Mv) → ℝ) (w : Fin L → ℂ) : ℝ :=
  sSup {γ : ℝ | ∃ sel : Fin (Mh * Mv) → Fin ((qh * Mh) * (qv * Mv)),
    IsFeasiblePositionConfig (subareaByIndex Mh Mv qh qv dH dV) D
      (gridPointByIndex (qh * Mh) (qv * Mv) dH dV ∘ sel) ∧
    γ = receivedSNR γBar (selectVector sel h_grid) φ (selectRows sel G_grid) w}

/-- Definitional unfolding of `spoMaxReceivedSNR`. -/
lemma spoMaxReceivedSNR_def (Mh Mv qh qv L : ℕ) (dH dV D γBar : ℝ)
    (h_grid : Fin ((qh * Mh) * (qv * Mv)) → ℂ)
    (G_grid : Matrix (Fin ((qh * Mh) * (qv * Mv))) (Fin L) ℂ)
    (φ : Fin (Mh * Mv) → ℝ) (w : Fin L → ℂ) :
    spoMaxReceivedSNR Mh Mv qh qv L dH dV D γBar h_grid G_grid φ w =
      sSup {γ : ℝ | ∃ sel : Fin (Mh * Mv) → Fin ((qh * Mh) * (qv * Mv)),
        IsFeasiblePositionConfig (subareaByIndex Mh Mv qh qv dH dV) D
          (gridPointByIndex (qh * Mh) (qv * Mv) dH dV ∘ sel) ∧
        γ = receivedSNR γBar (selectVector sel h_grid) φ (selectRows sel G_grid) w} := rfl

private lemma finite_spoAchievableSet (Mh Mv qh qv L : ℕ) (dH dV D γBar : ℝ)
    (h_grid : Fin ((qh * Mh) * (qv * Mv)) → ℂ)
    (G_grid : Matrix (Fin ((qh * Mh) * (qv * Mv))) (Fin L) ℂ)
    (φ : Fin (Mh * Mv) → ℝ) (w : Fin L → ℂ) :
    {γ : ℝ | ∃ sel : Fin (Mh * Mv) → Fin ((qh * Mh) * (qv * Mv)),
      IsFeasiblePositionConfig (subareaByIndex Mh Mv qh qv dH dV) D
        (gridPointByIndex (qh * Mh) (qv * Mv) dH dV ∘ sel) ∧
      γ = receivedSNR γBar (selectVector sel h_grid) φ (selectRows sel G_grid) w}.Finite := by
  refine (Set.finite_range fun sel : Fin (Mh * Mv) → Fin ((qh * Mh) * (qv * Mv)) ↦
    receivedSNR γBar (selectVector sel h_grid) φ (selectRows sel G_grid) w).subset ?_
  rintro γ ⟨sel, _, rfl⟩; exact ⟨sel, rfl⟩

/-- Any feasible FRIS selector achieves at most `spoMaxReceivedSNR`. -/
theorem le_spoMaxReceivedSNR_of_feasible {Mh Mv qh qv L : ℕ} {dH dV D γBar : ℝ}
    {h_grid : Fin ((qh * Mh) * (qv * Mv)) → ℂ}
    {G_grid : Matrix (Fin ((qh * Mh) * (qv * Mv))) (Fin L) ℂ}
    {φ : Fin (Mh * Mv) → ℝ} {w : Fin L → ℂ} {sel : Fin (Mh * Mv) → Fin ((qh * Mh) * (qv * Mv))}
    (hsel : IsFeasiblePositionConfig (subareaByIndex Mh Mv qh qv dH dV) D
      (gridPointByIndex (qh * Mh) (qv * Mv) dH dV ∘ sel)) :
    receivedSNR γBar (selectVector sel h_grid) φ (selectRows sel G_grid) w ≤
      spoMaxReceivedSNR Mh Mv qh qv L dH dV D γBar h_grid G_grid φ w :=
  le_csSup (finite_spoAchievableSet Mh Mv qh qv L dH dV D γBar h_grid G_grid φ w).bddAbove
    ⟨sel, hsel, rfl⟩

/-- Deterministic SPO dominance over Conventional RIS without phase optimization: for any grid
channels `(h_grid, G_grid)` and fixed `(φ, w)`, the maximum FRIS received SNR over feasible
subarea selections is at least the received SNR at `conventionalRisConfig`. -/
theorem spo_dominates_conventionalRis_fixed_phase {Mh Mv qh qv L : ℕ}
    (hqh : 0 < qh) (hqv : 0 < qv) {dH dV D γBar : ℝ} (hdH : 0 < dH) (hdV : 0 < dV)
    (hD : D ≤ min ((qh : ℝ) * dH) ((qv : ℝ) * dV)) (h_grid : Fin ((qh * Mh) * (qv * Mv)) → ℂ)
    (G_grid : Matrix (Fin ((qh * Mh) * (qv * Mv))) (Fin L) ℂ) (φ : Fin (Mh * Mv) → ℝ)
    (w : Fin L → ℂ) :
    receivedSNR γBar (selectVector (conventionalRisSelector Mh Mv qh qv hqh hqv) h_grid) φ
        (selectRows (conventionalRisSelector Mh Mv qh qv hqh hqv) G_grid) w ≤
      spoMaxReceivedSNR Mh Mv qh qv L dH dV D γBar h_grid G_grid φ w :=
  le_spoMaxReceivedSNR_of_feasible
    (isFeasiblePositionConfig_conventionalRisSelector hqh hqv hdH hdV hD)

/-- `spoMaxReceivedSNR` is attained by a feasible FRIS position selector. -/
theorem spoMaxReceivedSNR_attained {Mh Mv qh qv L : ℕ}
    (hqh : 0 < qh) (hqv : 0 < qv) {dH dV D γBar : ℝ} (hdH : 0 < dH) (hdV : 0 < dV)
    (hD : D ≤ min ((qh : ℝ) * dH) ((qv : ℝ) * dV)) (h_grid : Fin ((qh * Mh) * (qv * Mv)) → ℂ)
    (G_grid : Matrix (Fin ((qh * Mh) * (qv * Mv))) (Fin L) ℂ) (φ : Fin (Mh * Mv) → ℝ)
    (w : Fin L → ℂ) :
    ∃ sel : Fin (Mh * Mv) → Fin ((qh * Mh) * (qv * Mv)),
      IsFeasiblePositionConfig (subareaByIndex Mh Mv qh qv dH dV) D
        (gridPointByIndex (qh * Mh) (qv * Mv) dH dV ∘ sel) ∧
      receivedSNR γBar (selectVector sel h_grid) φ (selectRows sel G_grid) w =
        spoMaxReceivedSNR Mh Mv qh qv L dH dV D γBar h_grid G_grid φ w := by
  have hne : {γ : ℝ | ∃ sel : Fin (Mh * Mv) → Fin ((qh * Mh) * (qv * Mv)),
      IsFeasiblePositionConfig (subareaByIndex Mh Mv qh qv dH dV) D
        (gridPointByIndex (qh * Mh) (qv * Mv) dH dV ∘ sel) ∧
      γ = receivedSNR γBar (selectVector sel h_grid) φ (selectRows sel G_grid) w}.Nonempty :=
    ⟨_, conventionalRisSelector Mh Mv qh qv hqh hqv,
      isFeasiblePositionConfig_conventionalRisSelector hqh hqv hdH hdV hD, rfl⟩
  obtain ⟨sel, hsel, heq⟩ :=
    hne.csSup_mem (finite_spoAchievableSet Mh Mv qh qv L dH dV D γBar h_grid G_grid φ w)
  exact ⟨sel, hsel, heq.symm⟩

/-- Received-SNR outage probability `Pr{log₂(1 + Γ) < R}` for a received SNR random variable
`Γ : Ω → ℝ`. -/
@[expose] def snrOutageProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Γ : Ω → ℝ) (R : ℝ) :
    ℝ :=
  P.real {ω | Real.logb 2 (1 + Γ ω) < R}

/-- Definitional unfolding of `snrOutageProb`. -/
lemma snrOutageProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Γ : Ω → ℝ) (R : ℝ) :
    snrOutageProb P Γ R = P.real {ω | Real.logb 2 (1 + Γ ω) < R} := rfl

/-- When `0 < γBar` and `Γ ω ≥ 0` almost surely, `outageProb P (fun ω ↦ √(Γ ω / γBar)) γBar R`
coincides with `snrOutageProb P Γ R`. -/
theorem outageProb_sqrt_div_eq_snrOutageProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Γ : Ω → ℝ} (hΓ : ∀ᵐ ω ∂P, 0 ≤ Γ ω) {γBar : ℝ} (hγ : 0 < γBar) (R : ℝ) :
    outageProb P (fun ω ↦ Real.sqrt (Γ ω / γBar)) γBar R = snrOutageProb P Γ R := by
  rw [outageProb_def, snrOutageProb_def]
  refine measureReal_congr ?_
  filter_upwards [hΓ] with ω hω
  have hsq : γBar * (Real.sqrt (Γ ω / γBar)) ^ 2 = Γ ω := by
    rw [Real.sq_sqrt (div_nonneg hω hγ.le), mul_div_cancel₀ _ hγ.ne']
  rw [hsq]

/-- Multi-element SPO dominance in received-SNR outage probability: for any random grid channels
`(h_grid, G_grid)` and fixed `(φ, w)`, the SPO outage probability is bounded above by the
Conventional RIS outage probability. -/
theorem snrOutageProb_spoMaxReceivedSNR_le_conventionalRis {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {Mh Mv qh qv L : ℕ}
    (hqh : 0 < qh) (hqv : 0 < qv) {dH dV D γBar : ℝ} (hdH : 0 < dH) (hdV : 0 < dV)
    (hD : D ≤ min ((qh : ℝ) * dH) ((qv : ℝ) * dV)) (hγ : 0 ≤ γBar)
    (h_grid : Ω → Fin ((qh * Mh) * (qv * Mv)) → ℂ)
    (G_grid : Ω → Matrix (Fin ((qh * Mh) * (qv * Mv))) (Fin L) ℂ)
    (φ : Fin (Mh * Mv) → ℝ) (w : Fin L → ℂ) (R : ℝ) :
    snrOutageProb P
        (fun ω ↦ spoMaxReceivedSNR Mh Mv qh qv L dH dV D γBar (h_grid ω) (G_grid ω) φ w) R ≤
      snrOutageProb P
        (fun ω ↦ receivedSNR γBar
          (selectVector (conventionalRisSelector Mh Mv qh qv hqh hqv) (h_grid ω)) φ
          (selectRows (conventionalRisSelector Mh Mv qh qv hqh hqv) (G_grid ω)) w) R := by
  simp only [snrOutageProb_def]
  refine measureReal_mono fun ω
      (hω : Real.logb 2 (1 + spoMaxReceivedSNR _ _ _ _ _ _ _ _ _ _ _ _ _) < R) ↦ ?_
  change Real.logb 2 (1 + receivedSNR _ _ _ _ _) < R
  have hconv_nonneg : 0 ≤ receivedSNR γBar
      (selectVector (conventionalRisSelector Mh Mv qh qv hqh hqv) (h_grid ω)) φ
      (selectRows (conventionalRisSelector Mh Mv qh qv hqh hqv) (G_grid ω)) w :=
    receivedSNR_nonneg hγ _ _ _ _
  have hdom := spo_dominates_conventionalRis_fixed_phase (γBar := γBar) hqh hqv hdH hdV hD
    (h_grid ω) (G_grid ω) φ w
  exact (Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)).trans_lt hω

/-- Multi-element SPO dominance in `outageProb`: for `0 < γBar`, the SPO equivalent channel
magnitude `√(spoMaxReceivedSNR / γBar)` achieves an outage probability at most that of
Conventional RIS without phase design. -/
theorem outageProb_spoMaxReceivedSNR_le_conventionalRis {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {Mh Mv qh qv L : ℕ}
    (hqh : 0 < qh) (hqv : 0 < qv) {dH dV D γBar : ℝ} (hdH : 0 < dH) (hdV : 0 < dV)
    (hD : D ≤ min ((qh : ℝ) * dH) ((qv : ℝ) * dV)) (hγ : 0 < γBar)
    (h_grid : Ω → Fin ((qh * Mh) * (qv * Mv)) → ℂ)
    (G_grid : Ω → Matrix (Fin ((qh * Mh) * (qv * Mv))) (Fin L) ℂ)
    (φ : Fin (Mh * Mv) → ℝ) (w : Fin L → ℂ) (R : ℝ) :
    outageProb P (fun ω ↦ Real.sqrt
        (spoMaxReceivedSNR Mh Mv qh qv L dH dV D γBar (h_grid ω) (G_grid ω) φ w / γBar))
        γBar R ≤
      outageProb P (fun ω ↦ Real.sqrt (receivedSNR γBar
        (selectVector (conventionalRisSelector Mh Mv qh qv hqh hqv) (h_grid ω)) φ
        (selectRows (conventionalRisSelector Mh Mv qh qv hqh hqv) (G_grid ω)) w / γBar))
        γBar R := by
  have hconv_nonneg : ∀ᵐ ω ∂P, 0 ≤ receivedSNR γBar
      (selectVector (conventionalRisSelector Mh Mv qh qv hqh hqv) (h_grid ω)) φ
      (selectRows (conventionalRisSelector Mh Mv qh qv hqh hqv) (G_grid ω)) w :=
    Filter.Eventually.of_forall fun _ ↦ receivedSNR_nonneg hγ.le _ _ _ _
  have hspo_nonneg : ∀ᵐ ω ∂P,
      0 ≤ spoMaxReceivedSNR Mh Mv qh qv L dH dV D γBar (h_grid ω) (G_grid ω) φ w :=
    Filter.Eventually.of_forall fun ω ↦ (receivedSNR_nonneg hγ.le _ _ _ _).trans
      (spo_dominates_conventionalRis_fixed_phase hqh hqv hdH hdV hD (h_grid ω) (G_grid ω) φ w)
  rw [outageProb_sqrt_div_eq_snrOutageProb P hspo_nonneg hγ R,
    outageProb_sqrt_div_eq_snrOutageProb P hconv_nonneg hγ R]
  exact snrOutageProb_spoMaxReceivedSNR_le_conventionalRis P hqh hqv hdH hdV hD hγ.le
    h_grid G_grid φ w R

/-- Maximum per-candidate SNR `max_{k : Fin K} Γ_k` within a subarea of `K ≥ 1` candidate
positions. -/
@[expose] def bestCandidateSNR {Ω : Type*} {K : ℕ} (hK : 0 < K) (Γ : Fin K → Ω → ℝ) (ω : Ω) :
    ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK)) (fun k ↦ Γ k ω)

/-- Definitional unfolding of `bestCandidateSNR`. -/
lemma bestCandidateSNR_def {Ω : Type*} {K : ℕ} (hK : 0 < K) (Γ : Fin K → Ω → ℝ) (ω : Ω) :
    bestCandidateSNR hK Γ ω =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK))
        (fun k ↦ Γ k ω) := rfl

/-- `bestCandidateSNR` is strictly below `θ` if and only if every candidate SNR is strictly below
`θ`. -/
theorem bestCandidateSNR_lt_iff {Ω : Type*} {K : ℕ} (hK : 0 < K) (Γ : Fin K → Ω → ℝ)
    (ω : Ω) (θ : ℝ) : bestCandidateSNR hK Γ ω < θ ↔ ∀ k : Fin K, Γ k ω < θ := by
  rw [bestCandidateSNR_def, Finset.sup'_lt_iff]; simp

/-- Under i.i.d. per-candidate SNRs `Γ : Fin K → Ω → ℝ` across `K ≥ 1` candidate positions, the
outage probability of selecting the best candidate equals the `K`-th power of the single-candidate
outage probability. -/
theorem bestCandidateSNR_outage_eq_pow {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K : ℕ} (hK : 0 < K) {Γ : Fin K → Ω → ℝ} (hIndep : iIndepFun Γ P)
    (hIdent : ∀ k : Fin K, IdentDistrib (Γ k) (Γ ⟨0, hK⟩) P P) (θ : ℝ) :
    P.real {ω | bestCandidateSNR hK Γ ω < θ} = (P.real {ω | Γ ⟨0, hK⟩ ω < θ}) ^ K := by
  have hprob : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hevent : {ω | bestCandidateSNR hK Γ ω < θ} =
      ⋂ k ∈ (Finset.univ : Finset (Fin K)), Γ k ⁻¹' Set.Iio θ := by
    ext ω; simp [bestCandidateSNR_lt_iff hK]
  rw [hevent, measureReal_def,
    hIndep.measure_inter_preimage_eq_mul Finset.univ (fun _ _ ↦ measurableSet_Iio),
    ENNReal.toReal_prod]
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin K)),
      (P (Γ k ⁻¹' Set.Iio θ)).toReal = P.real {ω | Γ ⟨0, hK⟩ ω < θ} := by
    intro k _; rw [(hIdent k).measure_mem_eq measurableSet_Iio, ← measureReal_def]; rfl
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Strict single-subarea selection gain: when `K ≥ 2` and the common single-candidate outage
probability `F(θ)` satisfies `0 < F(θ) < 1`, selecting the best candidate position strictly
reduces outage probability from `F(θ)` to `F(θ)^K < F(θ)`. -/
theorem bestCandidateSNR_outage_lt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K : ℕ} (hK : 2 ≤ K) {Γ : Fin K → Ω → ℝ} (hIndep : iIndepFun Γ P)
    (hIdent : ∀ k : Fin K, IdentDistrib (Γ k) (Γ ⟨0, by omega⟩) P P) {θ : ℝ}
    (hF_pos : 0 < P.real {ω | Γ ⟨0, by omega⟩ ω < θ})
    (hF_lt : P.real {ω | Γ ⟨0, by omega⟩ ω < θ} < 1) :
    P.real {ω | bestCandidateSNR (by omega) Γ ω < θ} < P.real {ω | Γ ⟨0, by omega⟩ ω < θ} := by
  rw [bestCandidateSNR_outage_eq_pow P (by omega) hIndep hIdent θ]
  exact pow_lt_self_of_lt_one₀ hF_pos hF_lt (by omega)

/-- Single-subarea i.i.d. Rayleigh fading specialization: selecting the strongest of `K ≥ 2`
i.i.d. Nakagami-1 (Rayleigh) candidate channel magnitudes strictly reduces `outageProb` to its
`K`-th power. -/
theorem rayleigh_subarea_selection_gain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {K : ℕ} (hK : 2 ≤ K) {Ω₀ γBar R : ℝ} (hΩ₀ : 0 < Ω₀) (hγ : 0 < γBar) (hR : 0 < R)
    {Z : Fin K → Ω → ℝ} (hIndep : iIndepFun Z P)
    (hLaw : ∀ k : Fin K, HasLaw (Z k) (TauCeti.Probability.nakagamiMeasure 1 Ω₀) P) :
    outageProb P (bestCandidateSNR (by omega) Z) γBar R =
        (outageProb P (Z ⟨0, by omega⟩) γBar R) ^ K ∧
      outageProb P (bestCandidateSNR (by omega) Z) γBar R <
        outageProb P (Z ⟨0, by omega⟩) γBar R := by
  have hprob : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure zero_lt_one hΩ₀
  have hZ_nonneg : ∀ k : Fin K, ∀ᵐ ω ∂P, 0 ≤ Z k ω := fun k ↦
    ((hLaw k).ae_iff (by fun_prop)).mpr
      ((TauCeti.Probability.ae_pos_nakagamiMeasure 1 Ω₀).mono fun _ hr ↦ hr.le)
  have hbest_nonneg : ∀ᵐ ω ∂P, 0 ≤ bestCandidateSNR (by omega) Z ω := by
    filter_upwards [hZ_nonneg ⟨0, by omega⟩] with ω hω
    exact hω.trans (Finset.le_sup' (fun k ↦ Z k ω) (Finset.mem_univ ⟨0, by omega⟩))
  have hIdent : ∀ k : Fin K, IdentDistrib (Z k) (Z ⟨0, by omega⟩) P P :=
    fun k ↦ (hLaw k).identDistrib (hLaw ⟨0, by omega⟩)
  set θ : ℝ := outageThreshold R γBar; have hθ_pos : 0 < θ := outageThreshold_pos hR hγ
  have h0_eq : outageProb P (Z ⟨0, by omega⟩) γBar R = P.real {ω | Z ⟨0, by omega⟩ ω < θ} :=
    outageProb_eq_measureReal_Iio P (hZ_nonneg ⟨0, by omega⟩) hγ
  have hbest_eq : outageProb P (bestCandidateSNR (by omega) Z) γBar R =
      P.real {ω | bestCandidateSNR (by omega) Z ω < θ} :=
    outageProb_eq_measureReal_Iio P hbest_nonneg hγ
  have h0_val : P.real {ω | Z ⟨0, by omega⟩ ω < θ} = 1 - Real.exp (-(θ ^ 2 / Ω₀)) := by
    have hdens : P.map (Z ⟨0, by omega⟩) = volume.withDensity
        (fun r ↦ ENNReal.ofReal (TauCeti.Probability.nakagamiPDFReal 1 Ω₀ r)) := by
      rw [(hLaw ⟨0, by omega⟩).map_eq, TauCeti.Probability.nakagamiMeasure_eq_withDensity]
      congr 1; ext r; exact TauCeti.Probability.nakagamiPDF_eq_ofReal 1 Ω₀ r
    have hc := outageProb_eq_cdf_of_map_eq_withDensity P (hLaw ⟨0, by omega⟩).aemeasurable
      (hZ_nonneg ⟨0, by omega⟩) hγ (R := R) hdens
    rw [(hLaw ⟨0, by omega⟩).map_eq] at hc
    have hreg : TauCeti.regularizedGamma 1 (1 / Ω₀ * θ ^ 2) =
        1 - Real.upperIncompleteGamma 1 (1 / Ω₀ * θ ^ 2) / Real.Gamma 1 := by
      rw [← Real.regularizedUpperGamma_of_pos_left zero_lt_one,
        Real.regularizedUpperGamma_eq_one_sub zero_lt_one]; ring
    rw [h0_eq.symm.trans hc, TauCeti.Probability.cdf_nakagamiMeasure_eq zero_lt_one hΩ₀ θ,
      ite_eq_right (not_lt.mpr hθ_pos.le), hreg, one_div_mul_eq_div,
      Real.upperIncompleteGamma_one_left (by positivity), Real.Gamma_one]; ring
  have hF_pos : 0 < P.real {ω | Z ⟨0, by omega⟩ ω < θ} := by
    rw [h0_val]
    linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity : 0 < θ ^ 2 / Ω₀))]
  have hF_lt : P.real {ω | Z ⟨0, by omega⟩ ω < θ} < 1 := by
    rw [h0_val]; linarith [Real.exp_pos (-(θ ^ 2 / Ω₀))]
  exact ⟨by rw [hbest_eq, h0_eq]; exact bestCandidateSNR_outage_eq_pow P (by omega) hIndep hIdent θ,
    by rw [hbest_eq, h0_eq]; exact bestCandidateSNR_outage_lt P hK hIndep hIdent hF_pos hF_lt⟩

/-! ### 3. Finding (ii): Distributional Invariance Under Joint BF+PS & Array Gain -/

/-- Restricting a centered proper complex Gaussian vector `𝒞𝒩(0, A β₂ R_grid)` along an index
selector `sel : Fin M → Fin N` yields `𝒞𝒩(0, A β₂ R_grid.submatrix sel sel)`. -/
theorem map_selectVector_properComplexGaussian {N M : ℕ} (sel : Fin M → Fin N)
    {A β₂ : ℝ} (hA : 0 ≤ A) (hβ₂ : 0 ≤ β₂) {R_grid : Matrix (Fin N) (Fin N) ℂ}
    (hR : R_grid.PosSemidef) :
    (TauCeti.Probability.properComplexGaussianMeasure 0 ((A * β₂ : ℂ) • R_grid)).map
        (selectVector sel) = TauCeti.Probability.properComplexGaussianMeasure 0
        ((A * β₂ : ℂ) • R_grid.submatrix sel sel) := by
  have hsmul : ((A * β₂ : ℂ) • R_grid) = (A * β₂) • R_grid := by ext i j; simp
  have hcov : ((A * β₂ : ℂ) • R_grid).PosSemidef := by
    rw [hsmul]; exact hR.smul (mul_nonneg hA hβ₂)
  have hsub : ((A * β₂ : ℂ) • R_grid).submatrix sel sel =
      (A * β₂ : ℂ) • R_grid.submatrix sel sel := by ext i j; simp
  rw [show selectVector sel = fun z : Fin N → ℂ ↦ z ∘ sel from rfl,
    TauCeti.Probability.map_comp_properComplexGaussianMeasure 0 hcov sel, hsub]; rfl

/-- Restricting `frisUserChannelLaw A β₂ lam p_grid` along `sel : Fin M → Fin N` yields
`frisUserChannelLaw A β₂ lam (p_grid ∘ sel)`. -/
theorem map_selectVector_frisUserChannelLaw {N M : ℕ} (sel : Fin M → Fin N)
    {A β₂ : ℝ} (hA : 0 ≤ A) (hβ₂ : 0 ≤ β₂) (lam : ℝ)
    (p_grid : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (frisUserChannelLaw A β₂ lam p_grid).map (selectVector sel) =
      frisUserChannelLaw A β₂ lam (p_grid ∘ sel) := by
  rw [frisUserChannelLaw_def, frisUserChannelLaw_def, map_selectVector_properComplexGaussian sel
    hA hβ₂ (jakesCorrMatrixComplex_posSemidef lam p_grid)]
  congr 2; ext i j; simp [jakesCorrMatrixComplex_apply, jakesCorrMatrix_apply]

private def colsToMatrixEquiv (M L : ℕ) : (Fin L → Fin M → ℂ) ≃ᵐ Matrix (Fin M) (Fin L) ℂ where
  toFun cols := Matrix.of fun m l ↦ cols l m; invFun G l m := G m l
  left_inv _ := rfl; right_inv G := by ext m l; rfl
  measurable_toFun := Measurable.of_eval_matrix _ fun m l ↦
    (measurable_pi_apply m).comp (measurable_pi_apply l)
  measurable_invFun := Measurable.of_eval fun l ↦
    Measurable.of_eval fun m ↦ Matrix.measurable_apply

private lemma aemeasurable_matrix_of_cols {Ω : Type*} [MeasurableSpace Ω] {N L : ℕ}
    {P : Measure Ω} {G_grid : Ω → Matrix (Fin N) (Fin L) ℂ} {μ : Measure (Fin N → ℂ)}
    (hG_law : ∀ l : Fin L, HasLaw (fun ω n ↦ G_grid ω n l) μ P) : AEMeasurable G_grid P :=
  (colsToMatrixEquiv N L).measurable.comp_aemeasurable
    (AEMeasurable.of_eval fun l ↦ (hG_law l).aemeasurable)

private lemma map_selected_pair_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N M L : ℕ} {A β₁ β₂ : ℝ} (hA : 0 ≤ A)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) {R_grid : Matrix (Fin N) (Fin N) ℂ} (hR : R_grid.PosSemidef)
    {h_grid : Ω → Fin N → ℂ} (hh : HasLaw h_grid
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((A * β₂ : ℂ) • R_grid)) P)
    {G_grid : Ω → Matrix (Fin N) (Fin L) ℂ} (hG_indep : iIndepFun (fun l ω n ↦ G_grid ω n l) P)
    (hG_law : ∀ l : Fin L, HasLaw (fun ω n ↦ G_grid ω n l)
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((A * β₁ : ℂ) • R_grid)) P)
    (hhG : IndepFun h_grid G_grid P) (sel : Fin M → Fin N) :
    P.map (fun ω ↦ (selectVector sel (h_grid ω), selectRows sel (G_grid ω))) =
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((A * β₂ : ℂ) • R_grid.submatrix sel sel)).prod
        ((Measure.pi fun _ : Fin L ↦ TauCeti.Probability.properComplexGaussianMeasure 0
          ((A * β₁ : ℂ) • R_grid.submatrix sel sel)).map (colsToMatrixEquiv M L)) := by
  have hind := hhG.comp (measurable_selectVector sel) (measurable_selectRows sel)
  rw [show (fun ω ↦ (selectVector sel (h_grid ω), selectRows sel (G_grid ω))) =
      fun ω ↦ ((selectVector sel ∘ h_grid) ω, (selectRows sel ∘ G_grid) ω) from rfl,
    hind.map_prod_eq_prod_map_map
      ((measurable_selectVector sel).aemeasurable.comp_aemeasurable hh.aemeasurable)
      ((measurable_selectRows sel).aemeasurable.comp_aemeasurable
        (aemeasurable_matrix_of_cols hG_law))]
  congr 1
  · rw [← AEMeasurable.map_map_of_aemeasurable (measurable_selectVector sel).aemeasurable
      hh.aemeasurable, hh.map_eq]; exact map_selectVector_properComplexGaussian sel hA hβ₂ hR
  · let Y : Fin L → Ω → Fin M → ℂ := fun l ω ↦ selectVector sel (fun n ↦ G_grid ω n l)
    have hY_meas : ∀ l : Fin L, AEMeasurable (Y l) P :=
      fun l ↦ (measurable_selectVector sel).aemeasurable.comp_aemeasurable (hG_law l).aemeasurable
    have hpi : P.map (fun ω l ↦ Y l ω) =
        Measure.pi (fun _ : Fin L ↦ TauCeti.Probability.properComplexGaussianMeasure 0
          ((A * β₁ : ℂ) • R_grid.submatrix sel sel)) := by
      rw [(hG_indep.comp (fun _ ↦ selectVector sel)
        (fun _ ↦ measurable_selectVector sel)).map_fun_eq_pi_map hY_meas]; congr 1; funext l
      rw [show Y l = selectVector sel ∘ (fun ω n ↦ G_grid ω n l) from rfl,
        ← AEMeasurable.map_map_of_aemeasurable (measurable_selectVector sel).aemeasurable
          (hG_law l).aemeasurable, (hG_law l).map_eq]
      exact map_selectVector_properComplexGaussian sel hA hβ₁ hR
    rw [show selectRows sel ∘ G_grid = (colsToMatrixEquiv M L) ∘ (fun ω l ↦ Y l ω) by
        funext ω; ext m l; rfl, ← AEMeasurable.map_map_of_aemeasurable
        (colsToMatrixEquiv M L).measurable.aemeasurable (AEMeasurable.of_eval hY_meas), hpi]

/-- When two selectors `sel₁, sel₂ : Fin M → Fin N` induce the same correlation submatrix
`R_grid.submatrix sel₁ sel₁ = R_grid.submatrix sel₂ sel₂`, the selected channel pairs
`(selectVector sel_k h_grid, selectRows sel_k G_grid)` have identical joint laws. -/
theorem map_selectedChannels_eq_of_same_submatrix {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N M L : ℕ} {A β₁ β₂ : ℝ} (hA : 0 ≤ A)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) {R_grid : Matrix (Fin N) (Fin N) ℂ} (hR : R_grid.PosSemidef)
    {h_grid : Ω → Fin N → ℂ} (hh : HasLaw h_grid
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((A * β₂ : ℂ) • R_grid)) P)
    {G_grid : Ω → Matrix (Fin N) (Fin L) ℂ} (hG_indep : iIndepFun (fun l ω n ↦ G_grid ω n l) P)
    (hG_law : ∀ l : Fin L, HasLaw (fun ω n ↦ G_grid ω n l)
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((A * β₁ : ℂ) • R_grid)) P)
    (hhG : IndepFun h_grid G_grid P) {sel₁ sel₂ : Fin M → Fin N}
    (hsub : R_grid.submatrix sel₁ sel₁ = R_grid.submatrix sel₂ sel₂) :
    P.map (fun ω ↦ (selectVector sel₁ (h_grid ω), selectRows sel₁ (G_grid ω))) =
      P.map (fun ω ↦ (selectVector sel₂ (h_grid ω), selectRows sel₂ (G_grid ω))) := by
  rw [map_selected_pair_eq P hA hβ₁ hβ₂ hR hh hG_indep hG_law hhG sel₁,
    map_selected_pair_eq P hA hβ₁ hβ₂ hR hh hG_indep hG_law hhG sel₂, hsub]

/-- Exact distributional invariance of outage probability: for any measurable performance
functional `Φ : (Fin M → ℂ) × Matrix (Fin M) (Fin L) ℂ → ℝ` and any two selectors `sel₁, sel₂`
with `R_grid.submatrix sel₁ sel₁ = R_grid.submatrix sel₂ sel₂`, the resulting `outageProb` is
identical. -/
theorem outageProb_eq_of_same_submatrix {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N M L : ℕ} {A β₁ β₂ : ℝ} (hA : 0 ≤ A)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) {R_grid : Matrix (Fin N) (Fin N) ℂ} (hR : R_grid.PosSemidef)
    {h_grid : Ω → Fin N → ℂ} (hh : HasLaw h_grid
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((A * β₂ : ℂ) • R_grid)) P)
    {G_grid : Ω → Matrix (Fin N) (Fin L) ℂ} (hG_indep : iIndepFun (fun l ω n ↦ G_grid ω n l) P)
    (hG_law : ∀ l : Fin L, HasLaw (fun ω n ↦ G_grid ω n l)
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((A * β₁ : ℂ) • R_grid)) P)
    (hhG : IndepFun h_grid G_grid P) {sel₁ sel₂ : Fin M → Fin N}
    (hsub : R_grid.submatrix sel₁ sel₁ = R_grid.submatrix sel₂ sel₂)
    {Φ : (Fin M → ℂ) × Matrix (Fin M) (Fin L) ℂ → ℝ} (hΦ : Measurable Φ) (γBar R : ℝ) :
    outageProb P (fun ω ↦ Φ (selectVector sel₁ (h_grid ω), selectRows sel₁ (G_grid ω))) γBar R =
      outageProb P (fun ω ↦ Φ (selectVector sel₂ (h_grid ω), selectRows sel₂ (G_grid ω)))
        γBar R := by
  let f : (Fin M → Fin N) → Ω → (Fin M → ℂ) × Matrix (Fin M) (Fin L) ℂ :=
    fun sel ω ↦ (selectVector sel (h_grid ω), selectRows sel (G_grid ω))
  have hf_meas : ∀ sel, AEMeasurable (f sel) P := fun sel ↦
    ((measurable_selectVector sel).aemeasurable.comp_aemeasurable hh.aemeasurable).prodMk
      ((measurable_selectRows sel).aemeasurable.comp_aemeasurable
        (aemeasurable_matrix_of_cols hG_law))
  have hmap_Φ : P.map (Φ ∘ f sel₁) = P.map (Φ ∘ f sel₂) := by
    rw [← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (hf_meas sel₁),
      ← AEMeasurable.map_map_of_aemeasurable hΦ.aemeasurable (hf_meas sel₂),
      map_selectedChannels_eq_of_same_submatrix P hA hβ₁ hβ₂ hR hh hG_indep hG_law hhG hsub]
  let S : Set ℝ := {z : ℝ | Real.logb 2 (1 + γBar * z ^ 2) < R}
  have hS : MeasurableSet S := by
    have hm : Measurable (fun z : ℝ ↦ Real.logb 2 (1 + γBar * z ^ 2)) := by
      simp_rw [← Real.log_div_log]; exact (Real.measurable_log.comp
        (measurable_const.add (measurable_const.mul (measurable_id.pow_const 2)))).div_const _
    exact hm measurableSet_Iio
  rw [outageProb_def, outageProb_def, measureReal_def, measureReal_def]; congr 1
  change P ((Φ ∘ f sel₁) ⁻¹' S) = P ((Φ ∘ f sel₂) ⁻¹' S)
  rw [← Measure.map_apply_of_aemeasurable (hΦ.aemeasurable.comp_aemeasurable (hf_meas sel₁)) hS,
    ← Measure.map_apply_of_aemeasurable (hΦ.aemeasurable.comp_aemeasurable (hf_meas sel₂)) hS,
    hmap_Φ]

/-- Under uncorrelated Rayleigh fading (`R_grid = 1`), any two injective selectors `sel₁, sel₂`
(such as Conventional RIS vs. any FRIS configuration) induce identical outage probabilities for
every measurable functional `Φ`. -/
theorem outageProb_eq_of_uncorrelated_injective {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N M L : ℕ} {A β₁ β₂ : ℝ} (hA : 0 ≤ A)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) {h_grid : Ω → Fin N → ℂ} (hh : HasLaw h_grid
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((A * β₂ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) P)
    {G_grid : Ω → Matrix (Fin N) (Fin L) ℂ} (hG_indep : iIndepFun (fun l ω n ↦ G_grid ω n l) P)
    (hG_law : ∀ l : Fin L, HasLaw (fun ω n ↦ G_grid ω n l)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((A * β₁ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) P)
    (hhG : IndepFun h_grid G_grid P) {sel₁ sel₂ : Fin M → Fin N}
    (hsel₁ : Function.Injective sel₁) (hsel₂ : Function.Injective sel₂)
    {Φ : (Fin M → ℂ) × Matrix (Fin M) (Fin L) ℂ → ℝ} (hΦ : Measurable Φ) (γBar R : ℝ) :
    outageProb P (fun ω ↦ Φ (selectVector sel₁ (h_grid ω), selectRows sel₁ (G_grid ω))) γBar R =
      outageProb P (fun ω ↦ Φ (selectVector sel₂ (h_grid ω), selectRows sel₂ (G_grid ω)))
        γBar R := by
  have hsub : (1 : Matrix (Fin N) (Fin N) ℂ).submatrix sel₁ sel₁ =
      (1 : Matrix (Fin N) (Fin N) ℂ).submatrix sel₂ sel₂ := by
    ext i j; simp [Matrix.one_apply, hsel₁.eq_iff, hsel₂.eq_iff]
  exact outageProb_eq_of_same_submatrix P hA hβ₁ hβ₂
    (by simpa using Matrix.posSemidef_conjTranspose_mul_self (1 : Matrix (Fin N) (Fin N) ℂ))
    hh hG_indep hG_law hhG hsub hΦ γBar R

/-- Maximum coherent end-to-end channel magnitude achievable over transmit beamforming vectors
`w : EuclideanSpace ℂ (Fin L)` with `‖w‖ ≤ √P_max` and phase shifts `φ : Fin M → ℝ`. -/
@[expose] def optChannelMag {M L : ℕ} (P_max : ℝ) (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ) :
    ℝ :=
  sSup ((fun w : EuclideanSpace ℂ (Fin L) ↦ coherentChannelMag h G w.ofLp) ''
    Metric.closedBall 0 (Real.sqrt P_max))

/-- Definitional unfolding of `optChannelMag`. -/
lemma optChannelMag_def {M L : ℕ} (P_max : ℝ) (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ) :
    optChannelMag P_max h G =
      sSup ((fun w : EuclideanSpace ℂ (Fin L) ↦ coherentChannelMag h G w.ofLp) ''
        Metric.closedBall 0 (Real.sqrt P_max)) := rfl

private lemma continuous_coherentChannelMag_tuple (M L : ℕ) :
    Continuous (fun p : ((Fin M → ℂ) × Matrix (Fin M) (Fin L) ℂ) × EuclideanSpace ℂ (Fin L) ↦
      coherentChannelMag p.1.1 p.1.2 p.2.ofLp) := by
  simp only [coherentChannelMag_def]
  have hof : Continuous (fun w : EuclideanSpace ℂ (Fin L) ↦ w.ofLp) := PiLp.continuous_ofLp 2 _
  refine continuous_finsetSum _ fun m _ ↦ Continuous.mul
    ((continuous_apply m).comp (continuous_fst.comp continuous_fst)).norm
    ((continuous_apply m).comp
      ((continuous_snd.comp continuous_fst).matrix_mulVec (hof.comp continuous_snd))).norm

private lemma continuous_coherentChannelMag_eval {M L : ℕ} (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) :
    Continuous (fun w : EuclideanSpace ℂ (Fin L) ↦ coherentChannelMag h G w.ofLp) :=
  (continuous_coherentChannelMag_tuple M L).comp
    (Continuous.prodMk (continuous_const (y := (h, G))) continuous_id)

/-- `optChannelMag P_max h G` is nonnegative. -/
lemma optChannelMag_nonneg {M L : ℕ} (P_max : ℝ) (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ) :
    0 ≤ optChannelMag P_max h G :=
  (coherentChannelMag_nonneg h G _).trans
    (le_csSup ((isCompact_closedBall 0 (Real.sqrt P_max)).bddAbove_image
      (continuous_coherentChannelMag_eval h G).continuousOn)
      (Set.mem_image_of_mem _ (Metric.mem_closedBall_self (Real.sqrt_nonneg P_max))))

/-- Any feasible beamformer `‖w‖ ^ 2 ≤ P_max` (`0 ≤ P_max`) and phase vector `φ` achieve at most
`γBar * (optChannelMag P_max h G) ^ 2`. -/
theorem receivedSNR_le_sq_optChannelMag {M L : ℕ} {γBar P_max : ℝ} (hγ : 0 ≤ γBar)
    (hP : 0 ≤ P_max) (h : Fin M → ℂ) (φ : Fin M → ℝ) (G : Matrix (Fin M) (Fin L) ℂ)
    {w : EuclideanSpace ℂ (Fin L)} (hw : ‖w‖ ^ 2 ≤ P_max) :
    receivedSNR γBar h φ G w.ofLp ≤ γBar * (optChannelMag P_max h G) ^ 2 := by
  have hw_sqrt : ‖w‖ ≤ Real.sqrt P_max := (Real.le_sqrt (norm_nonneg w) hP).mpr hw
  have hle : coherentChannelMag h G w.ofLp ≤ optChannelMag P_max h G :=
    le_csSup ((isCompact_closedBall 0 (Real.sqrt P_max)).bddAbove_image
      (continuous_coherentChannelMag_eval h G).continuousOn)
      (Set.mem_image_of_mem _ (by simpa [Metric.mem_closedBall] using hw_sqrt))
  exact (receivedSNR_le_coherentSNR hγ h φ G w.ofLp).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (coherentChannelMag_nonneg h G _) hle 2) hγ)

/-- For `0 ≤ P_max`, there exist a feasible beamformer `w⋆` (`‖w⋆‖ ^ 2 ≤ P_max`) and wrapped
phase vector `φ⋆` (`φ⋆ m ∈ [0, 2π)`) attaining `γBar * (optChannelMag P_max h G) ^ 2`. -/
theorem optChannelMag_attained {M L : ℕ} {P_max : ℝ} (hP : 0 ≤ P_max) (γBar : ℝ)
    (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ) :
    ∃ (w : EuclideanSpace ℂ (Fin L)) (φ : Fin M → ℝ),
      ‖w‖ ^ 2 ≤ P_max ∧ (∀ m, φ m ∈ Set.Ico 0 (2 * Real.pi)) ∧
      receivedSNR γBar h φ G w.ofLp = γBar * (optChannelMag P_max h G) ^ 2 := by
  obtain ⟨w, hw_mem, hw_eq⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin L))
    (Real.sqrt P_max)).exists_sSup_image_eq ⟨0, Metric.mem_closedBall_self (Real.sqrt_nonneg P_max)⟩
    (continuous_coherentChannelMag_eval h G).continuousOn
  have hw_norm : ‖w‖ ≤ Real.sqrt P_max := by simpa [Metric.mem_closedBall] using hw_mem
  let φ₀ : Fin M → ℝ := fun m ↦ -Complex.arg (star (h m)) - Complex.arg ((G *ᵥ w.ofLp) m)
  let φ : Fin M → ℝ := fun m ↦ Int.fract (φ₀ m / (2 * Real.pi)) * (2 * Real.pi)
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hexp : ∀ m, Complex.exp (Complex.I * (φ m : ℂ)) = Complex.exp (Complex.I * (φ₀ m : ℂ)) := by
    intro m; let k : ℤ := ⌊φ₀ m / (2 * Real.pi)⌋
    have hr : φ m = φ₀ m + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by
      simp only [φ, Int.fract, sub_mul, div_mul_cancel₀ _ hpi, k]; push_cast; ring
    have hc : Complex.I * (φ m : ℂ) =
        Complex.I * (φ₀ m : ℂ) + ((-k : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [hr]; push_cast; ring
    rw [hc, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-k), mul_one]
  have hmat : phaseShiftMatrix φ = phaseShiftMatrix φ₀ := by
    rw [phaseShiftMatrix_def, phaseShiftMatrix_def]; congr 1; ext m; exact hexp m
  have hsnr : receivedSNR γBar h φ G w.ofLp = receivedSNR γBar h φ₀ G w.ofLp := by
    rw [receivedSNR_def, receivedSNR_def, effectiveChannel_def, effectiveChannel_def, hmat]
  refine ⟨w, φ, (pow_le_pow_left₀ (norm_nonneg w) hw_norm 2).trans_eq (Real.sq_sqrt hP),
    fun m ↦ ⟨mul_nonneg (Int.fract_nonneg _) (by positivity), by
      simpa using mul_lt_mul_of_pos_right (Int.fract_lt_one (φ₀ m / (2 * Real.pi)))
        (by positivity : 0 < 2 * Real.pi)⟩, ?_⟩
  rw [hsnr, coherentSNR_attained, coherentSNR_def, optChannelMag_def, hw_eq]

private lemma sSup_eq_of_mem_of_le {S : Set ℝ} {x : ℝ} (hx : x ∈ S) (hub : ∀ y ∈ S, y ≤ x) :
    x = sSup S :=
  le_antisymm (le_csSup ⟨x, hub⟩ hx) (csSup_le ⟨x, hx⟩ hub)

/-- Exact global supremum characterization of `γBar * (optChannelMag P_max h G) ^ 2` over all
power-constrained beamformers `‖w‖ ^ 2 ≤ P_max` and unconstrained phase vectors `φ : Fin M → ℝ`. -/
theorem optChannelMag_eq_mrt {M L : ℕ} {P_max γBar : ℝ} (hP : 0 ≤ P_max) (hγ : 0 ≤ γBar)
    (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ) :
    γBar * (optChannelMag P_max h G) ^ 2 =
      sSup {γ : ℝ | ∃ (w : EuclideanSpace ℂ (Fin L)) (φ : Fin M → ℝ),
        ‖w‖ ^ 2 ≤ P_max ∧ γ = receivedSNR γBar h φ G w.ofLp} := by
  obtain ⟨w0, φ0, hw0, _, heq0⟩ := optChannelMag_attained hP γBar h G
  exact sSup_eq_of_mem_of_le ⟨w0, φ0, hw0, heq0.symm⟩
    fun _ ⟨_, φ, hw, h_eq⟩ ↦ h_eq ▸ receivedSNR_le_sq_optChannelMag hγ hP h φ G hw

/-- Exact Problem `(P2)` global supremum characterization of `γBar * (optChannelMag P_max h G) ^ 2`
over `‖w‖ ^ 2 ≤ P_max` and phase shifts `φ m ∈ [0, 2π)`. -/
theorem optChannelMag_eq_sSup_p2 {M L : ℕ} {P_max γBar : ℝ} (hP : 0 ≤ P_max) (hγ : 0 ≤ γBar)
    (h : Fin M → ℂ) (G : Matrix (Fin M) (Fin L) ℂ) :
    γBar * (optChannelMag P_max h G) ^ 2 =
      sSup {γ : ℝ | ∃ (w : EuclideanSpace ℂ (Fin L)) (φ : Fin M → ℝ),
        ‖w‖ ^ 2 ≤ P_max ∧ (∀ m, φ m ∈ Set.Ico 0 (2 * Real.pi)) ∧
        γ = receivedSNR γBar h φ G w.ofLp} := by
  obtain ⟨w0, φ0, hw0, hφ0, heq0⟩ := optChannelMag_attained hP γBar h G
  exact sSup_eq_of_mem_of_le ⟨w0, φ0, hw0, hφ0, heq0.symm⟩
    fun _ ⟨_, φ, hw, _, h_eq⟩ ↦ h_eq ▸ receivedSNR_le_sq_optChannelMag hγ hP h φ G hw

/-- `optChannelMag P_max` is jointly continuous in `(h, G)`. -/
theorem continuous_optChannelMag (M L : ℕ) (P_max : ℝ) :
    Continuous (fun p : (Fin M → ℂ) × Matrix (Fin M) (Fin L) ℂ ↦ optChannelMag P_max p.1 p.2) :=
  (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin L)) (Real.sqrt P_max)).continuous_sSup
    (continuous_coherentChannelMag_tuple M L)

/-- Joint BF+PS outage probability invariance: whenever two selectors `sel₁, sel₂` induce the
same correlation submatrix, their `(P2)`-optimized BF+PS outage probabilities are identical. -/
theorem outageProb_optChannelMag_eq_of_same_submatrix {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N M L : ℕ} {A β₁ β₂ : ℝ} (hA : 0 ≤ A)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) {R_grid : Matrix (Fin N) (Fin N) ℂ} (hR : R_grid.PosSemidef)
    {h_grid : Ω → Fin N → ℂ} (hh : HasLaw h_grid
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((A * β₂ : ℂ) • R_grid)) P)
    {G_grid : Ω → Matrix (Fin N) (Fin L) ℂ} (hG_indep : iIndepFun (fun l ω n ↦ G_grid ω n l) P)
    (hG_law : ∀ l : Fin L, HasLaw (fun ω n ↦ G_grid ω n l)
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((A * β₁ : ℂ) • R_grid)) P)
    (hhG : IndepFun h_grid G_grid P) {sel₁ sel₂ : Fin M → Fin N}
    (hsub : R_grid.submatrix sel₁ sel₁ = R_grid.submatrix sel₂ sel₂) (P_max γBar R : ℝ) :
    outageProb P (fun ω ↦ optChannelMag P_max (selectVector sel₁ (h_grid ω))
        (selectRows sel₁ (G_grid ω))) γBar R =
      outageProb P (fun ω ↦ optChannelMag P_max (selectVector sel₂ (h_grid ω))
        (selectRows sel₂ (G_grid ω))) γBar R :=
  outageProb_eq_of_same_submatrix P hA hβ₁ hβ₂ hR hh hG_indep hG_law hhG hsub
    (continuous_optChannelMag M L P_max).measurable γBar R

/-- Joint BF+PS outage probability invariance specialized directly to `frisUserChannelLaw` and
`bsFrisColumnLaw` under Jakes' correlation whenever two selectors `sel₁, sel₂` preserve pairwise
Euclidean distances between selected grid points. -/
theorem outageProb_optChannelMag_jakes_eq_of_dist_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N M L : ℕ} {A β₁ β₂ : ℝ} (hA : 0 ≤ A)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (lam : ℝ) (p_grid : Fin N → EuclideanSpace ℝ (Fin 2))
    {h_grid : Ω → Fin N → ℂ} (hh : HasLaw h_grid (frisUserChannelLaw A β₂ lam p_grid) P)
    {G_grid : Ω → Matrix (Fin N) (Fin L) ℂ} (hG_indep : iIndepFun (fun l ω n ↦ G_grid ω n l) P)
    (hG_law : ∀ l : Fin L, HasLaw (fun ω n ↦ G_grid ω n l)
      (bsFrisColumnLaw A β₁ lam p_grid) P)
    (hhG : IndepFun h_grid G_grid P) {sel₁ sel₂ : Fin M → Fin N}
    (hdist : ∀ m₁ m₂, dist (p_grid (sel₁ m₁)) (p_grid (sel₁ m₂)) =
      dist (p_grid (sel₂ m₁)) (p_grid (sel₂ m₂)))
    (P_max γBar R : ℝ) :
    outageProb P (fun ω ↦ optChannelMag P_max (selectVector sel₁ (h_grid ω))
        (selectRows sel₁ (G_grid ω))) γBar R =
      outageProb P (fun ω ↦ optChannelMag P_max (selectVector sel₂ (h_grid ω))
        (selectRows sel₂ (G_grid ω))) γBar R := by
  have hsub : (jakesCorrMatrixComplex lam p_grid).submatrix sel₁ sel₁ =
      (jakesCorrMatrixComplex lam p_grid).submatrix sel₂ sel₂ := by
    ext m₁ m₂
    simp only [Matrix.submatrix_apply, jakesCorrMatrixComplex_apply, jakesCorrMatrix_apply,
      hdist m₁ m₂]
  have hh' : HasLaw h_grid (TauCeti.Probability.properComplexGaussianMeasure 0
      ((A * β₂ : ℂ) • jakesCorrMatrixComplex lam p_grid)) P := by
    rw [← frisUserChannelLaw_def]; exact hh
  have hG' : ∀ l : Fin L, HasLaw (fun ω n ↦ G_grid ω n l)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((A * β₁ : ℂ) • jakesCorrMatrixComplex lam p_grid)) P := fun l ↦ by
    rw [← bsFrisColumnLaw_def]; exact hG_law l
  exact outageProb_optChannelMag_eq_of_same_submatrix P hA hβ₁ hβ₂
    (jakesCorrMatrixComplex_posSemidef lam p_grid) hh' hG_indep hG' hhG hsub P_max γBar R

/-- Joint BF+PS outage probability invariance under uncorrelated Rayleigh fading (`R_grid = 1`) for
any two injective selectors `sel₁, sel₂` (such as Conventional RIS vs. any injective FRIS
configuration). -/
theorem outageProb_optChannelMag_uncorrelated_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {N M L : ℕ} {A β₁ β₂ : ℝ} (hA : 0 ≤ A)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) {h_grid : Ω → Fin N → ℂ} (hh : HasLaw h_grid
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((A * β₂ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) P)
    {G_grid : Ω → Matrix (Fin N) (Fin L) ℂ} (hG_indep : iIndepFun (fun l ω n ↦ G_grid ω n l) P)
    (hG_law : ∀ l : Fin L, HasLaw (fun ω n ↦ G_grid ω n l)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((A * β₁ : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))) P)
    (hhG : IndepFun h_grid G_grid P) {sel₁ sel₂ : Fin M → Fin N}
    (hsel₁ : Function.Injective sel₁) (hsel₂ : Function.Injective sel₂) (P_max γBar R : ℝ) :
    outageProb P (fun ω ↦ optChannelMag P_max (selectVector sel₁ (h_grid ω))
        (selectRows sel₁ (G_grid ω))) γBar R =
      outageProb P (fun ω ↦ optChannelMag P_max (selectVector sel₂ (h_grid ω))
        (selectRows sel₂ (G_grid ω))) γBar R :=
  outageProb_eq_of_uncorrelated_injective P hA hβ₁ hβ₂ hh hG_indep hG_law hhG hsel₁ hsel₂
    (continuous_optChannelMag M L P_max).measurable γBar R

/-- Channel-dependent joint `(SPO + BF + PS)` optimal end-to-end channel magnitude maximizing
`optChannelMag P_max` over all feasible FRIS position selectors `sel` on the grid. -/
@[expose] def spoOptChannelMag (Mh Mv qh qv L : ℕ) (dH dV D P_max : ℝ)
    (h_grid : Fin ((qh * Mh) * (qv * Mv)) → ℂ)
    (G_grid : Matrix (Fin ((qh * Mh) * (qv * Mv))) (Fin L) ℂ) : ℝ :=
  sSup {z : ℝ | ∃ sel : Fin (Mh * Mv) → Fin ((qh * Mh) * (qv * Mv)),
    IsFeasiblePositionConfig (subareaByIndex Mh Mv qh qv dH dV) D
      (gridPointByIndex (qh * Mh) (qv * Mv) dH dV ∘ sel) ∧
    z = optChannelMag P_max (selectVector sel h_grid) (selectRows sel G_grid)}

private lemma finite_spoOptChannelMagSet (Mh Mv qh qv L : ℕ) (dH dV D P_max : ℝ)
    (h_grid : Fin ((qh * Mh) * (qv * Mv)) → ℂ)
    (G_grid : Matrix (Fin ((qh * Mh) * (qv * Mv))) (Fin L) ℂ) :
    {z : ℝ | ∃ sel : Fin (Mh * Mv) → Fin ((qh * Mh) * (qv * Mv)),
      IsFeasiblePositionConfig (subareaByIndex Mh Mv qh qv dH dV) D
        (gridPointByIndex (qh * Mh) (qv * Mv) dH dV ∘ sel) ∧
      z = optChannelMag P_max (selectVector sel h_grid) (selectRows sel G_grid)}.Finite := by
  refine (Set.finite_range fun sel : Fin (Mh * Mv) → Fin ((qh * Mh) * (qv * Mv)) ↦
    optChannelMag P_max (selectVector sel h_grid) (selectRows sel G_grid)).subset ?_
  rintro z ⟨sel, _, rfl⟩; exact ⟨sel, rfl⟩

/-- Channel-dependent `(SPO + BF + PS)` dominates `(BF + PS)` at Conventional RIS for every
channel realization `(h_grid, G_grid)`. -/
theorem spoOptChannelMag_dominates_conventionalRis {Mh Mv qh qv L : ℕ}
    (hqh : 0 < qh) (hqv : 0 < qv) {dH dV D P_max : ℝ} (hdH : 0 < dH) (hdV : 0 < dV)
    (hD : D ≤ min ((qh : ℝ) * dH) ((qv : ℝ) * dV))
    (h_grid : Fin ((qh * Mh) * (qv * Mv)) → ℂ)
    (G_grid : Matrix (Fin ((qh * Mh) * (qv * Mv))) (Fin L) ℂ) :
    optChannelMag P_max (selectVector (conventionalRisSelector Mh Mv qh qv hqh hqv) h_grid)
        (selectRows (conventionalRisSelector Mh Mv qh qv hqh hqv) G_grid) ≤
      spoOptChannelMag Mh Mv qh qv L dH dV D P_max h_grid G_grid :=
  le_csSup (finite_spoOptChannelMagSet Mh Mv qh qv L dH dV D P_max h_grid G_grid).bddAbove
    ⟨conventionalRisSelector Mh Mv qh qv hqh hqv,
      isFeasiblePositionConfig_conventionalRisSelector hqh hqv hdH hdV hD, rfl⟩

/-- Outage probability of channel-dependent `(SPO + BF + PS)` is at most that of `(BF + PS)` at
Conventional RIS for any `γBar ≥ 0`. -/
theorem outageProb_spoOptChannelMag_le_conventionalRis {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {Mh Mv qh qv L : ℕ}
    (hqh : 0 < qh) (hqv : 0 < qv) {dH dV D P_max γBar : ℝ} (hdH : 0 < dH) (hdV : 0 < dV)
    (hD : D ≤ min ((qh : ℝ) * dH) ((qv : ℝ) * dV)) (hγ : 0 ≤ γBar)
    (h_grid : Ω → Fin ((qh * Mh) * (qv * Mv)) → ℂ)
    (G_grid : Ω → Matrix (Fin ((qh * Mh) * (qv * Mv))) (Fin L) ℂ) (R : ℝ) :
    outageProb P (fun ω ↦ spoOptChannelMag Mh Mv qh qv L dH dV D P_max (h_grid ω) (G_grid ω))
        γBar R ≤
      outageProb P (fun ω ↦ optChannelMag P_max
        (selectVector (conventionalRisSelector Mh Mv qh qv hqh hqv) (h_grid ω))
        (selectRows (conventionalRisSelector Mh Mv qh qv hqh hqv) (G_grid ω))) γBar R := by
  rw [outageProb_def, outageProb_def]
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
  have hle := spoOptChannelMag_dominates_conventionalRis hqh hqv hdH hdV hD (h_grid ω) (G_grid ω)
    (P_max := P_max)
  have hnn : 0 ≤ optChannelMag P_max
      (selectVector (conventionalRisSelector Mh Mv qh qv hqh hqv) (h_grid ω))
      (selectRows (conventionalRisSelector Mh Mv qh qv hqh hqv) (G_grid ω)) :=
    optChannelMag_nonneg _ _ _
  have hsq : 1 + γBar * (optChannelMag P_max
      (selectVector (conventionalRisSelector Mh Mv qh qv hqh hqv) (h_grid ω))
      (selectRows (conventionalRisSelector Mh Mv qh qv hqh hqv) (G_grid ω))) ^ 2 ≤
      1 + γBar * (spoOptChannelMag Mh Mv qh qv L dH dV D P_max (h_grid ω) (G_grid ω)) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hle) hγ]
  have hpos : 0 < 1 + γBar * (optChannelMag P_max
      (selectVector (conventionalRisSelector Mh Mv qh qv hqh hqv) (h_grid ω))
      (selectRows (conventionalRisSelector Mh Mv qh qv hqh hqv) (G_grid ω))) ^ 2 := by
    positivity
  exact lt_of_le_of_lt (Real.logb_le_logb_of_le one_lt_two hpos hsq) hω

/-- Mean of the product of independent `nakagamiMeasure 1 (A * β₂)` and
`nakagamiMeasure 1 (A * β₁)` channel magnitudes in terms of `Real.Gamma (3 / 2)`. -/
theorem integral_prod_nakagami_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {A β₁ β₂ : ℝ} (hA : 0 < A) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) {U V : Ω → ℝ} (hUV : U ⟂ᵢ[P] V)
    (hU : HasLaw U (TauCeti.Probability.nakagamiMeasure 1 (A * β₂)) P)
    (hV : HasLaw V (TauCeti.Probability.nakagamiMeasure 1 (A * β₁)) P) :
    ∫ ω, U ω * V ω ∂P =
      (Real.sqrt (A * β₂) * Real.Gamma (3 / 2)) * (Real.sqrt (A * β₁) * Real.Gamma (3 / 2)) := by
  rw [hUV.integral_fun_mul_eq_mul_integral hU.aemeasurable.aestronglyMeasurable
    hV.aemeasurable.aestronglyMeasurable, hU.integral_eq, hV.integral_eq,
    TauCeti.Probability.integral_id_nakagamiMeasure zero_lt_one (mul_pos hA hβ₂),
    TauCeti.Probability.integral_id_nakagamiMeasure zero_lt_one (mul_pos hA hβ₁)]; norm_num

/-- Closed-form mean `(π / 4) * √(A * β₁ * (A * β₂))` of the product of independent
`nakagamiMeasure 1 (A * β₂)` and `nakagamiMeasure 1 (A * β₁)` channel magnitudes. -/
theorem integral_prod_nakagami_one_eq_pi_div_four {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {A β₁ β₂ : ℝ} (hA : 0 < A) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) {U V : Ω → ℝ} (hUV : U ⟂ᵢ[P] V)
    (hU : HasLaw U (TauCeti.Probability.nakagamiMeasure 1 (A * β₂)) P)
    (hV : HasLaw V (TauCeti.Probability.nakagamiMeasure 1 (A * β₁)) P) :
    ∫ ω, U ω * V ω ∂P = (Real.pi / 4) * Real.sqrt (A * β₁ * (A * β₂)) := by
  rw [integral_prod_nakagami_one P hA hβ₁ hβ₂ hUV hU hV,
    show Real.Gamma (3 / 2) = (1 / 2) * Real.sqrt Real.pi by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
        Real.Gamma_one_half_eq]]
  calc (Real.sqrt (A * β₂) * ((1 / 2) * Real.sqrt Real.pi)) *
          (Real.sqrt (A * β₁) * ((1 / 2) * Real.sqrt Real.pi))
      = (Real.sqrt Real.pi * Real.sqrt Real.pi) / 4 *
          (Real.sqrt (A * β₁) * Real.sqrt (A * β₂)) := by ring
    _ = (Real.pi / 4) * Real.sqrt (A * β₁ * (A * β₂)) := by
        rw [Real.mul_self_sqrt Real.pi_pos.le, ← Real.sqrt_mul (mul_pos hA hβ₁).le (A * β₂)]

/-- Second moment `A * β₁ * (A * β₂)` of the product of independent `nakagamiMeasure 1 (A * β₂)`
and `nakagamiMeasure 1 (A * β₁)` channel magnitudes. -/
theorem integral_sq_prod_nakagami_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {A β₁ β₂ : ℝ} (hA : 0 < A) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) {U V : Ω → ℝ} (hUV : U ⟂ᵢ[P] V)
    (hU : HasLaw U (TauCeti.Probability.nakagamiMeasure 1 (A * β₂)) P)
    (hV : HasLaw V (TauCeti.Probability.nakagamiMeasure 1 (A * β₁)) P) :
    ∫ ω, (U ω * V ω) ^ 2 ∂P = A * β₁ * (A * β₂) := by
  have hUV2 : (fun ω ↦ (U ω) ^ 2) ⟂ᵢ[P] (fun ω ↦ (V ω) ^ 2) :=
    hUV.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  rw [show (fun ω ↦ (U ω * V ω) ^ 2) = fun ω ↦ (U ω) ^ 2 * (V ω) ^ 2 by ext ω; ring,
    hUV2.integral_fun_mul_eq_mul_integral (hU.aemeasurable.pow_const 2).aestronglyMeasurable
      (hV.aemeasurable.pow_const 2).aestronglyMeasurable]
  change P[(fun x : ℝ ↦ x ^ 2) ∘ U] * P[(fun x : ℝ ↦ x ^ 2) ∘ V] = _
  rw [hU.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop),
    hV.integral_comp (f := fun x : ℝ ↦ x ^ 2) (by fun_prop),
    TauCeti.Probability.integral_sq_nakagamiMeasure zero_lt_one (mul_pos hA hβ₂),
    TauCeti.Probability.integral_sq_nakagamiMeasure zero_lt_one (mul_pos hA hβ₁), mul_comm]

/-- Square-integrability (`MemLp · 2 P`) of the product of independent Nakagami-1 magnitudes. -/
lemma memLp_two_prod_nakagami_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {A β₁ β₂ : ℝ} {U V : Ω → ℝ} (hUV : U ⟂ᵢ[P] V)
    (hU : HasLaw U (TauCeti.Probability.nakagamiMeasure 1 (A * β₂)) P)
    (hV : HasLaw V (TauCeti.Probability.nakagamiMeasure 1 (A * β₁)) P) :
    MemLp (fun ω ↦ U ω * V ω) 2 P := by
  refine (memLp_two_iff_integrable_sq
    (hU.aemeasurable.mul hV.aemeasurable).aestronglyMeasurable).2 ?_
  have hUV2 : (fun ω ↦ (U ω) ^ 2) ⟂ᵢ[P] (fun ω ↦ (V ω) ^ 2) :=
    hUV.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hmul : ((fun ω ↦ (U ω) ^ 2) * (fun ω ↦ (V ω) ^ 2)) = fun x ↦ (U * V) x ^ 2 := by
    ext ω; dsimp only [Pi.mul_apply]; ring
  rw [← hmul]; exact hUV2.integrable_mul
    (hU.integrable_fun_comp (TauCeti.Probability.integrable_pow_nakagamiMeasure 1 (A * β₂) 2))
    (hV.integrable_fun_comp (TauCeti.Probability.integrable_pow_nakagamiMeasure 1 (A * β₁) 2))

/-- Variance `A * β₁ * (A * β₂) * (1 - π^2 / 16)` of the product of independent
`nakagamiMeasure 1 (A * β₂)` and `nakagamiMeasure 1 (A * β₁)` channel magnitudes. -/
theorem variance_prod_nakagami_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {A β₁ β₂ : ℝ} (hA : 0 < A) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    {U V : Ω → ℝ} (hUV : U ⟂ᵢ[P] V)
    (hU : HasLaw U (TauCeti.Probability.nakagamiMeasure 1 (A * β₂)) P)
    (hV : HasLaw V (TauCeti.Probability.nakagamiMeasure 1 (A * β₁)) P) :
    variance (fun ω ↦ U ω * V ω) P = A * β₁ * (A * β₂) * (1 - Real.pi ^ 2 / 16) := by
  rw [variance_eq_sub (memLp_two_prod_nakagami_one P hUV hU hV)]
  change (∫ ω, (U ω * V ω) ^ 2 ∂P) - (∫ ω, U ω * V ω ∂P) ^ 2 = _
  rw [integral_sq_prod_nakagami_one P hA hβ₁ hβ₂ hUV hU hV,
    integral_prod_nakagami_one_eq_pi_div_four P hA hβ₁ hβ₂ hUV hU hV,
    mul_pow, Real.sq_sqrt (by positivity)]; ring

private lemma iIndepFun_prodMk_of_indepFun {Ω ι α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω}
    {X : ι → Ω → α} {Y : ι → Ω → β} (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P)
    (hXm : ∀ i, Measurable (X i)) (hYm : ∀ i, Measurable (Y i)) :
    iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P := by
  classical
  let π : ι → Set (Set Ω) := fun i ↦ {s | ∃ A B, MeasurableSet A ∧ MeasurableSet B ∧
    s = (fun ω ↦ (X i ω, Y i ω)) ⁻¹' (A ×ˢ B)}
  have h_le : ∀ i, MeasurableSpace.comap (fun ω ↦ (X i ω, Y i ω)) inferInstance ≤
      (inferInstance : MeasurableSpace Ω) := fun i ↦ ((hXm i).prodMk (hYm i)).comap_le
  have h_pi : ∀ i, IsPiSystem (π i) := by
    rintro i _ ⟨A₁, B₁, hA₁, hB₁, rfl⟩ _ ⟨A₂, B₂, hA₂, hB₂, rfl⟩ _
    refine ⟨A₁ ∩ A₂, B₁ ∩ B₂, hA₁.inter hA₂, hB₁.inter hB₂, ?_⟩
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]; tauto
  have h_gen : ∀ i, MeasurableSpace.comap (fun ω ↦ (X i ω, Y i ω)) inferInstance =
      MeasurableSpace.generateFrom (π i) := by
    intro i; have hprod : (inferInstance : MeasurableSpace (α × β)) =
        MeasurableSpace.generateFrom {C : Set (α × β) | ∃ A B,
          MeasurableSet A ∧ MeasurableSet B ∧ C = A ×ˢ B} := by
      rw [← generateFrom_prod]; refine congrArg MeasurableSpace.generateFrom ?_; ext C
      exact ⟨fun hC ↦ by rcases Set.mem_image2.mp hC with ⟨A, hA, B, hB, rfl⟩; exact ⟨A, B, hA, hB,
        rfl⟩,
        fun ⟨A, B, hA, hB, hEq⟩ ↦ hEq ▸ Set.mem_image2_of_mem hA hB⟩
    rw [hprod, MeasurableSpace.comap_generateFrom]; congr 1; ext s
    simp only [Set.mem_image, Set.mem_ofPred_eq, π]
    exact ⟨fun ⟨_, ⟨A, B, hA, hB, rfl⟩, hs⟩ ↦ ⟨A, B, hA, hB, hs.symm⟩,
      fun ⟨A, B, hA, hB, hs⟩ ↦ ⟨A ×ˢ B, ⟨A, B, hA, hB, rfl⟩, hs.symm⟩⟩
  refine iIndepSets.iIndep h_le π h_pi h_gen fun S f hf ↦ ae_of_all _ fun _ ↦ ?_
  simp only [Kernel.const_apply]
  choose A B hA hB hf_eq using fun i : S ↦ hf i.1 i.2
  let A' : ι → Set α := fun i ↦ if hi : i ∈ S then A ⟨i, hi⟩ else Set.univ
  let B' : ι → Set β := fun i ↦ if hi : i ∈ S then B ⟨i, hi⟩ else Set.univ
  have hA' : ∀ i, MeasurableSet (A' i) := fun i ↦ by
    dsimp [A']; split_ifs with hi
    · exact hA _
    · exact .univ
  have hB' : ∀ i, MeasurableSet (B' i) := fun i ↦ by
    dsimp [B']; split_ifs with hi
    · exact hB _
    · exact .univ
  have hf_inter : ⋂ i ∈ S, f i = (⋂ i ∈ S, X i ⁻¹' A' i) ∩ (⋂ i ∈ S, Y i ⁻¹' B' i) := by
    ext ω; simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨h1, h2⟩ i hi ↦ ?_⟩
    · have hω := h i hi; rw [hf_eq ⟨i, hi⟩] at hω; simpa [A', hi] using hω.1
    · have hω := h i hi; rw [hf_eq ⟨i, hi⟩] at hω; simpa [B', hi] using hω.2
    · rw [hf_eq ⟨i, hi⟩]; exact ⟨by simpa [A', hi] using h1 i hi, by simpa [B', hi] using h2 i hi⟩
  have hmeas_X : MeasurableSet[MeasurableSpace.comap (fun ω i ↦ X i ω) inferInstance]
      (⋂ i ∈ S, X i ⁻¹' A' i) :=
    ⟨Set.pi (↑S) A', MeasurableSet.pi S.countable_toSet fun i _ ↦ hA' i, by ext ω; simp⟩
  have hmeas_Y : MeasurableSet[MeasurableSpace.comap (fun ω i ↦ Y i ω) inferInstance]
      (⋂ i ∈ S, Y i ⁻¹' B' i) :=
    ⟨Set.pi (↑S) B', MeasurableSet.pi S.countable_toSet fun i _ ↦ hB' i, by ext ω; simp⟩
  rw [hf_inter,
    ProbabilityTheory.IndepSet.measure_inter_eq_mul (hXY.indepSet_of_measurableSet hmeas_X hmeas_Y),
    hX.measure_inter_preimage_eq_mul S (fun i _ ↦ hA' i),
    hY.measure_inter_preimage_eq_mul S (fun i _ ↦ hB' i), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have h_ind_i : X i ⟂ᵢ[P] Y i := hXY.comp (measurable_pi_apply i) (measurable_pi_apply i)
  rw [← h_ind_i.measure_inter_preimage_eq_mul (A' i) (B' i) (hA' i) (hB' i)]
  congr 1; ext ω; simp [hf_eq ⟨i, hi⟩, A', B', hi]

private lemma iIndepFun_prodMk_of_indepFun₀ {Ω ι α β : Type*} [Countable ι] [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω}
    {X : ι → Ω → α} {Y : ι → Ω → β} (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω i ↦ Y i ω) P)
    (hXm : ∀ i, AEMeasurable (X i) P) (hYm : ∀ i, AEMeasurable (Y i) P) :
    iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P := by
  have hX_ae : (fun ω i ↦ X i ω) =ᵐ[P] fun ω i ↦ (hXm i).mk (X i) ω :=
    (ae_all_iff.mpr fun i ↦ (hXm i).ae_eq_mk).mono fun _ h ↦ funext h
  have hY_ae : (fun ω i ↦ Y i ω) =ᵐ[P] fun ω i ↦ (hYm i).mk (Y i) ω :=
    (ae_all_iff.mpr fun i ↦ (hYm i).ae_eq_mk).mono fun _ h ↦ funext h
  refine (iIndepFun_prodMk_of_indepFun (hX.congr fun i ↦ (hXm i).ae_eq_mk)
    (hY.congr fun i ↦ (hYm i).ae_eq_mk) (hXY.congr hX_ae hY_ae)
    (fun i ↦ (hXm i).measurable_mk) (fun i ↦ (hYm i).measurable_mk)).congr fun i ↦ ?_
  filter_upwards [(hXm i).ae_eq_mk, (hYm i).ae_eq_mk] with ω h1 h2; exact Prod.ext h1.symm h2.symm

/-- Mutual independence of the elementwise channel products `‖h m‖ * ‖G m 0‖` when `h` and `G`
are independent and each has mutually independent coordinates. -/
theorem iIndepFun_norm_mul_elem {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {M : ℕ}
    {h : Ω → Fin M → ℂ} {G : Ω → Matrix (Fin M) (Fin 1) ℂ}
    (h_indep_G : IndepFun h G P)
    (hh_indep : iIndepFun (fun m ω ↦ h ω m) P) (hG_indep : iIndepFun (fun m ω ↦ G ω m 0) P)
    (hh_meas : ∀ m : Fin M, AEMeasurable (fun ω ↦ h ω m) P)
    (hG_meas : ∀ m : Fin M, AEMeasurable (fun ω ↦ G ω m 0) P) :
    iIndepFun (fun m ω ↦ ‖h ω m‖ * ‖G ω m 0‖) P := by
  have hU_indep : iIndepFun (fun m ω ↦ ‖h ω m‖) P :=
    hh_indep.comp₀ (fun _ z ↦ ‖z‖) hh_meas (fun _ ↦ continuous_norm.aemeasurable)
  have hV_indep : iIndepFun (fun m ω ↦ ‖G ω m 0‖) P :=
    hG_indep.comp₀ (fun _ z ↦ ‖z‖) hG_meas (fun _ ↦ continuous_norm.aemeasurable)
  have hUV_indep : IndepFun (fun ω m ↦ ‖h ω m‖) (fun ω m ↦ ‖G ω m 0‖) P :=
    h_indep_G.comp (Measurable.of_eval fun m ↦ (measurable_pi_apply m).norm)
      (Measurable.of_eval fun m ↦ (Matrix.measurable_apply (i := m) (j := 0)).norm)
  exact (iIndepFun_prodMk_of_indepFun₀ hU_indep hV_indep hUV_indep
    (fun m ↦ (hh_meas m).norm) (fun m ↦ (hG_meas m).norm)).comp
    (fun _ (p : ℝ × ℝ) ↦ p.1 * p.2) (fun _ ↦ measurable_fst.mul measurable_snd)

/-- Variance of `coherentChannelMag` for $L = 1$ in the uncorrelated regime (`M` independent
elements). -/
theorem variance_coherentChannelMag_uncorrelated {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M : ℕ} {A β₁ β₂ : ℝ} (hA : 0 < A) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) {h : Ω → Fin M → ℂ} {G : Ω → Matrix (Fin M) (Fin 1) ℂ}
    (h_indep_G : IndepFun h G P) (hh_indep : iIndepFun (fun m ω ↦ h ω m) P)
    (hG_indep : iIndepFun (fun m ω ↦ G ω m 0) P)
    (hh_meas : ∀ m : Fin M, AEMeasurable (fun ω ↦ h ω m) P)
    (hG_meas : ∀ m : Fin M, AEMeasurable (fun ω ↦ G ω m 0) P)
    (hh_law : ∀ m : Fin M,
      HasLaw (fun ω ↦ ‖h ω m‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₂)) P)
    (hG_law : ∀ m : Fin M,
      HasLaw (fun ω ↦ ‖G ω m 0‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₁)) P) :
    variance (fun ω ↦ coherentChannelMag (h ω) (G ω) (fun _ ↦ 1)) P =
      (M : ℝ) * (A * β₁ * (A * β₂) * (1 - Real.pi ^ 2 / 16)) := by
  let X : Fin M → Ω → ℝ := fun m ω ↦ ‖h ω m‖ * ‖G ω m 0‖
  have hX_indep := iIndepFun_norm_mul_elem P h_indep_G hh_indep hG_indep hh_meas hG_meas
  have hUV_m : ∀ m : Fin M, (fun ω ↦ ‖h ω m‖) ⟂ᵢ[P] (fun ω ↦ ‖G ω m 0‖) :=
    fun m ↦ h_indep_G.comp ((measurable_pi_apply m).norm) (Matrix.measurable_apply.norm)
  have hsum : (fun ω ↦ coherentChannelMag (h ω) (G ω) (fun _ ↦ 1)) = ∑ m : Fin M, X m := by
    ext ω; rw [coherentChannelMag_finOne]; exact (Finset.sum_apply ω Finset.univ X).symm
  rw [hsum, IndepFun.variance_sum
    (fun m _ ↦ memLp_two_prod_nakagami_one P (hUV_m m) (hh_law m) (hG_law m))
    (fun m _ n _ hmn ↦ hX_indep.indepFun hmn),
    Finset.sum_congr rfl fun m _ ↦
      variance_prod_nakagami_one P hA hβ₁ hβ₂ (hUV_m m) (hh_law m) (hG_law m),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Coherent $O(M^2)$ second moment scaling of `coherentChannelMag` for $L = 1$ under
independent Nakagami-1 element magnitudes. -/
theorem integral_sq_coherentChannelMag_uncorrelated {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M : ℕ} {A β₁ β₂ : ℝ} (hA : 0 < A) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) {h : Ω → Fin M → ℂ} {G : Ω → Matrix (Fin M) (Fin 1) ℂ}
    (h_indep_G : IndepFun h G P) (hh_indep : iIndepFun (fun m ω ↦ h ω m) P)
    (hG_indep : iIndepFun (fun m ω ↦ G ω m 0) P)
    (hh_meas : ∀ m : Fin M, AEMeasurable (fun ω ↦ h ω m) P)
    (hG_meas : ∀ m : Fin M, AEMeasurable (fun ω ↦ G ω m 0) P)
    (hh_law : ∀ m : Fin M,
      HasLaw (fun ω ↦ ‖h ω m‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₂)) P)
    (hG_law : ∀ m : Fin M,
      HasLaw (fun ω ↦ ‖G ω m 0‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₁)) P) :
    ∫ ω, (coherentChannelMag (h ω) (G ω) (fun _ ↦ 1)) ^ 2 ∂P =
      A * β₁ * (A * β₂) * ((M : ℝ) + (M : ℝ) * ((M : ℝ) - 1) * Real.pi ^ 2 / 16) := by
  let X : Fin M → Ω → ℝ := fun m ω ↦ ‖h ω m‖ * ‖G ω m 0‖
  have hUV_m : ∀ m : Fin M, (fun ω ↦ ‖h ω m‖) ⟂ᵢ[P] (fun ω ↦ ‖G ω m 0‖) :=
    fun m ↦ h_indep_G.comp ((measurable_pi_apply m).norm) (Matrix.measurable_apply.norm)
  have hX_Lp : ∀ m : Fin M, MemLp (X m) 2 P :=
    fun m ↦ memLp_two_prod_nakagami_one P (hUV_m m) (hh_law m) (hG_law m)
  let S : Ω → ℝ := fun ω ↦ ∑ m : Fin M, X m ω
  have hS_eq : (fun ω ↦ coherentChannelMag (h ω) (G ω) (fun _ ↦ 1)) = S := by
    ext ω; rw [coherentChannelMag_finOne]
  have hS_mean : ∫ ω, S ω ∂P = (M : ℝ) * ((Real.pi / 4) * Real.sqrt (A * β₁ * (A * β₂))) := by
    rw [integral_finsetSum Finset.univ fun m _ ↦ (hX_Lp m).integrable one_le_two,
      Finset.sum_congr rfl fun m _ ↦
        integral_prod_nakagami_one_eq_pi_div_four P hA hβ₁ hβ₂ (hUV_m m) (hh_law m) (hG_law m),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hS_var : variance S P = (M : ℝ) * (A * β₁ * (A * β₂) * (1 - Real.pi ^ 2 / 16)) := by
    rw [← hS_eq]; exact variance_coherentChannelMag_uncorrelated P hA hβ₁ hβ₂ h_indep_G hh_indep
      hG_indep hh_meas hG_meas hh_law hG_law
  have hsq : ∫ ω, (S ω) ^ 2 ∂P = variance S P + (∫ ω, S ω ∂P) ^ 2 := by
    have h := variance_eq_sub (memLp_finsetSum Finset.univ fun m _ ↦ hX_Lp m)
    change variance S P = (∫ ω, (S ω) ^ 2 ∂P) - (∫ ω, S ω ∂P) ^ 2 at h; linarith
  rw [show (fun ω ↦ (coherentChannelMag (h ω) (G ω) (fun _ ↦ 1)) ^ 2) = fun ω ↦ (S ω) ^ 2 by
      ext ω; rw [← hS_eq], hsq, hS_var, hS_mean, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity)]; ring

/-- Coherent $O(M^2)$ expected SNR scaling for $L = 1$ under independent Nakagami-1 element
magnitudes. -/
theorem integral_coherentSNR_uncorrelated {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M : ℕ} {A β₁ β₂ : ℝ} (hA : 0 < A) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (γBar : ℝ) {h : Ω → Fin M → ℂ} {G : Ω → Matrix (Fin M) (Fin 1) ℂ}
    (h_indep_G : IndepFun h G P) (hh_indep : iIndepFun (fun m ω ↦ h ω m) P)
    (hG_indep : iIndepFun (fun m ω ↦ G ω m 0) P)
    (hh_meas : ∀ m : Fin M, AEMeasurable (fun ω ↦ h ω m) P)
    (hG_meas : ∀ m : Fin M, AEMeasurable (fun ω ↦ G ω m 0) P)
    (hh_law : ∀ m : Fin M,
      HasLaw (fun ω ↦ ‖h ω m‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₂)) P)
    (hG_law : ∀ m : Fin M,
      HasLaw (fun ω ↦ ‖G ω m 0‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₁)) P) :
    ∫ ω, coherentSNR γBar (h ω) (G ω) (fun _ ↦ 1) ∂P =
      γBar * (A * β₁ * (A * β₂)) * ((M : ℝ) + (M : ℝ) * ((M : ℝ) - 1) * Real.pi ^ 2 / 16) := by
  simp_rw [coherentSNR_def]; rw [integral_const_mul,
    integral_sq_coherentChannelMag_uncorrelated P hA hβ₁ hβ₂ h_indep_G hh_indep hG_indep
      hh_meas hG_meas hh_law hG_law]; ring

/-- Non-coherent $O(M)$ expected SNR scaling for $L = 1$ under fixed (unaligned) phase shifts
`φ` when the element channels are independent with zero-mean `h_m`. -/
theorem integral_receivedSNR_noncoherent_uncorrelated {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {M : ℕ} {A β₁ β₂ : ℝ} (hA : 0 < A) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (γBar : ℝ) (φ : Fin M → ℝ) {h : Ω → Fin M → ℂ}
    {G : Ω → Matrix (Fin M) (Fin 1) ℂ} (h_indep_G : IndepFun h G P)
    (hh_indep : iIndepFun (fun m ω ↦ h ω m) P)
    (hh_int : ∀ m : Fin M, Integrable (fun ω ↦ h ω m) P)
    (hG_int : ∀ m : Fin M, Integrable (fun ω ↦ G ω m 0) P)
    (hh_zero : ∀ m : Fin M, ∫ ω, h ω m ∂P = 0)
    (hh_law : ∀ m : Fin M,
      HasLaw (fun ω ↦ ‖h ω m‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₂)) P)
    (hG_law : ∀ m : Fin M,
      HasLaw (fun ω ↦ ‖G ω m 0‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₁)) P) :
    ∫ ω, receivedSNR γBar (h ω) φ (G ω) (fun _ ↦ 1) ∂P =
      γBar * (A * β₁ * (A * β₂)) * (M : ℝ) := by
  let T : Fin M → Ω → ℂ := fun m ω ↦
    star (h ω m) * Complex.exp (Complex.I * (φ m : ℂ)) * G ω m 0
  have heff : ∀ ω, effectiveChannel (h ω) φ (G ω) (fun _ ↦ 1) = ∑ m : Fin M, T m ω := fun ω ↦ by
    rw [effectiveChannel_eq_single_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [T, Matrix.mulVec, dotProduct]
  have hUV_m : ∀ m : Fin M, (fun ω ↦ ‖h ω m‖) ⟂ᵢ[P] (fun ω ↦ ‖G ω m 0‖) :=
    fun m ↦ h_indep_G.comp ((measurable_pi_apply m).norm) (Matrix.measurable_apply.norm)
  have hT_norm_sq : ∀ m : Fin M, (fun ω ↦ ‖T m ω‖ ^ 2) = fun ω ↦ (‖h ω m‖ * ‖G ω m 0‖) ^ 2 := by
    intro m; ext ω; simp only [T, norm_mul, norm_star,
      show Complex.I * (φ m : ℂ) = ((φ m : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hT_Lp : ∀ m : Fin M, MemLp (T m) 2 P := fun m ↦ by
    have hTm : AEStronglyMeasurable (T m) P :=
      (((Complex.conjCLE.continuous.comp_aestronglyMeasurable (hh_int m).1).mul
        aestronglyMeasurable_const).mul (hG_int m).1)
    refine (memLp_norm_iff hTm).mp ((memLp_two_iff_integrable_sq hTm.norm).mpr ?_)
    rw [hT_norm_sq m]
    exact (memLp_two_prod_nakagami_one P (hUV_m m) (hh_law m) (hG_law m)).integrable_sq
  have hoff : ∀ m n : Fin M, m ≠ n → ∫ ω, star (T m ω) * T n ω ∂P = 0 := fun m n hmn ↦ by
    let c : ℂ := star (Complex.exp (Complex.I * (φ m : ℂ))) * Complex.exp (Complex.I * (φ n : ℂ))
    have hind_h : (fun ω ↦ h ω m) ⟂ᵢ[P] (fun ω ↦ star (h ω n)) :=
      (hh_indep.indepFun hmn).comp measurable_id continuous_star.measurable
    have hstar_hn : Integrable (fun ω ↦ star (h ω n)) P :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp (hh_int n)
    have hind_all :
        (fun ω ↦ h ω m * star (h ω n)) ⟂ᵢ[P] (fun ω ↦ star (G ω m 0) * G ω n 0) :=
      h_indep_G.comp (φ := fun f : Fin M → ℂ ↦ f m * star (f n))
        (ψ := fun M : Matrix (Fin M) (Fin 1) ℂ ↦ star (M m 0) * M n 0)
        ((measurable_pi_apply m).mul (continuous_star.measurable.comp (measurable_pi_apply n)))
        ((continuous_star.measurable.comp (Matrix.measurable_apply (i := m) (j := 0))).mul
          (Matrix.measurable_apply (i := n) (j := 0)))
    rw [show (fun ω ↦ star (T m ω) * T n ω) =
          fun ω ↦ c * ((h ω m * star (h ω n)) * (star (G ω m 0) * G ω n 0)) by
        ext ω; simp only [T, c, star_mul, star_star]; ring, integral_const_mul,
      hind_all.integral_fun_mul_eq_mul_integral (hind_h.integrable_mul (hh_int m) hstar_hn).1
        ((Complex.conjCLE.continuous.comp_aestronglyMeasurable (hG_int m).1).mul (hG_int n).1),
      hind_h.integral_fun_mul_eq_mul_integral (hh_int m).1 hstar_hn.1, hh_zero m,
      zero_mul, zero_mul, mul_zero]
  have hnorm_sum : ∀ ω, ‖∑ m : Fin M, T m ω‖ ^ 2 =
      ∑ m : Fin M, ∑ n : Fin M, (star (T m ω) * T n ω).re := fun ω ↦ by
    rw [← Complex.ofReal_re (‖∑ m : Fin M, T m ω‖ ^ 2), ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj, mul_comm, ← RCLike.star_def, star_sum, Finset.sum_mul, Complex.re_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [Finset.mul_sum, Complex.re_sum]
  have hint_prod : ∀ m n : Fin M, Integrable (fun ω ↦ star (T m ω) * T n ω) P := fun m n ↦ by
    refine ((hT_Lp m).norm.integrable_sq.add (hT_Lp n).norm.integrable_sq).mono'
      ((hT_Lp m).aestronglyMeasurable.star.mul (hT_Lp n).aestronglyMeasurable) ?_
    filter_upwards with ω; dsimp only [Pi.add_apply]; rw [norm_mul, norm_star]
    nlinarith [sq_nonneg (‖T m ω‖ - ‖T n ω‖)]
  have hint_sq : ∫ ω, ‖effectiveChannel (h ω) φ (G ω) (fun _ ↦ 1)‖ ^ 2 ∂P =
      (M : ℝ) * (A * β₁ * (A * β₂)) := by
    simp_rw [heff, hnorm_sum]
    have hint_row : ∀ m : Fin M,
        Integrable (fun ω ↦ ∑ n : Fin M, (star (T m ω) * T n ω).re) P := fun m ↦
      integrable_finsetSum Finset.univ fun n _ ↦ Complex.reCLM.integrable_comp (hint_prod m n)
    rw [integral_finsetSum Finset.univ fun m _ ↦ hint_row m]
    have hrow : ∀ m : Fin M,
        (∫ ω, ∑ n : Fin M, (star (T m ω) * T n ω).re ∂P) = A * β₁ * (A * β₂) := fun m ↦ by
      have hrow_int : (∫ ω, ∑ n : Fin M, (star (T m ω) * T n ω).re ∂P) =
          ∑ n : Fin M, ∫ ω, (star (T m ω) * T n ω).re ∂P := by
        simpa only [Complex.reCLM_apply] using
          integral_finsetSum Finset.univ fun n _ ↦ Complex.reCLM.integrable_comp (hint_prod m n)
      rw [hrow_int, Finset.sum_eq_single m]
      · have hself : ∀ ω, (star (T m ω) * T m ω).re = ‖T m ω‖ ^ 2 := fun ω ↦ by
          rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_re]
        simp_rw [hself]; rw [hT_norm_sq m]
        exact integral_sq_prod_nakagami_one P hA hβ₁ hβ₂ (hUV_m m) (hh_law m) (hG_law m)
      · intro n _ hnm; change (∫ ω, Complex.reCLM (star (T m ω) * T n ω) ∂P) = 0
        rw [Complex.reCLM.integral_comp_comm (hint_prod m n), hoff m n hnm.symm, map_zero]
      · intro hm; exact absurd (Finset.mem_univ m) hm
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [receivedSNR_def]; rw [integral_const_mul, hint_sq]; ring

/-- Under `properComplexGaussianMeasure 0 ((σ2 : ℂ) • 1)` with `0 ≤ σ2`, the `M` complex
coordinates are mutually independent (`iIndepFun`). -/
theorem iIndepFun_eval_properComplexGaussianMeasure_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {M : ℕ} {σ2 : ℝ} (hσ : 0 ≤ σ2) {Z : Ω → Fin M → ℂ}
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure 0 ((σ2 : ℂ) • 1)) P) :
    iIndepFun (fun m ω ↦ Z ω m) P := by
  have hprob : IsProbabilityMeasure P := hZ.isProbabilityMeasure
  have hG : HasGaussianLaw (fun ω m ↦ Z ω m) P :=
    ⟨hZ.aemeasurable, by rw [hZ.map_eq]; infer_instance⟩
  refine hG.iIndepFun_of_covariance_strongDual fun i j hij L₁ L₂ ↦ ?_
  have hmeas : ∀ (L : StrongDual ℝ ℂ) (k : Fin M),
      AEMeasurable (fun z : Fin M → ℂ ↦ L (z k))
        (TauCeti.Probability.properComplexGaussianMeasure 0
          ((σ2 : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) :=
    fun L k ↦ (L.continuous.measurable.comp (measurable_pi_apply k)).aemeasurable
  rw [show (L₁ ∘ fun ω ↦ Z ω i) = fun ω ↦ L₁ (Z ω i) from rfl,
    show (L₂ ∘ fun ω ↦ Z ω j) = fun ω ↦ L₂ (Z ω j) from rfl,
    hZ.covariance_fun_comp (hmeas L₁ i) (hmeas L₂ j)]
  let S := TauCeti.Probability.complexGaussianRealCovariance
    ((σ2 : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))
  have hS : S.PosSemidef := by
    rw [TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff]
    have h1m : (1 : Matrix (Fin M) (Fin M) ℂ).PosSemidef := by
      simpa using Matrix.posSemidef_conjTranspose_mul_self (1 : Matrix (Fin M) (Fin M) ℂ)
    exact h1m.smul (by exact_mod_cast hσ)
  let e := (TauCeti.complexToRealEuclidean (Fin M)).symm
  let ν := multivariateGaussian (TauCeti.complexToRealEuclidean (Fin M) 0) S
  have he_law : HasLaw (⇑e) (TauCeti.Probability.properComplexGaussianMeasure 0
      ((σ2 : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) ν :=
    ⟨e.continuous.measurable.aemeasurable,
      (TauCeti.Probability.properComplexGaussianMeasure_def 0
        ((σ2 : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))).symm⟩
  rw [← he_law.covariance_fun_comp (hmeas L₁ i) (hmeas L₂ j)]
  have hf : ∀ (L : StrongDual ℝ ℂ) (k : Fin M),
      (fun x : EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦ L (e x k)) =
        (fun x ↦ L 1 * x (Sum.inl k)) + (fun x ↦ L Complex.I * x (Sum.inr k)) := by
    intro L k; ext x
    have hk : e x k = x (Sum.inl k) • (1 : ℂ) + x (Sum.inr k) • Complex.I := by
      rw [TauCeti.complexToRealEuclidean_symm_apply]; simp [Complex.real_smul]
    dsimp only [Pi.add_apply]; rw [hk, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hcoord : ∀ s, MemLp (fun x : EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦ x s) 2 ν :=
    fun s ↦ (EuclideanSpace.proj (𝕜 := ℝ) s).comp_memLp' IsGaussian.memLp_two_id
  have hS_zero : ∀ s₁ s₂ : Fin M ⊕ Fin M, s₁ ≠ s₂ → S s₁ s₂ = 0 := by
    intro s₁ s₂ hs
    cases s₁ <;> cases s₂ <;> simp_all [S,
      TauCeti.Probability.complexGaussianRealCovariance_inl_inl,
      TauCeti.Probability.complexGaussianRealCovariance_inl_inr,
      TauCeti.Probability.complexGaussianRealCovariance_inr_inl,
      TauCeti.Probability.complexGaussianRealCovariance_inr_inr, Matrix.one_apply] <;>
      split_ifs <;> simp
  have hterm : ∀ (c₁ c₂ : ℝ) (s₁ s₂ : Fin M ⊕ Fin M), s₁ ≠ s₂ →
      cov[fun x : EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦ c₁ * x s₁, fun x ↦ c₂ * x s₂; ν] = 0 :=
    fun c₁ c₂ s₁ s₂ hs ↦ by
      rw [covariance_const_mul_left c₁, covariance_const_mul_right c₂,
        covariance_eval_multivariateGaussian hS, hS_zero s₁ s₂ hs, mul_zero, mul_zero]
  rw [hf L₁ i, hf L₂ j,
    covariance_add_left ((hcoord _).const_mul _) ((hcoord _).const_mul _)
      (((hcoord _).const_mul _).add ((hcoord _).const_mul _)),
    covariance_add_right ((hcoord _).const_mul _) ((hcoord _).const_mul _)
      ((hcoord _).const_mul _),
    covariance_add_right ((hcoord _).const_mul _) ((hcoord _).const_mul _)
      ((hcoord _).const_mul _),
    hterm _ _ _ _ (by simp [hij]), hterm _ _ _ _ (by simp),
    hterm _ _ _ _ (by simp), hterm _ _ _ _ (by simp [hij])]; ring

/-- Under `properComplexGaussianMeasure 0 ((σ2 : ℂ) • 1)` with `0 < σ2`, each coordinate modulus
`‖Z m‖` follows `nakagamiMeasure 1 σ2`. -/
theorem hasLaw_norm_eval_properComplexGaussianMeasure_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {M : ℕ} {σ2 : ℝ} (hσ : 0 < σ2) {Z : Ω → Fin M → ℂ}
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure 0 ((σ2 : ℂ) • 1)) P)
    (m : Fin M) :
    HasLaw (fun ω ↦ ‖Z ω m‖) (TauCeti.Probability.nakagamiMeasure 1 σ2) P := by
  have h1m : (1 : Matrix (Fin M) (Fin M) ℂ).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self (1 : Matrix (Fin M) (Fin M) ℂ)
  have hcov : ((σ2 : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := by
    rw [show ((σ2 : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) = σ2 • 1 by ext i j; simp]
    exact h1m.smul hσ.le
  have hdiag : (((σ2 : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) m m).re = σ2 := by simp
  have hmap := TauCeti.Probability.map_norm_sub_eval_properComplexGaussianMeasure
    (0 : Fin M → ℂ) hcov m (by rw [hdiag]; exact hσ)
  simp only [Pi.zero_apply, sub_zero, hdiag] at hmap
  have hcomp : HasLaw ((fun z : Fin M → ℂ ↦ ‖z m‖) ∘ Z)
      ((TauCeti.Probability.properComplexGaussianMeasure 0 ((σ2 : ℂ) • 1)).map
        (fun z : Fin M → ℂ ↦ ‖z m‖)) P :=
    ⟨(by fun_prop : Measurable fun z : Fin M → ℂ ↦ ‖z m‖).aemeasurable.comp_aemeasurable
      hZ.aemeasurable,
      by rw [← AEMeasurable.map_map_of_aemeasurable
        (by fun_prop : Measurable fun z : Fin M → ℂ ↦ ‖z m‖).aemeasurable hZ.aemeasurable,
        hZ.map_eq]⟩
  rw [hmap] at hcomp; rw [TauCeti.Probability.nakagamiMeasure_eq_chiMeasure]; norm_num
  simpa [Function.comp_def] using hcomp

private lemma uncorrelated_gaussian_channel_hyps {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {M : ℕ} {A β₁ β₂ : ℝ} (hA : 0 < A) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    {h : Ω → Fin M → ℂ} {G : Ω → Matrix (Fin M) (Fin 1) ℂ}
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0
      ((A * β₂ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P)
    (hG : HasLaw (fun ω m ↦ G ω m 0) (TauCeti.Probability.properComplexGaussianMeasure 0
      ((A * β₁ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P) :
    iIndepFun (fun m ω ↦ h ω m) P ∧ iIndepFun (fun m ω ↦ G ω m 0) P ∧
      (∀ m, HasLaw (fun ω ↦ ‖h ω m‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₂)) P) ∧
      (∀ m, HasLaw (fun ω ↦ ‖G ω m 0‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₁)) P) := by
  have hh' : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0
      (((A * β₂ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P := by
    simpa [Complex.ofReal_mul] using hh
  have hG' : HasLaw (fun ω m ↦ G ω m 0) (TauCeti.Probability.properComplexGaussianMeasure 0
      (((A * β₁ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P := by
    simpa [Complex.ofReal_mul] using hG
  exact ⟨iIndepFun_eval_properComplexGaussianMeasure_one P (by positivity) hh',
    iIndepFun_eval_properComplexGaussianMeasure_one P (by positivity) hG',
    fun m ↦ hasLaw_norm_eval_properComplexGaussianMeasure_one P (mul_pos hA hβ₂) hh' m,
    fun m ↦ by
      simpa using hasLaw_norm_eval_properComplexGaussianMeasure_one P (mul_pos hA hβ₁) hG' m⟩

/-- Variance of `coherentChannelMag` for $L = 1$ directly from uncorrelated proper complex
Gaussian channel laws `𝒞𝒩(0, A β₂ I_M)` and `𝒞𝒩(0, A β₁ I_M)`. -/
theorem variance_coherentChannelMag_uncorrelated_of_gaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {M : ℕ} {A β₁ β₂ : ℝ} (hA : 0 < A) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    {h : Ω → Fin M → ℂ} {G : Ω → Matrix (Fin M) (Fin 1) ℂ} (h_indep_G : IndepFun h G P)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0
      ((A * β₂ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P)
    (hG : HasLaw (fun ω m ↦ G ω m 0) (TauCeti.Probability.properComplexGaussianMeasure 0
      ((A * β₁ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P) :
    variance (fun ω ↦ coherentChannelMag (h ω) (G ω) (fun _ ↦ 1)) P =
      (M : ℝ) * (A * β₁ * (A * β₂) * (1 - Real.pi ^ 2 / 16)) := by
  have hprob : IsProbabilityMeasure P := hh.isProbabilityMeasure
  obtain ⟨h1, h2, h3, h4⟩ := uncorrelated_gaussian_channel_hyps P hA hβ₁ hβ₂ hh hG
  exact variance_coherentChannelMag_uncorrelated P hA hβ₁ hβ₂ h_indep_G h1 h2
    (fun m ↦ (measurable_pi_apply m).aemeasurable.comp_aemeasurable hh.aemeasurable)
    (fun m ↦ (measurable_pi_apply m).aemeasurable.comp_aemeasurable hG.aemeasurable) h3 h4

/-- Coherent $O(M^2)$ expected SNR scaling for $L = 1$ directly from uncorrelated proper complex
Gaussian channel laws `𝒞𝒩(0, A β₂ I_M)` and `𝒞𝒩(0, A β₁ I_M)`. -/
theorem integral_coherentSNR_uncorrelated_of_gaussianLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {M : ℕ} {A β₁ β₂ : ℝ} (hA : 0 < A) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (γBar : ℝ) {h : Ω → Fin M → ℂ} {G : Ω → Matrix (Fin M) (Fin 1) ℂ}
    (h_indep_G : IndepFun h G P)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0
      ((A * β₂ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P)
    (hG : HasLaw (fun ω m ↦ G ω m 0) (TauCeti.Probability.properComplexGaussianMeasure 0
      ((A * β₁ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P) :
    ∫ ω, coherentSNR γBar (h ω) (G ω) (fun _ ↦ 1) ∂P =
      γBar * (A * β₁ * (A * β₂)) * ((M : ℝ) + (M : ℝ) * ((M : ℝ) - 1) * Real.pi ^ 2 / 16) := by
  have hprob : IsProbabilityMeasure P := hh.isProbabilityMeasure
  obtain ⟨h1, h2, h3, h4⟩ := uncorrelated_gaussian_channel_hyps P hA hβ₁ hβ₂ hh hG
  exact integral_coherentSNR_uncorrelated P hA hβ₁ hβ₂ γBar h_indep_G h1 h2
    (fun m ↦ (measurable_pi_apply m).aemeasurable.comp_aemeasurable hh.aemeasurable)
    (fun m ↦ (measurable_pi_apply m).aemeasurable.comp_aemeasurable hG.aemeasurable) h3 h4

end Papers.arxiv_2511_18663

end
