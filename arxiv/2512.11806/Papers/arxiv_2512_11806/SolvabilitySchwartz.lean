module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. E. Egwe, "Invariant Differential
   Operators on the Heisenberg Group", arXiv:2512.11806, https://arxiv.org/abs/2512.11806.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11806.Counterexample
public import Papers.arxiv_2512_11806.PlancherelOps

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bounded Right Inverses, Schwartz Mapping of `Π_λ(g)`, and Smooth Cutoffs

This module provides the bounded-right-inverse framework and Schwartz/cutoff infrastructure for the
repaired Rothschild (1979) local solvability theorem in `Invariant_DOP_Hn.tex` §3
(`arXiv:2512.11806`, `L192–293`):
1. `HasSchrodingerBoundedRightInverse` and its equivalence with
   `HasSchrodingerBoundedLeftInverse n (formalAdjointPDO P)`, plus homogeneity scaling of
   `schrodingerSchwartzOp n lam (formalAdjointPDO P)`.
2. Schwartz regularity `integratedSchrodinger_mem_schwartz` of `Π_λ(h)` on `𝓢(EuclidRn n, ℂ)` and
   the right-inverse factorization `Π_λ(P^\tau g) ∘ R = Π_λ(g)`.
3. Vertical antiderivatives and `exists_cutoff_vertDeriv_eqOn`, realizing any smooth right-hand
   side locally near `g₀` as `T^N g_cut` with `g_cut ∈ C_c^\infty(\mathbb{H}_n)`.

## Main declarations

- `HasSchrodingerBoundedRightInverse`, `hasSchrodingerBoundedRightInverse_def`,
  `hasSchrodingerBoundedRightInverse_iff_leftInverse_formalAdjoint`: weak bounded-right-inverse
  criterion for `π_λ(P)` and equivalence with `HasSchrodingerBoundedLeftInverse` for `P^*`.
- `schrodingerSchwartzOp_formalAdjoint_of_isHomogeneous`: homogeneity scaling of `π_λ(P^*)`.
- `integratedSchrodinger_mem_schwartz`,
  `integratedSchrodinger_transposePDO_comp_rightInverse`: Schwartz mapping of `Π_λ(h)` and
  right-inverse factorization `Π_λ(P^\tau g) ∘ R = Π_λ(g)`.
- `flipHn_apply_pdoT_pow`, `exists_cutoff_vertDeriv_eqOn`: vertical-derivative inversion and
  local smooth compactly supported cutoff `f_cut = T^N g_cut`.

## Source correspondence

- `Invariant_DOP_Hn.tex` §3 (`arXiv:2512.11806`, L192–L293).
-/

noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal Real Topology ComplexConjugate SchwartzMap Distributions ContDiff

public section

namespace Papers.arxiv_2512_11806

/-! ### 1. Bounded Right Inverse and Homogeneity of `P^*` -/

section BoundedRightInverse

/-- Weak bounded-right-inverse condition for `π_λ(P)` across `lam ≠ 0` (repaired Rothschild 1979
criterion, `Invariant_DOP_Hn.tex` `L192–293`): for each `lam ≠ 0`, there exists a bounded operator
`R` on `SchrodingerHilbert n` satisfying `⟨π_λ(P^*) ψ, R v⟩ = ⟨ψ, v⟩` for all
`v : SchrodingerHilbert n` and `ψ : 𝓢(EuclidRn n, ℂ)`. -/
def HasSchrodingerBoundedRightInverse (n : ℕ) (P : LeftInvariantPDO n) : Prop :=
  ∀ lam : ℝ, lam ≠ 0 →
    ∃ R : SchrodingerHilbert n →L[ℂ] SchrodingerHilbert n,
      ∀ (v : SchrodingerHilbert n) (ψ : 𝓢(EuclidRn n, ℂ)),
        ⟪(schrodingerSchwartzOp n lam (formalAdjointPDO P) ψ).toLp 2, R v⟫_ℂ =
          ⟪ψ.toLp 2, v⟫_ℂ

private lemma hasSchrodingerBoundedRightInverse_def_aux (n : ℕ) (P : LeftInvariantPDO n) :
    HasSchrodingerBoundedRightInverse n P ↔
      ∀ lam : ℝ, lam ≠ 0 →
        ∃ R : SchrodingerHilbert n →L[ℂ] SchrodingerHilbert n,
          ∀ (v : SchrodingerHilbert n) (ψ : 𝓢(EuclidRn n, ℂ)),
            ⟪(schrodingerSchwartzOp n lam (formalAdjointPDO P) ψ).toLp 2, R v⟫_ℂ =
              ⟪ψ.toLp 2, v⟫_ℂ :=
  Iff.rfl

theorem hasSchrodingerBoundedRightInverse_def (n : ℕ) (P : LeftInvariantPDO n) :
    HasSchrodingerBoundedRightInverse n P ↔
      ∀ lam : ℝ, lam ≠ 0 →
        ∃ R : SchrodingerHilbert n →L[ℂ] SchrodingerHilbert n,
          ∀ (v : SchrodingerHilbert n) (ψ : 𝓢(EuclidRn n, ℂ)),
            ⟪(schrodingerSchwartzOp n lam (formalAdjointPDO P) ψ).toLp 2, R v⟫_ℂ =
              ⟪ψ.toLp 2, v⟫_ℂ :=
  hasSchrodingerBoundedRightInverse_def_aux n P

/-- Equivalence between `HasSchrodingerBoundedRightInverse n P` and
`HasSchrodingerBoundedLeftInverse n (formalAdjointPDO P)` via Hilbert-space adjoints. -/
theorem hasSchrodingerBoundedRightInverse_iff_leftInverse_formalAdjoint
    (n : ℕ) (P : LeftInvariantPDO n) :
    HasSchrodingerBoundedRightInverse n P ↔
      HasSchrodingerBoundedLeftInverse n (formalAdjointPDO P) := by
  rw [hasSchrodingerBoundedRightInverse_def, hasSchrodingerBoundedLeftInverse_def]
  constructor
  · intro h lam hlam
    obtain ⟨R, hR⟩ := h lam hlam
    refine ⟨ContinuousLinearMap.adjoint R, fun φ ↦ ext_inner_right ℂ fun v ↦ ?_⟩
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact hR v φ
  · intro h lam hlam
    obtain ⟨B, hB⟩ := h lam hlam
    refine ⟨ContinuousLinearMap.adjoint B, fun v ψ ↦ ?_⟩
    rw [ContinuousLinearMap.adjoint_inner_right, hB ψ]

private lemma hermitePiBasis_ext_inner_left {n : ℕ} {u v : SchrodingerHilbert n}
    (h : ∀ a : Fin n → ℕ, ⟪u, hermitePiBasis n a⟫_ℂ = ⟪v, hermitePiBasis n a⟫_ℂ) :
    u = v := by
  apply (hermitePiBasis n).repr.injective
  ext a
  simp only [HilbertBasis.repr_apply_apply]
  rw [← inner_conj_symm ((hermitePiBasis n) a) u,
    ← inner_conj_symm ((hermitePiBasis n) a) v, h a]

/-- Homogeneity scaling for `schrodingerSchwartzOp` on `formalAdjointPDO P`. -/
theorem schrodingerSchwartzOp_formalAdjoint_of_isHomogeneous (n : ℕ) {lam : ℝ} (hlam : lam ≠ 0)
    {P : LeftInvariantPDO n} {d : ℕ} (hP : IsHomogeneous P d) :
    schrodingerSchwartzOp n lam (formalAdjointPDO P) =
      (Real.sqrt |lam| : ℂ) ^ d • schrodingerSchwartzOp n (Real.sign lam) (formalAdjointPDO P) := by
  ext φ u
  have hLp :
      ((schrodingerSchwartzOp n lam (formalAdjointPDO P) φ).toLp 2
          (volume : Measure (EuclidRn n))) =
        (((Real.sqrt |lam| : ℂ) ^ d •
          schrodingerSchwartzOp n (Real.sign lam) (formalAdjointPDO P) φ).toLp 2 volume) := by
    refine hermitePiBasis_ext_inner_left fun a ↦ ?_
    rw [hermitePiBasis_eq_toLp n a]
    set ψ : 𝓢(EuclidRn n, ℂ) := hermitePiSchwartz n a
    have h1 :
        ⟪(schrodingerSchwartzOp n lam (formalAdjointPDO P) φ).toLp 2, ψ.toLp 2⟫_ℂ =
          ⟪φ.toLp 2, (schrodingerSchwartzOp n lam P ψ).toLp 2⟫_ℂ := by
      rw [← inner_conj_symm, ← inner_schrodingerSchwartzOp_toLp n lam P ψ φ, inner_conj_symm]
    have h2 :
        ⟪(schrodingerSchwartzOp n (Real.sign lam) (formalAdjointPDO P) φ).toLp 2, ψ.toLp 2⟫_ℂ =
          ⟪φ.toLp 2, (schrodingerSchwartzOp n (Real.sign lam) P ψ).toLp 2⟫_ℂ := by
      rw [← inner_conj_symm, ← inner_schrodingerSchwartzOp_toLp n (Real.sign lam) P ψ φ,
        inner_conj_symm]
    have hto1 : (((Real.sqrt |lam| : ℂ) ^ d • schrodingerSchwartzOp n (Real.sign lam) P ψ).toLp 2
          (volume : Measure (EuclidRn n))) =
        (Real.sqrt |lam| : ℂ) ^ d •
          (schrodingerSchwartzOp n (Real.sign lam) P ψ).toLp 2 volume := by
      simpa only [SchwartzMap.toLpCLM_apply] using
        map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclidRn n)))
          ((Real.sqrt |lam| : ℂ) ^ d) (schrodingerSchwartzOp n (Real.sign lam) P ψ)
    have hto2 : (((Real.sqrt |lam| : ℂ) ^ d •
          schrodingerSchwartzOp n (Real.sign lam) (formalAdjointPDO P) φ).toLp 2
            (volume : Measure (EuclidRn n))) =
        (Real.sqrt |lam| : ℂ) ^ d •
          (schrodingerSchwartzOp n (Real.sign lam) (formalAdjointPDO P) φ).toLp 2 volume := by
      simpa only [SchwartzMap.toLpCLM_apply] using
        map_smul (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure (EuclidRn n)))
          ((Real.sqrt |lam| : ℂ) ^ d)
          (schrodingerSchwartzOp n (Real.sign lam) (formalAdjointPDO P) φ)
    have hconj : starRingEnd ℂ ((Real.sqrt |lam| : ℂ) ^ d) = (Real.sqrt |lam| : ℂ) ^ d := by
      rw [← Complex.ofReal_pow, Complex.conj_ofReal]
    rw [h1, schrodingerSchwartzOp_of_isHomogeneous n hlam hP, smul_apply, hto1, inner_smul_right,
      ← h2, hto2, inner_smul_left, hconj]
  have hae : (⇑(schrodingerSchwartzOp n lam (formalAdjointPDO P) φ) : EuclidRn n → ℂ) =ᵐ[volume]
      ⇑((Real.sqrt |lam| : ℂ) ^ d •
        schrodingerSchwartzOp n (Real.sign lam) (formalAdjointPDO P) φ) := by
    have ha := (schrodingerSchwartzOp n lam (formalAdjointPDO P) φ).coeFn_toLp 2
      (volume : Measure (EuclidRn n))
    have hb := ((Real.sqrt |lam| : ℂ) ^ d •
      schrodingerSchwartzOp n (Real.sign lam) (formalAdjointPDO P) φ).coeFn_toLp 2
      (volume : Measure (EuclidRn n))
    exact ha.symm.trans ((Filter.EventuallyEq.of_eq
      (congrArg (fun z : SchrodingerHilbert n ↦ (z : EuclidRn n → ℂ)) hLp)).trans hb)
  have hfn := Measure.eq_of_ae_eq hae
    (schrodingerSchwartzOp n lam (formalAdjointPDO P) φ).continuous
    ((Real.sqrt |lam| : ℂ) ^ d •
      schrodingerSchwartzOp n (Real.sign lam) (formalAdjointPDO P) φ).continuous
  exact congrFun hfn u

end BoundedRightInverse

/-! ### 2. Schwartz Regularity of `Π_λ(g)` and Right-Inverse Factorization -/

section SchwartzMapping

private lemma norm_iteratedFDeriv_exp_comp_clm {n : ℕ} (L : EuclidRn n →L[ℝ] ℂ)
    (hre : ∀ u : EuclidRn n, (L u).re = 0) :
    ∀ (j : ℕ) (u : EuclidRn n),
      ‖iteratedFDeriv ℝ j (fun x : EuclidRn n ↦ Complex.exp (L x)) u‖ ≤ ‖L‖ ^ j
  | 0, u => by
    rw [norm_iteratedFDeriv_zero, pow_zero, Complex.norm_exp, hre u, Real.exp_zero]
  | j + 1, u => by
    rw [← norm_iteratedFDeriv_fderiv]
    let T : ℂ →L[ℝ] (EuclidRn n →L[ℝ] ℂ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun c ↦ c • L
          map_add' := fun a b ↦ add_smul a b L
          map_smul' := fun r c ↦ by
            ext v
            simp only [RingHom.id_apply, smul_apply, smul_eq_mul, Complex.real_smul]
            ring }
    have hT_norm : ‖T‖ ≤ ‖L‖ :=
      ContinuousLinearMap.opNorm_le_bound T (norm_nonneg L) fun c ↦ by
        change ‖c • L‖ ≤ ‖L‖ * ‖c‖
        rw [norm_smul, mul_comm]
    have hfderiv : fderiv ℝ (fun x : EuclidRn n ↦ Complex.exp (L x)) =
        T ∘ fun x : EuclidRn n ↦ Complex.exp (L x) := by
      ext x v
      have hd : HasFDerivAt (fun y : EuclidRn n ↦ Complex.exp (L y))
          (T (Complex.exp (L x))) x := by
        refine (((Complex.hasDerivAt_exp (L x)).hasFDerivAt.restrictScalars ℝ).comp x
          L.hasFDerivAt).congr_fderiv ?_
        ext w
        simp [T, smul_eq_mul, mul_comm]
      rw [hd.fderiv]
      rfl
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (fun x : EuclidRn n ↦ Complex.exp (L x)) u :=
      (((Complex.contDiff_exp : ContDiff ℂ (⊤ : ℕ∞) Complex.exp).restrict_scalars ℝ).comp
        (L.contDiff.of_le (by exact_mod_cast le_top))).contDiffAt
    rw [hfderiv]
    calc ‖iteratedFDeriv ℝ j (T ∘ fun x : EuclidRn n ↦ Complex.exp (L x)) u‖
        ≤ ‖T‖ * ‖iteratedFDeriv ℝ j (fun x : EuclidRn n ↦ Complex.exp (L x)) u‖ :=
          T.norm_iteratedFDeriv_comp_left hcd (by exact_mod_cast le_top)
      _ ≤ ‖L‖ * ‖L‖ ^ j :=
          mul_le_mul hT_norm (norm_iteratedFDeriv_exp_comp_clm L hre j u)
            (norm_nonneg _) (norm_nonneg L)
      _ = ‖L‖ ^ (j + 1) := by ring

/-- First component of `(hnSplitEquiv n).symm (x, y, t)` is `x`. -/
theorem horizRe_hnSplit_symm {n : ℕ} (x y : EuclidRn n) (t : ℝ) :
    horizRe ((hnSplitEquiv n).symm (x, y, t)) = x := by
  have h := (hnSplitEquiv_apply ((hnSplitEquiv n).symm (x, y, t))).symm.trans
    ((hnSplitEquiv n).apply_symm_apply (x, y, t))
  exact congrArg Prod.fst h

/-- Second component of `(hnSplitEquiv n).symm (x, y, t)` is `y`. -/
theorem horizIm_hnSplit_symm {n : ℕ} (x y : EuclidRn n) (t : ℝ) :
    horizIm ((hnSplitEquiv n).symm (x, y, t)) = y := by
  have h := (hnSplitEquiv_apply ((hnSplitEquiv n).symm (x, y, t))).symm.trans
    ((hnSplitEquiv n).apply_symm_apply (x, y, t))
  exact congrArg (Prod.fst ∘ Prod.snd) h

/-- Vertical coordinate of `(hnSplitEquiv n).symm (x, y, t)` is `t`. -/
theorem vert_hnSplit_symm {n : ℕ} (x y : EuclidRn n) (t : ℝ) :
    ((hnSplitEquiv n).symm (x, y, t)).vert = t := by
  have h := (hnSplitEquiv_apply ((hnSplitEquiv n).symm (x, y, t))).symm.trans
    ((hnSplitEquiv n).apply_symm_apply (x, y, t))
  exact congrArg (Prod.snd ∘ Prod.snd) h

private def integratedSchrodingerIntegrand {n : ℕ} (lam : ℝ) (h : CRHeisenberg n → ℂ)
    (φ : 𝓢(EuclidRn n, ℂ)) (u : EuclidRn n) (xyz : EuclidRn n × EuclidRn n × ℝ) : ℂ :=
  h ((hnSplitEquiv n).symm xyz) *
    schrodingerRepFun n lam ((hnSplitEquiv n).symm xyz) (φ : EuclidRn n → ℂ) u

private lemma contDiff_integratedSchrodingerIntegrand {n : ℕ} (lam : ℝ)
    {h : CRHeisenberg n → ℂ} (hh : IsSmoothHn n h) (φ : 𝓢(EuclidRn n, ℂ)) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (integratedSchrodingerIntegrand lam h φ)) := by
  have hh_sp : ContDiff ℝ (⊤ : ℕ∞) (h ∘ (hnSplitEquiv n).symm) :=
    (isSmoothHn_iff_hnSplit h).mp hh
  have h1 : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclidRn n × (EuclidRn n × EuclidRn n × ℝ) ↦
        (h ∘ (hnSplitEquiv n).symm) p.2) := hh_sp.comp contDiff_snd
  have hx : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclidRn n × (EuclidRn n × EuclidRn n × ℝ) ↦ p.2.1) := contDiff_snd.fst
  have hy : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclidRn n × (EuclidRn n × EuclidRn n × ℝ) ↦ p.2.2.1) := contDiff_snd.snd.fst
  have ht : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclidRn n × (EuclidRn n × EuclidRn n × ℝ) ↦ p.2.2.2) := contDiff_snd.snd.snd
  have hang : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclidRn n × (EuclidRn n × EuclidRn n × ℝ) ↦
        lam * p.2.2.2 - 2 * Real.sign lam * Real.sqrt |lam| * inner ℝ p.1 p.2.2.1 -
          2 * lam * inner ℝ p.2.1 p.2.2.1) :=
    ((contDiff_const.mul ht).sub (contDiff_const.mul (contDiff_fst.inner ℝ hy))).sub
      (contDiff_const.mul (hx.inner ℝ hy))
  have hexp : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclidRn n × (EuclidRn n × EuclidRn n × ℝ) ↦
        Complex.exp (Complex.I * ((lam * p.2.2.2 -
          2 * Real.sign lam * Real.sqrt |lam| * inner ℝ p.1 p.2.2.1 -
          2 * lam * inner ℝ p.2.1 p.2.2.1 : ℝ) : ℂ))) :=
    ((Complex.contDiff_exp : ContDiff ℂ (⊤ : ℕ∞) Complex.exp).restrict_scalars ℝ).comp
      ((contDiff_const (c := Complex.I)).mul
        ((Complex.ofRealCLM.contDiff.of_le (by exact_mod_cast le_top)).comp hang))
  have hφ : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : EuclidRn n × (EuclidRn n × EuclidRn n × ℝ) ↦
        (φ : EuclidRn n → ℂ) (p.1 + (2 * Real.sqrt |lam|) • p.2.1)) :=
    (φ.smooth ⊤).comp (contDiff_fst.add ((contDiff_const (c := (2 * Real.sqrt |lam|))).smul hx))
  have hunc : Function.uncurry (integratedSchrodingerIntegrand lam h φ) =
      fun p : EuclidRn n × (EuclidRn n × EuclidRn n × ℝ) ↦
        h ((hnSplitEquiv n).symm p.2) *
          Complex.exp (Complex.I * ((lam * p.2.2.2 -
            2 * Real.sign lam * Real.sqrt |lam| * inner ℝ p.1 p.2.2.1 -
            2 * lam * inner ℝ p.2.1 p.2.2.1 : ℝ) : ℂ)) *
          (φ : EuclidRn n → ℂ) (p.1 + (2 * Real.sqrt |lam|) • p.2.1) := by
    ext ⟨u, x, y, t⟩
    dsimp only [Function.uncurry, integratedSchrodingerIntegrand]
    rw [schrodingerRepFun_def, horizRe_hnSplit_symm, horizIm_hnSplit_symm, vert_hnSplit_symm]
    ring
  rw [hunc]
  exact (h1.mul hexp).mul hφ

private lemma exists_bound_norm_pow_iteratedFDeriv_integrand {n : ℕ} (lam : ℝ)
    {h : CRHeisenberg n → ℂ} (hh : IsSmoothHn n h) (hsupp : HasCompactSupport h)
    (φ : 𝓢(EuclidRn n, ℂ)) (k m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : EuclidRn n, ∀ xyz ∈ hnSplitEquiv n '' tsupport h,
      ‖u‖ ^ k * ‖iteratedFDeriv ℝ m
        (fun v ↦ integratedSchrodingerIntegrand lam h φ v xyz) u‖ ≤ C := by
  let K : Set (EuclidRn n × EuclidRn n × ℝ) := hnSplitEquiv n '' tsupport h
  have hK : IsCompact K := hsupp.image (hnSplitEquiv n).continuous
  let r : ℝ := 2 * Real.sqrt |lam|
  obtain ⟨p₀, hp₀⟩ := hh.continuous.norm.exists_forall_ge_of_hasCompactSupport hsupp.norm
  let Mh : ℝ := ‖h p₀‖
  have hMh_nn : 0 ≤ Mh := norm_nonneg _
  have hK_bdd : ∃ R : ℝ, 0 ≤ R ∧ ∀ xyz ∈ K,
      ‖r • xyz.1‖ ≤ R ∧ 2 * Real.sqrt |lam| * ‖xyz.2.1‖ ≤ R := by
    rcases K.eq_empty_or_nonempty with hE | hNE
    · exact ⟨0, le_rfl, fun xyz hxyz ↦ by simp [hE] at hxyz⟩
    · have hc1 : Continuous (fun xyz : EuclidRn n × EuclidRn n × ℝ ↦ ‖r • xyz.1‖) := by fun_prop
      have hc2 : Continuous (fun xyz : EuclidRn n × EuclidRn n × ℝ ↦
          2 * Real.sqrt |lam| * ‖xyz.2.1‖) := by fun_prop
      obtain ⟨a, ha, ha_max⟩ := hK.exists_isMaxOn hNE (hc1.max hc2).continuousOn
      exact ⟨max (‖r • a.1‖) (2 * Real.sqrt |lam| * ‖a.2.1‖), by positivity, fun xyz hxyz ↦
        ⟨(le_max_left _ _).trans (ha_max hxyz), (le_max_right _ _).trans (ha_max hxyz)⟩⟩
  obtain ⟨R, hR_nn, hR⟩ := hK_bdd
  let Cφ (q l : ℕ) : ℝ := max (Classical.choose (φ.decay' q l)) 0
  have hCφ_nn (q l : ℕ) : 0 ≤ Cφ q l := le_max_right _ _
  have hCφ (q l : ℕ) (z : EuclidRn n) : ‖z‖ ^ q * ‖iteratedFDeriv ℝ l φ z‖ ≤ Cφ q l :=
    (Classical.choose_spec (φ.decay' q l) z).trans (le_max_left _ _)
  let Dφ (l : ℕ) : ℝ :=
    ∑ q ∈ Finset.range (k + 1), (k.choose q : ℝ) * R ^ (k - q) * Cφ q l
  let Ctot : ℝ :=
    Mh * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (R + 1) ^ j * Dφ (m - j)
  refine ⟨Ctot, by positivity, fun u xyz hxyz ↦ ?_⟩
  rcases xyz with ⟨x, y, t⟩
  let p : CRHeisenberg n := (hnSplitEquiv n).symm (x, y, t)
  let c₀ : ℂ := h p * Complex.exp (Complex.I * ((lam * t - 2 * lam * inner ℝ x y : ℝ) : ℂ))
  let L : EuclidRn n →L[ℝ] ℂ :=
    ((-2 * Real.sign lam * Real.sqrt |lam| : ℝ) : ℂ) •
      (Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ y)))
  have hL_re : ∀ v : EuclidRn n, (L v).re = 0 := fun v ↦ by
    simp [L, Complex.real_smul]
  have hL_norm : ‖L‖ ≤ R + 1 := by
    refine (ContinuousLinearMap.opNorm_le_bound L (by positivity) fun v ↦ ?_).trans
      (le_add_of_le_of_nonneg (hR (x, y, t) hxyz).2 zero_le_one)
    simp only [L, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, innerSL_apply_apply, norm_smul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, norm_mul, abs_neg, abs_two,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsgn : |Real.sign lam| ≤ 1 := by
      rcases lt_trichotomy lam 0 with h1 | rfl | h1
      · simp [Real.sign_of_neg h1]
      · simp
      · simp [Real.sign_of_pos h1]
    calc 2 * |Real.sign lam| * Real.sqrt |lam| * ‖inner ℝ y v‖
        ≤ 2 * 1 * Real.sqrt |lam| * (‖y‖ * ‖v‖) := by
          gcongr; exact abs_real_inner_le_norm y v
      _ = (2 * Real.sqrt |lam| * ‖y‖) * ‖v‖ := by ring
  have hc₀_norm : ‖c₀‖ ≤ Mh := by
    rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hp₀ p
  have hfn : (fun v ↦ integratedSchrodingerIntegrand lam h φ v (x, y, t)) =
      fun v ↦ c₀ * (Complex.exp (L v) * (φ : EuclidRn n → ℂ) (v + r • x)) := by
    ext v
    dsimp only [integratedSchrodingerIntegrand, p, c₀, L, r]
    rw [schrodingerRepFun_def, horizRe_hnSplit_symm, horizIm_hnSplit_symm, vert_hnSplit_symm]
    have hadd : Complex.I * ((lam * t - 2 * Real.sign lam * Real.sqrt |lam| * inner ℝ v y -
        2 * lam * inner ℝ x y : ℝ) : ℂ) =
        Complex.I * ((lam * t - 2 * lam * inner ℝ x y : ℝ) : ℂ) +
          L v := by
      simp only [L, smul_apply, ContinuousLinearMap.comp_apply,
        Complex.ofRealCLM_apply, innerSL_apply_apply, real_inner_comm y v, smul_eq_mul]
      push_cast; ring
    rw [hadd, Complex.exp_add]
    ring
  have hcd_exp : ContDiff ℝ (⊤ : ℕ∞) (fun v : EuclidRn n ↦ Complex.exp (L v)) :=
    ((Complex.contDiff_exp : ContDiff ℂ (⊤ : ℕ∞) Complex.exp).restrict_scalars ℝ).comp
      (L.contDiff.of_le (by exact_mod_cast le_top))
  have hcd_shift : ContDiff ℝ (⊤ : ℕ∞) (fun v : EuclidRn n ↦ (φ : EuclidRn n → ℂ) (v + r • x)) :=
    (φ.smooth ⊤).comp (contDiff_id.add contDiff_const)
  have hderiv_mul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hcd_exp hcd_shift u (n := m)
    (by exact_mod_cast le_top)
  have hconst_mul :
      ‖iteratedFDeriv ℝ m (fun v ↦ c₀ * (Complex.exp (L v) * φ (v + r • x))) u‖ ≤
        ‖c₀‖ * ‖iteratedFDeriv ℝ m (fun v ↦ Complex.exp (L v) * φ (v + r • x)) u‖ := by
    have hcd_prod : ContDiffAt ℝ m (fun v ↦ Complex.exp (L v) * φ (v + r • x)) u :=
      ((hcd_exp.mul hcd_shift).of_le (by exact_mod_cast le_top)).contDiffAt
    rw [show (fun v ↦ c₀ * (Complex.exp (L v) * φ (v + r • x))) =
        (fun v ↦ c₀ • (Complex.exp (L v) * φ (v + r • x))) from funext fun _ ↦ rfl,
      iteratedFDeriv_const_smul_apply' hcd_prod, norm_smul]
  have hu_pow : ∀ l : ℕ, ‖u‖ ^ k * ‖iteratedFDeriv ℝ l φ (u + r • x)‖ ≤ Dφ l := fun l ↦ by
    have htri : ‖u‖ ≤ ‖u + r • x‖ + R := by
      calc ‖u‖ = ‖(u + r • x) - r • x‖ := by simp
        _ ≤ ‖u + r • x‖ + ‖r • x‖ := norm_sub_le _ _
        _ ≤ ‖u + r • x‖ + R := by gcongr; exact (hR (x, y, t) hxyz).1
    have hpow := pow_le_pow_left₀ (norm_nonneg u) htri k
    rw [add_pow] at hpow
    calc ‖u‖ ^ k * ‖iteratedFDeriv ℝ l φ (u + r • x)‖
        ≤ (∑ q ∈ Finset.range (k + 1),
            ‖u + r • x‖ ^ q * R ^ (k - q) * (k.choose q : ℝ)) *
            ‖iteratedFDeriv ℝ l φ (u + r • x)‖ := by gcongr
      _ = ∑ q ∈ Finset.range (k + 1), (k.choose q : ℝ) * R ^ (k - q) *
            (‖u + r • x‖ ^ q * ‖iteratedFDeriv ℝ l φ (u + r • x)‖) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ ↦ by ring
      _ ≤ ∑ q ∈ Finset.range (k + 1), (k.choose q : ℝ) * R ^ (k - q) * Cφ q l := by
          gcongr with q _; exact hCφ q l (u + r • x)
  rw [hfn]
  calc ‖u‖ ^ k * ‖iteratedFDeriv ℝ m
        (fun v ↦ c₀ * (Complex.exp (L v) * (φ : EuclidRn n → ℂ) (v + r • x))) u‖
      ≤ ‖u‖ ^ k * (‖c₀‖ * ‖iteratedFDeriv ℝ m
          (fun v ↦ Complex.exp (L v) * (φ : EuclidRn n → ℂ) (v + r • x)) u‖) := by gcongr
    _ ≤ ‖c₀‖ * (‖u‖ ^ k * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j (fun v ↦ Complex.exp (L v)) u‖ *
          ‖iteratedFDeriv ℝ (m - j) (fun v ↦ (φ : EuclidRn n → ℂ) (v + r • x)) u‖) := by
        rw [mul_left_comm]; gcongr
    _ ≤ Mh * ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (R + 1) ^ j * Dφ (m - j) := by
        refine mul_le_mul hc₀_norm ?_ (by positivity) hMh_nn
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [iteratedFDeriv_comp_add_right (m - j) (r • x) u]
        have h1 : ‖iteratedFDeriv ℝ j (fun v ↦ Complex.exp (L v)) u‖ ≤ (R + 1) ^ j :=
          (norm_iteratedFDeriv_exp_comp_clm L hL_re j u).trans
            (pow_le_pow_left₀ (norm_nonneg L) hL_norm j)
        calc ‖u‖ ^ k * ((m.choose j : ℝ) *
              ‖iteratedFDeriv ℝ j (fun v ↦ Complex.exp (L v)) u‖ *
              ‖iteratedFDeriv ℝ (m - j) φ (u + r • x)‖)
            = (m.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun v ↦ Complex.exp (L v)) u‖ *
                (‖u‖ ^ k * ‖iteratedFDeriv ℝ (m - j) φ (u + r • x)‖) := by ring
          _ ≤ (m.choose j : ℝ) * (R + 1) ^ j * Dφ (m - j) := by
              gcongr; exact hu_pow (m - j)

/-- For `h ∈ C_c^\infty(\mathbb{H}_n)` and `φ ∈ 𝓢(ℝ^n, ℂ)`, `Π_λ(h)(φ.toLp 2)` is represented in
`L^2` by a Schwartz function `Φ : 𝓢(EuclidRn n, ℂ)`. -/
theorem integratedSchrodinger_mem_schwartz {n : ℕ} (lam : ℝ) {h : CRHeisenberg n → ℂ}
    (hh : IsSmoothHn n h) (hsupp : HasCompactSupport h) (φ : 𝓢(EuclidRn n, ℂ)) :
    ∃ Φ : 𝓢(EuclidRn n, ℂ),
      integratedSchrodinger n lam h (φ.toLp 2) = Φ.toLp 2 := by
  let K : Set (EuclidRn n × EuclidRn n × ℝ) := hnSplitEquiv n '' tsupport h
  have hK : IsCompact K := hsupp.image (hnSplitEquiv n).continuous
  let G := integratedSchrodingerIntegrand lam h φ
  let F : EuclidRn n → ℂ := fun u ↦ ∫ xyz in K, G u xyz ∂volume
  have hG_unc : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry G) :=
    contDiff_integratedSchrodingerIntegrand lam hh φ
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F :=
    ContDiff.parametric_integral hK Subset.rfl hK.measure_lt_top.ne hG_unc
  have hF_decay : ∀ k m : ℕ, ∃ C : ℝ, ∀ u : EuclidRn n, ‖u‖ ^ k * ‖iteratedFDeriv ℝ m F u‖ ≤ C := by
    intro k m
    let p : EuclidRn n → (EuclidRn n × EuclidRn n × ℝ) →
        FormalMultilinearSeries ℝ (EuclidRn n) ℂ :=
      fun u xyz i ↦ iteratedFDeriv ℝ i (fun v ↦ G v xyz) u
    have h_bdd_all : ∃ B : ℝ, 0 ≤ B ∧ ∀ i ≤ m, ∀ u : EuclidRn n, ∀ xyz ∈ K,
        ‖p u xyz i‖ ≤ B := by
      have hi : ∀ i : ℕ, ∃ Cᵢ : ℝ, 0 ≤ Cᵢ ∧ ∀ u : EuclidRn n, ∀ xyz ∈ K, ‖p u xyz i‖ ≤ Cᵢ :=
        fun i ↦ by
          obtain ⟨Cᵢ, hCᵢ, hb⟩ := exists_bound_norm_pow_iteratedFDeriv_integrand lam hh hsupp φ 0 i
          exact ⟨Cᵢ, hCᵢ, fun u xyz hxyz ↦ by simpa only [pow_zero, one_mul] using hb u xyz hxyz⟩
      choose Cᵢ hCᵢ_nn hCᵢ using hi
      refine ⟨∑ i ∈ Finset.range (m + 1), Cᵢ i, Finset.sum_nonneg fun _ _ ↦ hCᵢ_nn _,
        fun i him u xyz hxyz ↦ ?_⟩
      exact (hCᵢ i u xyz hxyz).trans (Finset.single_le_sum (fun j _ ↦ hCᵢ_nn j)
        (Finset.mem_range_succ_iff.mpr him))
    obtain ⟨B, hB_nn, hB⟩ := h_bdd_all
    let H := EuclidRn n
    let P := EuclidRn n × EuclidRn n × ℝ
    let A (xyz : P) : H →ᴬ[ℝ] H × P :=
      { toFun := fun v ↦ (v, xyz)
        linear := (ContinuousLinearMap.inl ℝ H P).toLinearMap
        map_vadd' := fun v₁ v₂ ↦ by ext <;> simp [vadd_eq_add]
        cont := continuous_id.prodMk continuous_const }
    have hA_lin (xyz : P) : (A xyz).contLinear = ContinuousLinearMap.inl ℝ H P := rfl
    have hG_taylor : HasFTaylorSeriesUpToOn (⊤ : ℕ∞) (Function.uncurry G)
        (ftaylorSeries ℝ (Function.uncurry G)) Set.univ :=
      (contDiff_iff_ftaylorSeries.mp hG_unc).hasFTaylorSeriesUpToOn Set.univ
    have hp_eq (u : H) (xyz : P) (i : ℕ) :
        p u xyz i = (ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : Fin i ↦ ContinuousLinearMap.inl ℝ H P))
          (iteratedFDeriv ℝ i (Function.uncurry G) (u, xyz)) := by
      have hc := hasFTaylorSeriesUpToOn_univ_iff.mp (hG_taylor.comp_continuousAffineMap (A xyz))
      have heq1 := (hc.eq_iteratedFDeriv (m := i) (by simp) u).symm
      have heq2 := ((contDiff_iff_ftaylorSeries.mp hG_unc).eq_iteratedFDeriv (m := i) (by simp)
        (u, xyz)).symm
      refine heq1.trans ?_
      have hAu : A xyz u = (u, xyz) := rfl
      rw [hA_lin, hAu, ← heq2]
      rfl
    have hF_meas : ∀ u ∈ (Set.univ : Set H), ∀ i : ℕ, (i : ℕ∞ω) ≤ (m : ℕ∞ω) →
        AEStronglyMeasurable (fun xyz : P ↦ p u xyz i) (volume.restrict K) := by
      intro u _ i _
      have hcont : Continuous (fun xyz : P ↦ p u xyz i) := by
        simp_rw [hp_eq u _ i]
        exact (ContinuousMultilinearMap.compContinuousLinearMapL
          (fun _ : Fin i ↦ ContinuousLinearMap.inl ℝ H P)).continuous.comp
          ((hG_unc.continuous_iteratedFDeriv (m := i) (by simp)).comp
            (continuous_const.prodMk continuous_id))
      exact hcont.aestronglyMeasurable
    have h_diff : ∀ᵐ (xyz : P) ∂(volume.restrict K),
        HasFTaylorSeriesUpToOn (m : ℕ∞ω) (fun v ↦ G v xyz) (fun v ↦ p v xyz) Set.univ := by
      refine ae_of_all _ fun xyz ↦ ?_
      have hG_v : ContDiff ℝ (⊤ : ℕ∞) (fun v : H ↦ G v xyz) :=
        hG_unc.comp (contDiff_id.prodMk contDiff_const)
      have ht : HasFTaylorSeriesUpToOn (m : ℕ∞ω) (fun v ↦ G v xyz)
          (ftaylorSeries ℝ (fun v ↦ G v xyz)) Set.univ :=
        ((contDiff_iff_ftaylorSeries.mp hG_v).hasFTaylorSeriesUpToOn Set.univ).of_le
          (WithTop.coe_le_coe.mpr (le_top : (m : ℕ∞) ≤ ⊤))
      have hp_ft : (fun v ↦ p v xyz) = ftaylorSeries ℝ (fun v ↦ G v xyz) := by
        funext v i
        exact ((contDiff_iff_ftaylorSeries.mp hG_v).eq_iteratedFDeriv (m := i) (by simp) v).symm
      rw [hp_ft]
      exact ht
    have htaylor_int := hasFTaylorSeriesUpToOn_integral_of_le_bound (μ := volume.restrict K)
      (F := G) (p := p) (bound := fun _ _ ↦ B) isOpen_univ hF_meas
      (ae_restrict_of_forall_mem hK.measurableSet fun xyz hxyz u _ i hi ↦
        hB i (by exact_mod_cast hi) u xyz hxyz)
      (fun _ _ ↦ integrableOn_const hK.measure_lt_top.ne) h_diff
    have hiter_eq : ∀ u : H,
        iteratedFDeriv ℝ m F u = ∫ xyz in K, iteratedFDeriv ℝ m (fun v ↦ G v xyz) u := by
      intro u
      exact ((hasFTaylorSeriesUpToOn_univ_iff.mp htaylor_int).eq_iteratedFDeriv
        (m := m) (le_refl _) u).symm
    obtain ⟨C, hC_nn, hC⟩ := exists_bound_norm_pow_iteratedFDeriv_integrand lam hh hsupp φ k m
    refine ⟨C * volume.real K, fun u ↦ ?_⟩
    rw [hiter_eq u]
    have hle : ‖u‖ ^ k * ‖∫ xyz in K, iteratedFDeriv ℝ m (fun v ↦ G v xyz) u‖ ≤
        ∫ _ in K, C := by
      have hconst_mul : ‖u‖ ^ k * ‖∫ xyz in K, iteratedFDeriv ℝ m (fun v ↦ G v xyz) u‖ ≤
          ‖u‖ ^ k * ∫ xyz in K, ‖iteratedFDeriv ℝ m (fun v ↦ G v xyz) u‖ := by
        gcongr; exact norm_integral_le_integral_norm _
      have hint_norm : IntegrableOn (fun xyz ↦ ‖iteratedFDeriv ℝ m (fun v ↦ G v xyz) u‖)
          K volume := by
        have hcont : Continuous (fun xyz : P ↦ ‖p u xyz m‖) := by
          simp_rw [hp_eq u _ m]
          exact ((ContinuousMultilinearMap.compContinuousLinearMapL
            (fun _ : Fin m ↦ ContinuousLinearMap.inl ℝ H P)).continuous.comp
            ((hG_unc.continuous_iteratedFDeriv (m := m) (by simp)).comp
              (continuous_const.prodMk continuous_id))).norm
        exact hcont.continuousOn.integrableOn_compact hK
      calc ‖u‖ ^ k * ‖∫ xyz in K, iteratedFDeriv ℝ m (fun v ↦ G v xyz) u‖
          ≤ ‖u‖ ^ k * ∫ xyz in K, ‖iteratedFDeriv ℝ m (fun v ↦ G v xyz) u‖ := hconst_mul
        _ = ∫ xyz in K, ‖u‖ ^ k * ‖iteratedFDeriv ℝ m (fun v ↦ G v xyz) u‖ :=
            (integral_const_mul _ _).symm
        _ ≤ ∫ _ in K, C := by
            refine setIntegral_mono_on (hint_norm.const_mul _)
              (integrableOn_const hK.measure_lt_top.ne) hK.measurableSet fun xyz hxyz ↦
              hC u xyz hxyz
    refine hle.trans_eq ?_
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  let Φ : 𝓢(EuclidRn n, ℂ) := ⟨F, hF_cd, hF_decay⟩
  refine ⟨Φ, ext_inner_left ℂ fun v ↦ ?_⟩
  rw [inner_integratedSchrodinger_toLp lam hh hsupp φ v, L2.inner_def]
  have hR_eq : (∫ w : EuclidRn n, ⟪(v : EuclidRn n → ℂ) w, (Φ.toLp 2 : EuclidRn n → ℂ) w⟫_ℂ) =
      ∫ w : EuclidRn n, starRingEnd ℂ ((v : EuclidRn n → ℂ) w) * Φ w := by
    refine integral_congr_ae ?_
    filter_upwards [Φ.coeFn_toLp 2 (volume : Measure (EuclidRn n))] with w hw
    rw [RCLike.inner_apply, hw, mul_comm]
  rw [hR_eq]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  congr 1
  rw [integral_hnSplit]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun xyz hxyz ↦ ?_).symm
  have h0 : h ((hnSplitEquiv n).symm xyz) = 0 := by
    by_contra hne
    exact hxyz ⟨(hnSplitEquiv n).symm xyz, subset_tsupport h hne,
      (hnSplitEquiv n).apply_symm_apply xyz⟩
  rw [h0, zero_mul]

/-- Right-inverse factorization for `integratedSchrodinger`:
if `R` satisfies `⟪π_λ(P^*) ψ, R v⟫ = ⟪ψ, v⟩` for all `v` and Schwartz `ψ`, then
`Π_λ(P^\tau g) ∘ R = Π_λ(g)` on `SchrodingerHilbert n` for every `g ∈ C_c^\infty(\mathbb{H}_n)`. -/
theorem integratedSchrodinger_transposePDO_comp_rightInverse {n : ℕ} (lam : ℝ)
    (P : LeftInvariantPDO n) (R : SchrodingerHilbert n →L[ℂ] SchrodingerHilbert n)
    (hR : ∀ (v : SchrodingerHilbert n) (ψ : 𝓢(EuclidRn n, ℂ)),
      ⟪(schrodingerSchwartzOp n lam (formalAdjointPDO P) ψ).toLp 2, R v⟫_ℂ = ⟪ψ.toLp 2, v⟫_ℂ)
    {g : CRHeisenberg n → ℂ} (hg : IsSmoothHn n g) (hgsupp : HasCompactSupport g) :
    (integratedSchrodinger n lam ((transposePDO P).apply g)).comp R =
      integratedSchrodinger n lam g := by
  ext1 v
  refine hermitePiBasis_ext_inner_left fun a ↦ ?_
  let φ : 𝓢(EuclidRn n, ℂ) := hermitePiSchwartz n a
  have hφ : hermitePiBasis n a = φ.toLp 2 := hermitePiBasis_eq_toLp n a
  obtain ⟨Φ, hΦ⟩ := integratedSchrodinger_mem_schwartz lam
    (isSmoothHn_starFlipHn hg) (hasCompactSupport_starFlipHn hgsupp) φ
  have hPg_int : Integrable ((transposePDO P).apply g)
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
    integrable_of_isSmoothHn_hasCompactSupport (LeftInvariantPDO.isSmoothHn_apply _ hg)
      (hasCompactSupport_apply_pdo _ hg hgsupp)
  have hg_int : Integrable g (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
    integrable_of_isSmoothHn_hasCompactSupport hg hgsupp
  have hadj_P : ContinuousLinearMap.adjoint
      (integratedSchrodinger n lam ((transposePDO P).apply g)) (φ.toLp 2) =
      (schrodingerSchwartzOp n lam (formalAdjointPDO P) Φ).toLp 2 := by
    refine hermitePiBasis_ext_inner_left fun b ↦ ?_
    let η : 𝓢(EuclidRn n, ℂ) := hermitePiSchwartz n b
    rw [hermitePiBasis_eq_toLp n b, ContinuousLinearMap.adjoint_inner_left,
      integratedSchrodinger_transposePDO_apply lam P hg hgsupp η,
      ← ContinuousLinearMap.adjoint_inner_left, adjoint_integratedSchrodinger lam hg_int,
      hΦ, ← inner_conj_symm (Φ.toLp 2 (volume : Measure (EuclidRn n)))
        ((schrodingerSchwartzOp n lam P η).toLp 2 volume),
      inner_schrodingerSchwartzOp_toLp n lam P η Φ, inner_conj_symm]
  rw [ContinuousLinearMap.comp_apply, hφ,
    ← ContinuousLinearMap.adjoint_inner_right
      (integratedSchrodinger n lam ((transposePDO P).apply g)) (R v) (φ.toLp 2 volume),
    hadj_P, ← inner_conj_symm (R v) ((schrodingerSchwartzOp n lam (formalAdjointPDO P) Φ).toLp 2
      volume),
    hR v Φ, inner_conj_symm,
    ← ContinuousLinearMap.adjoint_inner_right (integratedSchrodinger n lam g) v (φ.toLp 2 volume),
    adjoint_integratedSchrodinger lam hg_int, hΦ]

end SchwartzMapping

/-! ### 3. Vertical Antiderivatives, Locality, and Smooth Cutoffs -/

section VerticalAntiderivative

private lemma apply_pdoT_flipHn {n : ℕ} {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) :
    (pdoT n).apply (flipHn f) = -flipHn ((pdoT n).apply f) := by
  ext p
  rw [apply_pdoT (isSmoothHn_flipHn hf), Pi.neg_apply, flipHn_apply, apply_pdoT hf,
    vertTC_def, vertTC_def]
  have hfun : (fun s : ℝ ↦ flipHn f (p * CRHeisenberg.vertBasis s)) =
      fun s : ℝ ↦ f (p⁻¹ * CRHeisenberg.vertBasis (-s)) := by
    ext s
    rw [flipHn_apply]
    congr 1
    ext k <;> simp [CRHeisenberg.mul_vertBasis, CRHeisenberg.inv_vert]
    ring
  have hd : DifferentiableAt ℝ (fun s : ℝ ↦ f (p⁻¹ * CRHeisenberg.vertBasis s)) 0 := by
    have hcomp : (fun s : ℝ ↦ f (p⁻¹ * CRHeisenberg.vertBasis s)) =
        coordPull f ∘ fun s : ℝ ↦ CRHeisenberg.euclidCoords n p⁻¹ + s • etVec n := by
      ext s
      rw [Function.comp_apply, ← coordPull_euclidCoords f (p⁻¹ * CRHeisenberg.vertBasis s)]
      congr 2
      ext i
      rw [CRHeisenberg.euclidCoords_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        CRHeisenberg.euclidCoords_apply]
      generalize h : (CRHeisenberg.coordIdxEquiv n).symm i = idx
      have hi := (Equiv.symm_apply_eq _).mp h
      subst hi
      rcases idx with (j | j) | ⟨⟩
      · change CRHeisenberg.coords n _ (xIdx j) =
          CRHeisenberg.coords n _ (xIdx j) + s * etVec n (xIdx j)
        rw [etVec_xIdx, mul_zero, add_zero]
        change CRHeisenberg.coords n _ (CRHeisenberg.coordIdxEquiv n (Sum.inl (Sum.inl j))) =
          CRHeisenberg.coords n _ (CRHeisenberg.coordIdxEquiv n (Sum.inl (Sum.inl j)))
        rw [CRHeisenberg.coords_re, CRHeisenberg.coords_re, CRHeisenberg.mul_vertBasis]
      · change CRHeisenberg.coords n _ (yIdx j) =
          CRHeisenberg.coords n _ (yIdx j) + s * etVec n (yIdx j)
        rw [etVec_yIdx, mul_zero, add_zero]
        change CRHeisenberg.coords n _ (CRHeisenberg.coordIdxEquiv n (Sum.inl (Sum.inr j))) =
          CRHeisenberg.coords n _ (CRHeisenberg.coordIdxEquiv n (Sum.inl (Sum.inr j)))
        rw [CRHeisenberg.coords_im, CRHeisenberg.coords_im, CRHeisenberg.mul_vertBasis]
      · change CRHeisenberg.coords n _ (tIdx n) =
          CRHeisenberg.coords n _ (tIdx n) + s * etVec n (tIdx n)
        rw [etVec_tIdx, mul_one]
        change CRHeisenberg.coords n _ (CRHeisenberg.coordIdxEquiv n (Sum.inr ())) =
          CRHeisenberg.coords n _ (CRHeisenberg.coordIdxEquiv n (Sum.inr ())) + s
        rw [CRHeisenberg.coords_vert, CRHeisenberg.coords_vert, CRHeisenberg.mul_vertBasis]
    rw [hcomp]
    exact (hf.differentiable (by simp) _).comp 0 (((differentiableAt_id).smul_const _).const_add _)
  have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) 0 := hasDerivAt_neg (0 : ℝ)
  have h0 : HasDerivAt (fun s : ℝ ↦ f (p⁻¹ * CRHeisenberg.vertBasis s))
      (deriv (fun s : ℝ ↦ f (p⁻¹ * CRHeisenberg.vertBasis s)) 0) (-(0 : ℝ)) := by
    simpa using hd.hasDerivAt
  rw [hfun]
  simpa [Function.comp_def] using (h0.scomp (0 : ℝ) hneg).deriv

/-- Intertwining between group inversion `flipHn` and powers of `pdoT n`. -/
theorem flipHn_apply_pdoT_pow {n : ℕ} (k : ℕ) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) :
    flipHn (((pdoT n) ^ k).apply f) = ((-pdoT n) ^ k).apply (flipHn f) := by
  induction k generalizing f with
  | zero =>
    rw [pow_zero, pow_zero, LeftInvariantPDO.apply_one hf,
      LeftInvariantPDO.apply_one (isSmoothHn_flipHn hf)]
  | succ k ih =>
    rw [pow_succ, pow_succ, LeftInvariantPDO.apply_mul _ _ hf,
      LeftInvariantPDO.apply_mul _ _ (isSmoothHn_flipHn hf)]
    have hf_sm : IsSmoothHn n ((pdoT n).apply f) := LeftInvariantPDO.isSmoothHn_apply _ hf
    rw [ih hf_sm, LeftInvariantPDO.apply_neg (pdoT n) (isSmoothHn_flipHn hf),
      apply_pdoT_flipHn hf, neg_neg]

private def vertAntiStep {n : ℕ} (f : CRHeisenberg n → ℂ) (p : CRHeisenberg n) : ℂ :=
  (p.vert : ℂ) * ∫ u in (0 : ℝ)..1,
    f ((hnSplitEquiv n).symm (horizRe p, horizIm p, p.vert * u))

private lemma isSmoothHn_vertAntiStep {n : ℕ} {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) :
    IsSmoothHn n (vertAntiStep f) := by
  rw [isSmoothHn_iff_hnSplit]
  have hf_sp : ContDiff ℝ (⊤ : ℕ∞) (f ∘ (hnSplitEquiv n).symm) :=
    (isSmoothHn_iff_hnSplit f).mp hf
  let F : (EuclidRn n × EuclidRn n × ℝ) → ℝ → ℂ := fun xyz u ↦
    (f ∘ (hnSplitEquiv n).symm) (xyz.1, xyz.2.1, xyz.2.2 * u)
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) :=
    hf_sp.comp (contDiff_fst.fst.prodMk
      (contDiff_fst.snd.fst.prodMk (contDiff_fst.snd.snd.mul contDiff_snd)))
  have hI_cd : ContDiff ℝ (⊤ : ℕ∞) (fun xyz : EuclidRn n × EuclidRn n × ℝ ↦
      ∫ u in (0 : ℝ)..1, F xyz u) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    exact ContDiff.parametric_integral isCompact_Icc Set.Ioc_subset_Icc_self
      (by simp) hF_cd
  have hcomp : vertAntiStep f ∘ (hnSplitEquiv n).symm =
      fun xyz : EuclidRn n × EuclidRn n × ℝ ↦
        (xyz.2.2 : ℂ) * ∫ u in (0 : ℝ)..1, F xyz u := by
    ext ⟨x, y, t⟩
    dsimp only [Function.comp_apply, vertAntiStep, F]
    rw [horizRe_hnSplit_symm, horizIm_hnSplit_symm, vert_hnSplit_symm]
  rw [hcomp]
  exact ((Complex.ofRealCLM.contDiff.of_le (by exact_mod_cast le_top)).comp
    contDiff_snd.snd).mul hI_cd

private lemma apply_pdoT_vertAntiStep {n : ℕ} {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) :
    (pdoT n).apply (vertAntiStep f) = f := by
  ext p
  rw [apply_pdoT (isSmoothHn_vertAntiStep hf), vertTC_def]
  let g : ℝ → ℂ := fun r ↦ f ((hnSplitEquiv n).symm (horizRe p, horizIm p, r))
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    ((isSmoothHn_iff_hnSplit f).mp hf).comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hg_cont : Continuous g := hg_cd.continuous
  have hmul_int : ∀ t : ℝ,
      (t : ℂ) * (∫ u in (0 : ℝ)..1, g (t * u)) = ∫ r in (0 : ℝ)..t, g r := fun t ↦ by
    by_cases ht : t = 0
    · subst ht; simp
    · rw [intervalIntegral.integral_comp_mul_left g ht, mul_zero, mul_one,
        ← Complex.real_smul, smul_smul, mul_inv_cancel₀ ht, one_smul]
  have hfun : (fun s : ℝ ↦ vertAntiStep f (p * CRHeisenberg.vertBasis s)) =
      fun s : ℝ ↦ ∫ r in (0 : ℝ)..(p.vert + s), g r := by
    ext s
    have hhr : horizRe (p * CRHeisenberg.vertBasis s) = horizRe p := by
      ext j; simp [CRHeisenberg.mul_vertBasis]
    have hhi : horizIm (p * CRHeisenberg.vertBasis s) = horizIm p := by
      ext j; simp [CRHeisenberg.mul_vertBasis]
    have hv : (p * CRHeisenberg.vertBasis s).vert = p.vert + s := by
      simp [CRHeisenberg.mul_vertBasis]
    dsimp only [vertAntiStep, g]
    rw [hhr, hhi, hv]
    exact hmul_int (p.vert + s)
  have hderiv_r :
      HasDerivAt (fun t : ℝ ↦ ∫ r in (0 : ℝ)..t, g r) (g (p.vert + 0)) (p.vert + 0) := by
    rw [add_zero]
    exact intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 p.vert)
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  have hderiv_s : HasDerivAt (fun s : ℝ ↦ ∫ r in (0 : ℝ)..(p.vert + s), g r)
      (g (p.vert + 0)) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ p.vert + s) 1 0 := (hasDerivAt_id 0).const_add p.vert
    exact (hderiv_r.scomp 0 hlin).congr_deriv (by simp)
  rw [hfun, hderiv_s.deriv]
  dsimp only [g]
  rw [add_zero, show (horizRe p, horizIm p, p.vert) = hnSplitEquiv n p from
    (hnSplitEquiv_apply p).symm, (hnSplitEquiv n).symm_apply_apply p]

private def vertAntiAux (n : ℕ) : ℕ → (CRHeisenberg n → ℂ) → (CRHeisenberg n → ℂ)
  | 0, f => f
  | k + 1, f => vertAntiStep (vertAntiAux n k f)

private lemma isSmoothHn_vertAntiAux {n : ℕ} (k : ℕ) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) : IsSmoothHn n (vertAntiAux n k f) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact isSmoothHn_vertAntiStep ih

private lemma apply_pdoT_pow_vertAntiAux {n : ℕ} (k : ℕ) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) : ((pdoT n) ^ k).apply (vertAntiAux n k f) = f := by
  induction k with
  | zero => simp [vertAntiAux, LeftInvariantPDO.apply_one hf]
  | succ k ih =>
    rw [pow_succ, LeftInvariantPDO.apply_mul _ _ (isSmoothHn_vertAntiAux (k + 1) hf),
      vertAntiAux, apply_pdoT_vertAntiStep (isSmoothHn_vertAntiAux k hf), ih]

private lemma apply_eqOn_of_eqOn_open {n : ℕ} (P : LeftInvariantPDO n)
    {U : Opens (CRHeisenberg n)} {f g : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hg : IsSmoothHn n g)
    (heq : Set.EqOn f g (U : Set (CRHeisenberg n))) :
    Set.EqOn (P.apply f) (P.apply g) (U : Set (CRHeisenberg n)) := by
  induction P using Quotient.inductionOn with
  | h e =>
    change Set.EqOn ((toPDO e).apply f) ((toPDO e).apply g) (U : Set (CRHeisenberg n))
    rw [LeftInvariantPDO.apply_toPDO e hf, LeftInvariantPDO.apply_toPDO e hg]
    induction e generalizing f g with
    | zero => intro p _; simp
    | const c => intro p hp; simp [heq hp]
    | genX j =>
      intro p hp
      simp only [PDOExpr.eval_genX, leftXC_def]
      have hcont : Continuous (fun s : ℝ ↦ p * CRHeisenberg.horizBasisRe j s) :=
        continuous_const.mul ((CRHeisenberg.homeomorphProd n).symm.continuous.comp
          ((continuous_id.smul continuous_const).prodMk continuous_const))
      have hev : (fun s : ℝ ↦ f (p * CRHeisenberg.horizBasisRe j s)) =ᶠ[𝓝 0]
          fun s : ℝ ↦ g (p * CRHeisenberg.horizBasisRe j s) := by
        filter_upwards [hcont.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds (by simpa))]
          with s hs
        exact heq hs
      exact hev.deriv_eq
    | genY j =>
      intro p hp
      simp only [PDOExpr.eval_genY, leftYC_def]
      have hcont : Continuous (fun s : ℝ ↦ p * CRHeisenberg.horizBasisIm j s) :=
        continuous_const.mul ((CRHeisenberg.homeomorphProd n).symm.continuous.comp
          ((continuous_id.smul continuous_const).prodMk continuous_const))
      have hev : (fun s : ℝ ↦ f (p * CRHeisenberg.horizBasisIm j s)) =ᶠ[𝓝 0]
          fun s : ℝ ↦ g (p * CRHeisenberg.horizBasisIm j s) := by
        filter_upwards [hcont.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds (by simpa))]
          with s hs
        exact heq hs
      exact hev.deriv_eq
    | genT =>
      intro p hp
      simp only [PDOExpr.eval_genT, vertTC_def]
      have hcont : Continuous (fun s : ℝ ↦ p * CRHeisenberg.vertBasis s) :=
        continuous_const.mul ((CRHeisenberg.homeomorphProd n).symm.continuous.comp
          (continuous_const.prodMk continuous_id))
      have hev : (fun s : ℝ ↦ f (p * CRHeisenberg.vertBasis s)) =ᶠ[𝓝 0]
          fun s : ℝ ↦ g (p * CRHeisenberg.vertBasis s) := by
        filter_upwards [hcont.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds (by simpa))]
          with s hs
        exact heq hs
      exact hev.deriv_eq
    | add a b iha ihb =>
      intro p hp; simp only [PDOExpr.eval_add, Pi.add_apply, iha hf hg heq hp, ihb hf hg heq hp]
    | smul c a iha =>
      intro p hp; simp only [PDOExpr.eval_smul, iha hf hg heq hp]
    | mul a b iha ihb =>
      exact iha (b.isSmoothHn_eval hf) (b.isSmoothHn_eval hg) (ihb hf hg heq)

/-- Given any smooth function `f` on `CRHeisenberg n`, `g₀ : CRHeisenberg n`, and `N : ℕ`,
there exist an open neighborhood `U` of `g₀` and `g_cut, f_cut ∈ C_c^\infty(\mathbb{H}_n)`
satisfying `f_cut = T^N g_cut` globally and `f_cut = f` on `U`. -/
theorem exists_cutoff_vertDeriv_eqOn {n : ℕ} (N : ℕ) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (g₀ : CRHeisenberg n) :
    ∃ (U : Opens (CRHeisenberg n)) (g_cut f_cut : CRHeisenberg n → ℂ),
      g₀ ∈ U ∧ IsSmoothHn n g_cut ∧ HasCompactSupport g_cut ∧
      IsSmoothHn n f_cut ∧ HasCompactSupport f_cut ∧
      f_cut = ((pdoT n) ^ N).apply g_cut ∧
      Set.EqOn f_cut f (U : Set (CRHeisenberg n)) := by
  let w₀ := CRHeisenberg.euclidCoords n g₀
  let ν : ContDiffBump w₀ := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let U : Opens (CRHeisenberg n) :=
    ⟨(CRHeisenberg.euclidCoords n) ⁻¹' Metric.ball w₀ 1,
      Metric.isOpen_ball.preimage (CRHeisenberg.euclidCoords n).continuous⟩
  have hg₀U : g₀ ∈ U := by
    change CRHeisenberg.euclidCoords n g₀ ∈ Metric.ball w₀ 1
    simp [w₀]
  let FN : CRHeisenberg n → ℂ := vertAntiAux n N f
  have hFN_sm : IsSmoothHn n FN := isSmoothHn_vertAntiAux N hf
  let g_cut : CRHeisenberg n → ℂ := fun p ↦ (ν (CRHeisenberg.euclidCoords n p) : ℂ) * FN p
  have hg_cut_sm : IsSmoothHn n g_cut := by
    rw [isSmoothHn_iff]
    have hcomp : g_cut ∘ (CRHeisenberg.euclidCoords n).symm =
        fun w ↦ (ν w : ℂ) * coordPull FN w := by
      ext w
      dsimp only [Function.comp_apply, g_cut]
      rw [(CRHeisenberg.euclidCoords n).apply_symm_apply w, coordPull_apply]
    rw [hcomp]
    exact ((Complex.ofRealCLM.contDiff.of_le (by exact_mod_cast le_top)).comp
      (ν.contDiff (n := (⊤ : ℕ∞)))).mul hFN_sm
  have hg_cut_supp : HasCompactSupport g_cut := by
    refine HasCompactSupport.intro
      (ν.hasCompactSupport.isCompact.image (CRHeisenberg.euclidCoords n).symm.continuous)
      fun p hp ↦ ?_
    have hnot : CRHeisenberg.euclidCoords n p ∉ tsupport (ν : _ → ℝ) := fun hmem ↦
      hp ⟨CRHeisenberg.euclidCoords n p, hmem, (CRHeisenberg.euclidCoords n).symm_apply_apply p⟩
    simp [g_cut, image_eq_zero_of_notMem_tsupport hnot]
  let f_cut : CRHeisenberg n → ℂ := ((pdoT n) ^ N).apply g_cut
  have hf_cut_sm : IsSmoothHn n f_cut := LeftInvariantPDO.isSmoothHn_apply _ hg_cut_sm
  have hf_cut_supp : HasCompactSupport f_cut :=
    hasCompactSupport_apply_pdo _ hg_cut_sm hg_cut_supp
  have heq_g : Set.EqOn g_cut FN (U : Set (CRHeisenberg n)) := fun p hp ↦ by
    have h1 : ν (CRHeisenberg.euclidCoords n p) = 1 :=
      ν.one_of_mem_closedBall (Metric.ball_subset_closedBall hp)
    simp [g_cut, h1]
  have heq_f : Set.EqOn f_cut f (U : Set (CRHeisenberg n)) := by
    have h1 := apply_eqOn_of_eqOn_open ((pdoT n) ^ N) hg_cut_sm hFN_sm heq_g
    rwa [apply_pdoT_pow_vertAntiAux N hf] at h1
  exact ⟨U, g_cut, f_cut, hg₀U, hg_cut_sm, hg_cut_supp, hf_cut_sm, hf_cut_supp, rfl, heq_f⟩

end VerticalAntiderivative

end Papers.arxiv_2512_11806

end
