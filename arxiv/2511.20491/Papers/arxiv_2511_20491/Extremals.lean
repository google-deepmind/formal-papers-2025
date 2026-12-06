module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. Sachkov, "Family of Riemannian problems
   on the Heisenberg group", arXiv:2511.20491, https://arxiv.org/abs/2511.20491. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SubRiemannian.NormalExtremal
public import Papers.arxiv_2511_20491.ExponentialMap

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Pontryagin Normal Hamiltonian Extremals and Absence of Abnormal Extremals

Formalization of the Pontryagin Hamiltonian system from Section 3 of Yu. Sachkov,
*"Family of Riemannian problems on the Heisenberg group"* (`arXiv:2511.20491v1`):

- Left-invariant orthonormal frame `heisenbergFrame ε = (X₁, X₂, ε X₃)` spanning `T_q M` and
  absence of nontrivial abnormal extremals (`eq_zero_of_forall_mem_frameDistribution`).
- Pontryagin normal extremal ODE characterization
  `isNormalSubRiemannianExtremalOn_heisenbergFrame_iff` via
  `TauCeti.IsNormalSubRiemannianExtremalOn`, conservation of `H = 1/2`, explicit adjoint covector
  `adjointCovector`, and global uniqueness `exists_eq_expEps_of_isNormalSubRiemannianExtremalOn`.

## Main declarations

- `Papers.«arxiv-2511.20491».heisenbergFrame`,
  `Papers.«arxiv-2511.20491».frameDistribution_heisenbergFrame_eq_top`,
  `Papers.«arxiv-2511.20491».eq_zero_of_forall_mem_frameDistribution`: full-rank distribution and
  absence of abnormal extremals.
- `Papers.«arxiv-2511.20491».subRiemannianHamiltonian_heisenbergFrame`,
  `Papers.«arxiv-2511.20491».isNormalSubRiemannianExtremalOn_heisenbergFrame_iff`,
  `Papers.«arxiv-2511.20491».adjointCovector`,
  `Papers.«arxiv-2511.20491».subRiemannianHamiltonian_expEps`,
  `Papers.«arxiv-2511.20491».isNormalSubRiemannianExtremalOn_expEps`,
  `Papers.«arxiv-2511.20491».exists_eq_expEps_of_isNormalSubRiemannianExtremalOn`: normal
  Hamiltonian ODEs and exact characterization by `expEps`.

## Source correspondence

- `riem_heis.tex`, Section 3 (eqs. (5)–(8)).
-/

public section

open Filter Function Set
open scoped ContDiff Topology

noncomputable section

namespace Papers.arxiv_2511_20491

/-! ### 3. Pontryagin Normal Hamiltonian Extremals and Absence of Abnormal Extremals -/

section PontryaginNormalExtremals

/-- Orthonormal frame `(X₁, X₂, ε X₃)` on `ℝ³` associated with problem `P_ε`. -/
@[expose, nolint defsWithUnderscore] def heisenbergFrame (ε : ℝ) :
    Fin 3 → (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ)
  | 0 => frameX₁
  | 1 => frameX₂
  | 2 => fun q ↦ ε • frameX₃ q

@[simp] theorem heisenbergFrame_zero (ε : ℝ) (q : ℝ × ℝ × ℝ) :
    heisenbergFrame ε 0 q = frameX₁ q := rfl

@[simp] theorem heisenbergFrame_one (ε : ℝ) (q : ℝ × ℝ × ℝ) :
    heisenbergFrame ε 1 q = frameX₂ q := rfl

@[simp] theorem heisenbergFrame_two (ε : ℝ) (q : ℝ × ℝ × ℝ) :
    heisenbergFrame ε 2 q = ε • frameX₃ q := rfl

/-- For `ε ≠ 0`, the horizontal distribution of `heisenbergFrame ε` spans all of `ℝ³`. -/
theorem frameDistribution_heisenbergFrame_eq_top {ε : ℝ} (hε : ε ≠ 0) (q : ℝ × ℝ × ℝ) :
    TauCeti.frameDistribution (heisenbergFrame ε) q = ⊤ := by
  rw [TauCeti.frameDistribution_def, eq_top_iff]
  rintro ⟨v₁, v₂, v₃⟩ -
  have hdecomp : (v₁, v₂, v₃) = v₁ • heisenbergFrame ε 0 q + v₂ • heisenbergFrame ε 1 q +
      (contactOneForm q (v₁, v₂, v₃) / ε) • heisenbergFrame ε 2 q := by
    simp only [heisenbergFrame_zero, heisenbergFrame_one, heisenbergFrame_two, smul_smul,
      div_mul_cancel₀ _ hε]
    exact eq_frame_expansion q (v₁, v₂, v₃)
  rw [hdecomp]
  exact Submodule.add_mem _
    (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))

/-- **Absence of abnormal extremals in `P_ε`** (Section 3): since the frame `{X₁, X₂, ε X₃}` spans
`T_q M`, every covector annihilating `frameDistribution (heisenbergFrame ε) q` is zero. -/
theorem eq_zero_of_forall_mem_frameDistribution {ε : ℝ} (hε : ε ≠ 0) {q : ℝ × ℝ × ℝ}
    {p : (ℝ × ℝ × ℝ) →L[ℝ] ℝ}
    (hp : ∀ w ∈ TauCeti.frameDistribution (heisenbergFrame ε) q, p w = 0) :
    p = 0 :=
  ContinuousLinearMap.ext fun w ↦
    hp w ((frameDistribution_heisenbergFrame_eq_top hε q).symm ▸ Submodule.mem_top)

/-- Kinetic Hamiltonian `H(q, p) = (1 / 2) * (h₁² + h₂² + ε² h₃²)` of `P_ε`. -/
theorem subRiemannianHamiltonian_heisenbergFrame (ε : ℝ) (q : ℝ × ℝ × ℝ)
    (p : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) :
    TauCeti.subRiemannianHamiltonian (heisenbergFrame ε) q p =
      (1 / 2 : ℝ) * (p (frameX₁ q) ^ 2 + p (frameX₂ q) ^ 2 + ε ^ 2 * p (frameX₃ q) ^ 2) := by
  simp only [TauCeti.subRiemannianHamiltonian_apply, Fin.sum_univ_three, heisenbergFrame_zero,
    heisenbergFrame_one, heisenbergFrame_two, map_smul, smul_eq_mul, mul_pow]

private lemma fderiv_frameX₁_apply (q w : ℝ × ℝ × ℝ) :
    fderiv ℝ frameX₁ q w = (0, 0, -w.2.1 / 2) := by
  have hd : DifferentiableAt ℝ frameX₁ q := differentiable_frameX₁ q
  have hd' : DifferentiableAt ℝ frameX₁ (q + (0 : ℝ) • w) := by simpa using hd
  have hline : HasDerivAt (fun t : ℝ ↦ q + t • w) w 0 := by
    simpa [zero_smul, add_zero] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
  have hc := hd'.hasFDerivAt.comp_hasDerivAt 0 hline
  have h3 : HasDerivAt (fun t : ℝ ↦ -(q.2.1 + t * w.2.1) / 2) (-w.2.1 / 2) 0 := by
    have hy : HasDerivAt (fun t : ℝ ↦ q.2.1 + t * w.2.1) w.2.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.2.1).const_add q.2.1
    convert hy.neg.div_const 2 using 1
  have hprod : HasDerivAt (fun t : ℝ ↦ frameX₁ (q + t • w)) (0, 0, -w.2.1 / 2) 0 :=
    (hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk h3)
  simpa using hc.unique hprod

private lemma fderiv_frameX₂_apply (q w : ℝ × ℝ × ℝ) :
    fderiv ℝ frameX₂ q w = (0, 0, w.1 / 2) := by
  have hd : DifferentiableAt ℝ frameX₂ q := differentiable_frameX₂ q
  have hd' : DifferentiableAt ℝ frameX₂ (q + (0 : ℝ) • w) := by simpa using hd
  have hline : HasDerivAt (fun t : ℝ ↦ q + t • w) w 0 := by
    simpa [zero_smul, add_zero] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add q
  have hc := hd'.hasFDerivAt.comp_hasDerivAt 0 hline
  have h3 : HasDerivAt (fun t : ℝ ↦ (q.1 + t * w.1) / 2) (w.1 / 2) 0 := by
    have hx : HasDerivAt (fun t : ℝ ↦ q.1 + t * w.1) w.1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.1).const_add q.1
    convert hx.div_const 2 using 1
  have hprod : HasDerivAt (fun t : ℝ ↦ frameX₂ (q + t • w)) (0, 0, w.1 / 2) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).prodMk h3)
  simpa using hc.unique hprod

private lemma fderiv_heisenbergFrame_two_apply (ε : ℝ) (q w : ℝ × ℝ × ℝ) :
    fderiv ℝ (heisenbergFrame ε 2) q w = 0 := by
  rw [show heisenbergFrame ε 2 = fun _ : ℝ × ℝ × ℝ ↦ ε • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) from rfl,
    fderiv_const_apply]
  rfl

/-- **Pontryagin normal Hamiltonian equations for `P_ε`** (Section 3): a curve `(q, p)` is a
normal sub-Riemannian extremal for `heisenbergFrame ε` on `s` if and only if `q` and `p` satisfy
the Hamiltonian ODE `q' = h₁ X₁ + h₂ X₂ + ε² h₃ X₃`, `h₁' = -h₂ h₃`, `h₂' = h₁ h₃`,
`h₃' = 0`. -/
theorem isNormalSubRiemannianExtremalOn_heisenbergFrame_iff (ε : ℝ)
    (q : ℝ → ℝ × ℝ × ℝ) (p : ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (s : Set ℝ) :
    TauCeti.IsNormalSubRiemannianExtremalOn (heisenbergFrame ε) q p s ↔
      ∀ t ∈ s, DifferentiableAt ℝ q t ∧ DifferentiableAt ℝ p t ∧
        deriv q t =
          p t (frameX₁ (q t)) • frameX₁ (q t) +
            p t (frameX₂ (q t)) • frameX₂ (q t) +
            (ε ^ 2 * p t (frameX₃ (q t))) • frameX₃ (q t) ∧
        deriv (fun τ ↦ p τ (frameX₁ (q τ))) t =
          -p t (frameX₂ (q t)) * p t (frameX₃ (q t)) ∧
        deriv (fun τ ↦ p τ (frameX₂ (q τ))) t =
          p t (frameX₁ (q t)) * p t (frameX₃ (q t)) ∧
        deriv (fun τ ↦ p τ (frameX₃ (q τ))) t = 0 := by
  rw [TauCeti.isNormalSubRiemannianExtremalOn_iff]
  refine forall₂_congr fun t _ ↦ ?_
  have hX : ∀ i : Fin 3, DifferentiableAt ℝ (heisenbergFrame ε i) (q t) := fun i ↦ by
    fin_cases i
    · exact differentiable_frameX₁ (q t)
    · exact differentiable_frameX₂ (q t)
    · exact (differentiableAt_const ε).smul (differentiableAt_const _)
  refine and_congr_right fun hq ↦ and_congr_right fun hp ↦ ?_
  simp only [hX, forall_true_iff, true_and]
  have hframe1 : HasDerivAt (fun τ ↦ frameX₁ (q τ)) (fderiv ℝ frameX₁ (q t) (deriv q t)) t :=
    (hX 0).hasFDerivAt.comp_hasDerivAt t hq.hasDerivAt
  have hframe2 : HasDerivAt (fun τ ↦ frameX₂ (q τ)) (fderiv ℝ frameX₂ (q t) (deriv q t)) t :=
    (hX 1).hasFDerivAt.comp_hasDerivAt t hq.hasDerivAt
  have hframe3 : HasDerivAt (fun τ ↦ frameX₃ (q τ)) 0 t :=
    hasDerivAt_const t (0, 0, 1)
  have hh1 : HasDerivAt (fun τ ↦ p τ (frameX₁ (q τ)))
      (deriv p t (frameX₁ (q t)) + p t (fderiv ℝ frameX₁ (q t) (deriv q t))) t :=
    hp.hasDerivAt.clm_apply hframe1
  have hh2 : HasDerivAt (fun τ ↦ p τ (frameX₂ (q τ)))
      (deriv p t (frameX₂ (q t)) + p t (fderiv ℝ frameX₂ (q t) (deriv q t))) t :=
    hp.hasDerivAt.clm_apply hframe2
  have hh3 : HasDerivAt (fun τ ↦ p τ (frameX₃ (q τ))) (deriv p t (frameX₃ (q t)) + p t 0) t :=
    hp.hasDerivAt.clm_apply hframe3
  have hdx_iff :
      (deriv q t = ∑ i : Fin 3, p t (heisenbergFrame ε i (q t)) • heisenbergFrame ε i (q t)) ↔
      (deriv q t =
        p t (frameX₁ (q t)) • frameX₁ (q t) +
          p t (frameX₂ (q t)) • frameX₂ (q t) +
          (ε ^ 2 * p t (frameX₃ (q t))) • frameX₃ (q t)) := by
    rw [Fin.sum_univ_three]
    simp only [heisenbergFrame_zero, heisenbergFrame_one, heisenbergFrame_two, smul_smul, add_assoc]
    rw [ContinuousLinearMap.map_smul]
    have hmul : ε • p t (frameX₃ (q t)) * ε = ε ^ 2 * p t (frameX₃ (q t)) := by
      rw [smul_eq_mul]; ring
    rw [hmul]
  rw [hdx_iff, and_congr_right_iff]
  intro hdx
  have hdx1 : (deriv q t).1 = p t (frameX₁ (q t)) := by
    simpa [frameX₁_apply, frameX₂_apply, frameX₃_apply] using congrArg Prod.fst hdx
  have hdx2 : (deriv q t).2.1 = p t (frameX₂ (q t)) := by
    simpa [frameX₁_apply, frameX₂_apply, frameX₃_apply] using
      congrArg (fun u : ℝ × ℝ × ℝ ↦ u.2.1) hdx
  have hp_eq :
      (∀ w : ℝ × ℝ × ℝ, deriv p t w =
        -∑ i : Fin 3, p t (heisenbergFrame ε i (q t)) *
          p t (fderiv ℝ (heisenbergFrame ε i) (q t) w)) ↔
      (deriv p t (1, 0, 0) = -p t (frameX₂ (q t)) * p t (frameX₃ (q t)) / 2 ∧
        deriv p t (0, 1, 0) = p t (frameX₁ (q t)) * p t (frameX₃ (q t)) / 2 ∧
        deriv p t (0, 0, 1) = 0) := by
    have hrhs : ∀ w : ℝ × ℝ × ℝ,
        (-∑ i : Fin 3, p t (heisenbergFrame ε i (q t)) *
          p t (fderiv ℝ (heisenbergFrame ε i) (q t) w)) =
        w.1 * (-p t (frameX₂ (q t)) * p t (frameX₃ (q t)) / 2) +
          w.2.1 * (p t (frameX₁ (q t)) * p t (frameX₃ (q t)) / 2) := fun w ↦ by
      have hf0_fun : heisenbergFrame ε 0 = frameX₁ := rfl
      have hf1_fun : heisenbergFrame ε 1 = frameX₂ := rfl
      rw [Fin.sum_univ_three]
      change -(p t (heisenbergFrame ε 0 (q t)) * p t (fderiv ℝ (heisenbergFrame ε 0) (q t) w) +
          p t (heisenbergFrame ε 1 (q t)) * p t (fderiv ℝ (heisenbergFrame ε 1) (q t) w) +
          p t (heisenbergFrame ε 2 (q t)) * p t (fderiv ℝ (heisenbergFrame ε 2) (q t) w)) = _
      rw [hf0_fun, hf1_fun, fderiv_heisenbergFrame_two_apply, map_zero, mul_zero, add_zero,
        fderiv_frameX₁_apply, fderiv_frameX₂_apply]
      have hsm1 : (0, 0, -w.2.1 / 2) = (-w.2.1 / 2) • frameX₃ (q t) := by
        ext <;> simp [frameX₃_apply]
      have hsm2 : (0, 0, w.1 / 2) = (w.1 / 2) • frameX₃ (q t) := by
        ext <;> simp [frameX₃_apply]
      rw [hsm1, hsm2, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      ring
    constructor
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · simpa using (h (1, 0, 0)).trans (hrhs (1, 0, 0))
      · simpa using (h (0, 1, 0)).trans (hrhs (0, 1, 0))
      · simpa using (h (0, 0, 1)).trans (hrhs (0, 0, 1))
    · rintro ⟨h1, h2, h3⟩ w
      have hw : w = w.1 • (1, 0, 0) + w.2.1 • (0, 1, 0) + w.2.2 • (0, 0, 1) := by
        ext <;> simp
      calc deriv p t w
          = w.1 * deriv p t (1, 0, 0) + w.2.1 * deriv p t (0, 1, 0) +
              w.2.2 * deriv p t (0, 0, 1) := by
            conv_lhs => rw [hw]
            simp only [map_add, map_smul, smul_eq_mul]
        _ = w.1 * (-p t (frameX₂ (q t)) * p t (frameX₃ (q t)) / 2) +
              w.2.1 * (p t (frameX₁ (q t)) * p t (frameX₃ (q t)) / 2) := by
            rw [h1, h2, h3]; ring
        _ = -∑ i : Fin 3, p t (heisenbergFrame ε i (q t)) *
              p t (fderiv ℝ (heisenbergFrame ε i) (q t) w) := (hrhs w).symm
  rw [hp_eq]
  have hf1 : fderiv ℝ frameX₁ (q t) (deriv q t) = (-p t (frameX₂ (q t)) / 2) • frameX₃ (q t) := by
    rw [fderiv_frameX₁_apply, hdx2]; ext <;> simp [frameX₃_apply]
  have hf2 : fderiv ℝ frameX₂ (q t) (deriv q t) = (p t (frameX₁ (q t)) / 2) • frameX₃ (q t) := by
    rw [fderiv_frameX₂_apply, hdx1]; ext <;> simp [frameX₃_apply]
  have hx1_decomp : frameX₁ (q t) = (1, 0, 0) + (-(q t).2.1 / 2) • (0, 0, 1) := by
    ext <;> simp [frameX₁_apply]
  have hx2_decomp : frameX₂ (q t) = (0, 1, 0) + ((q t).1 / 2) • (0, 0, 1) := by
    ext <;> simp [frameX₂_apply]
  have hx3_eq : frameX₃ (q t) = (0, 0, 1) := rfl
  have hd1 : deriv (fun τ ↦ p τ (frameX₁ (q τ))) t =
      deriv p t (1, 0, 0) - ((q t).2.1 / 2) * deriv p t (0, 0, 1) -
        p t (frameX₂ (q t)) * p t (frameX₃ (q t)) / 2 := by
    rw [hh1.deriv, hf1, map_smul, smul_eq_mul]
    conv_lhs => rw [hx1_decomp, map_add, map_smul, smul_eq_mul, ← hx3_eq]
    rw [hx3_eq]
    ring
  have hd2 : deriv (fun τ ↦ p τ (frameX₂ (q τ))) t =
      deriv p t (0, 1, 0) + ((q t).1 / 2) * deriv p t (0, 0, 1) +
        p t (frameX₁ (q t)) * p t (frameX₃ (q t)) / 2 := by
    rw [hh2.deriv, hf2, map_smul, smul_eq_mul]
    conv_lhs => rw [hx2_decomp, map_add, map_smul, smul_eq_mul, ← hx3_eq]
    rw [hx3_eq]
    ring
  have hd3 : deriv (fun τ ↦ p τ (frameX₃ (q τ))) t = deriv p t (0, 0, 1) := by
    rw [hh3.deriv, map_zero, add_zero, hx3_eq]
  rw [hd1, hd2, hd3]
  constructor
  · rintro ⟨hp1, hp2, hp3⟩
    refine ⟨?_, ?_, hp3⟩
    · rw [hp1, hp3]; ring
    · rw [hp2, hp3]; ring
  · rintro ⟨hh1_eq, hh2_eq, hh3_eq⟩
    refine ⟨?_, ?_, hh3_eq⟩
    · rw [hh3_eq] at hh1_eq; linarith
    · rw [hh3_eq] at hh2_eq; linarith

/-- Continuous linear projection `(x, y, z) ↦ x` on `ℝ³`. -/
@[expose, nolint defsWithUnderscore] def coordXL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

/-- Continuous linear projection `(x, y, z) ↦ y` on `ℝ³`. -/
@[expose, nolint defsWithUnderscore] def coordYL : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

/-- Continuous linear contact covector `v ↦ contactOneForm q v` at `q ∈ ℝ³`. -/
@[expose, nolint defsWithUnderscore] def contactOneFormCLM (q : ℝ × ℝ × ℝ) :
    (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) +
    (q.2.1 / 2) • coordXL - (q.1 / 2) • coordYL

@[simp] lemma contactOneFormCLM_apply (q w : ℝ × ℝ × ℝ) :
    contactOneFormCLM q w = contactOneForm q w := by
  simp only [contactOneFormCLM, coordXL, coordYL, contactOneForm_apply, sub_apply, add_apply,
    smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]

/-- Adjoint covector `λ(t)` along the extremal trajectory `Exp_ε(θ, φ, t)` (Section 3). -/
@[expose, nolint defsWithUnderscore] def adjointCovector (ε θ φ t : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
  let h₁ := Real.cos θ * Real.cos (φ + (Real.sin θ / ε) * t)
  let h₂ := Real.cos θ * Real.sin (φ + (Real.sin θ / ε) * t)
  let h₃ := Real.sin θ / ε
  h₁ • coordXL + h₂ • coordYL + h₃ • contactOneFormCLM (expEps ε θ φ t)

@[simp] theorem adjointCovector_apply (ε θ φ t : ℝ) (w : ℝ × ℝ × ℝ) :
    adjointCovector ε θ φ t w =
      (Real.cos θ * Real.cos (φ + (Real.sin θ / ε) * t)) * w.1 +
        (Real.cos θ * Real.sin (φ + (Real.sin θ / ε) * t)) * w.2.1 +
        (Real.sin θ / ε) * contactOneForm (expEps ε θ φ t) w := by
  simp only [adjointCovector, add_apply, smul_apply, contactOneFormCLM_apply, coordXL, coordYL,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]

/-- The explicit trajectory `t ↦ Exp_ε(θ, φ, t)` lies on the energy level `{H = 1/2}`. -/
theorem subRiemannianHamiltonian_expEps {ε : ℝ} (hε : ε ≠ 0) (θ φ t : ℝ) :
    TauCeti.subRiemannianHamiltonian (heisenbergFrame ε) (expEps ε θ φ t)
      (adjointCovector ε θ φ t) = 1 / 2 := by
  rw [subRiemannianHamiltonian_heisenbergFrame]
  have hx1 : adjointCovector ε θ φ t (frameX₁ (expEps ε θ φ t)) =
      Real.cos θ * Real.cos (φ + (Real.sin θ / ε) * t) := by
    rw [adjointCovector_apply, contactOneForm_frameX₁]
    simp [frameX₁_apply]
  have hx2 : adjointCovector ε θ φ t (frameX₂ (expEps ε θ φ t)) =
      Real.cos θ * Real.sin (φ + (Real.sin θ / ε) * t) := by
    rw [adjointCovector_apply, contactOneForm_frameX₂]
    simp [frameX₂_apply]
  have hx3 : adjointCovector ε θ φ t (frameX₃ (expEps ε θ φ t)) = Real.sin θ / ε := by
    rw [adjointCovector_apply, contactOneForm_frameX₃]
    simp [frameX₃_apply]
  rw [hx1, hx2, hx3]
  have h1 : (Real.cos θ * Real.cos (φ + (Real.sin θ / ε) * t)) ^ 2 +
      (Real.cos θ * Real.sin (φ + (Real.sin θ / ε) * t)) ^ 2 = Real.cos θ ^ 2 := by
    linear_combination Real.cos θ ^ 2 * Real.cos_sq_add_sin_sq (φ + (Real.sin θ / ε) * t)
  have h2 : ε ^ 2 * (Real.sin θ / ε) ^ 2 = Real.sin θ ^ 2 := by field_simp [hε]
  rw [h1, h2, Real.cos_sq_add_sin_sq]
  norm_num

/-- **Explicit trigonometric integration of normal extremals** (Section 3, eqs. (5)–(8)): for
every `(θ, φ)`, `(Exp_ε(θ, φ, ·), adjointCovector ε θ φ)` is a global normal
Pontryagin extremal of `P_ε`. -/
theorem isNormalSubRiemannianExtremalOn_expEps {ε : ℝ} (hε : ε ≠ 0) (θ φ : ℝ) :
    TauCeti.IsNormalSubRiemannianExtremalOn (heisenbergFrame ε)
      (expEps ε θ φ) (adjointCovector ε θ φ) Set.univ := by
  rw [isNormalSubRiemannianExtremalOn_heisenbergFrame_iff]
  intro t _
  set h₁ : ℝ → ℝ := fun τ ↦ Real.cos θ * Real.cos (φ + (Real.sin θ / ε) * τ)
  set h₂ : ℝ → ℝ := fun τ ↦ Real.cos θ * Real.sin (φ + (Real.sin θ / ε) * τ)
  set h₃ : ℝ := Real.sin θ / ε
  have hx1 : ∀ τ, adjointCovector ε θ φ τ (frameX₁ (expEps ε θ φ τ)) = h₁ τ := fun τ ↦ by
    rw [adjointCovector_apply, contactOneForm_frameX₁]; simp [h₁, frameX₁_apply]
  have hx2 : ∀ τ, adjointCovector ε θ φ τ (frameX₂ (expEps ε θ φ τ)) = h₂ τ := fun τ ↦ by
    rw [adjointCovector_apply, contactOneForm_frameX₂]; simp [h₂, frameX₂_apply]
  have hx3 : ∀ τ, adjointCovector ε θ φ τ (frameX₃ (expEps ε θ φ τ)) = h₃ := fun τ ↦ by
    rw [adjointCovector_apply, contactOneForm_frameX₃]; simp [h₃, frameX₃_apply]
  simp only [hx1, hx2, hx3]
  have hq_smooth : ContDiff ℝ ω (expEps ε θ φ) := contDiff_expEps ε θ φ
  have hq_diff : DifferentiableAt ℝ (expEps ε θ φ) t := hq_smooth.differentiable (by simp) t
  have hh1_deriv : HasDerivAt h₁ (-h₂ t * h₃) t := by
    have ha : HasDerivAt (fun τ ↦ φ + (Real.sin θ / ε) * τ) (Real.sin θ / ε) t := by
      simpa using ((hasDerivAt_id t).const_mul (Real.sin θ / ε)).const_add φ
    convert (ha.cos.const_mul (Real.cos θ)) using 1
    dsimp [h₂, h₃]; ring
  have hh2_deriv : HasDerivAt h₂ (h₁ t * h₃) t := by
    have ha : HasDerivAt (fun τ ↦ φ + (Real.sin θ / ε) * τ) (Real.sin θ / ε) t := by
      simpa using ((hasDerivAt_id t).const_mul (Real.sin θ / ε)).const_add φ
    convert (ha.sin.const_mul (Real.cos θ)) using 1
    dsimp [h₁, h₃]; ring
  have hp_diff : DifferentiableAt ℝ (adjointCovector ε θ φ) t := by
    have h1 : HasDerivAt (fun τ ↦ (expEps ε θ φ τ).2.1 / 2)
        ((deriv (expEps ε θ φ) t).2.1 / 2) t :=
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t
          hq_diff.hasDerivAt).div_const 2
    have h2 : HasDerivAt (fun τ ↦ (expEps ε θ φ τ).1 / 2)
        ((deriv (expEps ε θ φ) t).1 / 2) t :=
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
        hq_diff.hasDerivAt).div_const 2
    have hθ : HasDerivAt (fun τ ↦ contactOneFormCLM (expEps ε θ φ τ))
        ((0 : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) +
          ((deriv (expEps ε θ φ) t).2.1 / 2) • coordXL -
          ((deriv (expEps ε θ φ) t).1 / 2) • coordYL) t :=
      ((hasDerivAt_const t _).add (h1.smul_const coordXL)).sub (h2.smul_const coordYL)
    exact (HasDerivAt.add (HasDerivAt.add (hh1_deriv.smul_const coordXL)
      (hh2_deriv.smul_const coordYL)) ((hasDerivAt_const t h₃).smul hθ)).differentiableAt
  have hq_deriv : deriv (expEps ε θ φ) t =
      h₁ t • frameX₁ (expEps ε θ φ t) + h₂ t • frameX₂ (expEps ε θ φ t) +
        (ε ^ 2 * h₃) • frameX₃ (expEps ε θ φ t) := by
    by_cases hsin : Real.sin θ = 0
    · have hlin : expEps ε θ φ = fun τ ↦
          (τ * (Real.cos θ * Real.cos φ), τ * (Real.cos θ * Real.sin φ), (0 : ℝ)) := by
        funext τ
        rw [expEps_def, cartExpEps_smul_of_v3_eq_zero (by simp [hsin])]
        simp
      have hd : HasDerivAt (expEps ε θ φ)
          (Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, 0) t := by
        rw [hlin]
        have h1 : HasDerivAt (fun τ ↦ τ * (Real.cos θ * Real.cos φ))
            (Real.cos θ * Real.cos φ) t := by
          simpa using (hasDerivAt_id t).mul_const (Real.cos θ * Real.cos φ)
        have h2 : HasDerivAt (fun τ ↦ τ * (Real.cos θ * Real.sin φ))
            (Real.cos θ * Real.sin φ) t := by
          simpa using (hasDerivAt_id t).mul_const (Real.cos θ * Real.sin φ)
        exact h1.prodMk (h2.prodMk (hasDerivAt_const t (0 : ℝ)))
      rw [hd.deriv, hlin]
      ext <;> simp [h₁, h₂, h₃, hsin, frameX₁_apply, frameX₂_apply, frameX₃_apply]; ring
    · set τ := h₃ * t
      have hh3_ne : h₃ ≠ 0 := div_ne_zero hsin hε
      have harg : HasDerivAt (fun s ↦ h₃ * s) h₃ t := by
        simpa using (hasDerivAt_id t).const_mul h₃
      have hsin_d : HasDerivAt (fun s ↦ Real.sin (h₃ * s)) (Real.cos τ * h₃) t := harg.sin
      have hcos_d : HasDerivAt (fun s ↦ Real.cos (h₃ * s)) (-Real.sin τ * h₃) t := harg.cos
      set c₁ := Real.cos θ * Real.cos φ
      set c₂ := Real.cos θ * Real.sin φ
      have hfun : expEps ε θ φ = fun s ↦
          ((c₁ * Real.sin (h₃ * s) + c₂ * (Real.cos (h₃ * s) - 1)) / h₃,
            (c₂ * Real.sin (h₃ * s) - c₁ * (Real.cos (h₃ * s) - 1)) / h₃,
            (1 - ε ^ 2 * h₃ ^ 2) * (h₃ * s - Real.sin (h₃ * s)) / (2 * h₃ ^ 2) +
              ε ^ 2 * (h₃ * s)) := by
        funext s; exact expEps_of_sin_ne_zero hε hsin φ s
      have hd1 : HasDerivAt
          (fun s ↦ (c₁ * Real.sin (h₃ * s) + c₂ * (Real.cos (h₃ * s) - 1)) / h₃) (h₁ t) t := by
        convert ((hsin_d.const_mul c₁).add ((hcos_d.sub_const 1).const_mul c₂)).div_const h₃
          using 1
        have hcos_add : Real.cos (φ + τ) = Real.cos φ * Real.cos τ - Real.sin φ * Real.sin τ :=
          Real.cos_add φ τ
        have hφτ : φ + Real.sin θ / ε * t = φ + τ := rfl
        dsimp only [h₁, c₁, c₂]
        rw [hφτ, hcos_add]
        field_simp [hh3_ne]
        ring
      have hd2 : HasDerivAt
          (fun s ↦ (c₂ * Real.sin (h₃ * s) - c₁ * (Real.cos (h₃ * s) - 1)) / h₃) (h₂ t) t := by
        convert ((hsin_d.const_mul c₂).sub ((hcos_d.sub_const 1).const_mul c₁)).div_const h₃
          using 1
        have hsin_add : Real.sin (φ + τ) = Real.sin φ * Real.cos τ + Real.cos φ * Real.sin τ :=
          Real.sin_add φ τ
        have hφτ : φ + Real.sin θ / ε * t = φ + τ := rfl
        dsimp only [h₂, c₁, c₂]
        rw [hφτ, hsin_add]
        field_simp [hh3_ne]
        ring
      have hd3 : HasDerivAt
          (fun s ↦ (1 - ε ^ 2 * h₃ ^ 2) * (h₃ * s - Real.sin (h₃ * s)) / (2 * h₃ ^ 2) +
            ε ^ 2 * (h₃ * s))
          ((1 - ε ^ 2 * h₃ ^ 2) * (1 - Real.cos τ) / (2 * h₃) + ε ^ 2 * h₃) t := by
        have hrem : HasDerivAt (fun s ↦ h₃ * s - Real.sin (h₃ * s)) (h₃ * (1 - Real.cos τ)) t := by
          convert harg.sub hsin_d using 1; ring
        have h3a := (hrem.const_mul (1 - ε ^ 2 * h₃ ^ 2)).div_const (2 * h₃ ^ 2)
        have h3b := harg.const_mul (ε ^ 2)
        convert h3a.add h3b using 1
        field_simp [hh3_ne]
      have hd_all : HasDerivAt (expEps ε θ φ)
          (h₁ t, h₂ t, (1 - ε ^ 2 * h₃ ^ 2) * (1 - Real.cos τ) / (2 * h₃) + ε ^ 2 * h₃) t := by
        rw [hfun]
        exact hd1.prodMk (hd2.prodMk hd3)
      rw [hd_all.deriv]
      have hsq : c₁ ^ 2 + c₂ ^ 2 = 1 - ε ^ 2 * h₃ ^ 2 := by
        have hsc : c₁ ^ 2 + c₂ ^ 2 = Real.cos θ ^ 2 := by
          dsimp [c₁, c₂]
          linear_combination Real.cos θ ^ 2 * Real.cos_sq_add_sin_sq φ
        have hs : ε ^ 2 * h₃ ^ 2 = Real.sin θ ^ 2 := by dsimp [h₃]; field_simp [hε]
        rw [hsc, hs]
        linear_combination Real.cos_sq_add_sin_sq θ
      have hh1_exp : h₁ t = c₁ * Real.cos τ - c₂ * Real.sin τ := by
        dsimp only [h₁, c₁, c₂]
        rw [show φ + Real.sin θ / ε * t = φ + τ from rfl, Real.cos_add]
        ring
      have hh2_exp : h₂ t = c₂ * Real.cos τ + c₁ * Real.sin τ := by
        dsimp only [h₂, c₁, c₂]
        rw [show φ + Real.sin θ / ε * t = φ + τ from rfl, Real.sin_add]
        ring
      have hexp_1 : (expEps ε θ φ t).1 =
          (c₁ * Real.sin τ + c₂ * (Real.cos τ - 1)) / h₃ := by
        rw [hfun]
      have hexp_2 : (expEps ε θ φ t).2.1 =
          (c₂ * Real.sin τ - c₁ * (Real.cos τ - 1)) / h₃ := by
        rw [hfun]
      have h3_rhs : (h₁ t • frameX₁ (expEps ε θ φ t) + h₂ t • frameX₂ (expEps ε θ φ t) +
          (ε ^ 2 * h₃) • frameX₃ (expEps ε θ φ t)).2.2 =
          -(expEps ε θ φ t).2.1 / 2 * h₁ t + (expEps ε θ φ t).1 / 2 * h₂ t + ε ^ 2 * h₃ := by
        simp [frameX₁_apply, frameX₂_apply, frameX₃_apply]
        ring
      refine Prod.ext (by simp [frameX₁_apply, frameX₂_apply, frameX₃_apply])
        (Prod.ext (by simp [frameX₁_apply, frameX₂_apply, frameX₃_apply]) ?_)
      dsimp only
      rw [h3_rhs, hexp_1, hexp_2, hh1_exp, hh2_exp, ← hsq]
      have hsc : Real.cos τ ^ 2 + Real.sin τ ^ 2 = 1 := Real.cos_sq_add_sin_sq τ
      field_simp [hh3_ne]
      linear_combination -(c₁ ^ 2 + c₂ ^ 2) * hsc
  exact ⟨hq_diff, hp_diff, hq_deriv, hh1_deriv.deriv, hh2_deriv.deriv, deriv_const t h₃⟩

/-- **Uniqueness of normal Hamiltonian trajectories**: every global normal extremal `(q, p)` of
`P_ε` on `{H = 1/2}` starting at `q(0) = 0` coincides with `Exp_ε(θ, φ, ·)` for some
`θ ∈ [-π/2, π/2]` and `φ ∈ ℝ`. -/
theorem exists_eq_expEps_of_isNormalSubRiemannianExtremalOn {ε : ℝ} (hε : ε ≠ 0)
    {q : ℝ → ℝ × ℝ × ℝ} {p : ℝ → (ℝ × ℝ × ℝ) →L[ℝ] ℝ}
    (hext : TauCeti.IsNormalSubRiemannianExtremalOn (heisenbergFrame ε) q p Set.univ)
    (hq0 : q 0 = 0)
    (hH0 : TauCeti.subRiemannianHamiltonian (heisenbergFrame ε) 0 (p 0) = 1 / 2) :
    ∃ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), ∃ φ : ℝ, q = expEps ε θ φ := by
  rw [isNormalSubRiemannianExtremalOn_heisenbergFrame_iff] at hext
  set h₁ : ℝ → ℝ := fun t ↦ p t (frameX₁ (q t))
  set h₂ : ℝ → ℝ := fun t ↦ p t (frameX₂ (q t))
  set h₃ : ℝ → ℝ := fun t ↦ p t (frameX₃ (q t))
  have hdiff : ∀ t, DifferentiableAt ℝ q t ∧ DifferentiableAt ℝ p t := fun t ↦
    ⟨(hext t (mem_univ t)).1, (hext t (mem_univ t)).2.1⟩
  have hdx : ∀ t, deriv q t =
      h₁ t • frameX₁ (q t) + h₂ t • frameX₂ (q t) + (ε ^ 2 * h₃ t) • frameX₃ (q t) :=
    fun t ↦ (hext t (mem_univ t)).2.2.1
  have dh1 : ∀ t, deriv h₁ t = -h₂ t * h₃ t := fun t ↦ (hext t (mem_univ t)).2.2.2.1
  have dh2 : ∀ t, deriv h₂ t = h₁ t * h₃ t := fun t ↦ (hext t (mem_univ t)).2.2.2.2.1
  have dh3 : ∀ t, deriv h₃ t = 0 := fun t ↦ (hext t (mem_univ t)).2.2.2.2.2
  have hh3_diff : Differentiable ℝ h₃ := fun t ↦ by
    exact (hdiff t).2.clm_apply (differentiableAt_const _)
  have hh3_const : ∀ t, h₃ t = h₃ 0 := fun t ↦ is_const_of_deriv_eq_zero hh3_diff dh3 t 0
  have hw0 : (h₁ 0, h₂ 0, ε ^ 2 * h₃ 0).1 ^ 2 + (h₁ 0, h₂ 0, ε ^ 2 * h₃ 0).2.1 ^ 2 +
      ((h₁ 0, h₂ 0, ε ^ 2 * h₃ 0).2.2 / ε) ^ 2 = 1 := by
    rw [subRiemannianHamiltonian_heisenbergFrame] at hH0
    have h1 : h₁ 0 = p 0 (frameX₁ 0) := by simp [h₁, hq0]
    have h2 : h₂ 0 = p 0 (frameX₂ 0) := by simp [h₂, hq0]
    have h3 : h₃ 0 = p 0 (frameX₃ 0) := by simp [h₃, hq0]
    rw [show (ε ^ 2 * h₃ 0 / ε) ^ 2 = ε ^ 2 * h₃ 0 ^ 2 by field_simp [hε], h1, h2, h3]
    linarith
  obtain ⟨θ, hθ_mem, φ, hunit⟩ := exists_unitTangent_eq hε hw0
  have hh1_0 : h₁ 0 = Real.cos θ * Real.cos φ := by
    simpa [unitTangent_fst] using congrArg Prod.fst hunit.symm
  have hh2_0 : h₂ 0 = Real.cos θ * Real.sin φ := by
    simpa [unitTangent_snd_fst] using congrArg (fun u : ℝ × ℝ × ℝ ↦ u.2.1) hunit.symm
  have hh3_0 : h₃ 0 = Real.sin θ / ε := by
    have h3' := congrArg (fun u : ℝ × ℝ × ℝ ↦ u.2.2) hunit.symm
    simp only [unitTangent_snd_snd] at h3'
    exact eq_div_of_mul_eq hε (mul_left_cancel₀ hε (by linear_combination h3'))
  have hh1_diff : Differentiable ℝ h₁ := fun t ↦ by
    refine (hdiff t).2.clm_apply ?_
    exact (differentiable_frameX₁ (q t)).comp t (hdiff t).1
  have hh2_diff : Differentiable ℝ h₂ := fun t ↦ by
    refine (hdiff t).2.clm_apply ?_
    exact (differentiable_frameX₂ (q t)).comp t (hdiff t).1
  set c := Real.sin θ / ε
  let A : ℝ → ℝ := fun t ↦ h₁ t * Real.cos (c * t) + h₂ t * Real.sin (c * t)
  let B : ℝ → ℝ := fun t ↦ -h₁ t * Real.sin (c * t) + h₂ t * Real.cos (c * t)
  have hA_diff : Differentiable ℝ A := by
    dsimp [A]; fun_prop
  have hB_diff : Differentiable ℝ B := by
    dsimp [B]; fun_prop
  have hA_deriv : ∀ t, deriv A t = 0 := fun t ↦ by
    have harg : HasDerivAt (fun τ ↦ c * τ) c t := by simpa using (hasDerivAt_id t).const_mul c
    have hd : HasDerivAt A
        ((deriv h₁ t * Real.cos (c * t) + h₁ t * (-Real.sin (c * t) * c)) +
          (deriv h₂ t * Real.sin (c * t) + h₂ t * (Real.cos (c * t) * c))) t :=
      ((hh1_diff t).hasDerivAt.mul harg.cos).add ((hh2_diff t).hasDerivAt.mul harg.sin)
    rw [hd.deriv, dh1 t, dh2 t, hh3_const t, hh3_0]
    dsimp [c]
    ring
  have hB_deriv : ∀ t, deriv B t = 0 := fun t ↦ by
    have harg : HasDerivAt (fun τ ↦ c * τ) c t := by simpa using (hasDerivAt_id t).const_mul c
    have hd : HasDerivAt B
        ((-(deriv h₁ t) * Real.sin (c * t) + (-h₁ t) * (Real.cos (c * t) * c)) +
          (deriv h₂ t * Real.cos (c * t) + h₂ t * (-Real.sin (c * t) * c))) t :=
      ((hh1_diff t).hasDerivAt.neg.mul harg.sin).add ((hh2_diff t).hasDerivAt.mul harg.cos)
    rw [hd.deriv, dh1 t, dh2 t, hh3_const t, hh3_0]
    dsimp [c]
    ring
  have hA_const : ∀ t, A t = Real.cos θ * Real.cos φ := fun t ↦ by
    have hc := is_const_of_deriv_eq_zero hA_diff hA_deriv t 0
    have h0 : A 0 = Real.cos θ * Real.cos φ := by simp [A, hh1_0]
    linarith
  have hB_const : ∀ t, B t = Real.cos θ * Real.sin φ := fun t ↦ by
    have hc := is_const_of_deriv_eq_zero hB_diff hB_deriv t 0
    have h0 : B 0 = Real.cos θ * Real.sin φ := by simp [B, hh2_0]
    linarith
  have hh1_eq : ∀ t, h₁ t = Real.cos θ * Real.cos (φ + c * t) := fun t ↦ by
    have hsc := Real.sin_sq_add_cos_sq (c * t)
    have hcos_add := Real.cos_add φ (c * t)
    have hA := hA_const t
    have hB := hB_const t
    dsimp only [A, B] at hA hB
    have h1 : h₁ t = Real.cos (c * t) * (Real.cos θ * Real.cos φ) -
        Real.sin (c * t) * (Real.cos θ * Real.sin φ) := by
      linear_combination Real.cos (c * t) * hA - Real.sin (c * t) * hB - h₁ t * hsc
    rw [h1, hcos_add]
    ring
  have hh2_eq : ∀ t, h₂ t = Real.cos θ * Real.sin (φ + c * t) := fun t ↦ by
    have hsc := Real.sin_sq_add_cos_sq (c * t)
    have hsin_add := Real.sin_add φ (c * t)
    have hA := hA_const t
    have hB := hB_const t
    dsimp only [A, B] at hA hB
    have h2 : h₂ t = Real.sin (c * t) * (Real.cos θ * Real.cos φ) +
        Real.cos (c * t) * (Real.cos θ * Real.sin φ) := by
      linear_combination Real.sin (c * t) * hA + Real.cos (c * t) * hB - h₂ t * hsc
    rw [h2, hsin_add]
    ring
  have hext_exp := (isNormalSubRiemannianExtremalOn_heisenbergFrame_iff ε
    (expEps ε θ φ) (adjointCovector ε θ φ) Set.univ).1
    (isNormalSubRiemannianExtremalOn_expEps hε θ φ)
  have hdx_exp : ∀ t, deriv (expEps ε θ φ) t =
      h₁ t • frameX₁ (expEps ε θ φ t) + h₂ t • frameX₂ (expEps ε θ φ t) +
        (ε ^ 2 * h₃ t) • frameX₃ (expEps ε θ φ t) := fun t ↦ by
    have ht := (hext_exp t (mem_univ t)).2.2.1
    have hx1' : adjointCovector ε θ φ t (frameX₁ (expEps ε θ φ t)) = h₁ t := by
      rw [adjointCovector_apply, contactOneForm_frameX₁, hh1_eq t]; simp [c, frameX₁_apply]
    have hx2' : adjointCovector ε θ φ t (frameX₂ (expEps ε θ φ t)) = h₂ t := by
      rw [adjointCovector_apply, contactOneForm_frameX₂, hh2_eq t]; simp [c, frameX₂_apply]
    have hx3' : adjointCovector ε θ φ t (frameX₃ (expEps ε θ φ t)) = h₃ t := by
      rw [adjointCovector_apply, contactOneForm_frameX₃, hh3_const t, hh3_0]
      simp [c, frameX₃_apply]
    rwa [hx1', hx2', hx3'] at ht
  have hdiff_exp : Differentiable ℝ (expEps ε θ φ) := fun t ↦ (hext_exp t (mem_univ t)).1
  have h1_eq : ∀ t, (q t).1 = (expEps ε θ φ t).1 := fun t ↦ by
    have hf1 : Differentiable ℝ (fun s ↦ (q s).1) :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).differentiable.comp (fun s ↦ (hdiff s).1)
    have hg1 : Differentiable ℝ (fun s ↦ (expEps ε θ φ s).1) :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).differentiable.comp hdiff_exp
    have hd : ∀ τ, deriv ((fun s ↦ (q s).1) - (fun s ↦ (expEps ε θ φ s).1)) τ = 0 := fun τ ↦ by
      have h1 : HasDerivAt (fun s ↦ (q s).1) (deriv q τ).1 τ :=
        ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) |>.hasFDerivAt.comp_hasDerivAt τ
          ((hdiff τ).1.hasDerivAt)
      have h2 : HasDerivAt (fun s ↦ (expEps ε θ φ s).1) (deriv (expEps ε θ φ) τ).1 τ :=
        ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) |>.hasFDerivAt.comp_hasDerivAt τ
          ((hdiff_exp τ).hasDerivAt)
      rw [(h1.sub h2).deriv, hdx τ, hdx_exp τ]
      simp [frameX₁_apply, frameX₂_apply, frameX₃_apply]
    have hconst := is_const_of_deriv_eq_zero (hf1.sub hg1) hd t 0
    have h01 : (q 0).1 = 0 := by rw [hq0]; rfl
    have h02 : (expEps ε θ φ 0).1 = 0 := by simp
    change (q t).1 - (expEps ε θ φ t).1 = (q 0).1 - (expEps ε θ φ 0).1 at hconst
    rw [h01, h02, sub_zero, sub_eq_zero] at hconst
    exact hconst
  have h2_eq : ∀ t, (q t).2.1 = (expEps ε θ φ t).2.1 := fun t ↦ by
    let π₂ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have hf2 : Differentiable ℝ (fun s ↦ (q s).2.1) :=
      π₂.differentiable.comp (fun s ↦ (hdiff s).1)
    have hg2 : Differentiable ℝ (fun s ↦ (expEps ε θ φ s).2.1) :=
      π₂.differentiable.comp hdiff_exp
    have hd : ∀ τ, deriv ((fun s ↦ (q s).2.1) - (fun s ↦ (expEps ε θ φ s).2.1)) τ = 0 :=
        fun τ ↦ by
      have h1 : HasDerivAt (fun s ↦ (q s).2.1) (deriv q τ).2.1 τ :=
        π₂.hasFDerivAt.comp_hasDerivAt τ ((hdiff τ).1.hasDerivAt)
      have h2 : HasDerivAt (fun s ↦ (expEps ε θ φ s).2.1) (deriv (expEps ε θ φ) τ).2.1 τ :=
        π₂.hasFDerivAt.comp_hasDerivAt τ ((hdiff_exp τ).hasDerivAt)
      rw [(h1.sub h2).deriv, hdx τ, hdx_exp τ]
      simp [frameX₁_apply, frameX₂_apply, frameX₃_apply]
    have hconst := is_const_of_deriv_eq_zero (hf2.sub hg2) hd t 0
    have h01 : (q 0).2.1 = 0 := by rw [hq0]; rfl
    have h02 : (expEps ε θ φ 0).2.1 = 0 := by simp
    change (q t).2.1 - (expEps ε θ φ t).2.1 = (q 0).2.1 - (expEps ε θ φ 0).2.1 at hconst
    rw [h01, h02, sub_zero, sub_eq_zero] at hconst
    exact hconst
  have h3_eq : ∀ t, (q t).2.2 = (expEps ε θ φ t).2.2 := fun t ↦ by
    let π₃ : (ℝ × ℝ × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
    have hf3 : Differentiable ℝ (fun s ↦ (q s).2.2) :=
      π₃.differentiable.comp (fun s ↦ (hdiff s).1)
    have hg3 : Differentiable ℝ (fun s ↦ (expEps ε θ φ s).2.2) :=
      π₃.differentiable.comp hdiff_exp
    have hd : ∀ τ, deriv ((fun s ↦ (q s).2.2) - (fun s ↦ (expEps ε θ φ s).2.2)) τ = 0 :=
        fun τ ↦ by
      have h1 : HasDerivAt (fun s ↦ (q s).2.2) (deriv q τ).2.2 τ :=
        π₃.hasFDerivAt.comp_hasDerivAt τ ((hdiff τ).1.hasDerivAt)
      have h2 : HasDerivAt (fun s ↦ (expEps ε θ φ s).2.2) (deriv (expEps ε θ φ) τ).2.2 τ :=
        π₃.hasFDerivAt.comp_hasDerivAt τ ((hdiff_exp τ).hasDerivAt)
      rw [(h1.sub h2).deriv, hdx τ, hdx_exp τ]
      simp [frameX₁_apply, frameX₂_apply, frameX₃_apply, h1_eq τ, h2_eq τ]
    have hconst := is_const_of_deriv_eq_zero (hf3.sub hg3) hd t 0
    have h01 : (q 0).2.2 = 0 := by rw [hq0]; rfl
    have h02 : (expEps ε θ φ 0).2.2 = 0 := by simp
    change (q t).2.2 - (expEps ε θ φ t).2.2 = (q 0).2.2 - (expEps ε θ φ 0).2.2 at hconst
    rw [h01, h02, sub_zero, sub_eq_zero] at hconst
    exact hconst
  exact ⟨θ, hθ_mem, φ, funext fun t ↦ Prod.ext (h1_eq t) (Prod.ext (h2_eq t) (h3_eq t))⟩

end PontryaginNormalExtremals

end Papers.arxiv_2511_20491

