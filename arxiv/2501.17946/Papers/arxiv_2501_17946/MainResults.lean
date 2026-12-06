module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. García-Saldaña, A. Gasull,
   S. Rebollo-Perdomo, "A new family of integrable differential systems in arbitrary dimension",
   arXiv:2501.17946 (v1), https://arxiv.org/abs/2501.17946v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.AutonomousIntegrability.Defs
public import PaperLib.Dynamics.Flow.AutonomousIntegrability.Pullback
public import PaperLib.Dynamics.Flow.AutonomousIntegrability.Straightening
public import TauCeti.Analysis.Calculus.DifferentialForm.Basic

import PaperLib.Analysis.Analytic.ZeroSet
import Papers.arxiv_2501_17946.FatCantor
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Analysis.Calculus.InverseFunctionTheorem

/-!
# Main Results of arXiv:2501.17946: Integrable Differential Systems via Adjugate Pullbacks

Under standard Lean axioms, this module formalizes Sections 1–2, Corollary 1, Remark 5, and
Corollary 2 of J. D. García-Saldaña, A. Gasull, and S. Rebollo-Perdomo, "A new family of
integrable differential systems in arbitrary dimension" (`arXiv:2501.17946v1`).

## Main declarations

- **Theorem 1**: `Papers.arxiv_2501_17946.theoremOne_part_i`,
  `Papers.arxiv_2501_17946.theoremOne_part_ii_dense`,
  `Papers.arxiv_2501_17946.theoremOne_part_ii_repaired_det`,
  `Papers.arxiv_2501_17946.theoremOne_part_ii_repaired_analytic`,
  `Papers.arxiv_2501_17946.theoremOne_part_iii_repaired_det`,
  `Papers.arxiv_2501_17946.theoremOne_part_iii_repaired_analytic`,
  `Papers.arxiv_2501_17946.theoremOne_fatCantor_counterexample`.
- **Remark 1**: `Papers.arxiv_2501_17946.remarkOne_part_i_erratum`,
  `Papers.arxiv_2501_17946.remarkOne_part_i_repaired`,
  `Papers.arxiv_2501_17946.remarkOne_part_ii_erratum`,
  `Papers.arxiv_2501_17946.remarkOne_part_ii_repaired`.
- **Remarks 2–4 and Lemma 1**: `Papers.arxiv_2501_17946.remarkTwo_repaired_det`,
  `Papers.arxiv_2501_17946.remarkTwo_repaired_analytic`,
  `Papers.arxiv_2501_17946.remarkThree_repaired_det`,
  `Papers.arxiv_2501_17946.remarkThree_repaired_analytic`,
  `Papers.arxiv_2501_17946.remarkFour_global_det`,
  `Papers.arxiv_2501_17946.remarkFour_global_analytic`,
  `Papers.arxiv_2501_17946.lemmaOne_preservesDimensionOn`.
- **Corollary 1, Remark 5, and Corollary 2**:
  `Papers.arxiv_2501_17946.corollaryOne_planar_formula`,
  `Papers.arxiv_2501_17946.corollaryOne_planar_repaired_det`,
  `Papers.arxiv_2501_17946.corollaryOne_planar_repaired_analytic`,
  `Papers.arxiv_2501_17946.planarOneForm`, `Papers.arxiv_2501_17946.planarOneForm_def`,
  `Papers.arxiv_2501_17946.planarOneForm_apply`,
  `Papers.arxiv_2501_17946.remarkFive_oneForm_pullback`,
  `Papers.arxiv_2501_17946.remarkFive_erratum`,
  `Papers.arxiv_2501_17946.corollaryTwo_space_formula`,
  `Papers.arxiv_2501_17946.corollaryTwo_space_repaired_det`,
  `Papers.arxiv_2501_17946.corollaryTwo_space_repaired_analytic`.

## Source correspondence

From `main.tex` (`arXiv:2501.17946v1`):
- Section 1 & Section 2, Theorem 1 (lines 240–260):
  `theoremOne_part_i`, `theoremOne_part_ii_dense`, `theoremOne_part_ii_repaired_det`,
  `theoremOne_part_ii_repaired_analytic`, `theoremOne_part_iii_repaired_det`,
  `theoremOne_part_iii_repaired_analytic`, `theoremOne_fatCantor_counterexample`.
- Section 1, Remark 1 (lines 273–279):
  `remarkOne_part_i_erratum`, `remarkOne_part_i_repaired`,
  `remarkOne_part_ii_erratum`, `remarkOne_part_ii_repaired`.
- Section 2, Remark 2 (lines 409–417):
  `remarkTwo_repaired_det`, `remarkTwo_repaired_analytic`.
- Section 2, Remark 3 (lines 424–432):
  `remarkThree_repaired_det`, `remarkThree_repaired_analytic`.
- Section 2, Remark 4 (lines 436–439):
  `remarkFour_global_det`, `remarkFour_global_analytic`.
- Section 2, Lemma 1 (lines 443–451):
  `lemmaOne_preservesDimensionOn`.
- Section 3, Corollary 1 (lines 467–488):
  `corollaryOne_planar_formula`, `corollaryOne_planar_repaired_det`,
  `corollaryOne_planar_repaired_analytic`.
- Section 3, Remark 5 (lines 494–503):
  `planarOneForm`, `remarkFive_oneForm_pullback`, `remarkFive_erratum`.
- Section 4, Corollary 2 (lines 849–872):
  `corollaryTwo_space_formula`, `corollaryTwo_space_repaired_det`,
  `corollaryTwo_space_repaired_analytic`.

## Formalization Notes

1. **Remark 1(i) (line 274)**: For `G(u, v) = (1, 2u)` and `I(u, v) = u^2 + v`, one has
   `∇I(u, v) · G(u, v) = 4u`, which is nonzero off `u = 0` (`remarkOne_part_i_erratum`).
   Replacing `G` by `(1, -2u)` makes `I` a polynomial first integral with `I ∘ Φ ≡ k`
   (`remarkOne_part_i_repaired`).
2. **Remark 1(ii) (lines 276–279)**: For `G(u, v, w) = (0, v, -w)` and the printed
   `I₂(u, v, w) = u * v`, `∇I₂(1, 1, 1) · G(1, 1, 1) = 1 ≠ 0` and `(I₂ ∘ Φ)(1, 2, 1) = 4 ≠ 2 =
   (I₁ ∘ Φ)(1, 2, 1)` (`remarkOne_part_ii_erratum`). With `I₂(u, v, w) = v * w`, all claims in
   Remark 1(ii) hold (`remarkOne_part_ii_repaired`).
3. **Theorem 1(ii)–(iii), Remarks 2–3, and Corollaries 1–2 (lines 255–259, 409–432, 484–487,
   868–871)**: For general `C^k` maps `Φ`, `PreservesDimensionOn Φ Ω` alone yields dense
   independence (`theoremOne_part_ii_dense`), while full-measure functional independence and local
   complete integrability fail for general `C^∞` dimension-preserving maps
   (`theoremOne_fatCantor_counterexample`), and hold when `det(DΦ) ≠ 0` on a full-measure open
   subset or when `Φ` is real-analytic and preserves dimension. In Remark 2 (line 416),
   `k ≥ min{α, β}` reverses the pullback regularity `k ≤ min{α, β}`.
4. **Remark 5 (line 497)**: The pulled-back 1-form `Φ*(f dv - g du)` is printed as
   `f(φ, ψ) dψ - f(φ, ψ) dφ` instead of `f(φ, ψ) dψ - g(φ, ψ) dφ`
   (`remarkFive_oneForm_pullback`, `remarkFive_erratum`).
-/

public section

namespace Papers.arxiv_2501_17946

open PaperLib.Dynamics MeasureTheory Set
open scoped ContDiff Matrix Topology

/-! ### Theorem 1 (lines 240–260) -/

section TheoremOne

/-- **Theorem 1(i)**: If `Φ : Ω → Ω'` is `C^k` and preserves dimension on `Ω`, `I` is a `C^k` first
integral of `G` on `Ω'`, and `F(x) = R(x) adj(DΦ(x)) G(Φ(x))` on `Ω`, then `I ∘ Φ` is a `C^k`
(and hence `C^r` for `1 ≤ r ≤ k`) first integral of `F` on `Ω`. (The paper's standing assumptions
`0 ∈ Ω`, `0 ∈ Ω'`, `Φ 0 = 0`, `F 0 = 0`, `F ∈ C^r`, `G ∈ C^k`, and `R ≠ 0` on a full-measure open
subset are not needed for part (i) and are omitted.) -/
theorem theoremOne_part_i
    {n : ℕ} {r k : ℕ∞ω} (hr : 1 ≤ r) (hrk : r ≤ k)
    {F Φ G : (Fin n → ℝ) → Fin n → ℝ} {R : (Fin n → ℝ) → ℝ}
    {I : (Fin n → ℝ) → ℝ} {Ω Ω' : Set (Fin n → ℝ)}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hΦ : ContDiffOn ℝ k Φ Ω)
    (hpres : PreservesDimensionOn Φ Ω) (hmap : MapsTo Φ Ω Ω')
    (hF : ∀ x ∈ Ω, F x = R x • ((coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x)))
    (hI : IsFirstIntegralOn k G I Ω') :
    IsFirstIntegralOn r F (I ∘ Φ) Ω ∧ IsFirstIntegralOn k F (I ∘ Φ) Ω := by
  have hk_fi : IsFirstIntegralOn k F (I ∘ Φ) Ω :=
    isFirstIntegralOn_comp_adjugate hΩ hΩ' hI hΦ hpres hmap hF
  exact ⟨hk_fi.of_le hr hrk, hk_fi⟩

/-- **Theorem 1(ii) (dense independence under dimension preservation alone)**: Under
`PreservesDimensionOn Φ Ω` alone for `1 ≤ r ≤ k`, functionally independent `C^k` first integrals
`I j` of `G` on `Ω'` pull back to `C^r` first integrals `I j ∘ Φ` of `F` that are densely
independent on `Ω`. -/
theorem theoremOne_part_ii_dense
    {n m : ℕ} {r k : ℕ∞ω} (hr : 1 ≤ r) (hrk : r ≤ k)
    {F Φ G : (Fin n → ℝ) → Fin n → ℝ} {R : (Fin n → ℝ) → ℝ}
    {I : Fin m → (Fin n → ℝ) → ℝ} {Ω Ω' : Set (Fin n → ℝ)}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hΦ : ContDiffOn ℝ k Φ Ω)
    (hpres : PreservesDimensionOn Φ Ω) (hmap : MapsTo Φ Ω Ω')
    (hF : ∀ x ∈ Ω, F x = R x • ((coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x)))
    (hI_fi : ∀ j, IsFirstIntegralOn k G (I j) Ω')
    (hI_ind : IsFunctionallyIndependentOn I Ω') :
    (∀ j, IsFirstIntegralOn r F (I j ∘ Φ) Ω) ∧ IsDenselyIndependentOn (fun j ↦ I j ∘ Φ) Ω := by
  have hres := isFirstIntegralOn_family_and_denselyIndependentOn_comp_adjugate
    hΩ hΩ' hI_fi hI_ind hΦ hpres hmap hF
  exact ⟨fun j ↦ (hres.1 j).of_le hr hrk, hres.2⟩

/-- **Theorem 1(ii) (repaired via full-measure nonvanishing Jacobian)**: When `det(DΦ(x)) ≠ 0` on
a full-measure open subset `W ⊆ Ω`, functionally independent `C^k` first integrals `I j` of `G` on
`Ω'` pull back to functionally independent `C^r` (and `C^k`) first integrals `I j ∘ Φ` of `F` on
`Ω`. -/
theorem theoremOne_part_ii_repaired_det
    {n m : ℕ} {r k : ℕ∞ω} (hr : 1 ≤ r) (hrk : r ≤ k)
    {F Φ G : (Fin n → ℝ) → Fin n → ℝ} {R : (Fin n → ℝ) → ℝ}
    {I : Fin m → (Fin n → ℝ) → ℝ} {Ω Ω' W : Set (Fin n → ℝ)}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hΦ : ContDiffOn ℝ k Φ Ω)
    (hW : IsFullMeasureOpenOn W Ω) (hdet : ∀ x ∈ W, (coordJacobianMatrix Φ x).det ≠ 0)
    (hmap : MapsTo Φ Ω Ω')
    (hF : ∀ x ∈ Ω, F x = R x • ((coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x)))
    (hI_fi : ∀ j, IsFirstIntegralOn k G (I j) Ω')
    (hI_ind : IsFunctionallyIndependentOn I Ω') :
    (∀ j, IsFirstIntegralOn r F (I j ∘ Φ) Ω) ∧
      (∀ j, IsFirstIntegralOn k F (I j ∘ Φ) Ω) ∧
      IsFunctionallyIndependentOn (fun j ↦ I j ∘ Φ) Ω := by
  have hk : 1 ≤ k := le_trans hr hrk
  have hres := isFirstIntegralOn_family_and_functionallyIndependentOn_comp_adjugate
    hΩ hΩ' hk hI_fi hI_ind hΦ hW hdet hmap hF
  exact ⟨fun j ↦ (hres.1 j).of_le hr hrk, hres.1, hres.2⟩

/-- **Theorem 1(ii) (repaired for real-analytic `Φ`)**: When `Φ` is real-analytic and preserves
dimension on `Ω`, functionally independent `C^k` first integrals `I j` of `G` on `Ω'` pull back to
functionally independent `C^r` (and `C^k`) first integrals `I j ∘ Φ` of `F` on `Ω`. -/
theorem theoremOne_part_ii_repaired_analytic
    {n m : ℕ} {r k : ℕ∞ω} (hr : 1 ≤ r) (hrk : r ≤ k)
    {F Φ G : (Fin n → ℝ) → Fin n → ℝ} {R : (Fin n → ℝ) → ℝ}
    {I : Fin m → (Fin n → ℝ) → ℝ} {Ω Ω' : Set (Fin n → ℝ)}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hΦ : AnalyticOnNhd ℝ Φ Ω)
    (hpres : PreservesDimensionOn Φ Ω) (hmap : MapsTo Φ Ω Ω')
    (hF : ∀ x ∈ Ω, F x = R x • ((coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x)))
    (hI_fi : ∀ j, IsFirstIntegralOn k G (I j) Ω')
    (hI_ind : IsFunctionallyIndependentOn I Ω') :
    (∀ j, IsFirstIntegralOn r F (I j ∘ Φ) Ω) ∧
      (∀ j, IsFirstIntegralOn k F (I j ∘ Φ) Ω) ∧
      IsFunctionallyIndependentOn (fun j ↦ I j ∘ Φ) Ω := by
  have hres := isFirstIntegralOn_family_and_functionallyIndependentOn_comp_adjugate_analytic
    hΩ hΩ' hI_fi hI_ind hΦ hpres hmap hF
  exact ⟨fun j ↦ (hres.1 j).of_le hr hrk, hres.1, hres.2⟩

/-- **Theorem 1(iii) (repaired via full-measure nonvanishing Jacobian)**: On open neighborhoods
`Ω, Ω'` of `0` with `Φ 0 = 0`, `G 0 ≠ 0`, `G, Φ ∈ C^k` (`1 ≤ r ≤ k`), and `det(DΦ(x)) ≠ 0` on a
full-measure open subset `W ⊆ Ω`, the adjugate pullback `F(x) = R(x) adj(DΦ(x)) G(Φ(x))` is
locally `C^k` (and `C^r`) completely integrable at `0`. -/
theorem theoremOne_part_iii_repaired_det
    {n : ℕ} {r k : ℕ∞ω} (hr : 1 ≤ r) (hrk : r ≤ k)
    {F Φ G : (Fin n → ℝ) → Fin n → ℝ} {R : (Fin n → ℝ) → ℝ}
    {Ω Ω' W : Set (Fin n → ℝ)}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (h0 : (0 : Fin n → ℝ) ∈ Ω) (h0' : (0 : Fin n → ℝ) ∈ Ω')
    (hΦ0 : Φ 0 = 0) (hΦ : ContDiffOn ℝ k Φ Ω) (hG : ContDiffOn ℝ k G Ω')
    (hW : IsFullMeasureOpenOn W Ω) (hdet : ∀ x ∈ W, (coordJacobianMatrix Φ x).det ≠ 0)
    (hF : ∀ x ∈ Ω, F x = R x • ((coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x)))
    (hG0 : G 0 ≠ 0) :
    IsLocallyCompletelyIntegrableAt k F 0 ∧ IsLocallyCompletelyIntegrableAt r F 0 := by
  have hk : 1 ≤ k := le_trans hr hrk
  have hci : IsLocallyCompletelyIntegrableAt k F 0 :=
    isLocallyCompletelyIntegrableAt_adjugate_of_det_ne_zero
      hk hΩ hΩ' h0 h0' hΦ0 hG0 hG hΦ hW hdet hF
  exact ⟨hci, hci.of_le hr hrk⟩

/-- **Theorem 1(iii) (repaired for real-analytic `Φ`)**: On open neighborhoods `Ω, Ω'` of `0`
with `Φ 0 = 0`, `G 0 ≠ 0`, `G ∈ C^k`, and real-analytic `Φ` preserving dimension on `Ω`, the
adjugate pullback `F(x) = R(x) adj(DΦ(x)) G(Φ(x))` is locally `C^k` (and `C^r`) completely
integrable at `0`. -/
theorem theoremOne_part_iii_repaired_analytic
    {n : ℕ} {r k : ℕ∞ω} (hr : 1 ≤ r) (hrk : r ≤ k)
    {F Φ G : (Fin n → ℝ) → Fin n → ℝ} {R : (Fin n → ℝ) → ℝ}
    {Ω Ω' : Set (Fin n → ℝ)}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (h0 : (0 : Fin n → ℝ) ∈ Ω) (h0' : (0 : Fin n → ℝ) ∈ Ω')
    (hΦ0 : Φ 0 = 0) (hΦ : AnalyticOnNhd ℝ Φ Ω) (hG : ContDiffOn ℝ k G Ω')
    (hpres : PreservesDimensionOn Φ Ω)
    (hF : ∀ x ∈ Ω, F x = R x • ((coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x)))
    (hG0 : G 0 ≠ 0) :
    IsLocallyCompletelyIntegrableAt k F 0 ∧ IsLocallyCompletelyIntegrableAt r F 0 := by
  have hk : 1 ≤ k := le_trans hr hrk
  have hci : IsLocallyCompletelyIntegrableAt k F 0 :=
    isLocallyCompletelyIntegrableAt_adjugate_of_analytic
      hk hΩ hΩ' h0 h0' hΦ0 hG0 hG hΦ hpres hF
  exact ⟨hci, hci.of_le hr hrk⟩

private noncomputable def fatCantorPhi (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![fatBump (x 0) + fatBump (x 1), x 1]

private def fatCantorG (_ : Fin 2 → ℝ) : Fin 2 → ℝ := ![0, 1]

private noncomputable def fatCantorF (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![-deriv fatBump (x 1), deriv fatBump (x 0)]

private def fatCantorI (u : Fin 2 → ℝ) : ℝ := u 0

private lemma contDiff_deriv_fatBump : ContDiff ℝ (⊤ : ℕ∞) (deriv fatBump) := by
  have hfun : deriv fatBump = fun x : ℝ ↦ fderiv ℝ fatBump x 1 := funext fun x ↦ by
    have hd := (contDiff_fatBump.differentiable (by norm_num) x).hasDerivAt.hasFDerivAt.fderiv
    rw [hd]
    simp
  rw [hfun]
  exact (contDiff_fatBump.fderiv_right (by norm_num)).clm_apply contDiff_const

private lemma contDiff_fatCantorPhi : ContDiff ℝ (⊤ : ℕ∞) fatCantorPhi := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (contDiff_fatBump.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0)).add
      (contDiff_fatBump.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1))
  · exact contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1

private lemma contDiff_fatCantorF : ContDiff ℝ (⊤ : ℕ∞) fatCantorF := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (contDiff_deriv_fatBump.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)).neg
  · exact contDiff_deriv_fatBump.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0)

private lemma partialDeriv_fatCantorPhi_0 (j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv j (fun y ↦ fatCantorPhi y 0) x =
      if j = 0 then deriv fatBump (x 0) else deriv fatBump (x 1) := by
  have hfun : (fun y ↦ fatCantorPhi y 0) = fun y ↦ fatBump (y 0) + fatBump (y 1) := rfl
  have hd0 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ fatBump (y 0)) x :=
    (contDiff_fatBump.differentiable (by norm_num) _).comp x (by fun_prop)
  have hd1 : DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ fatBump (y 1)) x :=
    (contDiff_fatBump.differentiable (by norm_num) _).comp x (by fun_prop)
  rw [hfun, partialDeriv_add j hd0 hd1]
  have hp : ∀ k : Fin 2, partialDeriv j (fun y : Fin 2 → ℝ ↦ fatBump (y k)) x =
      deriv fatBump (x k) * if j = k then 1 else 0 := by
    intro k
    have hcomp : HasFDerivAt (fun y : Fin 2 → ℝ ↦ fatBump (y k))
        ((deriv fatBump (x k)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k)
        x := by
      have hfd : HasDerivAt fatBump (deriv fatBump (x k)) (x k) :=
        (contDiff_fatBump.differentiable (by norm_num) _).hasDerivAt
      exact (hfd.comp_hasFDerivAt x
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).hasFDerivAt)
    rw [partialDeriv_apply, hcomp.fderiv]
    simp [Pi.single_apply, eq_comm]
  rw [hp 0, hp 1]
  fin_cases j <;> simp

private lemma partialDeriv_fatCantorPhi_1 (j : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv j (fun y ↦ fatCantorPhi y 1) x = if j = 0 then 0 else 1 := by
  have hfun : (fun y ↦ fatCantorPhi y 1) = fun y ↦ y 1 := rfl
  rw [hfun, partialDeriv_apply]
  have hfd : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt
  rw [hfd.fderiv]
  fin_cases j <;> simp

private lemma adjugate_fatCantorPhi_mulVec (x : Fin 2 → ℝ) :
    (coordJacobianMatrix fatCantorPhi x).adjugate *ᵥ fatCantorG (fatCantorPhi x) =
      fatCantorF x := by
  rw [adjugate_coordJacobianMatrix_two_mulVec]
  ext i
  fin_cases i <;>
    simp only [partialDeriv_fatCantorPhi_0, partialDeriv_fatCantorPhi_1, fatCantorG, fatCantorF,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    simp

private lemma det_coordJacobianMatrix_fatCantorPhi (x : Fin 2 → ℝ) :
    (coordJacobianMatrix fatCantorPhi x).det = deriv fatBump (x 0) := by
  rw [Matrix.det_fin_two]
  simp only [coordJacobianMatrix_apply, partialDeriv_fatCantorPhi_0, partialDeriv_fatCantorPhi_1]
  simp

private lemma preservesDimensionOn_fatCantorPhi : PreservesDimensionOn fatCantorPhi Set.univ := by
  rw [preservesDimensionOn_iff]
  intro U _ hUo hUne
  obtain ⟨p, hpU⟩ := hUne
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo p hpU
  have hIoo_ne : (Set.Ioo (p 0 - δ) (p 0 + δ)).Nonempty := ⟨p 0, by linarith, by linarith⟩
  obtain ⟨x₀, hx₀Ioo, hx₀ne⟩ :=
    dense_deriv_fatBump_ne_zero.inter_open_nonempty _ isOpen_Ioo hIoo_ne
  let q : Fin 2 → ℝ := ![x₀, p 1]
  have hqU : q ∈ U := by
    refine hball ?_
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    intro i; fin_cases i
    · change |x₀ - p 0| < δ
      rw [abs_lt]; exact ⟨by linarith [hx₀Ioo.1], by linarith [hx₀Ioo.2]⟩
    · simp [q, hδ]
  let W : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | deriv fatBump (x 0) ≠ 0}
  have hW_open : IsOpen W :=
    (contDiff_deriv_fatBump.continuous.comp (continuous_apply 0)).isOpen_preimage _
      isOpen_compl_singleton
  let V : Set (Fin 2 → ℝ) := U ∩ W
  have hVo : IsOpen V := hUo.inter hW_open
  have hinv : ∀ x ∈ interior V, (fderiv ℝ fatCantorPhi x).IsInvertible := by
    intro x hx
    have hxV : x ∈ V := interior_subset hx
    have hΦx : DifferentiableAt ℝ fatCantorPhi x :=
      (contDiff_fatCantorPhi.differentiable (by norm_num) x)
    rw [isInvertible_fderiv_iff_det_coordJacobianMatrix_ne_zero hΦx,
      det_coordJacobianMatrix_fatCantorPhi]
    exact hxV.2
  have hmaps := Set.MapsTo.interior_of_contDiffOn (mapsTo_image fatCantorPhi V)
    (contDiff_fatCantorPhi.contDiffOn.of_le (by norm_num : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))) le_rfl hinv
  have hqV : q ∈ interior V := hVo.interior_eq.symm ▸ ⟨hqU, hx₀ne⟩
  exact ⟨fatCantorPhi q, interior_mono (image_mono inter_subset_left) (hmaps hqV)⟩

/-- **Fat-Cantor counterexample to literal Theorem 1(ii)–(iii) (lines 255–259)**: There exist
`C^∞` maps `Φ, G, F : ℝ² → ℝ²`, `R = 1`, and a `C^∞` first integral `I` of `G` satisfying all
standing and local hypotheses of Theorem 1 on `ℝ²` (`Φ 0 = 0`, `F 0 = 0`, `G 0 ≠ 0`, `R x ≠ 0`
everywhere, `PreservesDimensionOn Φ Set.univ`, `F(x) = R(x) adj(DΦ(x)) G(Φ(x))`, and
`IsFunctionallyIndependentOn ![I] Set.univ`) such that:
1. `I ∘ Φ` fails functional independence on every open neighborhood `Ω` of `0` (refuting literal
   Theorem 1(ii) under `PreservesDimensionOn` alone);
2. `F` is not locally `C^k` completely integrable at `0` for any `k ≥ 1` (refuting literal
   Theorem 1(iii) under `PreservesDimensionOn` alone). -/
theorem theoremOne_fatCantor_counterexample :
    ∃ (Φ G F : (Fin 2 → ℝ) → Fin 2 → ℝ) (R I : (Fin 2 → ℝ) → ℝ),
      Φ 0 = 0 ∧ F 0 = 0 ∧ G 0 ≠ 0 ∧ (∀ x, R x ≠ 0) ∧
      ContDiff ℝ (⊤ : ℕ∞) Φ ∧ ContDiff ℝ (⊤ : ℕ∞) G ∧ ContDiff ℝ (⊤ : ℕ∞) F ∧
      PreservesDimensionOn Φ Set.univ ∧
      (∀ x, F x = R x • ((coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x))) ∧
      IsFirstIntegralOn (⊤ : ℕ∞) G I Set.univ ∧
      IsFunctionallyIndependentOn ![I] Set.univ ∧
      (∀ Ω : Set (Fin 2 → ℝ), IsOpen Ω → (0 : Fin 2 → ℝ) ∈ Ω →
        ¬ IsFunctionallyIndependentOn ![I ∘ Φ] Ω) ∧
      (∀ k : ℕ∞ω, 1 ≤ k → ¬ IsLocallyCompletelyIntegrableAt k F 0) := by
  refine ⟨fatCantorPhi, fatCantorG, fatCantorF, fun _ ↦ 1, fatCantorI, ?_⟩
  have hΦ0 : fatCantorPhi 0 = 0 := by
    ext i; fin_cases i <;> simp [fatCantorPhi, (fatBump_eq_zero_iff 0).2 zero_mem_fatCantorSet]
  have hF0 : fatCantorF 0 = 0 := by
    ext i; fin_cases i <;> simp [fatCantorF, deriv_fatBump_eq_zero_of_mem zero_mem_fatCantorSet]
  have hG0 : fatCantorG 0 ≠ 0 := by
    intro h; have h1 := congrFun h 1; simp [fatCantorG] at h1
  have hG_cd : ContDiff ℝ (⊤ : ℕ∞) fatCantorG := by
    rw [contDiff_pi]; intro i; fin_cases i <;> exact contDiff_const
  have hI_cd : ContDiff ℝ (⊤ : ℕ∞) fatCantorI := contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0
  have hgradI : ∀ u : Fin 2 → ℝ, grad fatCantorI u = ![1, 0] := fun u ↦ by
    ext j
    rw [grad_apply, partialDeriv_apply]
    have hfd : HasFDerivAt fatCantorI
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) u :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt
    rw [hfd.fderiv]; fin_cases j <;> simp
  have hI_fi : IsFirstIntegralOn (⊤ : ℕ∞) fatCantorG fatCantorI Set.univ := by
    rw [isFirstIntegralOn_pi_iff]
    refine ⟨by norm_num, hI_cd.contDiffOn,
      isLocallyNonconstantOn_of_grad_ne_zero_dense subset_closure fun u _ hz ↦ ?_,
      fun u _ ↦ ?_⟩
    · have h0 := congrFun hz 0; rw [hgradI u] at h0; simp at h0
    · rw [hgradI u]; simp [fatCantorG, dotProduct, Fin.sum_univ_two]
  have hI_ind : IsFunctionallyIndependentOn ![fatCantorI] Set.univ := by
    rw [isFunctionallyIndependentOn_pi_iff]
    refine ⟨Set.univ, isFullMeasureOpenOn_self isOpen_univ, fun u _ ↦ ?_⟩
    rw [linearIndependent_unique_iff, default, Matrix.cons_val_fin_one]
    intro hz; have h0 := congrFun hz 0; rw [hgradI u] at h0; simp at h0
  refine ⟨hΦ0, hF0, hG0, fun _ ↦ one_ne_zero, contDiff_fatCantorPhi, hG_cd, contDiff_fatCantorF,
    preservesDimensionOn_fatCantorPhi, fun x ↦ by rw [one_smul, adjugate_fatCantorPhi_mulVec],
    hI_fi, hI_ind, ?_, ?_⟩
  · intro Ω hΩ h0Ω hind
    rw [isFunctionallyIndependentOn_pi_iff] at hind
    obtain ⟨W, hW, hWli⟩ := hind
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ 0 h0Ω
    let A : Set ℝ := fatCantorSet ∩ Set.Ioo (-δ) δ
    let S : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ A
    have hS_sub : S ⊆ Ω := fun z hz ↦ by
      refine hball ?_
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro i
      have hi := (hz i (mem_univ i)).2
      simp only [Pi.zero_apply, Real.dist_eq, sub_zero, abs_lt]
      exact hi
    have hS_diff : S ⊆ Ω \ W := by
      intro z hz
      refine ⟨hS_sub hz, fun hzW ↦ ?_⟩
      have hli := hWli z hzW
      rw [linearIndependent_unique_iff, default, Matrix.cons_val_fin_one] at hli
      apply hli
      ext j
      rw [grad_apply]
      change partialDeriv j (fun y ↦ fatCantorPhi y 0) z = 0
      rw [partialDeriv_fatCantorPhi_0 j z]
      fin_cases j
      · exact deriv_fatBump_eq_zero_of_mem (hz 0 (mem_univ 0)).1
      · exact deriv_fatBump_eq_zero_of_mem (hz 1 (mem_univ 1)).1
    have hS_pos : 0 < volume S := by
      have hA_pos : 0 < (volume : Measure ℝ) A := volume_fatCantorSet_inter_Ioo_pos hδ
      rw [show S = Set.pi Set.univ fun _ : Fin 2 ↦ A from rfl, volume_pi_pi]
      simp only [Fin.prod_univ_two]
      exact ENNReal.mul_pos hA_pos.ne' hA_pos.ne'
    exact hS_pos.ne' (measure_mono_null hS_diff hW.measure_diff_eq_zero)
  · intro k hk hci
    have hci1 : IsLocallyCompletelyIntegrableAt 1 fatCantorF 0 := hci.of_le le_rfl hk
    obtain ⟨Ω, hΩ, h0Ω, H, hH_fi, hH_ind⟩ := hci1
    rw [isFunctionallyIndependentOn_pi_iff] at hH_ind
    obtain ⟨W, hW, hWli⟩ := hH_ind
    have hrank : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by simp
    let j0 : Fin (Module.finrank ℝ (Fin 2 → ℝ) - 1) := ⟨0, by rw [hrank]; decide⟩
    have hH0_fi := isFirstIntegralOn_pi_iff.mp (hH_fi j0)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ 0 h0Ω
    have hΩ_sub : ∀ z : Fin 2 → ℝ, z 0 ∈ Set.Ioo (-δ) δ → z 1 ∈ Set.Ioo (-δ) δ → z ∈ Ω := by
      intro z hz0 hz1
      refine hball ?_
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro i; fin_cases i
      · simp only [Pi.zero_apply, Real.dist_eq, sub_zero, abs_lt]; exact hz0
      · simp only [Pi.zero_apply, Real.dist_eq, sub_zero, abs_lt]; exact hz1
    have hH0_orth : ∀ z ∈ Ω,
        fderiv ℝ (H j0) z (Pi.single 0 1) * (-deriv fatBump (z 1)) +
          fderiv ℝ (H j0) z (Pi.single 1 1) * deriv fatBump (z 0) = 0 := fun z hz ↦ by
      have horth := hH0_fi.2.2.2 z hz
      simp only [dotProduct, Fin.sum_univ_two, grad_apply, partialDeriv_apply, fatCantorF,
        Matrix.cons_val_zero, Matrix.cons_val_one] at horth
      exact horth
    have hpd0 : ∀ x ∈ fatCantorSet ∩ Set.Ioo (-δ) δ, ∀ y ∈ fatCantorSet ∩ Set.Ioo (-δ) δ,
        fderiv ℝ (H j0) ![x, y] (Pi.single 0 1) = 0 :=
      fatCantor_partialDeriv_zero_vanish hΩ hΩ_sub hH0_fi.2.1 hH0_orth
    let Ω_flip : Set (Fin 2 → ℝ) := {z : Fin 2 → ℝ | ![z 1, z 0] ∈ Ω}
    let H_flip : (Fin 2 → ℝ) → ℝ := fun z ↦ H j0 ![z 1, z 0]
    have hswap_cont : Continuous (fun z : Fin 2 → ℝ ↦ (![z 1, z 0] : Fin 2 → ℝ)) := by
      rw [continuous_pi_iff]; intro i; fin_cases i <;> exact continuous_apply _
    have hΩ_flip_open : IsOpen Ω_flip := hΩ.preimage hswap_cont
    have hΩ_flip_sub : ∀ z : Fin 2 → ℝ,
        z 0 ∈ Set.Ioo (-δ) δ → z 1 ∈ Set.Ioo (-δ) δ → z ∈ Ω_flip :=
      fun z hz0 hz1 ↦ hΩ_sub ![z 1, z 0] hz1 hz0
    have hH_flip_cont : ContDiffOn ℝ 1 H_flip Ω_flip := by
      have hswap_cd : ContDiff ℝ 1 (fun z : Fin 2 → ℝ ↦ (![z 1, z 0] : Fin 2 → ℝ)) := by
        rw [contDiff_pi]; intro i; fin_cases i <;> exact contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) _
      exact hH0_fi.2.1.comp hswap_cd.contDiffOn (fun _ hz ↦ hz)
    have hpd_flip_eq : ∀ z ∈ Ω_flip,
        fderiv ℝ H_flip z (Pi.single 0 1) = fderiv ℝ (H j0) ![z 1, z 0] (Pi.single 1 1) ∧
          fderiv ℝ H_flip z (Pi.single 1 1) = fderiv ℝ (H j0) ![z 1, z 0] (Pi.single 0 1) := by
      intro z hz
      let L : (Fin 2 → ℝ) →L[ℝ] Fin 2 → ℝ :=
        ContinuousLinearMap.pi ![ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1,
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0]
      have hL_apply : ∀ w : Fin 2 → ℝ, L w = ![w 1, w 0] := fun w ↦ by
        ext i; fin_cases i <;> rfl
      have hH_diff : DifferentiableAt ℝ (H j0) (L z) := by
        rw [hL_apply]
        exact (hH0_fi.2.1.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hz)
      have hfderiv : fderiv ℝ H_flip z = (fderiv ℝ (H j0) ![z 1, z 0]).comp L := by
        have hcomp := (hH_diff.hasFDerivAt.comp z L.hasFDerivAt).fderiv
        have hfun : H_flip = H j0 ∘ L := funext fun w ↦ by simp [H_flip, hL_apply w]
        rw [hL_apply] at hcomp
        rw [hfun]
        exact hcomp
      constructor
      · rw [hfderiv, ContinuousLinearMap.comp_apply]
        congr 1; rw [hL_apply]; ext i; fin_cases i <;> simp
      · rw [hfderiv, ContinuousLinearMap.comp_apply]
        congr 1; rw [hL_apply]; ext i; fin_cases i <;> simp
    have hH_flip_orth : ∀ z ∈ Ω_flip,
        fderiv ℝ H_flip z (Pi.single 0 1) * (-deriv fatBump (z 1)) +
          fderiv ℝ H_flip z (Pi.single 1 1) * deriv fatBump (z 0) = 0 := by
      intro z hz
      have horth := hH0_orth ![z 1, z 0] hz
      obtain ⟨h0, h1⟩ := hpd_flip_eq z hz
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at horth
      rw [h0, h1]
      linarith
    have hpd1_flip := fatCantor_partialDeriv_zero_vanish hΩ_flip_open hΩ_flip_sub
      hH_flip_cont hH_flip_orth
    let A : Set ℝ := fatCantorSet ∩ Set.Ioo (-δ) δ
    let S : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ A
    have hS_sub : S ⊆ Ω := fun z hz ↦ hΩ_sub z (hz 0 (mem_univ 0)).2 (hz 1 (mem_univ 1)).2
    have hS_diff : S ⊆ Ω \ W := by
      intro z hz
      refine ⟨hS_sub hz, fun hzW ↦ ?_⟩
      have hne := (hWli z hzW).ne_zero j0
      apply hne
      ext j
      rw [grad_apply, partialDeriv_apply]
      change fderiv ℝ (H j0) z (Pi.single j 1) = 0
      have hz_eq : z = ![z 0, z 1] := by ext i; fin_cases i <;> rfl
      fin_cases j
      · rw [hz_eq]; exact hpd0 (z 0) (hz 0 (mem_univ 0)) (z 1) (hz 1 (mem_univ 1))
      · change fderiv ℝ (H j0) z (Pi.single 1 1) = 0
        have hz_flip : ![z 1, z 0] ∈ Ω_flip := by
          change ![z 0, z 1] ∈ Ω; rw [← hz_eq]; exact hS_sub hz
        have h0_flip := (hpd_flip_eq ![z 1, z 0] hz_flip).1
        have hz_back : ![![z 1, z 0] 1, ![z 1, z 0] 0] = z := by
          ext i; fin_cases i <;> rfl
        rw [hz_back] at h0_flip
        rw [← h0_flip]
        exact hpd1_flip (z 1) (hz 1 (mem_univ 1)) (z 0) (hz 0 (mem_univ 0))
    have hS_pos : 0 < volume S := by
      have hA_pos : 0 < (volume : Measure ℝ) A := volume_fatCantorSet_inter_Ioo_pos hδ
      rw [show S = Set.pi Set.univ fun _ : Fin 2 ↦ A from rfl, volume_pi_pi]
      simp only [Fin.prod_univ_two]
      exact ENNReal.mul_pos hA_pos.ne' hA_pos.ne'
    exact hS_pos.ne' (measure_mono_null hS_diff hW.measure_diff_eq_zero)

end TheoremOne

/-! ### Remark 1 (lines 273–279) -/

section RemarkOne

private lemma not_preservesDimensionOn_of_coord_relation {n : ℕ}
    {Φ : (Fin n → ℝ) → Fin n → ℝ} (i : Fin n) {P : (Fin n → ℝ) → Prop}
    (hP : ∀ x : Fin n → ℝ, P (Φ x))
    (hpert : ∀ (y : Fin n → ℝ) (ε : ℝ), P y → ε ≠ 0 →
      ¬ P (Function.update y i (y i + ε))) :
    ¬ PreservesDimensionOn Φ Set.univ := by
  intro hpres
  rw [preservesDimensionOn_iff] at hpres
  obtain ⟨y, hy⟩ := hpres Set.univ Subset.rfl isOpen_univ univ_nonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  obtain ⟨x, _, rfl⟩ := interior_subset hy
  let y' : Fin n → ℝ := Function.update (Φ x) i (Φ x i + r / 2)
  have hy'_ball : y' ∈ Metric.ball (Φ x) r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [y', Function.update_self, Real.dist_eq, add_sub_cancel_left,
        abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    · simp only [y', Function.update_of_ne hji, dist_self]
      exact hr
  have hy'_img : y' ∈ Φ '' Set.univ := interior_subset (hball hy'_ball)
  obtain ⟨x', _, hx'⟩ := hy'_img
  have hPx' : P y' := hx' ▸ hP x'
  exact hpert (Φ x) (r / 2) (hP x) (half_pos hr).ne' hPx'

private lemma grad_remarkOne_I (u : Fin 2 → ℝ) :
    grad (fun w : Fin 2 → ℝ ↦ w 0 ^ 2 + w 1) u = ![2 * u 0, 1] := by
  have hfun : (fun w : Fin 2 → ℝ ↦ w 0 ^ 2 + w 1) = fun w ↦ w 0 * w 0 + w 1 :=
    funext fun w ↦ by ring
  ext i
  rw [grad_apply, hfun, partialDeriv_add i (by fun_prop) (by fun_prop),
    partialDeriv_mul i (by fun_prop) (by fun_prop)]
  revert i
  rw [Fin.forall_fin_two]
  refine ⟨?_, ?_⟩
  · rw [partialDeriv_coord_self, partialDeriv_coord_of_ne (by decide : (0 : Fin 2) ≠ 1)]
    simp; ring
  · rw [partialDeriv_coord_of_ne (by decide : (1 : Fin 2) ≠ 0), partialDeriv_coord_self]
    simp

private lemma remarkOne_part_i_aux_not_fi (c : ℝ)
    (F : (Fin 2 → ℝ) → Fin 2 → ℝ) {Ω : Set (Fin 2 → ℝ)}
    (hΩ : IsOpen Ω) (hΩne : Ω.Nonempty) (r : ℕ∞ω) :
    ¬ IsFirstIntegralOn r F
      ((fun u : Fin 2 → ℝ ↦ u 0 ^ 2 + u 1) ∘
        (fun x : Fin 2 → ℝ ↦ ![x 0, -(x 0 ^ 2) + c])) Ω := by
  have hcomp :
      ((fun u : Fin 2 → ℝ ↦ u 0 ^ 2 + u 1) ∘
        (fun x : Fin 2 → ℝ ↦ ![x 0, -(x 0 ^ 2) + c])) = fun _ ↦ c := by
    ext x
    simp
  rw [hcomp]
  intro hfi
  rw [isFirstIntegralOn_iff] at hfi
  exact not_isLocallyNonconstantOn_const (by simpa [hΩ.interior_eq] using hΩne) c hfi.2.2.1

private lemma remarkOne_part_i_not_preserves (c : ℝ) :
    ¬ PreservesDimensionOn (fun x : Fin 2 → ℝ ↦ ![x 0, -(x 0 ^ 2) + c]) Set.univ := by
  refine not_preservesDimensionOn_of_coord_relation (i := (1 : Fin 2))
    (P := fun y : Fin 2 → ℝ ↦ y 1 = -(y 0 ^ 2) + c)
    (fun x ↦ by simp) (fun y ε hy hε h ↦ ?_)
  simp only [Function.update_self] at h
  have hy0 : (Function.update y 1 (y 1 + ε)) 0 = y 0 :=
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1) _ _
  rw [hy0] at h
  exact hε (by linarith)

/-- **Remark 1(i) erratum witness (line 274)**: For the printed vector field
`G(u, v) = (1, 2u)` and `I(u, v) = u^2 + v`, `∇I(u, v) · G(u, v) = 4u` does not vanish
identically (at `(1, 0)` it equals `4`), so `I` is not a `C^r` first integral of `G` for any
`r : ℕ∞ω`. Meanwhile `Φ(x, y) = (x, -x^2 + k)` does not preserve dimension and `I ∘ Φ ≡ k` is not
a first integral of `F(x, y) = adj(DΦ(x, y)) G(Φ(x, y))` on any nonempty open set `Ω`. -/
theorem remarkOne_part_i_erratum (k : ℝ) :
    let Φ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ ![x 0, -(x 0 ^ 2) + k]
    let G : (Fin 2 → ℝ) → Fin 2 → ℝ := fun u ↦ ![1, 2 * u 0]
    let I : (Fin 2 → ℝ) → ℝ := fun u ↦ u 0 ^ 2 + u 1
    let F : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ (coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x)
    (∀ r : ℕ∞ω, ¬ IsFirstIntegralOn r G I Set.univ) ∧
      ¬ PreservesDimensionOn Φ Set.univ ∧
      ∀ {Ω : Set (Fin 2 → ℝ)}, IsOpen Ω → Ω.Nonempty → ∀ r : ℕ∞ω,
        ¬ IsFirstIntegralOn r F (I ∘ Φ) Ω := by
  intro Φ G I F
  refine ⟨fun r hfi ↦ ?_, remarkOne_part_i_not_preserves k,
    fun hΩ hΩne r ↦ remarkOne_part_i_aux_not_fi k F hΩ hΩne r⟩
  have hzero := (isFirstIntegralOn_pi_iff.mp hfi).2.2.2 ![1, 0] (mem_univ _)
  rw [grad_remarkOne_I] at hzero
  simp only [G, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hzero
  norm_num at hzero

/-- **Remark 1(i) repaired**: With `G(u, v) = (1, -2u)`, `I(u, v) = u^2 + v` is a `C^ω` first
integral of `G` on `Set.univ`, whereas `Φ(x, y) = (x, -x^2 + k)` does not preserve dimension on
`Set.univ` and `I ∘ Φ ≡ k` is not a `C^r` first integral of `F(x) = adj(DΦ(x)) G(Φ(x))` on any
nonempty open set `Ω`. -/
theorem remarkOne_part_i_repaired (k : ℝ) :
    let Φ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ ![x 0, -(x 0 ^ 2) + k]
    let G : (Fin 2 → ℝ) → Fin 2 → ℝ := fun u ↦ ![1, -(2 * u 0)]
    let I : (Fin 2 → ℝ) → ℝ := fun u ↦ u 0 ^ 2 + u 1
    let F : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ (coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x)
    IsFirstIntegralOn ⊤ G I Set.univ ∧
      ¬ PreservesDimensionOn Φ Set.univ ∧
      ∀ {Ω : Set (Fin 2 → ℝ)}, IsOpen Ω → Ω.Nonempty → ∀ r : ℕ∞ω,
        ¬ IsFirstIntegralOn r F (I ∘ Φ) Ω := by
  intro Φ G I F
  refine ⟨?_, remarkOne_part_i_not_preserves k,
    fun hΩ hΩne r ↦ remarkOne_part_i_aux_not_fi k F hΩ hΩne r⟩
  rw [isFirstIntegralOn_pi_iff]
  have hIcont : ContDiffOn ℝ ⊤ I Set.univ := by
    have h0 : ContDiff ℝ ⊤ (fun u : Fin 2 → ℝ ↦ u 0) :=
      contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0
    have h1 : ContDiff ℝ ⊤ (fun u : Fin 2 → ℝ ↦ u 1) :=
      contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1
    exact ((h0.pow 2).add h1).contDiffOn
  refine ⟨le_top, hIcont, ?_, fun u _ ↦ ?_⟩
  · refine isLocallyNonconstantOn_of_grad_ne_zero_dense subset_closure fun u _ hgrad ↦ ?_
    rw [grad_remarkOne_I] at hgrad
    have h1 := congrFun hgrad 1
    simp at h1
  · rw [grad_remarkOne_I]
    simp only [G, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

private lemma grad_coord_zero_fin3 (u : Fin 3 → ℝ) :
    grad (fun w : Fin 3 → ℝ ↦ w 0) u = ![1, 0, 0] := by
  rw [grad_coord]
  ext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases hi with rfl | rfl | rfl <;> simp

private lemma grad_prod_01_fin3 (u : Fin 3 → ℝ) :
    grad (fun w : Fin 3 → ℝ ↦ w 0 * w 1) u = ![u 1, u 0, 0] := by
  ext i
  rw [grad_apply, partialDeriv_mul i (by fun_prop) (by fun_prop)]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases hi with rfl | rfl | rfl
  · rw [partialDeriv_coord_self, partialDeriv_coord_of_ne (by decide : (0 : Fin 3) ≠ 1)]
    simp
  · rw [partialDeriv_coord_of_ne (by decide : (1 : Fin 3) ≠ 0), partialDeriv_coord_self]
    simp
  · rw [partialDeriv_coord_of_ne (by decide : (2 : Fin 3) ≠ 0),
      partialDeriv_coord_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    simp

private lemma grad_prod_12_fin3 (u : Fin 3 → ℝ) :
    grad (fun w : Fin 3 → ℝ ↦ w 1 * w 2) u = ![0, u 2, u 1] := by
  ext i
  rw [grad_apply, partialDeriv_mul i (by fun_prop) (by fun_prop)]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases hi with rfl | rfl | rfl
  · rw [partialDeriv_coord_of_ne (by decide : (0 : Fin 3) ≠ 1),
      partialDeriv_coord_of_ne (by decide : (0 : Fin 3) ≠ 2)]
    simp
  · rw [partialDeriv_coord_self, partialDeriv_coord_of_ne (by decide : (1 : Fin 3) ≠ 2)]
    simp
  · rw [partialDeriv_coord_of_ne (by decide : (2 : Fin 3) ≠ 1), partialDeriv_coord_self]
    simp

/-- **Remark 1(ii) erratum witness (lines 276–279)**: For `G(u, v, w) = (0, v, -w)`,
`Φ(x, y, z) = (y z, y, z)`, `I₁(u, v, w) = u`, and the printed `I₂(u, v, w) = u v`:
1. `grad I₂ ![1, 1, 1] ⬝ᵥ G ![1, 1, 1] = 1 ≠ 0`, so `¬ IsFirstIntegralOn 1 G I₂ Set.univ`;
2. `(I₂ ∘ Φ) ![1, 2, 1] = 4 ≠ 2 = (I₁ ∘ Φ) ![1, 2, 1]`, so `I₂ ∘ Φ ≠ I₁ ∘ Φ`. -/
theorem remarkOne_part_ii_erratum :
    let Φ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x ↦ ![x 1 * x 2, x 1, x 2]
    let G : (Fin 3 → ℝ) → Fin 3 → ℝ := fun u ↦ ![0, u 1, -u 2]
    let I₁ : (Fin 3 → ℝ) → ℝ := fun u ↦ u 0
    let I₂ : (Fin 3 → ℝ) → ℝ := fun u ↦ u 0 * u 1
    dotProduct (grad I₂ ![1, 1, 1]) (G ![1, 1, 1]) = 1 ∧
      ¬ IsFirstIntegralOn 1 G I₂ Set.univ ∧
      (I₂ ∘ Φ) ![1, 2, 1] ≠ (I₁ ∘ Φ) ![1, 2, 1] ∧
      I₂ ∘ Φ ≠ I₁ ∘ Φ := by
  intro Φ G I₁ I₂
  have hdot : dotProduct (grad I₂ ![1, 1, 1]) (G ![1, 1, 1]) = 1 := by
    rw [grad_prod_01_fin3]
    simp [G, dotProduct, Fin.sum_univ_three]
  refine ⟨hdot, fun hfi ↦ ?_, ?_, fun heq ↦ ?_⟩
  · have hzero := (isFirstIntegralOn_pi_iff.mp hfi).2.2.2 ![1, 1, 1] (mem_univ _)
    rw [hdot] at hzero
    exact one_ne_zero hzero
  · simp [I₂, I₁, Φ]
  · have hval := congrFun heq ![1, 2, 1]
    simp [I₂, I₁, Φ] at hval

/-- **Remark 1(ii) repaired**: With `G(u, v, w) = (0, v, -w)`, `Φ(x, y, z) = (y z, y, z)`,
`I₁(u, v, w) = u`, and `I₂(u, v, w) = v w`, both `I₁` and `I₂` are polynomial first integrals of
`G` and are functionally independent on `Set.univ`; `Φ` does not preserve dimension on `Set.univ`;
`I₁ ∘ Φ = I₂ ∘ Φ`; both `I₁ ∘ Φ` and `I₂ ∘ Φ` are `C^ω` first integrals of
`F(x) = adj(DΦ(x)) G(Φ(x))`; and `![I₁ ∘ Φ, I₂ ∘ Φ]` is not functionally independent on
`Set.univ`. -/
theorem remarkOne_part_ii_repaired :
    let Φ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x ↦ ![x 1 * x 2, x 1, x 2]
    let G : (Fin 3 → ℝ) → Fin 3 → ℝ := fun u ↦ ![0, u 1, -u 2]
    let P₁ : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 0
    let P₂ : MvPolynomial (Fin 3) ℝ := MvPolynomial.X 1 * MvPolynomial.X 2
    let I₁ : (Fin 3 → ℝ) → ℝ := fun u ↦ u 0
    let I₂ : (Fin 3 → ℝ) → ℝ := fun u ↦ u 1 * u 2
    let F : (Fin 3 → ℝ) → Fin 3 → ℝ := fun x ↦ (coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x)
    IsPolynomiallyFirstIntegralOn G P₁ Set.univ ∧
      IsPolynomiallyFirstIntegralOn G P₂ Set.univ ∧
      IsFunctionallyIndependentOn ![I₁, I₂] Set.univ ∧
      ¬ PreservesDimensionOn Φ Set.univ ∧
      I₁ ∘ Φ = I₂ ∘ Φ ∧
      IsFirstIntegralOn ⊤ F (I₁ ∘ Φ) Set.univ ∧
      IsFirstIntegralOn ⊤ F (I₂ ∘ Φ) Set.univ ∧
      ¬ IsFunctionallyIndependentOn ![I₁ ∘ Φ, I₂ ∘ Φ] Set.univ := by
  intro Φ G P₁ P₂ I₁ I₂ F
  have hP₁_eq : (fun u : Fin 3 → ℝ ↦ MvPolynomial.eval u P₁) = I₁ := by
    ext u
    simp [P₁, I₁]
  have hP₂_eq : (fun u : Fin 3 → ℝ ↦ MvPolynomial.eval u P₂) = I₂ := by
    ext u
    simp [P₂, I₂]
  have hW_full : IsFullMeasureOpenOn {u : Fin 3 → ℝ | u 1 ≠ 0} Set.univ := by
    refine ⟨isOpen_ne.preimage (continuous_apply 1), subset_univ _, ?_⟩
    have hdiff : Set.univ \ {u : Fin 3 → ℝ | u 1 ≠ 0} = {u : Fin 3 → ℝ | u 1 = 0} := by
      ext u
      simp
    rw [hdiff]
    have hAn : AnalyticOnNhd ℝ (fun u : Fin 3 → ℝ ↦ u 1) Set.univ := fun u _ ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).analyticAt u
    simpa using hAn.volume_setOf_eq_zero_pi isPreconnected_univ
      ⟨![0, 1, 0], mem_univ _, one_ne_zero⟩
  have hI_ind : IsFunctionallyIndependentOn ![I₁, I₂] Set.univ := by
    rw [isFunctionallyIndependentOn_pi_iff]
    refine ⟨{u : Fin 3 → ℝ | u 1 ≠ 0}, hW_full, fun u hu ↦ ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, I₁, I₂] at hc
    rw [grad_coord_zero_fin3, grad_prod_12_fin3] at hc
    have hc0 : c 0 = 0 := by
      simpa using congrFun hc 0
    have hc1 : c 1 = 0 := by
      have h2 : c 1 * u 1 = 0 := by
        simpa using congrFun hc 2
      exact (mul_eq_zero.mp h2).resolve_right hu
    revert j
    rw [Fin.forall_fin_two]
    exact ⟨hc0, hc1⟩
  have hP₁_fi : IsPolynomiallyFirstIntegralOn G P₁ Set.univ := by
    rw [isPolynomiallyFirstIntegralOn_iff_grad, hP₁_eq]
    refine ⟨hI_ind.isLocallyNonconstantOn isOpen_univ 0, fun u _ ↦ ?_⟩
    rw [grad_coord_zero_fin3]
    simp [G, dotProduct, Fin.sum_univ_three]
  have hP₂_fi : IsPolynomiallyFirstIntegralOn G P₂ Set.univ := by
    rw [isPolynomiallyFirstIntegralOn_iff_grad, hP₂_eq]
    refine ⟨hI_ind.isLocallyNonconstantOn isOpen_univ 1, fun u _ ↦ ?_⟩
    rw [grad_prod_12_fin3]
    simp [G, dotProduct, Fin.sum_univ_three]
    ring
  have hnot_pres : ¬ PreservesDimensionOn Φ Set.univ := by
    refine not_preservesDimensionOn_of_coord_relation (i := (0 : Fin 3))
      (P := fun y : Fin 3 → ℝ ↦ y 0 = y 1 * y 2)
      (fun x ↦ by simp [Φ]) (fun y ε hy hε h ↦ ?_)
    simp only [Function.update_self] at h
    have hy1 : (Function.update y 0 (y 0 + ε)) 1 = y 1 :=
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0) _ _
    have hy2 : (Function.update y 0 (y 0 + ε)) 2 = y 2 :=
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0) _ _
    rw [hy1, hy2] at h
    exact hε (by linarith)
  have hcomp_eq : I₁ ∘ Φ = I₂ ∘ Φ := by
    ext x
    simp [I₁, I₂, Φ]
  have hcomp1 : I₁ ∘ Φ = I₂ := by
    ext x
    simp [I₁, I₂, Φ]
  have hFI₁ : IsFirstIntegralOn ⊤ F (I₁ ∘ Φ) Set.univ := by
    rw [isFirstIntegralOn_pi_iff]
    have hP₂_cont : ContDiffOn ℝ ⊤ I₂ Set.univ := by
      simpa only [hP₂_eq] using (contDiff_mvPolynomial_eval P₂).contDiffOn
    have hI₁_fi : IsFirstIntegralOn ⊤ G I₁ Set.univ := by
      simpa only [hP₁_eq] using hP₁_fi.isFirstIntegralOn le_top
    have hΦ_diff : Differentiable ℝ Φ := by
      have hΦ_cont : ContDiff ℝ ⊤ Φ := by
        rw [contDiff_pi]
        intro i
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
        rcases hi with rfl | rfl | rfl
        · exact (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).mul
            (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2)
        · exact contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1
        · exact contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2
      exact hΦ_cont.differentiable (by norm_num)
    refine ⟨le_top, hcomp1 ▸ hP₂_cont,
      hcomp1 ▸ hI_ind.isLocallyNonconstantOn isOpen_univ 1, fun x _ ↦ ?_⟩
    have hI₁_diff : DifferentiableAt ℝ I₁ (Φ x) :=
      hI₁_fi.differentiableOn.differentiableAt (isOpen_univ.mem_nhds (mem_univ _))
    have hI₁_orth : dotProduct (grad I₁ (Φ x)) (G (Φ x)) = 0 :=
      (isFirstIntegralOn_pi_iff.mp hI₁_fi).2.2.2 (Φ x) (mem_univ _)
    change dotProduct (grad (I₁ ∘ Φ) x) ((coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x)) = 0
    rw [dotProduct_grad_comp_adjugate_mulVec hI₁_diff (hΦ_diff x), hI₁_orth, mul_zero]
  have hFI₂ : IsFirstIntegralOn ⊤ F (I₂ ∘ Φ) Set.univ := hcomp_eq ▸ hFI₁
  have hnot_ind : ¬ IsFunctionallyIndependentOn ![I₁ ∘ Φ, I₂ ∘ Φ] Set.univ := by
    rintro ⟨W, hW, hli⟩
    have hWne : W.Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      subst hemp
      have hzero : volume (Set.univ : Set (Fin 3 → ℝ)) = 0 := by
        simpa using hW.measure_diff_eq_zero
      have hpos : 0 < volume (Set.univ : Set (Fin 3 → ℝ)) :=
        isOpen_univ.measure_pos volume univ_nonempty
      exact hpos.ne' hzero
    obtain ⟨x, hxW⟩ := hWne
    have heq_fderiv :
        fderiv ℝ (![I₁ ∘ Φ, I₂ ∘ Φ] 0) x = fderiv ℝ (![I₁ ∘ Φ, I₂ ∘ Φ] 1) x := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hcomp_eq]
    exact Fin.zero_ne_one ((hli x hxW).injective heq_fderiv)
  exact ⟨hP₁_fi, hP₂_fi, hI_ind, hnot_pres, hcomp_eq, hFI₁, hFI₂, hnot_ind⟩

end RemarkOne

/-! ### Remarks 2–4 and Lemma 1 (`lines 409–451`) -/

section RemarksTwoToFourAndLemmaOne

/-- **Remark 2 (, repaired via nonvanishing Jacobian)**:
If `G` is `C^β` completely integrable on an open set `Ω'`, `Φ : Ω → Ω'` is `C^α` (`1 ≤ α, β`)
on an open set `Ω` with `det(DΦ(x)) ≠ 0` on a full-measure open subset `W ⊆ Ω`, and
`F(x) = R(x) adj(DΦ(x)) G(Φ(x))` on `Ω`, then `F` is `C^(min α β)` completely integrable on
`Ω`. -/
theorem remarkTwo_repaired_det
    {n : ℕ} {α β : ℕ∞ω} (hα : 1 ≤ α) (hβ : 1 ≤ β)
    {F Φ G : (Fin n → ℝ) → Fin n → ℝ} {R : (Fin n → ℝ) → ℝ}
    {Ω Ω' W : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hG : IsCompletelyIntegrableOn β G Ω') (hΦ : ContDiffOn ℝ α Φ Ω)
    (hW : IsFullMeasureOpenOn W Ω) (hdet : ∀ x ∈ W, (coordJacobianMatrix Φ x).det ≠ 0)
    (hmap : MapsTo Φ Ω Ω')
    (hF : ∀ x ∈ Ω, F x = R x • ((coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x))) :
    IsCompletelyIntegrableOn (min α β) F Ω :=
  isCompletelyIntegrableOn_adjugate_of_det_ne_zero hα hβ hΩ hΩ' hG hΦ hW hdet hmap hF

/-- **Remark 2 (, repaired for real-analytic `Φ`)**:
If `G` is `C^β` completely integrable on an open set `Ω'`, `Φ : Ω → Ω'` is real-analytic (`C^ω`,
so `min ω β = β`) and preserves dimension on an open set `Ω`, and `F(x) = R(x) adj(DΦ(x))
G(Φ(x))` on `Ω`, then `F` is `C^β` completely integrable on `Ω`. -/
theorem remarkTwo_repaired_analytic
    {n : ℕ} {β : ℕ∞ω} (hβ : 1 ≤ β)
    {F Φ G : (Fin n → ℝ) → Fin n → ℝ} {R : (Fin n → ℝ) → ℝ}
    {Ω Ω' : Set (Fin n → ℝ)} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (hG : IsCompletelyIntegrableOn β G Ω') (hΦ : AnalyticOnNhd ℝ Φ Ω)
    (hpres : PreservesDimensionOn Φ Ω) (hmap : MapsTo Φ Ω Ω')
    (hF : ∀ x ∈ Ω, F x = R x • ((coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x))) :
    IsCompletelyIntegrableOn β F Ω :=
  isCompletelyIntegrableOn_adjugate_of_analytic hβ hΩ hΩ' hG hΦ hpres hmap hF

/-- **Remark 3 (, repaired via nonvanishing Jacobian)**:
Theorem 1(iii) extends to arbitrary base points `p ∈ Ω`, `q ∈ Ω'` with `Φ p = q` and `G q ≠ 0`
when `det(DΦ(x)) ≠ 0` on a full-measure open subset `W ⊆ Ω`. -/
theorem remarkThree_repaired_det
    {n : ℕ} {r k : ℕ∞ω} (hr : 1 ≤ r) (hrk : r ≤ k)
    {F Φ G : (Fin n → ℝ) → Fin n → ℝ} {R : (Fin n → ℝ) → ℝ}
    {Ω Ω' W : Set (Fin n → ℝ)} {p q : Fin n → ℝ}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hp : p ∈ Ω) (hq : q ∈ Ω')
    (hΦq : Φ p = q) (hGq : G q ≠ 0)
    (hG : ContDiffOn ℝ k G Ω') (hΦ : ContDiffOn ℝ k Φ Ω)
    (hW : IsFullMeasureOpenOn W Ω) (hdet : ∀ x ∈ W, (coordJacobianMatrix Φ x).det ≠ 0)
    (hF : ∀ x ∈ Ω, F x = R x • ((coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x))) :
    IsLocallyCompletelyIntegrableAt k F p ∧ IsLocallyCompletelyIntegrableAt r F p := by
  have hk : 1 ≤ k := le_trans hr hrk
  have hci : IsLocallyCompletelyIntegrableAt k F p :=
    isLocallyCompletelyIntegrableAt_adjugate_of_det_ne_zero
      hk hΩ hΩ' hp hq hΦq hGq hG hΦ hW hdet hF
  exact ⟨hci, hci.of_le hr hrk⟩

/-- **Remark 3 (, repaired for real-analytic `Φ`)**:
Theorem 1(iii) extends to arbitrary base points `p ∈ Ω`, `q ∈ Ω'` with `Φ p = q` and `G q ≠ 0`
when `Φ` is real-analytic and preserves dimension on `Ω`. -/
theorem remarkThree_repaired_analytic
    {n : ℕ} {r k : ℕ∞ω} (hr : 1 ≤ r) (hrk : r ≤ k)
    {F Φ G : (Fin n → ℝ) → Fin n → ℝ} {R : (Fin n → ℝ) → ℝ}
    {Ω Ω' : Set (Fin n → ℝ)} {p q : Fin n → ℝ}
    (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω') (hp : p ∈ Ω) (hq : q ∈ Ω')
    (hΦq : Φ p = q) (hGq : G q ≠ 0)
    (hG : ContDiffOn ℝ k G Ω') (hΦ : AnalyticOnNhd ℝ Φ Ω)
    (hpres : PreservesDimensionOn Φ Ω)
    (hF : ∀ x ∈ Ω, F x = R x • ((coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x))) :
    IsLocallyCompletelyIntegrableAt k F p ∧ IsLocallyCompletelyIntegrableAt r F p := by
  have hk : 1 ≤ k := le_trans hr hrk
  have hci : IsLocallyCompletelyIntegrableAt k F p :=
    isLocallyCompletelyIntegrableAt_adjugate_of_analytic
      hk hΩ hΩ' hp hq hΦq hGq hG hΦ hpres hF
  exact ⟨hci, hci.of_le hr hrk⟩

/-- **Remark 4 (global complete integrability via nonvanishing Jacobian)**: If `G` is `C^k`
completely integrable on all of `ℝ^n`, `Φ` is `C^k` on `ℝ^n` with `det(DΦ(x)) ≠ 0` on a
full-measure open subset `W ⊆ ℝ^n`, and `F(x) = R(x) adj(DΦ(x)) G(Φ(x))` everywhere, then `F` is
globally `C^k` completely integrable on `Set.univ`. -/
theorem remarkFour_global_det
    {n : ℕ} {k : ℕ∞ω} (hk : 1 ≤ k)
    {F Φ G : (Fin n → ℝ) → Fin n → ℝ} {R : (Fin n → ℝ) → ℝ}
    {W : Set (Fin n → ℝ)}
    (hG : IsCompletelyIntegrableOn k G Set.univ) (hΦ : ContDiffOn ℝ k Φ Set.univ)
    (hW : IsFullMeasureOpenOn W Set.univ)
    (hdet : ∀ x ∈ W, (coordJacobianMatrix Φ x).det ≠ 0)
    (hF : ∀ x, F x = R x • ((coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x))) :
    IsCompletelyIntegrableOn k F Set.univ := by
  have hmin : min k k = k := min_self k
  exact hmin ▸ isCompletelyIntegrableOn_adjugate_of_det_ne_zero
    hk hk isOpen_univ isOpen_univ hG hΦ hW hdet (mapsTo_univ _ _) fun x _ ↦ hF x

/-- **Remark 4 (global complete integrability for real-analytic `Φ`)**: If `G` is `C^k`
completely integrable on `ℝ^n`, `Φ` is real-analytic and preserves dimension on `ℝ^n`, and
`F(x) = R(x) adj(DΦ(x)) G(Φ(x))` everywhere, then `F` is globally `C^k` completely integrable on
`Set.univ`. -/
theorem remarkFour_global_analytic
    {n : ℕ} {k : ℕ∞ω} (hk : 1 ≤ k)
    {F Φ G : (Fin n → ℝ) → Fin n → ℝ} {R : (Fin n → ℝ) → ℝ}
    (hG : IsCompletelyIntegrableOn k G Set.univ) (hΦ : AnalyticOnNhd ℝ Φ Set.univ)
    (hpres : PreservesDimensionOn Φ Set.univ)
    (hF : ∀ x, F x = R x • ((coordJacobianMatrix Φ x).adjugate *ᵥ G (Φ x))) :
    IsCompletelyIntegrableOn k F Set.univ :=
  isCompletelyIntegrableOn_adjugate_of_analytic
    hk isOpen_univ isOpen_univ hG hΦ hpres (mapsTo_univ _ _) fun x _ ↦ hF x

/-- **Lemma 1 (, lines 443–451)**: If `Φ` is `C^k` (`1 ≤ k`) on
`Ω` and `det(DΦ(x)) ≠ 0` on a full-measure open subset `W ⊆ Ω`, then `Φ` preserves dimension on
`Ω`. -/
theorem lemmaOne_preservesDimensionOn
    {n : ℕ} {k : ℕ∞ω} (hk : 1 ≤ k) {Φ : (Fin n → ℝ) → Fin n → ℝ} {Ω W : Set (Fin n → ℝ)}
    (hΦ : ContDiffOn ℝ k Φ Ω) (hW : IsFullMeasureOpenOn W Ω)
    (hdet : ∀ x ∈ W, (coordJacobianMatrix Φ x).det ≠ 0) :
    PreservesDimensionOn Φ Ω :=
  preservesDimensionOn_of_det_coordJacobianMatrix_ne_zero hk hΦ hW hdet

end RemarksTwoToFourAndLemmaOne

/-! ### Corollary 1, Remark 5, and Corollary 2 (`lines 467–503`, `849–872`) -/

section CorollariesAndRemarkFive

private lemma contDiffOn_fin_two {k : ℕ∞ω} {f₀ f₁ : (Fin 2 → ℝ) → ℝ} {s : Set (Fin 2 → ℝ)}
    (h₀ : ContDiffOn ℝ k f₀ s) (h₁ : ContDiffOn ℝ k f₁ s) :
    ContDiffOn ℝ k (fun x ↦ ![f₀ x, f₁ x]) s := by
  rw [contDiffOn_pi]
  intro i
  fin_cases i
  · exact h₀
  · exact h₁

private lemma fin_two_ne_zero_of_sq_add {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) :
    (![a, b] : Fin 2 → ℝ) ≠ 0 := by
  intro hvec
  have ha : a = 0 := by simpa using congrFun hvec 0
  have hb : b = 0 := by simpa using congrFun hvec 1
  apply h
  simp [ha, hb]

private lemma contDiffOn_fin_three {k : ℕ∞ω} {f₀ f₁ f₂ : (Fin 3 → ℝ) → ℝ}
    {s : Set (Fin 3 → ℝ)} (h₀ : ContDiffOn ℝ k f₀ s) (h₁ : ContDiffOn ℝ k f₁ s)
    (h₂ : ContDiffOn ℝ k f₂ s) : ContDiffOn ℝ k (fun x ↦ ![f₀ x, f₁ x, f₂ x]) s := by
  rw [contDiffOn_pi]
  intro i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  rcases hi with rfl | rfl | rfl
  · exact h₀
  · exact h₁
  · exact h₂

private lemma fin_three_ne_zero_of_sq_add {a b c : ℝ} (h : a ^ 2 + b ^ 2 + c ^ 2 ≠ 0) :
    (![a, b, c] : Fin 3 → ℝ) ≠ 0 := by
  intro hvec
  have ha : a = 0 := by simpa using congrFun hvec 0
  have hb : b = 0 := by simpa using congrFun hvec 1
  have hc : c = 0 := by simpa using congrFun hvec 2
  apply h
  simp [ha, hb, hc]

/-- **Corollary 1 coordinate formula (Eq. (5))**: For `Φ = (φ, ψ)` and
`G = (f, g)`, `R(x) adj(DΦ(x)) G(Φ(x))` agrees with the explicit `2 × 2` cofactor system in
Eq. (5). -/
theorem corollaryOne_planar_formula (φ ψ f g R : (Fin 2 → ℝ) → ℝ) (x : Fin 2 → ℝ) :
    R x • ((coordJacobianMatrix (fun y ↦ ![φ y, ψ y]) x).adjugate *ᵥ
        ![f ![φ x, ψ x], g ![φ x, ψ x]]) =
      R x • ![partialDeriv 1 ψ x * f ![φ x, ψ x] - partialDeriv 1 φ x * g ![φ x, ψ x],
        -(partialDeriv 0 ψ x * f ![φ x, ψ x]) + partialDeriv 0 φ x * g ![φ x, ψ x]] := by
  have hmat := adjugate_coordJacobianMatrix_two_mulVec
    (fun y ↦ ![φ y, ψ y]) (fun u ↦ ![f u, g u]) x
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hmat
  rw [hmat]

/-- **Corollary 1 (Eq. (5), repaired via nonvanishing Jacobian)**:
If `φ, ψ, f, g` are `C^k` near `0` (`1 ≤ r ≤ k`), `φ 0 = 0`, `ψ 0 = 0`, `f 0 ^ 2 + g 0 ^ 2 ≠ 0`,
and `det(D(φ, ψ)) ≠ 0` on a full-measure open subset `W ⊆ Ω`, then the planar system (5)
is locally `C^r` integrable at `0`. -/
theorem corollaryOne_planar_repaired_det
    {r k : ℕ∞ω} (hr : 1 ≤ r) (hrk : r ≤ k)
    {F : (Fin 2 → ℝ) → Fin 2 → ℝ} {φ ψ f g R : (Fin 2 → ℝ) → ℝ}
    {Ω Ω' W : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (h0 : (0 : Fin 2 → ℝ) ∈ Ω) (h0' : (0 : Fin 2 → ℝ) ∈ Ω')
    (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = 0) (hfg0 : f 0 ^ 2 + g 0 ^ 2 ≠ 0)
    (hφ : ContDiffOn ℝ k φ Ω) (hψ : ContDiffOn ℝ k ψ Ω)
    (hf : ContDiffOn ℝ k f Ω') (hg : ContDiffOn ℝ k g Ω')
    (hW : IsFullMeasureOpenOn W Ω)
    (hdet : ∀ x ∈ W, (coordJacobianMatrix (fun y ↦ ![φ y, ψ y]) x).det ≠ 0)
    (hF : ∀ x ∈ Ω, F x = R x •
      ![partialDeriv 1 ψ x * f ![φ x, ψ x] - partialDeriv 1 φ x * g ![φ x, ψ x],
        -(partialDeriv 0 ψ x * f ![φ x, ψ x]) + partialDeriv 0 φ x * g ![φ x, ψ x]]) :
    IsLocallyCompletelyIntegrableAt r F 0 := by
  let Φ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y ↦ ![φ y, ψ y]
  have hΦ0 : Φ 0 = 0 := by ext i; fin_cases i <;> simp [Φ, hφ0, hψ0]
  refine isLocallyCompletelyIntegrableAt_adjugate_two (R := R) hr hrk hΩ hΩ' h0 h0' hΦ0
    (fin_two_ne_zero_of_sq_add hfg0) (contDiffOn_fin_two hf hg) (contDiffOn_fin_two hφ hψ)
    hW hdet fun x hx ↦ ?_
  rw [hF x hx, ← corollaryOne_planar_formula]

/-- **Corollary 1 (Eq. (5), repaired for real-analytic `(φ, ψ)`)**:
If `φ, ψ` are real-analytic and `(φ, ψ)` preserves dimension on `Ω`, `f, g` are `C^k` near `0`
(`1 ≤ r ≤ k`), `φ 0 = 0`, `ψ 0 = 0`, and `f 0 ^ 2 + g 0 ^ 2 ≠ 0`, then the planar system (5)
is locally `C^r` integrable at `0`. -/
theorem corollaryOne_planar_repaired_analytic
    {r k : ℕ∞ω} (hr : 1 ≤ r) (hrk : r ≤ k)
    {F : (Fin 2 → ℝ) → Fin 2 → ℝ} {φ ψ f g R : (Fin 2 → ℝ) → ℝ}
    {Ω Ω' : Set (Fin 2 → ℝ)} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (h0 : (0 : Fin 2 → ℝ) ∈ Ω) (h0' : (0 : Fin 2 → ℝ) ∈ Ω')
    (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = 0) (hfg0 : f 0 ^ 2 + g 0 ^ 2 ≠ 0)
    (hφ : AnalyticOnNhd ℝ φ Ω) (hψ : AnalyticOnNhd ℝ ψ Ω)
    (hf : ContDiffOn ℝ k f Ω') (hg : ContDiffOn ℝ k g Ω')
    (hpres : PreservesDimensionOn (fun y ↦ ![φ y, ψ y]) Ω)
    (hF : ∀ x ∈ Ω, F x = R x •
      ![partialDeriv 1 ψ x * f ![φ x, ψ x] - partialDeriv 1 φ x * g ![φ x, ψ x],
        -(partialDeriv 0 ψ x * f ![φ x, ψ x]) + partialDeriv 0 φ x * g ![φ x, ψ x]]) :
    IsLocallyCompletelyIntegrableAt r F 0 := by
  let Φ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun y ↦ ![φ y, ψ y]
  have hΦ : AnalyticOnNhd ℝ Φ Ω := fun x hx ↦ AnalyticAt.pi fun i ↦ by
    fin_cases i
    · exact hφ x hx
    · exact hψ x hx
  have hΦ0 : Φ 0 = 0 := by ext i; fin_cases i <;> simp [Φ, hφ0, hψ0]
  have hci : IsLocallyCompletelyIntegrableAt k F 0 :=
    isLocallyCompletelyIntegrableAt_adjugate_of_analytic (le_trans hr hrk) hΩ hΩ' h0 h0' hΦ0
      (fin_two_ne_zero_of_sq_add hfg0) (contDiffOn_fin_two hf hg) hΦ hpres
      fun x hx ↦ by rw [hF x hx, ← corollaryOne_planar_formula]
  exact hci.of_le hr hrk

/-- The planar differential 1-form `f(u) dv - g(u) du` at `u : Fin 2 → ℝ`, evaluating on a single
tangent vector `v 0` as `f u * v 0 1 - g u * v 0 0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def planarOneForm (f g : (Fin 2 → ℝ) → ℝ) (u : Fin 2 → ℝ) :
    (Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 2 → ℝ) ℝ (0 : Fin 1)
    (f u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 -
      g u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)

/-- Definitional unfolding of `planarOneForm`. -/
theorem planarOneForm_def (f g : (Fin 2 → ℝ) → ℝ) (u : Fin 2 → ℝ) :
    planarOneForm f g u =
      ContinuousAlternatingMap.ofSubsingleton ℝ (Fin 2 → ℝ) ℝ (0 : Fin 1)
        (f u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 -
          g u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) :=
  rfl

/-- Evaluation of `planarOneForm f g u` on a 1-tuple of vectors `v : Fin 1 → Fin 2 → ℝ`. -/
@[simp, grind =]
theorem planarOneForm_apply (f g : (Fin 2 → ℝ) → ℝ) (u : Fin 2 → ℝ)
    (v : Fin 1 → Fin 2 → ℝ) :
    planarOneForm f g u v = f u * v 0 1 - g u * v 0 0 := by
  rw [planarOneForm_def, ContinuousAlternatingMap.ofSubsingleton_apply_apply]
  simp [smul_eq_mul]

/-- **Remark 5 (lines 494–503)**: Whenever `Φ : (Fin 2 → ℝ) → Fin 2 → ℝ` is differentiable at
`x`, the pullback of `planarOneForm f g` (`f(u) dv - g(u) du`) along `fderiv ℝ Φ x` equals
`f(Φ x) dψ_x - g(Φ x) dφ_x` (where `φ = Φ · 0`, `ψ = Φ · 1`, and `d` is `extDeriv` of `0`-forms)
and annihilates the adjugate pullback vector field `R x • (adj(DΦ(x)) *ᵥ ![f(Φ x), g(Φ x)])`. -/
theorem remarkFive_oneForm_pullback
    (f g : (Fin 2 → ℝ) → ℝ) {Φ : (Fin 2 → ℝ) → Fin 2 → ℝ} (R : (Fin 2 → ℝ) → ℝ)
    {x : Fin 2 → ℝ} (hΦ : DifferentiableAt ℝ Φ x) :
    (planarOneForm f g (Φ x)).compContinuousLinearMap (fderiv ℝ Φ x) =
      f (Φ x) • extDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ
        (Fin 2 → ℝ) (Fin 0) (Φ y 1)) x -
      g (Φ x) • extDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ
        (Fin 2 → ℝ) (Fin 0) (Φ y 0)) x ∧
    ((planarOneForm f g (Φ x)).compContinuousLinearMap (fderiv ℝ Φ x))
      (fun _ ↦ R x • ((coordJacobianMatrix Φ x).adjugate *ᵥ ![f (Φ x), g (Φ x)])) = 0 := by
  constructor
  · ext v
    rw [ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply,
      planarOneForm_apply, extDeriv_constOfIsEmpty, extDeriv_constOfIsEmpty,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply]
    have hcoord : ∀ i : Fin 2,
        fderiv ℝ (fun y ↦ Φ y i) x (v 0) = fderiv ℝ Φ x (v 0) i := fun i ↦ by
      have hc := ((hasFDerivAt_apply (𝕜 := ℝ) i (Φ x)).comp x hΦ.hasFDerivAt).fderiv
      simpa [Function.comp_def, ContinuousLinearMap.comp_apply] using
        congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] ℝ ↦ L (v 0)) hc
    simp only [Function.comp_apply, smul_eq_mul, hcoord 0, hcoord 1]
  · rw [ContinuousAlternatingMap.compContinuousLinearMap_apply, planarOneForm_apply]
    have hvec :
        fderiv ℝ Φ x (R x • ((coordJacobianMatrix Φ x).adjugate *ᵥ ![f (Φ x), g (Φ x)])) =
          (R x * (coordJacobianMatrix Φ x).det) • ![f (Φ x), g (Φ x)] := by
      rw [fderiv_pi_apply_eq_mulVec hΦ, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
    simp only [Function.comp_apply, hvec, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

/-- **Remark 5 print-typo witness (line 497)**: The printed 1-form `f(φ, ψ) dψ - f(φ, ψ) dφ`
differs from the pullback `Φ*(f dv - g du)` and does not annihilate `adj(DΦ(x)) *ᵥ ![f, g]`;
for `Φ = id`, `f = 1`, `g = 0`, `R = 1`, `x = 0`, the printed form evaluates on
`R 0 • (adj(DΦ(0)) *ᵥ ![f 0, g 0]) = (1, 0)` to `-1 ≠ 0`. -/
theorem remarkFive_erratum :
    let Φ : (Fin 2 → ℝ) → Fin 2 → ℝ := id
    let f : (Fin 2 → ℝ) → ℝ := fun _ ↦ 1
    let g : (Fin 2 → ℝ) → ℝ := fun _ ↦ 0
    let R : (Fin 2 → ℝ) → ℝ := fun _ ↦ 1
    let X0 : Fin 2 → ℝ := R 0 • ((coordJacobianMatrix Φ 0).adjugate *ᵥ ![f (Φ 0), g (Φ 0)])
    let printedForm : (Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
      f (Φ 0) • extDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ
        (Fin 2 → ℝ) (Fin 0) (Φ y 1)) 0 -
      f (Φ 0) • extDeriv (fun y ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ
        (Fin 2 → ℝ) (Fin 0) (Φ y 0)) 0
    printedForm (fun _ ↦ X0) = -1 ∧
      printedForm ≠ (planarOneForm f g (Φ 0)).compContinuousLinearMap (fderiv ℝ Φ 0) := by
  intro Φ f g R X0 printedForm
  have hX0 : X0 = ![1, 0] := by
    have hmat : coordJacobianMatrix Φ 0 = 1 := by
      ext i j
      rw [coordJacobianMatrix_apply]
      revert i j
      rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩ <;> rw [Fin.forall_fin_two] <;> refine ⟨?_, ?_⟩
      · rw [show (fun y : Fin 2 → ℝ ↦ Φ y 0) = fun y ↦ y 0 from rfl, partialDeriv_coord_self]
        rfl
      · rw [show (fun y : Fin 2 → ℝ ↦ Φ y 0) = fun y ↦ y 0 from rfl,
          partialDeriv_coord_of_ne (by decide : (1 : Fin 2) ≠ 0)]
        rfl
      · rw [show (fun y : Fin 2 → ℝ ↦ Φ y 1) = fun y ↦ y 1 from rfl,
          partialDeriv_coord_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        rfl
      · rw [show (fun y : Fin 2 → ℝ ↦ Φ y 1) = fun y ↦ y 1 from rfl, partialDeriv_coord_self]
        rfl
    simp only [X0, R, one_smul, hmat, Matrix.adjugate_one, Matrix.one_mulVec, f, g]
  have hprint : printedForm (fun _ ↦ X0) = -1 := by
    simp only [printedForm, ContinuousAlternatingMap.sub_apply, extDeriv_constOfIsEmpty,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply, f, Φ, id_eq, one_smul]
    have hc0 : fderiv ℝ (fun y : Fin 2 → ℝ ↦ y 0) 0 =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 :=
      (hasFDerivAt_apply (𝕜 := ℝ) 0 (0 : Fin 2 → ℝ)).fderiv
    have hc1 : fderiv ℝ (fun y : Fin 2 → ℝ ↦ y 1) 0 =
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 :=
      (hasFDerivAt_apply (𝕜 := ℝ) 1 (0 : Fin 2 → ℝ)).fderiv
    rw [hc0, hc1, hX0]
    simp
  refine ⟨hprint, fun heq ↦ ?_⟩
  have hval := congrArg (fun α : (Fin 2 → ℝ) [⋀^Fin 1]→L[ℝ] ℝ ↦ α (fun _ ↦ X0)) heq
  have hpull :
      ((planarOneForm f g (Φ 0)).compContinuousLinearMap (fderiv ℝ Φ 0)) (fun _ ↦ X0) = 0 :=
    (remarkFive_oneForm_pullback f g R differentiableAt_id).2
  rw [hprint, hpull] at hval
  norm_num at hval

/-- **Corollary 2 coordinate formula**: For `Φ = (φ, ψ, η)`
and `G = (f, g, h)`, `R(x) adj(DΦ(x)) G(Φ(x))` agrees with the explicit `3 × 3` cofactor system
in Section 4. -/
theorem corollaryTwo_space_formula (φ ψ η f g h R : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) :
    R x • ((coordJacobianMatrix (fun y ↦ ![φ y, ψ y, η y]) x).adjugate *ᵥ
        ![f ![φ x, ψ x, η x], g ![φ x, ψ x, η x], h ![φ x, ψ x, η x]]) =
      R x •
        ![(partialDeriv 1 ψ x * partialDeriv 2 η x - partialDeriv 2 ψ x * partialDeriv 1 η x) *
              f ![φ x, ψ x, η x] +
            (partialDeriv 2 φ x * partialDeriv 1 η x - partialDeriv 1 φ x * partialDeriv 2 η x) *
              g ![φ x, ψ x, η x] +
            (partialDeriv 1 φ x * partialDeriv 2 ψ x - partialDeriv 2 φ x * partialDeriv 1 ψ x) *
              h ![φ x, ψ x, η x],
          (partialDeriv 2 ψ x * partialDeriv 0 η x - partialDeriv 0 ψ x * partialDeriv 2 η x) *
              f ![φ x, ψ x, η x] +
            (partialDeriv 0 φ x * partialDeriv 2 η x - partialDeriv 2 φ x * partialDeriv 0 η x) *
              g ![φ x, ψ x, η x] +
            (partialDeriv 2 φ x * partialDeriv 0 ψ x - partialDeriv 0 φ x * partialDeriv 2 ψ x) *
              h ![φ x, ψ x, η x],
          (partialDeriv 0 ψ x * partialDeriv 1 η x - partialDeriv 1 ψ x * partialDeriv 0 η x) *
              f ![φ x, ψ x, η x] +
            (partialDeriv 1 φ x * partialDeriv 0 η x - partialDeriv 0 φ x * partialDeriv 1 η x) *
              g ![φ x, ψ x, η x] +
            (partialDeriv 0 φ x * partialDeriv 1 ψ x - partialDeriv 1 φ x * partialDeriv 0 ψ x) *
              h ![φ x, ψ x, η x]] := by
  have hmat := adjugate_coordJacobianMatrix_three_mulVec
    (fun y ↦ ![φ y, ψ y, η y]) (fun u ↦ ![f u, g u, h u]) x
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hmat
  rw [hmat]

/-- **Corollary 2 (, repaired via nonvanishing Jacobian)**:
If `φ, ψ, η, f, g, h` are `C^k` near `0` (`1 ≤ r ≤ k`), `φ 0 = 0`, `ψ 0 = 0`, `η 0 = 0`,
`f 0 ^ 2 + g 0 ^ 2 + h 0 ^ 2 ≠ 0`, and `det(D(φ, ψ, η)) ≠ 0` on a full-measure open subset
`W ⊆ Ω`, then the 3D system of Corollary 2 is locally `C^r` completely integrable at `0`. -/
theorem corollaryTwo_space_repaired_det
    {r k : ℕ∞ω} (hr : 1 ≤ r) (hrk : r ≤ k)
    {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {φ ψ η f g h R : (Fin 3 → ℝ) → ℝ}
    {Ω Ω' W : Set (Fin 3 → ℝ)} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (h0 : (0 : Fin 3 → ℝ) ∈ Ω) (h0' : (0 : Fin 3 → ℝ) ∈ Ω')
    (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = 0) (hη0 : η 0 = 0)
    (hfgh0 : f 0 ^ 2 + g 0 ^ 2 + h 0 ^ 2 ≠ 0)
    (hφ : ContDiffOn ℝ k φ Ω) (hψ : ContDiffOn ℝ k ψ Ω) (hη : ContDiffOn ℝ k η Ω)
    (hf : ContDiffOn ℝ k f Ω') (hg : ContDiffOn ℝ k g Ω') (hh : ContDiffOn ℝ k h Ω')
    (hW : IsFullMeasureOpenOn W Ω)
    (hdet : ∀ x ∈ W, (coordJacobianMatrix (fun y ↦ ![φ y, ψ y, η y]) x).det ≠ 0)
    (hF : ∀ x ∈ Ω, F x = R x •
      ![(partialDeriv 1 ψ x * partialDeriv 2 η x - partialDeriv 2 ψ x * partialDeriv 1 η x) *
            f ![φ x, ψ x, η x] +
          (partialDeriv 2 φ x * partialDeriv 1 η x - partialDeriv 1 φ x * partialDeriv 2 η x) *
            g ![φ x, ψ x, η x] +
          (partialDeriv 1 φ x * partialDeriv 2 ψ x - partialDeriv 2 φ x * partialDeriv 1 ψ x) *
            h ![φ x, ψ x, η x],
        (partialDeriv 2 ψ x * partialDeriv 0 η x - partialDeriv 0 ψ x * partialDeriv 2 η x) *
            f ![φ x, ψ x, η x] +
          (partialDeriv 0 φ x * partialDeriv 2 η x - partialDeriv 2 φ x * partialDeriv 0 η x) *
            g ![φ x, ψ x, η x] +
          (partialDeriv 2 φ x * partialDeriv 0 ψ x - partialDeriv 0 φ x * partialDeriv 2 ψ x) *
            h ![φ x, ψ x, η x],
        (partialDeriv 0 ψ x * partialDeriv 1 η x - partialDeriv 1 ψ x * partialDeriv 0 η x) *
            f ![φ x, ψ x, η x] +
          (partialDeriv 1 φ x * partialDeriv 0 η x - partialDeriv 0 φ x * partialDeriv 1 η x) *
            g ![φ x, ψ x, η x] +
          (partialDeriv 0 φ x * partialDeriv 1 ψ x - partialDeriv 1 φ x * partialDeriv 0 ψ x) *
            h ![φ x, ψ x, η x]]) :
    IsLocallyCompletelyIntegrableAt r F 0 := by
  let Φ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y ↦ ![φ y, ψ y, η y]
  have hΦ0 : Φ 0 = 0 := by
    ext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases hi with rfl | rfl | rfl <;> simp [Φ, hφ0, hψ0, hη0]
  refine isLocallyCompletelyIntegrableAt_adjugate_three (R := R) hr hrk hΩ hΩ' h0 h0' hΦ0
    (fin_three_ne_zero_of_sq_add hfgh0) (contDiffOn_fin_three hf hg hh)
    (contDiffOn_fin_three hφ hψ hη) hW hdet fun x hx ↦ ?_
  rw [hF x hx, ← corollaryTwo_space_formula]

/-- **Corollary 2 (, repaired for real-analytic
`(φ, ψ, η)`)**: If `φ, ψ, η` are real-analytic and `(φ, ψ, η)` preserves dimension on `Ω`,
`f, g, h` are `C^k` near `0` (`1 ≤ r ≤ k`), `φ 0 = 0`, `ψ 0 = 0`, `η 0 = 0`, and
`f 0 ^ 2 + g 0 ^ 2 + h 0 ^ 2 ≠ 0`, then the 3D system of Corollary 2 is locally `C^r` completely
integrable at `0`. -/
theorem corollaryTwo_space_repaired_analytic
    {r k : ℕ∞ω} (hr : 1 ≤ r) (hrk : r ≤ k)
    {F : (Fin 3 → ℝ) → Fin 3 → ℝ} {φ ψ η f g h R : (Fin 3 → ℝ) → ℝ}
    {Ω Ω' : Set (Fin 3 → ℝ)} (hΩ : IsOpen Ω) (hΩ' : IsOpen Ω')
    (h0 : (0 : Fin 3 → ℝ) ∈ Ω) (h0' : (0 : Fin 3 → ℝ) ∈ Ω')
    (hφ0 : φ 0 = 0) (hψ0 : ψ 0 = 0) (hη0 : η 0 = 0)
    (hfgh0 : f 0 ^ 2 + g 0 ^ 2 + h 0 ^ 2 ≠ 0)
    (hφ : AnalyticOnNhd ℝ φ Ω) (hψ : AnalyticOnNhd ℝ ψ Ω) (hη : AnalyticOnNhd ℝ η Ω)
    (hf : ContDiffOn ℝ k f Ω') (hg : ContDiffOn ℝ k g Ω') (hh : ContDiffOn ℝ k h Ω')
    (hpres : PreservesDimensionOn (fun y ↦ ![φ y, ψ y, η y]) Ω)
    (hF : ∀ x ∈ Ω, F x = R x •
      ![(partialDeriv 1 ψ x * partialDeriv 2 η x - partialDeriv 2 ψ x * partialDeriv 1 η x) *
            f ![φ x, ψ x, η x] +
          (partialDeriv 2 φ x * partialDeriv 1 η x - partialDeriv 1 φ x * partialDeriv 2 η x) *
            g ![φ x, ψ x, η x] +
          (partialDeriv 1 φ x * partialDeriv 2 ψ x - partialDeriv 2 φ x * partialDeriv 1 ψ x) *
            h ![φ x, ψ x, η x],
        (partialDeriv 2 ψ x * partialDeriv 0 η x - partialDeriv 0 ψ x * partialDeriv 2 η x) *
            f ![φ x, ψ x, η x] +
          (partialDeriv 0 φ x * partialDeriv 2 η x - partialDeriv 2 φ x * partialDeriv 0 η x) *
            g ![φ x, ψ x, η x] +
          (partialDeriv 2 φ x * partialDeriv 0 ψ x - partialDeriv 0 φ x * partialDeriv 2 ψ x) *
            h ![φ x, ψ x, η x],
        (partialDeriv 0 ψ x * partialDeriv 1 η x - partialDeriv 1 ψ x * partialDeriv 0 η x) *
            f ![φ x, ψ x, η x] +
          (partialDeriv 1 φ x * partialDeriv 0 η x - partialDeriv 0 φ x * partialDeriv 1 η x) *
            g ![φ x, ψ x, η x] +
          (partialDeriv 0 φ x * partialDeriv 1 ψ x - partialDeriv 1 φ x * partialDeriv 0 ψ x) *
            h ![φ x, ψ x, η x]]) :
    IsLocallyCompletelyIntegrableAt r F 0 := by
  let Φ : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y ↦ ![φ y, ψ y, η y]
  have hΦ : AnalyticOnNhd ℝ Φ Ω := fun x hx ↦ AnalyticAt.pi fun i ↦ by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases hi with rfl | rfl | rfl
    · exact hφ x hx
    · exact hψ x hx
    · exact hη x hx
  have hΦ0 : Φ 0 = 0 := by
    ext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases hi with rfl | rfl | rfl <;> simp [Φ, hφ0, hψ0, hη0]
  have hci : IsLocallyCompletelyIntegrableAt k F 0 :=
    isLocallyCompletelyIntegrableAt_adjugate_of_analytic (le_trans hr hrk) hΩ hΩ' h0 h0' hΦ0
      (fin_three_ne_zero_of_sq_add hfgh0) (contDiffOn_fin_three hf hg hh) hΦ hpres
      fun x hx ↦ by rw [hF x hx, ← corollaryTwo_space_formula]
  exact hci.of_le hr hrk

end CorollariesAndRemarkFive

end Papers.arxiv_2501_17946
