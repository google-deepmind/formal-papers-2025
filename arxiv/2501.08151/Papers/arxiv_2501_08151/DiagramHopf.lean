module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Renormalising
   Feynman diagrams with multi-indices", arXiv:2501.08151 (v3),
   https://arxiv.org/abs/2501.08151v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Coalgebra.LeftComodule
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Papers.arxiv_2501_08151.DiagramCoassoc
public import Papers.arxiv_2501_08151.HalfEdgePairing
public import Papers.arxiv_2501_08151.SubgraphDegree

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Negative-Degree Hopf Algebra, Comodule Action, and Character Group of Feynman Diagrams

Constructs the Hopf algebra structure on the negative-degree forest subalgebra
`\langle \mathcal{F}_- \rangle`, the left comodule structure on `\langle \mathcal{F} \rangle`,
the character group `\mathcal{G}_\mathbf{F}^-` and renormalisation action `M_f` (including the
BPHZ renormalisation map `\hat{M}_\mathbf{F}`), and the explicit `Φ^4_3` dipole counterexample for
the unprojected primitive term in `\Delta_\mathbf{F}^-`, all under standard Lean axioms.

## Main declarations

- `NegDegDiagramSubalg`, `negDegForestAlgEquiv`, `counitF`, `counitFSub`: negative-degree forest
  subalgebra `\langle \mathcal{F}_- \rangle`, polynomial isomorphism onto negative-degree diagrams,
  and counit.
- `deltaFHatSub`, `deltaFMinusCoact`, `instBialgebraNegDegDiagramSubalg`,
  `instLeftComoduleDiagramForestAlg`: bialgebra structure on `\langle \mathcal{F}_- \rangle` and
  left comodule structure on `\langle \mathcal{F} \rangle`.
- `antipodeFHat`, `antipodeFHatSub`, `rightInvFHatSub`, `instHopfAlgebraNegDegDiagramSubalg`:
  projected Hopf antipode `\hat{\mathcal{A}}_\mathbf{F}`, right convolution inverse, and
  `HopfAlgebra ℝ (NegDegDiagramSubalg d ℓ)`.
- `DiagramChar`, `instGroupDiagramChar`, `renormMapF`, `renormMapF_mul`, `bphzCharF`,
  `renormFHat`, `renormFHat_eq_unproj`, `piFAlg_renormFHat_of_negDeg`: character group
  `\mathcal{G}_\mathbf{F}^-`, renormalisation maps, and BPHZ renormalisation `\hat{M}_\mathbf{F}`.
- `erratum2Dipole`, `deltaFMinusUnproj_erratum2Dipole_not_mem_subalg`,
  `deltaFMinusUnproj_coassoc_fails`, `deltaFMinusUnproj_coassoc_hat_fails`: concrete `Φ^4_3`
  2-edge dipole counterexample demonstrating that retaining the unprojected primitive term
  `\Gamma \otimes \emptyset_\mathbf{F}` for `\deg \Gamma > 0` leaves
  `\langle \mathcal{F}_- \rangle \otimes \langle \mathcal{F} \rangle` and violates coaction
  coassociativity.

## Source correspondence

- Negative-degree forest span `\langle \mathcal{F}_- \rangle`, twisted antipode `\mathcal{A}_F`,
  BPHZ character `\Pi_F^{\mathrm{BPHZ}}`, and renormalisation map `\hat{M}_F`
  (`multi_indices_QFT.tex`, Section 2.2–2.3, L1702–1761, `eq:antipode1`, `eq:BPHZ`,
  `eq:BPHZ_martin`).
- Hopf algebra `\langle \mathcal{F}_- \rangle`, left comodule `\langle \mathcal{F} \rangle`, and
  character group `\mathcal{G}_F^-` (`multi_indices_QFT.tex`, Section 4.2, L2949–2985).

## Formalization Notes

Retaining the unprojected primitive term `\Gamma \otimes \emptyset_\mathbf{F}` in
`\Delta_\mathbf{F}^-` for diagrams with `\deg \Gamma > 0` fails to land in
`\langle \mathcal{F}_- \rangle \otimes \langle \mathcal{F} \rangle` and breaks coaction
coassociativity, as witnessed on the 2-edge dipole `erratum2Dipole` in `Φ^4_3` (`d = 3, \ell = -1`).
Projecting the primitive term to `\pi_\mathbf{F}^-(\Gamma) \otimes \emptyset_\mathbf{F}` restores
exact coaction coassociativity while leaving `\hat{M}_\mathbf{F}` unchanged
(`renormFHat_eq_unproj`).
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators TensorProduct

public section

/-! ### Section 1: Negative-Degree Subalgebra and Counit -/

/-- The negative-degree forest subalgebra `\langle \mathcal{F}_- \rangle` inside
`DiagramForestAlg`, realized as the range of the idempotent projection `\pi_\mathbf{F}^-`. -/
noncomputable def NegDegDiagramSubalg (d : ℕ) (ℓ : ℝ) : Subalgebra ℝ DiagramForestAlg :=
  (projNegF d ℓ).range

/-- Unfolding lemma for `NegDegDiagramSubalg`. -/
theorem negDegDiagramSubalg_def (d : ℕ) (ℓ : ℝ) :
    NegDegDiagramSubalg d ℓ = (projNegF d ℓ).range := by rfl

/-- An element of `DiagramForestAlg` lies in `NegDegDiagramSubalg d ℓ` iff it is fixed by
`projNegF d ℓ`. -/
@[simp]
theorem mem_negDegDiagramSubalg_iff (d : ℕ) (ℓ : ℝ) {x : DiagramForestAlg} :
    x ∈ NegDegDiagramSubalg d ℓ ↔ projNegF d ℓ x = x := by
  rw [negDegDiagramSubalg_def, AlgHom.mem_range]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨x, hx⟩⟩
  rw [← hy, ← AlgHom.comp_apply, projNegF_comp_projNegF]

/-- Every output of `projNegF d ℓ` belongs to `NegDegDiagramSubalg d ℓ`. -/
theorem projNegF_mem_negDegDiagramSubalg (d : ℕ) (ℓ : ℝ) (x : DiagramForestAlg) :
    projNegF d ℓ x ∈ NegDegDiagramSubalg d ℓ :=
  (mem_negDegDiagramSubalg_iff d ℓ).mpr (AlgHom.congr_fun (projNegF_comp_projNegF d ℓ) x)

/-- A diagram generator `X Γ` belongs to `NegDegDiagramSubalg d ℓ` iff `Γ` has non-positive
degree. -/
theorem X_mem_negDegDiagramSubalg_iff {d : ℕ} {ℓ : ℝ} {Γ : FeynmanDiagram} :
    MvPolynomial.X Γ ∈ NegDegDiagramSubalg d ℓ ↔ IsNegDegDiagram d ℓ Γ := by
  classical
  rw [mem_negDegDiagramSubalg_iff, projNegF_X]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0.symm (MvPolynomial.X_ne_zero Γ), fun h' ↦ absurd h' h⟩

/-- The generator `X Γ` viewed in `NegDegDiagramSubalg d ℓ` for a negative-degree diagram `Γ`. -/
noncomputable def negDegX (d : ℕ) (ℓ : ℝ) (Γ : {Γ : FeynmanDiagram // IsNegDegDiagram d ℓ Γ}) :
    NegDegDiagramSubalg d ℓ :=
  ⟨MvPolynomial.X Γ.1, X_mem_negDegDiagramSubalg_iff.mpr Γ.2⟩

@[simp]
theorem coe_negDegX (d : ℕ) (ℓ : ℝ) (Γ : {Γ : FeynmanDiagram // IsNegDegDiagram d ℓ Γ}) :
    (negDegX d ℓ Γ : DiagramForestAlg) = MvPolynomial.X Γ.1 := by rfl

/-- The idempotent projection `\pi_\mathbf{F}^-` corestricted to `NegDegDiagramSubalg d ℓ`. -/
noncomputable def projNegFToSub (d : ℕ) (ℓ : ℝ) :
    DiagramForestAlg →ₐ[ℝ] NegDegDiagramSubalg d ℓ :=
  (projNegF d ℓ).codRestrict (NegDegDiagramSubalg d ℓ) (projNegF_mem_negDegDiagramSubalg d ℓ)

@[simp]
theorem coe_projNegFToSub (d : ℕ) (ℓ : ℝ) (x : DiagramForestAlg) :
    (projNegFToSub d ℓ x : DiagramForestAlg) = projNegF d ℓ x := by rfl

@[simp]
theorem projNegFToSub_coe (d : ℕ) (ℓ : ℝ) (x : NegDegDiagramSubalg d ℓ) :
    projNegFToSub d ℓ x.1 = x :=
  Subtype.ext ((mem_negDegDiagramSubalg_iff d ℓ).mp x.2)

theorem projNegFToSub_comp_val (d : ℕ) (ℓ : ℝ) :
    (projNegFToSub d ℓ).comp (NegDegDiagramSubalg d ℓ).val =
      AlgHom.id ℝ (NegDegDiagramSubalg d ℓ) :=
  AlgHom.ext (projNegFToSub_coe d ℓ)

theorem val_comp_projNegFToSub (d : ℕ) (ℓ : ℝ) :
    (NegDegDiagramSubalg d ℓ).val.comp (projNegFToSub d ℓ) = projNegF d ℓ :=
  AlgHom.ext fun _ ↦ rfl

theorem projNegF_comp_val (d : ℕ) (ℓ : ℝ) :
    (projNegF d ℓ).comp (NegDegDiagramSubalg d ℓ).val = (NegDegDiagramSubalg d ℓ).val :=
  AlgHom.ext fun x ↦ (mem_negDegDiagramSubalg_iff d ℓ).mp x.2

/-- Polynomial algebra isomorphism identifying `NegDegDiagramSubalg d ℓ` with the polynomial
algebra generated by negative-degree Feynman diagrams `\mathbf{F}_-`. -/
noncomputable def negDegForestAlgEquiv (d : ℕ) (ℓ : ℝ) :
    MvPolynomial {Γ : FeynmanDiagram // IsNegDegDiagram d ℓ Γ} ℝ ≃ₐ[ℝ]
      NegDegDiagramSubalg d ℓ := by
  classical
  let toFun : MvPolynomial {Γ : FeynmanDiagram // IsNegDegDiagram d ℓ Γ} ℝ →ₐ[ℝ]
      NegDegDiagramSubalg d ℓ := MvPolynomial.aeval (negDegX d ℓ)
  let invAll : DiagramForestAlg →ₐ[ℝ]
      MvPolynomial {Γ : FeynmanDiagram // IsNegDegDiagram d ℓ Γ} ℝ :=
    MvPolynomial.aeval fun Γ ↦
      if h : IsNegDegDiagram d ℓ Γ then MvPolynomial.X ⟨Γ, h⟩ else 0
  let invFun : NegDegDiagramSubalg d ℓ →ₐ[ℝ]
      MvPolynomial {Γ : FeynmanDiagram // IsNegDegDiagram d ℓ Γ} ℝ :=
    invAll.comp (NegDegDiagramSubalg d ℓ).val
  have hleft : invFun.comp toFun = AlgHom.id ℝ _ :=
    MvPolynomial.algHom_ext fun Γ ↦ by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, toFun, invFun, invAll, MvPolynomial.aeval_X,
        Subalgebra.coe_val, coe_negDegX]
      split_ifs with h
      · rfl
      · exact absurd Γ.2 h
  have hval : ((NegDegDiagramSubalg d ℓ).val.comp toFun).comp invAll = projNegF d ℓ :=
    MvPolynomial.algHom_ext fun Γ ↦ by
      simp only [AlgHom.comp_apply, invAll, toFun, MvPolynomial.aeval_X, projNegF_X]
      split_ifs with h
      · simp
      · simp
  have hright : toFun.comp invFun = AlgHom.id ℝ _ :=
    AlgHom.ext fun x ↦ Subtype.ext <| by
      have hx := AlgHom.congr_fun hval x.1
      change ((NegDegDiagramSubalg d ℓ).val.comp (toFun.comp invFun)) x = x.1
      simpa only [AlgHom.comp_apply, invFun, Subalgebra.coe_val,
        (mem_negDegDiagramSubalg_iff d ℓ).mp x.2] using hx
  exact AlgEquiv.ofAlgHom toFun invFun hright hleft

@[simp]
theorem negDegForestAlgEquiv_X (d : ℕ) (ℓ : ℝ)
    (Γ : {Γ : FeynmanDiagram // IsNegDegDiagram d ℓ Γ}) :
    negDegForestAlgEquiv d ℓ (MvPolynomial.X Γ) = negDegX d ℓ Γ := by
  simp [negDegForestAlgEquiv]

/-- Two algebra homomorphisms out of `NegDegDiagramSubalg d ℓ` are equal iff they agree on every
negative-degree diagram generator `negDegX d ℓ Γ`. -/
theorem negDegDiagramSubalg_algHom_ext {A : Type*} [Semiring A] [Algebra ℝ A] {d : ℕ} {ℓ : ℝ}
    {f g : NegDegDiagramSubalg d ℓ →ₐ[ℝ] A}
    (h : ∀ Γ : {Γ : FeynmanDiagram // IsNegDegDiagram d ℓ Γ},
      f (negDegX d ℓ Γ) = g (negDegX d ℓ Γ)) : f = g := by
  have hcomp : f.comp (negDegForestAlgEquiv d ℓ).toAlgHom =
      g.comp (negDegForestAlgEquiv d ℓ).toAlgHom :=
    MvPolynomial.algHom_ext fun Γ ↦ by
      simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, negDegForestAlgEquiv_X] using h Γ
  ext x
  have hx := AlgHom.congr_fun hcomp ((negDegForestAlgEquiv d ℓ).symm x)
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] using hx

/-- Counit `\varepsilon_\mathbf{F}` on `DiagramForestAlg`, sending every nonempty forest to `0`
and the empty forest `1` to `1`. -/
noncomputable def counitF : DiagramForestAlg →ₐ[ℝ] ℝ :=
  MvPolynomial.aeval fun _ : FeynmanDiagram ↦ (0 : ℝ)

theorem counitF_def : counitF = MvPolynomial.aeval (fun _ : FeynmanDiagram ↦ (0 : ℝ)) := by rfl

@[simp]
theorem counitF_X (Γ : FeynmanDiagram) : counitF (MvPolynomial.X Γ) = 0 := by
  simp [counitF]

/-- The counit vanishes on every nonempty forest monomial. -/
theorem counitF_forestMonomialF_of_ne_zero {F : DiagramForest} (hF : F ≠ 0) :
    counitF (forestMonomialF F) = 0 := by
  rw [counitF_def, forestMonomialF_def, MvPolynomial.aeval_monomial, map_one, one_mul,
    Finsupp.prod]
  obtain ⟨Γ, hΓ⟩ := Finsupp.support_nonempty_iff.mpr hF
  exact Finset.prod_eq_zero hΓ (zero_pow (Finsupp.mem_support_iff.mp hΓ))

theorem counitF_comp_projNegF (d : ℕ) (ℓ : ℝ) : counitF.comp (projNegF d ℓ) = counitF :=
  MvPolynomial.algHom_ext fun Γ ↦ by
    classical
    rw [AlgHom.comp_apply, projNegF_X, counitF_X]
    split_ifs <;> simp

/-- Restriction of the counit `\varepsilon_\mathbf{F}` to `NegDegDiagramSubalg d ℓ`. -/
noncomputable def counitFSub (d : ℕ) (ℓ : ℝ) : NegDegDiagramSubalg d ℓ →ₐ[ℝ] ℝ :=
  counitF.comp (NegDegDiagramSubalg d ℓ).val

@[simp]
theorem counitFSub_apply (d : ℕ) (ℓ : ℝ) (x : NegDegDiagramSubalg d ℓ) :
    counitFSub d ℓ x = counitF x.1 := by rfl

theorem counitFSub_negDegX (d : ℕ) (ℓ : ℝ) (Γ : {Γ : FeynmanDiagram // IsNegDegDiagram d ℓ Γ}) :
    counitFSub d ℓ (negDegX d ℓ Γ) = 0 := by
  simp [counitFSub_apply]

theorem counitFSub_comp_projNegFToSub (d : ℕ) (ℓ : ℝ) :
    (counitFSub d ℓ).comp (projNegFToSub d ℓ) = counitF := by
  rw [counitFSub, AlgHom.comp_assoc, val_comp_projNegFToSub, counitF_comp_projNegF]

/-! ### Section 2: Bialgebra, Left Comodule, and Hopf Algebra Structures -/

private theorem rTensor_counitF_deltaF (d : ℕ) (ℓ : ℝ) (Γ : FeynmanDiagram) :
    Algebra.TensorProduct.map counitF (AlgHom.id ℝ DiagramForestAlg) (deltaF d ℓ Γ) = 0 := by
  classical
  induction Γ using FeynmanDiagram.ind with
  | _ G =>
    rw [deltaF_mk, concreteDeltaF_def, map_sum]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    split_ifs with hS
    · rw [Algebra.TensorProduct.map_tmul,
        counitF_forestMonomialF_of_ne_zero S.extractedForest_ne_zero, TensorProduct.zero_tmul]
    · exact map_zero _

private theorem lTensor_counitF_deltaF (d : ℕ) (ℓ : ℝ) (Γ : FeynmanDiagram) :
    Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg) counitF (deltaF d ℓ Γ) = 0 := by
  classical
  induction Γ using FeynmanDiagram.ind with
  | _ G =>
    rw [deltaF_mk, concreteDeltaF_def, map_sum]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    split_ifs with hS
    · rw [Algebra.TensorProduct.map_tmul, counitF_X, TensorProduct.tmul_zero]
    · exact map_zero _

private theorem rTensor_counitF_deltaFMinusAlg (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.map counitF (AlgHom.id ℝ DiagramForestAlg)).comp (deltaFMinusAlg d ℓ) =
      (Algebra.TensorProduct.lid ℝ DiagramForestAlg).symm.toAlgHom :=
  MvPolynomial.algHom_ext fun Γ ↦ by
    rw [AlgHom.comp_apply, deltaFMinusAlg_X, deltaFMinus_def, map_add, map_add,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
      AlgHom.id_apply, ← AlgHom.comp_apply, counitF_comp_projNegF, counitF_X,
      TensorProduct.zero_tmul, add_zero, rTensor_counitF_deltaF, add_zero]
    rfl

private theorem lTensor_counitF_deltaFHat (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg) counitF).comp (deltaFHat d ℓ) =
      (Algebra.TensorProduct.rid ℝ ℝ DiagramForestAlg).symm.toAlgHom.comp (projNegF d ℓ) :=
  MvPolynomial.algHom_ext fun Γ ↦ by
    have hcomp :
        (Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg) counitF).comp
          (Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg) (projNegF d ℓ)) =
        Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg) counitF := by
      rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, counitF_comp_projNegF]
    rw [AlgHom.comp_apply, deltaFHat_apply, ← AlgHom.comp_apply, hcomp, deltaFMinusAlg_X,
      deltaFMinus_def, map_add, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, counitF_X,
      TensorProduct.tmul_zero, zero_add, lTensor_counitF_deltaF, add_zero]
    simp [Algebra.TensorProduct.rid_symm_apply]

/-- Projected Hopf coproduct `\hat{\Delta}_\mathbf{F}^-` restricted to
`NegDegDiagramSubalg d ℓ`. -/
noncomputable def deltaFHatSub (d : ℕ) (ℓ : ℝ) :
    NegDegDiagramSubalg d ℓ →ₐ[ℝ] NegDegDiagramSubalg d ℓ ⊗[ℝ] NegDegDiagramSubalg d ℓ :=
  (Algebra.TensorProduct.map (projNegFToSub d ℓ) (projNegFToSub d ℓ)).comp
    ((deltaFHat d ℓ).comp (NegDegDiagramSubalg d ℓ).val)

/-- Embedding `deltaFHatSub d ℓ` back into `DiagramForestAlg ⊗[ℝ] DiagramForestAlg` recovers
`deltaFHat d ℓ` on `NegDegDiagramSubalg d ℓ`. -/
theorem map_val_val_deltaFHatSub (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.map (NegDegDiagramSubalg d ℓ).val (NegDegDiagramSubalg d ℓ).val).comp
        (deltaFHatSub d ℓ) =
      (deltaFHat d ℓ).comp (NegDegDiagramSubalg d ℓ).val := by
  let val := (NegDegDiagramSubalg d ℓ).val
  let proj := projNegFToSub d ℓ
  let π := projNegF d ℓ
  let idA := AlgHom.id ℝ DiagramForestAlg
  have h1 : (Algebra.TensorProduct.map val val).comp (deltaFHatSub d ℓ) =
      ((Algebra.TensorProduct.map π π).comp (deltaFHat d ℓ)).comp val := by
    rw [deltaFHatSub, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp,
      val_comp_projNegFToSub]
  have h2 : (Algebra.TensorProduct.map π π).comp (deltaFHat d ℓ) = deltaFHat d ℓ := by
    have hhat : deltaFHat d ℓ = (Algebra.TensorProduct.map idA π).comp (deltaFMinusAlg d ℓ) :=
      AlgHom.ext (deltaFHat_apply d ℓ)
    rw [hhat, ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id,
      projNegF_comp_projNegF]
    have hsplit : Algebra.TensorProduct.map π π =
        (Algebra.TensorProduct.map idA π).comp (Algebra.TensorProduct.map π idA) := by
      rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
    rw [hsplit, AlgHom.comp_assoc, projNegF_left_deltaFMinusAlg]
  rw [h1, h2]

/-- Coassociativity of `deltaFHatSub d ℓ` on `NegDegDiagramSubalg d ℓ`. -/
theorem deltaFHatSub_coassoc (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.assoc ℝ ℝ ℝ (NegDegDiagramSubalg d ℓ) (NegDegDiagramSubalg d ℓ)
        (NegDegDiagramSubalg d ℓ)).toAlgHom.comp
      ((Algebra.TensorProduct.map (deltaFHatSub d ℓ) (AlgHom.id ℝ (NegDegDiagramSubalg d ℓ))).comp
        (deltaFHatSub d ℓ)) =
      (Algebra.TensorProduct.map (AlgHom.id ℝ (NegDegDiagramSubalg d ℓ)) (deltaFHatSub d ℓ)).comp
        (deltaFHatSub d ℓ) := by
  let S := NegDegDiagramSubalg d ℓ
  let val := S.val
  let proj := projNegFToSub d ℓ
  let emb := Algebra.TensorProduct.map val (Algebra.TensorProduct.map val val)
  let ret := Algebra.TensorProduct.map proj (Algebra.TensorProduct.map proj proj)
  have hret : ret.comp emb = AlgHom.id ℝ (S ⊗[ℝ] (S ⊗[ℝ] S)) := by
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
      projNegFToSub_comp_val, Algebra.TensorProduct.map_id, Algebra.TensorProduct.map_id]
  have hR : emb.comp ((Algebra.TensorProduct.map (AlgHom.id ℝ S) (deltaFHatSub d ℓ)).comp
      (deltaFHatSub d ℓ)) =
      ((Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg) (deltaFHat d ℓ)).comp
        (deltaFHat d ℓ)).comp val := by
    rw [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id,
      map_val_val_deltaFHatSub]
    have hsplit : Algebra.TensorProduct.map val ((deltaFHat d ℓ).comp val) =
        (Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg) (deltaFHat d ℓ)).comp
          (Algebra.TensorProduct.map val val) := by
      rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
    rw [hsplit, AlgHom.comp_assoc, map_val_val_deltaFHatSub, AlgHom.comp_assoc]
  have hassoc_nat : emb.comp (Algebra.TensorProduct.assoc ℝ ℝ ℝ S S S).toAlgHom =
      (Algebra.TensorProduct.assoc ℝ ℝ ℝ DiagramForestAlg DiagramForestAlg
        DiagramForestAlg).toAlgHom.comp
          (Algebra.TensorProduct.map (Algebra.TensorProduct.map val val) val) := by
    apply Algebra.TensorProduct.ext
    · apply Algebra.TensorProduct.ext <;>
        · refine negDegDiagramSubalg_algHom_ext fun a ↦ ?_
          simp [emb, val]
    · refine negDegDiagramSubalg_algHom_ext fun c ↦ ?_
      simp [emb, val, Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul]
  have hL : emb.comp ((Algebra.TensorProduct.assoc ℝ ℝ ℝ S S S).toAlgHom.comp
      ((Algebra.TensorProduct.map (deltaFHatSub d ℓ) (AlgHom.id ℝ S)).comp
        (deltaFHatSub d ℓ))) =
      ((Algebra.TensorProduct.assoc ℝ ℝ ℝ DiagramForestAlg DiagramForestAlg
        DiagramForestAlg).toAlgHom.comp
          ((Algebra.TensorProduct.map (deltaFHat d ℓ) (AlgHom.id ℝ DiagramForestAlg)).comp
            (deltaFHat d ℓ))).comp val := by
    rw [← AlgHom.comp_assoc, hassoc_nat, AlgHom.comp_assoc, ← AlgHom.comp_assoc
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map val val) val),
      ← Algebra.TensorProduct.map_comp, map_val_val_deltaFHatSub, AlgHom.comp_id]
    have hsplit : Algebra.TensorProduct.map ((deltaFHat d ℓ).comp val) val =
        (Algebra.TensorProduct.map (deltaFHat d ℓ) (AlgHom.id ℝ DiagramForestAlg)).comp
          (Algebra.TensorProduct.map val val) := by
      rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
    rw [hsplit, AlgHom.comp_assoc, map_val_val_deltaFHatSub]
    simp only [AlgHom.comp_assoc]; rfl
  have hemb : emb.comp ((Algebra.TensorProduct.assoc ℝ ℝ ℝ S S S).toAlgHom.comp
      ((Algebra.TensorProduct.map (deltaFHatSub d ℓ) (AlgHom.id ℝ S)).comp
        (deltaFHatSub d ℓ))) =
      emb.comp ((Algebra.TensorProduct.map (AlgHom.id ℝ S) (deltaFHatSub d ℓ)).comp
        (deltaFHatSub d ℓ)) := by
    rw [hL, hR]
    change (((Algebra.TensorProduct.assoc ℝ ℝ ℝ DiagramForestAlg DiagramForestAlg
        DiagramForestAlg).toAlgHom.comp
          ((Algebra.TensorProduct.map (deltaFHat d ℓ) (AlgHom.id ℝ DiagramForestAlg)).comp
            (deltaFHat d ℓ))).comp val) = _
    rw [deltaFHat_coassoc d ℓ]
  have hfinal := congrArg (ret.comp ·) hemb
  simpa only [← AlgHom.comp_assoc, hret, AlgHom.id_comp] using hfinal

theorem deltaFHatSub_rTensor_counit (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.map (counitFSub d ℓ) (AlgHom.id ℝ (NegDegDiagramSubalg d ℓ))).comp
        (deltaFHatSub d ℓ) =
      (Algebra.TensorProduct.lid ℝ (NegDegDiagramSubalg d ℓ)).symm.toAlgHom := by
  let S := NegDegDiagramSubalg d ℓ
  let val := S.val
  let proj := projNegFToSub d ℓ
  let emb := Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) val
  let ret := Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) proj
  have hret : ret.comp emb = AlgHom.id ℝ (ℝ ⊗[ℝ] S) := by
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, projNegFToSub_comp_val,
      Algebra.TensorProduct.map_id]
  have h1 : emb.comp ((Algebra.TensorProduct.map (counitFSub d ℓ) (AlgHom.id ℝ S)).comp
      (deltaFHatSub d ℓ)) =
      ((Algebra.TensorProduct.map counitF (AlgHom.id ℝ DiagramForestAlg)).comp
        (deltaFHat d ℓ)).comp val := by
    rw [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
    have hsplit : Algebra.TensorProduct.map (counitFSub d ℓ) val =
        (Algebra.TensorProduct.map counitF (AlgHom.id ℝ DiagramForestAlg)).comp
          (Algebra.TensorProduct.map val val) := by
      rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]; rfl
    rw [hsplit, AlgHom.comp_assoc, map_val_val_deltaFHatSub, AlgHom.comp_assoc]
  have h2 : (Algebra.TensorProduct.map counitF (AlgHom.id ℝ DiagramForestAlg)).comp
      (deltaFHat d ℓ) =
      (Algebra.TensorProduct.lid ℝ DiagramForestAlg).symm.toAlgHom.comp (projNegF d ℓ) := by
    have hhat : deltaFHat d ℓ =
        (Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg) (projNegF d ℓ)).comp
          (deltaFMinusAlg d ℓ) := AlgHom.ext (deltaFHat_apply d ℓ)
    rw [hhat, ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id,
      AlgHom.id_comp]
    have hswap : Algebra.TensorProduct.map counitF (projNegF d ℓ) =
        (Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) (projNegF d ℓ)).comp
          (Algebra.TensorProduct.map counitF (AlgHom.id ℝ DiagramForestAlg)) := by
      rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
    rw [hswap, AlgHom.comp_assoc, rTensor_counitF_deltaFMinusAlg]
    ext x
    simp [Algebra.TensorProduct.lid_symm_apply]
  have h3 : emb.comp (Algebra.TensorProduct.lid ℝ S).symm.toAlgHom =
      (Algebra.TensorProduct.lid ℝ DiagramForestAlg).symm.toAlgHom.comp val := by
    ext x
    simp [emb, val, Algebra.TensorProduct.lid_symm_apply]
  have hemb : emb.comp ((Algebra.TensorProduct.map (counitFSub d ℓ) (AlgHom.id ℝ S)).comp
      (deltaFHatSub d ℓ)) = emb.comp (Algebra.TensorProduct.lid ℝ S).symm.toAlgHom := by
    rw [h1, h2, AlgHom.comp_assoc, projNegF_comp_val, h3]
  have hfinal := congrArg (ret.comp ·) hemb
  simpa only [← AlgHom.comp_assoc, hret, AlgHom.id_comp] using hfinal

theorem deltaFHatSub_lTensor_counit (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.map (AlgHom.id ℝ (NegDegDiagramSubalg d ℓ)) (counitFSub d ℓ)).comp
        (deltaFHatSub d ℓ) =
      (Algebra.TensorProduct.rid ℝ ℝ (NegDegDiagramSubalg d ℓ)).symm.toAlgHom := by
  let S := NegDegDiagramSubalg d ℓ
  let val := S.val
  let proj := projNegFToSub d ℓ
  let emb := Algebra.TensorProduct.map val (AlgHom.id ℝ ℝ)
  let ret := Algebra.TensorProduct.map proj (AlgHom.id ℝ ℝ)
  have hret : ret.comp emb = AlgHom.id ℝ (S ⊗[ℝ] ℝ) := by
    rw [← Algebra.TensorProduct.map_comp, projNegFToSub_comp_val, AlgHom.id_comp,
      Algebra.TensorProduct.map_id]
  have h1 : emb.comp ((Algebra.TensorProduct.map (AlgHom.id ℝ S) (counitFSub d ℓ)).comp
      (deltaFHatSub d ℓ)) =
      ((Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg) counitF).comp
        (deltaFHat d ℓ)).comp val := by
    rw [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, AlgHom.id_comp]
    have hsplit : Algebra.TensorProduct.map val (counitFSub d ℓ) =
        (Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg) counitF).comp
          (Algebra.TensorProduct.map val val) := by
      rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]; rfl
    rw [hsplit, AlgHom.comp_assoc, map_val_val_deltaFHatSub, AlgHom.comp_assoc]
  have h3 : emb.comp (Algebra.TensorProduct.rid ℝ ℝ S).symm.toAlgHom =
      (Algebra.TensorProduct.rid ℝ ℝ DiagramForestAlg).symm.toAlgHom.comp val := by
    ext x
    simp [emb, val, Algebra.TensorProduct.rid_symm_apply]
  have hemb : emb.comp ((Algebra.TensorProduct.map (AlgHom.id ℝ S) (counitFSub d ℓ)).comp
      (deltaFHatSub d ℓ)) = emb.comp (Algebra.TensorProduct.rid ℝ ℝ S).symm.toAlgHom := by
    rw [h1, lTensor_counitF_deltaFHat, AlgHom.comp_assoc, projNegF_comp_val, h3]
  have hfinal := congrArg (ret.comp ·) hemb
  simpa only [← AlgHom.comp_assoc, hret, AlgHom.id_comp] using hfinal

/-- Bialgebra structure on the negative-degree forest subalgebra `\langle \mathcal{F}_- \rangle`.
-/
noncomputable instance instBialgebraNegDegDiagramSubalg (d : ℕ) (ℓ : ℝ) :
    Bialgebra ℝ (NegDegDiagramSubalg d ℓ) :=
  Bialgebra.ofAlgHom (deltaFHatSub d ℓ) (counitFSub d ℓ)
    (deltaFHatSub_coassoc d ℓ)
    (deltaFHatSub_rTensor_counit d ℓ)
    (deltaFHatSub_lTensor_counit d ℓ)

@[simp]
theorem comul_negDegDiagramSubalg (d : ℕ) (ℓ : ℝ) (x : NegDegDiagramSubalg d ℓ) :
    Coalgebra.comul (R := ℝ) x = deltaFHatSub d ℓ x := by rfl

@[simp]
theorem counit_negDegDiagramSubalg (d : ℕ) (ℓ : ℝ) (x : NegDegDiagramSubalg d ℓ) :
    Coalgebra.counit (R := ℝ) x = counitFSub d ℓ x := by rfl

/-- The left coaction `\Delta_\mathbf{F}^- : \langle \mathcal{F} \rangle \to
\langle \mathcal{F}_- \rangle \otimes \langle \mathcal{F} \rangle`. -/
noncomputable def deltaFMinusCoact (d : ℕ) (ℓ : ℝ) :
    DiagramForestAlg →ₐ[ℝ] NegDegDiagramSubalg d ℓ ⊗[ℝ] DiagramForestAlg :=
  (Algebra.TensorProduct.map (projNegFToSub d ℓ) (AlgHom.id ℝ DiagramForestAlg)).comp
    (deltaFMinusAlg d ℓ)

/-- Embedding the left tensor factor of `deltaFMinusCoact d ℓ` into `DiagramForestAlg` recovers
`deltaFMinusAlg d ℓ`. -/
theorem map_val_id_deltaFMinusCoact (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.map (NegDegDiagramSubalg d ℓ).val
        (AlgHom.id ℝ DiagramForestAlg)).comp (deltaFMinusCoact d ℓ) =
      deltaFMinusAlg d ℓ := by
  rw [deltaFMinusCoact, ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp,
    val_comp_projNegFToSub, AlgHom.id_comp, projNegF_left_deltaFMinusAlg]

/-- Coaction coassociativity of `deltaFMinusCoact d ℓ` as algebra homomorphisms. -/
theorem deltaFMinusCoact_coassoc (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.assoc ℝ ℝ ℝ (NegDegDiagramSubalg d ℓ) (NegDegDiagramSubalg d ℓ)
        DiagramForestAlg).toAlgHom.comp
      ((Algebra.TensorProduct.map (deltaFHatSub d ℓ) (AlgHom.id ℝ DiagramForestAlg)).comp
        (deltaFMinusCoact d ℓ)) =
      (Algebra.TensorProduct.map (AlgHom.id ℝ (NegDegDiagramSubalg d ℓ))
        (deltaFMinusCoact d ℓ)).comp (deltaFMinusCoact d ℓ) := by
  let S := NegDegDiagramSubalg d ℓ
  let val := S.val
  let proj := projNegFToSub d ℓ
  let idA := AlgHom.id ℝ DiagramForestAlg
  let emb := Algebra.TensorProduct.map val (Algebra.TensorProduct.map val idA)
  let ret := Algebra.TensorProduct.map proj (Algebra.TensorProduct.map proj idA)
  have hret : ret.comp emb = AlgHom.id ℝ (S ⊗[ℝ] (S ⊗[ℝ] DiagramForestAlg)) := by
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
      projNegFToSub_comp_val, AlgHom.id_comp, Algebra.TensorProduct.map_id,
      Algebra.TensorProduct.map_id]
  have hR : emb.comp ((Algebra.TensorProduct.map (AlgHom.id ℝ S) (deltaFMinusCoact d ℓ)).comp
      (deltaFMinusCoact d ℓ)) =
      (Algebra.TensorProduct.map idA (deltaFMinusAlg d ℓ)).comp (deltaFMinusAlg d ℓ) := by
    rw [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id,
      map_val_id_deltaFMinusCoact]
    have hsplit : Algebra.TensorProduct.map val (deltaFMinusAlg d ℓ) =
        (Algebra.TensorProduct.map idA (deltaFMinusAlg d ℓ)).comp
          (Algebra.TensorProduct.map val idA) := by
      rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
    rw [hsplit, AlgHom.comp_assoc, map_val_id_deltaFMinusCoact]
  have hassoc_nat : emb.comp (Algebra.TensorProduct.assoc ℝ ℝ ℝ S S DiagramForestAlg).toAlgHom =
      (Algebra.TensorProduct.assoc ℝ ℝ ℝ DiagramForestAlg DiagramForestAlg
        DiagramForestAlg).toAlgHom.comp
          (Algebra.TensorProduct.map (Algebra.TensorProduct.map val val) idA) := by
    apply Algebra.TensorProduct.ext
    · apply Algebra.TensorProduct.ext <;>
        · refine negDegDiagramSubalg_algHom_ext fun a ↦ ?_
          simp [emb, val, idA]
    · refine MvPolynomial.algHom_ext fun c ↦ ?_
      simp [emb, val, idA, Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul]
  have hL : emb.comp ((Algebra.TensorProduct.assoc ℝ ℝ ℝ S S DiagramForestAlg).toAlgHom.comp
      ((Algebra.TensorProduct.map (deltaFHatSub d ℓ) idA).comp (deltaFMinusCoact d ℓ))) =
      (Algebra.TensorProduct.assoc ℝ ℝ ℝ DiagramForestAlg DiagramForestAlg
        DiagramForestAlg).toAlgHom.comp
          ((Algebra.TensorProduct.map (deltaFHat d ℓ) idA).comp (deltaFMinusAlg d ℓ)) := by
    rw [← AlgHom.comp_assoc, hassoc_nat, AlgHom.comp_assoc, ← AlgHom.comp_assoc
      (Algebra.TensorProduct.map (Algebra.TensorProduct.map val val) idA),
      ← Algebra.TensorProduct.map_comp, map_val_val_deltaFHatSub, AlgHom.id_comp]
    have hsplit : Algebra.TensorProduct.map ((deltaFHat d ℓ).comp val) idA =
        (Algebra.TensorProduct.map (deltaFHat d ℓ) idA).comp
          (Algebra.TensorProduct.map val idA) := by
      rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
    rw [hsplit, AlgHom.comp_assoc, map_val_id_deltaFMinusCoact]
  have hemb : emb.comp ((Algebra.TensorProduct.assoc ℝ ℝ ℝ S S DiagramForestAlg).toAlgHom.comp
      ((Algebra.TensorProduct.map (deltaFHatSub d ℓ) idA).comp (deltaFMinusCoact d ℓ))) =
      emb.comp ((Algebra.TensorProduct.map (AlgHom.id ℝ S) (deltaFMinusCoact d ℓ)).comp
        (deltaFMinusCoact d ℓ)) := by
    rw [hL, hR, deltaFMinusAlg_coassoc d ℓ]
  have hfinal := congrArg (ret.comp ·) hemb
  simpa only [← AlgHom.comp_assoc, hret, AlgHom.id_comp] using hfinal

/-- Left comodule structure on `DiagramForestAlg` over `NegDegDiagramSubalg d ℓ` via
`\Delta_\mathbf{F}^-`. -/
noncomputable instance instLeftComoduleDiagramForestAlg (d : ℕ) (ℓ : ℝ) :
    Coalgebra.LeftComodule ℝ (NegDegDiagramSubalg d ℓ) DiagramForestAlg where
  lcoact := (deltaFMinusCoact d ℓ).toLinearMap
  lcoassoc := congrArg AlgHom.toLinearMap (deltaFMinusCoact_coassoc d ℓ)
  lcounit := LinearMap.ext fun x ↦ by
    have h1 : (Coalgebra.counit (R := ℝ) (A := NegDegDiagramSubalg d ℓ)).rTensor DiagramForestAlg
        (deltaFMinusCoact d ℓ x) =
        Algebra.TensorProduct.map counitF (AlgHom.id ℝ DiagramForestAlg)
          (deltaFMinusAlg d ℓ x) := by
      rw [← map_val_id_deltaFMinusCoact d ℓ, AlgHom.comp_apply, ← AlgHom.comp_apply,
        ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
      rfl
    have h2 := AlgHom.congr_fun (rTensor_counitF_deltaFMinusAlg d ℓ) x
    simpa [LinearMap.comp_apply, Algebra.TensorProduct.lid_symm_apply] using h1.trans h2

@[simp]
theorem lcoact_diagramForestAlg (d : ℕ) (ℓ : ℝ) (x : DiagramForestAlg) :
    Coalgebra.LeftComodule.lcoact (R := ℝ) (C := NegDegDiagramSubalg d ℓ) x =
      deltaFMinusCoact d ℓ x := by rfl

/-- Projected Hopf antipode `\hat{\mathcal{A}}_\mathbf{F} = \pi_\mathbf{F}^- \circ
\mathcal{A}_\mathbf{F}` on `DiagramForestAlg`. -/
noncomputable def antipodeFHat (d : ℕ) (ℓ : ℝ) : DiagramForestAlg →ₐ[ℝ] DiagramForestAlg :=
  (projNegF d ℓ).comp (antipodeF d ℓ)

theorem antipodeFHat_apply (d : ℕ) (ℓ : ℝ) (x : DiagramForestAlg) :
    antipodeFHat d ℓ x = projNegF d ℓ (antipodeF d ℓ x) := by rfl

/-- Restriction of `\hat{\mathcal{A}}_\mathbf{F}` to `NegDegDiagramSubalg d ℓ`. -/
noncomputable def antipodeFHatSub (d : ℕ) (ℓ : ℝ) :
    NegDegDiagramSubalg d ℓ →ₐ[ℝ] NegDegDiagramSubalg d ℓ :=
  ((projNegFToSub d ℓ).comp (antipodeF d ℓ)).comp (NegDegDiagramSubalg d ℓ).val

@[simp]
theorem coe_antipodeFHatSub (d : ℕ) (ℓ : ℝ) (x : NegDegDiagramSubalg d ℓ) :
    (antipodeFHatSub d ℓ x : DiagramForestAlg) = antipodeFHat d ℓ x.1 := by rfl

private theorem projNegF_comp_mulF (d : ℕ) (ℓ : ℝ) :
    (projNegF d ℓ).comp mulF =
      mulF.comp (Algebra.TensorProduct.map (projNegF d ℓ) (projNegF d ℓ)) := by
  apply Algebra.TensorProduct.ext <;> refine MvPolynomial.algHom_ext fun x ↦ ?_ <;>
    simp [mulF_tmul]

/-- Left convolution-inverse axiom for `antipodeFHatSub d ℓ`:
`\mu \circ (\hat{\mathcal{A}}_\mathbf{F} \otimes \mathrm{id}) \circ \hat{\Delta}_\mathbf{F}^- =
\eta \circ \varepsilon`. -/
theorem mul_antipodeFHatSub_rTensor (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.lift (antipodeFHatSub d ℓ) (AlgHom.id ℝ (NegDegDiagramSubalg d ℓ))
        fun _ _ ↦ Commute.all _ _).comp (deltaFHatSub d ℓ) =
      (Algebra.ofId ℝ (NegDegDiagramSubalg d ℓ)).comp (counitFSub d ℓ) := by
  refine negDegDiagramSubalg_algHom_ext fun Γ ↦ Subtype.ext ?_
  have hlift : (NegDegDiagramSubalg d ℓ).val.comp
      (Algebra.TensorProduct.lift (antipodeFHatSub d ℓ) (AlgHom.id ℝ (NegDegDiagramSubalg d ℓ))
        fun _ _ ↦ Commute.all _ _) =
      mulF.comp ((Algebra.TensorProduct.map (antipodeFHat d ℓ) (AlgHom.id ℝ DiagramForestAlg)).comp
        (Algebra.TensorProduct.map (NegDegDiagramSubalg d ℓ).val
          (NegDegDiagramSubalg d ℓ).val)) := by
    apply Algebra.TensorProduct.ext <;>
      · refine negDegDiagramSubalg_algHom_ext fun x ↦ ?_
        simp [mulF_tmul]
  have hstep : ((NegDegDiagramSubalg d ℓ).val.comp
      ((Algebra.TensorProduct.lift (antipodeFHatSub d ℓ) (AlgHom.id ℝ (NegDegDiagramSubalg d ℓ))
        fun _ _ ↦ Commute.all _ _).comp (deltaFHatSub d ℓ))) (negDegX d ℓ Γ) =
      projNegF d ℓ (mulF (Algebra.TensorProduct.map (antipodeF d ℓ)
        (AlgHom.id ℝ DiagramForestAlg) (deltaFMinus d ℓ Γ.1))) := by
    rw [← AlgHom.comp_assoc, hlift, AlgHom.comp_assoc, AlgHom.comp_assoc,
      map_val_val_deltaFHatSub]
    simp only [AlgHom.comp_apply, Subalgebra.coe_val, coe_negDegX, deltaFHat_apply,
      deltaFMinusAlg_X]
    have hmA : (mulF.comp (Algebra.TensorProduct.map (antipodeFHat d ℓ)
        (AlgHom.id ℝ DiagramForestAlg))).comp
        (Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg) (projNegF d ℓ)) =
        (projNegF d ℓ).comp (mulF.comp (Algebra.TensorProduct.map (antipodeF d ℓ)
          (AlgHom.id ℝ DiagramForestAlg))) := by
      rw [AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, AlgHom.id_comp,
        ← AlgHom.comp_assoc, projNegF_comp_mulF, AlgHom.comp_assoc,
        ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
      rfl
    exact AlgHom.congr_fun hmA (deltaFMinus d ℓ Γ.1)
  have hval : ((Algebra.TensorProduct.lift (antipodeFHatSub d ℓ)
        (AlgHom.id ℝ (NegDegDiagramSubalg d ℓ)) fun _ _ ↦ Commute.all _ _).comp
        (deltaFHatSub d ℓ) (negDegX d ℓ Γ) : DiagramForestAlg) =
      ((NegDegDiagramSubalg d ℓ).val.comp
        ((Algebra.TensorProduct.lift (antipodeFHatSub d ℓ)
          (AlgHom.id ℝ (NegDegDiagramSubalg d ℓ)) fun _ _ ↦ Commute.all _ _).comp
          (deltaFHatSub d ℓ))) (negDegX d ℓ Γ) := rfl
  rw [hval, hstep, mul_antipodeF_deltaFMinus_eq_zero Γ.2, map_zero]
  simp

/-! #### Recursive Right Convolution Inverse on `NegDegDiagramSubalg` -/

private noncomputable def rightInvUpTo (d : ℕ) (ℓ : ℝ) : ℕ → FeynmanDiagram → DiagramForestAlg
  | 0, _ => 0
  | n + 1, Γ => by
      classical
      exact if IsNegDegDiagram d ℓ Γ then
        -MvPolynomial.X Γ - mulF (Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg)
          ((MvPolynomial.aeval (rightInvUpTo d ℓ n)).comp (projNegF d ℓ)) (deltaF d ℓ Γ))
      else 0

private theorem aeval_right_deltaF_congr (d : ℕ) (ℓ : ℝ) (Γ : FeynmanDiagram)
    {f g : FeynmanDiagram → DiagramForestAlg}
    (hfg : ∀ Γ' : FeynmanDiagram, Γ'.numVertices < Γ.numVertices → f Γ' = g Γ') :
    Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg)
        ((MvPolynomial.aeval f).comp (projNegF d ℓ)) (deltaF d ℓ Γ) =
      Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg)
        ((MvPolynomial.aeval g).comp (projNegF d ℓ)) (deltaF d ℓ Γ) := by
  classical
  induction Γ using FeynmanDiagram.ind with
  | _ G =>
    rw [deltaF_mk, concreteDeltaF_def, map_sum, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    split_ifs with hS
    · rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
      congr 1
      simp only [AlgHom.comp_apply, projNegF_X]
      split_ifs with hC
      · rw [MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        exact hfg (contract G S).toFeynmanDiagram (by simpa using contract_nv_lt G S)
      · rw [map_zero, map_zero]
    · rw [map_zero, map_zero]

private theorem rightInvUpTo_stable (d : ℕ) (ℓ : ℝ) :
    ∀ m n : ℕ, m ≤ n → ∀ Γ : FeynmanDiagram, Γ.numVertices ≤ m →
      rightInvUpTo d ℓ m Γ = rightInvUpTo d ℓ n Γ := by
  classical
  intro m
  induction m with
  | zero =>
    intro _ _ Γ hle
    exact absurd hle (by have := Γ.two_le_numVertices; omega)
  | succ m ih =>
    intro n hmn Γ hle
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have hstep : m + 1 + k = (m + k) + 1 := by omega
    rw [hstep, rightInvUpTo, rightInvUpTo]
    split_ifs with hneg
    · exact congrArg (fun t ↦ -MvPolynomial.X Γ - mulF t)
        (aeval_right_deltaF_congr d ℓ Γ fun Γ' hlt ↦
          ih (m + k) (Nat.le_add_right m k) Γ' (by omega))
    · rfl

private theorem projNegF_rightInvUpTo (d : ℕ) (ℓ : ℝ) :
    ∀ n : ℕ, ∀ Γ : FeynmanDiagram, projNegF d ℓ (rightInvUpTo d ℓ n Γ) = rightInvUpTo d ℓ n Γ := by
  classical
  intro n
  induction n with
  | zero => intro Γ; simp [rightInvUpTo]
  | succ n ih =>
    intro Γ
    rw [rightInvUpTo]
    split_ifs with hneg
    · rw [map_sub, map_neg, projNegF_X_of_negDeg hneg, ← AlgHom.comp_apply (projNegF d ℓ) mulF,
        projNegF_comp_mulF, AlgHom.comp_apply,
        ← AlgHom.comp_apply (Algebra.TensorProduct.map (projNegF d ℓ) (projNegF d ℓ)),
        ← Algebra.TensorProduct.map_comp]
      have hright : (projNegF d ℓ).comp
          ((MvPolynomial.aeval (rightInvUpTo d ℓ n)).comp (projNegF d ℓ)) =
          (MvPolynomial.aeval (rightInvUpTo d ℓ n)).comp (projNegF d ℓ) := by
        rw [← AlgHom.comp_assoc]
        congr 1
        exact MvPolynomial.algHom_ext fun Γ' ↦ by simp [ih Γ']
      rw [hright]
      have hleft : Algebra.TensorProduct.map (projNegF d ℓ)
          ((MvPolynomial.aeval (rightInvUpTo d ℓ n)).comp (projNegF d ℓ)) =
          (Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg)
            ((MvPolynomial.aeval (rightInvUpTo d ℓ n)).comp (projNegF d ℓ))).comp
              (Algebra.TensorProduct.map (projNegF d ℓ) (AlgHom.id ℝ DiagramForestAlg)) := by
        rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
      rw [AlgHom.comp_id, hleft, AlgHom.comp_apply, projNegF_left_deltaF]
    · simp

/-- Recursive right convolution inverse on `DiagramForestAlg`, defined by induction on vertex
count. -/
noncomputable def rightInvF (d : ℕ) (ℓ : ℝ) : DiagramForestAlg →ₐ[ℝ] DiagramForestAlg :=
  MvPolynomial.aeval fun Γ ↦ rightInvUpTo d ℓ Γ.numVertices Γ

theorem projNegF_comp_rightInvF (d : ℕ) (ℓ : ℝ) :
    (projNegF d ℓ).comp (rightInvF d ℓ) = rightInvF d ℓ :=
  MvPolynomial.algHom_ext fun Γ ↦ by
    simp [rightInvF, projNegF_rightInvUpTo]

private theorem rightInvF_X_of_negDeg {d : ℕ} {ℓ : ℝ} {Γ : FeynmanDiagram}
    (h : IsNegDegDiagram d ℓ Γ) :
    rightInvF d ℓ (MvPolynomial.X Γ) =
      -MvPolynomial.X Γ - mulF (Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg)
        ((rightInvF d ℓ).comp (projNegF d ℓ)) (deltaF d ℓ Γ)) := by
  classical
  have hpos : 0 < Γ.numVertices := Nat.lt_of_lt_of_le (by omega) Γ.two_le_numVertices
  rw [rightInvF, MvPolynomial.aeval_X]
  conv_lhs => rw [← Nat.sub_add_cancel hpos]
  rw [rightInvUpTo, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
  refine congrArg (fun t ↦ -MvPolynomial.X Γ - mulF t)
    (aeval_right_deltaF_congr d ℓ Γ fun Γ' hlt ↦ ?_)
  exact (rightInvUpTo_stable d ℓ Γ'.numVertices (Γ.numVertices - 1) (by omega) Γ' le_rfl).symm

/-- Recursive right convolution inverse on `NegDegDiagramSubalg d ℓ`. -/
noncomputable def rightInvFHatSub (d : ℕ) (ℓ : ℝ) :
    NegDegDiagramSubalg d ℓ →ₐ[ℝ] NegDegDiagramSubalg d ℓ :=
  ((projNegFToSub d ℓ).comp (rightInvF d ℓ)).comp (NegDegDiagramSubalg d ℓ).val

@[simp]
theorem coe_rightInvFHatSub (d : ℕ) (ℓ : ℝ) (x : NegDegDiagramSubalg d ℓ) :
    (rightInvFHatSub d ℓ x : DiagramForestAlg) = rightInvF d ℓ x.1 := by
  change projNegF d ℓ (rightInvF d ℓ x.1) = rightInvF d ℓ x.1
  exact AlgHom.congr_fun (projNegF_comp_rightInvF d ℓ) x.1

/-- Right convolution-inverse axiom for `rightInvFHatSub d ℓ`:
`\mu \circ (\mathrm{id} \otimes R) \circ \hat{\Delta}_\mathbf{F}^- = \eta \circ \varepsilon`. -/
theorem mul_rightInvFHatSub_lTensor (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.lift (AlgHom.id ℝ (NegDegDiagramSubalg d ℓ)) (rightInvFHatSub d ℓ)
        fun _ _ ↦ Commute.all _ _).comp (deltaFHatSub d ℓ) =
      (Algebra.ofId ℝ (NegDegDiagramSubalg d ℓ)).comp (counitFSub d ℓ) := by
  refine negDegDiagramSubalg_algHom_ext fun Γ ↦ Subtype.ext ?_
  have hlift : (NegDegDiagramSubalg d ℓ).val.comp
      (Algebra.TensorProduct.lift (AlgHom.id ℝ (NegDegDiagramSubalg d ℓ)) (rightInvFHatSub d ℓ)
        fun _ _ ↦ Commute.all _ _) =
      mulF.comp ((Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg) (rightInvF d ℓ)).comp
        (Algebra.TensorProduct.map (NegDegDiagramSubalg d ℓ).val
          (NegDegDiagramSubalg d ℓ).val)) := by
    apply Algebra.TensorProduct.ext <;>
      · refine negDegDiagramSubalg_algHom_ext fun x ↦ ?_
        simp [mulF_tmul]
  have hstep : ((NegDegDiagramSubalg d ℓ).val.comp
      ((Algebra.TensorProduct.lift (AlgHom.id ℝ (NegDegDiagramSubalg d ℓ)) (rightInvFHatSub d ℓ)
        fun _ _ ↦ Commute.all _ _).comp (deltaFHatSub d ℓ))) (negDegX d ℓ Γ) =
      mulF (Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg)
        ((rightInvF d ℓ).comp (projNegF d ℓ)) (deltaFMinus d ℓ Γ.1)) := by
    rw [← AlgHom.comp_assoc, hlift, AlgHom.comp_assoc, AlgHom.comp_assoc,
      map_val_val_deltaFHatSub]
    simp only [AlgHom.comp_apply, Subalgebra.coe_val, coe_negDegX, deltaFHat_apply,
      deltaFMinusAlg_X]
    change (mulF.comp ((Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg)
        (rightInvF d ℓ)).comp
      (Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg) (projNegF d ℓ))))
      (deltaFMinus d ℓ Γ.1) = _
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
    rfl
  have hval : ((Algebra.TensorProduct.lift (AlgHom.id ℝ (NegDegDiagramSubalg d ℓ))
        (rightInvFHatSub d ℓ) fun _ _ ↦ Commute.all _ _).comp (deltaFHatSub d ℓ)
        (negDegX d ℓ Γ) : DiagramForestAlg) =
      ((NegDegDiagramSubalg d ℓ).val.comp
        ((Algebra.TensorProduct.lift (AlgHom.id ℝ (NegDegDiagramSubalg d ℓ)) (rightInvFHatSub d ℓ)
          fun _ _ ↦ Commute.all _ _).comp (deltaFHatSub d ℓ))) (negDegX d ℓ Γ) := rfl
  rw [hval, hstep, deltaFMinus_def, map_add, map_add, map_add, map_add,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    AlgHom.id_apply, AlgHom.comp_apply, AlgHom.comp_apply, projNegF_X_of_negDeg Γ.2, map_one,
    map_one, mulF_tmul, mulF_tmul, one_mul, mul_one, rightInvF_X_of_negDeg Γ.2]
  simp only [AlgHom.comp_apply, counitFSub_negDegX, map_zero, ZeroMemClass.coe_zero]
  ring

/-- The projected antipode `antipodeFHatSub d ℓ` equals the recursive right convolution inverse
`rightInvFHatSub d ℓ` by uniqueness of two-sided convolution inverses. -/
theorem antipodeFHatSub_eq_rightInvFHatSub (d : ℕ) (ℓ : ℝ) :
    antipodeFHatSub d ℓ = rightInvFHatSub d ℓ := by
  let S := NegDegDiagramSubalg d ℓ
  have hL : WithConv.toConv (antipodeFHatSub d ℓ).toLinearMap *
      WithConv.toConv (LinearMap.id : S →ₗ[ℝ] S) = 1 := by
    apply WithConv.ext
    have h0 := congrArg AlgHom.toLinearMap (mul_antipodeFHatSub_rTensor d ℓ)
    rw [← Algebra.TensorProduct.lmul'_comp_map] at h0
    exact h0
  have hR : WithConv.toConv (LinearMap.id : S →ₗ[ℝ] S) *
      WithConv.toConv (rightInvFHatSub d ℓ).toLinearMap = 1 := by
    apply WithConv.ext
    have h0 := congrArg AlgHom.toLinearMap (mul_rightInvFHatSub_lTensor d ℓ)
    rw [← Algebra.TensorProduct.lmul'_comp_map] at h0
    exact h0
  have heq : WithConv.toConv (antipodeFHatSub d ℓ).toLinearMap =
      WithConv.toConv (rightInvFHatSub d ℓ).toLinearMap :=
    left_inv_eq_right_inv hL hR
  exact AlgHom.ext fun x ↦ LinearMap.congr_fun (congrArg WithConv.ofConv heq) x

/-- Right convolution-inverse axiom for `antipodeFHatSub d ℓ`. -/
theorem mul_antipodeFHatSub_lTensor (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.lift (AlgHom.id ℝ (NegDegDiagramSubalg d ℓ)) (antipodeFHatSub d ℓ)
        fun _ _ ↦ Commute.all _ _).comp (deltaFHatSub d ℓ) =
      (Algebra.ofId ℝ (NegDegDiagramSubalg d ℓ)).comp (counitFSub d ℓ) := by
  rw [antipodeFHatSub_eq_rightInvFHatSub]
  exact mul_rightInvFHatSub_lTensor d ℓ

/-- Hopf algebra structure on the negative-degree forest subalgebra
`\langle \mathcal{F}_- \rangle`. -/
noncomputable instance instHopfAlgebraNegDegDiagramSubalg (d : ℕ) (ℓ : ℝ) :
    HopfAlgebra ℝ (NegDegDiagramSubalg d ℓ) :=
  HopfAlgebra.ofAlgHom (antipodeFHatSub d ℓ)
    (mul_antipodeFHatSub_rTensor d ℓ)
    (mul_antipodeFHatSub_lTensor d ℓ)

@[simp]
theorem antipode_negDegDiagramSubalg (d : ℕ) (ℓ : ℝ) (x : NegDegDiagramSubalg d ℓ) :
    HopfAlgebra.antipode ℝ x = antipodeFHatSub d ℓ x := by rfl

/-! ### Section 3: Character Group and Renormalisation Action -/

/-- A character of the negative-degree Feynman-diagram Hopf algebra `\langle \mathcal{F}_- \rangle`
(an element of `\mathcal{G}_\mathbf{F}^-`). -/
@[ext]
structure DiagramChar (d : ℕ) (ℓ : ℝ) where
  /-- Underlying `ℝ`-algebra homomorphism `\langle \mathcal{F}_- \rangle \to \mathbb{R}`. -/
  toAlgHom : NegDegDiagramSubalg d ℓ →ₐ[ℝ] ℝ

namespace DiagramChar

variable {d : ℕ} {ℓ : ℝ}

/-- Underlying element of the convolution dual `WithConv (NegDegDiagramSubalg d ℓ →ₗ[ℝ] ℝ)`. -/
noncomputable def toConvDual (f : DiagramChar d ℓ) :
    WithConv (NegDegDiagramSubalg d ℓ →ₗ[ℝ] ℝ) :=
  WithConv.toConv f.toAlgHom.toLinearMap

theorem toConvDual_injective : Function.Injective (toConvDual (d := d) (ℓ := ℓ)) := by
  intro f g h
  ext x
  exact LinearMap.congr_fun (congrArg WithConv.ofConv h) x

/-- Convolution product `f \star_\mathbf{F}^- g = (f \otimes g) \circ \hat{\Delta}_\mathbf{F}^-`
on characters of `\langle \mathcal{F}_- \rangle`. -/
noncomputable def mul (f g : DiagramChar d ℓ) : DiagramChar d ℓ where
  toAlgHom :=
    (Algebra.TensorProduct.lmul' ℝ).comp
      ((Algebra.TensorProduct.map f.toAlgHom g.toAlgHom).comp (deltaFHatSub d ℓ))

/-- Unit character `1 = \varepsilon_\mathbf{F}|_{\langle \mathcal{F}_- \rangle}`. -/
noncomputable def one (d : ℕ) (ℓ : ℝ) : DiagramChar d ℓ where
  toAlgHom := counitFSub d ℓ

/-- Inverse character `f^{-1} = f \circ \hat{\mathcal{A}}_\mathbf{F}`. -/
noncomputable def inv (f : DiagramChar d ℓ) : DiagramChar d ℓ where
  toAlgHom := f.toAlgHom.comp (antipodeFHatSub d ℓ)

private theorem toConvDual_mul (f g : DiagramChar d ℓ) :
    toConvDual (mul f g) = toConvDual f * toConvDual g := by
  apply WithConv.ext
  rfl

private theorem toConvDual_one :
    toConvDual (one d ℓ) = (1 : WithConv (NegDegDiagramSubalg d ℓ →ₗ[ℝ] ℝ)) := by
  apply WithConv.ext
  ext x
  simp [toConvDual, one]

private theorem toConvDual_inv_mul (f : DiagramChar d ℓ) :
    toConvDual (mul (inv f) f) = (1 : WithConv (NegDegDiagramSubalg d ℓ →ₗ[ℝ] ℝ)) := by
  rw [toConvDual_mul]
  have hS : WithConv.toConv (antipodeFHatSub d ℓ).toLinearMap *
      WithConv.toConv (LinearMap.id :
        NegDegDiagramSubalg d ℓ →ₗ[ℝ] NegDegDiagramSubalg d ℓ) = 1 := by
    apply WithConv.ext
    have h0 := congrArg AlgHom.toLinearMap (mul_antipodeFHatSub_rTensor d ℓ)
    rw [← Algebra.TensorProduct.lmul'_comp_map] at h0
    exact h0
  have h1 := LinearMap.algHom_comp_convMul_distrib f.toAlgHom
    (WithConv.toConv (antipodeFHatSub d ℓ).toLinearMap)
    (WithConv.toConv (LinearMap.id : NegDegDiagramSubalg d ℓ →ₗ[ℝ] NegDegDiagramSubalg d ℓ))
  rw [hS, LinearMap.algHom_comp_convOne] at h1
  exact WithConv.ext h1.symm

/-- Group structure on the character group `\mathcal{G}_\mathbf{F}^-` under convolution product
`\star_\mathbf{F}^-`, counit identity, and antipode inverse. -/
noncomputable instance instGroupDiagramChar : Group (DiagramChar d ℓ) where
  mul := mul
  one := one d ℓ
  inv := inv
  mul_assoc f g h := toConvDual_injective (by
    change toConvDual (mul (mul f g) h) = toConvDual (mul f (mul g h))
    simp only [toConvDual_mul, mul_assoc])
  one_mul f := toConvDual_injective (by
    change toConvDual (mul (one d ℓ) f) = toConvDual f
    simp only [toConvDual_mul, toConvDual_one, one_mul])
  mul_one f := toConvDual_injective (by
    change toConvDual (mul f (one d ℓ)) = toConvDual f
    simp only [toConvDual_mul, toConvDual_one, mul_one])
  inv_mul_cancel f := toConvDual_injective (by
    change toConvDual (mul (inv f) f) = toConvDual (one d ℓ)
    rw [toConvDual_inv_mul, toConvDual_one])

@[simp]
theorem one_toAlgHom : (1 : DiagramChar d ℓ).toAlgHom = counitFSub d ℓ := by rfl

@[simp]
theorem mul_toAlgHom (f g : DiagramChar d ℓ) :
    (f * g).toAlgHom =
      (Algebra.TensorProduct.lmul' ℝ).comp
        ((Algebra.TensorProduct.map f.toAlgHom g.toAlgHom).comp (deltaFHatSub d ℓ)) := by rfl

@[simp]
theorem inv_toAlgHom (f : DiagramChar d ℓ) :
    f⁻¹.toAlgHom = f.toAlgHom.comp (antipodeFHatSub d ℓ) := by rfl

theorem mul_apply (f g : DiagramChar d ℓ) (x : NegDegDiagramSubalg d ℓ) :
    (f * g).toAlgHom x =
      Algebra.TensorProduct.lmul' ℝ
        (Algebra.TensorProduct.map f.toAlgHom g.toAlgHom (deltaFHatSub d ℓ x)) := by rfl

theorem inv_apply (f : DiagramChar d ℓ) (x : NegDegDiagramSubalg d ℓ) :
    f⁻¹.toAlgHom x = f.toAlgHom (antipodeFHatSub d ℓ x) := by rfl

end DiagramChar

/-- Renormalisation algebra endomorphism `M_f = (f \otimes \mathrm{id}) \circ \Delta_\mathbf{F}^-`
associated to a character `f \in \mathcal{G}_\mathbf{F}^-`. -/
noncomputable def renormMapF {d : ℕ} {ℓ : ℝ} (f : DiagramChar d ℓ) :
    DiagramForestAlg →ₐ[ℝ] DiagramForestAlg :=
  (Algebra.TensorProduct.lid ℝ DiagramForestAlg).toAlgHom.comp
    ((Algebra.TensorProduct.map f.toAlgHom (AlgHom.id ℝ DiagramForestAlg)).comp
      (deltaFMinusCoact d ℓ))

theorem renormMapF_apply {d : ℕ} {ℓ : ℝ} (f : DiagramChar d ℓ) (x : DiagramForestAlg) :
    renormMapF f x =
      _root_.TensorProduct.lid ℝ DiagramForestAlg
        ((f.toAlgHom.toLinearMap).rTensor DiagramForestAlg (deltaFMinusCoact d ℓ x)) := by rfl

/-- The unit character induces the identity renormalisation map. -/
@[simp]
theorem renormMapF_one (d : ℕ) (ℓ : ℝ) :
    renormMapF (1 : DiagramChar d ℓ) = AlgHom.id ℝ DiagramForestAlg := by
  refine MvPolynomial.algHom_ext fun Γ ↦ ?_
  rw [renormMapF_apply, DiagramChar.one_toAlgHom, AlgHom.id_apply]
  exact Coalgebra.LeftComodule.lid_rTensor_counit_lcoact (R := ℝ)
    (C := NegDegDiagramSubalg d ℓ) (MvPolynomial.X Γ)

/-- Exact composition law for renormalisation maps under left-comodule contraction:
`M_{f \star_\mathbf{F}^- g} = M_g \circ M_f`. Because `\hat{\Delta}_\mathbf{F}^-` is
non-cocommutative, this reverses the forward order displayed at `multi_indices_QFT.tex:2975`
(see Note 5 and `RenormOrderExample.lean`: `renormMapF_comp_ne_mul`). -/
theorem renormMapF_mul {d : ℕ} {ℓ : ℝ} (f g : DiagramChar d ℓ) :
    renormMapF (f * g) = (renormMapF g).comp (renormMapF f) := by
  refine MvPolynomial.algHom_ext fun Γ ↦ ?_
  rw [AlgHom.comp_apply, renormMapF_apply, renormMapF_apply, renormMapF_apply]
  symm
  have h := Coalgebra.LeftComodule.lid_rTensor_lcoact_comp
    (R := ℝ) (C := NegDegDiagramSubalg d ℓ) (M := DiagramForestAlg)
    g.toConvDual f.toConvDual (MvPolynomial.X Γ)
  have hmul : (f.toConvDual * g.toConvDual).ofConv = (f * g).toAlgHom.toLinearMap := by
    rw [← DiagramChar.toConvDual_mul f g]
    rfl
  rw [hmul] at h
  exact h

/-- Evaluating the counit after `renormMapF f` on a negative-degree element recovers `f`. -/
theorem counitF_renormMapF {d : ℕ} {ℓ : ℝ} (f : DiagramChar d ℓ) (x : NegDegDiagramSubalg d ℓ) :
    counitF (renormMapF f x.1) = f.toAlgHom x := by
  have hcomm : counitF.comp (Algebra.TensorProduct.lid ℝ DiagramForestAlg).toAlgHom =
      (Algebra.TensorProduct.lid ℝ ℝ).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) counitF) := by
    apply Algebra.TensorProduct.ext
    · ext
    · refine MvPolynomial.algHom_ext fun Γ' ↦ ?_
      simp
  have h1 : counitF.comp (renormMapF f) =
      (Algebra.TensorProduct.lid ℝ ℝ).toAlgHom.comp
        ((Algebra.TensorProduct.map f.toAlgHom counitF).comp (deltaFMinusCoact d ℓ)) := by
    rw [renormMapF, ← AlgHom.comp_assoc, hcomm, AlgHom.comp_assoc,
      ← AlgHom.comp_assoc (Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) counitF),
      ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
  have hx := AlgHom.congr_fun h1 x.1
  rw [AlgHom.comp_apply] at hx
  rw [hx]
  have hcoact : (Algebra.TensorProduct.map f.toAlgHom counitF) (deltaFMinusCoact d ℓ x.1) =
      Algebra.TensorProduct.map f.toAlgHom (counitFSub d ℓ) (deltaFHatSub d ℓ x) := by
    have hhat : deltaFHatSub d ℓ x =
        Algebra.TensorProduct.map (projNegFToSub d ℓ) (projNegFToSub d ℓ)
          (deltaFMinusAlg d ℓ x.1) := by
      rw [deltaFHatSub, AlgHom.comp_apply, AlgHom.comp_apply, Subalgebra.coe_val, deltaFHat_apply,
        ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id]
      have hpp : (projNegFToSub d ℓ).comp (projNegF d ℓ) = projNegFToSub d ℓ := by
        refine MvPolynomial.algHom_ext fun Γ ↦ ?_
        exact Subtype.ext (AlgHom.congr_fun (projNegF_comp_projNegF d ℓ) (MvPolynomial.X Γ))
      rw [hpp]
    rw [hhat]
    change (Algebra.TensorProduct.map f.toAlgHom counitF)
        ((Algebra.TensorProduct.map (projNegFToSub d ℓ) (AlgHom.id ℝ DiagramForestAlg))
          (deltaFMinusAlg d ℓ x.1)) =
      ((Algebra.TensorProduct.map f.toAlgHom (counitFSub d ℓ)).comp
        (Algebra.TensorProduct.map (projNegFToSub d ℓ) (projNegFToSub d ℓ)))
          (deltaFMinusAlg d ℓ x.1)
    rw [← AlgHom.comp_apply (Algebra.TensorProduct.map f.toAlgHom counitF),
      ← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id,
      counitFSub_comp_projNegFToSub]
  change (Algebra.TensorProduct.lid ℝ ℝ).toAlgHom
    ((Algebra.TensorProduct.map f.toAlgHom counitF) (deltaFMinusCoact d ℓ x.1)) = _
  rw [hcoact]
  have hr : (Algebra.TensorProduct.map f.toAlgHom (counitFSub d ℓ)) (deltaFHatSub d ℓ x) =
      (Algebra.TensorProduct.map f.toAlgHom (AlgHom.id ℝ ℝ))
        (((Algebra.TensorProduct.map (AlgHom.id ℝ (NegDegDiagramSubalg d ℓ)) (counitFSub d ℓ)).comp
          (deltaFHatSub d ℓ)) x) := by
    rw [AlgHom.comp_apply]
    symm
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, AlgHom.id_comp]
  rw [hr, deltaFHatSub_lTensor_counit]
  simp [Algebra.TensorProduct.rid_symm_apply]

/-- The BPHZ character `\Pi_\mathbf{F}^{\mathrm{BPHZ}} = \Pi_\mathbf{F} \circ
\mathcal{A}_\mathbf{F}` on `NegDegDiagramSubalg d ℓ` (`eq:BPHZ`). -/
noncomputable def bphzCharF {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ z, K (-z) = K z) (ℓ : ℝ) : DiagramChar d ℓ where
  toAlgHom := (piFAlg Λ K hK).comp ((antipodeF d ℓ).comp (NegDegDiagramSubalg d ℓ).val)

@[simp]
theorem bphzCharF_apply {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ z, K (-z) = K z) (ℓ : ℝ)
    (x : NegDegDiagramSubalg d ℓ) :
    (bphzCharF Λ K hK ℓ).toAlgHom x = piFAlg Λ K hK (antipodeF d ℓ x.1) := by rfl

/-- The BPHZ renormalisation map `\hat{M}_\mathbf{F} = (\Pi_\mathbf{F} \circ
\mathcal{A}_\mathbf{F} \otimes \mathrm{id}) \circ \Delta_\mathbf{F}^-` (`eq:BPHZ_martin`). -/
noncomputable def renormFHat (d : ℕ) (ℓ : ℝ) (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ z, K (-z) = K z) :
    DiagramForestAlg →ₐ[ℝ] DiagramForestAlg :=
  renormMapF (bphzCharF Λ K hK ℓ)

/-- Direct formula for `\hat{M}_\mathbf{F}` in terms of `deltaFMinusAlg`. -/
theorem renormFHat_eq_comp_deltaFMinusAlg (d : ℕ) (ℓ : ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (hK : ∀ z, K (-z) = K z) :
    renormFHat d ℓ Λ K hK =
      (Algebra.TensorProduct.lid ℝ DiagramForestAlg).toAlgHom.comp
        ((Algebra.TensorProduct.map ((piFAlg Λ K hK).comp (antipodeF d ℓ))
          (AlgHom.id ℝ DiagramForestAlg)).comp (deltaFMinusAlg d ℓ)) := by
  rw [renormFHat, renormMapF, deltaFMinusCoact, ← AlgHom.comp_assoc
    (Algebra.TensorProduct.map _ _), ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
  congr 2
  rw [bphzCharF, AlgHom.comp_assoc, AlgHom.comp_assoc, val_comp_projNegFToSub,
    antipodeF_comp_projNegF]

/-- Projecting the primitive term in `\Delta_\mathbf{F}^-` leaves the BPHZ renormalisation map
`\hat{M}_\mathbf{F}` unchanged, because `\mathcal{A}_\mathbf{F} \circ \pi_\mathbf{F}^- =
\mathcal{A}_\mathbf{F}`. -/
theorem renormFHat_eq_unproj (d : ℕ) (ℓ : ℝ)
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (hK : ∀ z, K (-z) = K z) :
    renormFHat d ℓ Λ K hK =
      (Algebra.TensorProduct.lid ℝ DiagramForestAlg).toAlgHom.comp
        ((Algebra.TensorProduct.map ((piFAlg Λ K hK).comp (antipodeF d ℓ))
          (AlgHom.id ℝ DiagramForestAlg)).comp (deltaFMinusUnprojAlg d ℓ)) := by
  rw [renormFHat_eq_comp_deltaFMinusAlg]
  refine MvPolynomial.algHom_ext fun Γ ↦ ?_
  simp only [AlgHom.comp_apply, deltaFMinusAlg_X, deltaFMinusUnprojAlg_X, deltaFMinus_def,
    deltaFMinusUnproj_def, map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
  congr 2
  have hcomp : ((piFAlg Λ K hK).comp (antipodeF d ℓ)) (projNegF d ℓ (MvPolynomial.X Γ)) =
      ((piFAlg Λ K hK).comp (antipodeF d ℓ)) (MvPolynomial.X Γ) := by
    rw [← AlgHom.comp_apply, AlgHom.comp_assoc, antipodeF_comp_projNegF]
  exact congrArg (fun z ↦ (Algebra.TensorProduct.lid ℝ DiagramForestAlg).toAlgHom
    (z ⊗ₜ[ℝ] (1 : DiagramForestAlg))) hcomp

/-- BPHZ vanishing identity: `\Pi_\mathbf{F}(\hat{M}_\mathbf{F}(\Gamma)) = 0` for every
negative-degree Feynman diagram `\Gamma \in \mathbf{F}_-`. -/
theorem piFAlg_renormFHat_of_negDeg {d : ℕ} {ℓ : ℝ}
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (hK : ∀ z, K (-z) = K z) {Γ : FeynmanDiagram} (hΓ : IsNegDegDiagram d ℓ Γ) :
    piFAlg Λ K hK (renormFHat d ℓ Λ K hK (MvPolynomial.X Γ)) = 0 := by
  have hcomm : (piFAlg Λ K hK).comp
      ((Algebra.TensorProduct.lid ℝ DiagramForestAlg).toAlgHom.comp
        (Algebra.TensorProduct.map ((piFAlg Λ K hK).comp (antipodeF d ℓ))
          (AlgHom.id ℝ DiagramForestAlg))) =
      (piFAlg Λ K hK).comp (mulF.comp
        (Algebra.TensorProduct.map (antipodeF d ℓ) (AlgHom.id ℝ DiagramForestAlg))) := by
    apply Algebra.TensorProduct.ext <;>
      · refine MvPolynomial.algHom_ext fun x ↦ ?_
        simp [mulF_tmul]
  rw [renormFHat_eq_comp_deltaFMinusAlg, AlgHom.comp_apply, AlgHom.comp_apply, deltaFMinusAlg_X]
  change ((piFAlg Λ K hK).comp
      ((Algebra.TensorProduct.lid ℝ DiagramForestAlg).toAlgHom.comp
        (Algebra.TensorProduct.map ((piFAlg Λ K hK).comp (antipodeF d ℓ))
          (AlgHom.id ℝ DiagramForestAlg)))) (deltaFMinus d ℓ Γ) = 0
  rw [hcomm]
  simp only [AlgHom.comp_apply, mul_antipodeF_deltaFMinus_eq_zero hΓ, map_zero]

/-! ### Section 4: Note 2 Counterexample on `deltaFMinusUnproj` -/

/-- The concrete 2-edge dipole (`concreteBanana 2`) used for the `Φ^4_3` Note 2 counterexample.
-/
def erratum2DipoleConcrete : ConcreteDiagram :=
  concreteBanana 2 (by norm_num)

/-- Isomorphism class of the 2-edge dipole in `Φ^4_3` (`d = 3, \ell = -1`). -/
def erratum2Dipole : FeynmanDiagram :=
  erratum2DipoleConcrete.toFeynmanDiagram

private theorem erratum2DipoleConcrete_nv : erratum2DipoleConcrete.nv = 2 := by
  have h1 : multiNorm (countingMapRaw erratum2DipoleConcrete.toFeynmanDiagram) =
      erratum2DipoleConcrete.nv := by
    rw [multiNorm_countingMapRaw, FeynmanDiagram.numVertices_mk]
  rw [countingMapRaw_mk, erratum2DipoleConcrete, concreteBanana_countingMapRaw,
    multiNorm_single] at h1
  exact h1.symm

private theorem erratum2DipoleConcrete_ne : erratum2DipoleConcrete.ne = 2 := by
  have h1 : multiEdgeSum (countingMapRaw erratum2DipoleConcrete.toFeynmanDiagram) =
      2 * erratum2DipoleConcrete.ne := by
    rw [multiEdgeSum_countingMapRaw, FeynmanDiagram.numEdges_mk]
  rw [countingMapRaw_mk, erratum2DipoleConcrete, concreteBanana_countingMapRaw,
    multiEdgeSum_single] at h1
  change 2 * 2 = 2 * erratum2DipoleConcrete.ne at h1
  omega

/-- In `Φ^4_3` (`d = 3, \ell = -1`), the 2-edge dipole has strictly positive degree `+1`. -/
theorem diagramDeg_erratum2Dipole : diagramDeg 3 (-1) erratum2Dipole = 1 := by
  rw [diagramDeg_def, erratum2Dipole, FeynmanDiagram.numEdges_mk, FeynmanDiagram.numVertices_mk,
    erratum2DipoleConcrete_ne, erratum2DipoleConcrete_nv]
  norm_num

/-- In `Φ^4_3` (`d = 3, \ell = -1`), the 2-edge dipole does not have non-positive degree. -/
theorem not_isNegDegDiagram_erratum2Dipole : ¬ IsNegDegDiagram 3 (-1) erratum2Dipole := by
  rw [isNegDegDiagram_iff, diagramDeg_erratum2Dipole]
  norm_num

/-- The 2-edge dipole has no proper `≥ 2`-vertex admissible subforests. -/
theorem isEmpty_admissibleSubforest_erratum2Dipole :
    IsEmpty (AdmissibleSubforest erratum2DipoleConcrete) :=
  ⟨fun S ↦ by
    obtain ⟨V, hV⟩ := S.blocks_nonempty
    have hge : 2 ≤ V.card := (isConnectedVertexBlock_iff.mp (S.blocks_valid V hV)).1
    have hlt : V.card < erratum2DipoleConcrete.nv := S.block_card_lt hV
    have hnv : erratum2DipoleConcrete.nv = 2 := erratum2DipoleConcrete_nv
    omega⟩

/-- The reduced coproduct `\Delta_\mathbf{F}` vanishes on the 2-edge dipole. -/
theorem deltaF_erratum2Dipole : deltaF 3 (-1) erratum2Dipole = 0 := by
  classical
  rw [erratum2Dipole, deltaF_mk, concreteDeltaF_def]
  exact Finset.sum_eq_zero fun S _ ↦ isEmpty_admissibleSubforest_erratum2Dipole.elim S

/-- Explicit evaluation of `deltaFMinusUnproj` on the 2-edge dipole in `Φ^4_3`. -/
theorem deltaFMinusUnproj_erratum2Dipole :
    deltaFMinusUnproj 3 (-1) erratum2Dipole =
      1 ⊗ₜ[ℝ] MvPolynomial.X erratum2Dipole + MvPolynomial.X erratum2Dipole ⊗ₜ[ℝ] 1 := by
  rw [deltaFMinusUnproj_def, deltaF_erratum2Dipole, add_zero]

/-- Explicit evaluation of the projected coproduct `deltaFMinus` on the 2-edge dipole in `Φ^4_3`.
-/
theorem deltaFMinus_erratum2Dipole :
    deltaFMinus 3 (-1) erratum2Dipole = 1 ⊗ₜ[ℝ] MvPolynomial.X erratum2Dipole := by
  rw [deltaFMinus_def, projNegF_X_of_not_negDeg not_isNegDegDiagram_erratum2Dipole,
    TensorProduct.zero_tmul, add_zero, deltaF_erratum2Dipole, add_zero]

/-- Note 2 (target-range failure): the left tensor factor of
`deltaFMinusUnproj 3 (-1) erratum2Dipole` does not lie in `NegDegDiagramSubalg 3 (-1)`. -/
theorem deltaFMinusUnproj_erratum2Dipole_not_mem_subalg :
    ¬ ∃ z : NegDegDiagramSubalg 3 (-1) ⊗[ℝ] DiagramForestAlg,
        Algebra.TensorProduct.map (NegDegDiagramSubalg 3 (-1)).val
          (AlgHom.id ℝ DiagramForestAlg) z = deltaFMinusUnproj 3 (-1) erratum2Dipole := by
  rintro ⟨z, hz⟩
  have hfix : Algebra.TensorProduct.map (projNegF 3 (-1)) (AlgHom.id ℝ DiagramForestAlg)
      (deltaFMinusUnproj 3 (-1) erratum2Dipole) = deltaFMinusUnproj 3 (-1) erratum2Dipole := by
    rw [← hz, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, projNegF_comp_val,
      AlgHom.id_comp]
  rw [deltaFMinusUnproj_erratum2Dipole, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, AlgHom.id_apply,
    projNegF_X_of_not_negDeg not_isNegDegDiagram_erratum2Dipole, TensorProduct.zero_tmul,
    add_zero] at hfix
  have hzero : (MvPolynomial.X erratum2Dipole : DiagramForestAlg) ⊗ₜ[ℝ]
      (1 : DiagramForestAlg) = 0 := by
    have hsub := congrArg (fun t : DiagramForestAlg ⊗[ℝ] DiagramForestAlg ↦
      t - (1 : DiagramForestAlg) ⊗ₜ[ℝ] MvPolynomial.X erratum2Dipole) hfix.symm
    simpa using hsub
  have hrid := congrArg
    ((Algebra.TensorProduct.rid ℝ ℝ DiagramForestAlg).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg) counitF)) hzero
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
    map_zero, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.rid_tmul, one_smul] at hrid
  exact MvPolynomial.X_ne_zero erratum2Dipole hrid

/-- Unprojected version of `\hat{\Delta}_\mathbf{F}^- = (\mathrm{id} \otimes \pi_\mathbf{F}^-)
\circ \Delta_\mathbf{F}^-` using `deltaFMinusUnprojAlg`. -/
noncomputable def deltaFHatUnproj (d : ℕ) (ℓ : ℝ) :
    DiagramForestAlg →ₐ[ℝ] DiagramForestAlg ⊗[ℝ] DiagramForestAlg :=
  (Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg) (projNegF d ℓ)).comp
    (deltaFMinusUnprojAlg d ℓ)

private noncomputable def evalOneF : DiagramForestAlg →ₐ[ℝ] ℝ :=
  MvPolynomial.aeval fun _ : FeynmanDiagram ↦ (1 : ℝ)

private noncomputable def middleProbeF :
    DiagramForestAlg ⊗[ℝ] (DiagramForestAlg ⊗[ℝ] DiagramForestAlg) →ₐ[ℝ] ℝ :=
  (Algebra.TensorProduct.lmul' ℝ).comp
    (Algebra.TensorProduct.map counitF
      ((Algebra.TensorProduct.lmul' ℝ).comp (Algebra.TensorProduct.map evalOneF counitF)))

private theorem middleProbeF_tmul (a b c : DiagramForestAlg) :
    middleProbeF (a ⊗ₜ[ℝ] (b ⊗ₜ[ℝ] c)) = counitF a * (evalOneF b * counitF c) := by
  simp [middleProbeF]

/-- Note 2 (coaction coassociativity failure against `deltaFHatUnproj`): at the `Φ^4_3` 2-edge
dipole `erratum2Dipole`,
`(\mathrm{id} \otimes \Delta_{\mathrm{unproj}}) \circ \Delta_{\mathrm{unproj}} \neq
\mathrm{assoc} \circ (\hat{\Delta}_{\mathrm{unproj}} \otimes \mathrm{id}) \circ
\Delta_{\mathrm{unproj}}`. -/
theorem deltaFMinusUnproj_coassoc_fails :
    Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg) (deltaFMinusUnprojAlg 3 (-1))
        (deltaFMinusUnprojAlg 3 (-1) (MvPolynomial.X erratum2Dipole)) ≠
      Algebra.TensorProduct.assoc ℝ ℝ ℝ DiagramForestAlg DiagramForestAlg DiagramForestAlg
        (Algebra.TensorProduct.map (deltaFHatUnproj 3 (-1)) (AlgHom.id ℝ DiagramForestAlg)
          (deltaFMinusUnprojAlg 3 (-1) (MvPolynomial.X erratum2Dipole))) := by
  intro heq
  have hprobe := congrArg middleProbeF heq
  have hhat : deltaFHatUnproj 3 (-1) (MvPolynomial.X erratum2Dipole) =
      MvPolynomial.X erratum2Dipole ⊗ₜ[ℝ] 1 := by
    rw [deltaFHatUnproj, AlgHom.comp_apply, deltaFMinusUnprojAlg_X,
      deltaFMinusUnproj_erratum2Dipole, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.id_apply,
      projNegF_X_of_not_negDeg not_isNegDegDiagram_erratum2Dipole, map_one,
      TensorProduct.tmul_zero, zero_add]
  rw [deltaFMinusUnprojAlg_X, deltaFMinusUnproj_erratum2Dipole] at hprobe
  simp only [map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, deltaFMinusUnprojAlg_X,
    deltaFMinusUnproj_erratum2Dipole, map_one, hhat, Algebra.TensorProduct.one_def,
    TensorProduct.tmul_add, Algebra.TensorProduct.assoc_tmul, middleProbeF_tmul,
    counitF_X, evalOneF, MvPolynomial.aeval_X] at hprobe
  norm_num at hprobe

/-- Note 2 (coaction coassociativity failure against `deltaFHat`): at `erratum2Dipole`,
`deltaFMinusUnprojAlg` also fails coaction coassociativity with the projected coproduct
`deltaFHat 3 (-1)`. -/
theorem deltaFMinusUnproj_coassoc_hat_fails :
    Algebra.TensorProduct.map (AlgHom.id ℝ DiagramForestAlg) (deltaFMinusUnprojAlg 3 (-1))
        (deltaFMinusUnprojAlg 3 (-1) (MvPolynomial.X erratum2Dipole)) ≠
      Algebra.TensorProduct.assoc ℝ ℝ ℝ DiagramForestAlg DiagramForestAlg DiagramForestAlg
        (Algebra.TensorProduct.map (deltaFHat 3 (-1)) (AlgHom.id ℝ DiagramForestAlg)
          (deltaFMinusUnprojAlg 3 (-1) (MvPolynomial.X erratum2Dipole))) := by
  intro heq
  have hprobe := congrArg middleProbeF heq
  have hhat : deltaFHat 3 (-1) (MvPolynomial.X erratum2Dipole) = 0 := by
    rw [deltaFHat_apply, deltaFMinusAlg_X, deltaFMinus_erratum2Dipole,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      projNegF_X_of_not_negDeg not_isNegDegDiagram_erratum2Dipole, TensorProduct.tmul_zero]
  rw [deltaFMinusUnprojAlg_X, deltaFMinusUnproj_erratum2Dipole] at hprobe
  simp only [map_add, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, deltaFMinusUnprojAlg_X,
    deltaFMinusUnproj_erratum2Dipole, map_one, hhat, TensorProduct.zero_tmul, map_zero,
    Algebra.TensorProduct.one_def, TensorProduct.tmul_add, Algebra.TensorProduct.assoc_tmul,
    middleProbeF_tmul, counitF_X, evalOneF, MvPolynomial.aeval_X] at hprobe
  norm_num at hprobe

end

end Papers.arxiv_2501_08151
