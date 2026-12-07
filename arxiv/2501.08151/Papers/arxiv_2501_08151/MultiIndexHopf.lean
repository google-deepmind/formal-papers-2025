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
public import Papers.arxiv_2501_08151.DiagramHopf
public import Papers.arxiv_2501_08151.Renormalisation

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-Index Hopf Algebra, Comodule, Character Group, and Morphism via `P`

Constructs the Hopf algebra `\langle \mathcal{M}_- \rangle`, the left comodule
`\langle \mathcal{M} \rangle`, the character group `\mathcal{G}_\mathbf{M}^-` and
renormalisation action `M_{f_\mathbf{M}}`, the Hopf algebra and character group morphisms
`\mathcal{G}_\mathbf{F}^- \to^* \mathcal{G}_\mathbf{M}^-` via `\mathcal{P}`, and the
`Φ^4_3` `z_2^2` counterexample for the unprojected primitive term in `\Delta_\mathbf{M}^-`, all
under standard Lean axioms.

## Main declarations

- `NegDegMultiSubalg`, `negDegMultiAlgEquiv`, `counitM`, `counitMSub`: negative-degree
  subalgebra `\langle \mathcal{M}_- \rangle`, polynomial isomorphism, and counit.
- `deltaMHatSub`, `deltaMMinusCoact`, `instBialgebraNegDegMultiSubalg`,
  `instLeftComoduleMultiIndexForestAlg`: bialgebra and left-comodule structures.
- `antipodeMHatSub`, `rightInvMHatSub`, `instHopfAlgebraNegDegMultiSubalg`: projected Hopf
  antipode `\hat{\mathcal{A}}_\mathbf{M}` and `HopfAlgebra ℝ (NegDegMultiSubalg d ℓ)`.
- `MultiIndexChar`, `instGroupMultiIndexChar`, `renormMapM`, `renormMapM_mul`, `bphzCharM`,
  `renormMapM_bphzCharM`: character group `\mathcal{G}_\mathbf{M}^-`, renormalisation action
  `M_{f_\mathbf{M}}`, and BPHZ character `\ell_\mathbf{M}^{\mathrm{BPHZ}}`.
- `mapPSub`, `pullbackCharP`, `pullbackCharP_mul`, `pullbackCharP_bphzCharF`,
  `renormMapF_comp_mapPAlg`: restriction of `\mathcal{P}`, character group homomorphism, and
  intertwining of renormalisation maps.
- `erratum2MultiIndex`, `deltaMMinusUnproj_erratum2MultiIndex_not_mem_subalg`,
  `deltaMMinusUnproj_coassoc_fails`, `deltaMMinusUnproj_coassoc_hat_fails`: `Φ^4_3` `z_2^2`
  counterexample for the unprojected primitive term in `\Delta_\mathbf{M}^-`.

## Source correspondence

- Section 4.2 (`multi_indices_QFT.tex`, L2944–2985, `eq:def_antipode_MI_-`), and the unprojected
  primitive-term discrepancy (Section 4.2, L2707–2708 vs. L2954–2956).

## Formalization Notes

Retaining the unprojected primitive term `z^\beta \otimes \emptyset_\mathbf{M}` in
`\Delta_\mathbf{M}^-` for `\deg z^\beta > 0` fails to land in
`\langle \mathcal{M}_- \rangle \otimes \langle \mathcal{M} \rangle` and breaks coaction
coassociativity on `erratum2MultiIndex` (`z_2^2`) in `Φ^4_3` (`d = 3, \ell = -1`). Projecting to
`\pi_\mathbf{M}^-(z^\beta) \otimes \emptyset_\mathbf{M}` restores coassociativity while leaving
`\hat{M}_\mathbf{M}` unchanged (`renormMHat_eq_unproj`).
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators TensorProduct
open MeasureTheory

public section

/-! ### Section 1: Negative-Degree Subalgebra and Counit -/

/-- The negative-degree multi-index forest subalgebra `\langle \mathcal{M}_- \rangle` inside
`MultiIndexForestAlg`, realized as the range of the idempotent projection `\pi_\mathbf{M}^-`. -/
noncomputable def NegDegMultiSubalg (d : ℕ) (ℓ : ℝ) : Subalgebra ℝ MultiIndexForestAlg :=
  (projNegM d ℓ).range

/-- Unfolding lemma for `NegDegMultiSubalg`. -/
theorem negDegMultiSubalg_def (d : ℕ) (ℓ : ℝ) :
    NegDegMultiSubalg d ℓ = (projNegM d ℓ).range := by rfl

/-- An element of `MultiIndexForestAlg` lies in `NegDegMultiSubalg d ℓ` iff it is fixed by
`projNegM d ℓ`. -/
@[simp]
theorem mem_negDegMultiSubalg_iff (d : ℕ) (ℓ : ℝ) {x : MultiIndexForestAlg} :
    x ∈ NegDegMultiSubalg d ℓ ↔ projNegM d ℓ x = x := by
  rw [negDegMultiSubalg_def, AlgHom.mem_range]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ⟨x, hx⟩⟩
  rw [← hy, ← AlgHom.comp_apply, projNegM_comp_projNegM]

/-- Every output of `projNegM d ℓ` belongs to `NegDegMultiSubalg d ℓ`. -/
theorem projNegM_mem_negDegMultiSubalg (d : ℕ) (ℓ : ℝ) (x : MultiIndexForestAlg) :
    projNegM d ℓ x ∈ NegDegMultiSubalg d ℓ :=
  (mem_negDegMultiSubalg_iff d ℓ).mpr (AlgHom.congr_fun (projNegM_comp_projNegM d ℓ) x)

/-- A multi-index generator `X β` belongs to `NegDegMultiSubalg d ℓ` iff `β` has non-positive
degree. -/
theorem X_mem_negDegMultiSubalg_iff {d : ℕ} {ℓ : ℝ} {β : MultiIndex} :
    MvPolynomial.X β ∈ NegDegMultiSubalg d ℓ ↔ IsNegDegMultiIndex d ℓ β := by
  classical
  rw [mem_negDegMultiSubalg_iff, projNegM_X]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h0 ↦ absurd h0.symm (MvPolynomial.X_ne_zero β), fun h' ↦ absurd h' h⟩

/-- The generator `X β` viewed in `NegDegMultiSubalg d ℓ` for a negative-degree multi-index
`β`. -/
noncomputable def negDegMultiX (d : ℕ) (ℓ : ℝ)
    (β : {β : MultiIndex // IsNegDegMultiIndex d ℓ β}) : NegDegMultiSubalg d ℓ :=
  ⟨MvPolynomial.X β.1, X_mem_negDegMultiSubalg_iff.mpr β.2⟩

@[simp]
theorem coe_negDegMultiX (d : ℕ) (ℓ : ℝ) (β : {β : MultiIndex // IsNegDegMultiIndex d ℓ β}) :
    (negDegMultiX d ℓ β : MultiIndexForestAlg) = MvPolynomial.X β.1 := by rfl

/-- The idempotent projection `\pi_\mathbf{M}^-` corestricted to `NegDegMultiSubalg d ℓ`. -/
noncomputable def projNegMToSub (d : ℕ) (ℓ : ℝ) :
    MultiIndexForestAlg →ₐ[ℝ] NegDegMultiSubalg d ℓ :=
  (projNegM d ℓ).codRestrict (NegDegMultiSubalg d ℓ) (projNegM_mem_negDegMultiSubalg d ℓ)

@[simp]
theorem coe_projNegMToSub (d : ℕ) (ℓ : ℝ) (x : MultiIndexForestAlg) :
    (projNegMToSub d ℓ x : MultiIndexForestAlg) = projNegM d ℓ x := by rfl

@[simp]
theorem projNegMToSub_coe (d : ℕ) (ℓ : ℝ) (x : NegDegMultiSubalg d ℓ) :
    projNegMToSub d ℓ x.1 = x :=
  Subtype.ext ((mem_negDegMultiSubalg_iff d ℓ).mp x.2)

theorem projNegMToSub_comp_val (d : ℕ) (ℓ : ℝ) :
    (projNegMToSub d ℓ).comp (NegDegMultiSubalg d ℓ).val =
      AlgHom.id ℝ (NegDegMultiSubalg d ℓ) :=
  AlgHom.ext (projNegMToSub_coe d ℓ)

theorem val_comp_projNegMToSub (d : ℕ) (ℓ : ℝ) :
    (NegDegMultiSubalg d ℓ).val.comp (projNegMToSub d ℓ) = projNegM d ℓ :=
  AlgHom.ext fun _ ↦ rfl

theorem projNegM_comp_val (d : ℕ) (ℓ : ℝ) :
    (projNegM d ℓ).comp (NegDegMultiSubalg d ℓ).val = (NegDegMultiSubalg d ℓ).val :=
  AlgHom.ext fun x ↦ (mem_negDegMultiSubalg_iff d ℓ).mp x.2

/-- Polynomial algebra isomorphism identifying `NegDegMultiSubalg d ℓ` with the polynomial
algebra generated by negative-degree populated multi-indices `\mathbf{M}_-`. -/
noncomputable def negDegMultiAlgEquiv (d : ℕ) (ℓ : ℝ) :
    NegDegMultiSubalg d ℓ ≃ₐ[ℝ]
      MvPolynomial {β : MultiIndex // IsNegDegMultiIndex d ℓ β} ℝ := by
  classical
  let invFun : MvPolynomial {β : MultiIndex // IsNegDegMultiIndex d ℓ β} ℝ →ₐ[ℝ]
      NegDegMultiSubalg d ℓ := MvPolynomial.aeval (negDegMultiX d ℓ)
  let toAll : MultiIndexForestAlg →ₐ[ℝ]
      MvPolynomial {β : MultiIndex // IsNegDegMultiIndex d ℓ β} ℝ :=
    MvPolynomial.aeval fun β ↦
      if h : IsNegDegMultiIndex d ℓ β then MvPolynomial.X ⟨β, h⟩ else 0
  let toFun := toAll.comp (NegDegMultiSubalg d ℓ).val
  have hright : toFun.comp invFun = AlgHom.id ℝ _ := MvPolynomial.algHom_ext fun β ↦ by
    simp only [AlgHom.comp_apply, AlgHom.id_apply, toFun, invFun, toAll, MvPolynomial.aeval_X,
      Subalgebra.coe_val, coe_negDegMultiX]
    split_ifs with h <;> [rfl; exact absurd β.2 h]
  have hval : ((NegDegMultiSubalg d ℓ).val.comp invFun).comp toAll = projNegM d ℓ :=
    MvPolynomial.algHom_ext fun β ↦ by
      simp only [AlgHom.comp_apply, toAll, invFun, MvPolynomial.aeval_X, projNegM_X]
      split_ifs <;> simp
  have hleft : invFun.comp toFun = AlgHom.id ℝ _ := AlgHom.ext fun x ↦ Subtype.ext <| by
    change ((NegDegMultiSubalg d ℓ).val.comp (invFun.comp toFun)) x = x.1
    simpa only [AlgHom.comp_apply, toFun, Subalgebra.coe_val,
      (mem_negDegMultiSubalg_iff d ℓ).mp x.2] using AlgHom.congr_fun hval x.1
  exact AlgEquiv.ofAlgHom toFun invFun hright hleft

@[simp]
theorem negDegMultiAlgEquiv_symm_X (d : ℕ) (ℓ : ℝ)
    (β : {β : MultiIndex // IsNegDegMultiIndex d ℓ β}) :
    (negDegMultiAlgEquiv d ℓ).symm (MvPolynomial.X β) = negDegMultiX d ℓ β := by
  simp [negDegMultiAlgEquiv]

@[simp]
theorem negDegMultiAlgEquiv_negDegMultiX (d : ℕ) (ℓ : ℝ)
    (β : {β : MultiIndex // IsNegDegMultiIndex d ℓ β}) :
    negDegMultiAlgEquiv d ℓ (negDegMultiX d ℓ β) = MvPolynomial.X β := by
  rw [← negDegMultiAlgEquiv_symm_X, AlgEquiv.apply_symm_apply]

/-- Two algebra homomorphisms out of `NegDegMultiSubalg d ℓ` are equal iff they agree on every
negative-degree multi-index generator `negDegMultiX d ℓ β`. -/
theorem negDegMultiSubalg_algHom_ext {A : Type*} [Semiring A] [Algebra ℝ A] {d : ℕ} {ℓ : ℝ}
    {f g : NegDegMultiSubalg d ℓ →ₐ[ℝ] A}
    (h : ∀ β : {β : MultiIndex // IsNegDegMultiIndex d ℓ β},
      f (negDegMultiX d ℓ β) = g (negDegMultiX d ℓ β)) : f = g := by
  have hcomp : f.comp (negDegMultiAlgEquiv d ℓ).symm.toAlgHom =
      g.comp (negDegMultiAlgEquiv d ℓ).symm.toAlgHom :=
    MvPolynomial.algHom_ext fun β ↦ by
      simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        negDegMultiAlgEquiv_symm_X] using h β
  ext x
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using
    AlgHom.congr_fun hcomp (negDegMultiAlgEquiv d ℓ x)

/-- Counit `\varepsilon_\mathbf{M}` on `MultiIndexForestAlg`, sending every nonempty forest to
`0` and the empty forest `1` to `1`. -/
noncomputable def counitM : MultiIndexForestAlg →ₐ[ℝ] ℝ :=
  MvPolynomial.aeval fun _ : MultiIndex ↦ (0 : ℝ)

theorem counitM_def : counitM = MvPolynomial.aeval (fun _ : MultiIndex ↦ (0 : ℝ)) := by rfl

@[simp]
theorem counitM_X (β : MultiIndex) : counitM (MvPolynomial.X β) = 0 := by
  simp [counitM]

/-- The counit vanishes on every nonempty forest monomial. -/
theorem counitM_forestMonomialM_of_ne_zero {M : MultiIndexForest} (hM : M ≠ 0) :
    counitM (forestMonomialM M) = 0 := by
  rw [counitM_def, forestMonomialM_def, MvPolynomial.aeval_monomial, map_one, one_mul,
    Finsupp.prod]
  obtain ⟨β, hβ⟩ := Finsupp.support_nonempty_iff.mpr hM
  exact Finset.prod_eq_zero hβ (zero_pow (Finsupp.mem_support_iff.mp hβ))

theorem counitM_comp_projNegM (d : ℕ) (ℓ : ℝ) : counitM.comp (projNegM d ℓ) = counitM :=
  MvPolynomial.algHom_ext fun β ↦ by
    classical
    rw [AlgHom.comp_apply, projNegM_X, counitM_X]
    split_ifs <;> simp

/-- Restriction of the counit `\varepsilon_\mathbf{M}` to `NegDegMultiSubalg d ℓ`. -/
noncomputable def counitMSub (d : ℕ) (ℓ : ℝ) : NegDegMultiSubalg d ℓ →ₐ[ℝ] ℝ :=
  counitM.comp (NegDegMultiSubalg d ℓ).val

@[simp]
theorem counitMSub_apply (d : ℕ) (ℓ : ℝ) (x : NegDegMultiSubalg d ℓ) :
    counitMSub d ℓ x = counitM x.1 := by rfl

theorem counitMSub_negDegMultiX (d : ℕ) (ℓ : ℝ)
    (β : {β : MultiIndex // IsNegDegMultiIndex d ℓ β}) :
    counitMSub d ℓ (negDegMultiX d ℓ β) = 0 := by
  simp [counitMSub_apply]

theorem counitMSub_comp_projNegMToSub (d : ℕ) (ℓ : ℝ) :
    (counitMSub d ℓ).comp (projNegMToSub d ℓ) = counitM := by
  rw [counitMSub, AlgHom.comp_assoc, val_comp_projNegMToSub, counitM_comp_projNegM]

/-! ### Section 2: Bialgebra, Left Comodule, and Hopf Algebra Structures -/

private theorem rTensor_counitM_deltaM (d : ℕ) (ℓ : ℝ) (β : MultiIndex) :
    Algebra.TensorProduct.map counitM (AlgHom.id ℝ MultiIndexForestAlg) (deltaM d ℓ β) = 0 := by
  rw [deltaM_def, deltaMWhere_def, map_sum]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [map_smul, Algebra.TensorProduct.map_tmul,
    counitM_forestMonomialM_of_ne_zero (mem_deltaMSupportWhere.mp hp).1,
    TensorProduct.zero_tmul, smul_zero]

private theorem lTensor_counitM_deltaM (d : ℕ) (ℓ : ℝ) (β : MultiIndex) :
    Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg) counitM (deltaM d ℓ β) = 0 := by
  rw [deltaM_def, deltaMWhere_def, map_sum]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [map_smul, Algebra.TensorProduct.map_tmul, counitM_X, TensorProduct.tmul_zero, smul_zero]

private theorem rTensor_counitM_deltaMMinusAlg (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.map counitM (AlgHom.id ℝ MultiIndexForestAlg)).comp
        (deltaMMinusAlg d ℓ) =
      (Algebra.TensorProduct.lid ℝ MultiIndexForestAlg).symm.toAlgHom :=
  MvPolynomial.algHom_ext fun β ↦ by
    rw [AlgHom.comp_apply, deltaMMinusAlg_X, deltaMMinus_def, map_add, map_add,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
      AlgHom.id_apply, ← AlgHom.comp_apply, counitM_comp_projNegM, counitM_X,
      TensorProduct.zero_tmul, add_zero, rTensor_counitM_deltaM, add_zero]; rfl

private theorem rTensor_counitM_deltaMHat (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.map counitM (AlgHom.id ℝ MultiIndexForestAlg)).comp (deltaMHat d ℓ) =
      (Algebra.TensorProduct.lid ℝ MultiIndexForestAlg).symm.toAlgHom.comp (projNegM d ℓ) := by
  have hswap : Algebra.TensorProduct.map counitM (projNegM d ℓ) =
      (Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) (projNegM d ℓ)).comp
        (Algebra.TensorProduct.map counitM (AlgHom.id ℝ MultiIndexForestAlg)) := by
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
  rw [deltaMHat_def, ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id,
    AlgHom.id_comp, hswap, AlgHom.comp_assoc, rTensor_counitM_deltaMMinusAlg]
  ext x; simp [Algebra.TensorProduct.lid_symm_apply]

private theorem lTensor_counitM_deltaMHat (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg) counitM).comp (deltaMHat d ℓ) =
      (Algebra.TensorProduct.rid ℝ ℝ MultiIndexForestAlg).symm.toAlgHom.comp (projNegM d ℓ) :=
  MvPolynomial.algHom_ext fun β ↦ by
    have hcomp : (Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg) counitM).comp
          (Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg) (projNegM d ℓ)) =
        Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg) counitM := by
      rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, counitM_comp_projNegM]
    rw [AlgHom.comp_apply, deltaMHat_apply, ← AlgHom.comp_apply, hcomp, deltaMMinusAlg_X,
      deltaMMinus_def, map_add, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, counitM_X,
      TensorProduct.tmul_zero, zero_add, lTensor_counitM_deltaM, add_zero]
    simp [Algebra.TensorProduct.rid_symm_apply]

private theorem eq_of_left_inv_comp {A B C : Type*} [CommSemiring A] [CommSemiring B]
    [CommSemiring C] [Algebra ℝ A] [Algebra ℝ B] [Algebra ℝ C]
    (ret : C →ₐ[ℝ] B) (emb : B →ₐ[ℝ] C) (hret : ret.comp emb = AlgHom.id ℝ B)
    {f g : A →ₐ[ℝ] B} (h : emb.comp f = emb.comp g) : f = g := by
  simpa only [← AlgHom.comp_assoc, hret, AlgHom.id_comp] using congrArg (ret.comp ·) h

private theorem map_assoc_natural {A A' B B' C C' : Type*}
    [CommSemiring A] [CommSemiring A'] [CommSemiring B] [CommSemiring B']
    [CommSemiring C] [CommSemiring C']
    [Algebra ℝ A] [Algebra ℝ A'] [Algebra ℝ B] [Algebra ℝ B'] [Algebra ℝ C] [Algebra ℝ C']
    (f : A →ₐ[ℝ] A') (g : B →ₐ[ℝ] B') (h : C →ₐ[ℝ] C') :
    (Algebra.TensorProduct.map f (Algebra.TensorProduct.map g h)).comp
        (Algebra.TensorProduct.assoc ℝ ℝ ℝ A B C).toAlgHom =
      (Algebra.TensorProduct.assoc ℝ ℝ ℝ A' B' C').toAlgHom.comp
        (Algebra.TensorProduct.map (Algebra.TensorProduct.map f g) h) := by
  apply Algebra.TensorProduct.ext
  · apply Algebra.TensorProduct.ext <;> ext <;> simp [Algebra.TensorProduct.assoc_tmul]
  · ext; simp [Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul]

/-- Projected Hopf coproduct `\hat{\Delta}_\mathbf{M}^-` on `NegDegMultiSubalg d ℓ`. -/
noncomputable def deltaMHatSub (d : ℕ) (ℓ : ℝ) :
    NegDegMultiSubalg d ℓ →ₐ[ℝ] NegDegMultiSubalg d ℓ ⊗[ℝ] NegDegMultiSubalg d ℓ :=
  (Algebra.TensorProduct.map (projNegMToSub d ℓ) (projNegMToSub d ℓ)).comp
    ((deltaMHat d ℓ).comp (NegDegMultiSubalg d ℓ).val)

/-- Embedding `deltaMHatSub d ℓ` back into `MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg` recovers
`deltaMHat d ℓ` on `NegDegMultiSubalg d ℓ`. -/
theorem map_val_val_deltaMHatSub (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.map (NegDegMultiSubalg d ℓ).val (NegDegMultiSubalg d ℓ).val).comp
        (deltaMHatSub d ℓ) =
      (deltaMHat d ℓ).comp (NegDegMultiSubalg d ℓ).val := by
  let π := projNegM d ℓ; let idA := AlgHom.id ℝ MultiIndexForestAlg
  have hsplit : Algebra.TensorProduct.map π π =
      (Algebra.TensorProduct.map idA π).comp (Algebra.TensorProduct.map π idA) := by
    rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id]
  have hpi : (Algebra.TensorProduct.map π π).comp (deltaMHat d ℓ) = deltaMHat d ℓ := by
    rw [deltaMHat_def, ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id,
      projNegM_comp_projNegM, hsplit, AlgHom.comp_assoc, projNegM_left_deltaMMinusAlg]
  rw [deltaMHatSub, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp,
    val_comp_projNegMToSub, hpi]

/-- Coassociativity of `deltaMHatSub d ℓ` on `NegDegMultiSubalg d ℓ`. -/
theorem deltaMHatSub_coassoc (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.assoc ℝ ℝ ℝ (NegDegMultiSubalg d ℓ) (NegDegMultiSubalg d ℓ)
        (NegDegMultiSubalg d ℓ)).toAlgHom.comp
      ((Algebra.TensorProduct.map (deltaMHatSub d ℓ) (AlgHom.id ℝ (NegDegMultiSubalg d ℓ))).comp
        (deltaMHatSub d ℓ)) =
      (Algebra.TensorProduct.map (AlgHom.id ℝ (NegDegMultiSubalg d ℓ)) (deltaMHatSub d ℓ)).comp
        (deltaMHatSub d ℓ) := by
  let S := NegDegMultiSubalg d ℓ; let val := S.val
  let proj := projNegMToSub d ℓ; let idA := AlgHom.id ℝ MultiIndexForestAlg
  refine eq_of_left_inv_comp
    (Algebra.TensorProduct.map proj (Algebra.TensorProduct.map proj proj))
    (Algebra.TensorProduct.map val (Algebra.TensorProduct.map val val)) (by
      rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
        projNegMToSub_comp_val, Algebra.TensorProduct.map_id, Algebra.TensorProduct.map_id]) ?_
  rw [← AlgHom.comp_assoc, map_assoc_natural, AlgHom.comp_assoc, ← AlgHom.comp_assoc
    (Algebra.TensorProduct.map (Algebra.TensorProduct.map val val) val),
    ← Algebra.TensorProduct.map_comp, map_val_val_deltaMHatSub, AlgHom.comp_id,
    ← AlgHom.comp_assoc (Algebra.TensorProduct.map val _), ← Algebra.TensorProduct.map_comp,
    AlgHom.comp_id, map_val_val_deltaMHatSub,
    show Algebra.TensorProduct.map ((deltaMHat d ℓ).comp val) val =
      (Algebra.TensorProduct.map (deltaMHat d ℓ) idA).comp (Algebra.TensorProduct.map val val) by
      rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp],
    show Algebra.TensorProduct.map val ((deltaMHat d ℓ).comp val) =
      (Algebra.TensorProduct.map idA (deltaMHat d ℓ)).comp (Algebra.TensorProduct.map val val) by
      rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp],
    AlgHom.comp_assoc _ (Algebra.TensorProduct.map val val), map_val_val_deltaMHatSub,
    AlgHom.comp_assoc _ (Algebra.TensorProduct.map val val), map_val_val_deltaMHatSub]
  simpa only [AlgHom.comp_assoc] using congrArg (·.comp val) (deltaMHat_coassoc d ℓ)

theorem deltaMHatSub_rTensor_counit (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.map (counitMSub d ℓ) (AlgHom.id ℝ (NegDegMultiSubalg d ℓ))).comp
        (deltaMHatSub d ℓ) =
      (Algebra.TensorProduct.lid ℝ (NegDegMultiSubalg d ℓ)).symm.toAlgHom := by
  let S := NegDegMultiSubalg d ℓ; let val := S.val
  refine eq_of_left_inv_comp (Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) (projNegMToSub d ℓ))
    (Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) val) (by
      rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, projNegMToSub_comp_val,
        Algebra.TensorProduct.map_id]) ?_
  rw [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id,
    show Algebra.TensorProduct.map (counitMSub d ℓ) val =
      (Algebra.TensorProduct.map counitM (AlgHom.id ℝ MultiIndexForestAlg)).comp
        (Algebra.TensorProduct.map val val) by
      rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]; rfl,
    AlgHom.comp_assoc, map_val_val_deltaMHatSub, ← AlgHom.comp_assoc,
    rTensor_counitM_deltaMHat, AlgHom.comp_assoc, projNegM_comp_val]
  ext x; simp [val, Algebra.TensorProduct.lid_symm_apply]

theorem deltaMHatSub_lTensor_counit (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.map (AlgHom.id ℝ (NegDegMultiSubalg d ℓ)) (counitMSub d ℓ)).comp
        (deltaMHatSub d ℓ) =
      (Algebra.TensorProduct.rid ℝ ℝ (NegDegMultiSubalg d ℓ)).symm.toAlgHom := by
  let S := NegDegMultiSubalg d ℓ; let val := S.val
  refine eq_of_left_inv_comp (Algebra.TensorProduct.map (projNegMToSub d ℓ) (AlgHom.id ℝ ℝ))
    (Algebra.TensorProduct.map val (AlgHom.id ℝ ℝ)) (by
      rw [← Algebra.TensorProduct.map_comp, projNegMToSub_comp_val, AlgHom.id_comp,
        Algebra.TensorProduct.map_id]) ?_
  rw [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, AlgHom.id_comp,
    show Algebra.TensorProduct.map val (counitMSub d ℓ) =
      (Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg) counitM).comp
        (Algebra.TensorProduct.map val val) by
      rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp]; rfl,
    AlgHom.comp_assoc, map_val_val_deltaMHatSub, ← AlgHom.comp_assoc,
    lTensor_counitM_deltaMHat, AlgHom.comp_assoc, projNegM_comp_val]
  ext x; simp [val, Algebra.TensorProduct.rid_symm_apply]

/-- Bialgebra structure on the negative-degree multi-index subalgebra
`\langle \mathcal{M}_- \rangle`. -/
noncomputable instance instBialgebraNegDegMultiSubalg (d : ℕ) (ℓ : ℝ) :
    Bialgebra ℝ (NegDegMultiSubalg d ℓ) :=
  Bialgebra.ofAlgHom (deltaMHatSub d ℓ) (counitMSub d ℓ)
    (deltaMHatSub_coassoc d ℓ) (deltaMHatSub_rTensor_counit d ℓ) (deltaMHatSub_lTensor_counit d ℓ)

@[simp]
theorem comul_negDegMultiSubalg (d : ℕ) (ℓ : ℝ) (x : NegDegMultiSubalg d ℓ) :
    Coalgebra.comul (R := ℝ) x = deltaMHatSub d ℓ x := by rfl

@[simp]
theorem counit_negDegMultiSubalg (d : ℕ) (ℓ : ℝ) (x : NegDegMultiSubalg d ℓ) :
    Coalgebra.counit (R := ℝ) x = counitMSub d ℓ x := by rfl

/-- The left coaction `\Delta_\mathbf{M}^- : \langle \mathcal{M} \rangle \to
\langle \mathcal{M}_- \rangle \otimes \langle \mathcal{M} \rangle`. -/
noncomputable def deltaMMinusCoact (d : ℕ) (ℓ : ℝ) :
    MultiIndexForestAlg →ₐ[ℝ] NegDegMultiSubalg d ℓ ⊗[ℝ] MultiIndexForestAlg :=
  (Algebra.TensorProduct.map (projNegMToSub d ℓ) (AlgHom.id ℝ MultiIndexForestAlg)).comp
    (deltaMMinusAlg d ℓ)

/-- Embedding the left tensor factor of `deltaMMinusCoact d ℓ` into `MultiIndexForestAlg`
recovers `deltaMMinusAlg d ℓ`. -/
theorem map_val_id_deltaMMinusCoact (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.map (NegDegMultiSubalg d ℓ).val
        (AlgHom.id ℝ MultiIndexForestAlg)).comp (deltaMMinusCoact d ℓ) =
      deltaMMinusAlg d ℓ := by
  rw [deltaMMinusCoact, ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp,
    val_comp_projNegMToSub, AlgHom.id_comp, projNegM_left_deltaMMinusAlg]

/-- Counitality of the left coaction `deltaMMinusCoact d ℓ`. -/
theorem deltaMMinusCoact_rTensor_counit (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.map (counitMSub d ℓ) (AlgHom.id ℝ MultiIndexForestAlg)).comp
        (deltaMMinusCoact d ℓ) =
      (Algebra.TensorProduct.lid ℝ MultiIndexForestAlg).symm.toAlgHom := by
  rw [deltaMMinusCoact, ← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp,
    counitMSub_comp_projNegMToSub, AlgHom.id_comp, rTensor_counitM_deltaMMinusAlg]

/-- Coaction coassociativity of `deltaMMinusCoact d ℓ` as algebra homomorphisms. -/
theorem deltaMMinusCoact_coassoc (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.assoc ℝ ℝ ℝ (NegDegMultiSubalg d ℓ) (NegDegMultiSubalg d ℓ)
        MultiIndexForestAlg).toAlgHom.comp
      ((Algebra.TensorProduct.map (deltaMHatSub d ℓ) (AlgHom.id ℝ MultiIndexForestAlg)).comp
        (deltaMMinusCoact d ℓ)) =
      (Algebra.TensorProduct.map (AlgHom.id ℝ (NegDegMultiSubalg d ℓ))
        (deltaMMinusCoact d ℓ)).comp (deltaMMinusCoact d ℓ) := by
  let S := NegDegMultiSubalg d ℓ; let val := S.val; let proj := projNegMToSub d ℓ
  let idA := AlgHom.id ℝ MultiIndexForestAlg
  refine eq_of_left_inv_comp
    (Algebra.TensorProduct.map proj (Algebra.TensorProduct.map proj idA))
    (Algebra.TensorProduct.map val (Algebra.TensorProduct.map val idA)) (by
      rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp,
        projNegMToSub_comp_val, AlgHom.id_comp, Algebra.TensorProduct.map_id,
        Algebra.TensorProduct.map_id]) ?_
  rw [← AlgHom.comp_assoc, map_assoc_natural, AlgHom.comp_assoc, ← AlgHom.comp_assoc
    (Algebra.TensorProduct.map (Algebra.TensorProduct.map val val) idA),
    ← Algebra.TensorProduct.map_comp, map_val_val_deltaMHatSub, AlgHom.id_comp,
    ← AlgHom.comp_assoc (Algebra.TensorProduct.map val _), ← Algebra.TensorProduct.map_comp,
    AlgHom.comp_id, map_val_id_deltaMMinusCoact,
    show Algebra.TensorProduct.map ((deltaMHat d ℓ).comp val) idA =
      (Algebra.TensorProduct.map (deltaMHat d ℓ) idA).comp (Algebra.TensorProduct.map val idA) by
      rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp],
    show Algebra.TensorProduct.map val (deltaMMinusAlg d ℓ) =
      (Algebra.TensorProduct.map idA (deltaMMinusAlg d ℓ)).comp
        (Algebra.TensorProduct.map val idA) by
      rw [← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id],
    AlgHom.comp_assoc _ (Algebra.TensorProduct.map val idA), map_val_id_deltaMMinusCoact,
    AlgHom.comp_assoc _ (Algebra.TensorProduct.map val idA), map_val_id_deltaMMinusCoact]
  exact (deltaMMinusAlg_coassoc d ℓ).symm

/-- Left comodule structure on `MultiIndexForestAlg` over `NegDegMultiSubalg d ℓ` via
`\Delta_\mathbf{M}^-`. -/
noncomputable instance instLeftComoduleMultiIndexForestAlg (d : ℕ) (ℓ : ℝ) :
    Coalgebra.LeftComodule ℝ (NegDegMultiSubalg d ℓ) MultiIndexForestAlg where
  lcoact := (deltaMMinusCoact d ℓ).toLinearMap
  lcoassoc := congrArg AlgHom.toLinearMap (deltaMMinusCoact_coassoc d ℓ)
  lcounit := LinearMap.ext fun x ↦ by
    have h1 : (Coalgebra.counit (R := ℝ) (A := NegDegMultiSubalg d ℓ)).rTensor
        MultiIndexForestAlg (deltaMMinusCoact d ℓ x) =
        Algebra.TensorProduct.map (counitMSub d ℓ) (AlgHom.id ℝ MultiIndexForestAlg)
          (deltaMMinusCoact d ℓ x) := rfl
    simpa [LinearMap.comp_apply, Algebra.TensorProduct.lid_symm_apply] using
      h1.trans (AlgHom.congr_fun (deltaMMinusCoact_rTensor_counit d ℓ) x)

@[simp]
theorem lcoact_multiIndexForestAlg (d : ℕ) (ℓ : ℝ) (x : MultiIndexForestAlg) :
    Coalgebra.LeftComodule.lcoact (R := ℝ) (C := NegDegMultiSubalg d ℓ) x =
      deltaMMinusCoact d ℓ x := by rfl

/-- Projecting after `antipodeMHat d ℓ` leaves `antipodeMHat d ℓ` unchanged. -/
theorem projNegM_comp_antipodeMHat (d : ℕ) (ℓ : ℝ) :
    (projNegM d ℓ).comp (antipodeMHat d ℓ) = antipodeMHat d ℓ := by
  rw [← projNegM_comp_antipodeM_eq_antipodeMHat, ← AlgHom.comp_assoc, projNegM_comp_projNegM]

/-- Restriction of `\hat{\mathcal{A}}_\mathbf{M}` to `NegDegMultiSubalg d ℓ`. -/
noncomputable def antipodeMHatSub (d : ℕ) (ℓ : ℝ) :
    NegDegMultiSubalg d ℓ →ₐ[ℝ] NegDegMultiSubalg d ℓ :=
  ((projNegMToSub d ℓ).comp (antipodeMHat d ℓ)).comp (NegDegMultiSubalg d ℓ).val

@[simp]
theorem coe_antipodeMHatSub (d : ℕ) (ℓ : ℝ) (x : NegDegMultiSubalg d ℓ) :
    (antipodeMHatSub d ℓ x : MultiIndexForestAlg) = antipodeMHat d ℓ x.1 := by
  change projNegM d ℓ (antipodeMHat d ℓ x.1) = antipodeMHat d ℓ x.1
  exact AlgHom.congr_fun (projNegM_comp_antipodeMHat d ℓ) x.1

/-- Recursive defining identity of `\hat{\mathcal{A}}_\mathbf{M}` on negative-degree
generators in `NegDegMultiSubalg d ℓ`. -/
theorem antipodeMHatSub_negDegMultiX (d : ℕ) (ℓ : ℝ)
    (β : {β : MultiIndex // IsNegDegMultiIndex d ℓ β}) :
    (antipodeMHatSub d ℓ (negDegMultiX d ℓ β) : MultiIndexForestAlg) =
      -MvPolynomial.X β.1 -
        mulM (Algebra.TensorProduct.map (antipodeMHat d ℓ) (AlgHom.id ℝ MultiIndexForestAlg)
          (deltaMHatReduced d ℓ β.1)) := by
  rw [coe_antipodeMHatSub, coe_negDegMultiX, antipodeMHat_X_of_negDeg β.2, mulM_def]

private theorem val_comp_lift_sub {d : ℕ} {ℓ : ℝ}
    {f g : NegDegMultiSubalg d ℓ →ₐ[ℝ] NegDegMultiSubalg d ℓ}
    (f' g' : MultiIndexForestAlg →ₐ[ℝ] MultiIndexForestAlg)
    (hf : ∀ x : NegDegMultiSubalg d ℓ, (f x : MultiIndexForestAlg) = f' x.1)
    (hg : ∀ x : NegDegMultiSubalg d ℓ, (g x : MultiIndexForestAlg) = g' x.1) :
    (NegDegMultiSubalg d ℓ).val.comp
        (Algebra.TensorProduct.lift f g fun _ _ ↦ Commute.all _ _) =
      mulM.comp ((Algebra.TensorProduct.map f' g').comp
        (Algebra.TensorProduct.map (NegDegMultiSubalg d ℓ).val
          (NegDegMultiSubalg d ℓ).val)) := by
  apply Algebra.TensorProduct.ext <;>
    · refine negDegMultiSubalg_algHom_ext fun x ↦ ?_
      simp [mulM_tmul, hf, hg]

/-- Left convolution-inverse axiom for `antipodeMHatSub d ℓ`:
`\mu \circ (\hat{\mathcal{A}}_\mathbf{M} \otimes \mathrm{id}) \circ \hat{\Delta}_\mathbf{M}^- =
\eta \circ \varepsilon`. -/
theorem mul_antipodeMHatSub_rTensor (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.lift (antipodeMHatSub d ℓ) (AlgHom.id ℝ (NegDegMultiSubalg d ℓ))
        fun _ _ ↦ Commute.all _ _).comp (deltaMHatSub d ℓ) =
      (Algebra.ofId ℝ (NegDegMultiSubalg d ℓ)).comp (counitMSub d ℓ) := by
  refine negDegMultiSubalg_algHom_ext fun β ↦ Subtype.ext ?_
  have hstep : ((Algebra.TensorProduct.lift (antipodeMHatSub d ℓ)
        (AlgHom.id ℝ (NegDegMultiSubalg d ℓ)) fun _ _ ↦ Commute.all _ _).comp
        (deltaMHatSub d ℓ) (negDegMultiX d ℓ β) : MultiIndexForestAlg) =
      mulM (Algebra.TensorProduct.map (antipodeMHat d ℓ) (AlgHom.id ℝ MultiIndexForestAlg)
        (deltaMHat d ℓ (MvPolynomial.X β.1))) := by
    change (NegDegMultiSubalg d ℓ).val _ = _
    rw [← AlgHom.comp_apply (NegDegMultiSubalg d ℓ).val, ← AlgHom.comp_assoc,
      val_comp_lift_sub (antipodeMHat d ℓ) (AlgHom.id ℝ MultiIndexForestAlg)
        (coe_antipodeMHatSub d ℓ) fun _ ↦ rfl,
      AlgHom.comp_assoc, AlgHom.comp_assoc, map_val_val_deltaMHatSub]; rfl
  rw [hstep, mulM_def, lmul_antipodeMHat_deltaMHat β.2]; simp

/-! #### Recursive Right Convolution Inverse on `NegDegMultiSubalg` -/

private theorem multiNorm_right_lt_of_mem_deltaMSupportNeg {d : ℕ} {ℓ : ℝ} {β : MultiIndex}
    {p : MultiIndexForest × MultiIndex}
    (hp : p ∈ deltaMSupportWhere (fun M _ ↦ IsNegDegMultiForest d ℓ M) β) :
    multiNorm p.2.1 < multiNorm β.1 := by
  rw [mem_deltaMSupportWhere] at hp
  exact (multiNorm_lt_of_mem_support_simInsertMRaw hp.1
    (mem_support_simInsertMRaw_of_extractCoeffM_ne_zero hp.2.2)).1

private noncomputable def rightInvGenAux (d : ℕ) (ℓ : ℝ) (β : MultiIndex) :
    MultiIndexForestAlg := by
  classical
  exact if IsNegDegMultiIndex d ℓ β then
    -MvPolynomial.X β -
      ∑ p ∈ (deltaMSupportWhere (fun M _ ↦ IsNegDegMultiForest d ℓ M) β).attach,
        extractCoeffM p.1.1 p.1.2 β •
          (forestMonomialM p.1.1 *
            if IsNegDegMultiIndex d ℓ p.1.2 then
              have _hlt : multiNorm p.1.2.1 < multiNorm β.1 :=
                multiNorm_right_lt_of_mem_deltaMSupportNeg p.2
              rightInvGenAux d ℓ p.1.2
            else 0)
  else 0
termination_by multiNorm β.1

private theorem projNegM_rightInvGenAux (d : ℕ) (ℓ : ℝ) :
    ∀ n : ℕ, ∀ β : MultiIndex, multiNorm β.1 < n →
      projNegM d ℓ (rightInvGenAux d ℓ β) = rightInvGenAux d ℓ β := by
  classical
  intro n
  induction n with
  | zero => intro β hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro β hlt
    rw [rightInvGenAux]
    split_ifs with hβ
    · rw [map_sub, map_neg, projNegM_X_of_negDeg hβ, map_sum]
      congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hfor : IsNegDegMultiForestOrEmpty d ℓ p.1.1 :=
        (isNegDegMultiForestOrEmpty_iff d ℓ p.1.1).mpr
          ((isNegDegMultiForest_iff d ℓ p.1.1).mp (mem_deltaMSupportWhere.mp p.2).2.1).2
      rw [map_smul, map_mul, projNegM_monomial, ite_eq_left_iff.mpr fun hn ↦ absurd hfor hn]
      split_ifs with hright
      · rw [ih p.1.2 (Nat.lt_of_lt_of_le (multiNorm_right_lt_of_mem_deltaMSupportNeg p.2)
          (Nat.le_of_lt_succ hlt))]
      · rw [map_zero]
    · exact map_zero _

/-- Recursive right convolution inverse on `MultiIndexForestAlg` by multi-index norm. -/
noncomputable def rightInvM (d : ℕ) (ℓ : ℝ) : MultiIndexForestAlg →ₐ[ℝ] MultiIndexForestAlg :=
  MvPolynomial.aeval (rightInvGenAux d ℓ)

theorem projNegM_comp_rightInvM (d : ℕ) (ℓ : ℝ) :
    (projNegM d ℓ).comp (rightInvM d ℓ) = rightInvM d ℓ :=
  MvPolynomial.algHom_ext fun β ↦ by
    simp [rightInvM, projNegM_rightInvGenAux d ℓ (multiNorm β.1 + 1) β (Nat.lt_succ_self _)]

private theorem rightInvM_X_of_negDeg {d : ℕ} {ℓ : ℝ} {β : MultiIndex}
    (h : IsNegDegMultiIndex d ℓ β) :
    rightInvM d ℓ (MvPolynomial.X β) =
      -MvPolynomial.X β - mulM (Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg)
        ((rightInvM d ℓ).comp (projNegM d ℓ)) (deltaM d ℓ β)) := by
  classical
  rw [rightInvM, MvPolynomial.aeval_X, rightInvGenAux, ite_eq_left_iff.mpr fun hn ↦ absurd h hn,
    deltaM_def, deltaMWhere_def, map_sum, map_sum]
  congr 1
  rw [← Finset.sum_attach (s := deltaMSupportWhere (fun M _ ↦ IsNegDegMultiForest d ℓ M) β)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.comp_apply,
    projNegM_X, mulM_tmul]
  split_ifs with hright <;> [rw [MvPolynomial.aeval_X]; rw [map_zero]]

/-- Recursive right convolution inverse on `NegDegMultiSubalg d ℓ`. -/
noncomputable def rightInvMHatSub (d : ℕ) (ℓ : ℝ) :
    NegDegMultiSubalg d ℓ →ₐ[ℝ] NegDegMultiSubalg d ℓ :=
  ((projNegMToSub d ℓ).comp (rightInvM d ℓ)).comp (NegDegMultiSubalg d ℓ).val

@[simp]
theorem coe_rightInvMHatSub (d : ℕ) (ℓ : ℝ) (x : NegDegMultiSubalg d ℓ) :
    (rightInvMHatSub d ℓ x : MultiIndexForestAlg) = rightInvM d ℓ x.1 := by
  change projNegM d ℓ (rightInvM d ℓ x.1) = rightInvM d ℓ x.1
  exact AlgHom.congr_fun (projNegM_comp_rightInvM d ℓ) x.1

/-- Right convolution-inverse axiom for `rightInvMHatSub d ℓ`:
`\mu \circ (\mathrm{id} \otimes R) \circ \hat{\Delta}_\mathbf{M}^- = \eta \circ \varepsilon`. -/
theorem mul_rightInvMHatSub_lTensor (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.lift (AlgHom.id ℝ (NegDegMultiSubalg d ℓ)) (rightInvMHatSub d ℓ)
        fun _ _ ↦ Commute.all _ _).comp (deltaMHatSub d ℓ) =
      (Algebra.ofId ℝ (NegDegMultiSubalg d ℓ)).comp (counitMSub d ℓ) := by
  refine negDegMultiSubalg_algHom_ext fun β ↦ Subtype.ext ?_
  have hstep : ((Algebra.TensorProduct.lift (AlgHom.id ℝ (NegDegMultiSubalg d ℓ))
        (rightInvMHatSub d ℓ) fun _ _ ↦ Commute.all _ _).comp (deltaMHatSub d ℓ)
        (negDegMultiX d ℓ β) : MultiIndexForestAlg) =
      mulM (Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg)
        ((rightInvM d ℓ).comp (projNegM d ℓ)) (deltaMMinus d ℓ β.1)) := by
    change (NegDegMultiSubalg d ℓ).val _ = _
    rw [← AlgHom.comp_apply (NegDegMultiSubalg d ℓ).val, ← AlgHom.comp_assoc,
      val_comp_lift_sub (AlgHom.id ℝ MultiIndexForestAlg) (rightInvM d ℓ)
        (fun _ ↦ rfl) (coe_rightInvMHatSub d ℓ),
      AlgHom.comp_assoc, AlgHom.comp_assoc, map_val_val_deltaMHatSub]
    simp only [AlgHom.comp_apply, Subalgebra.coe_val, coe_negDegMultiX, deltaMHat_apply,
      deltaMMinusAlg_X]
    rw [← AlgHom.comp_apply (Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg)
      (rightInvM d ℓ)), ← Algebra.TensorProduct.map_comp, AlgHom.id_comp]
  rw [hstep, deltaMMinus_def, map_add, map_add, map_add, map_add,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    AlgHom.id_apply, AlgHom.comp_apply, AlgHom.comp_apply, projNegM_X_of_negDeg β.2, map_one,
    map_one, mulM_tmul, mulM_tmul, one_mul, mul_one, rightInvM_X_of_negDeg β.2]
  simp only [AlgHom.comp_apply, counitMSub_negDegMultiX, map_zero, ZeroMemClass.coe_zero]; ring

private theorem conv_antipode_mul_id (d : ℕ) (ℓ : ℝ) :
    WithConv.toConv (antipodeMHatSub d ℓ).toLinearMap *
      WithConv.toConv (LinearMap.id : NegDegMultiSubalg d ℓ →ₗ[ℝ] NegDegMultiSubalg d ℓ) = 1 := by
  apply WithConv.ext
  have h0 := congrArg AlgHom.toLinearMap (mul_antipodeMHatSub_rTensor d ℓ)
  rw [← Algebra.TensorProduct.lmul'_comp_map] at h0; exact h0

/-- Equality of `antipodeMHatSub d ℓ` and `rightInvMHatSub d ℓ` by inverse uniqueness. -/
theorem antipodeMHatSub_eq_rightInvMHatSub (d : ℕ) (ℓ : ℝ) :
    antipodeMHatSub d ℓ = rightInvMHatSub d ℓ := by
  let S := NegDegMultiSubalg d ℓ
  have hR : WithConv.toConv (LinearMap.id : S →ₗ[ℝ] S) *
      WithConv.toConv (rightInvMHatSub d ℓ).toLinearMap = 1 := by
    apply WithConv.ext
    have h0 := congrArg AlgHom.toLinearMap (mul_rightInvMHatSub_lTensor d ℓ)
    rw [← Algebra.TensorProduct.lmul'_comp_map] at h0; exact h0
  exact AlgHom.ext fun x ↦ LinearMap.congr_fun
    (congrArg WithConv.ofConv (left_inv_eq_right_inv (conv_antipode_mul_id d ℓ) hR)) x

/-- Right convolution-inverse axiom for `antipodeMHatSub d ℓ`. -/
theorem mul_antipodeMHatSub_lTensor (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.lift (AlgHom.id ℝ (NegDegMultiSubalg d ℓ)) (antipodeMHatSub d ℓ)
        fun _ _ ↦ Commute.all _ _).comp (deltaMHatSub d ℓ) =
      (Algebra.ofId ℝ (NegDegMultiSubalg d ℓ)).comp (counitMSub d ℓ) := by
  rw [antipodeMHatSub_eq_rightInvMHatSub]
  exact mul_rightInvMHatSub_lTensor d ℓ

/-- Hopf algebra structure on `\langle \mathcal{M}_- \rangle`. -/
noncomputable instance instHopfAlgebraNegDegMultiSubalg (d : ℕ) (ℓ : ℝ) :
    HopfAlgebra ℝ (NegDegMultiSubalg d ℓ) :=
  HopfAlgebra.ofAlgHom (antipodeMHatSub d ℓ)
    (mul_antipodeMHatSub_rTensor d ℓ)
    (mul_antipodeMHatSub_lTensor d ℓ)

@[simp]
theorem antipode_negDegMultiSubalg (d : ℕ) (ℓ : ℝ) (x : NegDegMultiSubalg d ℓ) :
    HopfAlgebra.antipode ℝ x = antipodeMHatSub d ℓ x := by rfl

/-! ### Section 3: Character Group and Renormalisation Action -/

/-- A character of the negative-degree multi-index Hopf algebra `\langle \mathcal{M}_- \rangle`
(an element of `\mathcal{G}_\mathbf{M}^-`). -/
@[ext]
structure MultiIndexChar (d : ℕ) (ℓ : ℝ) where
  /-- Underlying `ℝ`-algebra homomorphism `\langle \mathcal{M}_- \rangle \to \mathbb{R}`. -/
  toAlgHom : NegDegMultiSubalg d ℓ →ₐ[ℝ] ℝ

namespace MultiIndexChar

variable {d : ℕ} {ℓ : ℝ}

/-- Underlying element of the convolution dual `WithConv (NegDegMultiSubalg d ℓ →ₗ[ℝ] ℝ)`. -/
noncomputable def toConvDual (f : MultiIndexChar d ℓ) :
    WithConv (NegDegMultiSubalg d ℓ →ₗ[ℝ] ℝ) :=
  WithConv.toConv f.toAlgHom.toLinearMap

theorem toConvDual_injective : Function.Injective (toConvDual (d := d) (ℓ := ℓ)) := by
  intro f g h; ext x; exact LinearMap.congr_fun (congrArg WithConv.ofConv h) x

/-- Convolution product `f \star_\mathbf{M}^- g = (f \otimes g) \circ \hat{\Delta}_\mathbf{M}^-`
on characters of `\langle \mathcal{M}_- \rangle`. -/
noncomputable def mul (f g : MultiIndexChar d ℓ) : MultiIndexChar d ℓ where
  toAlgHom :=
    (Algebra.TensorProduct.lmul' ℝ).comp
      ((Algebra.TensorProduct.map f.toAlgHom g.toAlgHom).comp (deltaMHatSub d ℓ))

/-- Unit character `1 = \varepsilon_\mathbf{M}|_{\langle \mathcal{M}_- \rangle}`. -/
noncomputable def one (d : ℕ) (ℓ : ℝ) : MultiIndexChar d ℓ where
  toAlgHom := counitMSub d ℓ

/-- Inverse character `f^{-1} = f \circ \hat{\mathcal{A}}_\mathbf{M}`. -/
noncomputable def inv (f : MultiIndexChar d ℓ) : MultiIndexChar d ℓ where
  toAlgHom := f.toAlgHom.comp (antipodeMHatSub d ℓ)

private theorem toConvDual_mul (f g : MultiIndexChar d ℓ) :
    toConvDual (mul f g) = toConvDual f * toConvDual g := by apply WithConv.ext; rfl

private theorem toConvDual_one :
    toConvDual (one d ℓ) = (1 : WithConv (NegDegMultiSubalg d ℓ →ₗ[ℝ] ℝ)) := by
  apply WithConv.ext; ext x; simp [toConvDual, one]

private theorem toConvDual_inv_mul (f : MultiIndexChar d ℓ) :
    toConvDual (mul (inv f) f) = (1 : WithConv (NegDegMultiSubalg d ℓ →ₗ[ℝ] ℝ)) := by
  rw [toConvDual_mul]
  have h1 := LinearMap.algHom_comp_convMul_distrib f.toAlgHom
    (WithConv.toConv (antipodeMHatSub d ℓ).toLinearMap)
    (WithConv.toConv (LinearMap.id : NegDegMultiSubalg d ℓ →ₗ[ℝ] NegDegMultiSubalg d ℓ))
  rw [conv_antipode_mul_id d ℓ, LinearMap.algHom_comp_convOne] at h1
  exact WithConv.ext h1.symm

/-- Group structure on `\mathcal{G}_\mathbf{M}^-` under `\star_\mathbf{M}^-`. -/
noncomputable instance instGroupMultiIndexChar : Group (MultiIndexChar d ℓ) where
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
theorem one_toAlgHom : (1 : MultiIndexChar d ℓ).toAlgHom = counitMSub d ℓ := by rfl

@[simp]
theorem mul_toAlgHom (f g : MultiIndexChar d ℓ) :
    (f * g).toAlgHom = (Algebra.TensorProduct.lmul' ℝ).comp
      ((Algebra.TensorProduct.map f.toAlgHom g.toAlgHom).comp (deltaMHatSub d ℓ)) := by rfl

@[simp]
theorem inv_toAlgHom (f : MultiIndexChar d ℓ) :
    f⁻¹.toAlgHom = f.toAlgHom.comp (antipodeMHatSub d ℓ) := by rfl

theorem mul_apply (f g : MultiIndexChar d ℓ) (x : NegDegMultiSubalg d ℓ) :
    (f * g).toAlgHom x = Algebra.TensorProduct.lmul' ℝ
      (Algebra.TensorProduct.map f.toAlgHom g.toAlgHom (deltaMHatSub d ℓ x)) := by rfl

theorem inv_apply (f : MultiIndexChar d ℓ) (x : NegDegMultiSubalg d ℓ) :
    f⁻¹.toAlgHom x = f.toAlgHom (antipodeMHatSub d ℓ x) := by rfl

end MultiIndexChar

/-- Renormalisation algebra endomorphism
`M_{f_\mathbf{M}} = (f_\mathbf{M} \otimes \mathrm{id}) \circ \Delta_\mathbf{M}^-`
associated to a character `f_\mathbf{M} \in \mathcal{G}_\mathbf{M}^-`. -/
noncomputable def renormMapM {d : ℕ} {ℓ : ℝ} (f : MultiIndexChar d ℓ) :
    MultiIndexForestAlg →ₐ[ℝ] MultiIndexForestAlg :=
  (Algebra.TensorProduct.lid ℝ MultiIndexForestAlg).toAlgHom.comp
    ((Algebra.TensorProduct.map f.toAlgHom (AlgHom.id ℝ MultiIndexForestAlg)).comp
      (deltaMMinusCoact d ℓ))

theorem renormMapM_apply {d : ℕ} {ℓ : ℝ} (f : MultiIndexChar d ℓ) (x : MultiIndexForestAlg) :
    renormMapM f x = _root_.TensorProduct.lid ℝ MultiIndexForestAlg
      ((f.toAlgHom.toLinearMap).rTensor MultiIndexForestAlg (deltaMMinusCoact d ℓ x)) := by rfl

/-- The unit character induces the identity renormalisation map. -/
@[simp]
theorem renormMapM_one (d : ℕ) (ℓ : ℝ) :
    renormMapM (1 : MultiIndexChar d ℓ) = AlgHom.id ℝ MultiIndexForestAlg := by
  refine MvPolynomial.algHom_ext fun β ↦ ?_
  rw [renormMapM_apply, MultiIndexChar.one_toAlgHom, AlgHom.id_apply]
  exact Coalgebra.LeftComodule.lid_rTensor_counit_lcoact (R := ℝ)
    (C := NegDegMultiSubalg d ℓ) (MvPolynomial.X β)

/-- Composition law for multi-index renormalisation maps under left-comodule contraction:
`M_{f \star_\mathbf{M}^- g} = M_g \circ M_f`. Because `\hat{\Delta}_\mathbf{M}^-` is
non-cocommutative, this reverses the forward order displayed at `multi_indices_QFT.tex:2975`
(see Note 5 and `RenormOrderExample.lean`: `renormMapM_comp_ne_mul`). -/
theorem renormMapM_mul {d : ℕ} {ℓ : ℝ} (f g : MultiIndexChar d ℓ) :
    renormMapM (f * g) = (renormMapM g).comp (renormMapM f) := by
  refine MvPolynomial.algHom_ext fun β ↦ ?_
  rw [AlgHom.comp_apply, renormMapM_apply, renormMapM_apply, renormMapM_apply]
  have h := Coalgebra.LeftComodule.lid_rTensor_lcoact_comp
    (R := ℝ) (C := NegDegMultiSubalg d ℓ) (M := MultiIndexForestAlg)
    g.toConvDual f.toConvDual (MvPolynomial.X β)
  have hmul : (f.toConvDual * g.toConvDual).ofConv = (f * g).toAlgHom.toLinearMap := by
    rw [← MultiIndexChar.toConvDual_mul f g]; rfl
  rw [hmul] at h; exact h.symm

/-- Evaluating the counit after `renormMapM f` on a negative-degree element recovers `f`. -/
theorem counitM_renormMapM {d : ℕ} {ℓ : ℝ} (f : MultiIndexChar d ℓ) (x : NegDegMultiSubalg d ℓ) :
    counitM (renormMapM f x.1) = f.toAlgHom x := by
  have hcomm : counitM.comp (Algebra.TensorProduct.lid ℝ MultiIndexForestAlg).toAlgHom =
      (Algebra.TensorProduct.lid ℝ ℝ).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) counitM) :=
    Algebra.TensorProduct.ext (by ext) (MvPolynomial.algHom_ext fun _ ↦ by simp)
  have hco : ((Algebra.TensorProduct.map f.toAlgHom counitM).comp (deltaMMinusCoact d ℓ)).comp
      (NegDegMultiSubalg d ℓ).val =
      (Algebra.TensorProduct.map f.toAlgHom (AlgHom.id ℝ ℝ)).comp
        ((Algebra.TensorProduct.map (AlgHom.id ℝ (NegDegMultiSubalg d ℓ)) (counitMSub d ℓ)).comp
          (deltaMHatSub d ℓ)) := by
    rw [deltaMMinusCoact, deltaMHatSub, deltaMHat_def,
      ← AlgHom.comp_assoc (Algebra.TensorProduct.map f.toAlgHom counitM),
      ← Algebra.TensorProduct.map_comp, AlgHom.comp_id,
      ← AlgHom.comp_assoc (Algebra.TensorProduct.map f.toAlgHom (AlgHom.id ℝ ℝ)),
      ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, AlgHom.id_comp,
      ← AlgHom.comp_assoc (Algebra.TensorProduct.map f.toAlgHom (counitMSub d ℓ)),
      ← Algebra.TensorProduct.map_comp, counitMSub_comp_projNegMToSub,
      AlgHom.comp_assoc (Algebra.TensorProduct.map _ (projNegM d ℓ)),
      ← AlgHom.comp_assoc (Algebra.TensorProduct.map _ counitM),
      ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, counitM_comp_projNegM,
      ← AlgHom.comp_assoc]
  have hx := AlgHom.congr_fun hco x
  rw [AlgHom.comp_apply, Subalgebra.coe_val, AlgHom.comp_apply, deltaMHatSub_lTensor_counit] at hx
  rw [renormMapM, AlgHom.comp_apply, ← AlgHom.comp_apply counitM, hcomm, AlgHom.comp_apply,
    ← AlgHom.comp_apply (Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) counitM),
    ← AlgHom.comp_assoc (Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) counitM),
    ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_id, AlgHom.comp_apply, hx]
  simp [AlgHom.comp_apply, Algebra.TensorProduct.rid_symm_apply]

/-- The BPHZ character `\ell_\mathbf{M}^{\mathrm{BPHZ}} = \Pi_\mathbf{M} \circ
\mathcal{A}_\mathbf{M}` on `NegDegMultiSubalg d ℓ`. -/
noncomputable def bphzCharM {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) (ℓ : ℝ) : MultiIndexChar d ℓ where
  toAlgHom := (piMAlg Λ K X P).comp ((antipodeM d ℓ).comp (NegDegMultiSubalg d ℓ).val)

@[simp]
theorem bphzCharM_apply {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) (ℓ : ℝ)
    (x : NegDegMultiSubalg d ℓ) :
    (bphzCharM Λ K X P ℓ).toAlgHom x = piMAlg Λ K X P (antipodeM d ℓ x.1) := by rfl

/-- `\hat{M}_\mathbf{M}` coincides with `renormMapM` at the BPHZ character `bphzCharM`. -/
theorem renormMapM_bphzCharM (d : ℕ) (ℓ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) :
    renormMapM (bphzCharM Λ K X P ℓ) = renormMHat d ℓ Λ K X P := by
  rw [renormMapM, deltaMMinusCoact, ← AlgHom.comp_assoc (Algebra.TensorProduct.map _ _),
    ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, renormMHat_def]
  congr 2
  rw [bphzCharM, AlgHom.comp_assoc, AlgHom.comp_assoc, val_comp_projNegMToSub,
    antipodeM_comp_projNegM]

/-! ### Section 4: Hopf Algebra and Character Group Morphism via `\mathcal{P}` -/

/-- `mapPAlg` maps `\langle \mathcal{M}_- \rangle` into `\langle \mathcal{F}_- \rangle`. -/
theorem mapPAlg_mem_negDegDiagramSubalg {d : ℕ} {ℓ : ℝ} {x : MultiIndexForestAlg}
    (hx : x ∈ NegDegMultiSubalg d ℓ) : mapPAlg x ∈ NegDegDiagramSubalg d ℓ := by
  rw [mem_negDegDiagramSubalg_iff, ← AlgHom.comp_apply, projNegF_comp_mapPAlg, AlgHom.comp_apply,
    (mem_negDegMultiSubalg_iff d ℓ).mp hx]

/-- Restriction of the lifting algebra homomorphism `\mathcal{P}` to negative-degree subalgebras
`\langle \mathcal{M}_- \rangle \to \langle \mathcal{F}_- \rangle`. -/
noncomputable def mapPSub (d : ℕ) (ℓ : ℝ) :
    NegDegMultiSubalg d ℓ →ₐ[ℝ] NegDegDiagramSubalg d ℓ :=
  (mapPAlg.comp (NegDegMultiSubalg d ℓ).val).codRestrict (NegDegDiagramSubalg d ℓ)
    fun x ↦ mapPAlg_mem_negDegDiagramSubalg x.2

@[simp]
theorem coe_mapPSub (d : ℕ) (ℓ : ℝ) (x : NegDegMultiSubalg d ℓ) :
    (mapPSub d ℓ x : DiagramForestAlg) = mapPAlg x.1 := by rfl

theorem val_comp_mapPSub (d : ℕ) (ℓ : ℝ) :
    (NegDegDiagramSubalg d ℓ).val.comp (mapPSub d ℓ) =
      mapPAlg.comp (NegDegMultiSubalg d ℓ).val := by rfl

theorem mapPSub_comp_projNegMToSub (d : ℕ) (ℓ : ℝ) :
    (mapPSub d ℓ).comp (projNegMToSub d ℓ) = (projNegFToSub d ℓ).comp mapPAlg :=
  AlgHom.ext fun x ↦ Subtype.ext <| by
    simpa only [AlgHom.comp_apply, coe_mapPSub, coe_projNegMToSub, coe_projNegFToSub] using
      AlgHom.congr_fun (projNegF_comp_mapPAlg d ℓ).symm x

theorem mapPSub_injective (d : ℕ) (ℓ : ℝ) : Function.Injective (mapPSub d ℓ) :=
  fun _ _ hxy ↦ Subtype.ext (mapPAlg_injective (congrArg Subtype.val hxy))

/-- `mapPSub d ℓ` intertwines the projected Hopf coproducts `deltaMHatSub` and `deltaFHatSub`. -/
theorem deltaMHatSub_mapPSub (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.map (mapPSub d ℓ) (mapPSub d ℓ)).comp (deltaMHatSub d ℓ) =
      (deltaFHatSub d ℓ).comp (mapPSub d ℓ) := by
  let S := NegDegDiagramSubalg d ℓ; let valM := (NegDegMultiSubalg d ℓ).val
  refine eq_of_left_inv_comp
    (Algebra.TensorProduct.map (projNegFToSub d ℓ) (projNegFToSub d ℓ))
    (Algebra.TensorProduct.map S.val S.val) (by
      rw [← Algebra.TensorProduct.map_comp, projNegFToSub_comp_val,
        Algebra.TensorProduct.map_id]) ?_
  have hsplit : Algebra.TensorProduct.map (mapPAlg.comp valM) (mapPAlg.comp valM) =
      (Algebra.TensorProduct.map mapPAlg mapPAlg).comp
        (Algebra.TensorProduct.map valM valM) := by rw [← Algebra.TensorProduct.map_comp]
  rw [← AlgHom.comp_assoc, ← Algebra.TensorProduct.map_comp, val_comp_mapPSub, hsplit,
    AlgHom.comp_assoc, map_val_val_deltaMHatSub, ← AlgHom.comp_assoc,
    ← AlgHom.comp_assoc (Algebra.TensorProduct.map S.val S.val), map_val_val_deltaFHatSub,
    AlgHom.comp_assoc (deltaFHat d ℓ), val_comp_mapPSub, ← AlgHom.comp_assoc (deltaFHat d ℓ),
    ← deltaMHat_mapPAlg]

/-- `counitF` and `counitM` intertwine along `mapPAlg`. -/
theorem counitF_comp_mapPAlg : counitF.comp mapPAlg = counitM :=
  MvPolynomial.algHom_ext fun β ↦ by
    simp [AlgHom.comp_apply, mapPAlg_X, map_sum, map_smul]

/-- `mapPSub d ℓ` intertwines the counits `counitFSub` and `counitMSub`. -/
theorem counitFSub_comp_mapPSub (d : ℕ) (ℓ : ℝ) :
    (counitFSub d ℓ).comp (mapPSub d ℓ) = counitMSub d ℓ := by
  refine AlgHom.ext fun x ↦ ?_
  simp only [AlgHom.comp_apply, counitFSub_apply, coe_mapPSub, counitMSub_apply]
  rw [← AlgHom.comp_apply counitF mapPAlg, counitF_comp_mapPAlg]

/-- `mapPSub d ℓ` intertwines `antipodeMHatSub` and `antipodeFHatSub`. -/
theorem mapPSub_comp_antipodeMHatSub (d : ℕ) (ℓ : ℝ) :
    (mapPSub d ℓ).comp (antipodeMHatSub d ℓ) = (antipodeFHatSub d ℓ).comp (mapPSub d ℓ) := by
  refine AlgHom.ext fun x ↦ Subtype.ext ?_
  simp only [AlgHom.comp_apply, coe_mapPSub, coe_antipodeMHatSub, coe_antipodeFHatSub]
  exact AlgHom.congr_fun (mapPAlg_comp_antipodeMHat d ℓ) x.1

/-- Group homomorphism `\mathcal{G}_\mathbf{F}^- \to^* \mathcal{G}_\mathbf{M}^-` induced by
precomposition with `mapPSub d ℓ`. -/
noncomputable def pullbackCharP (d : ℕ) (ℓ : ℝ) : DiagramChar d ℓ →* MultiIndexChar d ℓ where
  toFun f := ⟨f.toAlgHom.comp (mapPSub d ℓ)⟩
  map_one' := by ext x; simp [counitFSub_comp_mapPSub]
  map_mul' f g := by
    ext x
    change (f * g).toAlgHom (mapPSub d ℓ x) =
      (⟨f.toAlgHom.comp (mapPSub d ℓ)⟩ *
        ⟨g.toAlgHom.comp (mapPSub d ℓ)⟩ : MultiIndexChar d ℓ).toAlgHom x
    rw [DiagramChar.mul_apply, MultiIndexChar.mul_apply, ← AlgHom.comp_apply (deltaFHatSub d ℓ),
      ← deltaMHatSub_mapPSub, AlgHom.comp_apply,
      ← AlgHom.comp_apply (Algebra.TensorProduct.map f.toAlgHom g.toAlgHom),
      ← Algebra.TensorProduct.map_comp]

@[simp]
theorem pullbackCharP_apply (d : ℕ) (ℓ : ℝ) (f : DiagramChar d ℓ) (x : NegDegMultiSubalg d ℓ) :
    (pullbackCharP d ℓ f).toAlgHom x = f.toAlgHom (mapPSub d ℓ x) := by rfl

/-- Explicit convolution-product preservation of `pullbackCharP`. -/
theorem pullbackCharP_mul (d : ℕ) (ℓ : ℝ) (f g : DiagramChar d ℓ) :
    pullbackCharP d ℓ (f * g) = pullbackCharP d ℓ f * pullbackCharP d ℓ g :=
  (pullbackCharP d ℓ).map_mul f g

/-- Explicit inverse preservation of `pullbackCharP`. -/
theorem pullbackCharP_inv (d : ℕ) (ℓ : ℝ) (f : DiagramChar d ℓ) :
    pullbackCharP d ℓ f⁻¹ = (pullbackCharP d ℓ f)⁻¹ :=
  (pullbackCharP d ℓ).map_inv f

/-- `pullbackCharP` maps `bphzCharF` to `bphzCharM`. -/
theorem pullbackCharP_bphzCharF (d : ℕ) (ℓ : ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    [hG : IsCenteredGaussianField Λ K X P] :
    pullbackCharP d ℓ (bphzCharF Λ K hG.kernel_symm ℓ) = bphzCharM Λ K X P ℓ := by
  ext x
  rw [pullbackCharP_apply, bphzCharF_apply, coe_mapPSub, ← AlgHom.comp_apply (antipodeF d ℓ),
    ← mapPAlg_comp_antipodeM, AlgHom.comp_apply, ← AlgHom.comp_apply (piFAlg Λ K hG.kernel_symm),
    ← coro_commute_alg Λ K X P, bphzCharM_apply]

/-- General character renormalisation intertwining:
`M_f \circ \mathcal{P} = \mathcal{P} \circ M_{f \circ \mathcal{P}|_{\langle \mathcal{M}_-
\rangle}}` for every `f \in \mathcal{G}_\mathbf{F}^-`. -/
theorem renormMapF_comp_mapPAlg {d : ℕ} {ℓ : ℝ} (f : DiagramChar d ℓ) :
    (renormMapF f).comp mapPAlg = mapPAlg.comp (renormMapM (pullbackCharP d ℓ f)) := by
  have hlid : (Algebra.TensorProduct.lid ℝ DiagramForestAlg).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) mapPAlg) =
      mapPAlg.comp (Algebra.TensorProduct.lid ℝ MultiIndexForestAlg).toAlgHom :=
    Algebra.TensorProduct.ext (by ext) (MvPolynomial.algHom_ext fun _ ↦ by simp)
  have hcoact : deltaFMinusCoact d ℓ =
      (Algebra.TensorProduct.map (projNegFToSub d ℓ) (AlgHom.id ℝ DiagramForestAlg)).comp
        (deltaFMinusAlg d ℓ) := by
    rw [← map_val_id_deltaFMinusCoact d ℓ, ← AlgHom.comp_assoc,
      ← Algebra.TensorProduct.map_comp, projNegFToSub_comp_val, AlgHom.id_comp,
      Algebra.TensorProduct.map_id, AlgHom.id_comp]
  have hrenormF : renormMapF f = (Algebra.TensorProduct.lid ℝ DiagramForestAlg).toAlgHom.comp
      ((Algebra.TensorProduct.map (f.toAlgHom.comp (projNegFToSub d ℓ))
        (AlgHom.id ℝ DiagramForestAlg)).comp (deltaFMinusAlg d ℓ)) := by
    refine AlgHom.ext fun y ↦ ?_
    have hmap : (f.toAlgHom.toLinearMap).rTensor DiagramForestAlg ∘ₗ
        (Algebra.TensorProduct.map (projNegFToSub d ℓ)
          (AlgHom.id ℝ DiagramForestAlg)).toLinearMap =
        (Algebra.TensorProduct.map (f.toAlgHom.comp (projNegFToSub d ℓ))
          (AlgHom.id ℝ DiagramForestAlg)).toLinearMap :=
      TensorProduct.ext' fun _ _ ↦ by simp
    rw [renormMapF_apply, AlgHom.comp_apply, AlgHom.comp_apply, hcoact, AlgHom.comp_apply]
    exact congrArg (Algebra.TensorProduct.lid ℝ DiagramForestAlg)
      (LinearMap.congr_fun hmap (deltaFMinusAlg d ℓ y))
  have hsplit : Algebra.TensorProduct.map
      ((pullbackCharP d ℓ f).toAlgHom.comp (projNegMToSub d ℓ)) mapPAlg =
      (Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) mapPAlg).comp
        ((Algebra.TensorProduct.map (pullbackCharP d ℓ f).toAlgHom
          (AlgHom.id ℝ MultiIndexForestAlg)).comp
            (Algebra.TensorProduct.map (projNegMToSub d ℓ) (AlgHom.id ℝ MultiIndexForestAlg))) := by
    rw [← Algebra.TensorProduct.map_comp, ← Algebra.TensorProduct.map_comp, AlgHom.id_comp,
      AlgHom.id_comp, AlgHom.comp_id]
  have hchar : f.toAlgHom.comp (mapPSub d ℓ) = (pullbackCharP d ℓ f).toAlgHom := rfl
  rw [hrenormF, renormMapM, deltaMMinusCoact, AlgHom.comp_assoc, AlgHom.comp_assoc,
    ← deltaMMinusAlg_mapPAlg, ← AlgHom.comp_assoc (Algebra.TensorProduct.map _ _),
    ← Algebra.TensorProduct.map_comp, AlgHom.id_comp, AlgHom.comp_assoc f.toAlgHom,
    ← mapPSub_comp_projNegMToSub, ← AlgHom.comp_assoc f.toAlgHom, hchar, hsplit,
    AlgHom.comp_assoc (Algebra.TensorProduct.map (AlgHom.id ℝ ℝ) mapPAlg),
    ← AlgHom.comp_assoc (Algebra.TensorProduct.lid ℝ DiagramForestAlg).toAlgHom, hlid]
  simp only [AlgHom.comp_assoc]

/-! ### Section 5: Multi-Index Note 2 Counterexample (`z_2^2` in `\Phi^4_3`) -/

/-- The `Φ^4_3` populated multi-index `z_2^2` (2-edge dipole) for the Note 2 counterexample. -/
noncomputable def erratum2MultiIndex : MultiIndex :=
  countingMap (concreteBanana 2 (by norm_num)).toFeynmanDiagram

/-- Explicit `RawMultiIndex` value of `erratum2MultiIndex`: `z_2^2 = Finsupp.single 2 2`. -/
theorem erratum2MultiIndex_val : erratum2MultiIndex.1 = Finsupp.single 2 2 := by
  rw [erratum2MultiIndex, countingMap_val, countingMapRaw_mk, concreteBanana_countingMapRaw]

/-- In `Φ^4_3` (`d = 3, \ell = -1`), `z_2^2` has strictly positive degree `+1`. -/
theorem multiDeg_erratum2MultiIndex : multiDeg 3 (-1) erratum2MultiIndex = 1 := by
  rw [multiDeg_def, erratum2MultiIndex_val, multiEdgeSum_single, multiNorm_single]; norm_num

/-- Raw-degree formulation: `multiDegRaw 3 (-1) erratum2MultiIndex.1 = 1`. -/
theorem multiDegRaw_erratum2MultiIndex : multiDegRaw 3 (-1) erratum2MultiIndex.1 = 1 := by
  rw [multiDegRaw_def, ← multiDeg_def, multiDeg_erratum2MultiIndex]

/-- In `Φ^4_3` (`d = 3, \ell = -1`), `z_2^2` does not have non-positive degree. -/
theorem not_isNegDegMultiIndex_erratum2MultiIndex :
    ¬ IsNegDegMultiIndex 3 (-1) erratum2MultiIndex := by
  rw [isNegDegMultiIndex_iff, multiDeg_erratum2MultiIndex]; norm_num

/-- The reduced coproduct `\Delta_\mathbf{M}` vanishes on `z_2^2`. -/
theorem deltaM_erratum2MultiIndex : deltaM 3 (-1) erratum2MultiIndex = 0 := by
  rw [deltaM_def, deltaMWhere_def]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [mem_deltaMSupportWhere] at hp
  have hlt := (multiNorm_lt_of_mem_support_simInsertMRaw hp.1
    (mem_support_simInsertMRaw_of_extractCoeffM_ne_zero hp.2.2)).1
  have h2 : 2 ≤ multiNorm p.2.1 := MultiIndex.two_le_multiNorm p.2
  rw [erratum2MultiIndex_val, multiNorm_single] at hlt
  omega

/-- Explicit evaluation of `deltaMMinusUnproj` on `z_2^2` in `Φ^4_3`. -/
theorem deltaMMinusUnproj_erratum2MultiIndex :
    deltaMMinusUnproj 3 (-1) erratum2MultiIndex =
      1 ⊗ₜ[ℝ] MvPolynomial.X erratum2MultiIndex + MvPolynomial.X erratum2MultiIndex ⊗ₜ[ℝ] 1 := by
  rw [deltaMMinusUnproj_def, deltaM_erratum2MultiIndex, add_zero]

/-- Explicit evaluation of the projected coproduct `deltaMMinus` on `z_2^2` in `Φ^4_3`. -/
theorem deltaMMinus_erratum2MultiIndex :
    deltaMMinus 3 (-1) erratum2MultiIndex = 1 ⊗ₜ[ℝ] MvPolynomial.X erratum2MultiIndex := by
  rw [deltaMMinus_def, projNegM_X_of_not_negDeg not_isNegDegMultiIndex_erratum2MultiIndex,
    TensorProduct.zero_tmul, add_zero, deltaM_erratum2MultiIndex, add_zero]

/-- Note 2 (target-range failure): `deltaMMinusUnproj` leaves `NegDegMultiSubalg` at `z_2^2`. -/
theorem deltaMMinusUnproj_erratum2MultiIndex_not_mem_subalg :
    ¬ ∃ z : NegDegMultiSubalg 3 (-1) ⊗[ℝ] MultiIndexForestAlg,
        Algebra.TensorProduct.map (NegDegMultiSubalg 3 (-1)).val
          (AlgHom.id ℝ MultiIndexForestAlg) z =
          deltaMMinusUnproj 3 (-1) erratum2MultiIndex := by
  rintro ⟨z, hz⟩
  have hfix : Algebra.TensorProduct.map (projNegM 3 (-1)) (AlgHom.id ℝ MultiIndexForestAlg)
      (deltaMMinusUnproj 3 (-1) erratum2MultiIndex) =
      deltaMMinusUnproj 3 (-1) erratum2MultiIndex := by
    rw [← hz, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, projNegM_comp_val,
      AlgHom.id_comp]
  rw [deltaMMinusUnproj_erratum2MultiIndex, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, AlgHom.id_apply,
    projNegM_X_of_not_negDeg not_isNegDegMultiIndex_erratum2MultiIndex, TensorProduct.zero_tmul,
    add_zero] at hfix
  have hzero : (MvPolynomial.X erratum2MultiIndex : MultiIndexForestAlg) ⊗ₜ[ℝ]
      (1 : MultiIndexForestAlg) = 0 := left_eq_add.mp hfix
  have hrid := congrArg ((Algebra.TensorProduct.rid ℝ ℝ MultiIndexForestAlg).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg) counitM)) hzero
  simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one,
    map_zero, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.rid_tmul, one_smul] at hrid
  exact MvPolynomial.X_ne_zero erratum2MultiIndex hrid

/-- Unprojected version of `\hat{\Delta}_\mathbf{M}^- = (\mathrm{id} \otimes \pi_\mathbf{M}^-)
\circ \Delta_\mathbf{M}^-` using `deltaMMinusUnprojAlg`. -/
noncomputable def deltaMHatUnproj (d : ℕ) (ℓ : ℝ) :
    MultiIndexForestAlg →ₐ[ℝ] MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg :=
  (Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg) (projNegM d ℓ)).comp
    (deltaMMinusUnprojAlg d ℓ)

private noncomputable def evalOneM : MultiIndexForestAlg →ₐ[ℝ] ℝ :=
  MvPolynomial.aeval fun _ : MultiIndex ↦ (1 : ℝ)

private noncomputable def middleProbeM :
    MultiIndexForestAlg ⊗[ℝ] (MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg) →ₐ[ℝ] ℝ :=
  (Algebra.TensorProduct.lmul' ℝ).comp
    (Algebra.TensorProduct.map counitM
      ((Algebra.TensorProduct.lmul' ℝ).comp (Algebra.TensorProduct.map evalOneM counitM)))

private theorem middleProbeM_tmul (a b c : MultiIndexForestAlg) :
    middleProbeM (a ⊗ₜ[ℝ] (b ⊗ₜ[ℝ] c)) = counitM a * (evalOneM b * counitM c) := by
  simp [middleProbeM]

private theorem middleProbeM_coassoc_lhs :
    middleProbeM (Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg)
      (deltaMMinusUnprojAlg 3 (-1))
      (deltaMMinusUnprojAlg 3 (-1) (MvPolynomial.X erratum2MultiIndex))) = 1 := by
  simp [deltaMMinusUnprojAlg_X, deltaMMinusUnproj_erratum2MultiIndex,
    Algebra.TensorProduct.one_def, TensorProduct.tmul_add, middleProbeM_tmul, evalOneM]

/-- Note 2 (coaction coassociativity failure against `deltaMHatUnproj`): at the `Φ^4_3`
multi-index `z_2^2` (`erratum2MultiIndex`),
`(\mathrm{id} \otimes \Delta_{\mathrm{unproj}}) \circ \Delta_{\mathrm{unproj}} \neq
\mathrm{assoc} \circ (\hat{\Delta}_{\mathrm{unproj}} \otimes \mathrm{id}) \circ
\Delta_{\mathrm{unproj}}`. -/
theorem deltaMMinusUnproj_coassoc_fails :
    Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg) (deltaMMinusUnprojAlg 3 (-1))
        (deltaMMinusUnprojAlg 3 (-1) (MvPolynomial.X erratum2MultiIndex)) ≠
      Algebra.TensorProduct.assoc ℝ ℝ ℝ MultiIndexForestAlg MultiIndexForestAlg
          MultiIndexForestAlg
        (Algebra.TensorProduct.map (deltaMHatUnproj 3 (-1)) (AlgHom.id ℝ MultiIndexForestAlg)
          (deltaMMinusUnprojAlg 3 (-1) (MvPolynomial.X erratum2MultiIndex))) := by
  intro heq
  have hprobe := congrArg middleProbeM heq
  have hhat : deltaMHatUnproj 3 (-1) (MvPolynomial.X erratum2MultiIndex) =
      MvPolynomial.X erratum2MultiIndex ⊗ₜ[ℝ] 1 := by
    rw [deltaMHatUnproj, AlgHom.comp_apply, deltaMMinusUnprojAlg_X,
      deltaMMinusUnproj_erratum2MultiIndex, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply, AlgHom.id_apply,
      projNegM_X_of_not_negDeg not_isNegDegMultiIndex_erratum2MultiIndex, map_one,
      TensorProduct.tmul_zero, zero_add]
  rw [middleProbeM_coassoc_lhs] at hprobe
  simp [deltaMMinusUnprojAlg_X, deltaMMinusUnproj_erratum2MultiIndex, hhat,
    Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul,
    middleProbeM_tmul] at hprobe

/-- Note 2 (coaction coassociativity failure against `deltaMHat`): at `erratum2MultiIndex`,
`deltaMMinusUnprojAlg` also fails coaction coassociativity with the projected coproduct
`deltaMHat 3 (-1)`. -/
theorem deltaMMinusUnproj_coassoc_hat_fails :
    Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg) (deltaMMinusUnprojAlg 3 (-1))
        (deltaMMinusUnprojAlg 3 (-1) (MvPolynomial.X erratum2MultiIndex)) ≠
      Algebra.TensorProduct.assoc ℝ ℝ ℝ MultiIndexForestAlg MultiIndexForestAlg
          MultiIndexForestAlg
        (Algebra.TensorProduct.map (deltaMHat 3 (-1)) (AlgHom.id ℝ MultiIndexForestAlg)
          (deltaMMinusUnprojAlg 3 (-1) (MvPolynomial.X erratum2MultiIndex))) := by
  intro heq
  have hprobe := congrArg middleProbeM heq
  have hhat : deltaMHat 3 (-1) (MvPolynomial.X erratum2MultiIndex) = 0 := by
    rw [deltaMHat_apply, deltaMMinusAlg_X, deltaMMinus_erratum2MultiIndex,
      Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      projNegM_X_of_not_negDeg not_isNegDegMultiIndex_erratum2MultiIndex, TensorProduct.tmul_zero]
  rw [middleProbeM_coassoc_lhs] at hprobe
  simp [deltaMMinusUnprojAlg_X, deltaMMinusUnproj_erratum2MultiIndex, hhat,
    Algebra.TensorProduct.one_def, Algebra.TensorProduct.assoc_tmul,
    middleProbeM_tmul] at hprobe

end

end Papers.arxiv_2501_08151
