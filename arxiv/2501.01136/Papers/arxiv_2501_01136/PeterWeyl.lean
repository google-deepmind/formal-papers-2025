module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Bousias, Stefanos Pertigkiozoglou,
   Kostas Daniilidis, George Pappas, "Symmetries-enhanced Multi-Agent Reinforcement Learning",
   arXiv:2501.01136 (v2), https://arxiv.org/abs/2501.01136. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.RepresentationTheory.Compact.IsotypicBlock.Basic
public import TauCeti.RepresentationTheory.Compact.PeterWeyl
public import Papers.arxiv_2501_01136.PeterWeylIsotypic

/-!
# Peter-Weyl Theorem, Part 3 (`L²(G)` Block Decomposition, Multiplicity, and Basis)

This module formalizes Part 3 of the Peter-Weyl Theorem from Appendix IV
(`files/Appendix.tex:264-267`) of Nikolaos Bousias, Stefanos Pertigkiozoglou, Kostas
Daniilidis, and George Pappas, *Symmetries-enhanced Multi-Agent Reinforcement Learning*,
`arXiv:2501.01136v2`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
the `L²(G)` block decomposition, regular multiplicity `d_ρ`, and the explicit orthonormal
Hilbert basis `{√d_ρ ρ_{ij}}`. Matrix coefficients and Parts 1--2 of the Peter-Weyl Theorem
are formalized in `Papers.arxiv_2501_01136.PeterWeylIsotypic`.

## Main declarations

* `Papers.arxiv_2501_01136.peterWeylBlockColumn`,
  `Papers.arxiv_2501_01136.peterWeylBlockColumn_def`,
  `Papers.arxiv_2501_01136.peterWeyl_part3_L2_block_hilbertSum`,
  `Papers.arxiv_2501_01136.peterWeyl_part3_regular_multiplicity`,
  `Papers.arxiv_2501_01136.peterWeyl_part3_orthonormalBasis_formula`.

## Source correspondence

Corresponds to `arXiv:2501.01136v2`, `files/Appendix.tex:264-267`:
* `files/Appendix.tex:264-267` (Theorem `Peter-Weyl` Part 3): `peterWeylBlockColumn`,
  `peterWeyl_part3_L2_block_hilbertSum`, `peterWeyl_part3_regular_multiplicity`,
  `peterWeyl_part3_orthonormalBasis_formula`.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2501_01136

section PeterWeyl

/-! ## Peter-Weyl Theorem, Part 3 (`L²(G)` Decomposition, Multiplicity, and Basis) -/

section Part3

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- `i`-th irreducible column subspace of `ε_m ⊆ L²(G)` under the left regular representation. -/
noncomputable def peterWeylBlockColumn (m : TauCeti.IrrepModel ℂ G) (i : Fin m.dim) :
    Submodule ℂ (TauCeti.peterWeylBlock m) :=
  Submodule.span ℂ (Set.range fun j : Fin m.dim ↦ TauCeti.peterWeylBlockOrthonormalBasis m (i, j))

theorem peterWeylBlockColumn_def (m : TauCeti.IrrepModel ℂ G) (i : Fin m.dim) :
    peterWeylBlockColumn m i = Submodule.span ℂ
      (Set.range fun j : Fin m.dim ↦ TauCeti.peterWeylBlockOrthonormalBasis m (i, j)) := by rfl

/-- **Peter-Weyl Theorem, Part 3a (`L²(G)` Block Decomposition)**. -/
theorem peterWeyl_part3_L2_block_hilbertSum :
    IsHilbertSum ℂ
        (fun c : TauCeti.IrrepClass ℂ G ↦
          (TauCeti.peterWeylBlock (TauCeti.IrrepClass.model c) : Type _))
        (fun c ↦ (TauCeti.peterWeylBlock (TauCeti.IrrepClass.model c)).subtypeₗᵢ) ∧
      ∀ c : TauCeti.IrrepClass ℂ G,
        Module.finrank ℂ (TauCeti.peterWeylBlock (TauCeti.IrrepClass.model c)) =
          (TauCeti.IrrepClass.model c).dim ^ 2 :=
  ⟨TauCeti.isHilbertSum_peterWeylBlock (TauCeti.isIrrepSkeleton_model ℂ G),
    fun c ↦ TauCeti.finrank_peterWeylBlock (TauCeti.IrrepClass.model c)⟩

/-- **Peter-Weyl Theorem, Part 3b (Multiplicity `d_ρ` in the Regular Representation)**. -/
theorem peterWeyl_part3_regular_multiplicity (c : TauCeti.IrrepClass ℂ G) :
    let m := TauCeti.IrrepClass.model c
    let π_blk := (TauCeti.leftRegularLp ℂ G).subrepresentation (TauCeti.peterWeylBlock m)
      (TauCeti.leftRegularLp_mem_peterWeylBlock m)
    OrthogonalFamily ℂ (fun i : Fin m.dim ↦ peterWeylBlockColumn m i)
        (fun i ↦ (peterWeylBlockColumn m i).subtypeₗᵢ) ∧
      DirectSum.IsInternal (peterWeylBlockColumn m) ∧
      ∀ i : Fin m.dim,
        ∃ hinv : ∀ g : G, ∀ f ∈ peterWeylBlockColumn m i, π_blk g f ∈ peterWeylBlockColumn m i,
          ∃ e : EuclideanSpace ℂ (Fin m.dim) ≃ₗᵢ[ℂ] peterWeylBlockColumn m i,
            ContinuousLinearEquiv.congr e.toContinuousLinearEquiv m.rep =
              π_blk.subrepresentation (peterWeylBlockColumn m i) hinv := by
  classical
  intro m π_blk
  let b := TauCeti.peterWeylBlockOrthonormalBasis m
  have horth : OrthogonalFamily ℂ (fun i : Fin m.dim ↦ peterWeylBlockColumn m i)
      (fun i ↦ (peterWeylBlockColumn m i).subtypeₗᵢ) := by
    intro i₁ i₂ hne u₁ u₂
    have hsp : peterWeylBlockColumn m i₂ ≤ (peterWeylBlockColumn m i₁)ᗮ := by
      rw [peterWeylBlockColumn_def, Submodule.span_le]; rintro _ ⟨j₂, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal, peterWeylBlockColumn_def]
      refine fun y hy ↦ Submodule.span_induction ?_ (inner_zero_left _)
        (fun _ _ _ _ hx₁ hx₂ ↦ by rw [inner_add_left, hx₁, hx₂, add_zero])
        (fun r _ _ hx ↦ by rw [inner_smul_left, hx, mul_zero]) hy
      rintro _ ⟨j₁, rfl⟩; exact b.orthonormal.2 fun hpair ↦ hne (Prod.mk.inj hpair).1
    exact (Submodule.mem_orthogonal _ _).mp (hsp u₂.2) u₁.1 u₁.2
  have hsup : ⨆ i : Fin m.dim, peterWeylBlockColumn m i = ⊤ := by
    rw [eq_top_iff]; intro f _; rw [← b.sum_repr f]
    exact Submodule.sum_mem _ fun ⟨i, j⟩ _ ↦
      Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem i (Submodule.subset_span ⟨j, rfl⟩))
  refine ⟨horth, horth.isInternal_iff.mpr (by rw [hsup, Submodule.top_orthogonal_eq_bot]),
    fun i ↦ ?_⟩
  let ψₗ : EuclideanSpace ℂ (Fin m.dim) →ₗ[ℂ] TauCeti.peterWeylBlock m :=
    { toFun := fun w ↦ ⟨(Real.sqrt m.dim : ℂ) •
          ContRepresentation.matrixCoeffLp m.rep m.continuous_rep (m.basis i) w,
        Submodule.smul_mem _ _ (TauCeti.matrixCoeffLp_mem_peterWeylBlock m (m.basis i) w)⟩
      map_add' := fun _ _ ↦ Subtype.ext
        (by simp [ContRepresentation.matrixCoeffLp_add_right, smul_add])
      map_smul' := fun _ _ ↦ Subtype.ext
        (by simp [ContRepresentation.matrixCoeffLp_smul_right, smul_comm]) }
  have hψ_norm : ∀ w, ‖ψₗ w‖ = ‖w‖ := fun w ↦ by
    have hinner : ⟪(ψₗ w : Lp ℂ 2 (TauCeti.haarProb G)), (ψₗ w : Lp ℂ 2 _)⟫_ℂ = ⟪w, w⟫_ℂ := by
      change ⟪(Real.sqrt m.dim : ℂ) •
          ContRepresentation.matrixCoeffLp m.rep m.continuous_rep (m.basis i) w,
        (Real.sqrt m.dim : ℂ) •
          ContRepresentation.matrixCoeffLp m.rep m.continuous_rep (m.basis i) w⟫_ℂ = ⟪w, w⟫_ℂ
      rw [inner_smul_left, inner_smul_right,
        ContRepresentation.schur_orthogonality_self m.rep m.continuous_rep m.isUnitary
          m.isIrreducible, finrank_euclideanSpace_fin,
        show ⟪m.basis i, m.basis i⟫_ℂ = 1 by
          rw [inner_self_eq_norm_sq_to_K, m.basis.orthonormal.1 i]; simp]
      have hd : (m.dim : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt m.dim_pos)
      have hsq : ((Real.sqrt m.dim : ℝ) : ℂ) * ((Real.sqrt m.dim : ℝ) : ℂ) = (m.dim : ℂ) := by
        norm_cast; exact Real.mul_self_sqrt (Nat.cast_nonneg m.dim)
      simp only [map_one, one_mul, Complex.conj_ofReal]
      calc ((Real.sqrt m.dim : ℝ) : ℂ) *
            (((Real.sqrt m.dim : ℝ) : ℂ) * ((m.dim : ℂ)⁻¹ * ⟪w, w⟫_ℂ))
          = (((Real.sqrt m.dim : ℝ) : ℂ) * ((Real.sqrt m.dim : ℝ) : ℂ)) *
              (m.dim : ℂ)⁻¹ * ⟪w, w⟫_ℂ := by ring
        _ = ⟪w, w⟫_ℂ := by rw [hsq, mul_inv_cancel₀ hd, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective <| by
      simpa [inner_self_eq_norm_sq_to_K] using hinner)
  let ψ : EuclideanSpace ℂ (Fin m.dim) →ₗᵢ[ℂ] TauCeti.peterWeylBlock m := ⟨ψₗ, hψ_norm⟩
  have hψ_basis : ∀ j : Fin m.dim, ψ (m.basis j) = b (i, j) := fun j ↦ Subtype.ext <| by
    rw [TauCeti.coe_peterWeylBlockOrthonormalBasis (fun _ : Unit ↦ m) () (i, j),
      TauCeti.peterWeylFamily_apply]; rfl
  have hrange : LinearMap.range ψ.toLinearMap = peterWeylBlockColumn m i := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩; rw [← m.basis.sum_repr w, map_sum]
      exact Submodule.sum_mem _ fun j _ ↦ by
        rw [LinearIsometry.coe_toLinearMap, map_smul, hψ_basis]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rw [peterWeylBlockColumn_def, Submodule.span_le]
      rintro _ ⟨j, rfl⟩; exact ⟨m.basis j, hψ_basis j⟩
  have hψ_eqv : ∀ (g : G) (w : EuclideanSpace ℂ (Fin m.dim)),
      π_blk g (ψ w) = ψ (m.rep g w) := fun g w ↦ Subtype.ext <| by
    change ((π_blk g (ψ w) : TauCeti.peterWeylBlock m) : Lp ℂ 2 (TauCeti.haarProb G)) =
      ((ψ (m.rep g w) : TauCeti.peterWeylBlock m) : Lp ℂ 2 (TauCeti.haarProb G))
    rw [ContRepresentation.coe_subrepresentation_apply]
    exact (map_smul (TauCeti.leftRegularLp ℂ G g) (Real.sqrt m.dim : ℂ) _).trans
      (congrArg ((Real.sqrt m.dim : ℂ) • ·)
        (ContRepresentation.leftRegularLp_matrixCoeffLp m.rep m.continuous_rep m.isUnitary
          g (m.basis i) w))
  have hinv : ∀ g : G, ∀ f ∈ peterWeylBlockColumn m i, π_blk g f ∈ peterWeylBlockColumn m i := by
    rw [← hrange]; rintro g _ ⟨w, rfl⟩; exact ⟨m.rep g w, (hψ_eqv g w).symm⟩
  let eCol : EuclideanSpace ℂ (Fin m.dim) ≃ₗᵢ[ℂ] peterWeylBlockColumn m i :=
    { (LinearEquiv.ofInjective ψ.toLinearMap ψ.injective).trans (LinearEquiv.ofEq _ _ hrange) with
      norm_map' := fun w ↦ ψ.norm_map w }
  refine ⟨hinv, eCol, DFunLike.ext _ _ fun g ↦ ContinuousLinearMap.ext fun f ↦ ?_⟩
  obtain ⟨w, rfl⟩ := eCol.surjective f
  refine Subtype.ext ?_
  rw [ContRepresentation.coe_subrepresentation_apply, ContinuousLinearEquiv.congr_apply,
    eCol.coe_toContinuousLinearEquiv]
  change (eCol (m.rep g (eCol.toContinuousLinearEquiv.symm (eCol.toContinuousLinearEquiv w))) :
    TauCeti.peterWeylBlock m) = π_blk g (eCol w)
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (hψ_eqv g w).symm

/-- **Peter-Weyl Theorem, Part 3c (Explicit Orthonormal Basis `{√d_ρ ρ_{ij}}` of `L²(G)`)**. -/
theorem peterWeyl_part3_orthonormalBasis_formula (c : TauCeti.IrrepClass ℂ G)
    (i j : Fin (TauCeti.IrrepClass.model c).dim) :
    TauCeti.stdPeterWeylBasis ℂ G ⟨c, (i, j)⟩ =
        (Real.sqrt (TauCeti.IrrepClass.model c).dim : ℂ) •
          ContRepresentation.matrixCoeffLp (TauCeti.IrrepClass.model c).rep
            (TauCeti.IrrepClass.model c).continuous_rep
            ((TauCeti.IrrepClass.model c).basis i)
            ((TauCeti.IrrepClass.model c).basis j) ∧
      (TauCeti.stdPeterWeylBasis ℂ G ⟨c, (i, j)⟩ : G → ℂ) =ᵐ[TauCeti.haarProb G]
        fun g ↦ (Real.sqrt (TauCeti.IrrepClass.model c).dim : ℂ) *
          basisMatrixCoeff (TauCeti.IrrepClass.model c).rep
            (TauCeti.IrrepClass.model c).continuous_rep
            (TauCeti.IrrepClass.model c).basis i j g := by
  refine ⟨by rw [TauCeti.coe_stdPeterWeylBasis, TauCeti.peterWeylFamily_apply]; rfl, ?_⟩
  rw [TauCeti.coe_stdPeterWeylBasis]
  filter_upwards [TauCeti.coeFn_peterWeylFamily
    (TauCeti.IrrepClass.model (𝕜 := ℂ) (G := G)) ⟨c, (i, j)⟩] with g hg
  rw [hg, basisMatrixCoeff_apply]; rfl

end Part3

end PeterWeyl

end Papers.arxiv_2501_01136
