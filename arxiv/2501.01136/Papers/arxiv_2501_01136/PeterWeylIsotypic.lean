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

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.RepresentationTheory.Compact.PeterWeyl
public import TauCeti.RepresentationTheory.Continuous.OrthogonalDecomposition
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.RepresentationTheory.Continuous.StronglyContinuous

/-!
# Matrix Coefficients and the Peter-Weyl Theorem (Parts 1 and 2)

This module formalizes matrix coefficients and the Peter-Weyl Theorem Parts 1 and 2 from
Appendix IV (`files/Appendix.tex:255-263`) of Nikolaos Bousias, Stefanos Pertigkiozoglou, Kostas
Daniilidis, and George Pappas, *Symmetries-enhanced Multi-Agent Reinforcement Learning*,
`arXiv:2501.01136v2`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
orthonormal-basis matrix coefficients, Part 1 (uniform density and approximation in `C(G, ℂ)`),
and Part 2 (general Hilbert isotypic decomposition and finite-dimensional multiplicity
specialization).

## Main declarations

* `Papers.arxiv_2501_01136.basisMatrixCoeff`,
  `Papers.arxiv_2501_01136.basisMatrixCoeff_def`,
  `Papers.arxiv_2501_01136.basisMatrixCoeff_apply`,
  `Papers.arxiv_2501_01136.star_basisMatrixCoeff_apply`.
* `Papers.arxiv_2501_01136.peterWeyl_part1_dense`,
  `Papers.arxiv_2501_01136.peterWeyl_part1_uniform_approx`.
* `Papers.arxiv_2501_01136.IsIrrepSubspaceOfClass`,
  `Papers.arxiv_2501_01136.isIrrepSubspaceOfClass_iff`,
  `Papers.arxiv_2501_01136.isIrrepSubspaceOfClass_iff_unitary`,
  `Papers.arxiv_2501_01136.hilbertIsotypicSubspace`,
  `Papers.arxiv_2501_01136.hilbertIsotypicSubspace_def`,
  `Papers.arxiv_2501_01136.isClosed_hilbertIsotypicSubspace`,
  `Papers.arxiv_2501_01136.instCompleteSpaceHilbertIsotypicSubspace`,
  `Papers.arxiv_2501_01136.le_hilbertIsotypicSubspace_of_isIrrepSubspaceOfClass`,
  `Papers.arxiv_2501_01136.hilbertIsotypicSubspace_invariant`,
  `Papers.arxiv_2501_01136.peterWeyl_part2_hilbertSum_isotypic`,
  `Papers.arxiv_2501_01136.peterWeyl_part2_isotypic_irreducible_hilbertSum`,
  `Papers.arxiv_2501_01136.peterWeyl_part2_isotypic_finiteDimensional`.

## Source correspondence

Corresponds to `arXiv:2501.01136v2`, `files/Appendix.tex:255-263`:
* `files/Appendix.tex:255-263` (Matrix coefficients and Theorem `Peter-Weyl` Parts 1--2):
  `basisMatrixCoeff`, `peterWeyl_part1_dense`, `peterWeyl_part1_uniform_approx`,
  `hilbertIsotypicSubspace`, `peterWeyl_part2_hilbertSum_isotypic`,
  `peterWeyl_part2_isotypic_irreducible_hilbertSum`,
  `peterWeyl_part2_isotypic_finiteDimensional`.

## Formalization notes

* In `files/Appendix.tex:261`, Part 2 of the Peter-Weyl Theorem writes a finite index
  $M_\rho = \bigoplus_{i=1}^n H_\rho$ for a general complex Hilbert space representation $\pi$;
  in general the multiplicity index set may be infinite
  (`peterWeyl_part2_isotypic_irreducible_hilbertSum`), with finite $n = \dim M_\rho / d_\rho$
  recovered whenever $M_\rho$ is finite-dimensional (`peterWeyl_part2_isotypic_finiteDimensional`).
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2501_01136

/-! ## Matrix Coefficients and the Peter-Weyl Theorem (Parts 1 and 2) -/

section PeterWeyl

universe u

section MatrixCoeff

variable {G V ι : Type*} [Monoid G] [TopologicalSpace G] [Fintype ι]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- Matrix coefficient `ρ_{ij}(g) = Φ_{e_i, e_j}(g) = ⟪π(g) e_i, e_j⟫_ℂ` in an orthonormal basis. -/
noncomputable def basisMatrixCoeff (π : ContRepresentation ℂ G V) (hπ : Continuous π)
    (e : OrthonormalBasis ι ℂ V) (i j : ι) : C(G, ℂ) := π.matrixCoeff hπ (e i) (e j)

theorem basisMatrixCoeff_def (π : ContRepresentation ℂ G V) (hπ : Continuous π)
    (e : OrthonormalBasis ι ℂ V) (i j : ι) :
    basisMatrixCoeff π hπ e i j = π.matrixCoeff hπ (e i) (e j) := by rfl

@[simp]
theorem basisMatrixCoeff_apply (π : ContRepresentation ℂ G V) (hπ : Continuous π)
    (e : OrthonormalBasis ι ℂ V) (i j : ι) (g : G) :
    basisMatrixCoeff π hπ e i j g = ⟪π g (e i), e j⟫_ℂ := by
  rw [basisMatrixCoeff_def, ContRepresentation.matrixCoeff_apply]

/-- Conjugation symmetry bridging `⟪π(g) e_i, e_j⟫_ℂ` and `⟪e_j, π(g) e_i⟫_ℂ`. -/
theorem star_basisMatrixCoeff_apply (π : ContRepresentation ℂ G V) (hπ : Continuous π)
    (e : OrthonormalBasis ι ℂ V) (i j : ι) (g : G) :
    star (basisMatrixCoeff π hπ e i j g) = ⟪e j, π g (e i)⟫_ℂ := by
  rw [basisMatrixCoeff_apply, RCLike.star_def, inner_conj_symm]

end MatrixCoeff

variable {G : Type*} {H : Type u} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Peter-Weyl Theorem, Part 1 (Uniform Density)**: the span of irreducible unitary matrix
coefficients is dense in `C(G, ℂ)` under the uniform norm. -/
theorem peterWeyl_part1_dense [IsTopologicalGroup G] [CompactSpace G] :
    Dense (TauCeti.modelSubmodule (TauCeti.IrrepClass.model (𝕜 := ℂ) (G := G)) : Set C(G, ℂ)) := by
  borelize G; exact (TauCeti.isIrrepSkeleton_model ℂ G).dense_modelSubmodule

/-- **Peter-Weyl Theorem, Part 1 (Uniform Approximation & Exhaustion)**. -/
theorem peterWeyl_part1_uniform_approx [IsTopologicalGroup G] [CompactSpace G] :
    (∀ (f : C(G, ℂ)) {ε : ℝ}, 0 < ε →
      ∃ φ ∈ TauCeti.modelSubmodule (TauCeti.IrrepClass.model (𝕜 := ℂ) (G := G)), ‖f - φ‖ < ε) ∧
    (∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      {π : ContRepresentation ℂ G V} (hπ : Continuous π) (_ : π.IsUnitary)
      (_ : π.toRepresentation.IsIrreducible) (v w : V),
      π.matrixCoeff hπ v w ∈
        TauCeti.modelSubmodule (TauCeti.IrrepClass.model (𝕜 := ℂ) (G := G))) := by
  borelize G
  refine ⟨fun f ε hε ↦ ?_, fun hπ hu hirr v w ↦
    (TauCeti.isIrrepSkeleton_model ℂ G).matrixCoeff_mem_of_isIrreducible hπ hu hirr v w⟩
  obtain ⟨φ, hball, hφ⟩ := Metric.dense_iff.mp peterWeyl_part1_dense f ε hε
  exact ⟨φ, hφ, by simpa [Metric.mem_ball, dist_comm, dist_eq_norm] using hball⟩

/-- Predicate stating that `W ≤ H` is a `G`-invariant subspace of class `c : IrrepClass ℂ G`. -/
def IsIrrepSubspaceOfClass (π : ContRepresentation ℂ G H) (c : TauCeti.IrrepClass ℂ G)
    (W : Submodule ℂ H) : Prop :=
  ∃ hW : ∀ g, ∀ w ∈ W, π g w ∈ W,
    Nonempty ((TauCeti.IrrepClass.model c).rep.Equiv (π.subrepresentation W hW))

theorem isIrrepSubspaceOfClass_iff (π : ContRepresentation ℂ G H) (c : TauCeti.IrrepClass ℂ G)
    (W : Submodule ℂ H) : IsIrrepSubspaceOfClass π c W ↔ ∃ hW : ∀ g, ∀ w ∈ W, π g w ∈ W,
      Nonempty ((TauCeti.IrrepClass.model c).rep.Equiv (π.subrepresentation W hW)) := by rfl

/-- Unitary-equivalence characterization of `IsIrrepSubspaceOfClass` when `π.IsUnitary`. -/
theorem isIrrepSubspaceOfClass_iff_unitary {π : ContRepresentation ℂ G H} (hunit : π.IsUnitary)
    (c : TauCeti.IrrepClass ℂ G) (W : Submodule ℂ H) :
    IsIrrepSubspaceOfClass π c W ↔
      ∃ (hW : ∀ g, ∀ w ∈ W, π g w ∈ W)
        (e : EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model c).dim) ≃ₗᵢ[ℂ] W),
        ContinuousLinearEquiv.congr e.toContinuousLinearEquiv
          (TauCeti.IrrepClass.model c).rep = π.subrepresentation W hW := by
  refine ⟨fun ⟨hW, ⟨φ⟩⟩ ↦ ?_, fun ⟨hW, e, he⟩ ↦
    ⟨hW, ⟨he ▸ (TauCeti.IrrepClass.model c).rep.congrEquiv e.toContinuousLinearEquiv⟩⟩⟩
  obtain ⟨e, he⟩ := ContRepresentation.exists_linearIsometryEquiv_congr_eq
    (TauCeti.IrrepClass.model c).isUnitary (hunit.subrepresentation hW)
    (TauCeti.IrrepClass.model c).isIrreducible φ
  exact ⟨hW, e, he⟩

/-- Closed maximal isotypic subspace `M_c` of `π` for class `c : TauCeti.IrrepClass ℂ G`. -/
noncomputable def hilbertIsotypicSubspace (π : ContRepresentation ℂ G H)
    (c : TauCeti.IrrepClass ℂ G) : Submodule ℂ H :=
  (⨆ (W : Submodule ℂ H) (_ : IsIrrepSubspaceOfClass π c W), W).topologicalClosure

theorem hilbertIsotypicSubspace_def (π : ContRepresentation ℂ G H) (c : TauCeti.IrrepClass ℂ G) :
    hilbertIsotypicSubspace π c =
      (⨆ (W : Submodule ℂ H) (_ : IsIrrepSubspaceOfClass π c W), W).topologicalClosure := by rfl

theorem isClosed_hilbertIsotypicSubspace (π : ContRepresentation ℂ G H)
    (c : TauCeti.IrrepClass ℂ G) : IsClosed (hilbertIsotypicSubspace π c : Set H) := by
  rw [hilbertIsotypicSubspace_def]; exact Submodule.isClosed_topologicalClosure _

/-- Complete-space instance on each closed isotypic subspace `hilbertIsotypicSubspace π c`. -/
instance instCompleteSpaceHilbertIsotypicSubspace [CompleteSpace H] (π : ContRepresentation ℂ G H)
    (c : TauCeti.IrrepClass ℂ G) : CompleteSpace (hilbertIsotypicSubspace π c) :=
  (isClosed_hilbertIsotypicSubspace π c).completeSpace_coe

/-- Maximality: every `G`-invariant subspace of class `c` lies in `hilbertIsotypicSubspace π c`. -/
theorem le_hilbertIsotypicSubspace_of_isIrrepSubspaceOfClass {π : ContRepresentation ℂ G H}
    {c : TauCeti.IrrepClass ℂ G} {W : Submodule ℂ H} (hW : IsIrrepSubspaceOfClass π c W) :
    W ≤ hilbertIsotypicSubspace π c := by
  let S : Submodule ℂ H := ⨆ (W' : Submodule ℂ H) (_ : IsIrrepSubspaceOfClass π c W'), W'
  exact (le_iSup₂_of_le W hW le_rfl).trans S.le_topologicalClosure

/-- Each closed isotypic subspace `hilbertIsotypicSubspace π c` is `G`-invariant. -/
theorem hilbertIsotypicSubspace_invariant (π : ContRepresentation ℂ G H)
    (c : TauCeti.IrrepClass ℂ G) (g : G) {v : H} (hv : v ∈ hilbertIsotypicSubspace π c) :
    π g v ∈ hilbertIsotypicSubspace π c := by
  let S : Submodule ℂ H := ⨆ (W : Submodule ℂ H) (_ : IsIrrepSubspaceOfClass π c W), W
  have hS : S ≤ (hilbertIsotypicSubspace π c).comap (π g).toLinearMap :=
    iSup₂_le fun W hWc x hx ↦ by
      obtain ⟨hWinv, hWiso⟩ := hWc
      exact le_hilbertIsotypicSubspace_of_isIrrepSubspaceOfClass ⟨hWinv, hWiso⟩ (hWinv g x hx)
  have hv' : v ∈ closure (S : Set H) := by rw [← S.topologicalClosure_coe]; exact hv
  exact closure_minimal hS ((isClosed_hilbertIsotypicSubspace π c).preimage (π g).continuous) hv'

private theorem ne_bot_of_isIrrepSubspaceOfClass {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ρ : ContRepresentation ℂ G E} {c : TauCeti.IrrepClass ℂ G}
    {U : Submodule ℂ E} (hU : IsIrrepSubspaceOfClass ρ c U) : U ≠ ⊥ := by
  rintro rfl; obtain ⟨_, ⟨φ⟩⟩ := hU
  have h := φ.toContinuousLinearEquiv.toLinearEquiv.finrank_eq
  rw [finrank_euclideanSpace_fin, finrank_bot] at h
  exact (ne_of_gt (TauCeti.IrrepClass.model c).dim_pos) h

private theorem eq_zero_or_isIrrepSubspaceOfClass_range {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ρ : ContRepresentation ℂ G E} {c : TauCeti.IrrepClass ℂ G}
    (T : EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model c).dim) →ₗ[ℂ] E)
    (hT : ∀ g z, T ((TauCeti.IrrepClass.model c).rep g z) = ρ g (T z)) :
    T = 0 ∨ IsIrrepSubspaceOfClass ρ c (LinearMap.range T) := by
  let m := TauCeti.IrrepClass.model c
  let K : Subrepresentation m.rep.toRepresentation :=
    { toSubmodule := LinearMap.ker T
      apply_mem_toSubmodule := fun g z hz ↦ by
        change T (m.rep g z) = 0; rw [hT, LinearMap.mem_ker.mp hz, map_zero] }
  rcases m.isIrreducible.eq_bot_or_eq_top K with hbot | htop
  · refine Or.inr ⟨by rintro g _ ⟨z, rfl⟩; exact ⟨m.rep g z, hT g z⟩, ?_⟩
    have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp
      (by simpa [K] using congrArg Subrepresentation.toSubmodule hbot)
    let e := LinearEquiv.ofInjective T hinj
    have _ : FiniteDimensional ℂ (LinearMap.range T) := Module.Finite.equiv e
    exact ⟨ContRepresentation.Equiv.mk e.toContinuousLinearEquiv fun g ↦
      ContinuousLinearMap.ext fun z ↦ Subtype.ext <| by
        change T (m.rep g z) = (ρ.subrepresentation (LinearMap.range T) _ g (e z) : E)
        exact (hT g z).trans (ContRepresentation.coe_subrepresentation_apply g (e z)).symm⟩
  · refine Or.inl (LinearMap.ext fun z ↦ ?_)
    have hz : z ∈ K.toSubmodule := by rw [htop, Subrepresentation.toSubmodule_top]; trivial
    exact hz

private theorem le_orthogonal_symm {A B : Submodule ℂ H} (h : A ≤ Bᗮ) : B ≤ Aᗮ :=
  fun b hb _ ha ↦ inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp (h ha) b hb)

private theorem orthogonalFamily_hilbertIsotypicSubspace {π : ContRepresentation ℂ G H}
    (hunit : π.IsUnitary) :
    OrthogonalFamily ℂ (fun c : TauCeti.IrrepClass ℂ G ↦ hilbertIsotypicSubspace π c)
      (fun c ↦ (hilbertIsotypicSubspace π c).subtypeₗᵢ) := by
  intro c c' hne
  have hpair : ∀ {W W' : Submodule ℂ H}, IsIrrepSubspaceOfClass π c W →
      IsIrrepSubspaceOfClass π c' W' → W ≤ W'ᗮ := by
    intro W W' ⟨hW, ⟨φ⟩⟩ ⟨hW', ⟨φ'⟩⟩
    have _ : FiniteDimensional ℂ W' := Module.Finite.equiv φ'.toContinuousLinearEquiv.toLinearEquiv
    have _ : CompleteSpace W' := FiniteDimensional.completeSpace ℂ W'
    let P_clm : W →L[ℂ] W' :=
      (W'.starProjection.comp W.subtypeL).codRestrict W' fun _ ↦ W'.starProjection_apply_mem _
    let P_int : ContIntertwiningMap (π.subrepresentation W hW) (π.subrepresentation W' hW') :=
      { toContinuousLinearMap := P_clm
        isIntertwining' := fun g ↦ ContinuousLinearMap.ext fun w ↦ Subtype.ext <| by
          change W'.starProjection ((π.subrepresentation W hW g w : W) : H) =
            ((π.subrepresentation W' hW' g (P_clm w) : W') : H)
          rw [ContRepresentation.coe_subrepresentation_apply,
            ContRepresentation.coe_subrepresentation_apply]
          exact hunit.starProjection_apply_comm hW' g w.1 }
    let Q := (φ'.symm.toContIntertwiningMap.comp P_int).comp φ.toContIntertwiningMap
    have hQ : Q = 0 := ContRepresentation.eq_zero_of_isEmpty_equiv
      (TauCeti.IrrepClass.model c).isIrreducible (TauCeti.IrrepClass.model c').isIrreducible
      ((TauCeti.isIrrepSkeleton_model ℂ G).pairwise_isEmpty_equiv hne) Q
    intro u hu
    have h2 : φ'.symm (P_clm (φ (φ.symm ⟨u, hu⟩))) = 0 := by
      change Q (φ.symm ⟨u, hu⟩) = 0; rw [hQ]; rfl
    rw [φ.apply_symm_apply] at h2
    have hproj : W'.starProjection u = 0 :=
      congrArg Subtype.val (φ'.symm.injective (by simpa using h2))
    simpa [hproj] using W'.sub_starProjection_mem_orthogonal u
  let S : Submodule ℂ H := ⨆ (W : Submodule ℂ H) (_ : IsIrrepSubspaceOfClass π c W), W
  let S' : Submodule ℂ H := ⨆ (W' : Submodule ℂ H) (_ : IsIrrepSubspaceOfClass π c' W'), W'
  have hSS' : S ≤ S'ᗮ := iSup₂_le fun W hW ↦
    le_orthogonal_symm (iSup₂_le fun W' hW' ↦ le_orthogonal_symm (hpair hW hW'))
  have hcl1 : hilbertIsotypicSubspace π c ≤ S'ᗮ := fun x hx ↦
    closure_minimal hSS' (Submodule.isClosed_orthogonal S')
      (by rw [← S.topologicalClosure_coe]; exact hx)
  have hcl2 : hilbertIsotypicSubspace π c' ≤ (hilbertIsotypicSubspace π c)ᗮ := fun x hx ↦
    closure_minimal (le_orthogonal_symm hcl1)
      (Submodule.isClosed_orthogonal (hilbertIsotypicSubspace π c))
      (by rw [← S'.topologicalClosure_coe]; exact hx)
  exact fun u w ↦ (Submodule.mem_orthogonal _ _).mp (hcl2 w.2) u.1 u.2

private theorem orthogonal_iSup_hilbertIsotypicSubspace_eq_bot [IsTopologicalGroup G]
    [CompactSpace G] [CompleteSpace H] {π : ContRepresentation ℂ G H}
    (hcont : ∀ v : H, Continuous fun g ↦ π g v) (hunit : π.IsUnitary) :
    (⨆ c : TauCeti.IrrepClass ℂ G, hilbertIsotypicSubspace π c)ᗮ = ⊥ := by
  borelize G
  let M := (⨆ c : TauCeti.IrrepClass ℂ G, hilbertIsotypicSubspace π c)ᗮ
  have hSup_inv : ∀ g : G, (⨆ c, hilbertIsotypicSubspace π c) ≤
      (⨆ c, hilbertIsotypicSubspace π c).comap (π g).toLinearMap := fun g ↦
    iSup_le fun c _ hc ↦ Submodule.mem_iSup_of_mem c (hilbertIsotypicSubspace_invariant π c g hc)
  have hMinv : ∀ g : G, ∀ x ∈ M, π g x ∈ M := hunit.apply_mem_orthogonal fun g _ hx ↦ hSup_inv g hx
  have _ : CompleteSpace M := (Submodule.isClosed_orthogonal _).completeSpace_coe
  let πM := π.subrepresentation M hMinv
  have hπM_cont : ∀ x : M, Continuous fun g ↦ πM g x :=
    ContRepresentation.continuous_subrepresentation_apply hcont
  rw [Submodule.eq_bot_iff]; intro v hv
  let v₀ : M := ⟨v, hv⟩
  have hint_orb : ∀ (φ : C(G, ℂ)) (x : M),
      Integrable (fun g : G ↦ φ g • πM g x) (TauCeti.haarProb G) := fun φ x ↦
    (φ.continuous.smul (hπM_cont x)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hvanish : ∀ (c : TauCeti.IrrepClass ℂ G)
      (w u : EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model c).dim)),
      (∫ g : G, (TauCeti.IrrepClass.model c).rep.matrixCoeff
        (TauCeti.IrrepClass.model c).continuous_rep w u g • πM g v₀ ∂TauCeti.haarProb G) = 0 := by
    intro c w u
    let m := TauCeti.IrrepClass.model c
    let Tₗ : EuclideanSpace ℂ (Fin m.dim) →ₗ[ℂ] M :=
      { toFun := fun z ↦ ∫ g : G, m.rep.matrixCoeff m.continuous_rep w z g • πM g v₀
          ∂TauCeti.haarProb G
        map_add' := fun _ _ ↦ by
          simp_rw [ContRepresentation.matrixCoeff_add_right, ContinuousMap.add_apply, add_smul]
          exact integral_add (hint_orb _ v₀) (hint_orb _ v₀)
        map_smul' := fun r _ ↦ by
          simp_rw [ContRepresentation.matrixCoeff_smul_right, ContinuousMap.smul_apply,
            smul_eq_mul, mul_smul, RingHom.id_apply]; exact integral_smul r _ }
    have hT_eqv : ∀ h z, (M.subtype.comp Tₗ) (m.rep h z) = π h ((M.subtype.comp Tₗ) z) := by
      intro h z
      suffices hM : Tₗ (m.rep h z) = πM h (Tₗ z) from
        (congrArg Subtype.val hM).trans (ContRepresentation.coe_subrepresentation_apply h (Tₗ z))
      dsimp only [Tₗ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← ContinuousLinearMap.integral_comp_comm (πM h) (hint_orb _ v₀)]
      have hchg : ∀ x : G, πM h (m.rep.matrixCoeff m.continuous_rep w z x • πM x v₀) =
          m.rep.matrixCoeff m.continuous_rep w (m.rep h z) (h * x) • πM (h * x) v₀ := fun x ↦ by
        rw [map_smul, map_mul πM h x, ContRepresentation.matrixCoeff_apply,
          ContRepresentation.matrixCoeff_apply, map_mul m.rep h x]
        exact congrArg (· • (πM h * πM x) v₀) (m.isUnitary.inner_map_map h (m.rep x w) z).symm
      simp_rw [hchg]
      exact (integral_mul_left_eq_self
        (fun y : G ↦ m.rep.matrixCoeff m.continuous_rep w (m.rep h z) y • πM y v₀) h).symm
    rcases eq_zero_or_isIrrepSubspaceOfClass_range (M.subtype.comp Tₗ) hT_eqv with h0 | hWc
    · exact M.injective_subtype (LinearMap.congr_fun h0 u)
    · refine False.elim (ne_bot_of_isIrrepSubspaceOfClass hWc (le_bot_iff.mp ?_))
      rw [← Submodule.inf_orthogonal_eq_bot (⨆ c', hilbertIsotypicSubspace π c')]
      exact le_inf ((le_hilbertIsotypicSubspace_of_isIrrepSubspaceOfClass hWc).trans (le_iSup _ c))
        (by rintro _ ⟨z, rfl⟩; exact (Tₗ z).2)
  let ξ : C(G, ℂ) :=
    ⟨fun g ↦ star ⟪v, π g v⟫_ℂ, continuous_star.comp (continuous_const.inner (hcont v))⟩
  let toLp := ContinuousMap.toLp (E := ℂ) 2 (TauCeti.haarProb G) ℂ
  have hinner_zero : ∀ (c : TauCeti.IrrepClass ℂ G)
      (w u : EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model c).dim)),
      ⟪toLp ξ, toLp ((TauCeti.IrrepClass.model c).rep.matrixCoeff
        (TauCeti.IrrepClass.model c).continuous_rep w u)⟫_ℂ = 0 := by
    intro c w u
    let φ := (TauCeti.IrrepClass.model c).rep.matrixCoeff
      (TauCeti.IrrepClass.model c).continuous_rep w u
    have h0 : M.subtypeL (∫ g : G, φ g • πM g v₀ ∂TauCeti.haarProb G) = 0 := by
      rw [hvanish, map_zero]
    rw [← ContinuousLinearMap.integral_comp_comm M.subtypeL (hint_orb _ v₀)] at h0
    have hsub : (fun g : G ↦ M.subtypeL (φ g • πM g v₀)) = fun g : G ↦ φ g • π g v :=
      funext fun g ↦ by
        rw [map_smul]
        exact congrArg (φ g • ·) (ContRepresentation.coe_subrepresentation_apply g v₀)
    rw [hsub] at h0
    have hintH : Integrable (fun g : G ↦ φ g • π g v) (TauCeti.haarProb G) :=
      (φ.continuous.smul (hcont v)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hcomm := (ContinuousLinearMap.integral_comp_comm (innerSL ℂ v) hintH).trans
      (by rw [h0, innerSL_apply_apply, inner_zero_right])
    rw [ContinuousMap.inner_toLp]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)).trans hcomm
    simp [ξ, φ, ContRepresentation.matrixCoeff_apply, mul_comm]
  have hrepr0 : (TauCeti.stdPeterWeylBasis ℂ G).repr (toLp ξ) = 0 := by
    ext x
    rw [HilbertBasis.repr_apply_apply, TauCeti.coe_stdPeterWeylBasis,
      TauCeti.peterWeylFamily_eq_toLp]
    change ⟪toLp (((Real.sqrt (TauCeti.IrrepClass.model x.1).dim : ℝ) : ℂ) •
      (TauCeti.IrrepClass.model x.1).rep.matrixCoeff
        (TauCeti.IrrepClass.model x.1).continuous_rep
        ((TauCeti.IrrepClass.model x.1).basis x.2.1)
        ((TauCeti.IrrepClass.model x.1).basis x.2.2)), toLp ξ⟫_ℂ = 0
    rw [map_smul, inner_smul_left, inner_eq_zero_symm.mp (hinner_zero x.1 _ _), mul_zero]
  have htoLp0 : toLp ξ = 0 :=
    (TauCeti.stdPeterWeylBasis ℂ G).repr.injective (hrepr0.trans (map_zero _).symm)
  have hξ_ae : (ξ : G → ℂ) =ᵐ[TauCeti.haarProb G] (0 : G → ℂ) :=
    (ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (TauCeti.haarProb G) ξ).symm.trans
      (by rw [htoLp0]; exact Lp.coeFn_zero ℂ 2 (TauCeti.haarProb G))
  have hξ1 : ξ 1 = 0 :=
    congrFun ((ξ.continuous.ae_eq_iff_eq (TauCeti.haarProb G) continuous_zero).mp hξ_ae) 1
  simpa [ξ] using hξ1

/-- **Peter-Weyl Theorem, Part 2a (Hilbert Isotypic Decomposition)**: every strongly continuous
unitary representation `π` of a compact topological group `G` on a complex Hilbert space `H`
decomposes as the Hilbert direct sum of `hilbertIsotypicSubspace π c`. -/
theorem peterWeyl_part2_hilbertSum_isotypic [IsTopologicalGroup G] [CompactSpace G]
    [CompleteSpace H] (π : ContRepresentation ℂ G H) (hcont : ∀ v : H, Continuous fun g ↦ π g v)
    (hunit : π.IsUnitary) :
    IsHilbertSum ℂ (fun c : TauCeti.IrrepClass ℂ G ↦ hilbertIsotypicSubspace π c)
      (fun c ↦ (hilbertIsotypicSubspace π c).subtypeₗᵢ) :=
  IsHilbertSum.mkInternal _ (orthogonalFamily_hilbertIsotypicSubspace hunit)
    (Submodule.topologicalClosure_eq_top_iff.mpr
      (orthogonal_iSup_hilbertIsotypicSubspace_eq_bot hcont hunit)).ge

/-- **Peter-Weyl Theorem, Part 2a (Irreducible Decomposition of Each Isotypic Subspace)**. -/
theorem peterWeyl_part2_isotypic_irreducible_hilbertSum [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hunit : π.IsUnitary) (c : TauCeti.IrrepClass ℂ G) :
    ∃ (κ : Type u) (U : κ → Submodule ℂ (hilbertIsotypicSubspace π c))
      (_ : ∀ k, CompleteSpace (U k)),
      (∀ k, IsIrrepSubspaceOfClass
        (π.subrepresentation (hilbertIsotypicSubspace π c)
          (hilbertIsotypicSubspace_invariant π c)) c (U k)) ∧
      IsHilbertSum ℂ (fun k ↦ U k) (fun k ↦ (U k).subtypeₗᵢ) := by
  classical
  let M_c := hilbertIsotypicSubspace π c
  let π_c := π.subrepresentation M_c (hilbertIsotypicSubspace_invariant π c)
  have hu_c : π_c.IsUnitary := hunit.subrepresentation (hilbertIsotypicSubspace_invariant π c)
  let ℱ : Set (Set (Submodule ℂ M_c)) :=
    {S | (∀ U ∈ S, IsIrrepSubspaceOfClass π_c c U) ∧
      S.Pairwise fun U₁ U₂ ↦ ∀ x ∈ U₁, ∀ y ∈ U₂, ⟪x, y⟫_ℂ = 0}
  obtain ⟨S₀, hS₀, hmax⟩ := zorn_subset ℱ fun C hC hchain ↦
    ⟨⋃₀ C, ⟨fun U ⟨s, hs, hUs⟩ ↦ (hC hs).1 U hUs,
      fun U₁ ⟨s₁, hs₁, hU₁⟩ U₂ ⟨s₂, hs₂, hU₂⟩ hne ↦
        (hchain.total hs₁ hs₂).elim (fun h12 ↦ (hC hs₂).2 (h12 hU₁) hU₂ hne)
          (fun h21 ↦ (hC hs₁).2 hU₁ (h21 hU₂) hne)⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
  have hComplete : ∀ k : S₀, CompleteSpace k.1 := fun ⟨U, hU⟩ ↦ by
    obtain ⟨_, ⟨φ⟩⟩ := hS₀.1 U hU
    have _ : FiniteDimensional ℂ U := Module.Finite.equiv φ.toContinuousLinearEquiv.toLinearEquiv
    exact FiniteDimensional.completeSpace ℂ U
  have horth_fam : OrthogonalFamily ℂ (fun k : S₀ ↦ k.1) (fun k : S₀ ↦ k.1.subtypeₗᵢ) :=
    fun ⟨U₁, hU₁⟩ ⟨U₂, hU₂⟩ hne u₁ u₂ ↦
      hS₀.2 hU₁ hU₂ (fun hEq ↦ hne (Subtype.ext hEq)) u₁.1 u₁.2 u₂.1 u₂.2
  have hbot : (⨆ k : S₀, k.1)ᗮ = ⊥ := by
    let K := (⨆ k : S₀, k.1)ᗮ
    have hSup_inv : ∀ g : G, (⨆ k : S₀, k.1) ≤ (⨆ k : S₀, k.1).comap (π_c g).toLinearMap :=
      fun g ↦ iSup_le fun k x hx ↦ by
        obtain ⟨hkInv, _⟩ := hS₀.1 k.1 k.2
        exact Submodule.mem_iSup_of_mem k (hkInv g x hx)
    have hKinv : ∀ g : G, ∀ x ∈ K, π_c g x ∈ K :=
      hu_c.apply_mem_orthogonal fun g _ hx ↦ hSup_inv g hx
    have _ : CompleteSpace K := (Submodule.isClosed_orthogonal _).completeSpace_coe
    have hW_ortho : ∀ {W : Submodule ℂ H}, IsIrrepSubspaceOfClass π c W →
        W ≤ (K.map M_c.subtype)ᗮ := by
      intro W hW
      have hW_le : W ≤ M_c := le_hilbertIsotypicSubspace_of_isIrrepSubspaceOfClass hW
      obtain ⟨hWinv, ⟨φ⟩⟩ := hW
      let T : EuclideanSpace ℂ (Fin (TauCeti.IrrepClass.model c).dim) →ₗ[ℂ] M_c :=
        K.starProjection.toLinearMap.comp
          ((Submodule.inclusion hW_le).comp φ.toContinuousLinearEquiv.toLinearEquiv.toLinearMap)
      have hT_eqv : ∀ g z, T ((TauCeti.IrrepClass.model c).rep g z) = π_c g (T z) := fun g z ↦ by
        have hφ := congrArg Subtype.val (DFunLike.congr_fun (φ.isIntertwining g) z)
        simp only [ContinuousLinearMap.comp_apply] at hφ
        rw [ContRepresentation.coe_subrepresentation_apply] at hφ
        have hφ' : (φ ((TauCeti.IrrepClass.model c).rep g z)).1 = π g (φ z).1 := hφ
        have hπc : (π_c g ⟨(φ z).1, hW_le (φ z).2⟩ : H) = π g (φ z).1 :=
          ContRepresentation.coe_subrepresentation_apply (π := π) (W := M_c)
            (hW := hilbertIsotypicSubspace_invariant π c) g ⟨(φ z).1, hW_le (φ z).2⟩
        have hinc : (⟨(φ ((TauCeti.IrrepClass.model c).rep g z)).1,
            hW_le (φ ((TauCeti.IrrepClass.model c).rep g z)).2⟩ : M_c) =
            π_c g ⟨(φ z).1, hW_le (φ z).2⟩ :=
          Subtype.ext (hφ'.trans hπc.symm)
        have hTl : T ((TauCeti.IrrepClass.model c).rep g z) =
            K.starProjection ⟨(φ ((TauCeti.IrrepClass.model c).rep g z)).1,
              hW_le (φ ((TauCeti.IrrepClass.model c).rep g z)).2⟩ := rfl
        have hTr : T z = K.starProjection ⟨(φ z).1, hW_le (φ z).2⟩ := rfl
        rw [hTl, hTr, hinc]
        exact hu_c.starProjection_apply_comm hKinv g _
      rcases eq_zero_or_isIrrepSubspaceOfClass_range T hT_eqv with h0 | hU_cls
      · intro w hw
        have h0w := LinearMap.congr_fun h0 (φ.symm ⟨w, hw⟩)
        have hφsymm : φ.toContinuousLinearEquiv (φ.symm ⟨w, hw⟩) = ⟨w, hw⟩ :=
          φ.apply_symm_apply ⟨w, hw⟩
        have hPK0 : K.starProjection (⟨w, hW_le hw⟩ : M_c) = 0 := by
          simpa [T, hφsymm, Submodule.inclusion_apply] using h0w
        have hK_ortho : (⟨w, hW_le hw⟩ : M_c) ∈ Kᗮ := by
          simpa [hPK0] using K.sub_starProjection_mem_orthogonal ⟨w, hW_le hw⟩
        rw [Submodule.mem_orthogonal]; rintro _ ⟨x, hxK, rfl⟩
        exact (Submodule.mem_orthogonal _ _).mp hK_ortho x hxK
      · exfalso
        let U_new := LinearMap.range T
        have hU_le_K : U_new ≤ K := by rintro _ ⟨z, rfl⟩; exact K.starProjection_apply_mem _
        have hU_not_mem : U_new ∉ S₀ := fun hmem ↦ ne_bot_of_isIrrepSubspaceOfClass hU_cls
          (le_bot_iff.mp (by
            rw [← Submodule.inf_orthogonal_eq_bot (⨆ k : S₀, k.1)]
            exact le_inf (le_iSup_of_le ⟨U_new, hmem⟩ le_rfl) hU_le_K))
        have hinsert : insert U_new S₀ ∈ ℱ := by
          refine ⟨fun V hV ↦ hV.elim (fun h ↦ h ▸ hU_cls) (hS₀.1 V), ?_⟩
          intro U₁ hU₁ U₂ hU₂ hne
          rcases hU₁ with rfl | h1 <;> rcases hU₂ with rfl | h2
          · exact absurd rfl hne
          · exact fun x hx y hy ↦ inner_eq_zero_symm.mp
              ((Submodule.mem_orthogonal _ _).mp (hU_le_K hx) y
                (Submodule.mem_iSup_of_mem (⟨U₂, h2⟩ : S₀) hy))
          · exact fun y hy x hx ↦
              (Submodule.mem_orthogonal _ _).mp (hU_le_K hx) y
                (Submodule.mem_iSup_of_mem (⟨U₁, h1⟩ : S₀) hy)
          · exact hS₀.2 h1 h2 hne
        exact hU_not_mem (hmax hinsert (Set.subset_insert U_new S₀) (Set.mem_insert U_new S₀))
    let S : Submodule ℂ H := ⨆ (W : Submodule ℂ H) (_ : IsIrrepSubspaceOfClass π c W), W
    have hS_le : (S : Set H) ⊆ ((K.map M_c.subtype)ᗮ : Set H) :=
      SetLike.coe_subset_coe.mpr (iSup₂_le fun W hW ↦ hW_ortho hW)
    have hMc_le : M_c ≤ (K.map M_c.subtype)ᗮ := fun y hy ↦ by
      have hy' : y ∈ closure (S : Set H) := by rw [← S.topologicalClosure_coe]; exact hy
      exact closure_minimal hS_le (Submodule.isClosed_orthogonal _) hy'
    rw [Submodule.eq_bot_iff]; intro x hx
    exact Subtype.ext (inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal _ _).mp (hMc_le x.2) x.1 ⟨x, hx, rfl⟩))
  exact ⟨S₀, fun k ↦ k.1, hComplete, fun k ↦ hS₀.1 k.1 k.2,
    IsHilbertSum.mkInternal _ horth_fam (Submodule.topologicalClosure_eq_top_iff.mpr hbot).ge⟩

/-- **Peter-Weyl Theorem, Part 2b (Finite-Dimensional Multiplicity Specialization)**. -/
theorem peterWeyl_part2_isotypic_finiteDimensional [CompleteSpace H]
    (π : ContRepresentation ℂ G H) (hunit : π.IsUnitary) (c : TauCeti.IrrepClass ℂ G)
    [FiniteDimensional ℂ (hilbertIsotypicSubspace π c)] :
    ∃ (n : ℕ) (U : Fin n → Submodule ℂ (hilbertIsotypicSubspace π c)),
      n = Module.finrank ℂ (hilbertIsotypicSubspace π c) / (TauCeti.IrrepClass.model c).dim ∧
      (∀ a, IsIrrepSubspaceOfClass
        (π.subrepresentation (hilbertIsotypicSubspace π c)
          (hilbertIsotypicSubspace_invariant π c)) c (U a)) ∧
      OrthogonalFamily ℂ (fun a ↦ U a) (fun a ↦ (U a).subtypeₗᵢ) ∧
      DirectSum.IsInternal U := by
  classical
  obtain ⟨κ, U₀, _, hcls₀, hsum₀⟩ := peterWeyl_part2_isotypic_irreducible_hilbertSum π hunit c
  have hne_zero : ∀ k : κ, ∃ u : U₀ k, u ≠ 0 := fun k ↦ by
    have _ : Nontrivial (U₀ k) :=
      Submodule.nontrivial_iff_ne_bot.mpr (ne_bot_of_isIrrepSubspaceOfClass (hcls₀ k))
    exact exists_ne 0
  choose u hu_ne using hne_zero
  have hlin : LinearIndependent ℂ (fun k ↦ (u k : hilbertIsotypicSubspace π c)) := by
    rw [linearIndependent_iff']; intro s c_fn hsum k₀ hk₀
    have h0 : ⟪(u k₀ : hilbertIsotypicSubspace π c),
        ∑ k ∈ s, c_fn k • (u k : hilbertIsotypicSubspace π c)⟫_ℂ = 0 := by
      rw [hsum, inner_zero_right]
    rw [inner_sum, Finset.sum_eq_single k₀
      (fun k _ hk ↦ by
        have horth0 : ⟪(u k₀ : hilbertIsotypicSubspace π c),
            (u k : hilbertIsotypicSubspace π c)⟫_ℂ = 0 :=
          hsum₀.OrthogonalFamily (Ne.symm hk) (u k₀) (u k)
        rw [inner_smul_right, horth0, mul_zero])
      (fun h ↦ False.elim (h hk₀)), inner_smul_right] at h0
    exact (mul_eq_zero.mp h0).resolve_right
      (inner_self_ne_zero.mpr fun h ↦ hu_ne k₀ (Subtype.ext h))
  have _ : Finite κ := hlin.finite_of_isNoetherian
  have _ : Fintype κ := Fintype.ofFinite κ
  let n := Nat.card κ
  let σ : Fin n ≃ κ := (Finite.equivFin κ).symm
  let U : Fin n → Submodule ℂ (hilbertIsotypicSubspace π c) := fun a ↦ U₀ (σ a)
  have horth : OrthogonalFamily ℂ (fun a ↦ U a) (fun a ↦ (U a).subtypeₗᵢ) :=
    fun a b hab x y ↦ hsum₀.OrthogonalFamily (σ.injective.ne hab) x y
  have hsup_top : ⨆ a : Fin n, U a = ⊤ := by
    rw [eq_top_iff]; intro x _
    obtain ⟨w, rfl⟩ := hsum₀.surjective_isometry x
    rw [← (hsum₀.OrthogonalFamily.hasSum_linearIsometry w).tsum_eq, tsum_fintype]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.mem_iSup_of_mem (σ.symm k) (by simp [U])
  have hinternal : DirectSum.IsInternal U :=
    horth.isInternal_iff.mpr (by rw [hsup_top, Submodule.top_orthogonal_eq_bot])
  have hdim_each : ∀ a : Fin n, Module.finrank ℂ (U a) = (TauCeti.IrrepClass.model c).dim := by
    intro a; obtain ⟨_, ⟨φ⟩⟩ := hcls₀ (σ a)
    simpa [finrank_euclideanSpace_fin] using φ.toContinuousLinearEquiv.toLinearEquiv.finrank_eq.symm
  have hdim_tot : Module.finrank ℂ (hilbertIsotypicSubspace π c) =
      n * (TauCeti.IrrepClass.model c).dim := by
    rw [TauCeti.finrank_eq_sum_finrank_of_isInternal hinternal]; simp [hdim_each]
  exact ⟨n, U, by rw [hdim_tot, Nat.mul_div_cancel _ (TauCeti.IrrepClass.model c).dim_pos],
    fun a ↦ hcls₀ (σ a), horth, hinternal⟩

end PeterWeyl

end Papers.arxiv_2501_01136
