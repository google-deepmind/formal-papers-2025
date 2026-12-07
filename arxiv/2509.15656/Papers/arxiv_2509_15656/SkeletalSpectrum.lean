module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
C S Preenu, R S Indu, and Sijo George,
"On the structure and skeletals of principal ideal graphs of inverse semigroups",
arXiv:2509.15656v1, https://arxiv.org/abs/2509.15656v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.BridgeSpectrum
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import Papers.arxiv_2509_15656.Skeletal

/-!
# Spectral Properties of Skeletal Fibers (Adjacency, Laplacian, and Signless Laplacian)

Formalizes the spectral theorem for skeletal fibers (Theorem 4.8, lines 202–219) of
`main.tex` (C S Preenu, R S Indu, and Sijo George, "On the
structure and skeletals of principal ideal graphs of inverse semigroups", arXiv:2509.15656),
including the counterexample to the literal $s \pm 1$ Laplacian/signless-Laplacian statement on
Example 4.2 ($K_4 \to K_2$) and the full repaired theorem using the common fiber degree
$d = \deg_G(x_0)$ with both geometric and algebraic multiplicity lower bounds $k - 1$.

## Main declarations

- **Fiber zero-sum subspace**: `Papers.arxiv_2509_15656.fiberZeroSumSubmodule`,
  `Papers.arxiv_2509_15656.finrank_fiberZeroSumSubmodule`.
- **Adjacency, Laplacian, and signless Laplacian fiber spectra**:
  `Papers.arxiv_2509_15656.IsSkeletalMap.adjMatrix_mulVec_fiberZeroSum`,
  `Papers.arxiv_2509_15656.IsSkeletalMap.le_finrank_eigenspace_adjMatrix`,
  `Papers.arxiv_2509_15656.IsSkeletalMap.le_count_roots_charpoly_adjMatrix`,
  `Papers.arxiv_2509_15656.IsSkeletalMap.hasEigenvalue_adjMatrix`,
  `Papers.arxiv_2509_15656.IsSkeletalMap.lapMatrix_mulVec_fiberZeroSum`,
  `Papers.arxiv_2509_15656.IsSkeletalMap.le_finrank_eigenspace_lapMatrix`,
  `Papers.arxiv_2509_15656.IsSkeletalMap.le_count_roots_charpoly_lapMatrix`,
  `Papers.arxiv_2509_15656.IsSkeletalMap.hasEigenvalue_lapMatrix`,
  `Papers.arxiv_2509_15656.IsSkeletalMap.signlessLapMatrix_mulVec_fiberZeroSum`,
  `Papers.arxiv_2509_15656.IsSkeletalMap.le_finrank_eigenspace_signlessLapMatrix`,
  `Papers.arxiv_2509_15656.IsSkeletalMap.le_count_roots_charpoly_signlessLapMatrix`,
  `Papers.arxiv_2509_15656.IsSkeletalMap.hasEigenvalue_signlessLapMatrix`,
  `Papers.arxiv_2509_15656.skeletalMap_fiber_eigenvalues_and_multiplicities`.
- **Degree-eigenvalue discrepancy counterexample & Example 4.2 witness**:
  `Papers.arxiv_2509_15656.card_fiber_exampleSkeletalMap_zero`,
  `Papers.arxiv_2509_15656.degree_top_fin_two_zero`,
  `Papers.arxiv_2509_15656.not_hasEigenvalue_lapMatrix_top_fin_four_two`,
  `Papers.arxiv_2509_15656.not_hasEigenvalue_signlessLapMatrix_top_fin_four_zero`,
  `Papers.arxiv_2509_15656.exists_properSkeletal_counterexample_degree_eigenvalues`,
  `Papers.arxiv_2509_15656.exampleSkeletalMap_fiber_eigenvalues_witness`.

## Source correspondence

- `main.tex` (`arXiv:2509.15656`), Section 4:
  - Theorem 4.8 (lines 205–219, repaired statement and counterexample to $s \pm 1$):
    `fiberZeroSumSubmodule`, `finrank_fiberZeroSumSubmodule`,
    `IsSkeletalMap.hasEigenvalue_adjMatrix`, `IsSkeletalMap.le_count_roots_charpoly_adjMatrix`,
    `IsSkeletalMap.hasEigenvalue_lapMatrix`, `IsSkeletalMap.le_count_roots_charpoly_lapMatrix`,
    `IsSkeletalMap.hasEigenvalue_signlessLapMatrix`,
    `IsSkeletalMap.le_count_roots_charpoly_signlessLapMatrix`,
    `skeletalMap_fiber_eigenvalues_and_multiplicities`,
    `exists_properSkeletal_counterexample_degree_eigenvalues`,
    `exampleSkeletalMap_fiber_eigenvalues_witness`.
-/

public section

namespace Papers.arxiv_2509_15656

open SimpleGraph
open scoped Matrix

/-! ### 1. Fiber Zero-Sum Subspace -/

section SubmoduleDef

variable {V W : Type*} [Fintype V]

/-- The real subspace of functions `f : V → ℝ` supported on the fiber `φ ⁻¹' {v}` whose values sum
to zero over `V`. -/
def fiberZeroSumSubmodule (φ : V → W) (v : W) : Submodule ℝ (V → ℝ) where
  carrier := {f : V → ℝ | (∀ x, φ x ≠ v → f x = 0) ∧ ∑ x : V, f x = 0}
  zero_mem' := ⟨fun _ _ ↦ rfl, by simp⟩
  add_mem' ha hb := ⟨fun x hx ↦ by simp [ha.1 x hx, hb.1 x hx],
    by simp only [Pi.add_apply, Finset.sum_add_distrib, ha.2, hb.2, add_zero]⟩
  smul_mem' r a ha := ⟨fun x hx ↦ by simp [ha.1 x hx],
    by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha.2, mul_zero]⟩

/-- Definitional expansion of `fiberZeroSumSubmodule`. -/
lemma fiberZeroSumSubmodule_def (φ : V → W) (v : W) :
    (fiberZeroSumSubmodule φ v : Set (V → ℝ)) =
      {f : V → ℝ | (∀ x, φ x ≠ v → f x = 0) ∧ ∑ x : V, f x = 0} := by rfl

/-- Membership characterization for `fiberZeroSumSubmodule`. -/
@[simp, grind =]
theorem mem_fiberZeroSumSubmodule (φ : V → W) (v : W) (f : V → ℝ) :
    f ∈ fiberZeroSumSubmodule φ v ↔ (∀ x, φ x ≠ v → f x = 0) ∧ ∑ x : V, f x = 0 := by
  rw [← SetLike.mem_coe, fiberZeroSumSubmodule_def, Set.mem_ofPred_eq]

private lemma sum_fiber_eq_sum_univ [DecidableEq W] {φ : V → W} {v : W} {f : V → ℝ}
    (hf : f ∈ fiberZeroSumSubmodule φ v) :
    ∑ x ∈ (Finset.univ.filter fun x ↦ φ x = v), f x = 0 := by
  have hsum : ∑ x ∈ (Finset.univ.filter fun x ↦ φ x = v), f x = ∑ x : V, f x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs with hx
    · rfl
    · exact ((mem_fiberZeroSumSubmodule φ v f).mp hf).1 x hx |>.symm
  exact hsum.trans ((mem_fiberZeroSumSubmodule φ v f).mp hf).2

private def fiberZeroSumLinearEquiv [DecidableEq V] [DecidableEq W] (φ : V → W) (v : W)
    (x₀ : V) (hx₀ : φ x₀ = v) :
    ((Finset.univ.filter fun x ↦ φ x = v).erase x₀ → ℝ) ≃ₗ[ℝ] fiberZeroSumSubmodule φ v :=
  let S : Finset V := Finset.univ.filter fun x ↦ φ x = v
  let S' : Finset V := S.erase x₀
  { toFun := fun g ↦
      ⟨fun x ↦ if h : x ∈ S' then g ⟨x, h⟩ else if x = x₀ then -∑ y : S', g y else 0, by
        rw [mem_fiberZeroSumSubmodule]
        refine ⟨fun x hx ↦ ?_, ?_⟩
        · have hxS : x ∉ S := by simp [S, hx]
          have hxS' : x ∉ S' := fun h ↦ hxS (Finset.erase_subset _ _ h)
          have hxx₀ : x ≠ x₀ := fun h ↦ hx (h ▸ hx₀)
          simp [hxS', hxx₀]
        · have hx₀S : x₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩
          have hx₀S' : x₀ ∉ S' := Finset.notMem_erase x₀ S
          have hsplit : ∑ x : V, (if h : x ∈ S' then g ⟨x, h⟩
              else if x = x₀ then -∑ y : S', g y else 0) =
              ∑ x ∈ S, (if h : x ∈ S' then g ⟨x, h⟩
                else if x = x₀ then -∑ y : S', g y else 0) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ S) fun x _ hxS ↦ ?_
            have hxS' : x ∉ S' := fun h ↦ hxS (Finset.erase_subset _ _ h)
            have hxx₀ : x ≠ x₀ := fun h ↦ hxS (h ▸ hx₀S)
            simp [hxS', hxx₀]
          rw [hsplit, ← Finset.insert_erase hx₀S, Finset.sum_insert hx₀S']
          simp only [hx₀S', ↓reduceDIte, ↓reduceIte]
          have hS'sum : ∑ x ∈ S', (if h : x ∈ S' then g ⟨x, h⟩
              else if x = x₀ then -∑ y : S', g y else 0) = ∑ y : S', g y := by
            rw [← Finset.sum_coe_sort S']
            exact Finset.sum_congr rfl fun y _ ↦ by simp
          rw [hS'sum, neg_add_cancel]⟩
    invFun := fun f y ↦ f.1 y.1
    map_add' := fun g₁ g₂ ↦ Subtype.ext (funext fun x ↦ by
      by_cases hx : x ∈ S'
      · simp [hx]
      · by_cases hx₀' : x = x₀
        · rw [hx₀']
          have hx₀S' : x₀ ∉ S' := Finset.notMem_erase x₀ S
          simp [hx₀S', Finset.sum_add_distrib]
          ring
        · simp [hx, hx₀'])
    map_smul' := fun r g ↦ Subtype.ext (funext fun x ↦ by
      by_cases hx : x ∈ S'
      · simp [hx]
      · by_cases hx₀' : x = x₀
        · rw [hx₀']
          have hx₀S' : x₀ ∉ S' := Finset.notMem_erase x₀ S
          simp [hx₀S', Finset.mul_sum]
        · simp [hx, hx₀'])
    left_inv := fun g ↦ funext fun y ↦ by simp
    right_inv := fun f ↦ Subtype.ext (funext fun x ↦ by
      by_cases hx : x ∈ S'
      · simp [hx]
      · by_cases hx₀' : x = x₀
        · rw [hx₀']
          have hx₀S : x₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, hx₀⟩
          have hx₀S' : x₀ ∉ S' := Finset.notMem_erase x₀ S
          simp only [hx₀S', ↓reduceDIte, ↓reduceIte]
          have htot := sum_fiber_eq_sum_univ f.2
          change ∑ y ∈ S, f.1 y = 0 at htot
          rw [← Finset.insert_erase hx₀S, Finset.sum_insert hx₀S'] at htot
          have hS' : ∑ y : S', f.1 y.1 = ∑ y ∈ S', f.1 y := Finset.sum_coe_sort S' f.1
          change -∑ y : S', f.1 y.1 = f.1 x₀
          rw [hS']
          change f.1 x₀ + ∑ y ∈ S', f.1 y = 0 at htot
          linarith
        · have hxS : x ∉ S := fun h ↦ hx (Finset.mem_erase.mpr ⟨hx₀', h⟩)
          have hφx : φ x ≠ v := by simpa [S] using hxS
          simp [hx, hx₀', ((mem_fiberZeroSumSubmodule φ v f.1).mp f.2).1 x hφx]) }

/-- The dimension of `fiberZeroSumSubmodule φ v` equals `k - 1`, where `k` is the cardinality of
the fiber `φ ⁻¹' {v}`. -/
theorem finrank_fiberZeroSumSubmodule [DecidableEq W] (φ : V → W) (v : W) :
    Module.finrank ℝ (fiberZeroSumSubmodule φ v) =
      (Finset.univ.filter fun x ↦ φ x = v).card - 1 := by
  classical
  let S : Finset V := Finset.univ.filter fun x ↦ φ x = v
  rcases S.eq_empty_or_nonempty with hS | ⟨x₀, hx₀⟩
  · have hbot : fiberZeroSumSubmodule φ v = ⊥ := by
      rw [eq_bot_iff]
      intro f hf
      rw [Submodule.mem_bot]
      ext x
      have hxS : x ∉ S := by rw [hS]; exact Finset.notMem_empty x
      have hφx : φ x ≠ v := by simpa [S] using hxS
      exact ((mem_fiberZeroSumSubmodule φ v f).mp hf).1 x hφx
    rw [hbot, finrank_bot, show (Finset.univ.filter fun x ↦ φ x = v) = S from rfl, hS,
      Finset.card_empty]
  · have hx₀_eq : φ x₀ = v := (Finset.mem_filter.mp hx₀).2
    have heq := (fiberZeroSumLinearEquiv φ v x₀ hx₀_eq).finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_erase_of_mem hx₀] at heq
    exact heq.symm

end SubmoduleDef

/-! ### 2. Hermitian Spectral Multiplicity Bridge -/

section HermitianSpectralBridge

private noncomputable def eigenspaceToLinEquivEuclidean {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (μ : ℝ) :
    Module.End.eigenspace A.toLin' μ ≃ₗ[ℝ]
      Module.End.eigenspace (Matrix.toEuclideanLin A) μ where
  toFun u := ⟨WithLp.toLp 2 u.1, by
    rw [Module.End.mem_eigenspace_iff]
    have hu : A *ᵥ u.1 = μ • u.1 := by simpa using Module.End.mem_eigenspace_iff.mp u.2
    exact WithLp.ofLp_injective 2 (by simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hu)⟩
  invFun w := ⟨w.1.ofLp, by
    rw [Module.End.mem_eigenspace_iff]
    have hw := congrArg WithLp.ofLp (Module.End.mem_eigenspace_iff.mp w.2)
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hw⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

private lemma finrank_eigenspace_toLin'_eq_count_roots_charpoly {V : Type*} [Fintype V]
    [DecidableEq V] {A : Matrix V V ℝ} (hA : A.IsHermitian) (μ : ℝ) :
    Module.finrank ℝ (Module.End.eigenspace A.toLin' μ) = A.charpoly.roots.count μ := by
  have hcard := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).card_filter_eigenvalues_eq
    (finrank_euclideanSpace (𝕜 := ℝ) (ι := V)) μ
  rw [(eigenspaceToLinEquivEuclidean A μ).finrank_eq, ← hcard]
  have hroots : A.charpoly.roots = Multiset.map hA.eigenvalues₀ Finset.univ.val := by
    simpa using hA.roots_charpoly_eq_eigenvalues₀
  rw [hroots, Multiset.count_map, Matrix.IsHermitian.eigenvalues₀]
  simpa [Finset.card_def, Finset.filter_val] using
    congrArg Multiset.card (Multiset.filter_congr (fun _ _ ↦ eq_comm))

private lemma eigenspace_adjMatrix_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) :
    G.eigenspace θ = Module.End.eigenspace (G.adjMatrix ℝ).toLin' θ := by
  ext f
  rw [mem_eigenspace_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]

private lemma le_finrank_eigenspace_toLin'_of_fiberZeroSum {V W : Type*} [Fintype V]
    [DecidableEq V] [DecidableEq W] {φ : V → W} {v : W} {A : Matrix V V ℝ} {μ : ℝ}
    (hle : fiberZeroSumSubmodule φ v ≤ Module.End.eigenspace A.toLin' μ) :
    (Finset.univ.filter fun x ↦ φ x = v).card - 1 ≤
      Module.finrank ℝ (Module.End.eigenspace A.toLin' μ) := by
  rw [← finrank_fiberZeroSumSubmodule φ v]
  exact Submodule.finrank_mono hle

private lemma hasEigenvalue_toLin'_of_fiberZeroSum {V W : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq W] {φ : V → W} {v : W} {A : Matrix V V ℝ} {μ : ℝ}
    (hle : fiberZeroSumSubmodule φ v ≤ Module.End.eigenspace A.toLin' μ)
    (hk : 2 ≤ (Finset.univ.filter fun x ↦ φ x = v).card) :
    Module.End.HasEigenvalue A.toLin' μ := by
  rw [Module.End.hasEigenvalue_iff, ← Submodule.nontrivial_iff_ne_bot,
    ← Module.finrank_pos_iff (R := ℝ)]
  have hle' := le_finrank_eigenspace_toLin'_of_fiberZeroSum hle
  omega

end HermitianSpectralBridge

/-! ### 3. Fiber Spectral Theorems for $A(G)$, $L(G)$, and $Q(G)$ -/

section SpectralTheorems

variable {V W : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {H : SimpleGraph W} {φ : V → W}

/-- Every vector in `fiberZeroSumSubmodule φ v` is a `-1`-eigenvector of `G.adjMatrix ℝ` whenever
`φ` is a skeletal map. -/
theorem IsSkeletalMap.adjMatrix_mulVec_fiberZeroSum (hφ : IsSkeletalMap G H φ) {v : W}
    {f : V → ℝ} (hf : f ∈ fiberZeroSumSubmodule φ v) :
    G.adjMatrix ℝ *ᵥ f = (-1 : ℝ) • f := by
  classical
  have hf' := (mem_fiberZeroSumSubmodule φ v f).mp hf
  ext y
  rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul]
  let S : Finset V := Finset.univ.filter fun x ↦ φ x = v
  have hS_sum : ∑ u ∈ S, f u = 0 := sum_fiber_eq_sum_univ hf
  have hsum_nb : ∑ u ∈ G.neighborFinset y, f u = ∑ u : V, if G.Adj y u then f u else 0 := by
    rw [← Finset.sum_filter (p := G.Adj y)]
    congr 1
    ext u
    simp
  rw [hsum_nb]
  by_cases hy : φ y = v
  · have hyS : y ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩
    have hN : (∑ u : V, if G.Adj y u then f u else 0) = ∑ u ∈ S.erase y, f u := by
      have hsub := Finset.sum_subset (Finset.subset_univ (S.erase y))
        (f := fun u ↦ if G.Adj y u then f u else 0) (fun u _ hu ↦ by
          by_cases huy : u = y
          · subst huy; simp
          · have hφu : φ u ≠ v := fun h ↦ hu (Finset.mem_erase.mpr ⟨huy,
              Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩⟩)
            simp [hf'.1 u hφu])
      rw [← hsub]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hne : u ≠ y := (Finset.mem_erase.mp hu).1
      have huS : φ u = v := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
      simp [hφ.adj_of_eq hne.symm (hy.trans huS.symm)]
    have hsplit : f y + ∑ u ∈ S.erase y, f u = 0 := by
      rwa [← Finset.sum_insert (Finset.notMem_erase y S), Finset.insert_erase hyS]
    linarith
  · rw [hf'.1 y hy, neg_zero]
    obtain ⟨x₀, hx₀⟩ := hφ.surjective v
    have h_adj_iff (u : V) (hu : φ u = v) : G.Adj y u ↔ G.Adj y x₀ := by
      have hyu : y ≠ u := fun h ↦ hy (h ▸ hu)
      have hyx₀ : y ≠ x₀ := fun h ↦ hy (h ▸ hx₀)
      rw [hφ.adj_iff hyu, hφ.adj_iff hyx₀, hu, hx₀]
    by_cases hadj₀ : G.Adj y x₀
    · have hN : (∑ u : V, if G.Adj y u then f u else 0) = ∑ u ∈ S, f u := by
        have hsub := Finset.sum_subset (Finset.subset_univ S)
          (f := fun u ↦ if G.Adj y u then f u else 0) (fun u _ hu ↦ by
            have hφu : φ u ≠ v := fun h ↦ hu (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩)
            simp [hf'.1 u hφu])
        rw [← hsub]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have huS : φ u = v := (Finset.mem_filter.mp hu).2
        simp [(h_adj_iff u huS).mpr hadj₀]
      exact hN.trans hS_sum
    · refine Finset.sum_eq_zero fun u _ ↦ ?_
      split_ifs with hzu
      · by_cases hu : φ u = v
        · exact absurd ((h_adj_iff u hu).mp hzu) hadj₀
        · exact hf'.1 u hu
      · rfl

section DecidableEqSpectral

variable [DecidableEq V]

/-- Along any skeletal map, `fiberZeroSumSubmodule φ v` is contained in the `-1` adjacency
eigenspace `G.eigenspace (-1)`. -/
theorem IsSkeletalMap.fiberZeroSumSubmodule_le_eigenspace (hφ : IsSkeletalMap G H φ) (v : W) :
    fiberZeroSumSubmodule φ v ≤ G.eigenspace (-1) :=
  fun _ hf ↦ (G.mem_eigenspace_iff (-1) _).mpr (hφ.adjMatrix_mulVec_fiberZeroSum hf)

/-- Geometric multiplicity lower bound: `|φ ⁻¹' {v}| - 1 ≤ Module.finrank ℝ (G.eigenspace (-1))`.
-/
theorem IsSkeletalMap.le_finrank_eigenspace_adjMatrix [DecidableEq W]
    (hφ : IsSkeletalMap G H φ) (v : W) :
    (Finset.univ.filter fun x ↦ φ x = v).card - 1 ≤ Module.finrank ℝ (G.eigenspace (-1)) := by
  rw [← finrank_fiberZeroSumSubmodule φ v]
  exact Submodule.finrank_mono (hφ.fiberZeroSumSubmodule_le_eigenspace v)

/-- Spectral multiplicity lower bound for `G.eigenvalueMultiplicity (-1)`. -/
theorem IsSkeletalMap.le_eigenvalueMultiplicity_adjMatrix [DecidableEq W]
    (hφ : IsSkeletalMap G H φ) (v : W) :
    (Finset.univ.filter fun x ↦ φ x = v).card - 1 ≤ G.eigenvalueMultiplicity (-1) := by
  rw [← G.finrank_eigenspace_eq_eigenvalueMultiplicity (-1)]
  exact hφ.le_finrank_eigenspace_adjMatrix v

/-- Algebraic multiplicity lower bound in `(G.adjMatrix ℝ).charpoly.roots` at `-1`. -/
theorem IsSkeletalMap.le_count_roots_charpoly_adjMatrix [DecidableEq W]
    (hφ : IsSkeletalMap G H φ) (v : W) :
    (Finset.univ.filter fun x ↦ φ x = v).card - 1 ≤
      ((G.adjMatrix ℝ).charpoly).roots.count (-1) := by
  rw [← spectrumMultiset_def, count_spectrumMultiset_eq_eigenvalueMultiplicity]
  exact hφ.le_eigenvalueMultiplicity_adjMatrix v

/-- Any skeletal fiber of size at least `2` forces `-1` to be an eigenvalue of
`(G.adjMatrix ℝ).toLin'`. -/
theorem IsSkeletalMap.hasEigenvalue_adjMatrix [DecidableEq W] (hφ : IsSkeletalMap G H φ)
    (v : W) (hk : 2 ≤ (Finset.univ.filter fun x ↦ φ x = v).card) :
    Module.End.HasEigenvalue (G.adjMatrix ℝ).toLin' (-1) := by
  refine hasEigenvalue_toLin'_of_fiberZeroSum ?_ hk
  rw [← eigenspace_adjMatrix_eq]
  exact hφ.fiberZeroSumSubmodule_le_eigenspace v

/-- Every vector in `fiberZeroSumSubmodule φ v` is an eigenvector of `G.lapMatrix ℝ` with
eigenvalue `(G.degree x₀ : ℝ) + 1`, where `φ x₀ = v`. -/
theorem IsSkeletalMap.lapMatrix_mulVec_fiberZeroSum (hφ : IsSkeletalMap G H φ) {v : W} {x₀ : V}
    (hx₀ : φ x₀ = v) {f : V → ℝ} (hf : f ∈ fiberZeroSumSubmodule φ v) :
    G.lapMatrix ℝ *ᵥ f = ((G.degree x₀ : ℝ) + 1) • f := by
  have hadj := hφ.adjMatrix_mulVec_fiberZeroSum hf
  have hf' := (mem_fiberZeroSumSubmodule φ v f).mp hf
  ext y
  have hrow := congrFun hadj y
  rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul] at hrow
  rw [lapMatrix_mulVec_apply, hrow, Pi.smul_apply, smul_eq_mul]
  by_cases hy : φ y = v
  · rw [hφ.degree_eq_on_fiber (hy.trans hx₀.symm)]
    ring
  · rw [hf'.1 y hy]
    ring

/-- Along any skeletal map, `fiberZeroSumSubmodule φ v` is contained in the Laplacian eigenspace
for `(G.degree x₀ : ℝ) + 1`. -/
theorem IsSkeletalMap.fiberZeroSumSubmodule_le_eigenspace_lapMatrix (hφ : IsSkeletalMap G H φ)
    {v : W} {x₀ : V} (hx₀ : φ x₀ = v) :
    fiberZeroSumSubmodule φ v ≤
      Module.End.eigenspace (G.lapMatrix ℝ).toLin' ((G.degree x₀ : ℝ) + 1) :=
  fun _ hf ↦ Module.End.mem_eigenspace_iff.mpr
    (by simpa [Matrix.toLin'_apply] using hφ.lapMatrix_mulVec_fiberZeroSum hx₀ hf)

/-- Geometric multiplicity lower bound for the Laplacian eigenspace at `(G.degree x₀ : ℝ) + 1`. -/
theorem IsSkeletalMap.le_finrank_eigenspace_lapMatrix [DecidableEq W]
    (hφ : IsSkeletalMap G H φ) {v : W} {x₀ : V} (hx₀ : φ x₀ = v) :
    (Finset.univ.filter fun x ↦ φ x = v).card - 1 ≤
      Module.finrank ℝ (Module.End.eigenspace (G.lapMatrix ℝ).toLin' ((G.degree x₀ : ℝ) + 1)) :=
  le_finrank_eigenspace_toLin'_of_fiberZeroSum
    (hφ.fiberZeroSumSubmodule_le_eigenspace_lapMatrix hx₀)

/-- Algebraic multiplicity lower bound in `(G.lapMatrix ℝ).charpoly.roots` at
`(G.degree x₀ : ℝ) + 1`. -/
theorem IsSkeletalMap.le_count_roots_charpoly_lapMatrix [DecidableEq W]
    (hφ : IsSkeletalMap G H φ) {v : W} {x₀ : V} (hx₀ : φ x₀ = v) :
    (Finset.univ.filter fun x ↦ φ x = v).card - 1 ≤
      ((G.lapMatrix ℝ).charpoly).roots.count ((G.degree x₀ : ℝ) + 1) := by
  rw [← finrank_eigenspace_toLin'_eq_count_roots_charpoly (G.isHermitian_lapMatrix ℝ)]
  exact hφ.le_finrank_eigenspace_lapMatrix hx₀

/-- Any skeletal fiber of size at least `2` forces `(G.degree x₀ : ℝ) + 1` to be an eigenvalue of
`(G.lapMatrix ℝ).toLin'`. -/
theorem IsSkeletalMap.hasEigenvalue_lapMatrix [DecidableEq W] (hφ : IsSkeletalMap G H φ)
    {v : W} {x₀ : V} (hx₀ : φ x₀ = v) (hk : 2 ≤ (Finset.univ.filter fun x ↦ φ x = v).card) :
    Module.End.HasEigenvalue (G.lapMatrix ℝ).toLin' ((G.degree x₀ : ℝ) + 1) :=
  hasEigenvalue_toLin'_of_fiberZeroSum (hφ.fiberZeroSumSubmodule_le_eigenspace_lapMatrix hx₀) hk

/-- Every vector in `fiberZeroSumSubmodule φ v` is an eigenvector of `G.signlessLapMatrix ℝ` with
eigenvalue `(G.degree x₀ : ℝ) - 1`, where `φ x₀ = v`. -/
theorem IsSkeletalMap.signlessLapMatrix_mulVec_fiberZeroSum (hφ : IsSkeletalMap G H φ) {v : W}
    {x₀ : V} (hx₀ : φ x₀ = v) {f : V → ℝ} (hf : f ∈ fiberZeroSumSubmodule φ v) :
    G.signlessLapMatrix ℝ *ᵥ f = ((G.degree x₀ : ℝ) - 1) • f := by
  have hadj := hφ.adjMatrix_mulVec_fiberZeroSum hf
  have hf' := (mem_fiberZeroSumSubmodule φ v f).mp hf
  ext y
  have hrow := congrFun hadj y
  rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul] at hrow
  rw [signlessLapMatrix_mulVec_apply, hrow, Pi.smul_apply, smul_eq_mul]
  by_cases hy : φ y = v
  · rw [hφ.degree_eq_on_fiber (hy.trans hx₀.symm)]
    ring
  · rw [hf'.1 y hy]
    ring

/-- Along any skeletal map, `fiberZeroSumSubmodule φ v` is contained in the signless Laplacian
eigenspace for `(G.degree x₀ : ℝ) - 1`. -/
theorem IsSkeletalMap.fiberZeroSumSubmodule_le_eigenspace_signlessLapMatrix
    (hφ : IsSkeletalMap G H φ) {v : W} {x₀ : V} (hx₀ : φ x₀ = v) :
    fiberZeroSumSubmodule φ v ≤
      Module.End.eigenspace (G.signlessLapMatrix ℝ).toLin' ((G.degree x₀ : ℝ) - 1) :=
  fun _ hf ↦ Module.End.mem_eigenspace_iff.mpr
    (by simpa [Matrix.toLin'_apply] using hφ.signlessLapMatrix_mulVec_fiberZeroSum hx₀ hf)

/-- Geometric multiplicity lower bound for the signless Laplacian eigenspace at
`(G.degree x₀ : ℝ) - 1`. -/
theorem IsSkeletalMap.le_finrank_eigenspace_signlessLapMatrix [DecidableEq W]
    (hφ : IsSkeletalMap G H φ) {v : W} {x₀ : V} (hx₀ : φ x₀ = v) :
    (Finset.univ.filter fun x ↦ φ x = v).card - 1 ≤
      Module.finrank ℝ
        (Module.End.eigenspace (G.signlessLapMatrix ℝ).toLin' ((G.degree x₀ : ℝ) - 1)) :=
  le_finrank_eigenspace_toLin'_of_fiberZeroSum
    (hφ.fiberZeroSumSubmodule_le_eigenspace_signlessLapMatrix hx₀)

/-- Algebraic multiplicity lower bound in `(G.signlessLapMatrix ℝ).charpoly.roots` at
`(G.degree x₀ : ℝ) - 1`. -/
theorem IsSkeletalMap.le_count_roots_charpoly_signlessLapMatrix [DecidableEq W]
    (hφ : IsSkeletalMap G H φ) {v : W} {x₀ : V} (hx₀ : φ x₀ = v) :
    (Finset.univ.filter fun x ↦ φ x = v).card - 1 ≤
      ((G.signlessLapMatrix ℝ).charpoly).roots.count ((G.degree x₀ : ℝ) - 1) := by
  rw [← finrank_eigenspace_toLin'_eq_count_roots_charpoly (G.isHermitian_signlessLapMatrix ℝ)]
  exact hφ.le_finrank_eigenspace_signlessLapMatrix hx₀

/-- Any skeletal fiber of size at least `2` forces `(G.degree x₀ : ℝ) - 1` to be an eigenvalue of
`(G.signlessLapMatrix ℝ).toLin'`. -/
theorem IsSkeletalMap.hasEigenvalue_signlessLapMatrix [DecidableEq W] (hφ : IsSkeletalMap G H φ)
    {v : W} {x₀ : V} (hx₀ : φ x₀ = v) (hk : 2 ≤ (Finset.univ.filter fun x ↦ φ x = v).card) :
    Module.End.HasEigenvalue (G.signlessLapMatrix ℝ).toLin' ((G.degree x₀ : ℝ) - 1) :=
  hasEigenvalue_toLin'_of_fiberZeroSum
    (hφ.fiberZeroSumSubmodule_le_eigenspace_signlessLapMatrix hx₀) hk

/-- Fiber spectral theorem for any skeletal map `φ : V → W` from `G` to `H` on a finite graph:
if `v : W` has fiber cardinality `k = |φ ⁻¹' {v}| ≥ 2` and `φ x₀ = v`, then:
1. `-1` is an eigenvalue of `G.adjMatrix ℝ` with algebraic multiplicity at least `k - 1`;
2. `(G.degree x₀ : ℝ) + 1` is an eigenvalue of `G.lapMatrix ℝ` with algebraic multiplicity at
   least `k - 1`;
3. `(G.degree x₀ : ℝ) - 1` is an eigenvalue of `G.signlessLapMatrix ℝ` with algebraic
   multiplicity at least `k - 1`. -/
theorem skeletalMap_fiber_eigenvalues_and_multiplicities [DecidableEq W]
    (hφ : IsSkeletalMap G H φ) {v : W} {x₀ : V} (hx₀ : φ x₀ = v)
    (hk : 2 ≤ (Finset.univ.filter fun x ↦ φ x = v).card) :
    let k := (Finset.univ.filter fun x ↦ φ x = v).card
    (Module.End.HasEigenvalue (G.adjMatrix ℝ).toLin' (-1) ∧
      k - 1 ≤ ((G.adjMatrix ℝ).charpoly).roots.count (-1)) ∧
    (Module.End.HasEigenvalue (G.lapMatrix ℝ).toLin' ((G.degree x₀ : ℝ) + 1) ∧
      k - 1 ≤ ((G.lapMatrix ℝ).charpoly).roots.count ((G.degree x₀ : ℝ) + 1)) ∧
    (Module.End.HasEigenvalue (G.signlessLapMatrix ℝ).toLin' ((G.degree x₀ : ℝ) - 1) ∧
      k - 1 ≤ ((G.signlessLapMatrix ℝ).charpoly).roots.count ((G.degree x₀ : ℝ) - 1)) :=
  ⟨⟨hφ.hasEigenvalue_adjMatrix v hk, hφ.le_count_roots_charpoly_adjMatrix v⟩,
   ⟨hφ.hasEigenvalue_lapMatrix hx₀ hk, hφ.le_count_roots_charpoly_lapMatrix hx₀⟩,
   ⟨hφ.hasEigenvalue_signlessLapMatrix hx₀ hk,
     hφ.le_count_roots_charpoly_signlessLapMatrix hx₀⟩⟩

end DecidableEqSpectral

end SpectralTheorems

/-! ### 4. Counterexample to $s \pm 1$ and Concrete Witness on $K_4 \to K_2$ -/

section CounterexampleAndWitness

/-- The fiber of `0 : Fin 2` under `exampleSkeletalMap` has cardinality `3`. -/
theorem card_fiber_exampleSkeletalMap_zero :
    (Finset.univ.filter fun x ↦ exampleSkeletalMap x = 0).card = 3 := by
  simp only [exampleSkeletalMap_apply]
  decide

/-- The degree of vertex `0` in `K₂` is `1`. -/
theorem degree_top_fin_two_zero : (⊤ : SimpleGraph (Fin 2)).degree 0 = 1 := by
  decide

private lemma sum_neighborFinset_top_fin_four (f : Fin 4 → ℝ) (i : Fin 4) :
    ∑ j ∈ (⊤ : SimpleGraph (Fin 4)).neighborFinset i, f j = (∑ j : Fin 4, f j) - f i := by
  have hnb : (⊤ : SimpleGraph (Fin 4)).neighborFinset i = Finset.univ.erase i := by
    ext j
    simp [ne_comm]
  rw [hnb, Finset.sum_erase_eq_sub (Finset.mem_univ i)]

private lemma degree_top_fin_four (i : Fin 4) : (⊤ : SimpleGraph (Fin 4)).degree i = 3 := by
  rw [← card_neighborFinset_eq_degree]
  have hnb : (⊤ : SimpleGraph (Fin 4)).neighborFinset i = Finset.univ.erase i := by
    ext j
    simp [ne_comm]
  rw [hnb, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]

/-- `(1 : ℝ) + 1 = 2` is not an eigenvalue of the Laplacian matrix `L(K₄)`. -/
theorem not_hasEigenvalue_lapMatrix_top_fin_four_two :
    ¬ Module.End.HasEigenvalue ((⊤ : SimpleGraph (Fin 4)).lapMatrix ℝ).toLin' ((1 : ℝ) + 1) := by
  intro heig
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at heig
  obtain ⟨f, hfmem, hfne⟩ := heig
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hfmem
  have hcoord : ∀ i : Fin 4, 2 * f i = ∑ j : Fin 4, f j := fun i ↦ by
    have hrow := congrFun hfmem i
    rw [lapMatrix_mulVec_apply, degree_top_fin_four i, sum_neighborFinset_top_fin_four f i,
      Pi.smul_apply, smul_eq_mul] at hrow
    norm_num at hrow
    linarith
  have hsum : ∑ i : Fin 4, (2 * f i) = ∑ _ : Fin 4, ∑ j : Fin 4, f j :=
    Finset.sum_congr rfl fun i _ ↦ hcoord i
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
  have hS : ∑ j : Fin 4, f j = 0 := by linarith
  apply hfne
  refine funext fun i ↦ ?_
  have hi := hcoord i
  rw [hS] at hi
  change f i = 0
  linarith

/-- `(1 : ℝ) - 1 = 0` is not an eigenvalue of the signless Laplacian matrix `Q(K₄)`. -/
theorem not_hasEigenvalue_signlessLapMatrix_top_fin_four_zero :
    ¬ Module.End.HasEigenvalue
      ((⊤ : SimpleGraph (Fin 4)).signlessLapMatrix ℝ).toLin' ((1 : ℝ) - 1) := by
  intro heig
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff] at heig
  obtain ⟨f, hfmem, hfne⟩ := heig
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hfmem
  have hcoord : ∀ i : Fin 4, 2 * f i + ∑ j : Fin 4, f j = 0 := fun i ↦ by
    have hrow := congrFun hfmem i
    rw [signlessLapMatrix_mulVec_apply, degree_top_fin_four i,
      sum_neighborFinset_top_fin_four f i, Pi.smul_apply, smul_eq_mul] at hrow
    norm_num at hrow
    linarith
  have hsum : ∑ i : Fin 4, (2 * f i + ∑ j : Fin 4, f j) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hcoord i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] at hsum
  have hS : ∑ j : Fin 4, f j = 0 := by linarith
  apply hfne
  refine funext fun i ↦ ?_
  have hi := hcoord i
  rw [hS] at hi
  change f i = 0
  linarith

/-- Counterexample showing that `s + 1` (for `L`) and `s - 1` (for `Q`) with `s = H.degree v`
need not be eigenvalues when `|φ ⁻¹' {v}| ≥ 2`: on `exampleSkeletalMap : K₄ → K₂`, fiber `0`
has size `3 ≥ 2` and `deg_{K₂}(0) = 1`, yet neither `1 + 1 = 2` nor `1 - 1 = 0` is an eigenvalue
of `L(K₄)` or `Q(K₄)`. -/
theorem exists_properSkeletal_counterexample_degree_eigenvalues :
    ∃ (V W : Type) (_ : Fintype V) (_ : Fintype W) (_ : DecidableEq V) (_ : DecidableEq W)
      (G : SimpleGraph V) (H : SimpleGraph W) (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj)
      (φ : V → W) (v : W),
      let k := (Finset.univ.filter fun x ↦ φ x = v).card
      let s := H.degree v
      IsProperSkeletalMap G H φ ∧ 2 ≤ k ∧
        ¬ Module.End.HasEigenvalue (G.lapMatrix ℝ).toLin' ((s : ℝ) + 1) ∧
        ¬ Module.End.HasEigenvalue (G.signlessLapMatrix ℝ).toLin' ((s : ℝ) - 1) := by
  refine ⟨Fin 4, Fin 2, inferInstance, inferInstance, inferInstance, inferInstance,
    ⊤, ⊤, inferInstance, inferInstance, exampleSkeletalMap, 0, ?_⟩
  dsimp only
  rw [card_fiber_exampleSkeletalMap_zero, degree_top_fin_two_zero]
  push_cast
  exact ⟨exampleSkeletalMap_isProperSkeletalMap, by decide,
    not_hasEigenvalue_lapMatrix_top_fin_four_two,
    not_hasEigenvalue_signlessLapMatrix_top_fin_four_zero⟩

/-- Concrete fiber-spectrum witness for `exampleSkeletalMap : K₄ → K₂` at fiber `0`
(cardinality `3`, `deg_{K₄}(0) = 3`): `-1` for `A(K₄)`, `4` for `L(K₄)`, and `2` for `Q(K₄)` are
eigenvalues, each with algebraic multiplicity at least `2`. -/
theorem exampleSkeletalMap_fiber_eigenvalues_witness :
    (Module.End.HasEigenvalue ((⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ).toLin' (-1) ∧
      2 ≤ (((⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ).charpoly).roots.count (-1)) ∧
    (Module.End.HasEigenvalue ((⊤ : SimpleGraph (Fin 4)).lapMatrix ℝ).toLin' 4 ∧
      2 ≤ (((⊤ : SimpleGraph (Fin 4)).lapMatrix ℝ).charpoly).roots.count 4) ∧
    (Module.End.HasEigenvalue ((⊤ : SimpleGraph (Fin 4)).signlessLapMatrix ℝ).toLin' 2 ∧
      2 ≤ (((⊤ : SimpleGraph (Fin 4)).signlessLapMatrix ℝ).charpoly).roots.count 2) := by
  have h := skeletalMap_fiber_eigenvalues_and_multiplicities
    exampleSkeletalMap_isSkeletalMap (v := (0 : Fin 2)) (x₀ := (0 : Fin 4))
    (by simp) (by rw [card_fiber_exampleSkeletalMap_zero]; decide)
  dsimp only at h
  have hcard : (Finset.univ.filter fun x ↦ exampleSkeletalMap x = 0).card - 1 = 2 := by
    rw [card_fiber_exampleSkeletalMap_zero]
  have hdeg4 : ((⊤ : SimpleGraph (Fin 4)).degree 0 : ℝ) + 1 = 4 := by
    rw [degree_top_fin_four 0]
    norm_num
  have hdeg2 : ((⊤ : SimpleGraph (Fin 4)).degree 0 : ℝ) - 1 = 2 := by
    rw [degree_top_fin_four 0]
    norm_num
  rwa [hcard, hdeg4, hdeg2] at h

end CounterexampleAndWitness

end Papers.arxiv_2509_15656
