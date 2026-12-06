module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Sorci, "Analyzing and improving a
   classical Betti number estimation algorithm", arXiv:2509.16171v1,
   https://arxiv.org/abs/2509.16171. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.MarkovChain.Basic
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Data.Fintype.Powerset
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Core Definitions for Classical Betti Number Estimation (`arXiv:2509.16171v1`)

Core mathematical definitions from Sections 2–3 of Julien Sorci,
*Analyzing and improving a classical Betti number estimation algorithm* (`arXiv:2509.16171v1`):

- `IsEpsEtaEstimate`: `(\epsilon, \eta)`-estimate of a real target (`main.tex:121-127`).
- `cliqueComplex`: clique complex of a finite simple graph (`main.tex:110`).
- `KSimplex`, `kSimplices`, `upDegree`, `maxUpDegree`, `HasComplexDim`: `k`-simplices `S_k`,
  up-degree `d_{\mathrm{up}}(\sigma)`, and complex dimension (`main.tex:110-112`).
- `faceSign`, `boundaryMatrix`, `boundaryMapC`, `laplacianMatrix`, `combLaplacianC`,
  `bettiNumber`, `normalizedBettiNumber`: boundary maps `\partial_k`, combinatorial Laplacian
  `\mathcal{L}_k` / `\Delta_k`, and Betti numbers `\beta_k` (`main.tex:112-132`).
- `simplexGraph`, `simplexDeg`, `minSimplexDeg`, `maxSimplexDeg`: the `k`-simplex graph `G(S_k)`
  (`main.tex:224-226`).
- `matrixH`, `colOneNormH`, `transitionMatrix`, `simplexMarkovChain`, `entrySign`, `pathWeight`,
  `pathPMF`, `pathMeasure`, `pathEstimator`: the shifted Laplacian `H = I - \frac{1}{n}\Delta_k`,
  Markov chain `P`, path distribution `p`, and Monte Carlo estimator `f_k` (`main.tex:147-169`).
-/

public section

namespace Papers.arxiv_2509_16171

open MeasureTheory ProbabilityTheory Finset

/-- A real random variable `X` on `(Ω, μ)` is an `(ε, η)`-estimate of `m` if
`Pr[|X - m| > ε] < η` (`main.tex:121-127`). -/
@[nolint defsWithUnderscore]
def IsEpsEtaEstimate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (m ε η : ℝ) : Prop :=
  μ.real {ω | ε < |X ω - m|} < η

/-- Characterization of `IsEpsEtaEstimate`. -/
theorem isEpsEtaEstimate_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (m ε η : ℝ) :
    IsEpsEtaEstimate μ X m ε η ↔ μ.real {ω | ε < |X ω - m|} < η :=
  Iff.rfl

/-- The clique complex of a simple graph `G`: its faces are the nonempty finite cliques of `G`
(`main.tex:110`). -/
@[nolint defsWithUnderscore]
def cliqueComplex {V : Type*} (G : SimpleGraph V) : AbstractSimplicialComplex V where
  faces := {s : Finset V | s.Nonempty ∧ G.IsClique (s : Set V)}
  isRelLowerSet_faces := fun _ hs ↦
    ⟨hs.1, fun _ hts ht ↦ ⟨ht, hs.2.subset (Finset.coe_subset.mpr hts)⟩⟩
  singleton_mem := fun v ↦ ⟨Finset.singleton_nonempty v, by simp⟩

/-- Membership characterization for `cliqueComplex`. -/
@[simp]
theorem mem_cliqueComplex_iff {V : Type*} (G : SimpleGraph V) (s : Finset V) :
    s ∈ cliqueComplex G ↔ s.Nonempty ∧ G.IsClique (s : Set V) :=
  Iff.rfl

/-- Membership characterization for the underlying `PreAbstractSimplicialComplex` of
`cliqueComplex G`. -/
@[simp]
theorem mem_cliqueComplex_toPre_iff {V : Type*} (G : SimpleGraph V) (s : Finset V) :
    s ∈ (cliqueComplex G).toPreAbstractSimplicialComplex ↔
      s.Nonempty ∧ G.IsClique (s : Set V) :=
  Iff.rfl

/-- A `k`-simplex of an abstract simplicial complex `Γ` on `Fin n`: a face of `Γ` of cardinality
`k + 1` (`main.tex:110-112`). -/
@[ext]
structure KSimplex {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) (k : ℕ) where
  /-- The underlying vertex finset of the simplex. -/
  val : Finset (Fin n)
  /-- Membership of `val` as a face of `Γ`. -/
  mem_faces : val ∈ Γ
  /-- Cardinality condition `|val| = k + 1`. -/
  card_eq : val.card = k + 1

attribute [nolint defsWithUnderscore] KSimplex.val

namespace KSimplex

variable {n k : ℕ} {Γ : PreAbstractSimplicialComplex (Fin n)}

/-- Every `KSimplex` is nonempty. -/
theorem nonempty (σ : KSimplex Γ k) : σ.val.Nonempty :=
  Finset.card_pos.mp (by rw [σ.card_eq]; omega)

/-- Decidable equality on `KSimplex`, inherited from `Finset (Fin n)`. -/
@[nolint defsWithUnderscore]
instance instDecidableEq : DecidableEq (KSimplex Γ k) :=
  fun σ τ ↦ decidable_of_iff (σ.val = τ.val) ⟨KSimplex.ext, congrArg KSimplex.val⟩

/-- Discrete measurable space on `KSimplex`. -/
@[nolint defsWithUnderscore]
instance instMeasurableSpace : MeasurableSpace (KSimplex Γ k) := ⊤

/-- Every singleton in `KSimplex` is measurable. -/
instance instMeasurableSingletonClass : MeasurableSingletonClass (KSimplex Γ k) :=
  ⟨fun _ ↦ trivial⟩

/-- The finite set `S_k` of all `k`-simplices of `Γ` (`main.tex:112`). -/
@[nolint defsWithUnderscore]
noncomputable def finset (Γ : PreAbstractSimplicialComplex (Fin n)) (k : ℕ) :
    Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun σ : Finset (Fin n) ↦ σ ∈ Γ ∧ σ.card = k + 1

/-- Membership in `KSimplex.finset Γ k`. -/
@[simp]
theorem mem_finset {σ : Finset (Fin n)} :
    σ ∈ KSimplex.finset Γ k ↔ σ ∈ Γ ∧ σ.card = k + 1 := by
  classical
  simp [KSimplex.finset]

/-- Equivalence between `KSimplex Γ k` and the subtype `↥(KSimplex.finset Γ k)`. -/
@[nolint defsWithUnderscore]
noncomputable def equivFinset (Γ : PreAbstractSimplicialComplex (Fin n)) (k : ℕ) :
    KSimplex Γ k ≃ {σ : Finset (Fin n) // σ ∈ KSimplex.finset Γ k} where
  toFun σ := ⟨σ.val, mem_finset.mpr ⟨σ.mem_faces, σ.card_eq⟩⟩
  invFun σ := ⟨σ.1, (mem_finset.mp σ.2).1, (mem_finset.mp σ.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `KSimplex Γ k` is a finite type. -/
@[nolint defsWithUnderscore]
noncomputable instance instFintype : Fintype (KSimplex Γ k) :=
  Fintype.ofEquiv _ (equivFinset Γ k).symm

/-- The cardinality of `KSimplex Γ k` equals `(KSimplex.finset Γ k).card`. -/
@[simp]
theorem card_eq_finset_card :
    Fintype.card (KSimplex Γ k) = (KSimplex.finset Γ k).card := by
  rw [Fintype.card_congr (equivFinset Γ k), Fintype.card_coe]

/-- For a clique complex of `G`, `KSimplex.finset` coincides with `G.cliqueFinset (k + 1)`. -/
theorem finset_cliqueComplex (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    KSimplex.finset (cliqueComplex G).toPreAbstractSimplicialComplex k =
      G.cliqueFinset (k + 1) := by
  ext σ
  simp only [mem_finset, mem_cliqueComplex_toPre_iff, SimpleGraph.mem_cliqueFinset_iff,
    SimpleGraph.isNClique_iff]
  constructor
  · rintro ⟨⟨_, hcl⟩, hcard⟩
    exact ⟨hcl, hcard⟩
  · rintro ⟨hcl, hcard⟩
    exact ⟨⟨Finset.card_pos.mp (by omega), hcl⟩, hcard⟩

/-- Cardinality of `KSimplex` for a clique complex equals `(G.cliqueFinset (k + 1)).card`. -/
theorem card_cliqueComplex (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ) :
    Fintype.card (KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k) =
      (G.cliqueFinset (k + 1)).card := by
  rw [card_eq_finset_card, finset_cliqueComplex]

/-- `KSimplex Γ k` is nonempty iff `KSimplex.finset Γ k` is nonempty. -/
theorem nonempty_iff_finset_nonempty :
    Nonempty (KSimplex Γ k) ↔ (KSimplex.finset Γ k).Nonempty := by
  constructor
  · rintro ⟨σ⟩
    exact ⟨σ.val, mem_finset.mpr ⟨σ.mem_faces, σ.card_eq⟩⟩
  · rintro ⟨σ, hσ⟩
    rw [mem_finset] at hσ
    exact ⟨⟨σ, hσ.1, hσ.2⟩⟩

end KSimplex

/-- The finite set `S_k` of `k`-simplices of `Γ` (`main.tex:112`). -/
@[nolint defsWithUnderscore]
noncomputable abbrev kSimplices {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) (k : ℕ) :
    Finset (Finset (Fin n)) :=
  KSimplex.finset Γ k

/-- The up-degree `d_{\mathrm{up}}(\sigma)` of a simplex `σ`: the number of faces of `Γ` of size
`|σ| + 1` containing `σ` (`main.tex:112`). -/
@[nolint defsWithUnderscore]
noncomputable def upDegree {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (σ : Finset (Fin n)) : ℕ := by
  classical
  exact (Finset.univ.filter fun τ : Finset (Fin n) ↦
    τ ∈ Γ ∧ τ.card = σ.card + 1 ∧ σ ⊆ τ).card

/-- `upDegree Γ σ` equals the number of vertices `v ∉ σ` such that `insert v σ ∈ Γ`. -/
theorem upDegree_eq_card_insert {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (σ : Finset (Fin n)) :
    upDegree Γ σ =
      by
        classical
        exact (Finset.univ.filter fun v : Fin n ↦ v ∉ σ ∧ insert v σ ∈ Γ).card := by
  classical
  unfold upDegree
  refine Finset.card_bij
    (fun τ hτ ↦ (τ \ σ).min' <| by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      have hcard : (τ \ σ).card = 1 := by
        rw [Finset.card_sdiff_of_subset hτ.2.2, hτ.2.1]
        omega
      exact Finset.card_pos.mp (by omega))
    ?_ ?_ ?_
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
    have hcard : (τ \ σ).card = 1 := by
      rw [Finset.card_sdiff_of_subset hτ.2.2, hτ.2.1]
      omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcard
    have hmin : (τ \ σ).min' (Finset.card_pos.mp (by omega)) = v := by
      simp [hv]
    rw [hmin]
    have hvmem : v ∈ τ \ σ := by rw [hv]; simp
    have hvt : v ∈ τ := (Finset.mem_sdiff.mp hvmem).1
    have hvs : v ∉ σ := (Finset.mem_sdiff.mp hvmem).2
    have hins : insert v σ = τ := by
      ext x
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | hx)
        · exact hvt
        · exact hτ.2.2 hx
      · intro hx
        by_cases hxs : x ∈ σ
        · exact Or.inr hxs
        · left
          have : x ∈ τ \ σ := Finset.mem_sdiff.mpr ⟨hx, hxs⟩
          rw [hv, Finset.mem_singleton] at this
          exact this
    rw [hins]
    exact ⟨hvs, hτ.1⟩
  · intro τ₁ hτ₁ τ₂ hτ₂ hmin
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ₁ hτ₂
    have h1 : (τ₁ \ σ).card = 1 := by rw [Finset.card_sdiff_of_subset hτ₁.2.2, hτ₁.2.1]; omega
    have h2 : (τ₂ \ σ).card = 1 := by rw [Finset.card_sdiff_of_subset hτ₂.2.2, hτ₂.2.1]; omega
    obtain ⟨v₁, hv₁⟩ := Finset.card_eq_one.mp h1
    obtain ⟨v₂, hv₂⟩ := Finset.card_eq_one.mp h2
    have hveq : v₁ = v₂ := by simpa [hv₁, hv₂] using hmin
    subst hveq
    have hEq : τ₁ \ σ = τ₂ \ σ := by rw [hv₁, hv₂]
    calc
      τ₁ = (τ₁ \ σ) ∪ σ := (Finset.sdiff_union_of_subset hτ₁.2.2).symm
      _ = (τ₂ \ σ) ∪ σ := by rw [hEq]
      _ = τ₂ := Finset.sdiff_union_of_subset hτ₂.2.2
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    refine ⟨insert v σ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hv.2, Finset.card_insert_of_notMem hv.1, Finset.subset_insert v σ⟩
    · have hsdiff : insert v σ \ σ = {v} := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | hx, hnx⟩
          · rfl
          · exact absurd hx hnx
        · rintro rfl
          exact ⟨Or.inl rfl, hv.1⟩
      simp [hsdiff]

/-- `upDegree Γ σ.val` equals the number of `(k + 1)`-simplices containing `σ.val`. -/
theorem upDegree_eq_card_simplices {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (σ : KSimplex Γ k) :
    upDegree Γ σ.val =
      (Finset.univ.filter fun ω : KSimplex Γ (k + 1) ↦ σ.val ⊆ ω.val).card := by
  classical
  unfold upDegree
  refine (Finset.card_bij (fun ω _ ↦ ω.val) ?_ ?_ ?_).symm
  · intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact ⟨ω.mem_faces, by rw [ω.card_eq, σ.card_eq], hω⟩
  · intro ω₁ _ ω₂ _ h
    exact KSimplex.ext h
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    refine ⟨⟨τ, hτ.1, by rw [hτ.2.1, σ.card_eq]⟩, by simp [hτ.2.2], rfl⟩

/-- For every `k`-simplex `σ`, `upDegree Γ σ + (k + 1) ≤ n`. -/
theorem upDegree_add_succ_le {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (σ : KSimplex Γ k) :
    upDegree Γ σ.val + (k + 1) ≤ n := by
  classical
  rw [upDegree_eq_card_insert]
  have hsub :
      (Finset.univ.filter fun v : Fin n ↦ v ∉ σ.val ∧ insert v σ.val ∈ Γ) ⊆ σ.valᶜ := by
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hv ⊢
    exact hv.1
  have hle : (Finset.univ.filter fun v : Fin n ↦ v ∉ σ.val ∧ insert v σ.val ∈ Γ).card ≤
      σ.valᶜ.card := Finset.card_le_card hsub
  have hcompl : σ.valᶜ.card + σ.val.card = n := by
    simp [Fintype.card_fin]
  rw [σ.card_eq] at hcompl
  omega

/-- The maximum up-degree `d_{\mathrm{up}}` over all `k`-simplices of `Γ` (`main.tex:276`). -/
@[nolint defsWithUnderscore]
noncomputable def maxUpDegree {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) (k : ℕ) : ℕ :=
  (kSimplices Γ k).sup (upDegree Γ)

/-- Every `k`-simplex has up-degree at most `maxUpDegree Γ k`. -/
theorem upDegree_le_maxUpDegree {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (σ : KSimplex Γ k) :
    upDegree Γ σ.val ≤ maxUpDegree Γ k :=
  Finset.le_sup (f := upDegree Γ) (KSimplex.mem_finset.mpr ⟨σ.mem_faces, σ.card_eq⟩)

/-- `maxUpDegree Γ k + (k + 1) ≤ n` whenever `KSimplex Γ k` is nonempty. -/
theorem maxUpDegree_add_succ_le {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    [Nonempty (KSimplex Γ k)] :
    maxUpDegree Γ k + (k + 1) ≤ n := by
  unfold maxUpDegree
  have hle : (kSimplices Γ k).sup (upDegree Γ) ≤ n - (k + 1) := by
    refine Finset.sup_le fun σ hσ ↦ ?_
    rw [KSimplex.mem_finset] at hσ
    have h1 := upDegree_add_succ_le Γ ⟨σ, hσ.1, hσ.2⟩
    dsimp only at h1
    omega
  obtain ⟨σ₀⟩ := ‹Nonempty (KSimplex Γ k)›
  have hkn : k + 1 ≤ n := by
    have := σ₀.val.card_le_univ
    rw [σ₀.card_eq, Fintype.card_fin] at this
    exact this
  omega

/-- A simplicial complex `Γ` has dimension `k` if it contains at least one `k`-simplex and no
face of cardinality greater than `k + 1` (`main.tex:372`). -/
@[nolint defsWithUnderscore]
def HasComplexDim {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) (k : ℕ) : Prop :=
  (kSimplices Γ k).Nonempty ∧ ∀ σ ∈ Γ, σ.card ≤ k + 1

/-- Characterization of `HasComplexDim Γ k`. -/
theorem hasComplexDim_iff {n k : ℕ} {Γ : PreAbstractSimplicialComplex (Fin n)} :
    HasComplexDim Γ k ↔ (kSimplices Γ k).Nonempty ∧ ∀ σ ∈ Γ, σ.card ≤ k + 1 := by
  rfl

/-- If `Γ` has dimension `k`, then `KSimplex Γ k` is nonempty. -/
theorem HasComplexDim.nonempty {n k : ℕ} {Γ : PreAbstractSimplicialComplex (Fin n)}
    (hdim : HasComplexDim Γ k) :
    Nonempty (KSimplex Γ k) :=
  KSimplex.nonempty_iff_finset_nonempty.mpr hdim.1

/-- If `Γ` has dimension `k`, every face has cardinality at most `k + 1`. -/
theorem HasComplexDim.card_le {n k : ℕ} {Γ : PreAbstractSimplicialComplex (Fin n)}
    (hdim : HasComplexDim Γ k) {σ : Finset (Fin n)} (hσ : σ ∈ Γ) :
    σ.card ≤ k + 1 :=
  hdim.2 σ hσ

/-- If `Γ` has dimension `k`, every `k`-simplex has up-degree `0`. -/
theorem HasComplexDim.upDegree_eq_zero {n k : ℕ} {Γ : PreAbstractSimplicialComplex (Fin n)}
    (hdim : HasComplexDim Γ k) (σ : KSimplex Γ k) :
    upDegree Γ σ.val = 0 := by
  classical
  unfold upDegree
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro τ _ hτ
  have hle := hdim.2 τ hτ.1
  rw [σ.card_eq] at hτ
  omega

/-- If `Γ` has dimension `k`, `maxUpDegree Γ k = 0`. -/
theorem HasComplexDim.maxUpDegree_eq_zero {n k : ℕ} {Γ : PreAbstractSimplicialComplex (Fin n)}
    (hdim : HasComplexDim Γ k) :
    maxUpDegree Γ k = 0 := by
  unfold maxUpDegree
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun σ hσ ↦ ?_)
  rw [KSimplex.mem_finset] at hσ
  exact le_of_eq (hdim.upDegree_eq_zero ⟨σ, hσ.1, hσ.2⟩)

/-- Boundary orientation sign `(-1)^{j+1}` for deleting vertex `v` at `0`-based sorted position `j`
from simplex `σ` (`main.tex:114`). -/
@[nolint defsWithUnderscore]
def faceSign {n : ℕ} (σ : Finset (Fin n)) (v : Fin n) : ℝ :=
  (-1 : ℝ) ^ ((σ.filter (· < v)).card + 1)

/-- Formula for `faceSign σ v` in terms of elements of `σ` strictly less than `v`. -/
theorem faceSign_eq {n : ℕ} (σ : Finset (Fin n)) (v : Fin n) :
    faceSign σ v = (-1 : ℝ) ^ ((σ.filter (· < v)).card + 1) := by
  rfl

/-- The square of `faceSign` is `1`. -/
@[simp]
theorem faceSign_sq {n : ℕ} (σ : Finset (Fin n)) (v : Fin n) :
    (faceSign σ v) ^ 2 = 1 := by
  unfold faceSign
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

/-- `|faceSign σ v| = 1`. -/
@[simp]
theorem abs_faceSign {n : ℕ} (σ : Finset (Fin n)) (v : Fin n) :
    |faceSign σ v| = 1 := by
  unfold faceSign
  simp

/-- The matrix of the `k`-th boundary map `\partial_k : \mathbb{C} S_k \to \mathbb{C} S_{k-1}`
in the standard basis (`main.tex:112-115`), set to `0` for `k = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def boundaryMatrix {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) (k : ℕ) :
    Matrix (KSimplex Γ (k - 1)) (KSimplex Γ k) ℝ :=
  Matrix.of fun ρ σ ↦
    if k ≠ 0 ∧ ρ.val ⊆ σ.val then ∑ v ∈ σ.val \ ρ.val, faceSign σ.val v else 0

/-- For `k ≥ 1` and `σ \ ρ = {v}`, `(boundaryMatrix Γ k) ρ σ = faceSign σ.val v`. -/
theorem boundaryMatrix_apply_of_subset {n k : ℕ} {Γ : PreAbstractSimplicialComplex (Fin n)}
    (hk : k ≠ 0) {ρ : KSimplex Γ (k - 1)} {σ : KSimplex Γ k} (hsub : ρ.val ⊆ σ.val)
    {v : Fin n} (hv : σ.val \ ρ.val = {v}) :
    boundaryMatrix Γ k ρ σ = faceSign σ.val v := by
  simp [boundaryMatrix, hk, hsub, hv]

/-- If `k = 0` or `¬ ρ.val ⊆ σ.val`, then `boundaryMatrix Γ k ρ σ = 0`. -/
theorem boundaryMatrix_apply_eq_zero {n k : ℕ} {Γ : PreAbstractSimplicialComplex (Fin n)}
    {ρ : KSimplex Γ (k - 1)} {σ : KSimplex Γ k} (h : k = 0 ∨ ¬ ρ.val ⊆ σ.val) :
    boundaryMatrix Γ k ρ σ = 0 := by
  unfold boundaryMatrix
  simp only [Matrix.of_apply]
  split_ifs with hc
  · rcases h with rfl | hns
    · exact absurd rfl hc.1
    · exact absurd hc.2 hns
  · rfl

/-- Entry formula for `boundaryMatrix Γ k`. -/
theorem boundaryMatrix_apply {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (ρ : KSimplex Γ (k - 1)) (σ : KSimplex Γ k) :
    boundaryMatrix Γ k ρ σ =
      if k ≠ 0 ∧ ρ.val ⊆ σ.val then ∑ v ∈ σ.val \ ρ.val, faceSign σ.val v else 0 := by
  rfl

/-- The `(k + 1)`-th boundary matrix typed directly as
`Matrix (KSimplex Γ k) (KSimplex Γ (k + 1)) ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def boundaryMatrixSucc {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) (k : ℕ) :
    Matrix (KSimplex Γ k) (KSimplex Γ (k + 1)) ℝ :=
  boundaryMatrix Γ (k + 1)

/-- Entry formula for `boundaryMatrixSucc Γ k`. -/
theorem boundaryMatrixSucc_apply {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (σ : KSimplex Γ k) (ω : KSimplex Γ (k + 1)) :
    boundaryMatrixSucc Γ k σ ω =
      if σ.val ⊆ ω.val then ∑ v ∈ ω.val \ σ.val, faceSign ω.val v else 0 := by
  simp [boundaryMatrixSucc, boundaryMatrix]

/-- For `ω \ σ = {v}`, `boundaryMatrixSucc Γ k σ ω = faceSign ω.val v`. -/
theorem boundaryMatrixSucc_apply_of_subset {n k : ℕ} {Γ : PreAbstractSimplicialComplex (Fin n)}
    {σ : KSimplex Γ k} {ω : KSimplex Γ (k + 1)} (hsub : σ.val ⊆ ω.val)
    {v : Fin n} (hv : ω.val \ σ.val = {v}) :
    boundaryMatrixSucc Γ k σ ω = faceSign ω.val v := by
  simp [boundaryMatrixSucc, boundaryMatrix, hsub, hv]

/-- If `¬ σ.val ⊆ ω.val`, then `boundaryMatrixSucc Γ k σ ω = 0`. -/
theorem boundaryMatrixSucc_apply_eq_zero {n k : ℕ} {Γ : PreAbstractSimplicialComplex (Fin n)}
    {σ : KSimplex Γ k} {ω : KSimplex Γ (k + 1)} (h : ¬ σ.val ⊆ ω.val) :
    boundaryMatrixSucc Γ k σ ω = 0 := by
  simp [boundaryMatrixSucc, boundaryMatrix, h]

/-- The complex `k`-th boundary linear map `\partial_k : \mathbb{C} S_k \to \mathbb{C} S_{k-1}`
(`main.tex:112-115`). -/
@[nolint defsWithUnderscore]
noncomputable def boundaryMapC {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) (k : ℕ) :
    (KSimplex Γ k → ℂ) →ₗ[ℂ] (KSimplex Γ (k - 1) → ℂ) :=
  Matrix.toLin' ((boundaryMatrix Γ k).map Complex.ofReal)

/-- Evaluation of `boundaryMapC Γ k` as matrix-vector multiplication. -/
theorem boundaryMapC_apply {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (x : KSimplex Γ k → ℂ) :
    boundaryMapC Γ k x = ((boundaryMatrix Γ k).map Complex.ofReal).mulVec x := by rfl

/-- `boundaryMapC Γ k` equals `Matrix.toLin' ((boundaryMatrix Γ k).map Complex.ofReal)`. -/
theorem boundaryMapC_eq_toLin' {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) :
    boundaryMapC Γ k = Matrix.toLin' ((boundaryMatrix Γ k).map Complex.ofReal) := by
  rfl

/-- `boundaryMapC Γ (k + 1)` equals
`Matrix.toLin' ((boundaryMatrixSucc Γ k).map Complex.ofReal)`. -/
theorem boundaryMapC_succ_eq_toLin' {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) :
    (boundaryMapC Γ (k + 1) : (KSimplex Γ (k + 1) → ℂ) →ₗ[ℂ] (KSimplex Γ k → ℂ)) =
      Matrix.toLin' ((boundaryMatrixSucc Γ k).map Complex.ofReal) := by
  rfl

/-- The `k`-th combinatorial Laplacian matrix
`\Delta_k = \partial_k^\top \partial_k + \partial_{k+1} \partial_{k+1}^\top`
(`main.tex:128-132`). -/
@[nolint defsWithUnderscore]
noncomputable def laplacianMatrix {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) (k : ℕ) :
    Matrix (KSimplex Γ k) (KSimplex Γ k) ℝ :=
  (boundaryMatrix Γ k).transpose * boundaryMatrix Γ k +
    boundaryMatrixSucc Γ k * (boundaryMatrixSucc Γ k).transpose

/-- Explicit sum-of-products expansion of `laplacianMatrix Γ k`. -/
theorem laplacianMatrix_eq {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) :
    laplacianMatrix Γ k =
      (boundaryMatrix Γ k).transpose * boundaryMatrix Γ k +
        boundaryMatrixSucc Γ k * (boundaryMatrixSucc Γ k).transpose := by
  rfl

/-- The complex `k`-th combinatorial Laplacian linear operator `\mathcal{L}_k` on
`\mathbb{C} S_k` (`main.tex:128-132`). -/
@[nolint defsWithUnderscore]
noncomputable def combLaplacianC {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) (k : ℕ) :
    (KSimplex Γ k → ℂ) →ₗ[ℂ] (KSimplex Γ k → ℂ) :=
  Matrix.toLin' ((laplacianMatrix Γ k).map Complex.ofReal)

/-- Evaluation of `combLaplacianC Γ k` as matrix-vector multiplication. -/
theorem combLaplacianC_apply {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (x : KSimplex Γ k → ℂ) :
    combLaplacianC Γ k x = ((laplacianMatrix Γ k).map Complex.ofReal).mulVec x := by rfl

/-- The `k`-th Betti number
`\beta_k = \dim_{\mathbb{C}}(\ker \partial_k / \mathrm{Im} \partial_{k+1})` (`main.tex:117-119`). -/
@[nolint defsWithUnderscore]
noncomputable def bettiNumber {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) (k : ℕ) : ℕ :=
  Module.finrank ℂ
    (LinearMap.ker (boundaryMapC Γ k) ⧸
      (LinearMap.range (boundaryMapC Γ (k + 1))).comap
        (LinearMap.ker (boundaryMapC Γ k)).subtype)

/-- Formula for `bettiNumber Γ k` as quotient finrank. -/
theorem bettiNumber_eq {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) :
    bettiNumber Γ k =
      Module.finrank ℂ
        (LinearMap.ker (boundaryMapC Γ k) ⧸
          (LinearMap.range (boundaryMapC Γ (k + 1))).comap
            (LinearMap.ker (boundaryMapC Γ k)).subtype) := by
  rfl

/-- The normalized `k`-th Betti number `\beta_k / |S_k|` (`main.tex:120`). -/
@[nolint defsWithUnderscore]
noncomputable def normalizedBettiNumber {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (k : ℕ) : ℝ :=
  (bettiNumber Γ k : ℝ) / (Fintype.card (KSimplex Γ k) : ℝ)

/-- The `k`-simplex graph `G(S_k)` of `Γ`: two `k`-simplices are adjacent iff they intersect in
a `(k-1)`-simplex (`|\sigma \cap \tau| = k`) and are not contained in a common `(k+1)`-simplex
(`\sigma \cup \tau \notin \Gamma`) (`main.tex:224-226`). -/
@[nolint defsWithUnderscore]
def simplexGraph {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) (k : ℕ) :
    SimpleGraph (KSimplex Γ k) where
  Adj σ τ := (σ.val ∩ τ.val).card = k ∧ (σ.val ∪ τ.val) ∉ Γ
  symm := ⟨fun σ τ h ↦ by
    rw [Finset.inter_comm, Finset.union_comm]
    exact h⟩
  loopless := ⟨fun σ h ↦ by
    have := h.1
    rw [Finset.inter_self, σ.card_eq] at this
    omega⟩

/-- Adjacency characterization for `simplexGraph`. -/
theorem simplexGraph_adj_iff {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (σ τ : KSimplex Γ k) :
    (simplexGraph Γ k).Adj σ τ ↔ (σ.val ∩ τ.val).card = k ∧ (σ.val ∪ τ.val) ∉ Γ :=
  Iff.rfl

/-- Degree `\deg(\sigma)` of a `k`-simplex `σ` in the simplex graph `G(S_k)` (`main.tex:227`). -/
@[nolint defsWithUnderscore]
noncomputable def simplexDeg {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) (k : ℕ)
    (σ : KSimplex Γ k) : ℕ := by
  classical
  exact (simplexGraph Γ k).degree σ

/-- `simplexDeg Γ k σ` counts adjacent `k`-simplices `τ`. -/
theorem simplexDeg_eq_card_filter {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (σ : KSimplex Γ k) :
    simplexDeg Γ k σ =
      by
        classical
        exact (Finset.univ.filter fun τ : KSimplex Γ k ↦ (simplexGraph Γ k).Adj σ τ).card := by
  classical
  unfold simplexDeg
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
  congr 1
  ext τ
  simp [SimpleGraph.mem_neighborSet]

/-- Minimum degree `\delta(S_k)` of the simplex graph `G(S_k)` (`main.tex:232`). -/
@[nolint defsWithUnderscore]
noncomputable def minSimplexDeg {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) (k : ℕ) : ℕ := by
  classical
  exact (simplexGraph Γ k).minDegree

/-- Maximum degree `\Delta(S_k)` of the simplex graph `G(S_k)` (`main.tex:232`). -/
@[nolint defsWithUnderscore]
noncomputable def maxSimplexDeg {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) (k : ℕ) : ℕ := by
  classical
  exact (simplexGraph Γ k).maxDegree

/-- Every `k`-simplex satisfies `minSimplexDeg Γ k ≤ simplexDeg Γ k σ`. -/
theorem minSimplexDeg_le_simplexDeg {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (σ : KSimplex Γ k) :
    minSimplexDeg Γ k ≤ simplexDeg Γ k σ := by
  classical
  exact (simplexGraph Γ k).minDegree_le_degree σ

/-- Every `k`-simplex satisfies `simplexDeg Γ k σ ≤ maxSimplexDeg Γ k`. -/
theorem simplexDeg_le_maxSimplexDeg {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (σ : KSimplex Γ k) :
    simplexDeg Γ k σ ≤ maxSimplexDeg Γ k := by
  classical
  exact (simplexGraph Γ k).degree_le_maxDegree σ

/-- If every `k`-simplex has degree at most `d`, then `maxSimplexDeg Γ k ≤ d`. -/
theorem maxSimplexDeg_le_of_forall {n k d : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (h : ∀ σ : KSimplex Γ k, simplexDeg Γ k σ ≤ d) :
    maxSimplexDeg Γ k ≤ d := by
  classical
  exact SimpleGraph.maxDegree_le_of_forall_degree_le _ d fun σ ↦ h σ

/-- If `KSimplex Γ k` is nonempty and every `k`-simplex has degree at least `d`, then
`d ≤ minSimplexDeg Γ k`. -/
theorem le_minSimplexDeg_of_forall {n k d : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    [Nonempty (KSimplex Γ k)] (h : ∀ σ : KSimplex Γ k, d ≤ simplexDeg Γ k σ) :
    d ≤ minSimplexDeg Γ k := by
  classical
  obtain ⟨σ, hσ⟩ := (simplexGraph Γ k).exists_minimal_degree_vertex
  rw [minSimplexDeg, hσ]
  exact h σ

/-- `upDegree Γ σ` equals `0` iff no vertex `v ∉ σ` satisfies `insert v σ ∈ Γ`. -/
theorem upDegree_eq_zero_iff {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (σ : Finset (Fin n)) :
    upDegree Γ σ = 0 ↔ ∀ v : Fin n, v ∉ σ → insert v σ ∉ Γ := by
  classical
  rw [upDegree_eq_card_insert, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp only [Finset.mem_univ, true_implies, not_and]

/-- The shifted Laplacian matrix `H = I - \frac{1}{n}\Delta_k` (`main.tex:147`). -/
@[nolint defsWithUnderscore]
noncomputable def matrixH {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) (k : ℕ) :
    Matrix (KSimplex Γ k) (KSimplex Γ k) ℝ :=
  1 - ((n : ℝ)⁻¹) • laplacianMatrix Γ k

/-- Matrix identity `matrixH Γ k = 1 - (n : ℝ)⁻¹ • laplacianMatrix Γ k`. -/
theorem matrixH_eq {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) :
    matrixH Γ k = 1 - ((n : ℝ)⁻¹) • laplacianMatrix Γ k := by
  rfl

/-- Entry formula for `matrixH Γ k`. -/
theorem matrixH_apply {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (σ τ : KSimplex Γ k) :
    matrixH Γ k σ τ = (if σ = τ then (1 : ℝ) else 0) - (n : ℝ)⁻¹ * laplacianMatrix Γ k σ τ := by
  simp [matrixH, Matrix.one_apply]

/-- The `\ell_1`-norm `\|H \ket{\sigma}\|_1 = \sum_\tau |H_{\tau\sigma}|` of column `σ` of `H`
(`main.tex:149`). -/
@[nolint defsWithUnderscore]
noncomputable def colOneNormH {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) (k : ℕ)
    (σ : KSimplex Γ k) : ℝ :=
  ∑ τ : KSimplex Γ k, |matrixH Γ k τ σ|

/-- Sum formula for `colOneNormH Γ k σ`. -/
theorem colOneNormH_eq_sum {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (σ : KSimplex Γ k) :
    colOneNormH Γ k σ = ∑ τ : KSimplex Γ k, |matrixH Γ k τ σ| := by
  rfl

/-- `colOneNormH Γ k σ` is always nonnegative. -/
theorem colOneNormH_nonneg {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (σ : KSimplex Γ k) :
    0 ≤ colOneNormH Γ k σ :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Sign `(-1)^{s(\sigma, \tau)} \in \{-1, 1\}` of `H_{\tau\sigma}` (`main.tex:151`). -/
@[nolint defsWithUnderscore]
noncomputable def entrySign {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) (k : ℕ)
    (σ τ : KSimplex Γ k) : ℝ :=
  if matrixH Γ k τ σ < 0 then -1 else 1

/-- `entrySign Γ k σ τ * |matrixH Γ k τ σ| = matrixH Γ k τ σ`. -/
@[simp]
theorem entrySign_mul_abs {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (σ τ : KSimplex Γ k) :
    entrySign Γ k σ τ * |matrixH Γ k τ σ| = matrixH Γ k τ σ := by
  unfold entrySign
  split_ifs with h
  · rw [abs_of_neg h]; ring
  · rw [abs_of_nonneg (not_lt.mp h)]; ring

/-- `(entrySign Γ k σ τ) ^ 2 = 1`. -/
@[simp]
theorem entrySign_sq {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (σ τ : KSimplex Γ k) :
    (entrySign Γ k σ τ) ^ 2 = 1 := by
  unfold entrySign
  split_ifs <;> norm_num

/-- `|entrySign Γ k σ τ| = 1`. -/
@[simp]
theorem abs_entrySign {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (σ τ : KSimplex Γ k) :
    |entrySign Γ k σ τ| = 1 := by
  unfold entrySign
  split_ifs <;> norm_num

/-- Transition matrix `P_{\sigma\tau} = |H_{\tau\sigma}| / \|H\ket{\sigma}\|_1` of the Markov
chain (`main.tex:161-164`), defaulting to a self-loop `1_{\tau = \sigma}`
in the degenerate case `\|H\ket{\sigma}\|_1 = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def transitionMatrix {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) (k : ℕ) :
    Matrix (KSimplex Γ k) (KSimplex Γ k) ℝ :=
  Matrix.of fun σ τ ↦
    if colOneNormH Γ k σ = 0 then (if τ = σ then 1 else 0)
    else |matrixH Γ k τ σ| / colOneNormH Γ k σ

/-- Entry formula for `transitionMatrix Γ k` when `colOneNormH Γ k σ ≠ 0`. -/
theorem transitionMatrix_apply_of_ne_zero {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    {σ : KSimplex Γ k} (h0 : colOneNormH Γ k σ ≠ 0) (τ : KSimplex Γ k) :
    transitionMatrix Γ k σ τ = |matrixH Γ k τ σ| / colOneNormH Γ k σ := by
  simp [transitionMatrix, h0]

/-- Entry formula for `transitionMatrix Γ k` when `colOneNormH Γ k σ = 0`. -/
theorem transitionMatrix_apply_of_eq_zero {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    {σ : KSimplex Γ k} (h0 : colOneNormH Γ k σ = 0) (τ : KSimplex Γ k) :
    transitionMatrix Γ k σ τ = if τ = σ then 1 else 0 := by
  simp [transitionMatrix, h0]

/-- Every entry of `transitionMatrix Γ k` is nonnegative. -/
theorem transitionMatrix_nonneg {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (σ τ : KSimplex Γ k) :
    0 ≤ transitionMatrix Γ k σ τ := by
  unfold transitionMatrix
  simp only [Matrix.of_apply]
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact div_nonneg (abs_nonneg _) (colOneNormH_nonneg Γ σ)

/-- Every row of `transitionMatrix Γ k` sums to `1`. -/
theorem sum_transitionMatrix_row {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (σ : KSimplex Γ k) :
    ∑ τ : KSimplex Γ k, transitionMatrix Γ k σ τ = 1 := by
  unfold transitionMatrix
  simp only [Matrix.of_apply]
  split_ifs with h0
  · simp
  · rw [← Finset.sum_div]
    exact div_self h0

/-- Every entry of `transitionMatrix Γ k` is at most `1`. -/
theorem transitionMatrix_le_one {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (σ τ : KSimplex Γ k) :
    transitionMatrix Γ k σ τ ≤ 1 := by
  calc
    transitionMatrix Γ k σ τ ≤ ∑ τ' : KSimplex Γ k, transitionMatrix Γ k σ τ' :=
      Finset.single_le_sum (fun τ' _ ↦ transitionMatrix_nonneg Γ σ τ') (Finset.mem_univ τ)
    _ = 1 := sum_transitionMatrix_row Γ σ

/-- Key cancellation identity: `colOneNormH Γ k σ * transitionMatrix Γ k σ τ = |matrixH Γ k τ σ|`
(valid even when `colOneNormH Γ k σ = 0`). -/
theorem colOneNormH_mul_transitionMatrix {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (σ τ : KSimplex Γ k) :
    colOneNormH Γ k σ * transitionMatrix Γ k σ τ = |matrixH Γ k τ σ| := by
  unfold transitionMatrix
  simp only [Matrix.of_apply]
  by_cases h0 : colOneNormH Γ k σ = 0
  · simp only [h0, ↓reduceIte, zero_mul]
    have hzero : ∀ τ' ∈ (Finset.univ : Finset (KSimplex Γ k)), |matrixH Γ k τ' σ| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp h0
    exact (hzero τ (Finset.mem_univ τ)).symm
  · simp only [h0, ↓reduceIte]
    exact mul_div_cancel₀ _ h0

/-- The Markov chain `P` on `KSimplex Γ k` as a `Cslib.Probability.MarkovChain`
(`main.tex:160-164`). -/
@[nolint defsWithUnderscore]
noncomputable def simplexMarkovChain {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) (k : ℕ) :
    Cslib.Probability.MarkovChain (KSimplex Γ k) where
  step σ := PMF.ofFintype (fun τ ↦ ENNReal.ofReal (transitionMatrix Γ k σ τ)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun τ _ ↦ transitionMatrix_nonneg Γ σ τ),
      sum_transitionMatrix_row, ENNReal.ofReal_one]

/-- Pointwise evaluation of `simplexMarkovChain`. -/
theorem simplexMarkovChain_apply {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (σ τ : KSimplex Γ k) :
    simplexMarkovChain Γ k σ τ = ENNReal.ofReal (transitionMatrix Γ k σ τ) := by
  simp [simplexMarkovChain]

/-- Path density
`p(\overline{\sigma}) = \frac{1}{|S_k|} \prod_{i=0}^{\ell-1} P_{\sigma_i \sigma_{i+1}}`
on length-`\ell` paths of `k`-simplices (`main.tex:155-159`). -/
@[nolint defsWithUnderscore]
noncomputable def pathWeight {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) (k ℓ : ℕ)
    (ω : Fin (ℓ + 1) → KSimplex Γ k) : ℝ :=
  (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
    ∏ i : Fin ℓ, transitionMatrix Γ k (ω i.castSucc) (ω i.succ)

/-- Formula for `pathWeight Γ k ℓ ω`. -/
theorem pathWeight_eq {n k ℓ : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (ω : Fin (ℓ + 1) → KSimplex Γ k) :
    pathWeight Γ k ℓ ω =
      (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
        ∏ i : Fin ℓ, transitionMatrix Γ k (ω i.castSucc) (ω i.succ) := by
  rfl

/-- `pathWeight Γ k ℓ ω` is nonnegative. -/
theorem pathWeight_nonneg {n k ℓ : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (ω : Fin (ℓ + 1) → KSimplex Γ k) :
    0 ≤ pathWeight Γ k ℓ ω :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.prod_nonneg fun _ _ ↦ transitionMatrix_nonneg Γ _ _)

/-- Helper: summing transition products over all length-`ℓ` paths starting at `σ₀` gives `1`. -/
theorem sum_prod_transitionMatrix {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) :
    ∀ (ℓ : ℕ) (σ₀ : KSimplex Γ k),
      ∑ ω : {ω : Fin (ℓ + 1) → KSimplex Γ k // ω 0 = σ₀},
        ∏ i : Fin ℓ, transitionMatrix Γ k (ω.1 i.castSucc) (ω.1 i.succ) = 1 := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro σ₀
    have hcard : Fintype.card {ω : Fin 1 → KSimplex Γ k // ω 0 = σ₀} = 1 := by
      refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ ↦ σ₀, rfl⟩, fun ⟨ω, hω⟩ ↦ ?_⟩
      apply Subtype.ext
      funext i
      change ω i = σ₀
      rw [Fin.eq_zero i, hω]
    simp [Finset.sum_const, hcard]
  | succ ℓ ih =>
    intro σ₀
    let e : {ω : Fin (ℓ + 2) → KSimplex Γ k // ω 0 = σ₀} ≃
        Σ τ : KSimplex Γ k, {ω' : Fin (ℓ + 1) → KSimplex Γ k // ω' 0 = τ} :=
      { toFun := fun ⟨ω, _⟩ ↦ ⟨ω 1, ⟨fun i ↦ ω i.succ, rfl⟩⟩
        invFun := fun ⟨_, ⟨ω', _⟩⟩ ↦
          ⟨Fin.cons σ₀ ω', by simp⟩
        left_inv := fun ⟨ω, hω⟩ ↦ by
          apply Subtype.ext
          funext i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp [hω]
          · simp
        right_inv := fun ⟨τ, ⟨ω', hω'⟩⟩ ↦ by
          subst hω'
          refine Sigma.ext (by simp) ?_
          apply heq_of_eq
          apply Subtype.ext
          funext j
          simp }
    rw [← Equiv.sum_comp e.symm]
    rw [Fintype.sum_sigma]
    have hterm : ∀ (τ : KSimplex Γ k) (ω' : {ω' : Fin (ℓ + 1) → KSimplex Γ k // ω' 0 = τ}),
        ∏ i : Fin (ℓ + 1), transitionMatrix Γ k ((e.symm ⟨τ, ω'⟩).1 i.castSucc)
            ((e.symm ⟨τ, ω'⟩).1 i.succ) =
          transitionMatrix Γ k σ₀ τ *
            ∏ i : Fin ℓ, transitionMatrix Γ k (ω'.1 i.castSucc) (ω'.1 i.succ) := by
      intro τ ⟨ω', hω'⟩
      rw [Fin.prod_univ_succ]
      congr 1
      · simp [e, hω']
    simp_rw [hterm, ← Finset.mul_sum, ih, mul_one]
    exact sum_transitionMatrix_row Γ σ₀

/-- The sum of `pathWeight Γ k ℓ ω` over all paths `ω` is `1` when `KSimplex Γ k` is nonempty. -/
theorem sum_pathWeight {n k ℓ : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    [Nonempty (KSimplex Γ k)] :
    ∑ ω : Fin (ℓ + 1) → KSimplex Γ k, pathWeight Γ k ℓ ω = 1 := by
  unfold pathWeight
  rw [← Finset.mul_sum]
  let e : (Fin (ℓ + 1) → KSimplex Γ k) ≃
      Σ σ₀ : KSimplex Γ k, {ω : Fin (ℓ + 1) → KSimplex Γ k // ω 0 = σ₀} :=
    { toFun := fun ω ↦ ⟨ω 0, ⟨ω, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, ⟨_, h⟩⟩ ↦ by subst h; rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_sigma]
  have hstep : ∀ σ₀ : KSimplex Γ k,
      ∑ ω : {ω : Fin (ℓ + 1) → KSimplex Γ k // ω 0 = σ₀},
        ∏ i : Fin ℓ, transitionMatrix Γ k (e.symm ⟨σ₀, ω⟩ i.castSucc)
          (e.symm ⟨σ₀, ω⟩ i.succ) = 1 :=
    fun σ₀ ↦ sum_prod_transitionMatrix Γ ℓ σ₀
  simp_rw [hstep]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hpos : (0 : ℝ) < (Fintype.card (KSimplex Γ k) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  exact inv_mul_cancel₀ hpos.ne'

/-- Path probability mass function on `Fin (ℓ + 1) → KSimplex Γ k` (`main.tex:155-159`). -/
@[nolint defsWithUnderscore]
noncomputable def pathPMF {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) (k ℓ : ℕ)
    [Nonempty (KSimplex Γ k)] : PMF (Fin (ℓ + 1) → KSimplex Γ k) :=
  PMF.ofFintype (fun ω ↦ ENNReal.ofReal (pathWeight Γ k ℓ ω)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ pathWeight_nonneg Γ ω),
      sum_pathWeight, ENNReal.ofReal_one]

/-- Pointwise evaluation of `pathPMF`. -/
@[simp]
theorem pathPMF_apply {n k ℓ : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    [Nonempty (KSimplex Γ k)] (ω : Fin (ℓ + 1) → KSimplex Γ k) :
    pathPMF Γ k ℓ ω = ENNReal.ofReal (pathWeight Γ k ℓ ω) := by
  simp [pathPMF]

/-- Path probability measure `p` on `Fin (ℓ + 1) → KSimplex Γ k` (`main.tex:155-159`). -/
@[nolint defsWithUnderscore]
noncomputable def pathMeasure {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) (k ℓ : ℕ)
    [Nonempty (KSimplex Γ k)] : Measure (Fin (ℓ + 1) → KSimplex Γ k) :=
  (pathPMF Γ k ℓ).toMeasure

/-- `pathMeasure Γ k ℓ` is a probability measure. -/
instance instIsProbabilityMeasurePathMeasure {n k ℓ : ℕ}
    (Γ : PreAbstractSimplicialComplex (Fin n)) [Nonempty (KSimplex Γ k)] :
    IsProbabilityMeasure (pathMeasure Γ k ℓ) :=
  PMF.toMeasure.isProbabilityMeasure (pathPMF Γ k ℓ)

/-- Expectation of any real-valued function under `pathMeasure Γ k ℓ` is the weighted finite sum. -/
theorem integral_pathMeasure {n k ℓ : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    [Nonempty (KSimplex Γ k)] (g : (Fin (ℓ + 1) → KSimplex Γ k) → ℝ) :
    ∫ ω, g ω ∂(pathMeasure Γ k ℓ) = ∑ ω, pathWeight Γ k ℓ ω * g ω := by
  unfold pathMeasure
  rw [PMF.integral_eq_tsum _ _ (Integrable.of_finite), tsum_fintype]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [pathPMF_apply, ENNReal.toReal_ofReal (pathWeight_nonneg Γ ω), smul_eq_mul]

/-- The Monte Carlo path estimator `f_k(\overline{\sigma})` (`main.tex:152-154`):
`f_k(\overline{\sigma}) =
  \braket{\sigma_\ell | \sigma_0} \prod_{i=0}^{\ell-1} (-1)^{s_i} \|H\ket{\sigma_i}\|_1`. -/
@[nolint defsWithUnderscore]
noncomputable def pathEstimator {n : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) (k ℓ : ℕ)
    (ω : Fin (ℓ + 1) → KSimplex Γ k) : ℝ :=
  (if ω (Fin.last ℓ) = ω 0 then (1 : ℝ) else 0) *
    ∏ i : Fin ℓ, entrySign Γ k (ω i.castSucc) (ω i.succ) * colOneNormH Γ k (ω i.castSucc)

/-- Pointwise square of `pathEstimator`. -/
theorem pathEstimator_sq {n k ℓ : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (ω : Fin (ℓ + 1) → KSimplex Γ k) :
    (pathEstimator Γ k ℓ ω) ^ 2 =
      (if ω (Fin.last ℓ) = ω 0 then (1 : ℝ) else 0) *
        ∏ i : Fin ℓ, (colOneNormH Γ k (ω i.castSucc)) ^ 2 := by
  unfold pathEstimator
  rw [mul_pow, ← Finset.prod_pow]
  congr 1
  · split_ifs <;> norm_num
  · refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [mul_pow, entrySign_sq, one_mul]

/-- `pathEstimator` vanishes on non-closed paths `ω (Fin.last ℓ) ≠ ω 0`. -/
theorem pathEstimator_of_ne {n k ℓ : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    {ω : Fin (ℓ + 1) → KSimplex Γ k} (hne : ω (Fin.last ℓ) ≠ ω 0) :
    pathEstimator Γ k ℓ ω = 0 := by
  simp [pathEstimator, hne]

/-- Product of `pathEstimator` and `pathWeight` cancels column `1`-norms and signs to yield
the product of matrix entries of `H`. -/
theorem pathWeight_mul_pathEstimator {n k ℓ : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (ω : Fin (ℓ + 1) → KSimplex Γ k) :
    pathWeight Γ k ℓ ω * pathEstimator Γ k ℓ ω =
      (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
        (if ω (Fin.last ℓ) = ω 0 then 1 else 0) *
        ∏ i : Fin ℓ, matrixH Γ k (ω i.succ) (ω i.castSucc) := by
  unfold pathWeight pathEstimator
  have hprod :
      (∏ i : Fin ℓ, transitionMatrix Γ k (ω i.castSucc) (ω i.succ)) *
        (∏ i : Fin ℓ, entrySign Γ k (ω i.castSucc) (ω i.succ) *
          colOneNormH Γ k (ω i.castSucc)) =
      ∏ i : Fin ℓ, matrixH Γ k (ω i.succ) (ω i.castSucc) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    calc
      transitionMatrix Γ k (ω i.castSucc) (ω i.succ) *
          (entrySign Γ k (ω i.castSucc) (ω i.succ) * colOneNormH Γ k (ω i.castSucc))
        = entrySign Γ k (ω i.castSucc) (ω i.succ) *
            (colOneNormH Γ k (ω i.castSucc) * transitionMatrix Γ k (ω i.castSucc) (ω i.succ)) := by
          ring
      _ = entrySign Γ k (ω i.castSucc) (ω i.succ) *
            |matrixH Γ k (ω i.succ) (ω i.castSucc)| := by
          rw [colOneNormH_mul_transitionMatrix]
      _ = matrixH Γ k (ω i.succ) (ω i.castSucc) := entrySign_mul_abs Γ _ _
  calc
    (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
        (∏ i : Fin ℓ, transitionMatrix Γ k (ω i.castSucc) (ω i.succ)) *
        ((if ω (Fin.last ℓ) = ω 0 then 1 else 0) *
          ∏ i : Fin ℓ, entrySign Γ k (ω i.castSucc) (ω i.succ) *
            colOneNormH Γ k (ω i.castSucc))
      = (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ * (if ω (Fin.last ℓ) = ω 0 then 1 else 0) *
          ((∏ i : Fin ℓ, transitionMatrix Γ k (ω i.castSucc) (ω i.succ)) *
            ∏ i : Fin ℓ, entrySign Γ k (ω i.castSucc) (ω i.succ) *
              colOneNormH Γ k (ω i.castSucc)) := by ring
    _ = (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ * (if ω (Fin.last ℓ) = ω 0 then 1 else 0) *
          ∏ i : Fin ℓ, matrixH Γ k (ω i.succ) (ω i.castSucc) := by rw [hprod]

end Papers.arxiv_2509_16171
