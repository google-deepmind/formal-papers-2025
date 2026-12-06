module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Legault, Panca Jodiawan,
   Jean-François Côté, Leandro C. Coelho, "Superadditivity-based valid inequalities and
   asymptotic bounds for the vehicle routing problem with stochastic demands", arXiv:2508.05877
   (v2), https://arxiv.org/abs/2508.05877. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2508_05877.DTDRecourse
public import Papers.arxiv_2508_05877.Defs
public import Papers.arxiv_2508_05877.FirstStageMIP
public import Papers.arxiv_2508_05877.LowerBounds
public import Papers.arxiv_2508_05877.ORRecourse

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disaggregated Integer L-Shaped (DL-Shaped) Method and Edge-Set Cuts (E-Cuts)

This module formalizes superadditivity of VRPSD recourse functions, the disaggregated integer
L-shaped (DL-shaped) master formulation with path cuts (P-cuts) and set cuts (S-cuts), the
validity characterization for the DL-shaped method, edge-set cuts (E-cuts), their generalization of
P-cuts and S-cuts, the active edge-set selection rule, and the callback vehicle lower bound.

## Main declarations

- **Superadditivity**: `Papers.arxiv_2508_05877.IsSuperadditive`,
  `Papers.arxiv_2508_05877.orRecourse_isSuperadditive`,
  `Papers.arxiv_2508_05877.dtdRecourse_isSuperadditive`.
- **DL-shaped cuts, specifications, and master formulation**:
  `Papers.arxiv_2508_05877.SatisfiesPCut`, `Papers.arxiv_2508_05877.SatisfiesSCut`,
  `Papers.arxiv_2508_05877.SatisfiesECut`,
  `Papers.arxiv_2508_05877.minEdgeSubgraphVehicles`,
  `Papers.arxiv_2508_05877.minRecoursePartitionEdges_le_of_isPathPartition`,
  `Papers.arxiv_2508_05877.le_minRecoursePartitionEdges_iff`,
  `Papers.arxiv_2508_05877.IsValidSCutSpec`, `Papers.arxiv_2508_05877.IsValidECutSpec`,
  `Papers.arxiv_2508_05877.DLMasterFeasible`,
  `Papers.arxiv_2508_05877.IsValidDLReformulation`.
- **DL-shaped validity characterization**: `Papers.arxiv_2508_05877.incrementalTheta`,
  `Papers.arxiv_2508_05877.dlMaster_valid_of_partition_superadditive`,
  `Papers.arxiv_2508_05877.dlMaster_valid_of_isSuperadditive`,
  `Papers.arxiv_2508_05877.firstStageFeasible_dlMaster_optimal`,
  `Papers.arxiv_2508_05877.isSuperadditive_of_dlMaster_valid_of_routeExtendable`,
  `Papers.arxiv_2508_05877.isSuperadditive_of_dlMaster_valid_unlimitedFleet`,
  `Papers.arxiv_2508_05877.dlMaster_valid_iff_isSuperadditive`,
  `Papers.arxiv_2508_05877.dlMaster_valid_singleton_card`.
- **Edge-set cuts (E-cuts)**: `Papers.arxiv_2508_05877.incrementalTheta_satisfiesECut`,
  `Papers.arxiv_2508_05877.satisfiesECut_of_satisfiesPCut`,
  `Papers.arxiv_2508_05877.eCut_eq_sCut_of_edgeSetOf`,
  `Papers.arxiv_2508_05877.eCut_eq_pCut_of_pathEdges`.
- **Edge-set selection & callback vehicle bound**: `Papers.arxiv_2508_05877.selectedEdgeSet`,
  `Papers.arxiv_2508_05877.selectedEdgeSet_cut_active`,
  `Papers.arxiv_2508_05877.selectedEdgeSet_cut_active_of_subpath`,
  `Papers.arxiv_2508_05877.callbackVehicleBound_le_minVehicles`,
  `Papers.arxiv_2508_05877.callbackVehicleBound_le_minVehicles_nat`.

## Source correspondence

- `main_v2.tex`:
  - Section 3.2 (Definition 1, DL-shaped master problem MP): superadditivity, DL-shaped
    master problem MP, its exact validity characterization across all `M ⊆ {1, ..., n}`, and the
    single-customer-per-route case `M = {n}`.
  - Section 4.2: superadditivity of `dtdRecourse` and `orRecourse`.
  - Section 5.1 (Theorem 4, Proposition 4, Eq. (5.1)): definition and validity
    of E-cuts, and recovery of S-cuts and P-cuts.
  - Section 5.4: active edge-set selection `selectedEdgeSet`.
  - Section 6: callback vehicle lower bound.

## Formalization notes

- In `main_v2.tex`, the
  statement uses the unoriented recourse convention $\mathcal{Q}_p = \mathcal{Q}_{p^{\mathrm{rev}}}$
  introduced in Section 2.5. For an abstract functional
  `Qfn : List ι → ℝ`, sufficiency (`dlMaster_valid_of_isSuperadditive`) and the equivalence
  `dlMaster_valid_iff_isSuperadditive` take orientation invariance `∀ p, Qfn p.reverse = Qfn p`
  and nonnegativity `∀ p, IsFeasiblePath μ f Q p → 0 ≤ Qfn p` explicitly because P-cuts depend
  only on undirected edge flows.
-/

public section

namespace Papers.arxiv_2508_05877

open MeasureTheory ProbabilityTheory

/-! ### 1. Superadditivity of recourse functions -/

section Superadditivity

/-- A recourse functional `Qfn` is superadditive on feasible paths for demands `μ`, load factor
`f`, and capacity `Q` if `Qfn p₁ + Qfn p₂ ≤ Qfn (p₁ ++ p₂)` whenever `p₁`, `p₂`, and `p₁ ++ p₂`
are feasible paths. -/
@[expose]
def IsSuperadditive {ι : Type*} (μ : ι → ℝ) (f Q : ℝ) (Qfn : List ι → ℝ) : Prop :=
  ∀ p₁ p₂ : List ι, IsFeasiblePath μ f Q p₁ → IsFeasiblePath μ f Q p₂ →
    IsFeasiblePath μ f Q (p₁ ++ p₂) → Qfn p₁ + Qfn p₂ ≤ Qfn (p₁ ++ p₂)

lemma isSuperadditive_def {ι : Type*} (μ : ι → ℝ) (f Q : ℝ) (Qfn : List ι → ℝ) :
    IsSuperadditive μ f Q Qfn ↔
      ∀ p₁ p₂ : List ι, IsFeasiblePath μ f Q p₁ → IsFeasiblePath μ f Q p₂ →
        IsFeasiblePath μ f Q (p₁ ++ p₂) → Qfn p₁ + Qfn p₂ ≤ Qfn (p₁ ++ p₂) :=
  Iff.rfl

/-- The unoriented Optimal Restocking (OR) recourse function `orRecourse` satisfies
`IsSuperadditive` for any expected demands `μ` and load factor `f`. -/
theorem orRecourse_isSuperadditive {ι : Type*} (c : MetricCost ι) {bF bP : ℝ} (hbP : 0 ≤ bP)
    (hPF : bP ≤ bF) {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ}
    [∀ i, IsProbabilityMeasure (ν i)] (hint : ∀ i, Integrable (fun s : ℕ ↦ (s : ℝ)) (ν i))
    (μ : ι → ℝ) (f : ℝ) :
    IsSuperadditive μ f (Q : ℝ) (orRecourse c bF bP Q ν) := by
  rw [isSuperadditive_def]
  intro p₁ p₂ _ _ _
  exact orRecourse_append_ge c hbP hPF hQ hint p₁ p₂

/-- The unoriented Detour-to-Depot (DTD) recourse function `dtdRecourse` satisfies
`IsSuperadditive` whenever Parada monotonicity holds. -/
theorem dtdRecourse_isSuperadditive {ι Ω : Type*} [MeasurableSpace Ω] {c : MetricCost ι}
    {bF Q : ℝ} (hbF : 0 ≤ bF) (hQ : 0 < Q) {P : Measure Ω} [IsFiniteMeasure P] {μ : ι → ℝ}
    {f : ℝ} {ξ : ι → Ω → ℝ} (hξ_nonneg : ∀ i ω, 0 ≤ ξ i ω)
    (hξ_meas : ∀ i, AEMeasurable (ξ i) P) (hξ_int : ∀ i, Integrable (ξ i) P)
    (hmono : IsParadaMonotone μ f Q P ξ) :
    IsSuperadditive μ f Q (dtdRecourse c bF Q P ξ) := by
  rw [isSuperadditive_def]
  intro p₁ p₂ _ _ hp₁₂
  exact dtdRecourse_superadditive hbF hQ hξ_nonneg hξ_meas hξ_int hmono hp₁₂

end Superadditivity

/-! ### 2. DL-shaped cuts, specifications, and master problem -/

section MasterProblem

variable {ι : Type*}

/-- Path-cut (P-cut) inequality for a path `p`:
$\sum_{i \in N(p)} \theta_i \ge \mathcal{Q}_p (p(x) - |N(p)| + 2)$. -/
@[expose]
def SatisfiesPCut (Qfn : List ι → ℝ) (p : List ι) (x : Sym2 (Option ι) → ℝ)
    (θ : ι → ℝ) : Prop :=
  Qfn p * (pathFlow x p - ((pathNodes p).card : ℝ) + 2) ≤ ∑ i ∈ pathNodes p, θ i

lemma satisfiesPCut_def (Qfn : List ι → ℝ) (p : List ι) (x : Sym2 (Option ι) → ℝ) (θ : ι → ℝ) :
    SatisfiesPCut Qfn p x θ ↔
      Qfn p * (pathFlow x p - ((pathNodes p).card : ℝ) + 2) ≤ ∑ i ∈ pathNodes p, θ i := Iff.rfl

/-- Set-cut (S-cut) inequality for a customer subset `S`, vehicle lower bound `mS`, and recourse
lower bound `LS`:
$\sum_{i \in S} \theta_i \ge \mathcal{L}_S (\sum_{e \in E(S)} x_e - |S| + m_S + 1)$. -/
@[expose]
def SatisfiesSCut (S : Finset ι) (mS : ℕ) (LS : ℝ) (x : Sym2 (Option ι) → ℝ)
    (θ : ι → ℝ) : Prop :=
  LS * ((∑ e ∈ edgeSetOf S, x e) - (S.card : ℝ) + (mS : ℝ) + 1) ≤ ∑ i ∈ S, θ i

lemma satisfiesSCut_def (S : Finset ι) (mS : ℕ) (LS : ℝ) (x : Sym2 (Option ι) → ℝ) (θ : ι → ℝ) :
    SatisfiesSCut S mS LS x θ ↔
      LS * ((∑ e ∈ edgeSetOf S, x e) - (S.card : ℝ) + (mS : ℝ) + 1) ≤ ∑ i ∈ S, θ i := Iff.rfl

/-- Edge-set cut (E-cut) inequality for edge subset `E_S` on customer subset `S`, vehicle lower
bound `mES`, and recourse lower bound `LES`:
$\sum_{i \in S} \theta_i \ge \mathcal{L}_{E_S} (\sum_{e \in E_S} x_e - |S| + m_{E_S} + 1)$. -/
@[expose]
def SatisfiesECut (E_S : Finset (Sym2 (Option ι))) (S : Finset ι) (mES : ℕ) (LES : ℝ)
    (x : Sym2 (Option ι) → ℝ) (θ : ι → ℝ) : Prop :=
  LES * ((∑ e ∈ E_S, x e) - (S.card : ℝ) + (mES : ℝ) + 1) ≤ ∑ i ∈ S, θ i

lemma satisfiesECut_def (E_S : Finset (Sym2 (Option ι))) (S : Finset ι) (mES : ℕ) (LES : ℝ)
    (x : Sym2 (Option ι) → ℝ) (θ : ι → ℝ) :
    SatisfiesECut E_S S mES LES x θ ↔
      LES * ((∑ e ∈ E_S, x e) - (S.card : ℝ) + (mES : ℝ) + 1) ≤ ∑ i ∈ S, θ i := Iff.rfl

/-- Minimum number of feasible paths needed to partition `S` using only edges in `E_S`
($\bar{m}(E_S)$). -/
@[expose]
noncomputable def minEdgeSubgraphVehicles (μ : ι → ℝ) (f Q : ℝ) (S : Finset ι)
    (E_S : Finset (Sym2 (Option ι))) : ℕ :=
  sInf {m : ℕ | ∃ π, IsPathPartition μ f Q S m π ∧ ∀ p ∈ π, pathEdges p ⊆ E_S}

lemma minEdgeSubgraphVehicles_def (μ : ι → ℝ) (f Q : ℝ) (S : Finset ι)
    (E_S : Finset (Sym2 (Option ι))) :
    minEdgeSubgraphVehicles μ f Q S E_S =
      sInf {m : ℕ | ∃ π, IsPathPartition μ f Q S m π ∧ ∀ p ∈ π, pathEdges p ⊆ E_S} := rfl

lemma exists_singleton_isPathPartition_edges {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι}
    (E_S : Finset (Sym2 (Option ι))) (hS : ∀ i ∈ S, μ i ≤ f * Q) :
    ∃ π : Finset (List ι), IsPathPartition μ f Q S S.card π ∧ ∀ p ∈ π, pathEdges p ⊆ E_S := by
  classical
  refine ⟨S.image (fun i ↦ [i]), ⟨Finset.card_image_of_injective S (by intro _ _ h; simpa using h),
    fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_, fun i ↦ by simp⟩, fun p hp ↦ ?_⟩
  · rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩; exact isFeasiblePath_singleton (hS i hi)
  · rw [Finset.mem_coe, Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨i₁, _, rfl⟩; rcases hp₂ with ⟨i₂, _, rfl⟩
    have hij : i₁ ≠ i₂ := fun h ↦ hne (by rw [h])
    simpa using hij
  · rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩; simp [pathEdges_singleton]

lemma minEdgeSubgraphVehicles_le_of_isPathPartition {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι}
    {E_S : Finset (Sym2 (Option ι))} {m : ℕ} {π : Finset (List ι)}
    (hπ : IsPathPartition μ f Q S m π) (hE : ∀ p ∈ π, pathEdges p ⊆ E_S) :
    minEdgeSubgraphVehicles μ f Q S E_S ≤ m := Nat.sInf_le ⟨π, hπ, hE⟩

lemma exists_isPathPartition_minEdgeSubgraphVehicles {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι}
    (E_S : Finset (Sym2 (Option ι))) (hS : ∀ i ∈ S, μ i ≤ f * Q) :
    ∃ π : Finset (List ι), IsPathPartition μ f Q S (minEdgeSubgraphVehicles μ f Q S E_S) π ∧
        ∀ p ∈ π, pathEdges p ⊆ E_S :=
  Nat.sInf_mem (s := {m : ℕ | ∃ π, IsPathPartition μ f Q S m π ∧ ∀ p ∈ π, pathEdges p ⊆ E_S})
    ⟨S.card, exists_singleton_isPathPartition_edges E_S hS⟩

lemma one_le_minEdgeSubgraphVehicles {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι}
    (E_S : Finset (Sym2 (Option ι))) (hNe : S.Nonempty) (hS : ∀ i ∈ S, μ i ≤ f * Q) :
    1 ≤ minEdgeSubgraphVehicles μ f Q S E_S :=
  let ⟨_, hπ, _⟩ := exists_isPathPartition_minEdgeSubgraphVehicles E_S hS
  card_pos_of_isPathPartition hπ hNe

lemma minEdgeSubgraphVehicles_le_card {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι}
    (E_S : Finset (Sym2 (Option ι))) (hS : ∀ i ∈ S, μ i ≤ f * Q) :
    minEdgeSubgraphVehicles μ f Q S E_S ≤ S.card :=
  let ⟨_, hπ₀, hE₀⟩ := exists_singleton_isPathPartition_edges E_S hS
  minEdgeSubgraphVehicles_le_of_isPathPartition hπ₀ hE₀

lemma minVehicles_le_minEdgeSubgraphVehicles {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι}
    (E_S : Finset (Sym2 (Option ι))) (hS : ∀ i ∈ S, μ i ≤ f * Q) :
    minVehicles μ f Q S ≤ minEdgeSubgraphVehicles μ f Q S E_S :=
  let ⟨_, hπ, _⟩ := exists_isPathPartition_minEdgeSubgraphVehicles E_S hS
  minVehicles_le_of_isPathPartition hπ

lemma minEdgeSubgraphVehicles_eq_minVehicles (μ : ι → ℝ) (f Q : ℝ) (S : Finset ι) :
    minEdgeSubgraphVehicles μ f Q S (edgeSetOf S) = minVehicles μ f Q S := by
  rw [minEdgeSubgraphVehicles_def, minVehicles_def]; congr 2; ext m
  refine ⟨fun ⟨π, hπ, _⟩ ↦ ⟨π, hπ⟩, fun ⟨π, hπ⟩ ↦ ⟨π, hπ, fun p hp ↦ ?_⟩⟩
  exact Finset.Subset.trans (pathEdges_subset_edgeSetOf (hπ.2.1 p hp).2.1)
    (edgeSetOf_mono fun i hi ↦ (hπ.2.2.2 i).mpr ⟨p, hp, hi⟩)

lemma minEdgeSubgraphVehicles_anti_edges {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι}
    {E₁ E₂ : Finset (Sym2 (Option ι))} (hE : E₁ ⊆ E₂) (hS : ∀ i ∈ S, μ i ≤ f * Q) :
    minEdgeSubgraphVehicles μ f Q S E₂ ≤ minEdgeSubgraphVehicles μ f Q S E₁ :=
  let ⟨_, hπ, hπE⟩ := exists_isPathPartition_minEdgeSubgraphVehicles E₁ hS
  minEdgeSubgraphVehicles_le_of_isPathPartition hπ fun p hp ↦ (hπE p hp).trans hE

lemma ceil_div_le_minEdgeSubgraphVehicles {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι}
    (E_S : Finset (Sym2 (Option ι))) (hfQ : 0 < f * Q) (hS : ∀ i ∈ S, μ i ≤ f * Q) :
    Nat.ceil ((∑ i ∈ S, μ i) / (f * Q)) ≤ minEdgeSubgraphVehicles μ f Q S E_S :=
  le_trans (ceil_div_le_minVehicles hfQ hS) (minVehicles_le_minEdgeSubgraphVehicles E_S hS)

/-- Validity specification for an S-cut parameter pair `(mS, LS)` on customer subset `S`:
`1 ≤ mS ≤ minVehicles μ f Q S` and `0 ≤ LS ≤ minRecoursePartition Qfn μ f Q S mS`. -/
@[expose]
def IsValidSCutSpec (Qfn : List ι → ℝ) (μ : ι → ℝ) (f Q : ℝ)
    (S : Finset ι) (mS : ℕ) (LS : ℝ) : Prop :=
  1 ≤ mS ∧ mS ≤ minVehicles μ f Q S ∧ 0 ≤ LS ∧
    (LS : WithTop ℝ) ≤ minRecoursePartition Qfn μ f Q S mS

lemma isValidSCutSpec_def (Qfn : List ι → ℝ) (μ : ι → ℝ) (f Q : ℝ) (S : Finset ι)
    (mS : ℕ) (LS : ℝ) :
    IsValidSCutSpec Qfn μ f Q S mS LS ↔
      1 ≤ mS ∧ mS ≤ minVehicles μ f Q S ∧ 0 ≤ LS ∧
        (LS : WithTop ℝ) ≤ minRecoursePartition Qfn μ f Q S mS := Iff.rfl

/-- Validity specification for an E-cut parameter tuple `(E_S, mES, LES)` on customer subset `S`:
`E_S ⊆ edgeSetOf S`, `1 ≤ mES ≤ minEdgeSubgraphVehicles μ f Q S E_S`, and
`0 ≤ LES ≤ minRecoursePartitionEdges Qfn μ f Q S E_S mES`. -/
@[expose]
def IsValidECutSpec (Qfn : List ι → ℝ) (μ : ι → ℝ) (f Q : ℝ)
    (S : Finset ι) (E_S : Finset (Sym2 (Option ι))) (mES : ℕ) (LES : ℝ) : Prop :=
  E_S ⊆ edgeSetOf S ∧ 1 ≤ mES ∧ mES ≤ minEdgeSubgraphVehicles μ f Q S E_S ∧ 0 ≤ LES ∧
    (LES : WithTop ℝ) ≤ minRecoursePartitionEdges Qfn μ f Q S E_S mES

lemma isValidECutSpec_def (Qfn : List ι → ℝ) (μ : ι → ℝ) (f Q : ℝ) (S : Finset ι)
    (E_S : Finset (Sym2 (Option ι))) (mES : ℕ) (LES : ℝ) :
    IsValidECutSpec Qfn μ f Q S E_S mES LES ↔
      E_S ⊆ edgeSetOf S ∧ 1 ≤ mES ∧ mES ≤ minEdgeSubgraphVehicles μ f Q S E_S ∧ 0 ≤ LES ∧
        (LES : WithTop ℝ) ≤ minRecoursePartitionEdges Qfn μ f Q S E_S mES := Iff.rfl

/-- Feasibility predicate for the DL-shaped master problem MP: `(x, z)` is first-stage feasible,
`θ` satisfies all P-cuts for feasible paths, all S-cuts in `S_fam`, and `0 ≤ θ i`. -/
@[expose]
def DLMasterFeasible [Fintype ι] (μ : ι → ℝ) (f Q : ℝ) (M : Finset ℕ) (Qfn : List ι → ℝ)
    (S_fam : Finset (Finset ι)) (mS : Finset ι → ℕ) (LS : Finset ι → ℝ)
    (x : Sym2 (Option ι) → ℝ) (z : ℕ → ℝ) (θ : ι → ℝ) : Prop :=
  IsFirstStageFeasible μ f Q M x z ∧
    (∀ p : List ι, IsFeasiblePath μ f Q p → SatisfiesPCut Qfn p x θ) ∧
    (∀ S ∈ S_fam, SatisfiesSCut S (mS S) (LS S) x θ) ∧
    (∀ i : ι, 0 ≤ θ i)

lemma dlMasterFeasible_def [Fintype ι] (μ : ι → ℝ) (f Q : ℝ) (M : Finset ℕ) (Qfn : List ι → ℝ)
    (S_fam : Finset (Finset ι)) (mS : Finset ι → ℕ) (LS : Finset ι → ℝ)
    (x : Sym2 (Option ι) → ℝ) (z : ℕ → ℝ) (θ : ι → ℝ) :
    DLMasterFeasible μ f Q M Qfn S_fam mS LS x z θ ↔
      IsFirstStageFeasible μ f Q M x z ∧
        (∀ p : List ι, IsFeasiblePath μ f Q p → SatisfiesPCut Qfn p x θ) ∧
        (∀ S ∈ S_fam, SatisfiesSCut S (mS S) (LS S) x θ) ∧
        (∀ i : ι, 0 ≤ θ i) := Iff.rfl

/-- Validity of the DL-shaped master reformulation MP: for every first-stage feasible `(x, z)`
and every corresponding route partition `π` (`m ∈ M`, `z m = 1`, `x = partitionEdgeFlow π`),
any MP-feasible `θ` bounds the recourse sum below and some MP-feasible `θ` attains equality. -/
@[expose]
def IsValidDLReformulation [Fintype ι] (μ : ι → ℝ) (f Q : ℝ) (M : Finset ℕ)
    (Qfn : List ι → ℝ) (S_fam : Finset (Finset ι)) (mS : Finset ι → ℕ)
    (LS : Finset ι → ℝ) : Prop :=
  ∀ (x : Sym2 (Option ι) → ℝ) (z : ℕ → ℝ), IsFirstStageFeasible μ f Q M x z →
    ∀ (m : ℕ) (π : Finset (List ι)),
      m ∈ M → z m = 1 → IsPathPartition μ f Q Finset.univ m π →
      (∀ e, x e = partitionEdgeFlow π e) →
      (∀ θ : ι → ℝ, DLMasterFeasible μ f Q M Qfn S_fam mS LS x z θ →
        ∑ p ∈ π, Qfn p ≤ ∑ i : ι, θ i) ∧
      (∃ θ : ι → ℝ, DLMasterFeasible μ f Q M Qfn S_fam mS LS x z θ ∧
        ∑ i : ι, θ i = ∑ p ∈ π, Qfn p)

lemma isValidDLReformulation_def [Fintype ι] (μ : ι → ℝ) (f Q : ℝ) (M : Finset ℕ)
    (Qfn : List ι → ℝ) (S_fam : Finset (Finset ι)) (mS : Finset ι → ℕ) (LS : Finset ι → ℝ) :
    IsValidDLReformulation μ f Q M Qfn S_fam mS LS ↔
      ∀ (x : Sym2 (Option ι) → ℝ) (z : ℕ → ℝ), IsFirstStageFeasible μ f Q M x z →
        ∀ (m : ℕ) (π : Finset (List ι)),
          m ∈ M → z m = 1 → IsPathPartition μ f Q Finset.univ m π →
          (∀ e, x e = partitionEdgeFlow π e) →
          (∀ θ : ι → ℝ, DLMasterFeasible μ f Q M Qfn S_fam mS LS x z θ →
            ∑ p ∈ π, Qfn p ≤ ∑ i : ι, θ i) ∧
          (∃ θ : ι → ℝ, DLMasterFeasible μ f Q M Qfn S_fam mS LS x z θ ∧
            ∑ i : ι, θ i = ∑ p ∈ π, Qfn p) := Iff.rfl

end MasterProblem

/-! ### 3. Incremental recourse allocation and validity of DL-shaped MP -/

section ValidityTheorem

variable {ι : Type*}

/-- Incremental recourse allocation `θ_i` for a path partition `π` and recourse function `Qfn`:
at index `k` along the route `p ∈ π` visiting `i`, sets `θ_i = Qfn (p.take 1)` if `k = 0` and
`Qfn (p.take (k + 1)) - Qfn (p.take k)` if `k > 0`. -/
@[expose]
noncomputable def incrementalTheta (π : Finset (List ι)) (Qfn : List ι → ℝ) (i : ι) : ℝ :=
  let _ : DecidableEq ι := Classical.decEq ι
  if h : ∃ p ∈ π, i ∈ p then
    let p := Classical.choose h
    let k := p.idxOf i
    if k = 0 then Qfn (p.take 1) else Qfn (p.take (k + 1)) - Qfn (p.take k)
  else 0

lemma incrementalTheta_def (π : Finset (List ι)) (Qfn : List ι → ℝ) (i : ι) :
    incrementalTheta π Qfn i =
      let _ : DecidableEq ι := Classical.decEq ι
      if h : ∃ p ∈ π, i ∈ p then
        let p := Classical.choose h
        let k := p.idxOf i
        if k = 0 then Qfn (p.take 1) else Qfn (p.take (k + 1)) - Qfn (p.take k)
      else 0 :=
  rfl

private def pathIncremental (Qfn : List ι → ℝ) (p : List ι) (k : ℕ) : ℝ :=
  if k = 0 then Qfn (p.take 1) else Qfn (p.take (k + 1)) - Qfn (p.take k)

private lemma idxOf_getElem_of_nodup [DecidableEq ι] {p : List ι} (hp : p.Nodup) {k : ℕ}
    (hk : k < p.length) : p.idxOf (p[k]) = k := by
  have hlt : p.idxOf (p[k]) < p.length := List.idxOf_lt_length_of_mem (List.getElem_mem hk)
  exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hp)
    (a₁ := ⟨p.idxOf (p[k]), hlt⟩) (a₂ := ⟨k, hk⟩) (List.getElem_idxOf hlt))

private lemma incrementalTheta_eq_of_mem [DecidableEq ι] {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι}
    {m : ℕ} {π : Finset (List ι)} (hπ : IsPathPartition μ f Q S m π) {Qfn : List ι → ℝ}
    {p : List ι} (hp : p ∈ π) {i : ι} (hi : i ∈ p) :
    incrementalTheta π Qfn i = pathIncremental Qfn p (p.idxOf i) := by
  have hdec : Classical.decEq ι = ‹DecidableEq ι› := Subsingleton.elim _ _
  rw [incrementalTheta_def]
  have hrew : (let _ : DecidableEq ι := Classical.decEq ι
      if h : ∃ q ∈ π, i ∈ q then
        let q := Classical.choose h; let k := q.idxOf i
        if k = 0 then Qfn (q.take 1) else Qfn (q.take (k + 1)) - Qfn (q.take k)
      else 0) =
      if h : ∃ q ∈ π, i ∈ q then pathIncremental Qfn (Classical.choose h)
        ((Classical.choose h).idxOf i) else 0 := by rw [hdec]; rfl
  rw [hrew]
  split_ifs with hex
  · generalize hq_eq : Classical.choose hex = q
    have hq_mem : q ∈ π := hq_eq ▸ (Classical.choose_spec hex).1
    have hiq : i ∈ q := hq_eq ▸ (Classical.choose_spec hex).2
    have hpeq : q = p := by
      by_contra hne
      exact Finset.disjoint_left.mp (hπ.2.2.1 hq_mem hp hne)
        (mem_pathNodes_iff.mpr hiq) (mem_pathNodes_iff.mpr hi)
    subst hpeq; rfl
  · exact absurd ⟨p, hp, hi⟩ hex

private lemma incrementalTheta_nonneg {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) {f Q : ℝ} {S : Finset ι}
    {m : ℕ} {π : Finset (List ι)} (hπ : IsPathPartition μ f Q S m π) {Qfn : List ι → ℝ}
    (hQ_nonneg : ∀ p, IsFeasiblePath μ f Q p → 0 ≤ Qfn p)
    (hsup : IsSuperadditive μ f Q Qfn) (i : ι) :
    0 ≤ incrementalTheta π Qfn i := by
  classical
  rw [incrementalTheta_def]; dsimp only
  by_cases hex : ∃ p ∈ π, i ∈ p
  · simp only [hex, ↓reduceDIte]
    set p := Classical.choose hex; set k := p.idxOf i
    have hp_feas : IsFeasiblePath μ f Q p := hπ.2.1 p (Classical.choose_spec hex).1
    have hk_lt : k < p.length := List.idxOf_lt_length_of_mem (Classical.choose_spec hex).2
    split_ifs with hk0
    · exact hQ_nonneg (p.take 1) (isFeasiblePath_of_sublist hμ (fun he ↦ by
        have hlen := congrArg List.length he
        simp only [List.length_take, List.length_nil] at hlen; omega)
        (List.take_sublist 1 p) hp_feas)
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have htake_succ := List.take_succ_eq_append_getElem hk_lt
      have h1 := isFeasiblePath_of_sublist hμ (fun he ↦ by
        have hlen := congrArg List.length he
        simp only [List.length_take, List.length_nil] at hlen; omega)
        (List.take_sublist k p) hp_feas
      have h2 := isFeasiblePath_of_sublist hμ (List.cons_ne_nil _ _)
        (List.singleton_sublist.mpr (List.getElem_mem hk_lt)) hp_feas
      have h12 : IsFeasiblePath μ f Q (p.take k ++ [p[k]]) := by
        rw [← htake_succ]
        exact isFeasiblePath_of_sublist hμ
          (by rw [htake_succ]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _))
          (List.take_sublist (k + 1) p) hp_feas
      linarith [hsup (p.take k) [p[k]] h1 h2 h12, hQ_nonneg [p[k]] h2,
        show Qfn (p.take (k + 1)) = Qfn (p.take k ++ [p[k]]) from congrArg Qfn htake_succ]
  · simp only [hex, ↓reduceDIte, le_rfl]

private lemma sum_range_pathIncremental_zero (Qfn : List ι → ℝ) (p : List ι) {n : ℕ}
    (hn : 0 < n) : ∑ k ∈ Finset.range n, pathIncremental Qfn p k = Qfn (p.take n) := by
  cases n with
  | zero => exact absurd rfl hn.ne'
  | succ m =>
    rw [Finset.sum_range_succ']
    have hsucc : ∀ k ∈ Finset.range m, pathIncremental Qfn p (k + 1) =
        Qfn (p.take (k + 1 + 1)) - Qfn (p.take (k + 1)) := fun _ _ ↦ by simp [pathIncremental]
    rw [show pathIncremental Qfn p 0 = Qfn (p.take 1) by simp [pathIncremental],
      Finset.sum_congr rfl hsucc, Finset.sum_range_sub (fun k ↦ Qfn (p.take (k + 1))) m]; ring

private lemma sum_range_pathIncremental_pos (Qfn : List ι → ℝ) (p : List ι) {a : ℕ}
    (ha : 0 < a) (n : ℕ) :
    ∑ k ∈ Finset.range n, pathIncremental Qfn p (a + k) =
      Qfn (p.take (a + n)) - Qfn (p.take a) := by
  have hterm : ∀ k ∈ Finset.range n, pathIncremental Qfn p (a + k) =
      Qfn (p.take (a + (k + 1))) - Qfn (p.take (a + k)) := fun k _ ↦ by
    rw [pathIncremental]; split_ifs with h <;> [omega; rw [Nat.add_assoc]]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (fun k ↦ Qfn (p.take (a + k))) n,
    Nat.add_zero]

private lemma sum_incrementalTheta_infix_eq {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι} {m : ℕ}
    {π : Finset (List ι)} (hπ : IsPathPartition μ f Q S m π) (Qfn : List ι → ℝ) {p : List ι}
    (hp : p ∈ π) {l q r : List ι} (hq : q ≠ []) (heq : l ++ q ++ r = p) :
    ∑ i ∈ pathNodes q, incrementalTheta π Qfn i =
      if l = [] then Qfn q else Qfn (l ++ q) - Qfn l := by
  classical
  have hp_nodup : p.Nodup := (hπ.2.1 p hp).2.1
  have hq_nodup : q.Nodup :=
    hp_nodup.sublist (heq ▸ (show q <:+: l ++ q ++ r from ⟨l, r, rfl⟩).sublist)
  have hinj : Function.Injective (fun j : Fin q.length ↦ q[j]) := fun j₁ j₂ h ↦
    Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hq_nodup) h))
  have himg : Finset.univ.image (fun j : Fin q.length ↦ q[j]) = pathNodes q := by
    ext x; rw [Finset.mem_image, mem_pathNodes_iff, List.mem_iff_getElem]
    exact ⟨fun ⟨j, _, h⟩ ↦ ⟨j.1, j.isLt, h⟩, fun ⟨k, hk, h⟩ ↦ ⟨⟨k, hk⟩, Finset.mem_univ _, h⟩⟩
  rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]
  have hterm : ∀ j : Fin q.length,
      incrementalTheta π Qfn (q[j]) = pathIncremental Qfn p (l.length + j.1) := fun j ↦ by
    have hidx_lt : l.length + j.1 < p.length := by
      rw [← heq, List.length_append, List.length_append]; omega
    have hp_eq : l ++ (q ++ r) = p := by simpa [List.append_assoc] using heq
    have hidx_app : l.length + j.1 < (l ++ (q ++ r)).length := hp_eq ▸ hidx_lt
    have hget : q[j] = p[l.length + j.1] := by
      have h1 : (l ++ (q ++ r))[l.length + j.1]'hidx_app = (q ++ r)[j.1] := by
        rw [List.getElem_append_right (Nat.le_add_right l.length j.1)]
        simp only [Nat.add_sub_cancel_left]
      exact (List.getElem_append_left j.isLt).symm.trans (h1.symm.trans (by simp_rw [hp_eq]))
    rw [incrementalTheta_eq_of_mem hπ hp (hget ▸ List.getElem_mem hidx_lt), hget,
      idxOf_getElem_of_nodup hp_nodup hidx_lt]
  simp_rw [hterm, Fin.sum_univ_eq_sum_range (fun k ↦ pathIncremental Qfn p (l.length + k))]
  have htake_lq : p.take (l.length + q.length) = l ++ q := by
    rw [← heq, List.take_append, List.take_of_length_le (by simp)]; simp
  split_ifs with hl
  · subst hl; simp only [List.length_nil, zero_add, List.nil_append] at htake_lq ⊢
    rw [sum_range_pathIncremental_zero Qfn p (List.length_pos_iff.mpr hq), htake_lq]
  · have htake_l : p.take l.length = l := by
      have hp_eq : l ++ (q ++ r) = p := by simpa [List.append_assoc] using heq
      rw [← hp_eq, List.take_append, List.take_of_length_le le_rfl]; simp
    rw [sum_range_pathIncremental_pos Qfn p (List.length_pos_iff.mpr hl) q.length,
      htake_lq, htake_l]

private lemma sum_incrementalTheta_univ_eq [Fintype ι] {μ : ι → ℝ} {f Q : ℝ} {m : ℕ}
    {π : Finset (List ι)} (hπ : IsPathPartition μ f Q Finset.univ m π) (Qfn : List ι → ℝ) :
    ∑ i : ι, incrementalTheta π Qfn i = ∑ p ∈ π, Qfn p := by
  classical
  rw [← biUnion_eq_of_isPathPartition hπ, Finset.sum_biUnion hπ.2.2.1]
  exact Finset.sum_congr rfl fun p hp ↦ by
    simpa using sum_incrementalTheta_infix_eq hπ Qfn hp (hπ.2.1 p hp).1 (l := []) (q := p)
      (r := []) (by simp)

private lemma le_sum_incrementalTheta_of_infix {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) {f Q : ℝ}
    {S : Finset ι} {m : ℕ} {π : Finset (List ι)} (hπ : IsPathPartition μ f Q S m π)
    {Qfn : List ι → ℝ} (hsup : IsSuperadditive μ f Q Qfn) {p q : List ι} (hp : p ∈ π)
    (hq : q ≠ []) (hinf : q <:+: p) :
    Qfn q ≤ ∑ i ∈ pathNodes q, incrementalTheta π Qfn i := by
  rcases hinf with ⟨l, r, heq⟩
  rw [sum_incrementalTheta_infix_eq hπ Qfn hp hq heq]; split_ifs with hl
  · exact le_rfl
  · have hp_feas := hπ.2.1 p hp
    have hp_eq : l ++ (q ++ r) = p := by simpa [List.append_assoc] using heq
    linarith [hsup l q (isFeasiblePath_of_sublist hμ hl
      (hp_eq ▸ List.sublist_append_left l (q ++ r)) hp_feas)
      (isFeasiblePath_of_infix hμ hq ⟨l, r, heq⟩ hp_feas)
      (isFeasiblePath_of_sublist hμ (List.append_ne_nil_of_left_ne_nil hl q)
        (heq ▸ List.sublist_append_left (l ++ q) r) hp_feas)]

private lemma pathFlow_congr {x₁ x₂ : Sym2 (Option ι) → ℝ} (hx : ∀ e, x₁ e = x₂ e)
    (p : List ι) : pathFlow x₁ p = pathFlow x₂ p := by
  induction p with
  | nil => simp [pathFlow_nil]
  | cons a tail ih => cases tail with
    | nil => simp [pathFlow_singleton]
    | cons b rest => rw [pathFlow_cons_cons, pathFlow_cons_cons, hx, ih]

lemma minRecoursePartitionEdges_le_of_isPathPartition [Finite ι] {Qfn : List ι → ℝ}
    {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι} {E_S : Finset (Sym2 (Option ι))} {m : ℕ}
    {π : Finset (List ι)} (hπ : IsPathPartition μ f Q S m π)
    (hE : ∀ p ∈ π, pathEdges p ⊆ E_S) :
    minRecoursePartitionEdges Qfn μ f Q S E_S m ≤ ((∑ p ∈ π, Qfn p : ℝ) : WithTop ℝ) := by
  have hfin := (finite_isPathPartition (ι := ι) μ f Q S m).subset
    (fun _ h ↦ h.1 : {π' | IsPathPartition μ f Q S m π' ∧ ∀ p ∈ π', pathEdges p ⊆ E_S} ⊆ _)
  obtain ⟨π₀, _, hmin⟩ := Set.exists_min_image _ (fun π' ↦ ∑ p ∈ π', Qfn p) hfin ⟨π, hπ, hE⟩
  rw [minRecoursePartitionEdges_def]
  exact csInf_le ⟨((∑ p ∈ π₀, Qfn p : ℝ) : WithTop ℝ), by
    rintro _ ⟨π', hπ', rfl⟩; exact WithTop.coe_le_coe.mpr (hmin π' hπ')⟩ ⟨π, ⟨hπ, hE⟩, rfl⟩

lemma le_minRecoursePartitionEdges_iff [Finite ι] {Qfn : List ι → ℝ} {μ : ι → ℝ} {f Q : ℝ}
    {S : Finset ι} {E_S : Finset (Sym2 (Option ι))} {m : ℕ} {L : WithTop ℝ}
    (hne : ∃ π, IsPathPartition μ f Q S m π ∧ ∀ p ∈ π, pathEdges p ⊆ E_S) :
    L ≤ minRecoursePartitionEdges Qfn μ f Q S E_S m ↔
      ∀ π : Finset (List ι), IsPathPartition μ f Q S m π → (∀ p ∈ π, pathEdges p ⊆ E_S) →
        L ≤ ((∑ p ∈ π, Qfn p : ℝ) : WithTop ℝ) := by
  rcases hne with ⟨π₀, hπ₀, hE₀⟩
  have hne_set : ((fun π : Finset (List ι) ↦ ((∑ p ∈ π, Qfn p : ℝ) : WithTop ℝ)) ''
      {π : Finset (List ι) | IsPathPartition μ f Q S m π ∧ ∀ p ∈ π, pathEdges p ⊆ E_S}).Nonempty :=
    ⟨_, π₀, ⟨hπ₀, hE₀⟩, rfl⟩
  constructor
  · intro hL π hπ hE
    exact le_trans hL (minRecoursePartitionEdges_le_of_isPathPartition hπ hE)
  · intro hforall
    rw [minRecoursePartitionEdges_def]
    exact le_csInf hne_set (by rintro _ ⟨π, ⟨hπ, hE⟩, rfl⟩; exact hforall π hπ hE)

private lemma satisfiesECut_of_infix_bound [Fintype ι] {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) {f Q : ℝ}
    {Qfn : List ι → ℝ} {m : ℕ} {π : Finset (List ι)}
    (hπ : IsPathPartition μ f Q Finset.univ m π) {θ : ι → ℝ} (hθ_nonneg : ∀ i, 0 ≤ θ i)
    (hinfix : ∀ p q : List ι, p ∈ π → q ≠ [] → q <:+: p → IsFeasiblePath μ f Q q →
      Qfn q ≤ ∑ i ∈ pathNodes q, θ i)
    {S : Finset ι} {E_S : Finset (Sym2 (Option ι))} {mES : ℕ} {LES : ℝ}
    (hspec : IsValidECutSpec Qfn μ f Q S E_S mES LES) :
    SatisfiesECut E_S S mES LES (partitionEdgeFlow π) θ := by
  classical
  rcases hspec with ⟨hES_sub, _, hmES_le, hLES_nonneg, hLES_bound⟩
  obtain ⟨k, σ, hσ, hσ_inf, hflow⟩ := exists_subpath_partition_of_edgeSubset hμ hπ hES_sub
  rw [satisfiesECut_def, hflow, show (S.card : ℝ) - k - S.card + mES + 1 = mES - k + 1 by ring]
  by_cases hmk : mES < k
  · have hnonpos : (mES : ℝ) - (k : ℝ) + 1 ≤ 0 := by
      have hk_ge : (mES : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hmk
      linarith
    linarith [mul_nonpos_of_nonneg_of_nonpos hLES_nonneg hnonpos,
      Finset.sum_nonneg (s := S) fun i _ ↦ hθ_nonneg i]
  · have hkeq : k = mES := le_antisymm (Nat.le_of_not_lt hmk) (le_trans hmES_le
      (minEdgeSubgraphVehicles_le_of_isPathPartition hσ fun q hq ↦ by
        rcases hσ_inf q hq with ⟨_, _, _, hE⟩; exact hE))
    subst hkeq; rw [show (k : ℝ) - k + 1 = 1 by ring, mul_one]
    let orient : List ι → List ι := fun q ↦ if ∃ p ∈ π, q <:+: p then q else q.reverse
    have horient_inf : ∀ q ∈ σ, ∃ p ∈ π, orient q <:+: p := fun q hq ↦ by
      dsimp only [orient]; split_ifs with hfwd
      · exact hfwd
      · rcases hσ_inf q hq with ⟨p, hp, h1 | h2, _⟩
        · exact absurd ⟨p, hp, h1⟩ hfwd
        · exact ⟨p, hp, h2⟩
    have horient_nodes : ∀ q, pathNodes (orient q) = pathNodes q := fun q ↦ by
      dsimp only [orient]; split_ifs <;> simp [pathNodes_reverse]
    have horient_inj : Set.InjOn orient (σ : Set (List ι)) := fun q₁ hq₁ q₂ hq₂ heq ↦ by
      have hnodes : pathNodes q₁ = pathNodes q₂ := by
        rw [← horient_nodes q₁, ← horient_nodes q₂, heq]
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil q₁ (hσ.2.1 q₁ hq₁).1
      by_contra hne
      exact Finset.disjoint_left.mp (hσ.2.2.1 hq₁ hq₂ hne)
        (mem_pathNodes_iff.mpr ha) (hnodes ▸ mem_pathNodes_iff.mpr ha)
    let σ' : Finset (List ι) := σ.image orient
    have hσ' : IsPathPartition μ f Q S k σ' := by
      refine ⟨(Finset.card_image_of_injOn horient_inj).trans hσ.1, fun q' hq' ↦ ?_,
        fun q₁' hq₁' q₂' hq₂' hne ↦ ?_, fun i ↦ ?_⟩
      · rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩; dsimp only [orient]; split_ifs
        · exact hσ.2.1 q hq
        · exact isFeasiblePath_reverse (hσ.2.1 q hq)
      · rw [Finset.mem_coe, Finset.mem_image] at hq₁' hq₂'
        rcases hq₁' with ⟨q₁, hq₁, rfl⟩; rcases hq₂' with ⟨q₂, hq₂, rfl⟩
        rw [horient_nodes, horient_nodes]
        exact hσ.2.2.1 hq₁ hq₂ (fun h ↦ hne (congrArg orient h))
      · rw [hσ.2.2.2 i]
        refine ⟨fun ⟨q, hq, hiq⟩ ↦ ⟨orient q, Finset.mem_image_of_mem _ hq,
          (horient_nodes q).symm ▸ hiq⟩, fun ⟨q', hq', hiq'⟩ ↦ ?_⟩
        rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩; exact ⟨q, hq, horient_nodes q ▸ hiq'⟩
    have hσ'E : ∀ q' ∈ σ', pathEdges q' ⊆ E_S := fun q' hq' ↦ by
      rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
      have hpe : pathEdges (orient q) = pathEdges q := by
        dsimp only [orient]; split_ifs <;> simp [pathEdges_reverse]
      rw [hpe]; rcases hσ_inf q hq with ⟨_, _, _, hE⟩; exact hE
    have hLES_sum : LES ≤ ∑ q' ∈ σ', Qfn q' := WithTop.coe_le_coe.mp
      (le_trans hLES_bound (minRecoursePartitionEdges_le_of_isPathPartition hσ' hσ'E))
    have hsum_theta : ∑ q' ∈ σ', Qfn q' ≤ ∑ i ∈ S, θ i := by
      rw [← biUnion_eq_of_isPathPartition hσ', Finset.sum_biUnion hσ'.2.2.1]
      refine Finset.sum_le_sum fun q' hq' ↦ ?_
      rcases Finset.mem_image.mp hq' with ⟨q, hq, rfl⟩
      rcases horient_inf q hq with ⟨p, hp, hinf⟩
      exact hinfix p (orient q) hp (hσ'.2.1 _ hq').1 hinf (hσ'.2.1 _ hq')
    exact le_trans hLES_sum hsum_theta

/-- **Validity of E-cuts**: under superadditivity and nonnegativity of `Qfn` on feasible paths,
the incremental allocation `incrementalTheta π Qfn` satisfies every valid E-cut at
`partitionEdgeFlow π`. -/
theorem incrementalTheta_satisfiesECut [Fintype ι] {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) {f Q : ℝ}
    {Qfn : List ι → ℝ} (hQ_nonneg : ∀ p, IsFeasiblePath μ f Q p → 0 ≤ Qfn p)
    (hsup : IsSuperadditive μ f Q Qfn) {m : ℕ} {π : Finset (List ι)}
    (hπ : IsPathPartition μ f Q Finset.univ m π) {S : Finset ι}
    {E_S : Finset (Sym2 (Option ι))} {mES : ℕ} {LES : ℝ}
    (hspec : IsValidECutSpec Qfn μ f Q S E_S mES LES) :
    SatisfiesECut E_S S mES LES (partitionEdgeFlow π) (incrementalTheta π Qfn) :=
  satisfiesECut_of_infix_bound hμ hπ (incrementalTheta_nonneg hμ hπ hQ_nonneg hsup)
    (fun _ _ hp hq hinf _ ↦ le_sum_incrementalTheta_of_infix hμ hπ hsup hp hq hinf) hspec

/-- Any nonnegative `θ` satisfying all feasible P-cuts at `partitionEdgeFlow π` satisfies every
valid E-cut (`IsValidECutSpec`). -/
theorem satisfiesECut_of_satisfiesPCut [Fintype ι] {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) {f Q : ℝ}
    {Qfn : List ι → ℝ} {m : ℕ} {π : Finset (List ι)}
    (hπ : IsPathPartition μ f Q Finset.univ m π) {θ : ι → ℝ} (hθ_nonneg : ∀ i, 0 ≤ θ i)
    (hP : ∀ p : List ι, IsFeasiblePath μ f Q p → SatisfiesPCut Qfn p (partitionEdgeFlow π) θ)
    {S : Finset ι} {E_S : Finset (Sym2 (Option ι))} {mES : ℕ} {LES : ℝ}
    (hspec : IsValidECutSpec Qfn μ f Q S E_S mES LES) :
    SatisfiesECut E_S S mES LES (partitionEdgeFlow π) θ :=
  satisfiesECut_of_infix_bound hμ hπ hθ_nonneg (fun p q hp _ hinf hq ↦ by
    have hpcut := hP q hq
    rw [satisfiesPCut_def,
      pathFlow_partitionEdgeFlow_eq_of_infix hπ hq.1 hq.2.1 ⟨p, hp, Or.inl hinf⟩,
      pathNodes_card_eq_length hq.2.1] at hpcut
    linarith) hspec

/-- **E-cuts generalize S-cuts**: restricting an E-cut specification and inequality to the
complete customer edge set `edgeSetOf S` recovers `IsValidSCutSpec` and `SatisfiesSCut`. -/
theorem eCut_eq_sCut_of_edgeSetOf (Qfn : List ι → ℝ) (μ : ι → ℝ) (f Q : ℝ)
    (S : Finset ι) (mES : ℕ) (LES : ℝ) (x : Sym2 (Option ι) → ℝ) (θ : ι → ℝ) :
    (IsValidECutSpec Qfn μ f Q S (edgeSetOf S) mES LES ↔
        IsValidSCutSpec Qfn μ f Q S mES LES) ∧
      (SatisfiesECut (edgeSetOf S) S mES LES x θ ↔ SatisfiesSCut S mES LES x θ) := by
  refine ⟨?_, Iff.rfl⟩
  rw [isValidECutSpec_def, isValidSCutSpec_def, minEdgeSubgraphVehicles_eq_minVehicles,
    minRecoursePartitionEdges_eq_minRecoursePartition]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨Finset.Subset.refl _, h⟩⟩

private lemma incrementalTheta_nonneg_of_local {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) {f Q : ℝ}
    {S : Finset ι} {m : ℕ} {π : Finset (List ι)} (hπ : IsPathPartition μ f Q S m π)
    {Qfn : List ι → ℝ} (hQ_nonneg : ∀ p, IsFeasiblePath μ f Q p → 0 ≤ Qfn p)
    (hsup_loc : ∀ r ∈ π, ∀ p₁ p₂ : List ι, p₁ ≠ [] → p₂ ≠ [] → p₁ ++ p₂ <:+: r →
      Qfn p₁ + Qfn p₂ ≤ Qfn (p₁ ++ p₂)) (i : ι) :
    0 ≤ incrementalTheta π Qfn i := by
  classical
  rw [incrementalTheta_def]; dsimp only
  by_cases hex : ∃ p ∈ π, i ∈ p
  · simp only [hex, ↓reduceDIte]
    set p := Classical.choose hex; set k := p.idxOf i
    have hp_mem : p ∈ π := (Classical.choose_spec hex).1
    have hp_feas : IsFeasiblePath μ f Q p := hπ.2.1 p hp_mem
    have hk_lt : k < p.length := List.idxOf_lt_length_of_mem (Classical.choose_spec hex).2
    split_ifs with hk0
    · exact hQ_nonneg (p.take 1) (isFeasiblePath_of_sublist hμ (fun he ↦ by
        have hlen := congrArg List.length he
        simp only [List.length_take, List.length_nil] at hlen; omega)
        (List.take_sublist 1 p) hp_feas)
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
      have htake_succ := List.take_succ_eq_append_getElem hk_lt
      have h1_ne : p.take k ≠ [] := fun he ↦ by
        have hlen := congrArg List.length he
        simp only [List.length_take, List.length_nil] at hlen; omega
      have h2 : IsFeasiblePath μ f Q [p[k]] := isFeasiblePath_of_sublist hμ (List.cons_ne_nil _ _)
        (List.singleton_sublist.mpr (List.getElem_mem hk_lt)) hp_feas
      have hinf : p.take k ++ [p[k]] <:+: p := by
        rw [← htake_succ]
        exact ⟨[], p.drop (k + 1), by simp⟩
      linarith [hsup_loc p hp_mem (p.take k) [p[k]] h1_ne (List.cons_ne_nil _ _) hinf,
        hQ_nonneg [p[k]] h2,
        show Qfn (p.take (k + 1)) = Qfn (p.take k ++ [p[k]]) from congrArg Qfn htake_succ]
  · simp only [hex, ↓reduceDIte, le_rfl]

private lemma le_sum_incrementalTheta_of_infix_of_local {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι}
    {m : ℕ} {π : Finset (List ι)} (hπ : IsPathPartition μ f Q S m π) {Qfn : List ι → ℝ}
    (hsup_loc : ∀ r ∈ π, ∀ p₁ p₂ : List ι, p₁ ≠ [] → p₂ ≠ [] → p₁ ++ p₂ <:+: r →
      Qfn p₁ + Qfn p₂ ≤ Qfn (p₁ ++ p₂)) {p q : List ι} (hp : p ∈ π) (hq : q ≠ [])
    (hinf : q <:+: p) :
    Qfn q ≤ ∑ i ∈ pathNodes q, incrementalTheta π Qfn i := by
  rcases hinf with ⟨l, r, heq⟩
  rw [sum_incrementalTheta_infix_eq hπ Qfn hp hq heq]; split_ifs with hl
  · exact le_rfl
  · linarith [hsup_loc p hp l q hl hq ⟨[], r, by simpa using heq⟩]

/-- **DL-shaped validity from partition-local superadditivity**: if `Qfn` is nonnegative on feasible
paths, symmetric under path reversal, and superadditive along contiguous subpaths of every route in
every partition `π` with fleet size `m ∈ M`, and all S-cuts in `S_fam` satisfy `IsValidSCutSpec`,
then the DL-shaped master problem MP is a valid reformulation. -/
theorem dlMaster_valid_of_partition_superadditive [Fintype ι] {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {f Q : ℝ} (M : Finset ℕ) {Qfn : List ι → ℝ}
    (hQ_nonneg : ∀ p, IsFeasiblePath μ f Q p → 0 ≤ Qfn p)
    (hrev : ∀ p, Qfn p.reverse = Qfn p)
    (hsup_part : ∀ m ∈ M, ∀ π : Finset (List ι), IsPathPartition μ f Q Finset.univ m π →
      ∀ r ∈ π, ∀ p₁ p₂ : List ι, p₁ ≠ [] → p₂ ≠ [] → p₁ ++ p₂ <:+: r →
        Qfn p₁ + Qfn p₂ ≤ Qfn (p₁ ++ p₂))
    (S_fam : Finset (Finset ι)) (mS : Finset ι → ℕ) (LS : Finset ι → ℝ)
    (hS_spec : ∀ S ∈ S_fam, IsValidSCutSpec Qfn μ f Q S (mS S) (LS S)) :
    IsValidDLReformulation μ f Q M Qfn S_fam mS LS := by
  classical
  rw [isValidDLReformulation_def]
  intro x z hx m π hm _ hπ hx_eq
  have hsup_loc := hsup_part m hm π hπ
  have hθ_nn := incrementalTheta_nonneg_of_local hμ hπ hQ_nonneg hsup_loc
  refine ⟨fun θ hθ ↦ ?_, ?_⟩
  · rw [dlMasterFeasible_def] at hθ
    calc ∑ p ∈ π, Qfn p ≤ ∑ p ∈ π, ∑ i ∈ pathNodes p, θ i := Finset.sum_le_sum fun p hp ↦ by
          have hp_f := hπ.2.1 p hp; have hpc := hθ.2.1 p hp_f
          rw [satisfiesPCut_def, pathFlow_congr hx_eq p,
            pathFlow_partitionEdgeFlow_eq_of_infix hπ hp_f.1 hp_f.2.1
              ⟨p, hp, Or.inl List.infix_rfl⟩,
            pathNodes_card_eq_length hp_f.2.1] at hpc; linarith
      _ = ∑ i : ι, θ i := by
        rw [← biUnion_eq_of_isPathPartition hπ, Finset.sum_biUnion hπ.2.2.1]
  · refine ⟨incrementalTheta π Qfn, ⟨hx, fun p hp ↦ ?_, fun S hS ↦ ?_, hθ_nn⟩,
      sum_incrementalTheta_univ_eq hπ Qfn⟩
    · rw [satisfiesPCut_def, pathFlow_congr hx_eq p]
      by_cases hinf : ∃ q ∈ π, p <:+: q ∨ p.reverse <:+: q
      · rw [pathFlow_partitionEdgeFlow_eq_of_infix hπ hp.1 hp.2.1 hinf,
          pathNodes_card_eq_length hp.2.1, show Qfn p * ((p.length : ℝ) - 1 - p.length + 2) =
            Qfn p by ring]
        rcases hinf with ⟨q, hq, h1 | h2⟩
        · exact le_sum_incrementalTheta_of_infix_of_local hπ hsup_loc hq hp.1 h1
        · have hle := le_sum_incrementalTheta_of_infix_of_local hπ hsup_loc hq
            (List.reverse_ne_nil_iff.mpr hp.1) h2
          rwa [hrev, pathNodes_reverse] at hle
      · have hle2 := pathFlow_partitionEdgeFlow_le_sub_two_of_not_infix hπ hp.1 hp.2.1 hinf
        rw [pathNodes_card_eq_length hp.2.1]
        linarith [mul_nonpos_of_nonneg_of_nonpos (hQ_nonneg p hp) (by linarith :
            pathFlow (partitionEdgeFlow π) p - (p.length : ℝ) + 2 ≤ 0),
          Finset.sum_nonneg (s := pathNodes p) fun i _ ↦ hθ_nn i]
    · have hE_spec := (eCut_eq_sCut_of_edgeSetOf Qfn μ f Q S (mS S) (LS S) x
        (incrementalTheta π Qfn)).1.mpr (hS_spec S hS)
      have hE_cut := satisfiesECut_of_infix_bound hμ hπ hθ_nn
        (fun _ _ hp hq hinf _ ↦ le_sum_incrementalTheta_of_infix_of_local hπ hsup_loc hp hq hinf)
        hE_spec
      rw [satisfiesECut_def] at hE_cut; rw [satisfiesSCut_def]; simpa only [hx_eq] using hE_cut

/-- **DL-shaped validity (sufficiency)**: if `Qfn` is nonnegative on feasible paths, symmetric
under path reversal, and superadditive, expected demands are nonnegative, and all S-cuts in
`S_fam` satisfy `IsValidSCutSpec`, then the DL-shaped master problem MP is a valid reformulation.
-/
theorem dlMaster_valid_of_isSuperadditive [Fintype ι] {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {f Q : ℝ} (M : Finset ℕ) {Qfn : List ι → ℝ}
    (hQ_nonneg : ∀ p, IsFeasiblePath μ f Q p → 0 ≤ Qfn p)
    (hrev : ∀ p, Qfn p.reverse = Qfn p) (hsup : IsSuperadditive μ f Q Qfn)
    (S_fam : Finset (Finset ι)) (mS : Finset ι → ℕ) (LS : Finset ι → ℝ)
    (hS_spec : ∀ S ∈ S_fam, IsValidSCutSpec Qfn μ f Q S (mS S) (LS S)) :
    IsValidDLReformulation μ f Q M Qfn S_fam mS LS :=
  dlMaster_valid_of_partition_superadditive hμ M hQ_nonneg hrev
    (fun _ _ _ hπ r hr p₁ p₂ hp₁ hp₂ hinf ↦ by
      have hr_feas := hπ.2.1 r hr
      have h12 : IsFeasiblePath μ f Q (p₁ ++ p₂) :=
        isFeasiblePath_of_infix hμ (List.append_ne_nil_of_left_ne_nil hp₁ p₂) hinf hr_feas
      exact hsup p₁ p₂ (isFeasiblePath_of_sublist hμ hp₁ (List.sublist_append_left p₁ p₂) h12)
        (isFeasiblePath_of_sublist hμ hp₂ (List.sublist_append_right p₁ p₂) h12) h12)
    S_fam mS LS hS_spec

/-- Under strictly positive demands and `0 < f * Q`, every first-stage feasible `(x, z)` admits
a route partition achieving the DL-shaped master objective whenever `Qfn` is nonnegative, symmetric,
and superadditive. -/
theorem firstStageFeasible_dlMaster_optimal [Fintype ι] {μ : ι → ℝ} (hμ : ∀ i, 0 < μ i)
    {f Q : ℝ} (hfQ : 0 < f * Q) {M : Finset ℕ} {Qfn : List ι → ℝ}
    (hQ_nonneg : ∀ p, IsFeasiblePath μ f Q p → 0 ≤ Qfn p)
    (hrev : ∀ p, Qfn p.reverse = Qfn p) (hsup : IsSuperadditive μ f Q Qfn)
    {S_fam : Finset (Finset ι)} {mS : Finset ι → ℕ} {LS : Finset ι → ℝ}
    (hS_spec : ∀ S ∈ S_fam, IsValidSCutSpec Qfn μ f Q S (mS S) (LS S))
    {x : Sym2 (Option ι) → ℝ} {z : ℕ → ℝ} (hx : IsFirstStageFeasible μ f Q M x z) :
    ∃ m ∈ M, ∃ π : Finset (List ι), z m = 1 ∧ IsPathPartition μ f Q Finset.univ m π ∧
      (∀ e, x e = partitionEdgeFlow π e) ∧
      (∀ θ : ι → ℝ, DLMasterFeasible μ f Q M Qfn S_fam mS LS x z θ → ∑ p ∈ π, Qfn p ≤ ∑ i, θ i) ∧
      (∃ θ : ι → ℝ, DLMasterFeasible μ f Q M Qfn S_fam mS LS x z θ ∧ ∑ i, θ i = ∑ p ∈ π, Qfn p) :=
  let ⟨m, hm, π, hzm, hπ, hx_eq⟩ := exists_isPathPartition_of_isFirstStageFeasible hμ hfQ hx
  ⟨m, hm, π, hzm, hπ, hx_eq, dlMaster_valid_of_isSuperadditive (fun i ↦ (hμ i).le) M
    hQ_nonneg hrev hsup S_fam mS LS hS_spec x z hx m π hm hzm hπ hx_eq⟩

/-- **DL-shaped validity (repaired necessity under route-extendability)**: if every feasible path
`p₁` extends to some feasible route partition of `Finset.univ` with fleet size `m ∈ M`, and the
DL-shaped master problem MP is a valid reformulation, then `Qfn` is superadditive. -/
theorem isSuperadditive_of_dlMaster_valid_of_routeExtendable [Fintype ι] {μ : ι → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) {f Q : ℝ} (hfQ : 0 < f * Q) {M : Finset ℕ} {Qfn : List ι → ℝ}
    (hext : ∀ p₁ : List ι, IsFeasiblePath μ f Q p₁ →
      ∃ m ∈ M, ∃ π : Finset (List ι), IsPathPartition μ f Q Finset.univ m π ∧ p₁ ∈ π)
    {S_fam : Finset (Finset ι)} {mS : Finset ι → ℕ} {LS : Finset ι → ℝ}
    (hvalid : IsValidDLReformulation μ f Q M Qfn S_fam mS LS) :
    IsSuperadditive μ f Q Qfn := by
  classical
  rw [isSuperadditive_def]; intro p' p'' hp' hp'' hp₁
  set p₁ := p' ++ p''
  obtain ⟨m, hm, π, hπ, hp₁_mem⟩ := hext p₁ hp₁
  have hx := isFirstStageFeasible_partitionEdgeFlow hμ hfQ hm hπ
  obtain ⟨θ, hθ_feas, hθ_sum⟩ := (hvalid _ _ hx m π hm (partitionFleetIndicator_self m) hπ
    (fun _ ↦ rfl)).2
  rw [dlMasterFeasible_def] at hθ_feas
  have hpcut : ∀ q : List ι, IsFeasiblePath μ f Q q →
      (∃ r ∈ π, q <:+: r ∨ q.reverse <:+: r) → Qfn q ≤ ∑ i ∈ pathNodes q, θ i := by
    intro q hq hinf; have hc := hθ_feas.2.1 q hq
    rw [satisfiesPCut_def, pathFlow_partitionEdgeFlow_eq_of_infix hπ hq.1 hq.2.1 hinf,
      pathNodes_card_eq_length hq.2.1] at hc; linarith
  have hp'_le := hpcut p' hp' ⟨p₁, hp₁_mem, Or.inl ⟨[], p'', by simp [p₁]⟩⟩
  have hp''_le := hpcut p'' hp'' ⟨p₁, hp₁_mem, Or.inl ⟨p', [], by simp [p₁]⟩⟩
  have hdisj : Disjoint (pathNodes p') (pathNodes p'') := Finset.disjoint_left.mpr fun i hi' hi'' ↦
    (List.nodup_append.mp hp₁.2.1).2.2 i (mem_pathNodes_iff.mp hi') i
      (mem_pathNodes_iff.mp hi'') rfl
  have hp₁_le : Qfn p' + Qfn p'' ≤ ∑ i ∈ pathNodes p₁, θ i := by
    rw [pathNodes_append, Finset.sum_union hdisj]; linarith
  have hothers_le : ∑ q ∈ π.erase p₁, Qfn q ≤ ∑ q ∈ π.erase p₁, ∑ i ∈ pathNodes q, θ i :=
    Finset.sum_le_sum fun q hq ↦ hpcut q (hπ.2.1 q (Finset.mem_of_mem_erase hq))
      ⟨q, Finset.mem_of_mem_erase hq, Or.inl List.infix_rfl⟩
  have hsum_theta : ∑ i : ι, θ i =
      (∑ i ∈ pathNodes p₁, θ i) + ∑ q ∈ π.erase p₁, ∑ i ∈ pathNodes q, θ i := by
    rw [show ∑ i : ι, θ i = ∑ q ∈ π, ∑ i ∈ pathNodes q, θ i by
        rw [← biUnion_eq_of_isPathPartition hπ, Finset.sum_biUnion hπ.2.2.1],
      ← Finset.add_sum_erase π (fun q ↦ ∑ i ∈ pathNodes q, θ i) hp₁_mem]
  have hsum_q : ∑ q ∈ π, Qfn q = Qfn p₁ + ∑ q ∈ π.erase p₁, Qfn q :=
    (Finset.add_sum_erase π Qfn hp₁_mem).symm
  linarith

private lemma exists_extension_isPathPartition [Fintype ι] {μ : ι → ℝ} {f Q : ℝ}
    (hcap : ∀ i : ι, μ i ≤ f * Q) {p₁ : List ι} (hp₁ : IsFeasiblePath μ f Q p₁) :
    ∃ π : Finset (List ι), IsPathPartition μ f Q Finset.univ π.card π ∧ p₁ ∈ π := by
  classical
  let R : Finset ι := Finset.univ \ pathNodes p₁
  let π : Finset (List ι) := insert p₁ (R.image fun i ↦ [i])
  refine ⟨π, ⟨rfl, fun q hq ↦ ?_, fun q₁ hq₁ q₂ hq₂ hne ↦ ?_, fun i ↦ ?_⟩,
    Finset.mem_insert_self _ _⟩
  · rcases Finset.mem_insert.mp hq with rfl | hm
    · exact hp₁
    · rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩; exact isFeasiblePath_singleton (hcap i)
  · rw [Finset.mem_coe, Finset.mem_insert] at hq₁ hq₂
    rcases hq₁ with rfl | hm₁ <;> rcases hq₂ with rfl | hm₂
    · exact absurd rfl hne
    · rcases Finset.mem_image.mp hm₂ with ⟨i, hi, rfl⟩
      rw [pathNodes_singleton, Finset.disjoint_singleton_right]; exact (Finset.mem_sdiff.mp hi).2
    · rcases Finset.mem_image.mp hm₁ with ⟨i, hi, rfl⟩
      rw [pathNodes_singleton, Finset.disjoint_singleton_left]; exact (Finset.mem_sdiff.mp hi).2
    · rcases Finset.mem_image.mp hm₁ with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp hm₂ with ⟨i₂, _, rfl⟩
      have hij : i₁ ≠ i₂ := fun h ↦ hne (by rw [h])
      simpa using hij
  · refine ⟨fun _ ↦ ?_, fun _ ↦ Finset.mem_univ i⟩
    by_cases hi : i ∈ pathNodes p₁
    · exact ⟨p₁, Finset.mem_insert_self _ _, hi⟩
    · exact ⟨[i], Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)), by simp⟩

/-- **DL-shaped validity (necessity for an unlimited fleet)**: when `M` contains all fleet sizes
from `⌈(∑ i, μ i) / (f * Q)⌉` to `Fintype.card ι` and `∀ i, μ i ≤ f * Q`, every feasible path
extends via singleton routes, so validity of the DL-shaped master problem implies superadditivity.
-/
theorem isSuperadditive_of_dlMaster_valid_unlimitedFleet [Fintype ι] {μ : ι → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) {f Q : ℝ} (hfQ : 0 < f * Q) (hcap : ∀ i : ι, μ i ≤ f * Q)
    {Qfn : List ι → ℝ} {S_fam : Finset (Finset ι)} {mS : Finset ι → ℕ} {LS : Finset ι → ℝ}
    (hvalid : IsValidDLReformulation μ f Q
      (Finset.Icc (Nat.ceil ((∑ i : ι, μ i) / (f * Q))) (Fintype.card ι))
      Qfn S_fam mS LS) :
    IsSuperadditive μ f Q Qfn := by
  refine isSuperadditive_of_dlMaster_valid_of_routeExtendable hμ hfQ (fun p₁ hp₁ ↦ ?_) hvalid
  obtain ⟨π, hπ, hp₁_mem⟩ := exists_extension_isPathPartition hcap hp₁
  refine ⟨π.card, Finset.mem_Icc.mpr ⟨?_, ?_⟩, π, hπ, hp₁_mem⟩
  · rw [Nat.ceil_le, div_le_iff₀ hfQ]; simpa using sum_demand_le_of_isPathPartition hπ
  · simpa using card_le_card_of_isPathPartition hπ

/-- **DL-shaped validity characterization (Theorem 1)**: the DL-shaped master problem MP is a
valid reformulation for every admissible fleet-size set `M ⊆ {1, ..., |N|}` and every valid S-cut
collection if and only if `Qfn` is superadditive. -/
theorem dlMaster_valid_iff_isSuperadditive [Fintype ι] {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {f Q : ℝ} (hfQ : 0 < f * Q) (hcap : ∀ i : ι, μ i ≤ f * Q) {Qfn : List ι → ℝ}
    (hQ_nonneg : ∀ p, IsFeasiblePath μ f Q p → 0 ≤ Qfn p) (hrev : ∀ p, Qfn p.reverse = Qfn p) :
    IsSuperadditive μ f Q Qfn ↔
      ∀ (M : Finset ℕ), M ⊆ Finset.Icc 1 (Fintype.card ι) →
        ∀ (S_fam : Finset (Finset ι)) (mS : Finset ι → ℕ) (LS : Finset ι → ℝ),
          (∀ S ∈ S_fam, IsValidSCutSpec Qfn μ f Q S (mS S) (LS S)) →
          IsValidDLReformulation μ f Q M Qfn S_fam mS LS := by
  refine ⟨fun hsup M _ S_fam mS LS hS_spec ↦
    dlMaster_valid_of_isSuperadditive hμ M hQ_nonneg hrev hsup S_fam mS LS hS_spec,
    fun hvalid ↦ ?_⟩
  by_cases hne : Nonempty ι
  · refine isSuperadditive_of_dlMaster_valid_of_routeExtendable hμ hfQ (fun p₁ hp₁ ↦ ?_)
      (hvalid (Finset.Icc 1 (Fintype.card ι)) Finset.Subset.rfl ∅ (fun _ ↦ 0) (fun _ ↦ 0)
        (by simp))
    obtain ⟨π, hπ, hp₁_mem⟩ := exists_extension_isPathPartition hcap hp₁
    exact ⟨π.card, Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr ⟨p₁, hp₁_mem⟩,
      by simpa using card_le_card_of_isPathPartition hπ⟩, π, hπ, hp₁_mem⟩
  · rw [not_nonempty_iff] at hne
    rw [isSuperadditive_def]
    intro p₁ _ hp₁ _ _
    obtain ⟨a, _⟩ := List.exists_mem_of_ne_nil p₁ hp₁.1
    exact False.elim (hne.false a)

/-- **Single-customer-per-route validity (Remark 3)**: when `M = {Fintype.card ι}`, every feasible
route partition consists solely of singleton routes, so the DL-shaped master problem MP is valid
without requiring superadditivity of `Qfn`. -/
theorem dlMaster_valid_singleton_card [Fintype ι] {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) {f Q : ℝ}
    {Qfn : List ι → ℝ} (hQ_nonneg : ∀ p, IsFeasiblePath μ f Q p → 0 ≤ Qfn p)
    (hrev : ∀ p, Qfn p.reverse = Qfn p)
    (S_fam : Finset (Finset ι)) (mS : Finset ι → ℕ) (LS : Finset ι → ℝ)
    (hS_spec : ∀ S ∈ S_fam, IsValidSCutSpec Qfn μ f Q S (mS S) (LS S)) :
    IsValidDLReformulation μ f Q {Fintype.card ι} Qfn S_fam mS LS := by
  refine dlMaster_valid_of_partition_superadditive hμ {Fintype.card ι} hQ_nonneg hrev
    (fun m hm π hπ r hr p₁ p₂ hp₁ hp₂ hinf ↦ ?_) S_fam mS LS hS_spec
  classical
  have hm_eq : m = Fintype.card ι := Finset.mem_singleton.mp hm
  have hsum : ∑ q ∈ π, (pathNodes q).card = ∑ _q ∈ π, 1 := by
    rw [← Finset.card_biUnion hπ.2.2.1, biUnion_eq_of_isPathPartition hπ, Finset.card_univ,
      Finset.sum_const, smul_eq_mul, mul_one, hπ.1, hm_eq]
  have hge : ∀ q ∈ π, 1 ≤ (pathNodes q).card := fun q hq ↦ by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil q (hπ.2.1 q hq).1
    exact Finset.card_pos.mpr ⟨a, mem_pathNodes_iff.mpr ha⟩
  have hcard_r : (pathNodes r).card = 1 := by
    by_contra hne
    have hlt : 1 < (pathNodes r).card := lt_of_le_of_ne (hge r hr) (Ne.symm hne)
    have hstrict : ∑ _q ∈ π, 1 < ∑ q ∈ π, (pathNodes q).card :=
      Finset.sum_lt_sum hge ⟨r, hr, hlt⟩
    omega
  have hr_len : r.length = 1 := by
    rw [← pathNodes_card_eq_length (hπ.2.1 r hr).2.1, hcard_r]
  have hlen1 : 0 < p₁.length := List.length_pos_iff.mpr hp₁
  have hlen2 : 0 < p₂.length := List.length_pos_iff.mpr hp₂
  have hle : (p₁ ++ p₂).length ≤ r.length := hinf.sublist.length_le
  rw [List.length_append, hr_len] at hle
  omega

end ValidityTheorem

/-! ### 4. E-cuts generalize P-cuts and S-cuts -/

section ECutGeneralization

variable {ι : Type*}

private lemma mem_pathEdges_cons_left {a b : ι} {rest : List ι} (hp : (a :: b :: rest).Nodup)
    {x : ι} (hx : s(some a, some x) ∈ pathEdges (a :: b :: rest)) : x = b := by
  classical
  rw [pathEdges_cons_cons, Finset.mem_insert] at hx
  have ha_not : a ∉ b :: rest := (List.nodup_cons.mp hp).1
  rcases hx with heq | hmem
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, hxb⟩ | ⟨hab, _⟩
    · exact Option.some.inj hxb
    · exact absurd (Option.some.inj hab ▸ List.mem_cons_self) ha_not
  · rcases mem_pathEdges_endpoints hmem with ⟨_, hu, _, hv, huv⟩
    rw [Sym2.eq_iff] at huv
    rcases huv with ⟨hau, _⟩ | ⟨hav, _⟩
    · exact absurd (Option.some.inj hau ▸ hu) ha_not
    · exact absurd (Option.some.inj hav ▸ hv) ha_not

private lemma exists_two_neighbors_of_mem_ne_head_ne_getLast {q : List ι} (hq_ne : q ≠ [])
    (hq_nodup : q.Nodup) {a : ι} (ha : a ∈ q) (hhead : a ≠ q.head hq_ne)
    (hlast : a ≠ q.getLast hq_ne) :
    ∃ x y : ι, x ≠ y ∧ s(some a, some x) ∈ pathEdges q ∧ s(some a, some y) ∈ pathEdges q := by
  classical
  induction q with
  | nil => exact absurd rfl hq_ne
  | cons u tail ih => cases tail with
    | nil => rcases List.mem_singleton.mp ha with rfl; exact absurd rfl hhead
    | cons v rest =>
      have ha_tail : a ∈ v :: rest := (List.mem_cons.mp ha).resolve_left hhead
      have hlast_tail : a ≠ (v :: rest).getLast (List.cons_ne_nil v rest) := by
        simpa [List.getLast_cons (List.cons_ne_nil v rest)] using hlast
      by_cases hav : a = v
      · subst hav
        cases rest with
        | nil => exact absurd rfl hlast_tail
        | cons w ws =>
          have huw : u ≠ w := fun h ↦
            (List.nodup_cons.mp hq_nodup).1 (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
          refine ⟨u, w, huw, ?_, ?_⟩
          · rw [pathEdges_cons_cons, Sym2.eq_swap]; exact Finset.mem_insert_self _ _
          · rw [pathEdges_cons_cons, Finset.mem_insert]
            right; rw [pathEdges_cons_cons]; exact Finset.mem_insert_self _ _
      · obtain ⟨x, y, hxy, hx, hy⟩ :=
          ih (List.cons_ne_nil v rest) hq_nodup.of_cons ha_tail hav hlast_tail
        exact ⟨x, y, hxy, by rw [pathEdges_cons_cons, Finset.mem_insert]; exact Or.inr hx,
          by rw [pathEdges_cons_cons, Finset.mem_insert]; exact Or.inr hy⟩

private lemma eq_of_head_eq_of_pathNodes_eq_of_pathEdges_eq :
    ∀ (p q : List ι) (hp : p ≠ []) (_ : p.Nodup) (hq : q ≠ []) (_ : q.Nodup),
      q.head hq = p.head hp → pathNodes q = pathNodes p → pathEdges q = pathEdges p → q = p := by
  classical
  intro p
  induction p with
  | nil => intro _ hp; exact absurd rfl hp
  | cons a tail ih =>
    intro q _ hp_nodup hq_ne hq_nodup hhead hnodes hEdges
    have hlen : q.length = (a :: tail).length := by
      rw [← pathNodes_card_eq_length hq_nodup, hnodes, pathNodes_card_eq_length hp_nodup]
    cases tail with
    | nil =>
      rcases List.length_eq_one_iff.mp (by simpa using hlen) with ⟨x, rfl⟩
      have hx : x = a := by simpa using hhead
      subst hx; rfl
    | cons b rest =>
      cases q with
      | nil => exact absurd rfl hq_ne
      | cons a' tail' =>
        have ha' : a' = a := by simpa using hhead
        rw [ha'] at hnodes hEdges hlen hq_nodup ⊢
        cases tail' with
        | nil => simp at hlen
        | cons c q_rest =>
          have hc : c = b := mem_pathEdges_cons_left hp_nodup (by
            rw [← hEdges, pathEdges_cons_cons]; exact Finset.mem_insert_self _ _)
          rw [hc] at hnodes hEdges hq_nodup ⊢
          have hnodes_tail : pathNodes (b :: q_rest) = pathNodes (b :: rest) := by
            have h12 : insert a (pathNodes (b :: q_rest)) = insert a (pathNodes (b :: rest)) := by
              rw [← pathNodes_cons, ← pathNodes_cons, hnodes]
            have ha1 : a ∉ pathNodes (b :: q_rest) := by
              simpa [mem_pathNodes_iff] using (List.nodup_cons.mp hq_nodup).1
            have ha2 : a ∉ pathNodes (b :: rest) := by
              simpa [mem_pathNodes_iff] using (List.nodup_cons.mp hp_nodup).1
            exact (Finset.erase_insert ha1).symm.trans
              ((congrArg (Finset.erase · a) h12).trans (Finset.erase_insert ha2))
          have hEdges_tail : pathEdges (b :: q_rest) = pathEdges (b :: rest) := by
            have h12 : insert s(some a, some b) (pathEdges (b :: q_rest)) =
                insert s(some a, some b) (pathEdges (b :: rest)) := by
              rw [← pathEdges_cons_cons, ← pathEdges_cons_cons, hEdges]
            exact (Finset.erase_insert (not_mem_pathEdges_cons_cons hq_nodup)).symm.trans
              ((congrArg (Finset.erase · s(some a, some b)) h12).trans
                (Finset.erase_insert (not_mem_pathEdges_cons_cons hp_nodup)))
          exact congrArg (a :: ·) (ih (b :: q_rest) (List.cons_ne_nil b rest) hp_nodup.of_cons
            (List.cons_ne_nil b q_rest) hq_nodup.of_cons rfl hnodes_tail hEdges_tail)

private lemma eq_or_reverse_of_pathNodes_eq_of_pathEdges_eq {p q : List ι}
    (hp_ne : p ≠ []) (hp_nodup : p.Nodup) (hq_ne : q ≠ []) (hq_nodup : q.Nodup)
    (hnodes : pathNodes q = pathNodes p) (hEdges : pathEdges q = pathEdges p) :
    q = p ∨ q = p.reverse := by
  have ha_q : p.head hp_ne ∈ q :=
    mem_pathNodes_iff.mp (hnodes ▸ mem_pathNodes_iff.mpr (List.head_mem hp_ne))
  have ha_end : p.head hp_ne = q.head hq_ne ∨ p.head hp_ne = q.getLast hq_ne := by
    by_contra hno; push Not at hno
    obtain ⟨x, y, hxy, hx, hy⟩ :=
      exists_two_neighbors_of_mem_ne_head_ne_getLast hq_ne hq_nodup ha_q hno.1 hno.2
    rw [hEdges] at hx hy
    cases hp : p with
    | nil => exact absurd hp hp_ne
    | cons a tail => cases tail with
      | nil => simp [hp] at hx
      | cons b rest =>
        simp only [hp, List.head_cons] at hx hy
        have hp' : (a :: b :: rest).Nodup := hp ▸ hp_nodup
        exact hxy ((mem_pathEdges_cons_left hp' hx).trans (mem_pathEdges_cons_left hp' hy).symm)
  rcases ha_end with h | h
  · exact Or.inl (eq_of_head_eq_of_pathNodes_eq_of_pathEdges_eq p q hp_ne hp_nodup hq_ne hq_nodup
      h.symm hnodes hEdges)
  · have hrev_ne : q.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hq_ne
    have hhead : q.reverse.head hrev_ne = p.head hp_ne := by rw [List.head_reverse]; exact h.symm
    have heq := eq_of_head_eq_of_pathNodes_eq_of_pathEdges_eq p q.reverse hp_ne hp_nodup hrev_ne
      (List.nodup_reverse.mpr hq_nodup) hhead (by simpa [pathNodes_reverse] using hnodes)
      (by simpa [pathEdges_reverse] using hEdges)
    exact Or.inr (List.reverse_injective (by simpa using heq))

/-- **E-cuts generalize P-cuts**: for any feasible path `p` with `Qfn p = Qfn p.reverse` and
`0 ≤ Qfn p`, setting `S = pathNodes p` and `E_S = pathEdges p` gives `minEdgeSubgraphVehicles = 1`,
`minRecoursePartitionEdges ... 1 = Qfn p`, `IsValidECutSpec`, and equivalence between the E-cut
and the P-cut of `p`. -/
theorem eCut_eq_pCut_of_pathEdges (Qfn : List ι → ℝ) (μ : ι → ℝ) (f Q : ℝ) {p : List ι}
    (hp : IsFeasiblePath μ f Q p) (hrev : Qfn p = Qfn p.reverse) (hnonneg : 0 ≤ Qfn p)
    (x : Sym2 (Option ι) → ℝ) (θ : ι → ℝ) :
    minEdgeSubgraphVehicles μ f Q (pathNodes p) (pathEdges p) = 1 ∧
      minRecoursePartitionEdges Qfn μ f Q (pathNodes p) (pathEdges p) 1 =
        ((Qfn p : ℝ) : WithTop ℝ) ∧
      IsValidECutSpec Qfn μ f Q (pathNodes p) (pathEdges p) 1 (Qfn p) ∧
      (SatisfiesECut (pathEdges p) (pathNodes p) 1 (Qfn p) x θ ↔ SatisfiesPCut Qfn p x θ) := by
  classical
  have hsingle : IsPathPartition μ f Q (pathNodes p) 1 {p} := by
    refine ⟨Finset.card_singleton p, fun q hq ↦ (Finset.mem_singleton.mp hq) ▸ hp, ?_, by simp⟩
    intro q₁ hq₁ q₂ hq₂ hne
    rw [Finset.mem_coe, Finset.mem_singleton] at hq₁ hq₂
    exact absurd (hq₁.trans hq₂.symm) hne
  have hm_eq : minEdgeSubgraphVehicles μ f Q (pathNodes p) (pathEdges p) = 1 := by
    refine le_antisymm (minEdgeSubgraphVehicles_le_of_isPathPartition hsingle
      (fun q hq ↦ by rw [Finset.mem_singleton.mp hq])) ?_
    obtain ⟨π, hπ, _⟩ := Nat.sInf_mem (s := {m : ℕ | ∃ π, IsPathPartition μ f Q (pathNodes p) m π ∧
      ∀ q ∈ π, pathEdges q ⊆ pathEdges p}) ⟨1, {p}, hsingle, fun q hq ↦ by
      rw [Finset.mem_singleton.mp hq]⟩
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil p hp.1
    exact card_pos_of_isPathPartition hπ ⟨a, mem_pathNodes_iff.mpr ha⟩
  have h_all_eq : ∀ π : Finset (List ι), IsPathPartition μ f Q (pathNodes p) 1 π →
      (∀ q ∈ π, pathEdges q ⊆ pathEdges p) → ∑ q ∈ π, Qfn q = Qfn p := by
    intro π hπ hE
    rcases Finset.card_eq_one.mp hπ.1 with ⟨q, rfl⟩
    have hq_feas := hπ.2.1 q (Finset.mem_singleton_self q)
    have hnodes_q : pathNodes q = pathNodes p := by ext i; simpa using (hπ.2.2.2 i).symm
    have hlen_q : q.length = p.length := by
      rw [← pathNodes_card_eq_length hq_feas.2.1, hnodes_q, pathNodes_card_eq_length hp.2.1]
    have hEdges_eq : pathEdges q = pathEdges p := Finset.eq_of_subset_of_card_le
      (hE q (Finset.mem_singleton_self q))
      (by rw [card_pathEdges_of_nodup hq_feas.2.1, card_pathEdges_of_nodup hp.2.1, hlen_q])
    rw [Finset.sum_singleton]
    rcases eq_or_reverse_of_pathNodes_eq_of_pathEdges_eq hp.1 hp.2.1 hq_feas.1
      hq_feas.2.1 hnodes_q hEdges_eq with rfl | rfl <;> [rfl; exact hrev.symm]
  have hL_eq : minRecoursePartitionEdges Qfn μ f Q (pathNodes p) (pathEdges p) 1 =
      ((Qfn p : ℝ) : WithTop ℝ) := by
    rw [minRecoursePartitionEdges_def]
    have hbdd : BddBelow ((fun π : Finset (List ι) ↦ ((∑ q ∈ π, Qfn q : ℝ) : WithTop ℝ)) ''
        {π | IsPathPartition μ f Q (pathNodes p) 1 π ∧
          ∀ q ∈ π, pathEdges q ⊆ pathEdges p}) :=
      ⟨((Qfn p : ℝ) : WithTop ℝ), by
        rintro _ ⟨π, ⟨hπ, hE⟩, rfl⟩; dsimp only; rw [h_all_eq π hπ hE]⟩
    refine le_antisymm (csInf_le hbdd ⟨{p}, ⟨hsingle, fun q hq ↦ by
      rw [Finset.mem_singleton.mp hq]⟩, by simp⟩) (le_csInf ⟨_, {p}, ⟨hsingle, fun q hq ↦ by
      rw [Finset.mem_singleton.mp hq]⟩, rfl⟩ ?_)
    rintro _ ⟨π, ⟨hπ, hE⟩, rfl⟩; dsimp only; rw [h_all_eq π hπ hE]
  have hspec : IsValidECutSpec Qfn μ f Q (pathNodes p) (pathEdges p) 1 (Qfn p) := by
    rw [isValidECutSpec_def, hm_eq, hL_eq]
    exact ⟨pathEdges_subset_edgeSetOf hp.2.1, le_rfl, le_rfl, hnonneg, le_rfl⟩
  have hcut_iff : SatisfiesECut (pathEdges p) (pathNodes p) 1 (Qfn p) x θ ↔
      SatisfiesPCut Qfn p x θ := by
    rw [satisfiesECut_def, satisfiesPCut_def, pathFlow_eq_sum_pathEdges x hp.2.1]
    simp only [Nat.cast_one]
    have h2 : (1 : ℝ) + 1 = 2 := by norm_num
    simp only [add_assoc, h2]
  exact ⟨hm_eq, hL_eq, hspec, hcut_iff⟩

end ECutGeneralization

/-! ### 5. Edge-set selection strategy and callback vehicle bound -/

section ImplementationStrategy

variable {ι : Type*}

/-- Active edge-set selection rule $E_S(x)$: restricts `edgeSetOf S` to edges whose preventive
restocking cost is at least the minimum preventive cost over active edges `{e ∈ edgeSetOf S |
0 < x e}` (returning `edgeSetOf S` if no edge in `edgeSetOf S` carries strictly positive flow).
-/
@[expose]
noncomputable def selectedEdgeSet (c : MetricCost ι) (bP : ℝ) (S : Finset ι)
    (x : Sym2 (Option ι) → ℝ) : Finset (Sym2 (Option ι)) :=
  let _ : DecidablePred (fun e ↦ 0 < x e) := Classical.decPred _
  let active := (edgeSetOf S).filter (fun e ↦ 0 < x e)
  if h : active.Nonempty then
    let cMin := active.inf' h (edgePreventiveCost c bP)
    let _ : DecidablePred (fun e ↦ cMin ≤ edgePreventiveCost c bP e) := Classical.decPred _
    (edgeSetOf S).filter (fun e ↦ cMin ≤ edgePreventiveCost c bP e)
  else edgeSetOf S

lemma selectedEdgeSet_def (c : MetricCost ι) (bP : ℝ) (S : Finset ι) (x : Sym2 (Option ι) → ℝ) :
    selectedEdgeSet c bP S x =
      let _ : DecidablePred (fun e ↦ 0 < x e) := Classical.decPred _
      let active := (edgeSetOf S).filter (fun e ↦ 0 < x e)
      if h : active.Nonempty then
        let cMin := active.inf' h (edgePreventiveCost c bP)
        let _ : DecidablePred (fun e ↦ cMin ≤ edgePreventiveCost c bP e) := Classical.decPred _
        (edgeSetOf S).filter (fun e ↦ cMin ≤ edgePreventiveCost c bP e)
      else edgeSetOf S := rfl

lemma selectedEdgeSet_subset_edgeSetOf (c : MetricCost ι) (bP : ℝ) (S : Finset ι)
    (x : Sym2 (Option ι) → ℝ) :
    selectedEdgeSet c bP S x ⊆ edgeSetOf S := by
  classical
  rw [selectedEdgeSet_def c]; dsimp only
  split_ifs with h <;> [exact Finset.filter_subset _ _; exact Finset.Subset.rfl]

lemma mem_selectedEdgeSet_of_pos (c : MetricCost ι) (bP : ℝ) (S : Finset ι)
    {x : Sym2 (Option ι) → ℝ} {e : Sym2 (Option ι)} (he : e ∈ edgeSetOf S) (hx : 0 < x e) :
    e ∈ selectedEdgeSet c bP S x := by
  classical
  rw [selectedEdgeSet_def]; dsimp only
  have he_act : e ∈ (edgeSetOf S).filter (fun e' ↦ 0 < x e') := Finset.mem_filter.mpr ⟨he, hx⟩
  split_ifs with h
  · exact Finset.mem_filter.mpr ⟨he, Finset.inf'_le (edgePreventiveCost c bP) he_act⟩
  · exact absurd ⟨e, he_act⟩ h

lemma sum_selectedEdgeSet_eq (c : MetricCost ι) (bP : ℝ) {S : Finset ι}
    {x : Sym2 (Option ι) → ℝ} (hx : ∀ e ∈ edgeSetOf S, 0 ≤ x e) :
    ∑ e ∈ selectedEdgeSet c bP S x, x e = ∑ e ∈ edgeSetOf S, x e := by
  classical
  refine Finset.sum_subset (selectedEdgeSet_subset_edgeSetOf c bP S x) fun e he hnot ↦ ?_
  have hle : x e ≤ 0 := by
    by_contra hlt; exact hnot (mem_selectedEdgeSet_of_pos c bP S he (by linarith))
  exact le_antisymm hle (hx e he)

/-- **Active edge-set property**: for any nonnegative flow `x` on `edgeSetOf S`, the E-cut
right-hand side using `selectedEdgeSet c bP S x` equals the corresponding S-cut right-hand side
at `x`. -/
theorem selectedEdgeSet_cut_active (c : MetricCost ι) (bP : ℝ) {S : Finset ι}
    {x : Sym2 (Option ι) → ℝ} (hx : ∀ e ∈ edgeSetOf S, 0 ≤ x e) (mES : ℕ) (LES : ℝ) :
    LES * ((∑ e ∈ selectedEdgeSet c bP S x, x e) - (S.card : ℝ) + (mES : ℝ) + 1) =
      LES * ((∑ e ∈ edgeSetOf S, x e) - (S.card : ℝ) + (mES : ℝ) + 1) := by
  rw [sum_selectedEdgeSet_eq c bP hx]

/-- At any route partition `π` and nonempty subpath `p'` of a route in `π`, the E-cut right-hand
side using `selectedEdgeSet` on `pathNodes p'` with `mES = 1` evaluates directly to `LES`. -/
theorem selectedEdgeSet_cut_active_of_subpath [Fintype ι] (c : MetricCost ι) (bP : ℝ)
    {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) {f Q : ℝ} {m : ℕ} {π : Finset (List ι)}
    (hπ : IsPathPartition μ f Q Finset.univ m π) {p p' : List ι} (hp : p ∈ π)
    (hp' : p' ≠ []) (hinf : p' <:+: p) (LES : ℝ) :
    LES * ((∑ e ∈ selectedEdgeSet c bP (pathNodes p') (partitionEdgeFlow π),
        partitionEdgeFlow π e) - ((pathNodes p').card : ℝ) + 1 + 1) = LES := by
  classical
  have hp'_nodup : p'.Nodup := (hπ.2.1 p hp).2.1.sublist hinf.sublist
  have hnonneg : ∀ e ∈ edgeSetOf (pathNodes p'), 0 ≤ partitionEdgeFlow π e := fun e _ ↦ by
    rw [partitionEdgeFlow_def]
    exact Finset.sum_nonneg fun q _ ↦ by
      rw [routeEdgeFlow_def]; cases q with | nil => exact le_rfl | cons _ _ => positivity
  rw [sum_selectedEdgeSet_eq c bP hnonneg]
  have hflow_pe : ∑ e ∈ pathEdges p', partitionEdgeFlow π e = ((pathNodes p').card : ℝ) - 1 := by
    rw [← pathFlow_eq_sum_pathEdges _ hp'_nodup,
      pathFlow_partitionEdgeFlow_eq_of_infix hπ hp' hp'_nodup ⟨p, hp, Or.inl hinf⟩,
      pathNodes_card_eq_length hp'_nodup]
  have hsum_ge : ((pathNodes p').card : ℝ) - 1 ≤
      ∑ e ∈ edgeSetOf (pathNodes p'), partitionEdgeFlow π e :=
    hflow_pe ▸ Finset.sum_le_sum_of_subset_of_nonneg (pathEdges_subset_edgeSetOf hp'_nodup)
      (fun e he _ ↦ hnonneg e he)
  obtain ⟨k, σ, hσ, _, hsum_eq⟩ :=
    exists_subpath_partition_of_edgeSubset hμ hπ (Finset.Subset.refl (edgeSetOf (pathNodes p')))
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil p' hp'
  have hk_ge : 1 ≤ k := card_pos_of_isPathPartition hσ ⟨a, mem_pathNodes_iff.mpr ha⟩
  have hk_le : k ≤ 1 := by exact_mod_cast (by linarith : (k : ℝ) ≤ 1)
  rw [hsum_eq, le_antisymm hk_le hk_ge, Nat.cast_one]
  ring

/-- **Callback vehicle lower bound**: for expected demands `μ` on `S` that are nonnegative integer
multiples `μ i = mMult i * μBar` of a positive unit `μBar > 0` (with at least one `mMult i > 0`)
and `∀ i ∈ S, μ i ≤ f * Q`, the callback bound `⌈(∑ i ∈ S, μ i) / (⌊f * Q / μBar⌋ * μBar)⌉`
never exceeds `minVehicles`. -/
theorem callbackVehicleBound_le_minVehicles {μ : ι → ℝ} {S : Finset ι} {mMult : ι → ℕ}
    {μBar : ℝ} (hμBar : 0 < μBar) (hμ_eq : ∀ i ∈ S, μ i = (mMult i : ℝ) * μBar)
    (hpos : ∃ i ∈ S, 0 < mMult i) {f Q : ℝ} (hS : ∀ i ∈ S, μ i ≤ f * Q) :
    Nat.ceil ((∑ i ∈ S, μ i) / ((Nat.floor (f * Q / μBar) : ℕ) * μBar)) ≤
      minVehicles μ f Q S := by
  classical
  rcases hpos with ⟨i₀, hi₀, hi₀_pos⟩
  set nBar := Nat.floor (f * Q / μBar)
  have hnBar_pos : 0 < nBar := Nat.lt_of_lt_of_le zero_lt_one (Nat.le_floor (by
    rw [Nat.cast_one, one_le_div hμBar]
    have h1 : (1 : ℝ) ≤ (mMult i₀ : ℝ) := by exact_mod_cast hi₀_pos
    calc μBar = 1 * μBar := (one_mul _).symm
      _ ≤ (mMult i₀ : ℝ) * μBar := mul_le_mul_of_nonneg_right h1 hμBar.le
      _ = μ i₀ := (hμ_eq i₀ hi₀).symm
      _ ≤ f * Q := hS i₀ hi₀))
  have hdenom_pos : (0 : ℝ) < (nBar : ℝ) * μBar :=
    mul_pos (by exact_mod_cast hnBar_pos) hμBar
  obtain ⟨π, hπ⟩ := exists_isPathPartition_minVehicles hS
  have hpath_le : ∀ p ∈ π, ∑ i ∈ pathNodes p, μ i ≤ (nBar : ℝ) * μBar := by
    intro p hp
    have hsub : ∀ i ∈ pathNodes p, i ∈ S := fun i hi ↦ (hπ.2.2.2 i).mpr ⟨p, hp, hi⟩
    have hsum_eq : ∑ i ∈ pathNodes p, μ i = ((∑ i ∈ pathNodes p, mMult i : ℕ) : ℝ) * μBar := by
      rw [Finset.sum_congr rfl fun i hi ↦ hμ_eq i (hsub i hi), ← Finset.sum_mul, Nat.cast_sum]
    have hcap : ((∑ i ∈ pathNodes p, mMult i : ℕ) : ℝ) * μBar ≤ f * Q :=
      hsum_eq ▸ (hπ.2.1 p hp).2.2
    have hk_le : ∑ i ∈ pathNodes p, mMult i ≤ nBar :=
      Nat.le_floor ((le_div_iff₀ hμBar).mpr hcap)
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le) hμBar.le
  have hS_eq : S = π.biUnion pathNodes := (biUnion_eq_of_isPathPartition hπ).symm
  rw [Nat.ceil_le, div_le_iff₀ hdenom_pos]
  calc ∑ i ∈ S, μ i = ∑ i ∈ π.biUnion pathNodes, μ i := by rw [hS_eq]
    _ = ∑ p ∈ π, ∑ i ∈ pathNodes p, μ i := Finset.sum_biUnion hπ.2.2.1
    _ ≤ ∑ _p ∈ π, (nBar : ℝ) * μBar := Finset.sum_le_sum hpath_le
    _ = (minVehicles μ f Q S : ℝ) * ((nBar : ℝ) * μBar) := by simp [hπ.1]

/-- **Callback vehicle lower bound (integer-GCD specialization)**: for integer expected demands
`μNat` on `S` with positive greatest common divisor `S.gcd μNat` and
`∀ i ∈ S, (μNat i : ℝ) ≤ f * Q`, the callback bound
`⌈(∑ i ∈ S, μNat i) / (⌊f * Q / S.gcd μNat⌋ * S.gcd μNat)⌉` never exceeds `minVehicles`. -/
theorem callbackVehicleBound_le_minVehicles_nat {μNat : ι → ℕ} {S : Finset ι}
    (hμ_gcd : 0 < S.gcd μNat) {f Q : ℝ} (hS : ∀ i ∈ S, (μNat i : ℝ) ≤ f * Q) :
    Nat.ceil ((∑ i ∈ S, (μNat i : ℝ)) /
        ((Nat.floor (f * Q / ((S.gcd μNat : ℕ) : ℝ)) * S.gcd μNat : ℕ) : ℝ)) ≤
      minVehicles (fun i ↦ (μNat i : ℝ)) f Q S := by
  have hex_pos : ∃ i₀ ∈ S, 0 < μNat i₀ := by
    by_contra hno; push Not at hno
    have h0 : S.gcd μNat = 0 :=
      Finset.gcd_eq_zero_iff.mpr fun i hi ↦ Nat.eq_zero_of_le_zero (hno i hi)
    omega
  rcases hex_pos with ⟨i₀, hi₀, hi₀_pos⟩
  have hμBar_pos : (0 : ℝ) < ((S.gcd μNat : ℕ) : ℝ) := by exact_mod_cast hμ_gcd
  have hμ_eq : ∀ i ∈ S,
      (μNat i : ℝ) = ((μNat i / S.gcd μNat : ℕ) : ℝ) * ((S.gcd μNat : ℕ) : ℝ) :=
    fun i hi ↦ by exact_mod_cast (Nat.div_mul_cancel (Finset.gcd_dvd hi)).symm
  have hpos : ∃ i ∈ S, 0 < μNat i / S.gcd μNat :=
    ⟨i₀, hi₀, Nat.div_pos (Nat.le_of_dvd hi₀_pos (Finset.gcd_dvd hi₀)) hμ_gcd⟩
  simpa only [Nat.cast_mul] using
    callbackVehicleBound_le_minVehicles hμBar_pos hμ_eq hpos hS

end ImplementationStrategy

attribute [nolint defsWithUnderscore] IsSuperadditive SatisfiesPCut SatisfiesSCut SatisfiesECut
  minEdgeSubgraphVehicles IsValidSCutSpec IsValidECutSpec DLMasterFeasible
  IsValidDLReformulation incrementalTheta selectedEdgeSet

end Papers.arxiv_2508_05877
