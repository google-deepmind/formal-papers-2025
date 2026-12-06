module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liding Xu, Ye-Chao Liu, Sebastian Pokutta,
   "Convex semidefinite tensor optimization and quantum entanglement", arXiv:2511.05258,
   https://arxiv.org/abs/2511.05258v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05258.EntanglementWitness
public import PaperLib.Optimization.Conic.Duality

/-!
# Semidefinite Tensor Optimization Duality, Relaxations, and GHZ Thresholds

Conic `(SDTO)`/`(DSDTO)`, lifted `(LSDTO)`/`rmk.pair`, `(SemiDSDTO)`, `(RelDSDTO)`/`(DRelDSDTO)`,
repaired normalized Lagrangian bounds, repaired white-noise threshold duality (`exp.ref1`,
`exp.ref3`), and exact `ghzState m` (`m ≥ 2`) and `bellState` thresholds (`arXiv:2511.05258v2`).

## Main declarations

- **Conic `(SDTO)`/`(DSDTO)` and strong duality**:
  `Papers.arxiv_2511_05258.ConicTensorProgram.primalFeasible`,
  `Papers.arxiv_2511_05258.ConicTensorProgram.dualFeasible`,
  `Papers.arxiv_2511_05258.ConicTensorProgram.primalOptVal`,
  `Papers.arxiv_2511_05258.ConicTensorProgram.dualOptVal`,
  `Papers.arxiv_2511_05258.ConicTensorProgram.weak_duality_of_mem`,
  `Papers.arxiv_2511_05258.ConicTensorProgram.dualOptVal_le_primalOptVal`,
  `Papers.arxiv_2511_05258.ConicTensorProgram.HasPrimalSlater.dualOptVal_eq_primalOptVal`,
  `Papers.arxiv_2511_05258.ConicTensorProgram.HasDualSlater.dualOptVal_eq_primalOptVal`,
  `Papers.arxiv_2511_05258.ConicTensorProgram.exists_kkt_of_hasPrimalSlater_of_hasDualSlater`.
- **Ray pairing (`rmk.pair`), `(LSDTO)`, `(SemiDSDTO)`, `(RelDSDTO)`, and `(DRelDSDTO)`**:
  `Papers.arxiv_2511_05258.realLiftRays`, `Papers.arxiv_2511_05258.hermLiftRays`,
  `Papers.arxiv_2511_05258.exists_realLift_eq_sum_smul`,
  `Papers.arxiv_2511_05258.exists_hermLift_eq_sum_smul`,
  `Papers.arxiv_2511_05258.liftedOptValReal_eq_primalOptVal`,
  `Papers.arxiv_2511_05258.liftedOptValHerm_eq_primalOptVal`,
  `Papers.arxiv_2511_05258.ConicTensorProgram.semiDualFeasible`,
  `Papers.arxiv_2511_05258.ConicTensorProgram.relaxedDualOptVal`,
  `Papers.arxiv_2511_05258.ConicTensorProgram.dualRelaxedOptVal`,
  `Papers.arxiv_2511_05258.relaxedDualOptVal_le_of_liftedPrimalFeasibleReal`,
  `Papers.arxiv_2511_05258.relaxedDualOptVal_le_of_liftedPrimalFeasibleHerm`.
- **Normalized Lagrangian lower bound and white-noise thresholds**:
  `Papers.arxiv_2511_05258.ConicTensorProgram.le_primalOptVal_of_normalized_lower_bound`,
  `Papers.arxiv_2511_05258.unboundedTraceCounterexample_violates_L566`,
  `Papers.arxiv_2511_05258.mem_primalFeasible_thresholdProgram_iff`,
  `Papers.arxiv_2511_05258.mem_liftedPrimalFeasibleHerm_thresholdProgram_iff`,
  `Papers.arxiv_2511_05258.mem_relaxedDualFeasible_thresholdProgram_iff`,
  `Papers.arxiv_2511_05258.ghzThreshold`,
  `Papers.arxiv_2511_05258.primalOptVal_thresholdProgram_ghzState`,
  `Papers.arxiv_2511_05258.primalOptVal_thresholdProgram_bellState`,
  `Papers.arxiv_2511_05258.bell_L604_counterexample`.

## Source correspondence

Corresponds to `paperv2.tex` (`arXiv:2511.05258v2`, Sections 1,
2.1–2.2, 3.2, and 5.2):
- `(SDTO)`, Lemma 1 (`L529–534`): `ConicTensorProgram` primal/dual duality.
- Remark 1, `(DRelDSDTO)`:
  ray-lift conversion, lifted optimality equivalence, and relaxed dual pairing.
- Proposition 3 (`L565–574`): `le_primalOptVal_of_normalized_lower_bound` and
  `unboundedTraceCounterexample_violates_L566`.
- Example 1, Section 5.2 (`L1262`): `thresholdProgram` feasibility,
  relaxed dual, and exact `ghzState m` / `bellState` thresholds.

## Formalization Notes
- `L530, L540, L734`: `⟨c, y⟩`/`⟨c, Ψ(x)⟩` written for `⟨c, z⟩` (`counterexample_L530_*`).
- `L565–574`: unnormalized `(LM)` is `⊥` outside `innerDual coneT`; `tr = 1` needs `tr ≤ 1`.
- `L604`: `1 + ⟨y*, φ - I⟩ ≥ 0` omits `1 / d̄`; `bell_L604_counterexample` caps at `1/3 < 2/3`.
-/

public section
open scoped ComplexOrder Kronecker
namespace Papers.arxiv_2511_05258

/-! ### Conic `(SDTO)` and `(DSDTO)` via `ProperCone.Duality` -/
namespace ConicTensorProgram
section PrimalDefs
variable {Z H : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup H] [NormedSpace ℝ H] (P : ConicTensorProgram Z H)
/-- Product cone `P.coneZ × P.coneT` inside `WithLp 2 (Z × H)`. -/
def prodCone : ProperCone ℝ (WithLp 2 (Z × H)) := P.coneZ.prodLp P.coneT
lemma prodCone_def : P.prodCone = P.coneZ.prodLp P.coneT := by rfl
@[simp, grind =] lemma mem_prodCone_iff {P : ConicTensorProgram Z H} {w : WithLp 2 (Z × H)} :
    w ∈ P.prodCone ↔ w.fst ∈ P.coneZ ∧ w.snd ∈ P.coneT := by
  rw [prodCone_def, ProperCone.mem_prodLp_iff]
/-- Linear map `(z, y) ↦ P.linMap z - y` on `WithLp 2 (Z × H)`. -/
noncomputable def prodLinMap : WithLp 2 (Z × H) →L[ℝ] H :=
  P.linMap.comp (WithLp.fstL 2 ℝ Z H) - WithLp.sndL 2 ℝ Z H
lemma prodLinMap_def :
    P.prodLinMap = P.linMap.comp (WithLp.fstL 2 ℝ Z H) - WithLp.sndL 2 ℝ Z H := by rfl
@[simp, grind =] lemma prodLinMap_apply (w : WithLp 2 (Z × H)) :
    P.prodLinMap w = P.linMap w.fst - w.snd := by rfl
/-- Right-hand side `-P.offset` of `(SDTO)` in product conic form. -/
def prodRhs : H := -P.offset
lemma prodRhs_def : P.prodRhs = -P.offset := by rfl
/-- Cost vector `(P.cost, 0)` in `WithLp 2 (Z × H)`. -/
def prodCost : WithLp 2 (Z × H) := WithLp.toLp 2 (P.cost, 0)
lemma prodCost_def : P.prodCost = WithLp.toLp 2 (P.cost, 0) := by rfl
/-- Primal feasible set `{z ∈ P.coneZ | P.linMap z + P.offset ∈ P.coneT}` for `(SDTO)`. -/
def primalFeasible : Set Z := {z | z ∈ P.coneZ ∧ P.linMap z + P.offset ∈ P.coneT}
lemma primalFeasible_def :
    P.primalFeasible = {z | z ∈ P.coneZ ∧ P.linMap z + P.offset ∈ P.coneT} := by rfl
@[simp, grind =] lemma mem_primalFeasible_iff {P : ConicTensorProgram Z H} {z : Z} :
    z ∈ P.primalFeasible ↔ z ∈ P.coneZ ∧ P.linMap z + P.offset ∈ P.coneT := by rfl
/-- Primal Slater strict feasibility for `(SDTO)`. -/
def HasPrimalSlater : Prop :=
  ∃ z ∈ interior (P.coneZ : Set Z), P.linMap z + P.offset ∈ interior (P.coneT : Set H)
lemma hasPrimalSlater_def : P.HasPrimalSlater = (∃ z ∈ interior (P.coneZ : Set Z),
    P.linMap z + P.offset ∈ interior (P.coneT : Set H)) := by rfl
@[simp, grind =] lemma hasPrimalSlater_iff {P : ConicTensorProgram Z H} : P.HasPrimalSlater ↔
    ∃ z ∈ interior (P.coneZ : Set Z), P.linMap z + P.offset ∈ interior (P.coneT : Set H) := by
  rfl
private lemma snd_eq {P : ConicTensorProgram Z H} {w : WithLp 2 (Z × H)}
    (h : P.linMap w.fst - w.snd = -P.offset) : w.snd = P.linMap w.fst + P.offset :=
  (sub_sub_cancel (P.linMap w.fst) w.snd).symm.trans (by rw [h, sub_neg_eq_add])
/-- Equivalence between `P.primalFeasible` and `P.prodCone.primalFeasible`. -/
theorem mem_primalFeasible_iff_prod {P : ConicTensorProgram Z H} {z : Z} : z ∈ P.primalFeasible ↔
    WithLp.toLp 2 (z, P.linMap z + P.offset) ∈
      P.prodCone.primalFeasible P.prodLinMap P.prodRhs := by
  simp [ProperCone.mem_primalFeasible_iff, prodRhs_def]
/-- Equivalence between `P.HasPrimalSlater` and `P.prodCone.HasPrimalSlater`. -/
theorem hasPrimalSlater_iff_prod {P : ConicTensorProgram Z H} :
    P.HasPrimalSlater ↔ P.prodCone.HasPrimalSlater P.prodLinMap P.prodRhs := by
  rw [hasPrimalSlater_iff, ProperCone.hasPrimalSlater_iff]
  refine ⟨fun ⟨z, hz, hy⟩ ↦ ⟨WithLp.toLp 2 (z, P.linMap z + P.offset), ?_,
    by simp [prodRhs_def]⟩, fun ⟨w, hw, hAw⟩ ↦ ?_⟩
  · rw [prodCone_def, ProperCone.mem_interior_prodLp_iff]; exact ⟨hz, hy⟩
  · rw [prodCone_def, ProperCone.mem_interior_prodLp_iff] at hw
    rw [prodLinMap_apply, prodRhs_def] at hAw; exact ⟨w.fst, hw.1, snd_eq hAw ▸ hw.2⟩
end PrimalDefs

section PrimalOpt
variable {Z H : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] (P : ConicTensorProgram Z H)
/-- Primal optimal value `inf_{z ∈ P.primalFeasible} ⟨P.cost, z⟩` in `EReal`. -/
noncomputable def primalOptVal : EReal :=
  sInf ((fun z ↦ (inner ℝ P.cost z : EReal)) '' P.primalFeasible)
lemma primalOptVal_def :
    P.primalOptVal = sInf ((fun z ↦ (inner ℝ P.cost z : EReal)) '' P.primalFeasible) := by rfl
/-- Primal optimality of `z : Z` for `P`. -/
def IsPrimalOptimal (z : Z) : Prop :=
  z ∈ P.primalFeasible ∧ ∀ z' ∈ P.primalFeasible, inner ℝ P.cost z ≤ inner ℝ P.cost z'
lemma isPrimalOptimal_def (z : Z) : P.IsPrimalOptimal z = (z ∈ P.primalFeasible ∧
    ∀ z' ∈ P.primalFeasible, inner ℝ P.cost z ≤ inner ℝ P.cost z') := by rfl
@[simp, grind =] lemma isPrimalOptimal_iff {P : ConicTensorProgram Z H} {z : Z} :
    P.IsPrimalOptimal z ↔ z ∈ P.primalFeasible ∧
      ∀ z' ∈ P.primalFeasible, inner ℝ P.cost z ≤ inner ℝ P.cost z' := by rfl
lemma inner_prodCost (w : WithLp 2 (Z × H)) :
    inner ℝ P.prodCost w = inner ℝ P.cost w.fst := by
  rw [prodCost_def, WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_left, add_zero]; rfl
/-- Exact equivalence between `P.primalOptVal` and `P.prodCone.primalOptVal`. -/
theorem primalOptVal_eq_prod :
    P.primalOptVal = P.prodCone.primalOptVal P.prodLinMap P.prodRhs P.prodCost := by
  rw [primalOptVal_def, ProperCone.primalOptVal_def]; congr 1; ext v; constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨WithLp.toLp 2 (z, P.linMap z + P.offset),
      mem_primalFeasible_iff_prod.mp hz, by dsimp only; rw [inner_prodCost, WithLp.toLp_fst]⟩
  · rintro ⟨w, hw, rfl⟩
    rw [ProperCone.mem_primalFeasible_iff, mem_prodCone_iff, prodLinMap_apply, prodRhs_def] at hw
    exact ⟨w.fst, ⟨hw.1.1, snd_eq hw.2 ▸ hw.1.2⟩, by dsimp only; rw [inner_prodCost]⟩
/-- Universal lower-bound characterization of `P.primalOptVal` in `EReal`. -/
theorem le_primalOptVal_iff {P : ConicTensorProgram Z H} {v : EReal} : v ≤ P.primalOptVal ↔
    ∀ z ∈ P.primalFeasible, v ≤ (inner ℝ P.cost z : EReal) := by
  rw [primalOptVal_def, le_sInf_iff, Set.forall_mem_image]
/-- Every primal feasible `z` upper-bounds `P.primalOptVal` (`paperv2.tex` Lemma `L529–534`). -/
theorem primalOptVal_le_of_primalFeasible {P : ConicTensorProgram Z H} {z : Z}
    (hz : z ∈ P.primalFeasible) : P.primalOptVal ≤ (inner ℝ P.cost z : EReal) :=
  sInf_le ⟨z, hz, rfl⟩
/-- Equivalence between `P.IsPrimalOptimal z` and `P.prodCone.IsPrimalOptimal`. -/
theorem isPrimalOptimal_iff_prod {P : ConicTensorProgram Z H} {z : Z} : P.IsPrimalOptimal z ↔
    P.prodCone.IsPrimalOptimal P.prodLinMap P.prodRhs P.prodCost
      (WithLp.toLp 2 (z, P.linMap z + P.offset)) := by
  rw [ProperCone.isPrimalOptimal_iff, isPrimalOptimal_iff, ← mem_primalFeasible_iff_prod]
  refine and_congr_right fun _ ↦ ⟨fun h w hw ↦ ?_, fun h z' hz' ↦ ?_⟩
  · rw [ProperCone.mem_primalFeasible_iff, mem_prodCone_iff, prodLinMap_apply, prodRhs_def] at hw
    rw [inner_prodCost, inner_prodCost, WithLp.toLp_fst]
    exact h w.fst ⟨hw.1.1, snd_eq hw.2 ▸ hw.1.2⟩
  · have h' := h _ (mem_primalFeasible_iff_prod.mp hz')
    rwa [inner_prodCost, inner_prodCost, WithLp.toLp_fst, WithLp.toLp_fst] at h'
end PrimalOpt

section DualAndStrongDuality
variable {Z H : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] (P : ConicTensorProgram Z H)
/-- Dual feasible set for `(DSDTO)` (`eq:D`). -/
def dualFeasible : Set H := {yStar | yStar ∈ ProperCone.innerDual (P.coneT : Set H) ∧
  -P.linMap.adjoint yStar + P.cost ∈ ProperCone.innerDual (P.coneZ : Set Z)}
lemma dualFeasible_def : P.dualFeasible = {yStar | yStar ∈ ProperCone.innerDual (P.coneT : Set H)
    ∧ -P.linMap.adjoint yStar + P.cost ∈ ProperCone.innerDual (P.coneZ : Set Z)} := by rfl
@[simp, grind =] lemma mem_dualFeasible_iff {P : ConicTensorProgram Z H} {yStar : H} :
    yStar ∈ P.dualFeasible ↔ yStar ∈ ProperCone.innerDual (P.coneT : Set H) ∧
      -P.linMap.adjoint yStar + P.cost ∈ ProperCone.innerDual (P.coneZ : Set Z) := by rfl
/-- Dual optimal value `sup_{y* ∈ P.dualFeasible} ⟨-P.offset, y*⟩` in `EReal`. -/
noncomputable def dualOptVal : EReal :=
  sSup ((fun yStar ↦ (inner ℝ (-P.offset) yStar : EReal)) '' P.dualFeasible)
lemma dualOptVal_def : P.dualOptVal =
    sSup ((fun yStar ↦ (inner ℝ (-P.offset) yStar : EReal)) '' P.dualFeasible) := by rfl
/-- Dual optimality of `yStar : H` for `(DSDTO)`. -/
def IsDualOptimal (yStar : H) : Prop := yStar ∈ P.dualFeasible ∧
  ∀ y' ∈ P.dualFeasible, inner ℝ (-P.offset) y' ≤ inner ℝ (-P.offset) yStar
lemma isDualOptimal_def (yStar : H) : P.IsDualOptimal yStar = (yStar ∈ P.dualFeasible ∧
    ∀ y' ∈ P.dualFeasible, inner ℝ (-P.offset) y' ≤ inner ℝ (-P.offset) yStar) := by rfl
@[simp, grind =] lemma isDualOptimal_iff {P : ConicTensorProgram Z H} {yStar : H} :
    P.IsDualOptimal yStar ↔ yStar ∈ P.dualFeasible ∧
      ∀ y' ∈ P.dualFeasible, inner ℝ (-P.offset) y' ≤ inner ℝ (-P.offset) yStar := by rfl
/-- Dual Slater strict feasibility for `(DSDTO)`. -/
def HasDualSlater : Prop := ∃ yStar : H, -P.linMap.adjoint yStar + P.cost ∈
  interior (ProperCone.innerDual (P.coneZ : Set Z) : Set Z) ∧
    yStar ∈ interior (ProperCone.innerDual (P.coneT : Set H) : Set H)
lemma hasDualSlater_def : P.HasDualSlater = (∃ yStar : H, -P.linMap.adjoint yStar + P.cost ∈
    interior (ProperCone.innerDual (P.coneZ : Set Z) : Set Z) ∧
      yStar ∈ interior (ProperCone.innerDual (P.coneT : Set H) : Set H)) := by rfl
@[simp, grind =] lemma hasDualSlater_iff {P : ConicTensorProgram Z H} : P.HasDualSlater ↔
    ∃ yStar : H, -P.linMap.adjoint yStar + P.cost ∈
      interior (ProperCone.innerDual (P.coneZ : Set Z) : Set Z) ∧
        yStar ∈ interior (ProperCone.innerDual (P.coneT : Set H) : Set H) := by rfl
/-- Adjoint of `P.prodLinMap` maps `y*` to `(P.linMap.adjoint y*, -y*)`. -/
@[simp] lemma prodLinMap_adjoint_apply (yStar : H) :
    P.prodLinMap.adjoint yStar = WithLp.toLp 2 (P.linMap.adjoint yStar, -yStar) := by
  apply ext_inner_left ℝ; intro w; rw [ContinuousLinearMap.adjoint_inner_right, prodLinMap_apply,
    inner_sub_left, ← P.linMap.adjoint_inner_right, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
    inner_neg_right, sub_eq_add_neg]; rfl
private lemma prodCost_sub_adj (yStar : H) : P.prodCost - P.prodLinMap.adjoint yStar =
    WithLp.toLp 2 (-P.linMap.adjoint yStar + P.cost, yStar) := by
  rw [prodCost_def, prodLinMap_adjoint_apply]
  exact (WithLp.equiv 2 (Z × H)).injective (Prod.ext (sub_eq_neg_add _ _) (by simp))
/-- Equivalence between `P.dualFeasible` and `P.prodCone.dualFeasible`. -/
theorem mem_dualFeasible_iff_prod {P : ConicTensorProgram Z H} {yStar : H} :
    yStar ∈ P.dualFeasible ↔ yStar ∈ P.prodCone.dualFeasible P.prodLinMap P.prodCost := by
  rw [ProperCone.mem_dualFeasible_iff, prodCone_def, ProperCone.innerDual_prodLp,
    ProperCone.mem_prodLp_iff, mem_dualFeasible_iff, prodCost_sub_adj, WithLp.toLp_fst,
    WithLp.toLp_snd, and_comm]
/-- Exact equivalence between `P.dualOptVal` and `P.prodCone.dualOptVal`. -/
theorem dualOptVal_eq_prod :
    P.dualOptVal = P.prodCone.dualOptVal P.prodLinMap P.prodRhs P.prodCost := by
  rw [dualOptVal_def, ProperCone.dualOptVal_def]; congr 1; ext v
  simp only [Set.mem_image, prodRhs_def, mem_dualFeasible_iff_prod]
/-- Universal upper-bound characterization of `P.dualOptVal` in `EReal`. -/
theorem dualOptVal_le_iff {P : ConicTensorProgram Z H} {v : EReal} : P.dualOptVal ≤ v ↔
    ∀ yStar ∈ P.dualFeasible, (inner ℝ (-P.offset) yStar : EReal) ≤ v := by
  rw [dualOptVal_def, sSup_le_iff, Set.forall_mem_image]
/-- Every dual feasible `y*` lower-bounds `P.dualOptVal`. -/
theorem le_dualOptVal_of_dualFeasible {P : ConicTensorProgram Z H} {yStar : H}
    (hy : yStar ∈ P.dualFeasible) : (inner ℝ (-P.offset) yStar : EReal) ≤ P.dualOptVal :=
  le_sSup ⟨yStar, hy, rfl⟩
/-- Equivalence between `P.IsDualOptimal yStar` and `P.prodCone.IsDualOptimal`. -/
theorem isDualOptimal_iff_prod {P : ConicTensorProgram Z H} {yStar : H} : P.IsDualOptimal yStar ↔
    P.prodCone.IsDualOptimal P.prodLinMap P.prodRhs P.prodCost yStar := by
  simp only [isDualOptimal_iff, ProperCone.isDualOptimal_iff, ← mem_dualFeasible_iff_prod,
    prodRhs_def]
/-- Equivalence between `P.HasDualSlater` and `P.prodCone.HasDualSlater`. -/
theorem hasDualSlater_iff_prod {P : ConicTensorProgram Z H} :
    P.HasDualSlater ↔ P.prodCone.HasDualSlater P.prodLinMap P.prodCost := by
  rw [hasDualSlater_iff, ProperCone.hasDualSlater_iff]; refine exists_congr fun yStar ↦ ?_
  rw [prodCost_sub_adj, prodCone_def, ProperCone.innerDual_prodLp,
    ProperCone.mem_interior_prodLp_iff, WithLp.toLp_fst, WithLp.toLp_snd]
/-- Pointwise weak duality (`paperv2.tex` Lemma `L529–534`). -/
theorem weak_duality_of_mem {P : ConicTensorProgram Z H} {z : Z} {yStar : H}
    (hz : z ∈ P.primalFeasible) (hy : yStar ∈ P.dualFeasible) :
    inner ℝ (-P.offset) yStar ≤ inner ℝ P.cost z := by
  have h := ProperCone.weak_duality_of_mem (mem_primalFeasible_iff_prod.mp hz)
    (mem_dualFeasible_iff_prod.mp hy)
  rwa [prodRhs_def, inner_prodCost, WithLp.toLp_fst] at h
/-- Unconditional `EReal` weak duality between `(DSDTO)` and `(SDTO)`. -/
theorem dualOptVal_le_primalOptVal : P.dualOptVal ≤ P.primalOptVal :=
  dualOptVal_eq_prod P ▸ primalOptVal_eq_prod P ▸
    P.prodCone.dualOptVal_le_primalOptVal P.prodLinMap P.prodRhs P.prodCost
/-- Dual feasibility lower-bounds `P.primalOptVal` (`paperv2.tex` Lemma `L529–534`). -/
theorem le_primalOptVal_of_dualFeasible {P : ConicTensorProgram Z H} {yStar : H}
    (hy : yStar ∈ P.dualFeasible) : (inner ℝ (-P.offset) yStar : EReal) ≤ P.primalOptVal :=
  (le_dualOptVal_of_dualFeasible hy).trans P.dualOptVal_le_primalOptVal
/-- Dual Slater strong conic duality for `(SDTO)`/`(DSDTO)`. -/
theorem HasDualSlater.dualOptVal_eq_primalOptVal {P : ConicTensorProgram Z H}
    (hD : P.HasDualSlater) : P.dualOptVal = P.primalOptVal :=
  dualOptVal_eq_prod P ▸ primalOptVal_eq_prod P ▸
    (hasDualSlater_iff_prod.mp hD).dualOptVal_eq_primalOptVal
/-- Primal Slater strong conic duality when `H` is finite-dimensional. -/
theorem HasPrimalSlater.dualOptVal_eq_primalOptVal [FiniteDimensional ℝ H]
    {P : ConicTensorProgram Z H} (hP : P.HasPrimalSlater) : P.dualOptVal = P.primalOptVal :=
  dualOptVal_eq_prod P ▸ primalOptVal_eq_prod P ▸
    (hasPrimalSlater_iff_prod.mp hP).dualOptVal_eq_primalOptVal
/-- Combined Slater conic KKT theorem for `(SDTO)`/`(DSDTO)`. -/
theorem exists_kkt_of_hasPrimalSlater_of_hasDualSlater [FiniteDimensional ℝ H]
    {P : ConicTensorProgram Z H} (hP : P.HasPrimalSlater) (hD : P.HasDualSlater) :
    ⊥ < P.dualOptVal ∧ P.dualOptVal = P.primalOptVal ∧ P.primalOptVal < ⊤ ∧
      ∃ z yStar, P.IsPrimalOptimal z ∧ P.IsDualOptimal yStar ∧
        inner ℝ z (-P.linMap.adjoint yStar + P.cost) = 0 ∧
        inner ℝ (P.linMap z + P.offset) yStar = 0 := by
  have ⟨z₀, hz₀, hy₀⟩ := hP; have ⟨y₀, hzD, hyD⟩ := hD; have heq := hP.dualOptVal_eq_primalOptVal
  have hbot : ⊥ < P.dualOptVal := (EReal.bot_lt_coe _).trans_le
    (le_dualOptVal_of_dualFeasible ⟨interior_subset hyD, interior_subset hzD⟩)
  have htop : P.primalOptVal < ⊤ := (primalOptVal_le_of_primalFeasible
    ⟨interior_subset hz₀, interior_subset hy₀⟩).trans_lt (EReal.coe_lt_top _)
  obtain ⟨w, hwOpt, hwEq⟩ := (hasDualSlater_iff_prod.mp hD
    ).exists_isPrimalOptimal_of_dualOptVal_lt_top (dualOptVal_eq_prod P ▸ heq ▸ htop)
  obtain ⟨yStar, hyOpt, hyEq⟩ := (hasPrimalSlater_iff_prod.mp hP
    ).exists_isDualOptimal_of_bot_lt_primalOptVal (primalOptVal_eq_prod P ▸ heq ▸ hbot)
  have hw := hwOpt.1
  rw [ProperCone.mem_primalFeasible_iff, mem_prodCone_iff, prodLinMap_apply, prodRhs_def] at hw
  have hw_eq : w = WithLp.toLp 2 (w.fst, P.linMap w.fst + P.offset) :=
    (WithLp.equiv 2 (Z × H)).injective (Prod.ext rfl (snd_eq hw.2))
  have hzOpt : P.IsPrimalOptimal w.fst := isPrimalOptimal_iff_prod.mpr (hw_eq ▸ hwOpt)
  have hyOpt' : P.IsDualOptimal yStar := isDualOptimal_iff_prod.mpr hyOpt
  rw [inner_prodCost, ← dualOptVal_eq_prod] at hwEq
  rw [← primalOptVal_eq_prod, prodRhs_def] at hyEq
  have hval := EReal.coe_eq_coe_iff.mp (hwEq.trans (heq.trans hyEq.symm))
  rw [real_inner_comm, inner_neg_left] at hval
  have h1 : 0 ≤ inner ℝ w.fst (-P.linMap.adjoint yStar + P.cost) := hyOpt'.1.2 hzOpt.1.1
  have h2 : 0 ≤ inner ℝ (P.linMap w.fst + P.offset) yStar := hyOpt'.1.1 hzOpt.1.2
  have hsum : inner ℝ w.fst (-P.linMap.adjoint yStar + P.cost) +
      inner ℝ (P.linMap w.fst + P.offset) yStar = 0 := by
    rw [inner_add_right, inner_neg_right, P.linMap.adjoint_inner_right, inner_add_left]; linarith
  exact ⟨hbot, heq, htop, w.fst, yStar, hzOpt, hyOpt', by linarith, by linarith⟩
end DualAndStrongDuality
end ConicTensorProgram

/-- Explicit counterexample disproving the `L530` objective typo (`⟨c, y⟩` vs `⟨c, z⟩`). -/
theorem counterexample_L530_primalObjective_typo :
    let P : ConicTensorProgram ℝ ℝ :=
      ⟨ProperCone.positive ℝ ℝ, ProperCone.positive ℝ ℝ, .id ℝ ℝ, -1, 1⟩
    (1 : ℝ) ∈ P.primalFeasible ∧ P.primalOptVal = (1 : EReal) ∧
      (inner ℝ P.cost (P.linMap 1 + P.offset) : EReal) < P.primalOptVal := by
  intro P; have h1 : (1 : ℝ) ∈ P.primalFeasible := by simp [P]
  have hopt : P.primalOptVal = (1 : EReal) := le_antisymm
    (by simpa [P] using ConicTensorProgram.primalOptVal_le_of_primalFeasible h1)
    (ConicTensorProgram.le_primalOptVal_iff.mpr fun z hz ↦ EReal.coe_le_coe_iff.mpr
      (by simpa [P] using ProperCone.mem_positive.mp hz.2))
  exact ⟨h1, hopt, by rw [hopt]; simp [P]⟩

/-! ### Remark `rmk.pair` and lifted formulation `(LSDTO)` -/
section RayLiftAndLSDTO
variable {m : ℕ} {d : Fin m → ℕ} {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
/-- Finite family of rank-one product tensors extracted from `x : RealLiftSpace d r`. -/
noncomputable def realLiftRays (d : Fin m → ℕ) (r : ℕ) (x : RealLiftSpace d r) :
    Fin r → RealTensorSpace d := fun i ↦ realProdTensor fun k ↦ x i k
lemma realLiftRays_def (d : Fin m → ℕ) (r : ℕ) (x : RealLiftSpace d r) :
    realLiftRays d r x = fun i ↦ realProdTensor fun k ↦ x i k := by rfl
@[simp, grind =] lemma realLiftRays_apply (d : Fin m → ℕ) (r : ℕ) (x : RealLiftSpace d r)
    (i : Fin r) : realLiftRays d r x i = realProdTensor fun k ↦ x i k := by rfl
/-- The sum of `realLiftRays d r x` equals `realLiftMap d r x`. -/
theorem sum_realLiftRays_eq_realLiftMap (d : Fin m → ℕ) (r : ℕ) (x : RealLiftSpace d r) :
    (∑ i : Fin r, realLiftRays d r x i) = realLiftMap d r x := by rw [realLiftMap_def]; rfl
/-- Every nonzero ray in `realLiftRays d r x` spans an extreme ray of `realPsdtCone d`. -/
theorem isExtremeRay_realLiftRays {r : ℕ} (x : RealLiftSpace d r) {i : Fin r}
    (hne : realLiftRays d r x i ≠ 0) : IsExtremeRay (realPsdtCone d) (realLiftRays d r x i) :=
  isExtremeRay_realProdTensor fun k hk ↦ hne ((realProdTensor_eq_zero_iff _).mpr ⟨k, hk⟩)
/-- Finite family of rank-one product tensors extracted from `x : HermLiftSpace d r`. -/
noncomputable def hermLiftRays (d : Fin m → ℕ) (r : ℕ) (x : HermLiftSpace d r) :
    Fin r → HermTensorSpace d := fun i ↦ hermProdTensor fun k ↦ x i k
lemma hermLiftRays_def (d : Fin m → ℕ) (r : ℕ) (x : HermLiftSpace d r) :
    hermLiftRays d r x = fun i ↦ hermProdTensor fun k ↦ x i k := by rfl
@[simp, grind =] lemma hermLiftRays_apply (d : Fin m → ℕ) (r : ℕ) (x : HermLiftSpace d r)
    (i : Fin r) : hermLiftRays d r x i = hermProdTensor fun k ↦ x i k := by rfl
/-- The sum of `hermLiftRays d r x` equals `hermLiftMap d r x`. -/
theorem sum_hermLiftRays_eq_hermLiftMap (d : Fin m → ℕ) (r : ℕ) (x : HermLiftSpace d r) :
    (∑ i : Fin r, hermLiftRays d r x i) = hermLiftMap d r x := by rw [hermLiftMap_def]; rfl
/-- Every nonzero ray in `hermLiftRays d r x` spans an extreme ray of `hermPsdtCone d`. -/
theorem isExtremeRay_hermLiftRays {r : ℕ} (x : HermLiftSpace d r) {i : Fin r}
    (hne : hermLiftRays d r x i ≠ 0) : IsExtremeRay (hermPsdtCone d) (hermLiftRays d r x i) :=
  isExtremeRay_hermProdTensor fun k hk ↦ hne ((hermProdTensor_eq_zero_iff _).mpr ⟨k, hk⟩)
private lemma lift_of_rays_aux {𝕜 E : Type*} [RCLike 𝕜] [AddCommMonoid E] [Module ℝ E]
    (hm : 0 < m) (prod : (∀ k, EuclideanSpace 𝕜 (Fin (d k))) → E)
    (hupd : ∀ (u : ∀ k, EuclideanSpace 𝕜 (Fin (d k))) (k₀ : Fin m) (c : ℝ),
      prod (Function.update u k₀ (c • u k₀)) = (c ^ 2) • prod u)
    (𝒞 : Finset E) (h𝒞 : ∀ p ∈ 𝒞, ∃ u, p = prod u) {lam : E → ℝ} (hlam : ∀ p ∈ 𝒞, 0 ≤ lam p) :
    ∃ f : Fin 𝒞.card → ∀ k, EuclideanSpace 𝕜 (Fin (d k)),
      (∑ i : Fin 𝒞.card, prod (f i)) = ∑ p ∈ 𝒞, lam p • p := by
  classical
  choose u hu using fun p : ↥(𝒞 : Set E) ↦ h𝒞 p.1 p.2
  let e := (Fintype.equivFin ↥(𝒞 : Set E)).trans (Fin.castOrderIso (Fintype.card_coe 𝒞)).toEquiv
  refine ⟨fun i ↦ Function.update (u (e.symm i)) ⟨0, hm⟩
    (Real.sqrt (lam (e.symm i).1) • u (e.symm i) ⟨0, hm⟩), ?_⟩
  simp_rw [hupd, Real.sq_sqrt (hlam _ (e.symm _).2), ← hu (e.symm _)]
  exact (Equiv.sum_comp e.symm (fun p : ↥(𝒞 : Set E) ↦ lam p.1 • p.1)).trans
    (Finset.sum_coe_sort 𝒞 fun p ↦ lam p • p)
/-- Converse half of `rmk.pair` (real case). -/
theorem exists_realLift_eq_sum_smul (hm : 0 < m) (𝒞 : Finset (RealTensorSpace d))
    (h𝒞 : ∀ p ∈ 𝒞, ∃ u : ∀ k, EuclideanSpace ℝ (Fin (d k)), p = realProdTensor u)
    {lam : RealTensorSpace d → ℝ} (hlam : ∀ p ∈ 𝒞, 0 ≤ lam p) :
    ∃ x : RealLiftSpace d 𝒞.card, realLiftMap d 𝒞.card x = ∑ p ∈ 𝒞, lam p • p :=
  let ⟨f, hf⟩ := lift_of_rays_aux hm realProdTensor realProdTensor_update_smul 𝒞 h𝒞 hlam
  ⟨WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (f i), by simpa [realLiftMap_def] using hf⟩
/-- Converse half of `rmk.pair` (Hermitian case). -/
theorem exists_hermLift_eq_sum_smul (hm : 0 < m) (𝒞 : Finset (HermTensorSpace d))
    (h𝒞 : ∀ p ∈ 𝒞, ∃ u : ∀ k, EuclideanSpace ℂ (Fin (d k)), p = hermProdTensor u)
    {lam : HermTensorSpace d → ℝ} (hlam : ∀ p ∈ 𝒞, 0 ≤ lam p) :
    ∃ x : HermLiftSpace d 𝒞.card, hermLiftMap d 𝒞.card x = ∑ p ∈ 𝒞, lam p • p :=
  let ⟨f, hf⟩ := lift_of_rays_aux hm hermProdTensor hermProdTensor_update_smul 𝒞 h𝒞 hlam
  ⟨WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (f i), by simpa [hermLiftMap_def] using hf⟩
/-- Feasible set for lifted real `(LSDTO)` (`eq.LSDT`, objective `⟨c, z⟩`). -/
def liftedPrimalFeasibleReal (P : ConicTensorProgram Z (RealTensorSpace d)) (r : ℕ) :
    Set (Z × RealLiftSpace d r) :=
  {zx | zx.1 ∈ P.coneZ ∧ P.linMap zx.1 + P.offset = realLiftMap d r zx.2}
lemma liftedPrimalFeasibleReal_def (P : ConicTensorProgram Z (RealTensorSpace d)) (r : ℕ) :
    liftedPrimalFeasibleReal P r =
      {zx | zx.1 ∈ P.coneZ ∧ P.linMap zx.1 + P.offset = realLiftMap d r zx.2} := by rfl
@[simp, grind =] lemma mem_liftedPrimalFeasibleReal_iff
    {P : ConicTensorProgram Z (RealTensorSpace d)} {r : ℕ} {zx : Z × RealLiftSpace d r} :
    zx ∈ liftedPrimalFeasibleReal P r ↔
      zx.1 ∈ P.coneZ ∧ P.linMap zx.1 + P.offset = realLiftMap d r zx.2 := by rfl
/-- Feasible set for lifted complex Hermitian `(LSDTO)` (`eq.LSDT`). -/
def liftedPrimalFeasibleHerm (P : ConicTensorProgram Z (HermTensorSpace d)) (r : ℕ) :
    Set (Z × HermLiftSpace d r) :=
  {zx | zx.1 ∈ P.coneZ ∧ P.linMap zx.1 + P.offset = hermLiftMap d r zx.2}
lemma liftedPrimalFeasibleHerm_def (P : ConicTensorProgram Z (HermTensorSpace d)) (r : ℕ) :
    liftedPrimalFeasibleHerm P r =
      {zx | zx.1 ∈ P.coneZ ∧ P.linMap zx.1 + P.offset = hermLiftMap d r zx.2} := by rfl
@[simp, grind =] lemma mem_liftedPrimalFeasibleHerm_iff
    {P : ConicTensorProgram Z (HermTensorSpace d)} {r : ℕ} {zx : Z × HermLiftSpace d r} :
    zx ∈ liftedPrimalFeasibleHerm P r ↔
      zx.1 ∈ P.coneZ ∧ P.linMap zx.1 + P.offset = hermLiftMap d r zx.2 := by rfl
/-- Optimal value of lifted real `(LSDTO)` (`eq.LSDT`). -/
noncomputable def liftedOptValReal (P : ConicTensorProgram Z (RealTensorSpace d)) (r : ℕ) :
    EReal := sInf ((fun zx ↦ (inner ℝ P.cost zx.1 : EReal)) '' liftedPrimalFeasibleReal P r)
lemma liftedOptValReal_def (P : ConicTensorProgram Z (RealTensorSpace d)) (r : ℕ) :
    liftedOptValReal P r =
      sInf ((fun zx ↦ (inner ℝ P.cost zx.1 : EReal)) '' liftedPrimalFeasibleReal P r) := by rfl
/-- Optimal value of lifted complex Hermitian `(LSDTO)` (`eq.LSDT`). -/
noncomputable def liftedOptValHerm (P : ConicTensorProgram Z (HermTensorSpace d)) (r : ℕ) :
    EReal := sInf ((fun zx ↦ (inner ℝ P.cost zx.1 : EReal)) '' liftedPrimalFeasibleHerm P r)
lemma liftedOptValHerm_def (P : ConicTensorProgram Z (HermTensorSpace d)) (r : ℕ) :
    liftedOptValHerm P r =
      sInf ((fun zx ↦ (inner ℝ P.cost zx.1 : EReal)) '' liftedPrimalFeasibleHerm P r) := by rfl
private lemma primalOptVal_le_lifted_aux {E Lift : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : ConicTensorProgram Z E} (K : ProperCone ℝ E)
    (hcone : P.coneT = K) (liftMap : Lift → E) (hmem : ∀ x, liftMap x ∈ K) :
    P.primalOptVal ≤ sInf ((fun zx : Z × Lift ↦ (inner ℝ P.cost zx.1 : EReal)) ''
      {zx | zx.1 ∈ P.coneZ ∧ P.linMap zx.1 + P.offset = liftMap zx.2}) := by
  rw [le_sInf_iff, Set.forall_mem_image]; rintro ⟨z, x⟩ ⟨hz, heq⟩
  exact P.primalOptVal_le_of_primalFeasible ⟨hz, heq ▸ hcone ▸ hmem x⟩
private lemma lifted_eq_primalOptVal_aux {E Lift : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {P : ConicTensorProgram Z E} (K : ProperCone ℝ E)
    (hcone : P.coneT = K) (liftMap : Lift → E) (hmem : ∀ x, liftMap x ∈ K)
    (hsurj : ∀ w ∈ K, ∃ x : Lift, liftMap x = w) :
    sInf ((fun zx : Z × Lift ↦ (inner ℝ P.cost zx.1 : EReal)) ''
      {zx | zx.1 ∈ P.coneZ ∧ P.linMap zx.1 + P.offset = liftMap zx.2}) = P.primalOptVal := by
  refine le_antisymm ?_ (primalOptVal_le_lifted_aux K hcone liftMap hmem)
  rw [ConicTensorProgram.le_primalOptVal_iff]; intro z ⟨hzZ, hzT⟩
  obtain ⟨x, hx⟩ := hsurj _ (hcone ▸ hzT); exact sInf_le ⟨(z, x), ⟨hzZ, hx.symm⟩, rfl⟩
/-- Any lifted real feasible point upper-bounds `P.primalOptVal`. -/
theorem primalOptVal_le_liftedOptValReal {P : ConicTensorProgram Z (RealTensorSpace d)}
    (hcone : P.coneT = realPsdtCone d) (r : ℕ) : P.primalOptVal ≤ liftedOptValReal P r :=
  primalOptVal_le_lifted_aux (realPsdtCone d) hcone (realLiftMap d r)
    (realLiftMap_mem_realPsdtCone d r)
/-- Exact equivalence between real `(LSDTO)` and `(SDTO)` for compact size `r`. -/
theorem liftedOptValReal_eq_primalOptVal {P : ConicTensorProgram Z (RealTensorSpace d)}
    (hcone : P.coneT = realPsdtCone d) {r : ℕ} (hr : IsCompactFactorizationSizeReal d r) :
    liftedOptValReal P r = P.primalOptVal :=
  lifted_eq_primalOptVal_aux (realPsdtCone d) hcone (realLiftMap d r)
    (realLiftMap_mem_realPsdtCone d r) fun w hw ↦ let ⟨x, hx⟩ := hr w hw
      ⟨WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (x i), by simp [realLiftMap_def, hx]⟩
/-- Any lifted Hermitian feasible point upper-bounds `P.primalOptVal`. -/
theorem primalOptVal_le_liftedOptValHerm {P : ConicTensorProgram Z (HermTensorSpace d)}
    (hcone : P.coneT = hermPsdtCone d) (r : ℕ) : P.primalOptVal ≤ liftedOptValHerm P r :=
  primalOptVal_le_lifted_aux (hermPsdtCone d) hcone (hermLiftMap d r)
    (hermLiftMap_mem_hermPsdtCone d r)
/-- Exact equivalence between Hermitian `(LSDTO)` and `(SDTO)` for compact size `r`. -/
theorem liftedOptValHerm_eq_primalOptVal {P : ConicTensorProgram Z (HermTensorSpace d)}
    (hcone : P.coneT = hermPsdtCone d) {r : ℕ} (hr : IsCompactFactorizationSizeHerm d r) :
    liftedOptValHerm P r = P.primalOptVal :=
  lifted_eq_primalOptVal_aux (hermPsdtCone d) hcone (hermLiftMap d r)
    (hermLiftMap_mem_hermPsdtCone d r) fun w hw ↦ let ⟨x, hx⟩ := hr w hw
      ⟨WithLp.toLp 2 fun i ↦ WithLp.toLp 2 (x i), by simp [hermLiftMap_def, hx]⟩
end RayLiftAndLSDTO

/-! ### Semi-infinite `(SemiDSDTO)`, relaxed dual `(RelDSDTO)`, and `(DRelDSDTO)` -/
namespace ConicTensorProgram
section DualRelaxedPrimal
variable {Z H : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] (P : ConicTensorProgram Z H) (𝒞 : Finset H)
/-- Primal feasible set of `(DRelDSDTO)` (`eq:rD2D`). -/
def dualRelaxedPrimalFeasible : Set Z := {z | z ∈ P.coneZ ∧ ∃ lam : ↥(𝒞 : Set H) → ℝ,
  (∀ p, 0 ≤ lam p) ∧ P.linMap z + P.offset = ∑ p : ↥(𝒞 : Set H), lam p • p.1}
lemma dualRelaxedPrimalFeasible_def : P.dualRelaxedPrimalFeasible 𝒞 =
    {z | z ∈ P.coneZ ∧ ∃ lam : ↥(𝒞 : Set H) → ℝ, (∀ p, 0 ≤ lam p) ∧
      P.linMap z + P.offset = ∑ p : ↥(𝒞 : Set H), lam p • p.1} := by rfl
@[simp, grind =] lemma mem_dualRelaxedPrimalFeasible_iff {P : ConicTensorProgram Z H}
    {𝒞 : Finset H} {z : Z} : z ∈ P.dualRelaxedPrimalFeasible 𝒞 ↔ z ∈ P.coneZ ∧
    ∃ lam : ↥(𝒞 : Set H) → ℝ, (∀ p, 0 ≤ lam p) ∧
      P.linMap z + P.offset = ∑ p : ↥(𝒞 : Set H), lam p • p.1 := by rfl
/-- Optimal value of `(DRelDSDTO)` (`eq:rD2D`, using true objective `⟨P.cost, z⟩`) in `EReal`. -/
noncomputable def dualRelaxedOptVal : EReal :=
  sInf ((fun z ↦ (inner ℝ P.cost z : EReal)) '' P.dualRelaxedPrimalFeasible 𝒞)
lemma dualRelaxedOptVal_def : P.dualRelaxedOptVal 𝒞 =
    sInf ((fun z ↦ (inner ℝ P.cost z : EReal)) '' P.dualRelaxedPrimalFeasible 𝒞) := by rfl
/-- Whenever `𝒞 ⊆ P.coneT`, `(DRelDSDTO)` is an inner restriction of `(SDTO)`. -/
theorem primalOptVal_le_dualRelaxedOptVal {P : ConicTensorProgram Z H} {𝒞 : Finset H}
    (h𝒞 : (𝒞 : Set H) ⊆ (P.coneT : Set H)) : P.primalOptVal ≤ P.dualRelaxedOptVal 𝒞 := by
  rw [dualRelaxedOptVal_def, le_sInf_iff, Set.forall_mem_image]
  rintro z ⟨hzZ, lam, hlam, heq⟩; refine P.primalOptVal_le_of_primalFeasible ⟨hzZ, heq ▸ ?_⟩
  exact Submodule.sum_mem P.coneT.toPointedCone fun p _ ↦ P.coneT.smul_mem (h𝒞 p.2) (hlam p)
private noncomputable def drCone : ProperCone ℝ (WithLp 2 (Z × EuclideanSpace ℝ ↥(𝒞 : Set H))) :=
  P.coneZ.prodLp (ProperCone.nonnegOrthant ↥(𝒞 : Set H))
private noncomputable def drLin : WithLp 2 (Z × EuclideanSpace ℝ ↥(𝒞 : Set H)) →L[ℝ] H :=
  P.linMap.comp (WithLp.fstL 2 ℝ Z _) - (LinearMap.toContinuousLinearMap
    { toFun := fun lam : EuclideanSpace ℝ ↥(𝒞 : Set H) ↦ ∑ p : ↥(𝒞 : Set H), lam.ofLp p • p.1
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [mul_smul, Finset.smul_sum] }).comp (WithLp.sndL 2 ℝ Z _)
private lemma dr_cost (w : WithLp 2 (Z × EuclideanSpace ℝ ↥(𝒞 : Set H))) :
    inner ℝ (WithLp.toLp 2 (P.cost, (0 : EuclideanSpace ℝ ↥(𝒞 : Set H)))) w =
      inner ℝ P.cost w.fst := by
  rw [WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_zero_left, add_zero]; rfl
private lemma drOpt_eq : P.dualRelaxedOptVal 𝒞 =
    (P.drCone 𝒞).primalOptVal (P.drLin 𝒞) (-P.offset) (WithLp.toLp 2 (P.cost, 0)) := by
  rw [dualRelaxedOptVal_def, ProperCone.primalOptVal_def]; congr 1; ext v; constructor
  · rintro ⟨z, ⟨hzZ, lam, hlam, heq⟩, rfl⟩
    refine ⟨WithLp.toLp 2 (z, WithLp.toLp 2 lam), ⟨?_, ?_⟩, ?_⟩
    · rw [drCone, ProperCone.mem_prodLp_iff, ProperCone.mem_nonnegOrthant_iff]; exact ⟨hzZ, hlam⟩
    · change P.linMap z - ∑ p : ↥(𝒞 : Set H), lam p • p.1 = -P.offset; rw [← heq]; abel
    · change (inner ℝ (WithLp.toLp 2 (P.cost, (0 : EuclideanSpace ℝ ↥(𝒞 : Set H)))) _ : EReal) = _
      rw [dr_cost, WithLp.toLp_fst]
  · rintro ⟨w, ⟨hwK, hwA⟩, rfl⟩
    rw [drCone, ProperCone.mem_prodLp_iff, ProperCone.mem_nonnegOrthant_iff] at hwK
    change P.linMap w.fst - ∑ p : ↥(𝒞 : Set H), w.snd.ofLp p • p.1 = -P.offset at hwA
    exact ⟨w.fst, ⟨hwK.1, w.snd.ofLp, hwK.2, by rw [← sub_neg_eq_add, ← hwA, sub_sub_cancel]⟩,
      by change _ = (inner ℝ (WithLp.toLp 2 (P.cost,
        (0 : EuclideanSpace ℝ ↥(𝒞 : Set H)))) w : EReal); rw [dr_cost]⟩
end DualRelaxedPrimal

section SemiAndRelaxedDual
variable {Z H : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (P : ConicTensorProgram Z H) (𝒞 : Finset H)
/-- Semi-infinite dual feasible set `(SemiDSDTO)` (`eq.semiD`). -/
def semiDualFeasible : Set H :=
  {yStar | (∀ p : H, IsExtremeRay P.coneT p → 0 ≤ inner ℝ yStar p) ∧
    -P.linMap.adjoint yStar + P.cost ∈ ProperCone.innerDual (P.coneZ : Set Z)}
lemma semiDualFeasible_def : P.semiDualFeasible =
    {yStar | (∀ p : H, IsExtremeRay P.coneT p → 0 ≤ inner ℝ yStar p) ∧
      -P.linMap.adjoint yStar + P.cost ∈ ProperCone.innerDual (P.coneZ : Set Z)} := by rfl
@[simp, grind =] lemma mem_semiDualFeasible_iff {P : ConicTensorProgram Z H} {yStar : H} :
    yStar ∈ P.semiDualFeasible ↔ (∀ p : H, IsExtremeRay P.coneT p → 0 ≤ inner ℝ yStar p) ∧
      -P.linMap.adjoint yStar + P.cost ∈ ProperCone.innerDual (P.coneZ : Set Z) := by rfl
/-- Semi-infinite dual optimal value `(SemiDSDTO)`. -/
noncomputable def semiDualOptVal : EReal :=
  sSup ((fun yStar ↦ (inner ℝ (-P.offset) yStar : EReal)) '' P.semiDualFeasible)
lemma semiDualOptVal_def : P.semiDualOptVal =
    sSup ((fun yStar ↦ (inner ℝ (-P.offset) yStar : EReal)) '' P.semiDualFeasible) := by rfl
/-- Finite cutting-plane relaxed dual feasible set `(RelDSDTO)` (`eq:rD2`). -/
def relaxedDualFeasible : Set H := {yStar | (∀ p ∈ 𝒞, 0 ≤ inner ℝ yStar p) ∧
  -P.linMap.adjoint yStar + P.cost ∈ ProperCone.innerDual (P.coneZ : Set Z)}
lemma relaxedDualFeasible_def : P.relaxedDualFeasible 𝒞 = {yStar | (∀ p ∈ 𝒞, 0 ≤ inner ℝ yStar p)
    ∧ -P.linMap.adjoint yStar + P.cost ∈ ProperCone.innerDual (P.coneZ : Set Z)} := by rfl
@[simp, grind =] lemma mem_relaxedDualFeasible_iff {P : ConicTensorProgram Z H}
    {𝒞 : Finset H} {yStar : H} : yStar ∈ P.relaxedDualFeasible 𝒞 ↔
    (∀ p ∈ 𝒞, 0 ≤ inner ℝ yStar p) ∧
      -P.linMap.adjoint yStar + P.cost ∈ ProperCone.innerDual (P.coneZ : Set Z) := by rfl
/-- Relaxed dual optimal value `ub_relax` of `(RelDSDTO)` (`eq:rD2`) in `EReal`. -/
noncomputable def relaxedDualOptVal : EReal :=
  sSup ((fun yStar ↦ (inner ℝ (-P.offset) yStar : EReal)) '' P.relaxedDualFeasible 𝒞)
lemma relaxedDualOptVal_def : P.relaxedDualOptVal 𝒞 =
    sSup ((fun yStar ↦ (inner ℝ (-P.offset) yStar : EReal)) '' P.relaxedDualFeasible 𝒞) := by rfl
/-- Whenever `𝒞 ⊆ P.coneT`, `(RelDSDTO)` outer-relaxes `(DSDTO)`. -/
theorem dualOptVal_le_relaxedDualOptVal {P : ConicTensorProgram Z H} {𝒞 : Finset H}
    (h𝒞 : (𝒞 : Set H) ⊆ (P.coneT : Set H)) : P.dualOptVal ≤ P.relaxedDualOptVal 𝒞 := by
  rw [dualOptVal_le_iff]; intro yStar hy
  exact le_sSup ⟨yStar, ⟨fun p hp ↦ (real_inner_comm yStar p).symm ▸ hy.1 (h𝒞 hp), hy.2⟩, rfl⟩
/-- Under primal Slater (`FiniteDimensional ℝ H`), `P.primalOptVal ≤ P.relaxedDualOptVal 𝒞`. -/
theorem primalOptVal_le_relaxedDualOptVal_of_hasPrimalSlater [FiniteDimensional ℝ H]
    {P : ConicTensorProgram Z H} (hP : P.HasPrimalSlater) {𝒞 : Finset H}
    (h𝒞 : (𝒞 : Set H) ⊆ (P.coneT : Set H)) : P.primalOptVal ≤ P.relaxedDualOptVal 𝒞 :=
  hP.dualOptVal_eq_primalOptVal ▸ dualOptVal_le_relaxedDualOptVal h𝒞
/-- Under dual Slater, `P.primalOptVal ≤ P.relaxedDualOptVal 𝒞`. -/
theorem primalOptVal_le_relaxedDualOptVal_of_hasDualSlater {P : ConicTensorProgram Z H}
    (hD : P.HasDualSlater) {𝒞 : Finset H} (h𝒞 : (𝒞 : Set H) ⊆ (P.coneT : Set H)) :
    P.primalOptVal ≤ P.relaxedDualOptVal 𝒞 :=
  hD.dualOptVal_eq_primalOptVal ▸ dualOptVal_le_relaxedDualOptVal h𝒞
/-- Adding cuts makes `P.relaxedDualOptVal 𝒞` monotonically non-increasing. -/
theorem relaxedDualOptVal_antitone {P : ConicTensorProgram Z H} {𝒞₁ 𝒞₂ : Finset H}
    (hsub : 𝒞₁ ⊆ 𝒞₂) : P.relaxedDualOptVal 𝒞₂ ≤ P.relaxedDualOptVal 𝒞₁ :=
  sSup_le fun _ ⟨yStar, hy, h⟩ ↦ h ▸ le_sSup ⟨yStar, ⟨fun p hp ↦ hy.1 p (hsub hp), hy.2⟩, rfl⟩
private lemma dr_sub_adj (yStar : H) :
    (WithLp.toLp 2 (P.cost, (0 : EuclideanSpace ℝ ↥(𝒞 : Set H)))) - (P.drLin 𝒞).adjoint yStar =
      WithLp.toLp 2 (-P.linMap.adjoint yStar + P.cost,
        WithLp.toLp 2 fun p : ↥(𝒞 : Set H) ↦ inner ℝ yStar p.1) := by
  suffices (P.drLin 𝒞).adjoint yStar = WithLp.toLp 2 (P.linMap.adjoint yStar,
      -WithLp.toLp 2 fun p : ↥(𝒞 : Set H) ↦ inner ℝ yStar p.1) from
    this ▸ (WithLp.equiv 2 (Z × EuclideanSpace ℝ ↥(𝒞 : Set H))).injective
      (Prod.ext (sub_eq_neg_add _ _) (by simp))
  apply ext_inner_left ℝ; intro w
  rw [ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply, WithLp.ofLp_toLp]
  change inner ℝ (P.linMap w.fst - ∑ p : ↥(𝒞 : Set H), w.snd.ofLp p • p.1) yStar = _
  rw [inner_sub_left, ← P.linMap.adjoint_inner_right, sum_inner, sub_eq_add_neg]; congr 1
  rw [WithLp.ofLp_toLp, inner_neg_right, PiLp.inner_apply]; congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [inner_smul_left, real_inner_comm p.1 yStar, mul_comm]
private lemma rdOpt_eq : P.relaxedDualOptVal 𝒞 =
    (P.drCone 𝒞).dualOptVal (P.drLin 𝒞) (-P.offset) (WithLp.toLp 2 (P.cost, 0)) := by
  rw [relaxedDualOptVal_def, ProperCone.dualOptVal_def]; congr 1; ext v
  refine exists_congr fun yStar ↦ and_congr_left fun _ ↦ ?_
  rw [ProperCone.mem_dualFeasible_iff, drCone, ProperCone.innerDual_prodLp,
    (ProperCone.isSelfDual_nonnegOrthant ↥(𝒞 : Set H)).innerDual_eq, ProperCone.mem_prodLp_iff,
    ProperCone.mem_nonnegOrthant_iff, mem_relaxedDualFeasible_iff, dr_sub_adj, WithLp.toLp_fst,
    WithLp.toLp_snd, WithLp.ofLp_toLp, Subtype.forall, and_comm]
  exact and_congr_left fun _ ↦ forall_congr' fun _ ↦ Iff.rfl
/-- Weak duality between `(RelDSDTO)` and `(DRelDSDTO)`. -/
theorem relaxedDualOptVal_le_dualRelaxedOptVal : P.relaxedDualOptVal 𝒞 ≤ P.dualRelaxedOptVal 𝒞 :=
  rdOpt_eq P 𝒞 ▸ drOpt_eq P 𝒞 ▸ (P.drCone 𝒞).dualOptVal_le_primalOptVal (P.drLin 𝒞) (-P.offset) _
/-- Strong duality between `(RelDSDTO)` and `(DRelDSDTO)` under dual Slater feasibility. -/
theorem relaxedDualOptVal_eq_dualRelaxedOptVal_of_dualSlater
    (hD : ∃ yStar : H, -P.linMap.adjoint yStar + P.cost ∈
      interior (ProperCone.innerDual (P.coneZ : Set Z) : Set Z) ∧ ∀ p ∈ 𝒞, 0 < inner ℝ yStar p) :
    P.relaxedDualOptVal 𝒞 = P.dualRelaxedOptVal 𝒞 := by
  rw [rdOpt_eq, drOpt_eq]; obtain ⟨yStar, hz, h𝒞⟩ := hD
  refine ProperCone.HasDualSlater.dualOptVal_eq_primalOptVal ⟨yStar, ?_⟩
  rw [drCone, ProperCone.innerDual_prodLp,
    (ProperCone.isSelfDual_nonnegOrthant ↥(𝒞 : Set H)).innerDual_eq,
    ProperCone.mem_interior_prodLp_iff, ProperCone.mem_interior_nonnegOrthant_iff, dr_sub_adj,
    WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp]
  exact ⟨hz, fun p ↦ h𝒞 p.1 p.2⟩
/-- Strong duality between `(RelDSDTO)` and `(DRelDSDTO)` under primal Slater feasibility. -/
theorem relaxedDualOptVal_eq_dualRelaxedOptVal_of_primalSlater [FiniteDimensional ℝ H]
    (hP : ∃ z ∈ interior (P.coneZ : Set Z), ∃ lam : ↥(𝒞 : Set H) → ℝ,
      (∀ p, 0 < lam p) ∧ P.linMap z + P.offset = ∑ p : ↥(𝒞 : Set H), lam p • p.1) :
    P.relaxedDualOptVal 𝒞 = P.dualRelaxedOptVal 𝒞 := by
  rw [rdOpt_eq, drOpt_eq]; obtain ⟨z, hz, lam, hlam, heq⟩ := hP
  refine ProperCone.HasPrimalSlater.dualOptVal_eq_primalOptVal
    ⟨WithLp.toLp 2 (z, WithLp.toLp 2 lam), ?_, ?_⟩
  · rw [drCone, ProperCone.mem_interior_prodLp_iff, ProperCone.mem_interior_nonnegOrthant_iff,
      WithLp.toLp_fst, WithLp.toLp_snd, WithLp.ofLp_toLp]; exact ⟨hz, hlam⟩
  · change P.linMap z - ∑ p : ↥(𝒞 : Set H), lam p • p.1 = -P.offset; rw [← heq]; abel
end SemiAndRelaxedDual
end ConicTensorProgram

section SemiDualPsdt
variable {m : ℕ} {d : Fin m → ℕ} {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [CompleteSpace Z]
/-- Semi-infinite `(SemiDSDTO)` equals `(DSDTO)` for `realPsdtCone d`. -/
theorem semiDualFeasible_realPsdtCone_eq_dualFeasible
    {P : ConicTensorProgram Z (RealTensorSpace d)} (hcone : P.coneT = realPsdtCone d) :
    P.semiDualFeasible = P.dualFeasible := by
  ext yStar; simp only [ConicTensorProgram.mem_semiDualFeasible_iff,
    ConicTensorProgram.mem_dualFeasible_iff, hcone, mem_innerDual_realPsdtCone_iff_isExtremeRay]
/-- Semi-infinite dual optimal value equals `P.dualOptVal` for `realPsdtCone d`. -/
theorem semiDualOptVal_realPsdtCone_eq_dualOptVal {P : ConicTensorProgram Z (RealTensorSpace d)}
    (hcone : P.coneT = realPsdtCone d) : P.semiDualOptVal = P.dualOptVal := by
  rw [ConicTensorProgram.semiDualOptVal_def, ConicTensorProgram.dualOptVal_def,
    semiDualFeasible_realPsdtCone_eq_dualFeasible hcone]
/-- Semi-infinite `(SemiDSDTO)` equals `(DSDTO)` for `hermPsdtCone d`. -/
theorem semiDualFeasible_hermPsdtCone_eq_dualFeasible
    {P : ConicTensorProgram Z (HermTensorSpace d)} (hcone : P.coneT = hermPsdtCone d) :
    P.semiDualFeasible = P.dualFeasible := by
  ext yStar; simp only [ConicTensorProgram.mem_semiDualFeasible_iff,
    ConicTensorProgram.mem_dualFeasible_iff, hcone, mem_innerDual_hermPsdtCone_iff_isExtremeRay]
/-- Semi-infinite dual optimal value equals `P.dualOptVal` for `hermPsdtCone d`. -/
theorem semiDualOptVal_hermPsdtCone_eq_dualOptVal {P : ConicTensorProgram Z (HermTensorSpace d)}
    (hcone : P.coneT = hermPsdtCone d) : P.semiDualOptVal = P.dualOptVal := by
  rw [ConicTensorProgram.semiDualOptVal_def, ConicTensorProgram.dualOptVal_def,
    semiDualFeasible_hermPsdtCone_eq_dualFeasible hcone]
private lemma sum_eq_fiberwise_card_smul {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {r : ℕ} (f : Fin r → E) {𝒞 : Finset E} (h𝒞 : ∀ i : Fin r, f i ∈ 𝒞) :
    ∃ lam : ↥(𝒞 : Set E) → ℝ, (∀ p, 0 ≤ lam p) ∧
      (∑ i : Fin r, f i) = ∑ p : ↥(𝒞 : Set E), lam p • p.1 := by
  classical
  let lamE : E → ℝ := fun p ↦ ((Finset.univ.filter fun i : Fin r ↦ f i = p).card : ℝ)
  refine ⟨fun p ↦ lamE p.1, fun _ ↦ Nat.cast_nonneg _, ?_⟩
  rw [show (∑ p : ↥(𝒞 : Set E), lamE p.1 • p.1) = ∑ p ∈ 𝒞, lamE p • p from
    Finset.sum_coe_sort 𝒞 fun p ↦ lamE p • p]
  exact (Finset.sum_fiberwise_of_maps_to (fun i _ ↦ h𝒞 i) f).symm.trans (Finset.sum_congr rfl
    fun p _ ↦ (Finset.sum_congr rfl fun _ hi ↦ (Finset.mem_filter.mp hi).2).trans
      (by simp [lamE, Nat.cast_smul_eq_nsmul]))
private lemma relaxedDual_le_of_lift_aux {E Lift : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {P : ConicTensorProgram Z E} {r : ℕ} {z : Z}
    {x : Lift} (liftMap : Lift → E) (rays : Lift → Fin r → E)
    (hsum_eq : (∑ i : Fin r, rays x i) = liftMap x)
    (hzx : z ∈ P.coneZ ∧ P.linMap z + P.offset = liftMap x) {𝒞 : Finset E}
    (h𝒞 : ∀ i : Fin r, rays x i ∈ 𝒞) : P.relaxedDualOptVal 𝒞 ≤ (inner ℝ P.cost z : EReal) := by
  obtain ⟨lam, hlam, hsum⟩ := sum_eq_fiberwise_card_smul (rays x) h𝒞
  exact (P.relaxedDualOptVal_le_dualRelaxedOptVal 𝒞).trans
    (sInf_le ⟨z, ⟨hzx.1, lam, hlam, by rw [hzx.2, ← hsum_eq, hsum]⟩, rfl⟩)
/-- Pairing bound (`paperv2.tex` `lem.pair`) for real `(LSDTO)`: `ub_relax ≤ ⟨P.cost, z⟩`. -/
theorem relaxedDualOptVal_le_of_liftedPrimalFeasibleReal
    {P : ConicTensorProgram Z (RealTensorSpace d)} {r : ℕ} {z : Z} {x : RealLiftSpace d r}
    (hzx : (z, x) ∈ liftedPrimalFeasibleReal P r)
    {𝒞 : Finset (RealTensorSpace d)} (h𝒞 : ∀ i : Fin r, realLiftRays d r x i ∈ 𝒞) :
    P.relaxedDualOptVal 𝒞 ≤ (inner ℝ P.cost z : EReal) :=
  relaxedDual_le_of_lift_aux (realLiftMap d r) (realLiftRays d r)
    (sum_realLiftRays_eq_realLiftMap d r x) hzx h𝒞
/-- Pairing bound (`paperv2.tex` `lem.pair`) for Hermitian `(LSDTO)`. -/
theorem relaxedDualOptVal_le_of_liftedPrimalFeasibleHerm
    {P : ConicTensorProgram Z (HermTensorSpace d)} {r : ℕ} {z : Z} {x : HermLiftSpace d r}
    (hzx : (z, x) ∈ liftedPrimalFeasibleHerm P r)
    {𝒞 : Finset (HermTensorSpace d)} (h𝒞 : ∀ i : Fin r, hermLiftRays d r x i ∈ 𝒞) :
    P.relaxedDualOptVal 𝒞 ≤ (inner ℝ P.cost z : EReal) :=
  relaxedDual_le_of_lift_aux (hermLiftMap d r) (hermLiftRays d r)
    (sum_hermLiftRays_eq_hermLiftMap d r x) hzx h𝒞
end SemiDualPsdt
/-- Explicit counterexample tying `counterexample_L530_primalObjective_typo` to `(LSDTO)`
(`L540`), `(C)`/`(SDTO)` (`L647`), and `(DRelDSDTO)` (`L734`) in
`RealTensorSpace (fun _ : Fin 1 ↦ 1)`: `z = I` is feasible for `(SDTO)`, `(LSDTO)`, and
`(DRelDSDTO)` with optimal value `1`, while the misprinted objective `⟨c, y⟩ = ⟨c, Ψ(x)⟩` evaluates
to `0 < 1`. -/
theorem counterexample_L540_L734_objective_typo :
    let d : Fin 1 → ℕ := fun _ ↦ 1
    let P : ConicTensorProgram (RealTensorSpace d) (RealTensorSpace d) :=
      ⟨realPsdtCone d, realPsdtCone d, .id ℝ _, -realId d, realId d⟩
    let x : RealLiftSpace d 1 := 0
    (realId d, x) ∈ liftedPrimalFeasibleReal P 1 ∧
      realId d ∈ P.dualRelaxedPrimalFeasible {realId d} ∧
      P.primalOptVal = (1 : EReal) ∧
      liftedOptValReal P 1 = (1 : EReal) ∧
      P.dualRelaxedOptVal {realId d} = (1 : EReal) ∧
      (inner ℝ P.cost (realLiftMap d 1 x) : EReal) < P.primalOptVal := by
  intro d P x
  have hzero : realLiftMap d 1 x = 0 := by
    rw [realLiftMap_def]; exact Finset.sum_eq_zero fun i _ ↦ realProdTensor_zero (by decide)
  have hid_mem : realId d ∈ realPsdtCone d := realId_mem_realPsdtCone d
  have hlin : P.linMap (realId d) + P.offset = realLiftMap d 1 x := by
    change realId d + -realId d = realLiftMap d 1 x; rw [add_neg_cancel, hzero]
  have hfeasL : (realId d, x) ∈ liftedPrimalFeasibleReal P 1 := ⟨hid_mem, hlin⟩
  have hfeasDR : realId d ∈ P.dualRelaxedPrimalFeasible {realId d} :=
    ⟨hid_mem, fun _ ↦ 0, fun _ ↦ le_rfl, by simp [P]⟩
  have hfeasP : realId d ∈ P.primalFeasible := ⟨hid_mem, hlin ▸ hzero ▸ (realPsdtCone d).zero_mem⟩
  have hid_inner : inner ℝ (realId d) (realId d) = 1 := by
    rw [inner_realId_left, toMatrix_realId, Matrix.trace_one, card_tensorIdx_eq, ambientDim_def]
    simp [d]
  have hlb : (1 : EReal) ≤ P.primalOptVal := by
    rw [ConicTensorProgram.le_primalOptVal_iff]; intro z ⟨_, hzT⟩
    have htr_nn : 0 ≤ (P.linMap z + P.offset).toMatrix.trace :=
      Finset.sum_nonneg fun σ _ ↦ (realPsdtCone_le_psdCone d hzT).diag_nonneg
    have htr_id : (realId d).toMatrix.trace = 1 := by
      rw [toMatrix_realId, Matrix.trace_one, card_tensorIdx_eq, ambientDim_def]; simp [d]
    have hinner : inner ℝ (realId d) z = (P.linMap z + P.offset).toMatrix.trace + 1 := by
      rw [inner_realId_left]; change z.toMatrix.trace = (z + -realId d).toMatrix.trace + 1
      rw [map_add, map_neg, Matrix.trace_add, Matrix.trace_neg, htr_id]; ring
    rw [show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff]
    change 1 ≤ inner ℝ (realId d) z; rw [hinner]; linarith
  have hoptP : P.primalOptVal = (1 : EReal) :=
    le_antisymm ((ConicTensorProgram.primalOptVal_le_of_primalFeasible hfeasP).trans_eq
      (by change (inner ℝ (realId d) (realId d) : EReal) = 1; rw [hid_inner]; rfl)) hlb
  have hoptL : liftedOptValReal P 1 = (1 : EReal) := by
    refine le_antisymm ?_ (hoptP ▸ primalOptVal_le_liftedOptValReal rfl 1)
    rw [liftedOptValReal_def]
    exact le_trans (sInf_le ⟨(realId d, x), hfeasL, rfl⟩)
      (by change (inner ℝ (realId d) (realId d) : EReal) ≤ 1; rw [hid_inner]; rfl)
  have hoptDR : P.dualRelaxedOptVal {realId d} = (1 : EReal) := by
    refine le_antisymm ?_ (hoptP ▸ P.primalOptVal_le_dualRelaxedOptVal (by simp [P, hid_mem]))
    rw [ConicTensorProgram.dualRelaxedOptVal_def]
    exact le_trans (sInf_le ⟨realId d, hfeasDR, rfl⟩)
      (by change (inner ℝ (realId d) (realId d) : EReal) ≤ 1; rw [hid_inner]; rfl)
  refine ⟨hfeasL, hfeasDR, hoptP, hoptL, hoptDR, ?_⟩
  rw [hzero, inner_zero_right, hoptP]
  exact EReal.coe_lt_coe_iff.mpr (by norm_num)

/-! ### Proposition `L565–574`: Erratum, repaired lower bound, and counterexample -/
section LowerBoundAndCounterexample
variable {Z H : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
/-- Unnormalized `(LM)` over a proper cone `K` diverges to `⊥` when `y* ∉ innerDual K`. -/
theorem sInf_inner_coneT_eq_bot_of_not_mem_innerDual (K : ProperCone ℝ H) {yStar : H}
    (hy : yStar ∉ ProperCone.innerDual (K : Set H)) :
    sInf ((fun y : H ↦ (inner ℝ yStar y : EReal)) '' (K : Set H)) = ⊥ := by
  rw [ProperCone.mem_innerDual] at hy; push Not at hy; obtain ⟨y₀, hy₀K, hy₀neg⟩ := hy
  have hy₀' : inner ℝ yStar y₀ < 0 := by rwa [real_inner_comm]
  let S := sInf ((fun y : H ↦ (inner ℝ yStar y : EReal)) '' (K : Set H)); by_contra hne
  have h0 : (0 : EReal) ∈ (fun y : H ↦ (inner ℝ yStar y : EReal)) '' (K : Set H) :=
    ⟨0, K.zero_mem, by simp⟩
  have hcoe : S = (S.toReal : EReal) :=
    (EReal.coe_toReal ((sInf_le h0).trans_lt (EReal.coe_lt_top 0)).ne hne).symm
  let t : ℝ := max 0 ((S.toReal - 2) / inner ℝ yStar y₀) + 1
  have hmul : t * inner ℝ yStar y₀ ≤ S.toReal - 2 := (mul_le_mul_of_nonpos_right
    (by linarith [le_max_right (0 : ℝ) ((S.toReal - 2) / inner ℝ yStar y₀)])
    hy₀'.le).trans_eq (div_mul_cancel₀ _ hy₀'.ne)
  have hle : S ≤ (inner ℝ yStar (t • y₀) : EReal) :=
    sInf_le ⟨t • y₀, K.smul_mem hy₀K (by positivity), rfl⟩
  rw [hcoe, inner_smul_right, EReal.coe_le_coe_iff] at hle; linarith
/-- **Repaired normalized Lagrangian lower bound** (`paperv2.tex` Proposition `L565–574`). -/
theorem ConicTensorProgram.le_primalOptVal_of_normalized_lower_bound {P : ConicTensorProgram Z H}
    {B : Set H} {yStar : H} {b_under : ℝ}
    (hdualZ : -P.linMap.adjoint yStar + P.cost ∈ ProperCone.innerDual (P.coneZ : Set Z))
    (hlm : ∀ y ∈ B, b_under ≤ inner ℝ yStar y)
    (hnorm : (∀ z ∈ P.primalFeasible, P.linMap z + P.offset ∈ B) ∨ ((∀ z ∈ P.primalFeasible,
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∃ y ∈ B, P.linMap z + P.offset = t • y) ∧ b_under ≤ 0)) :
    ((inner ℝ (-P.offset) yStar + b_under : ℝ) : EReal) ≤ P.primalOptVal := by
  rw [ConicTensorProgram.le_primalOptVal_iff]; intro z hz; rw [EReal.coe_le_coe_iff]
  have hgap : inner ℝ P.cost z - inner ℝ (-P.offset) yStar =
      inner ℝ z (-P.linMap.adjoint yStar + P.cost) + inner ℝ yStar (P.linMap z + P.offset) := by
    rw [inner_add_right, inner_neg_right, P.linMap.adjoint_inner_right, inner_add_right,
      inner_neg_left, real_inner_comm yStar (P.linMap z), real_inner_comm z P.cost,
      real_inner_comm yStar P.offset]; ring
  have h1 : 0 ≤ inner ℝ z (-P.linMap.adjoint yStar + P.cost) := hdualZ hz.1
  rcases hnorm with hunit | ⟨hsub, _⟩
  · linarith [hlm _ (hunit z hz)]
  · obtain ⟨t, ht0, _, y, hyB, heq⟩ := hsub z hz
    have h2 : b_under ≤ inner ℝ yStar (P.linMap z + P.offset) := by
      rw [heq, inner_smul_right]; nlinarith [mul_le_mul_of_nonneg_left (hlm y hyB) ht0]
    linarith
/-- Corollary of the repaired lower bound using `P.relaxedDualOptVal 𝒞`. -/
theorem ConicTensorProgram.relaxedDualOptVal_add_le_primalOptVal_of_normalized_lower_bound
    {P : ConicTensorProgram Z H} {𝒞 : Finset H} {B : Set H} {yStar : H} {b_under : ℝ}
    (hy_feas : yStar ∈ P.relaxedDualFeasible 𝒞)
    (hy_opt : P.relaxedDualOptVal 𝒞 = (inner ℝ (-P.offset) yStar : EReal))
    (hlm : ∀ y ∈ B, b_under ≤ inner ℝ yStar y)
    (hnorm : (∀ z ∈ P.primalFeasible, P.linMap z + P.offset ∈ B) ∨ ((∀ z ∈ P.primalFeasible,
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∃ y ∈ B, P.linMap z + P.offset = t • y) ∧ b_under ≤ 0)) :
    P.relaxedDualOptVal 𝒞 + (b_under : EReal) ≤ P.primalOptVal := by
  rw [hy_opt, ← EReal.coe_add]
  exact ConicTensorProgram.le_primalOptVal_of_normalized_lower_bound hy_feas.2 hlm hnorm
/-- `1 × 1` identity matrix in `Matrix.SymmFrobenius (Fin 1)`. -/
def symmId1 : Matrix.SymmFrobenius (Fin 1) := Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one
/-- Counterexample on `Z = ℝ²`, `H = SymmFrobenius (Fin 1)` disproving verbatim `L565–574`. -/
noncomputable def unboundedTraceCounterexample :
    ConicTensorProgram (EuclideanSpace ℝ (Fin 2)) (Matrix.SymmFrobenius (Fin 1)) where
  coneZ := ProperCone.nonnegOrthant (Fin 2); coneT := ProperCone.psdCone (Fin 1)
  linMap := (innerSL ℝ (!₂[(1 : ℝ), -1] : EuclideanSpace ℝ (Fin 2))).smulRight symmId1
  offset := (2 : ℝ) • symmId1; cost := (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2))
/-- Refutation of verbatim `L565–574`: `opt = 0`, `ub_relax = 2`, `b_under = -1`, `0 < 2 - 1`. -/
theorem unboundedTraceCounterexample_violates_L566 :
    unboundedTraceCounterexample.primalOptVal = (0 : EReal) ∧
      -symmId1 ∈ unboundedTraceCounterexample.relaxedDualFeasible ∅ ∧
      unboundedTraceCounterexample.relaxedDualOptVal ∅ = (2 : EReal) ∧
      (∀ y : Matrix.SymmFrobenius (Fin 1), y.toMatrix.trace = 1 → inner ℝ (-symmId1) y = -1) ∧
      unboundedTraceCounterexample.primalOptVal <
        unboundedTraceCounterexample.relaxedDualOptVal ∅ + (-1 : EReal) := by
  have hid1 : inner ℝ symmId1 symmId1 = 1 := by
    rw [Matrix.SymmFrobenius.inner_eq_trace_mul]; simp [symmId1, Matrix.trace]
  have hA (z : EuclideanSpace ℝ (Fin 2)) :
      unboundedTraceCounterexample.linMap z = (z.ofLp 0 - z.ofLp 1) • symmId1 := by
    simp [unboundedTraceCounterexample, PiLp.inner_apply, Fin.sum_univ_two, sub_eq_add_neg]
  have hadj (y : Matrix.SymmFrobenius (Fin 1)) : unboundedTraceCounterexample.linMap.adjoint y =
      (inner ℝ symmId1 y) • (!₂[(1 : ℝ), -1] : EuclideanSpace ℝ (Fin 2)) := by
    apply ext_inner_left ℝ; intro z
    rw [ContinuousLinearMap.adjoint_inner_right, hA, inner_smul_left, inner_smul_right]
    simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
  have hopt : unboundedTraceCounterexample.primalOptVal = (0 : EReal) := by
    refine le_antisymm ?_ (ConicTensorProgram.le_primalOptVal_iff.mpr fun z hz ↦ ?_)
    · have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ unboundedTraceCounterexample.primalFeasible :=
        ⟨by simp [unboundedTraceCounterexample], by
          change _ + (2 : ℝ) • symmId1 ∈ ProperCone.psdCone (Fin 1)
          rw [hA, ProperCone.mem_psdCone_iff]
          simp only [WithLp.ofLp_zero, Pi.zero_apply, sub_zero, zero_smul, zero_add, map_smul]
          exact Matrix.PosSemidef.one.smul (by norm_num)⟩
      simpa [unboundedTraceCounterexample] using
        ConicTensorProgram.primalOptVal_le_of_primalFeasible h0
    · have hz0 := ProperCone.mem_nonnegOrthant_iff.mp hz.1; rw [EReal.coe_nonneg]
      change 0 ≤ inner ℝ (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) z
      simpa [PiLp.inner_apply, Fin.sum_univ_two] using add_nonneg (hz0 0) (hz0 1)
  have hconeZ : unboundedTraceCounterexample.coneZ = ProperCone.nonnegOrthant (Fin 2) := rfl
  have hy : -symmId1 ∈ unboundedTraceCounterexample.relaxedDualFeasible ∅ := by
    refine ⟨fun _ hp ↦ False.elim (Finset.notMem_empty _ hp), ?_⟩
    rw [hconeZ, (ProperCone.isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq,
      ProperCone.mem_nonnegOrthant_iff, hadj, inner_neg_right, hid1]
    intro i; fin_cases i <;> simp [unboundedTraceCounterexample]
  have hub : unboundedTraceCounterexample.relaxedDualOptVal ∅ = (2 : EReal) := by
    have hobj : inner ℝ (-unboundedTraceCounterexample.offset) (-symmId1) = 2 := by
      change inner ℝ (-((2 : ℝ) • symmId1)) (-symmId1) = 2
      rw [inner_neg_left, inner_neg_right, neg_neg, inner_smul_left, RCLike.conj_to_real, hid1]
      norm_num
    refine le_antisymm (sSup_le ?_)
      (by change ((2 : ℝ) : EReal) ≤ _; rw [← hobj]; exact le_sSup ⟨-symmId1, hy, rfl⟩)
    rintro _ ⟨yStar, hyStar, rfl⟩; have hzStar := hyStar.2
    rw [hconeZ, (ProperCone.isSelfDual_nonnegOrthant (Fin 2)).innerDual_eq,
      ProperCone.mem_nonnegOrthant_iff, hadj] at hzStar
    have h1 : 0 ≤ inner ℝ symmId1 yStar + 1 := by
      simpa [unboundedTraceCounterexample] using hzStar 1
    change (inner ℝ (-((2 : ℝ) • symmId1)) yStar : EReal) ≤ ((2 : ℝ) : EReal)
    rw [inner_neg_left, inner_smul_left, RCLike.conj_to_real, EReal.coe_le_coe_iff]; linarith
  refine ⟨hopt, hy, hub, fun y htr ↦ ?_, ?_⟩
  · have hy_eq : y = symmId1 := by
      ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simpa [symmId1, Matrix.trace] using htr
    rw [hy_eq, inner_neg_left, hid1]
  · rw [hopt, hub]; change ((0 : ℝ) : EReal) < ((2 : ℝ) : EReal) + ((-1 : ℝ) : EReal)
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; norm_num
end LowerBoundAndCounterexample

/-! ### White-noise threshold (`exp.ref1`, `exp.ref3`), `L604` erratum, and GHZ/Bell thresholds -/
section ThresholdAndGHZ
/-- Example `exp.ref1` (`paperv2.tex` `L430–434`). -/
theorem mem_primalFeasible_thresholdProgram_iff {m : ℕ} {d : Fin m → ℕ} (hd : ∀ k, 0 < d k)
    {φ : HermTensorSpace d} (hφ : φ ∈ densitySet (TensorIdx d)) (z : ℝ) :
    z ∈ (thresholdProgram (hermPsdtCone d) φ).primalFeasible ↔
      0 ≤ z ∧ interpolatedState φ z ∈ separableStates d := by
  rw [ConicTensorProgram.mem_primalFeasible_iff, thresholdProgram_affine_eq,
    mem_separableStates_iff]
  change 0 ≤ z ∧ interpolatedState φ z ∈ hermPsdtCone d ↔
    0 ≤ z ∧ interpolatedState φ z ∈ hermPsdtCone d ∧ (interpolatedState φ z).toMatrix.trace = 1
  simp only [trace_interpolatedState hd hφ z, and_true]
/-- Example `exp.ref3` lifted feasibility (`paperv2.tex` `L600`): `(z, x)` is lifted-feasible for
`thresholdProgram K φ` iff `0 ≤ z` and `z • (maximallyMixedState d - φ) + φ = hermLiftMap d r x`.
-/
theorem mem_liftedPrimalFeasibleHerm_thresholdProgram_iff {m : ℕ} {d : Fin m → ℕ}
    (K : ProperCone ℝ (HermTensorSpace d)) (φ : HermTensorSpace d) (r : ℕ)
    (z : ℝ) (x : HermLiftSpace d r) :
    (z, x) ∈ liftedPrimalFeasibleHerm (thresholdProgram K φ) r ↔
      0 ≤ z ∧ z • (maximallyMixedState d - φ) + φ = hermLiftMap d r x := by
  rw [mem_liftedPrimalFeasibleHerm_iff, thresholdProgram_linMap_apply]
  exact and_congr (by change z ∈ ProperCone.positive ℝ ℝ ↔ 0 ≤ z; exact ProperCone.mem_positive)
    Iff.rfl
/-- Primal Slater strict feasibility holds for `thresholdProgram (hermPsdtCone d) φ`. -/
theorem hasPrimalSlater_thresholdProgram {m : ℕ} {d : Fin m → ℕ} (hd : ∀ k, 0 < d k)
    (φ : HermTensorSpace d) : (thresholdProgram (hermPsdtCone d) φ).HasPrimalSlater := by
  refine ⟨1, ?_, ?_⟩
  · change (1 : ℝ) ∈ interior (ProperCone.positive ℝ ℝ : Set ℝ)
    rw [show (ProperCone.positive ℝ ℝ : Set ℝ) = Set.Ici (0 : ℝ) from by ext; simp, interior_Ici]
    exact zero_lt_one
  · rw [thresholdProgram_affine_eq, interpolatedState_def, one_smul, sub_add_cancel]
    exact maximallyMixedState_mem_interior_hermPsdtCone hd
/-- Zero duality gap for `thresholdProgram (hermPsdtCone d) φ`. -/
theorem dualOptVal_eq_primalOptVal_thresholdProgram {m : ℕ} {d : Fin m → ℕ}
    (hd : ∀ k, 0 < d k) (φ : HermTensorSpace d) :
    (thresholdProgram (hermPsdtCone d) φ).dualOptVal =
      (thresholdProgram (hermPsdtCone d) φ).primalOptVal :=
  (hasPrimalSlater_thresholdProgram hd φ).dualOptVal_eq_primalOptVal
/-- Adjoint of `(thresholdProgram K φ).linMap` maps `y*` to `⟨y*, I/d̄ - φ⟩`. -/
@[simp] lemma thresholdProgram_adjoint_apply {m : ℕ} {d : Fin m → ℕ}
    (K : ProperCone ℝ (HermTensorSpace d)) (φ yStar : HermTensorSpace d) :
    (thresholdProgram K φ).linMap.adjoint yStar = inner ℝ yStar (maximallyMixedState d - φ) := by
  have h := (thresholdProgram K φ).linMap.adjoint_inner_right (1 : ℝ) yStar
  rw [thresholdProgram_linMap_apply, one_smul] at h; simpa using h.trans (real_inner_comm _ _)
private lemma threshold_dualZ_iff {m : ℕ} {d : Fin m → ℕ}
    (K : ProperCone ℝ (HermTensorSpace d)) (φ yStar : HermTensorSpace d) :
    -(thresholdProgram K φ).linMap.adjoint yStar + (thresholdProgram K φ).cost ∈
        ProperCone.innerDual ((thresholdProgram K φ).coneZ : Set ℝ) ↔
      0 ≤ 1 + inner ℝ yStar (φ - maximallyMixedState d) := by
  have hpos {x : ℝ} : x ∈ ProperCone.innerDual (ProperCone.positive ℝ ℝ : Set ℝ) ↔ 0 ≤ x := by
    rw [ProperCone.mem_innerDual]; exact ⟨fun h ↦ by simpa using h (show (1 : ℝ) ∈
      ProperCone.positive ℝ ℝ by simp), fun hx y (hy : (0 : ℝ) ≤ y) ↦ mul_nonneg hx hy⟩
  rw [show (thresholdProgram K φ).cost = 1 from rfl,
    show (thresholdProgram K φ).coneZ = ProperCone.positive ℝ ℝ from rfl, hpos,
    thresholdProgram_adjoint_apply, show -(inner ℝ yStar (maximallyMixedState d - φ)) + 1 =
      1 + inner ℝ yStar (φ - maximallyMixedState d) by rw [← inner_neg_right, neg_sub]; ring]
/-- Repaired `exp.ref3` relaxed dual (`paperv2.tex` `L596–606`): `0 ≤ 1 + ⟨y*, φ - I/d̄⟩`. -/
theorem mem_relaxedDualFeasible_thresholdProgram_iff {m : ℕ} {d : Fin m → ℕ}
    (K : ProperCone ℝ (HermTensorSpace d)) (φ : HermTensorSpace d)
    (𝒞 : Finset (HermTensorSpace d)) (yStar : HermTensorSpace d) :
    yStar ∈ (thresholdProgram K φ).relaxedDualFeasible 𝒞 ↔
      0 ≤ 1 + inner ℝ yStar (φ - maximallyMixedState d) ∧ ∀ p ∈ 𝒞, 0 ≤ inner ℝ yStar p := by
  rw [ConicTensorProgram.mem_relaxedDualFeasible_iff, threshold_dualZ_iff, and_comm]
/-- Exact dual feasibility of `thresholdProgram K φ` (`DSDTO`). -/
theorem mem_dualFeasible_thresholdProgram_iff {m : ℕ} {d : Fin m → ℕ}
    (K : ProperCone ℝ (HermTensorSpace d)) (φ yStar : HermTensorSpace d) :
    yStar ∈ (thresholdProgram K φ).dualFeasible ↔
      yStar ∈ ProperCone.innerDual (K : Set (HermTensorSpace d)) ∧
        0 ≤ 1 + inner ℝ yStar (φ - maximallyMixedState d) := by
  rw [ConicTensorProgram.mem_dualFeasible_iff,
    show (thresholdProgram K φ).coneT = K from rfl, threshold_dualZ_iff]
/-- Analytical white-noise threshold formula `1 - 1 / (1 + 2 ^ (m - 1))`. -/
noncomputable def ghzThreshold (m : ℕ) : ℝ := 1 - 1 / (1 + (2 : ℝ) ^ (m - 1))
lemma ghzThreshold_def (m : ℕ) : ghzThreshold m = 1 - 1 / (1 + (2 : ℝ) ^ (m - 1)) := by rfl
private lemma ghzThreshold_eq_div (m : ℕ) :
    ghzThreshold m = (2 : ℝ) ^ (m - 1) / (1 + (2 : ℝ) ^ (m - 1)) := by
  have hpos : (0 : ℝ) < 1 + (2 : ℝ) ^ (m - 1) := by positivity
  rw [ghzThreshold_def]; field_simp [hpos.ne']; ring
private def ghzAllZero (m : ℕ) : TensorIdx (fun _ : Fin m ↦ 2) := fun _ ↦ 0
private def ghzAllOne (m : ℕ) : TensorIdx (fun _ : Fin m ↦ 2) := fun _ ↦ 1
private lemma toMatrix_ghzState_apply (m : ℕ) (σ τ : TensorIdx (fun _ : Fin m ↦ 2)) :
    (ghzState m).toMatrix σ τ =
      ((if (σ = ghzAllZero m ∨ σ = ghzAllOne m) ∧ (τ = ghzAllZero m ∨ τ = ghzAllOne m)
          then (1 / 2 : ℝ) else 0 : ℝ) : ℂ) := by
  have h0 (α : TensorIdx (fun _ : Fin m ↦ 2)) :
      ((∀ k, α k = 0) ∨ (∀ k, α k = 1)) ↔ (α = ghzAllZero m ∨ α = ghzAllOne m) := by
    simp [funext_iff, ghzAllZero, ghzAllOne]
  have h2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = ((1 / 2 : ℝ) : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  simp only [ghzState_def, Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply,
    Pi.star_apply, ghzVec_apply, h0]
  by_cases hσ : σ = ghzAllZero m ∨ σ = ghzAllOne m <;>
    by_cases hτ : τ = ghzAllZero m ∨ τ = ghzAllOne m <;> simp [hσ, hτ, h2]
/-- Lower bound on the white-noise mixing threshold of `ghzState m` (`m ≥ 2`). -/
theorem ghzThreshold_le_of_interpolated_mem {m : ℕ} (hm : 2 ≤ m) {z : ℝ}
    (hz : interpolatedState (ghzState m) z ∈ hermPsdtCone (fun _ : Fin m ↦ 2)) :
    ghzThreshold m ≤ z := by
  let f₀ : TensorIdx (fun _ : Fin m ↦ 2) := fun k ↦ if k.1 = 0 then 0 else 1
  let f₁ : TensorIdx (fun _ : Fin m ↦ 2) := fun k ↦ if k.1 = 0 then 1 else 0
  have hineq : ∀ σ ∈ hermPsdtCone (fun _ : Fin m ↦ 2),
      (σ.toMatrix (ghzAllZero m) (ghzAllOne m)).re ≤
        (1 / 2 : ℝ) * ((σ.toMatrix f₀ f₀).re + (σ.toMatrix f₁ f₁).re) := by
    intro σ hσ; rw [mem_hermPsdtCone_iff] at hσ; induction hσ using Submodule.span_induction with
    | mem _ hx =>
      rcases hx with ⟨x, rfl⟩
      have hsq (g) : ((hermProdTensor x).toMatrix g g).re = (∏ k, ‖(x k).ofLp (g k)‖) ^ 2 := by
        rw [toMatrix_hermProdTensor_apply, ← Finset.prod_pow]
        have hprod : (∏ k : Fin m, (x k).ofLp (g k) * star ((x k).ofLp (g k))) =
            ((∏ k : Fin m, ‖(x k).ofLp (g k)‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.ofReal_prod]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        rw [hprod, Complex.ofReal_re]
      have hnorm : ‖(hermProdTensor x).toMatrix (ghzAllZero m) (ghzAllOne m)‖ =
          (∏ k, ‖(x k).ofLp (f₀ k)‖) * (∏ k, ‖(x k).ofLp (f₁ k)‖) := by
        simp only [toMatrix_hermProdTensor_apply, ghzAllZero, ghzAllOne, norm_prod, norm_mul,
          norm_star, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun k _ ↦ by dsimp [f₀, f₁]; split_ifs <;> ring
      rw [hsq f₀, hsq f₁]; nlinarith [(Complex.re_le_norm _).trans_eq hnorm,
        sq_nonneg ((∏ k, ‖(x k).ofLp (f₀ k)‖) - (∏ k, ‖(x k).ofLp (f₁ k)‖))]
    | zero => simp
    | add _ _ _ _ ha hb => simp at ha hb ⊢; linarith
    | smul r ρ _ ha =>
      change (((r : ℝ) • ρ).toMatrix (ghzAllZero m) (ghzAllOne m)).re ≤
        (1 / 2 : ℝ) * ((((r : ℝ) • ρ).toMatrix f₀ f₀).re + (((r : ℝ) • ρ).toMatrix f₁ f₁).re)
      simp only [map_smul, Matrix.smul_apply, Complex.real_smul, Complex.re_ofReal_mul]
      nlinarith [r.2]
  have hbound := hineq _ hz
  have hne01 : ghzAllZero m ≠ ghzAllOne m := fun h ↦ by
    have := congrFun h ⟨0, by omega⟩; simp [ghzAllZero, ghzAllOne] at this
  have hoff_re : ((interpolatedState (ghzState m) z).toMatrix (ghzAllZero m) (ghzAllOne m)).re =
      (1 - z) * (1 / 2) := by
    simp [interpolatedState_def, toMatrix_maximallyMixedState, hne01, toMatrix_ghzState_apply]
    ring
  have hdiag_re (τ) (hτ : τ ≠ ghzAllZero m ∧ τ ≠ ghzAllOne m) :
      ((interpolatedState (ghzState m) z).toMatrix τ τ).re = z / (2 : ℝ) ^ m := by
    have hg : (ghzState m).toMatrix τ τ = 0 := by simp [toMatrix_ghzState_apply, hτ.1, hτ.2]
    have hm' : (maximallyMixedState (fun _ : Fin m ↦ 2)).toMatrix τ τ =
        (((((2 : ℝ) ^ m)⁻¹ : ℝ)) : ℂ) := by
      simp [toMatrix_maximallyMixedState, ambientDim_two_const]
    rw [interpolatedState_def, map_add, map_smul, map_sub, Matrix.add_apply, Matrix.smul_apply,
      Matrix.sub_apply, hg, hm', sub_zero, add_zero, Complex.real_smul, ← Complex.ofReal_mul,
      Complex.ofReal_re, div_eq_mul_inv]
  have hf₀ : f₀ ≠ ghzAllZero m ∧ f₀ ≠ ghzAllOne m :=
    ⟨fun h ↦ by simpa [f₀, ghzAllZero] using congrFun h ⟨1, by omega⟩,
     fun h ↦ by simpa [f₀, ghzAllOne] using congrFun h ⟨0, by omega⟩⟩
  have hf₁ : f₁ ≠ ghzAllZero m ∧ f₁ ≠ ghzAllOne m :=
    ⟨fun h ↦ by simpa [f₁, ghzAllZero] using congrFun h ⟨0, by omega⟩,
     fun h ↦ by simpa [f₁, ghzAllOne] using congrFun h ⟨1, by omega⟩⟩
  rw [hoff_re, hdiag_re f₀ hf₀, hdiag_re f₁ hf₁] at hbound
  have h2m : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h2p : (2 : ℝ) ^ (m - 1) ≠ 0 := by positivity
  have hmul := mul_le_mul_of_nonneg_right hbound (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m)
  rw [h2m] at hmul; field_simp [h2p] at hmul
  rw [ghzThreshold_eq_div, div_le_iff₀ (by positivity)]; linarith
private def fourRoot : Fin 4 → ℂ := ![1, Complex.I, -1, -Complex.I]
private lemma fourRoot_sum {ι : Type*} (s : Finset ι) (f : ι → Fin 4) :
    fourRoot (∑ i ∈ s, f i) = ∏ i ∈ s, fourRoot (f i) := by
  classical
  have hadd (a b : Fin 4) : fourRoot (a + b) = fourRoot a * fourRoot b := by
    fin_cases a <;> fin_cases b <;> simp [fourRoot]
  induction s using Finset.induction_on with
  | empty => simp [fourRoot]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, hadd, ih]
private def bitPairPhase : Fin 2 → Fin 2 → Fin 4
  | 0, 0 => 0 | 1, 1 => 0 | 1, 0 => 1 | 0, 1 => 3
private lemma bitPairPhase_eq_iff {a b c d : Fin 2} :
    bitPairPhase a b = bitPairPhase c d ↔ (a = b ∧ c = d) ∨ (a = c ∧ b = d) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp [bitPairPhase]
private lemma fin2_ne_cases {a b : Fin 2} (h : a ≠ b) : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  fin_cases a <;> fin_cases b <;> simp_all
private lemma ghz_entry_match {α : Type*} [DecidableEq α] {z0 z1 σ τ : α} (hne : z0 ≠ z1)
    {z dInv A w c : ℝ} (hw : w * A = c) (h1 : (1 - z) * (1 / 2) = c) (hz : z * dInv = c) :
    z * ((if σ = τ then dInv else 0) -
        if (σ = z0 ∨ σ = z1) ∧ (τ = z0 ∨ τ = z1) then 1 / 2 else 0) +
      (if (σ = z0 ∨ σ = z1) ∧ (τ = z0 ∨ τ = z1) then 1 / 2 else 0) =
    w * (if σ = τ ∨ (σ = z0 ∧ τ = z1) ∨ (σ = z1 ∧ τ = z0) then A else 0) +
      c * ((if σ = z0 ∧ τ = z0 then 1 else 0) + (if σ = z1 ∧ τ = z1 then 1 else 0)) := by
  by_cases h01 : (σ = z0 ∨ σ = z1) ∧ (τ = z0 ∨ τ = z1)
  · rcases h01 with ⟨rfl | rfl, rfl | rfl⟩ <;> simp [hne, hne.symm] <;> linarith
  · have nf (a b : α) (ha : a = z0 ∨ a = z1) (hb : b = z0 ∨ b = z1) : ¬(σ = a ∧ τ = b) :=
      fun ⟨h1, h2⟩ ↦ h01 ⟨h1 ▸ ha, h2 ▸ hb⟩
    by_cases hστ : σ = τ
    · subst hστ; have hn : ¬(σ = z0 ∨ σ = z1) := fun h ↦ h01 ⟨h, h⟩
      simp [show σ ≠ z0 from fun h ↦ hn (.inl h), show σ ≠ z1 from fun h ↦ hn (.inr h)]
      linarith
    · simp [h01, hστ, nf z0 z0 (.inl rfl) (.inl rfl), nf z1 z1 (.inr rfl) (.inr rfl),
        nf z0 z1 (.inl rfl) (.inr rfl), nf z1 z0 (.inr rfl) (.inl rfl)]
/-- Upper bound on the white-noise mixing threshold of `ghzState m` (`m ≥ 2`). -/
theorem interpolatedState_ghzState_mem_separableStates {m : ℕ} (hm : 2 ≤ m) :
    interpolatedState (ghzState m) (ghzThreshold m) ∈ separableStates (fun _ : Fin m ↦ 2) := by
  rcases m with _ | n; · omega
  let c₀ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let pVec (a : Fin (n + 1) → Fin 4) : ∀ _ : Fin (n + 1), EuclideanSpace ℂ (Fin 2) := fun k ↦
    WithLp.toLp 2 fun i ↦ c₀ * fourRoot ((if i = 0 then 0 else 1) * a k)
  have hpVec (a : Fin (n + 1) → Fin 4) (k) (i j : Fin 2) :
      (pVec a k).ofLp i * star ((pVec a k).ofLp j) =
        (1 / 2 : ℂ) * fourRoot (bitPairPhase i j * a k) := by
    have hc₀ : c₀ * (starRingEnd ℂ) c₀ = (1 / 2 : ℂ) := by
      dsimp [c₀]; rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt (by norm_num)]; norm_num
    have h4 (u v : Fin 4) : fourRoot u * (starRingEnd ℂ) (fourRoot v) = fourRoot (u - v) := by
      fin_cases u <;> fin_cases v <;> simp [fourRoot]
    have hsub : (if i = 0 then (0 : Fin 4) else 1) - (if j = 0 then 0 else 1) =
        bitPairPhase i j := by fin_cases i <;> fin_cases j <;> rfl
    change (c₀ * fourRoot _) * (starRingEnd ℂ) (c₀ * fourRoot _) = _
    rw [map_mul, mul_mul_mul_comm, hc₀, h4, ← sub_mul, hsub]
  let zVec (b : Fin n → Fin 4) : Fin (n + 1) → Fin 4 := Fin.cons (-∑ j, b j) b
  have hcharSum (w : Fin (n + 1) → Fin 4) :
      (∑ b : Fin n → Fin 4, fourRoot (∑ k, w k * zVec b k)) =
        if ∀ j : Fin n, w j.succ = w 0 then (4 : ℂ) ^ n else 0 := by
    have hdot (b : Fin n → Fin 4) : (∑ k, w k * zVec b k) =
        ∑ j : Fin n, (w j.succ - w 0) * b j := by
      rw [Fin.sum_univ_succ]; simp only [zVec, Fin.cons_zero, Fin.cons_succ, mul_neg,
        Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [sub_mul, add_comm, sub_eq_add_neg]
    simp_rw [hdot, fourRoot_sum]
    rw [← Fintype.prod_sum fun (j : Fin n) (c : Fin 4) ↦ fourRoot ((w j.succ - w 0) * c)]
    have hch (u : Fin 4) : (∑ c : Fin 4, fourRoot (u * c)) = if u = 0 then (4 : ℂ) else 0 := by
      fin_cases u <;> simp [Fin.sum_univ_four, fourRoot]
    simp_rw [hch, sub_eq_zero]; split_ifs with h
    · rw [Finset.prod_congr rfl fun j _ ↦ ite_eq_left_iff.mpr fun hc ↦ absurd (h j) hc,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · push Not at h; obtain ⟨j₀, hj₀⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
  have hbit (σ τ : TensorIdx (fun _ : Fin (n + 1) ↦ 2)) :
      (∀ j : Fin n, bitPairPhase (σ j.succ) (τ j.succ) = bitPairPhase (σ 0) (τ 0)) ↔
        σ = τ ∨ (σ = ghzAllZero (n + 1) ∧ τ = ghzAllOne (n + 1)) ∨
          (σ = ghzAllOne (n + 1) ∧ τ = ghzAllZero (n + 1)) := by
    refine ⟨fun h ↦ ?_, by rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) j <;>
      first | exact bitPairPhase_eq_iff.mpr (.inl ⟨rfl, rfl⟩) | rfl⟩
    have hall : ∀ k, (σ k = τ k ∧ σ 0 = τ 0) ∨ (σ k = σ 0 ∧ τ k = τ 0) :=
      Fin.cases (.inr ⟨rfl, rfl⟩) fun j ↦ bitPairPhase_eq_iff.mp (h j)
    by_cases h0 : σ 0 = τ 0
    · exact .inl (funext fun k ↦ (hall k).elim And.left fun h' ↦ h'.1.trans (h0.trans h'.2.symm))
    · have hc (k) : σ k = σ 0 ∧ τ k = τ 0 := (hall k).resolve_left fun h' ↦ h0 h'.2
      rcases fin2_ne_cases h0 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact .inr (.inl ⟨funext fun k ↦ (hc k).1.trans ha, funext fun k ↦ (hc k).2.trans hb⟩)
      · exact .inr (.inr ⟨funext fun k ↦ (hc k).1.trans ha, funext fun k ↦ (hc k).2.trans hb⟩)
  let e0 : ∀ _ : Fin (n + 1), EuclideanSpace ℂ (Fin 2) := fun _ ↦ EuclideanSpace.single 0 1
  let e1 : ∀ _ : Fin (n + 1), EuclideanSpace ℂ (Fin 2) := fun _ ↦ EuclideanSpace.single 1 1
  let M : HermTensorSpace (fun _ : Fin (n + 1) ↦ 2) :=
    ∑ b : Fin n → Fin 4, hermProdTensor (pVec (zVec b))
  let c : ℝ := 1 / (2 * (1 + (2 : ℝ) ^ n)); let w₁ : ℝ := ghzThreshold (n + 1) / ((4 : ℝ) ^ n)
  have hw₁ : 0 ≤ w₁ := div_nonneg (by rw [ghzThreshold_eq_div]; positivity) (by positivity)
  have hdecomp : interpolatedState (ghzState (n + 1)) (ghzThreshold (n + 1)) =
      w₁ • M + c • (hermProdTensor e0 + hermProdTensor e1) := by
    have hden : (1 + (2 : ℝ) ^ n) ≠ 0 := by positivity
    have hw₁_mul : w₁ * ((4 : ℝ) ^ n / (2 : ℝ) ^ (n + 1)) = c := by
      dsimp [w₁, c]; rw [ghzThreshold_eq_div, Nat.add_sub_cancel, pow_succ']; field_simp [hden]
    have h1sub : (1 - ghzThreshold (n + 1)) * (1 / 2) = c := by
      rw [ghzThreshold_def, Nat.add_sub_cancel]; dsimp [c]; field_simp [hden]; ring
    have hz_div : ghzThreshold (n + 1) * ((2 : ℝ) ^ (n + 1))⁻¹ = c := by
      rw [ghzThreshold_eq_div, Nat.add_sub_cancel, pow_succ']; dsimp [c]; field_simp [hden]
    ext σ τ
    have hM_entry : M.toMatrix σ τ = ((if σ = τ ∨ (σ = ghzAllZero (n + 1) ∧ τ = ghzAllOne (n + 1))
          ∨ (σ = ghzAllOne (n + 1) ∧ τ = ghzAllZero (n + 1))
        then (4 : ℝ) ^ n / (2 : ℝ) ^ (n + 1) else 0 : ℝ) : ℂ) := by
      have hprod (b : Fin n → Fin 4) : (hermProdTensor (pVec (zVec b))).toMatrix σ τ =
          (1 / 2 : ℂ) ^ (n + 1) * fourRoot (∑ k, bitPairPhase (σ k) (τ k) * zVec b k) := by
        simp only [toMatrix_hermProdTensor_apply, hpVec, Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]; rw [← fourRoot_sum]
      simp only [M, map_sum, Matrix.sum_apply, hprod, ← Finset.mul_sum]
      rw [hcharSum]; simp only [hbit σ τ]; split_ifs
      · push_cast; rw [one_div, inv_pow, div_eq_mul_inv, mul_comm]
      · simp
    have he_entry (b : Fin 2) (f : TensorIdx (fun _ : Fin (n + 1) ↦ 2)) (hf : f = fun _ ↦ b) :
        (hermProdTensor (fun _ ↦ EuclideanSpace.single b (1 : ℂ))).toMatrix σ τ =
          ((if σ = f ∧ τ = f then (1 : ℝ) else 0 : ℝ) : ℂ) := by
      simp only [toMatrix_hermProdTensor_apply, PiLp.ofLp_single, Pi.single_apply]
      split_ifs with h
      · rcases h with ⟨rfl, rfl⟩; simp [Finset.prod_eq_one, hf]
      · obtain ⟨k, hk | hk⟩ : ∃ k, σ k ≠ b ∨ τ k ≠ b := by
          by_contra! hall
          exact h ⟨funext fun k ↦ hf ▸ (hall k).1, funext fun k ↦ hf ▸ (hall k).2⟩
        all_goals simpa using Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
    have hmm : (maximallyMixedState (fun _ : Fin (n + 1) ↦ 2)).toMatrix σ τ =
        ((if σ = τ then ((2 : ℝ) ^ (n + 1))⁻¹ else 0 : ℝ) : ℂ) := by split_ifs with h <;> simp [h]
    rw [interpolatedState_def, map_add, map_smul, map_sub, map_add, map_smul, map_smul, map_add,
      Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.add_apply, hmm, toMatrix_ghzState_apply, hM_entry,
      he_entry 0 (ghzAllZero (n + 1)) rfl, he_entry 1 (ghzAllOne (n + 1)) rfl]
    simp only [Complex.real_smul, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      ← Complex.ofReal_add]
    congr 1; exact ghz_entry_match (fun h ↦ by have := congrFun h 0; simp [ghzAllZero, ghzAllOne]
      at this) hw₁_mul h1sub hz_div
  refine ⟨?_, trace_interpolatedState (fun _ ↦ by decide) (ghzState_mem_densitySet (by omega)) _⟩
  rw [hdecomp]; exact (hermPsdtCone _).add_mem ((hermPsdtCone _).smul_mem
    (Submodule.sum_mem (hermPsdtCone _).toPointedCone fun _ _ ↦ hermProdTensor_mem_hermPsdtCone _)
    hw₁) ((hermPsdtCone _).smul_mem ((hermPsdtCone _).add_mem
      (hermProdTensor_mem_hermPsdtCone e0) (hermProdTensor_mem_hermPsdtCone e1)) (by positivity))
/-- Exact analytical white-noise mixing threshold of `ghzState m` (`m ≥ 2`, `L1262`). -/
theorem primalOptVal_thresholdProgram_ghzState {m : ℕ} (hm : 2 ≤ m) :
    (thresholdProgram (hermPsdtCone (fun _ : Fin m ↦ 2)) (ghzState m)).primalOptVal =
      (((1 : ℝ) - 1 / (1 + (2 : ℝ) ^ (m - 1)) : ℝ) : EReal) := by
  have hfeas : ghzThreshold m ∈
      (thresholdProgram (hermPsdtCone (fun _ : Fin m ↦ 2)) (ghzState m)).primalFeasible :=
    (mem_primalFeasible_thresholdProgram_iff (fun _ ↦ by decide)
      (ghzState_mem_densitySet (by omega)) _).mpr
      ⟨by rw [ghzThreshold_eq_div]; positivity, interpolatedState_ghzState_mem_separableStates hm⟩
  have hc : (thresholdProgram (hermPsdtCone (fun _ : Fin m ↦ 2)) (ghzState m)).cost = 1 := rfl
  refine le_antisymm ?_ (ConicTensorProgram.le_primalOptVal_iff.mpr fun z hz ↦ ?_)
  · have hle := ConicTensorProgram.primalOptVal_le_of_primalFeasible hfeas
    rwa [hc, RCLike.inner_apply, conj_trivial, mul_one, ghzThreshold_def] at hle
  · rw [mem_primalFeasible_thresholdProgram_iff (fun _ ↦ by decide)
      (ghzState_mem_densitySet (by omega))] at hz
    rw [hc, RCLike.inner_apply, conj_trivial, mul_one, EReal.coe_le_coe_iff, ← ghzThreshold_def]
    exact ghzThreshold_le_of_interpolated_mem hm hz.2.1
/-- Exact white-noise mixing threshold `2/3` of `bellState` (`m = 2`) and `0` for
`bellThresholdProgram`. -/
theorem primalOptVal_thresholdProgram_bellState :
    (thresholdProgram (hermPsdtCone (fun _ : Fin 2 ↦ 2)) bellState).primalOptVal =
      ((2 / 3 : ℝ) : EReal) ∧ bellThresholdProgram.primalOptVal = (0 : EReal) := by
  refine ⟨?_, ?_⟩
  · have h := primalOptVal_thresholdProgram_ghzState (m := 2) (by decide); norm_num at h; exact h
  · let P := thresholdProgram (ProperCone.hermPsdCone (TensorIdx (fun _ : Fin 2 ↦ 2))) bellState
    change P.primalOptVal = (0 : EReal)
    have hZ : P.coneZ = ProperCone.positive ℝ ℝ := rfl; have hc : P.cost = 1 := rfl
    have h0 : (0 : ℝ) ∈ P.primalFeasible := ⟨by rw [hZ, ProperCone.mem_positive], by
      change interpolatedState bellState 0 ∈ _; rw [interpolatedState_def, zero_smul, zero_add]
      exact (ghzState_mem_densitySet (by decide : 0 < 2)).1⟩
    refine le_antisymm ?_ (ConicTensorProgram.le_primalOptVal_iff.mpr fun z hz ↦ ?_)
    · simpa [hc] using ConicTensorProgram.primalOptVal_le_of_primalFeasible h0
    · rw [hc, RCLike.inner_apply, conj_trivial, mul_one, EReal.coe_nonneg]
      exact ProperCone.mem_positive.mp (hZ ▸ hz.1)
/-- **Explicit counterexample to verbatim `L604` (`1 + ⟨y*, φ - I⟩ ≥ 0`)**:
`(2/3) • bellWitness` is dual optimal (`2/3`) yet gives `-1 < 0`, and `L604` caps at `1/3`. -/
theorem bell_L604_counterexample :
    let P := thresholdProgram (hermPsdtCone (fun _ : Fin 2 ↦ 2)) bellState
    let yStar : HermTensorSpace (fun _ : Fin 2 ↦ 2) := (2 / 3 : ℝ) • bellWitness
    yStar ∈ P.dualFeasible ∧ inner ℝ (-P.offset) yStar = 2 / 3 ∧
      1 + inner ℝ yStar (bellState - hermId (fun _ : Fin 2 ↦ 2)) = -1 ∧
      ∀ w ∈ ProperCone.innerDual
          (hermPsdtCone (fun _ : Fin 2 ↦ 2) : Set (HermTensorSpace (fun _ : Fin 2 ↦ 2))),
        0 ≤ 1 + inner ℝ w (bellState - hermId (fun _ : Fin 2 ↦ 2)) →
          inner ℝ (-bellState) w ≤ 1 / 3 := by
  intro P yStar; have htr := (ghzState_mem_densitySet (by decide : 0 < 2)).2
  have hvec : star (ghzVec 2).ofLp ⬝ᵥ (ghzVec 2).ofLp = 1 := by
    simpa only [ghzState_def, Matrix.trace, Matrix.diag_apply, dotProduct, Pi.star_apply,
      Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_apply, mul_comm] using htr
  have hbell_sq : inner ℝ bellState bellState = 1 := by
    rw [Matrix.HermFrobenius.inner_eq_re_trace_mul]
    change ((ghzState 2).toMatrix * (ghzState 2).toMatrix).trace.re = 1
    rw [ghzState_def, Matrix.HermFrobenius.toMatrix_outerSelf, Matrix.vecMulVec_mul_vecMulVec,
      hvec, one_smul, ← Matrix.HermFrobenius.toMatrix_outerSelf, ← ghzState_def, htr,
      Complex.one_re]
  have hid_sq : inner ℝ (hermId (fun _ : Fin 2 ↦ 2)) (hermId (fun _ : Fin 2 ↦ 2)) = 4 := by
    rw [inner_hermId_left, toMatrix_hermId, Matrix.trace_one, card_tensorIdx_eq,
      ambientDim_two_const]; norm_num
  have hbw_bell : inner ℝ bellWitness bellState = -1 := by
    rw [bellWitness_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real, inner_hermId_left,
      htr, Complex.one_re, hbell_sq]; norm_num
  have hbw_id : inner ℝ bellWitness (hermId (fun _ : Fin 2 ↦ 2)) = 2 := by
    rw [bellWitness_def, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hid_sq,
      real_inner_comm (hermId _) bellState, inner_hermId_left, htr, Complex.one_re]; norm_num
  have hbw_mm : inner ℝ bellWitness (maximallyMixedState (fun _ : Fin 2 ↦ 2)) = 1 / 2 := by
    rw [maximallyMixedState_eq_smul_hermId, inner_smul_right, hbw_id, ambientDim_two_const]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_dualFeasible_thresholdProgram_iff]
    refine ⟨(ProperCone.innerDual _).smul_mem bellWitness_mem_innerDual (by norm_num), ?_⟩
    rw [inner_smul_left, RCLike.conj_to_real, inner_sub_right, hbw_bell, hbw_mm]; norm_num
  · change inner ℝ (-bellState) ((2 / 3 : ℝ) • bellWitness) = 2 / 3
    rw [inner_neg_left, inner_smul_right, real_inner_comm bellWitness bellState, hbw_bell]
    norm_num
  · simp only [yStar, inner_smul_left, RCLike.conj_to_real, inner_sub_right, hbw_bell, hbw_id]
    norm_num
  · intro w hw hL604
    have h0 : 0 ≤ inner ℝ (interpolatedState bellState (2 / 3)) w :=
      ProperCone.mem_innerDual.mp hw ((by rw [ghzThreshold_def]; norm_num : ghzThreshold 2 =
        2 / 3) ▸ (interpolatedState_ghzState_mem_separableStates (m := 2) (by decide)).1)
    have hinterp : interpolatedState bellState (2 / 3) =
        (1 / 6 : ℝ) • hermId (fun _ : Fin 2 ↦ 2) + (1 / 3 : ℝ) • bellState := by
      rw [interpolatedState_def, maximallyMixedState_eq_smul_hermId, ambientDim_two_const]
      norm_num; module
    rw [hinterp, inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real] at h0
    have hc1 : inner ℝ w bellState = inner ℝ bellState w := real_inner_comm _ _
    have hc2 : inner ℝ w (hermId (fun _ : Fin 2 ↦ 2)) =
        inner ℝ (hermId (fun _ : Fin 2 ↦ 2)) w := real_inner_comm _ _
    rw [inner_sub_right, hc1, hc2] at hL604; rw [inner_neg_left]; linarith
end ThresholdAndGHZ

attribute [nolint defsWithUnderscore]
  ConicTensorProgram.prodCone ConicTensorProgram.prodLinMap ConicTensorProgram.prodRhs
  ConicTensorProgram.prodCost ConicTensorProgram.primalFeasible
  ConicTensorProgram.HasPrimalSlater ConicTensorProgram.primalOptVal
  ConicTensorProgram.IsPrimalOptimal ConicTensorProgram.dualFeasible
  ConicTensorProgram.dualOptVal ConicTensorProgram.IsDualOptimal ConicTensorProgram.HasDualSlater
  realLiftRays hermLiftRays liftedPrimalFeasibleReal liftedPrimalFeasibleHerm liftedOptValReal
  liftedOptValHerm ConicTensorProgram.dualRelaxedPrimalFeasible
  ConicTensorProgram.dualRelaxedOptVal ConicTensorProgram.semiDualFeasible
  ConicTensorProgram.semiDualOptVal ConicTensorProgram.relaxedDualFeasible
  ConicTensorProgram.relaxedDualOptVal symmId1 unboundedTraceCounterexample ghzThreshold

end Papers.arxiv_2511_05258
