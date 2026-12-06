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

public import Papers.arxiv_2511_05258.CuttingPlane

/-!
# Iterative Refinement, Monotonic Dual Bounds, and Crossover

Formalization of `paperv2.tex` (`arXiv:2511.05258`,
Section 3.2, `L778–814`):
- **Iterative refinement (`algo.lift`, `L778–797`)**: `realReconstructLift` and
  `hermReconstructLift` with `λ ^ (1 / (2 * m))` scaling, `IsIRStepReal`, `IsIRStepHerm`, and
  augmented-Lagrangian descent `IsIRStepReal.augLagrangian_le` / `IsIRStepHerm.augLagrangian_le`.
- **IR monotonicity (`Prop L801–806`)**: unconditional monotonicity of `dualRelaxedOptVal` (and
  `relaxedDualOptVal` under strong duality) with independent LADMM iterates `z'₁, z'₂` and
  cutting-plane iterates `z_mid, z_next` (two-step non-vacuity witnesses and basic Carathéodory
  active-set pruning live in `Papers.arxiv_2511_05258.ActiveSetPruning`).
- **Crossover strategy (`rmk.crossover`, `L808–811`)**: certified primal feasibility and upper
  bound from `(DRelDSDTO)` or convex-hull points over `P_cp ∪ R(x)`.

## Main declarations

- `Papers.arxiv_2511_05258.realReconstructLift`,
  `Papers.arxiv_2511_05258.hermReconstructLift`,
  `Papers.arxiv_2511_05258.IsIRStepReal`,
  `Papers.arxiv_2511_05258.IsIRStepHerm`,
  `Papers.arxiv_2511_05258.IsIRStepReal.augLagrangian_le`,
  `Papers.arxiv_2511_05258.IsIRStepHerm.augLagrangian_le`.
- `Papers.arxiv_2511_05258.dualRelaxedOptVal_antitone`,
  `Papers.arxiv_2511_05258.IsIRStepReal.dualRelaxedOptVal_le`,
  `Papers.arxiv_2511_05258.IsIRStepReal.relaxedDualOptVal_le_of_strongDuality`,
  `Papers.arxiv_2511_05258.IsIRStepHerm.dualRelaxedOptVal_le`,
  `Papers.arxiv_2511_05258.IsIRStepHerm.relaxedDualOptVal_le_of_strongDuality`.
- `Papers.arxiv_2511_05258.crossover_primalFeasible_and_primalOptVal_le`,
  `Papers.arxiv_2511_05258.crossover_real_primalFeasible_and_primalOptVal_le`,
  `Papers.arxiv_2511_05258.crossover_herm_primalFeasible_and_primalOptVal_le`,
  `Papers.arxiv_2511_05258.crossover_of_mem_convexHull`.

## Source correspondence

Corresponds to `paperv2.tex` (`arXiv:2511.05258`, Section 3.2):
- Algorithm 3 (`L778–797`): `realReconstructLift`, `hermReconstructLift`, `IsIRStepReal`,
  `IsIRStepHerm`.
- Proposition 4 (`L801–806`, monotonicity): `IsIRStepReal.dualRelaxedOptVal_le`,
  `IsIRStepReal.relaxedDualOptVal_le_of_strongDuality`, `IsIRStepHerm.dualRelaxedOptVal_le`,
  `IsIRStepHerm.relaxedDualOptVal_le_of_strongDuality`.
- Remark 3 (`L808–811`): `crossover_real_primalFeasible_and_primalOptVal_le`,
  `crossover_herm_primalFeasible_and_primalOptVal_le`, `crossover_of_mem_convexHull`.
-/

public section

namespace Papers.arxiv_2511_05258

/-! ### 1. Iterative refinement (`algo.lift`, `L778–797`) -/

section IterativeRefinement

/-- Reconstructs a real lifted point `x ∈ RealLiftSpace d r` from rank-one factor tuples `v`
and nonnegative weights `lam` via `λ_j ^ (1 / (2 * m))` (`paperv2.tex` `L778`, `L788`). -/
noncomputable def realReconstructLift {m : ℕ} {d : Fin m → ℕ} {r : ℕ}
    (v : Fin r → ∀ k, EuclideanSpace ℝ (Fin (d k))) (lam : Fin r → ℝ) :
    RealLiftSpace d r :=
  WithLp.toLp 2 fun j ↦ WithLp.toLp 2 fun k ↦ ((lam j) ^ (1 / (2 * (m : ℝ)))) • v j k

lemma realReconstructLift_def {m : ℕ} {d : Fin m → ℕ} {r : ℕ}
    (v : Fin r → ∀ k, EuclideanSpace ℝ (Fin (d k))) (lam : Fin r → ℝ) :
    realReconstructLift v lam =
      WithLp.toLp 2 fun j ↦ WithLp.toLp 2 fun k ↦ ((lam j) ^ (1 / (2 * (m : ℝ)))) • v j k := by
  rfl

@[simp, grind =] lemma realReconstructLift_apply {m : ℕ} {d : Fin m → ℕ} {r : ℕ}
    (v : Fin r → ∀ k, EuclideanSpace ℝ (Fin (d k))) (lam : Fin r → ℝ) (j : Fin r) (k : Fin m) :
    realReconstructLift v lam j k = ((lam j) ^ (1 / (2 * (m : ℝ)))) • v j k := by rfl

private lemma rpow_inv_two_mul_pow {m : ℕ} (hm : 0 < m) {x : ℝ} (hx : 0 ≤ x) :
    ((x ^ (1 / (2 * (m : ℝ)))) ^ 2) ^ m = x := by
  rw [← pow_mul, ← Real.rpow_mul_natCast hx]
  have hmne : (2 * (m : ℝ)) ≠ 0 := by positivity
  rw [Nat.cast_mul, Nat.cast_ofNat, one_div_mul_cancel hmne, Real.rpow_one]

/-- Lifting `realReconstructLift v lam` reproduces `∑ j, lam j • realProdTensor (v j)`. -/
theorem realLiftMap_realReconstructLift {m : ℕ} (hm : 0 < m) {d : Fin m → ℕ} {r : ℕ}
    (v : Fin r → ∀ k, EuclideanSpace ℝ (Fin (d k))) {lam : Fin r → ℝ} (hlam : ∀ j, 0 ≤ lam j) :
    realLiftMap d r (realReconstructLift v lam) = ∑ j : Fin r, lam j • realProdTensor (v j) := by
  rw [realLiftMap_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hprod : realProdTensor (fun k ↦ ((lam j) ^ (1 / (2 * (m : ℝ)))) • v j k) =
      ((((lam j) ^ (1 / (2 * (m : ℝ)))) ^ 2) ^ m) • realProdTensor (v j) := by
    ext σ τ
    simp only [toMatrix_realProdTensor_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      map_smul, Matrix.smul_apply]
    have ht : ∀ k : Fin m,
        (((lam j) ^ (1 / (2 * (m : ℝ)))) * (v j k).ofLp (σ k)) *
          (((lam j) ^ (1 / (2 * (m : ℝ)))) * (v j k).ofLp (τ k)) =
          ((lam j) ^ (1 / (2 * (m : ℝ)))) ^ 2 * ((v j k).ofLp (σ k) * (v j k).ofLp (τ k)) :=
      fun _ ↦ by ring
    simp_rw [ht, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  change realProdTensor (fun k ↦ ((lam j) ^ (1 / (2 * (m : ℝ)))) • v j k) = _
  rw [hprod, rpow_inv_two_mul_pow hm (hlam j)]

/-- Reconstructs a Hermitian lifted point `x ∈ HermLiftSpace d r` from rank-one factor tuples
`v` and nonnegative weights `lam` via `λ_j ^ (1 / (2 * m))`. -/
noncomputable def hermReconstructLift {m : ℕ} {d : Fin m → ℕ} {r : ℕ}
    (v : Fin r → ∀ k, EuclideanSpace ℂ (Fin (d k))) (lam : Fin r → ℝ) :
    HermLiftSpace d r :=
  WithLp.toLp 2 fun j ↦ WithLp.toLp 2 fun k ↦ ((lam j) ^ (1 / (2 * (m : ℝ)))) • v j k

lemma hermReconstructLift_def {m : ℕ} {d : Fin m → ℕ} {r : ℕ}
    (v : Fin r → ∀ k, EuclideanSpace ℂ (Fin (d k))) (lam : Fin r → ℝ) :
    hermReconstructLift v lam =
      WithLp.toLp 2 fun j ↦ WithLp.toLp 2 fun k ↦ ((lam j) ^ (1 / (2 * (m : ℝ)))) • v j k := by
  rfl

@[simp, grind =] lemma hermReconstructLift_apply {m : ℕ} {d : Fin m → ℕ} {r : ℕ}
    (v : Fin r → ∀ k, EuclideanSpace ℂ (Fin (d k))) (lam : Fin r → ℝ) (j : Fin r) (k : Fin m) :
    hermReconstructLift v lam j k = ((lam j) ^ (1 / (2 * (m : ℝ)))) • v j k := by rfl

/-- Lifting `hermReconstructLift v lam` reproduces `∑ j, lam j • hermProdTensor (v j)`. -/
theorem hermLiftMap_hermReconstructLift {m : ℕ} (hm : 0 < m) {d : Fin m → ℕ} {r : ℕ}
    (v : Fin r → ∀ k, EuclideanSpace ℂ (Fin (d k))) {lam : Fin r → ℝ} (hlam : ∀ j, 0 ≤ lam j) :
    hermLiftMap d r (hermReconstructLift v lam) = ∑ j : Fin r, lam j • hermProdTensor (v j) := by
  rw [hermLiftMap_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let c : ℝ := (lam j) ^ (1 / (2 * (m : ℝ)))
  have hprod : hermProdTensor (fun k ↦ c • v j k) = ((c ^ 2) ^ m) • hermProdTensor (v j) := by
    ext σ τ
    simp only [toMatrix_hermProdTensor_apply, WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul,
      star_mul, RCLike.star_def, Complex.conj_ofReal, map_smul, Matrix.smul_apply]
    have ht : ∀ k : Fin m,
        ((c : ℂ) * (v j k).ofLp (σ k)) * ((starRingEnd ℂ) ((v j k).ofLp (τ k)) * (c : ℂ)) =
          ((c ^ 2 : ℝ) : ℂ) * ((v j k).ofLp (σ k) * (starRingEnd ℂ) ((v j k).ofLp (τ k))) :=
      fun _ ↦ by push_cast; ring
    simp_rw [ht, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Complex.ofReal_pow]
  change hermProdTensor (fun k ↦ c • v j k) = _
  rw [hprod, rpow_inv_two_mul_pow hm (hlam j)]

private lemma reconstruct_card_le_aux {Vec Ten : Type*} [AddCommGroup Ten] [Module ℝ Ten]
    {r : ℕ} (prod : Vec → Ten) (lift : (Fin r → Vec) → (Fin r → ℝ) → Ten)
    (hlift : ∀ v (w : Fin r → ℝ), (∀ j, 0 ≤ w j) → lift v w = ∑ j : Fin r, w j • prod (v j))
    [Zero Vec] {P_k : Finset Ten} (hcard : P_k.card ≤ r) (hgen : ∀ p ∈ P_k, ∃ u, p = prod u)
    {lam : Ten → ℝ} (hlam : ∀ p ∈ P_k, 0 ≤ lam p) :
    ∃ (v : Fin r → Vec) (w : Fin r → ℝ), (∀ j, 0 ≤ w j) ∧ (∀ j, w j ≠ 0 → prod (v j) ∈ P_k) ∧
      lift v w = ∑ p ∈ P_k, lam p • p := by
  classical
  let e : Fin P_k.card ≃ ↥(P_k : Set Ten) := P_k.equivFin.symm
  choose u hu using fun p : ↥(P_k : Set Ten) ↦ hgen p.1 p.2
  let v : Fin r → Vec := fun j ↦ if hj : j.1 < P_k.card then u (e ⟨j.1, hj⟩) else 0
  let w : Fin r → ℝ := fun j ↦ if hj : j.1 < P_k.card then lam (e ⟨j.1, hj⟩).1 else 0
  have hw : ∀ j, 0 ≤ w j := fun j ↦ by
    dsimp [w]; split_ifs with hj
    · exact hlam _ (e ⟨j.1, hj⟩).2
    · exact le_rfl
  refine ⟨v, w, hw, fun j hjw ↦ ?_, (hlift v w hw).trans ?_⟩
  · by_cases hj : j.1 < P_k.card
    · dsimp [v]; simp only [hj, ↓reduceDIte, ← hu (e ⟨j.1, hj⟩)]; exact (e ⟨j.1, hj⟩).2
    · exfalso; apply hjw; simp [w, hj]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hcard
    have heq : (∑ j : Fin r, w j • prod (v j)) =
        ∑ j : Fin (P_k.card + k), w (Fin.cast hk.symm j) • prod (v (Fin.cast hk.symm j)) :=
      (Equiv.sum_comp (Fin.castOrderIso hk.symm).toEquiv fun j ↦ w j • prod (v j)).symm
    rw [heq, Fin.sum_univ_add]
    have hfirst : (∑ j : Fin P_k.card,
        w (Fin.cast hk.symm (Fin.castAdd k j)) •
          prod (v (Fin.cast hk.symm (Fin.castAdd k j)))) = ∑ p ∈ P_k, lam p • p := by
      have hterm : ∀ j : Fin P_k.card,
          w (Fin.cast hk.symm (Fin.castAdd k j)) •
            prod (v (Fin.cast hk.symm (Fin.castAdd k j))) = lam (e j).1 • (e j).1 := fun j ↦ by
        have hval : (Fin.cast hk.symm (Fin.castAdd k j)).1 = j.1 := rfl
        have hlt : (Fin.cast hk.symm (Fin.castAdd k j)).1 < P_k.card := hval ▸ j.isLt
        have hwv : w (Fin.cast hk.symm (Fin.castAdd k j)) = lam (e j).1 ∧
            v (Fin.cast hk.symm (Fin.castAdd k j)) = u (e j) := by
          dsimp [w, v]; split_ifs with h1
          · exact ⟨rfl, rfl⟩
          · exact absurd hlt h1
        rw [hwv.1, hwv.2, ← hu (e j)]
      simp_rw [hterm]
      exact (Equiv.sum_comp e fun p : ↥(P_k : Set Ten) ↦ lam p.1 • p.1).trans
        (Finset.sum_coe_sort P_k fun p ↦ lam p • p)
    have hrest : (∑ j : Fin k, w (Fin.cast hk.symm (Fin.natAdd P_k.card j)) •
        prod (v (Fin.cast hk.symm (Fin.natAdd P_k.card j)))) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        have hnot : ¬ (P_k.card + j.1 < P_k.card) := by omega
        dsimp [w]; simp [hnot]
    rw [hfirst, hrest, add_zero]

/-- Any conic combination over `P_k` of cardinality `≤ r` admits a `realReconstructLift`. -/
theorem exists_realReconstructLift_of_card_le {m : ℕ} (hm : 0 < m) {d : Fin m → ℕ} {r : ℕ}
    {P_k : Finset (RealTensorSpace d)} (hcard : P_k.card ≤ r)
    (hgen : ∀ p ∈ P_k, ∃ u : ∀ k, EuclideanSpace ℝ (Fin (d k)), p = realProdTensor u)
    {lam : RealTensorSpace d → ℝ} (hlam : ∀ p ∈ P_k, 0 ≤ lam p) :
    ∃ (v : Fin r → ∀ k, EuclideanSpace ℝ (Fin (d k))) (w : Fin r → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∀ j, w j ≠ 0 → realProdTensor (v j) ∈ P_k) ∧
        realLiftMap d r (realReconstructLift v w) = ∑ p ∈ P_k, lam p • p :=
  reconstruct_card_le_aux realProdTensor (fun v w ↦ realLiftMap d r (realReconstructLift v w))
    (fun v _ hw ↦ realLiftMap_realReconstructLift hm v hw) hcard hgen hlam

/-- Any conic combination over `P_k` of cardinality `≤ r` admits a `hermReconstructLift`. -/
theorem exists_hermReconstructLift_of_card_le {m : ℕ} (hm : 0 < m) {d : Fin m → ℕ} {r : ℕ}
    {P_k : Finset (HermTensorSpace d)} (hcard : P_k.card ≤ r)
    (hgen : ∀ p ∈ P_k, ∃ u : ∀ k, EuclideanSpace ℂ (Fin (d k)), p = hermProdTensor u)
    {lam : HermTensorSpace d → ℝ} (hlam : ∀ p ∈ P_k, 0 ≤ lam p) :
    ∃ (v : Fin r → ∀ k, EuclideanSpace ℂ (Fin (d k))) (w : Fin r → ℝ),
      (∀ j, 0 ≤ w j) ∧ (∀ j, w j ≠ 0 → hermProdTensor (v j) ∈ P_k) ∧
        hermLiftMap d r (hermReconstructLift v w) = ∑ p ∈ P_k, lam p • p :=
  reconstruct_card_le_aux hermProdTensor (fun v w ↦ hermLiftMap d r (hermReconstructLift v w))
    (fun v _ hw ↦ hermLiftMap_hermReconstructLift hm v hw) hcard hgen hlam

private lemma mem_dualRelaxedPrimalFeasible_pruned {Z H : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : ConicTensorProgram Z H} {P''_k P_next : Finset H} {lam'' : H → ℝ} {z : Z}
    (hz : z ∈ P.coneZ) (hlam : ∀ p ∈ P''_k, 0 ≤ lam'' p)
    (heq : P.linMap z + P.offset = ∑ p ∈ P''_k, lam'' p • p)
    (hnext : ∀ p, p ∈ P_next ↔ p ∈ P''_k ∧ 0 < lam'' p) :
    z ∈ P.dualRelaxedPrimalFeasible P_next := by
  rw [ConicTensorProgram.mem_dualRelaxedPrimalFeasible_iff]
  refine ⟨hz, fun p ↦ lam'' p.1, fun p ↦ hlam p.1 ((hnext p.1).mp p.2).1, ?_⟩
  refine (heq.trans (Finset.sum_subset (fun p hp ↦ ((hnext p).mp hp).1)
    fun p hp hnot ↦ ?_).symm).trans (Finset.sum_coe_sort P_next (fun p ↦ lam'' p • p)).symm
  have hle : lam'' p ≤ 0 := by
    by_contra hgt; push Not at hgt; exact hnot ((hnext p).mpr ⟨hp, hgt⟩)
  simp [le_antisymm hle (hlam p hp)]

section IRStepDefs

variable {m : ℕ} {d : Fin m → ℕ} {r : ℕ} {Z : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- One iteration of the Iterative Refinement (`algo.lift`, `paperv2.tex` `L788–793`) loop in
the real symmetric tensor setting. -/
def IsIRStepReal (P : ConicTensorProgram Z (RealTensorSpace d)) (ζ : ℝ)
    (P_k : Finset (RealTensorSpace d)) (z_k : Z) (lam_k : RealTensorSpace d → ℝ)
    (χ_k : RealTensorSpace d) (x_k : RealLiftSpace d r)
    (z'_k : Z) (x'_k : RealLiftSpace d r) (χ'_k : RealTensorSpace d)
    (P'_k P''_k : Finset (RealTensorSpace d))
    (lam''_k : RealTensorSpace d → ℝ) (z_next : Z) (P_next : Finset (RealTensorSpace d)) : Prop :=
  (∀ p ∈ P_k, 0 ≤ lam_k p) ∧
  (∃ (v : Fin r → ∀ k, EuclideanSpace ℝ (Fin (d k))) (w : Fin r → ℝ),
    (∀ j, 0 ≤ w j) ∧ x_k = realReconstructLift v w ∧
    realLiftMap d r x_k = ∑ p ∈ P_k, lam_k p • p) ∧
  IsLADMMNextStep (fun z ↦ inner ℝ P.cost z) (P.coneZ : Set Z)
    id (realLiftMap d r) P.linMap P.offset ζ z_k χ_k z'_k x'_k χ'_k ∧
  (∀ p, p ∈ P'_k ↔ p ∈ P_k ∨ p ∈ realActiveRays d r x'_k) ∧ P'_k ⊆ P''_k ∧ z_next ∈ P.coneZ ∧
  (∀ p ∈ P''_k, 0 ≤ lam''_k p) ∧ P.linMap z_next + P.offset = ∑ p ∈ P''_k, lam''_k p • p ∧
  (∀ z' ∈ P.dualRelaxedPrimalFeasible P''_k, inner ℝ P.cost z_next ≤ inner ℝ P.cost z') ∧
  (∀ p, p ∈ P_next ↔ p ∈ P''_k ∧ 0 < lam''_k p)

lemma isIRStepReal_def (P : ConicTensorProgram Z (RealTensorSpace d)) (ζ : ℝ)
    (P_k : Finset (RealTensorSpace d)) (z_k : Z) (lam_k : RealTensorSpace d → ℝ)
    (χ_k : RealTensorSpace d) (x_k : RealLiftSpace d r)
    (z'_k : Z) (x'_k : RealLiftSpace d r) (χ'_k : RealTensorSpace d)
    (P'_k P''_k : Finset (RealTensorSpace d))
    (lam''_k : RealTensorSpace d → ℝ) (z_next : Z) (P_next : Finset (RealTensorSpace d)) :
    IsIRStepReal P ζ P_k z_k lam_k χ_k x_k z'_k x'_k χ'_k P'_k P''_k lam''_k z_next P_next =
      ((∀ p ∈ P_k, 0 ≤ lam_k p) ∧
      (∃ (v : Fin r → ∀ k, EuclideanSpace ℝ (Fin (d k))) (w : Fin r → ℝ),
        (∀ j, 0 ≤ w j) ∧ x_k = realReconstructLift v w ∧
        realLiftMap d r x_k = ∑ p ∈ P_k, lam_k p • p) ∧
      IsLADMMNextStep (fun z ↦ inner ℝ P.cost z) (P.coneZ : Set Z)
        id (realLiftMap d r) P.linMap P.offset ζ z_k χ_k z'_k x'_k χ'_k ∧
      (∀ p, p ∈ P'_k ↔ p ∈ P_k ∨ p ∈ realActiveRays d r x'_k) ∧ P'_k ⊆ P''_k ∧
      z_next ∈ P.coneZ ∧ (∀ p ∈ P''_k, 0 ≤ lam''_k p) ∧
      P.linMap z_next + P.offset = ∑ p ∈ P''_k, lam''_k p • p ∧
      (∀ z' ∈ P.dualRelaxedPrimalFeasible P''_k, inner ℝ P.cost z_next ≤ inner ℝ P.cost z') ∧
      (∀ p, p ∈ P_next ↔ p ∈ P''_k ∧ 0 < lam''_k p)) := by rfl

@[simp, grind =] lemma isIRStepReal_iff {P : ConicTensorProgram Z (RealTensorSpace d)} {ζ : ℝ}
    {P_k : Finset (RealTensorSpace d)} {z_k : Z} {lam_k : RealTensorSpace d → ℝ}
    {χ_k : RealTensorSpace d} {x_k : RealLiftSpace d r} {z'_k : Z} {x'_k : RealLiftSpace d r}
    {χ'_k : RealTensorSpace d} {P'_k P''_k : Finset (RealTensorSpace d)}
    {lam''_k : RealTensorSpace d → ℝ} {z_next : Z} {P_next : Finset (RealTensorSpace d)} :
    IsIRStepReal P ζ P_k z_k lam_k χ_k x_k z'_k x'_k χ'_k P'_k P''_k lam''_k z_next P_next ↔
      (∀ p ∈ P_k, 0 ≤ lam_k p) ∧
      (∃ (v : Fin r → ∀ k, EuclideanSpace ℝ (Fin (d k))) (w : Fin r → ℝ),
        (∀ j, 0 ≤ w j) ∧ x_k = realReconstructLift v w ∧
        realLiftMap d r x_k = ∑ p ∈ P_k, lam_k p • p) ∧
      IsLADMMNextStep (fun z ↦ inner ℝ P.cost z) (P.coneZ : Set Z)
        id (realLiftMap d r) P.linMap P.offset ζ z_k χ_k z'_k x'_k χ'_k ∧
      (∀ p, p ∈ P'_k ↔ p ∈ P_k ∨ p ∈ realActiveRays d r x'_k) ∧ P'_k ⊆ P''_k ∧
      z_next ∈ P.coneZ ∧ (∀ p ∈ P''_k, 0 ≤ lam''_k p) ∧
      P.linMap z_next + P.offset = ∑ p ∈ P''_k, lam''_k p • p ∧
      (∀ z' ∈ P.dualRelaxedPrimalFeasible P''_k, inner ℝ P.cost z_next ≤ inner ℝ P.cost z') ∧
      (∀ p, p ∈ P_next ↔ p ∈ P''_k ∧ 0 < lam''_k p) := by rfl

/-- One iteration of the Iterative Refinement (`algo.lift`, `paperv2.tex` `L788–793`) loop in
the complex Hermitian tensor setting. -/
def IsIRStepHerm (P : ConicTensorProgram Z (HermTensorSpace d)) (ζ : ℝ)
    (P_k : Finset (HermTensorSpace d)) (z_k : Z) (lam_k : HermTensorSpace d → ℝ)
    (χ_k : HermTensorSpace d) (x_k : HermLiftSpace d r)
    (z'_k : Z) (x'_k : HermLiftSpace d r) (χ'_k : HermTensorSpace d)
    (P'_k P''_k : Finset (HermTensorSpace d))
    (lam''_k : HermTensorSpace d → ℝ) (z_next : Z) (P_next : Finset (HermTensorSpace d)) : Prop :=
  (∀ p ∈ P_k, 0 ≤ lam_k p) ∧
  (∃ (v : Fin r → ∀ k, EuclideanSpace ℂ (Fin (d k))) (w : Fin r → ℝ),
    (∀ j, 0 ≤ w j) ∧ x_k = hermReconstructLift v w ∧
    hermLiftMap d r x_k = ∑ p ∈ P_k, lam_k p • p) ∧
  IsLADMMNextStep (fun z ↦ inner ℝ P.cost z) (P.coneZ : Set Z)
    id (hermLiftMap d r) P.linMap P.offset ζ z_k χ_k z'_k x'_k χ'_k ∧
  (∀ p, p ∈ P'_k ↔ p ∈ P_k ∨ p ∈ hermActiveRays d r x'_k) ∧ P'_k ⊆ P''_k ∧ z_next ∈ P.coneZ ∧
  (∀ p ∈ P''_k, 0 ≤ lam''_k p) ∧ P.linMap z_next + P.offset = ∑ p ∈ P''_k, lam''_k p • p ∧
  (∀ z' ∈ P.dualRelaxedPrimalFeasible P''_k, inner ℝ P.cost z_next ≤ inner ℝ P.cost z') ∧
  (∀ p, p ∈ P_next ↔ p ∈ P''_k ∧ 0 < lam''_k p)

lemma isIRStepHerm_def (P : ConicTensorProgram Z (HermTensorSpace d)) (ζ : ℝ)
    (P_k : Finset (HermTensorSpace d)) (z_k : Z) (lam_k : HermTensorSpace d → ℝ)
    (χ_k : HermTensorSpace d) (x_k : HermLiftSpace d r)
    (z'_k : Z) (x'_k : HermLiftSpace d r) (χ'_k : HermTensorSpace d)
    (P'_k P''_k : Finset (HermTensorSpace d))
    (lam''_k : HermTensorSpace d → ℝ) (z_next : Z) (P_next : Finset (HermTensorSpace d)) :
    IsIRStepHerm P ζ P_k z_k lam_k χ_k x_k z'_k x'_k χ'_k P'_k P''_k lam''_k z_next P_next =
      ((∀ p ∈ P_k, 0 ≤ lam_k p) ∧
      (∃ (v : Fin r → ∀ k, EuclideanSpace ℂ (Fin (d k))) (w : Fin r → ℝ),
        (∀ j, 0 ≤ w j) ∧ x_k = hermReconstructLift v w ∧
        hermLiftMap d r x_k = ∑ p ∈ P_k, lam_k p • p) ∧
      IsLADMMNextStep (fun z ↦ inner ℝ P.cost z) (P.coneZ : Set Z)
        id (hermLiftMap d r) P.linMap P.offset ζ z_k χ_k z'_k x'_k χ'_k ∧
      (∀ p, p ∈ P'_k ↔ p ∈ P_k ∨ p ∈ hermActiveRays d r x'_k) ∧ P'_k ⊆ P''_k ∧
      z_next ∈ P.coneZ ∧ (∀ p ∈ P''_k, 0 ≤ lam''_k p) ∧
      P.linMap z_next + P.offset = ∑ p ∈ P''_k, lam''_k p • p ∧
      (∀ z' ∈ P.dualRelaxedPrimalFeasible P''_k, inner ℝ P.cost z_next ≤ inner ℝ P.cost z') ∧
      (∀ p, p ∈ P_next ↔ p ∈ P''_k ∧ 0 < lam''_k p)) := by rfl

@[simp, grind =] lemma isIRStepHerm_iff {P : ConicTensorProgram Z (HermTensorSpace d)} {ζ : ℝ}
    {P_k : Finset (HermTensorSpace d)} {z_k : Z} {lam_k : HermTensorSpace d → ℝ}
    {χ_k : HermTensorSpace d} {x_k : HermLiftSpace d r} {z'_k : Z} {x'_k : HermLiftSpace d r}
    {χ'_k : HermTensorSpace d} {P'_k P''_k : Finset (HermTensorSpace d)}
    {lam''_k : HermTensorSpace d → ℝ} {z_next : Z} {P_next : Finset (HermTensorSpace d)} :
    IsIRStepHerm P ζ P_k z_k lam_k χ_k x_k z'_k x'_k χ'_k P'_k P''_k lam''_k z_next P_next ↔
      (∀ p ∈ P_k, 0 ≤ lam_k p) ∧
      (∃ (v : Fin r → ∀ k, EuclideanSpace ℂ (Fin (d k))) (w : Fin r → ℝ),
        (∀ j, 0 ≤ w j) ∧ x_k = hermReconstructLift v w ∧
        hermLiftMap d r x_k = ∑ p ∈ P_k, lam_k p • p) ∧
      IsLADMMNextStep (fun z ↦ inner ℝ P.cost z) (P.coneZ : Set Z)
        id (hermLiftMap d r) P.linMap P.offset ζ z_k χ_k z'_k x'_k χ'_k ∧
      (∀ p, p ∈ P'_k ↔ p ∈ P_k ∨ p ∈ hermActiveRays d r x'_k) ∧ P'_k ⊆ P''_k ∧
      z_next ∈ P.coneZ ∧ (∀ p ∈ P''_k, 0 ≤ lam''_k p) ∧
      P.linMap z_next + P.offset = ∑ p ∈ P''_k, lam''_k p • p ∧
      (∀ z' ∈ P.dualRelaxedPrimalFeasible P''_k, inner ℝ P.cost z_next ≤ inner ℝ P.cost z') ∧
      (∀ p, p ∈ P_next ↔ p ∈ P''_k ∧ 0 < lam''_k p) := by rfl

/-- In `IsIRStepReal`, the LADMM update decreases (or preserves) the augmented Lagrangian from the
reconstructed warm start `x_k` representing `∑ p ∈ P_k, lam_k p • p`. -/
theorem IsIRStepReal.augLagrangian_le {P : ConicTensorProgram Z (RealTensorSpace d)} {ζ : ℝ}
    {P_k : Finset (RealTensorSpace d)} {z_k : Z} {lam_k : RealTensorSpace d → ℝ}
    {χ_k : RealTensorSpace d} {x_k : RealLiftSpace d r} {z'_k : Z} {x'_k : RealLiftSpace d r}
    {χ'_k : RealTensorSpace d} {P'_k P''_k : Finset (RealTensorSpace d)}
    {lam''_k : RealTensorSpace d → ℝ} {z_next : Z} {P_next : Finset (RealTensorSpace d)}
    (hstep : IsIRStepReal P ζ P_k z_k lam_k χ_k x_k z'_k x'_k χ'_k P'_k P''_k lam''_k z_next
      P_next) (hz : z_k ∈ P.coneZ) :
    augLagrangian (fun z ↦ inner ℝ P.cost z) P.linMap P.offset ζ z'_k (realLiftMap d r x'_k) χ_k ≤
      augLagrangian (fun z ↦ inner ℝ P.cost z) P.linMap P.offset ζ z_k
        (∑ p ∈ P_k, lam_k p • p) χ_k := by
  obtain ⟨_, ⟨_, _, _, _, hx_eq⟩, hladmm, _⟩ := hstep
  rw [← hx_eq]; exact augLagrangian_next_le hz x_k hladmm

/-- In `IsIRStepHerm`, the LADMM update decreases (or preserves) the augmented Lagrangian from the
reconstructed warm start `x_k` representing `∑ p ∈ P_k, lam_k p • p`. -/
theorem IsIRStepHerm.augLagrangian_le {P : ConicTensorProgram Z (HermTensorSpace d)} {ζ : ℝ}
    {P_k : Finset (HermTensorSpace d)} {z_k : Z} {lam_k : HermTensorSpace d → ℝ}
    {χ_k : HermTensorSpace d} {x_k : HermLiftSpace d r} {z'_k : Z} {x'_k : HermLiftSpace d r}
    {χ'_k : HermTensorSpace d} {P'_k P''_k : Finset (HermTensorSpace d)}
    {lam''_k : HermTensorSpace d → ℝ} {z_next : Z} {P_next : Finset (HermTensorSpace d)}
    (hstep : IsIRStepHerm P ζ P_k z_k lam_k χ_k x_k z'_k x'_k χ'_k P'_k P''_k lam''_k z_next
      P_next) (hz : z_k ∈ P.coneZ) :
    augLagrangian (fun z ↦ inner ℝ P.cost z) P.linMap P.offset ζ z'_k (hermLiftMap d r x'_k) χ_k ≤
      augLagrangian (fun z ↦ inner ℝ P.cost z) P.linMap P.offset ζ z_k
        (∑ p ∈ P_k, lam_k p • p) χ_k := by
  obtain ⟨_, ⟨_, _, _, _, hx_eq⟩, hladmm, _⟩ := hstep
  rw [← hx_eq]; exact augLagrangian_next_le hz x_k hladmm

/-- In `IsIRStepReal`, `z_next` remains feasible for `(DRelDSDTO)` over `P_next`. -/
theorem IsIRStepReal.mem_dualRelaxedPrimalFeasible_next
    {P : ConicTensorProgram Z (RealTensorSpace d)} {ζ : ℝ}
    {P_k : Finset (RealTensorSpace d)} {z_k : Z} {lam_k : RealTensorSpace d → ℝ}
    {χ_k : RealTensorSpace d} {x_k : RealLiftSpace d r} {z'_k : Z} {x'_k : RealLiftSpace d r}
    {χ'_k : RealTensorSpace d} {P'_k P''_k : Finset (RealTensorSpace d)}
    {lam''_k : RealTensorSpace d → ℝ} {z_next : Z} {P_next : Finset (RealTensorSpace d)}
    (hstep : IsIRStepReal P ζ P_k z_k lam_k χ_k x_k z'_k x'_k χ'_k P'_k P''_k lam''_k z_next
      P_next) : z_next ∈ P.dualRelaxedPrimalFeasible P_next := by
  obtain ⟨_, _, _, _, _, hz, hlam, heq, _, hnext⟩ := hstep
  exact mem_dualRelaxedPrimalFeasible_pruned hz hlam heq hnext

/-- In `IsIRStepHerm`, `z_next` remains feasible for `(DRelDSDTO)` over `P_next`. -/
theorem IsIRStepHerm.mem_dualRelaxedPrimalFeasible_next
    {P : ConicTensorProgram Z (HermTensorSpace d)} {ζ : ℝ}
    {P_k : Finset (HermTensorSpace d)} {z_k : Z} {lam_k : HermTensorSpace d → ℝ}
    {χ_k : HermTensorSpace d} {x_k : HermLiftSpace d r} {z'_k : Z} {x'_k : HermLiftSpace d r}
    {χ'_k : HermTensorSpace d} {P'_k P''_k : Finset (HermTensorSpace d)}
    {lam''_k : HermTensorSpace d → ℝ} {z_next : Z} {P_next : Finset (HermTensorSpace d)}
    (hstep : IsIRStepHerm P ζ P_k z_k lam_k χ_k x_k z'_k x'_k χ'_k P'_k P''_k lam''_k z_next
      P_next) : z_next ∈ P.dualRelaxedPrimalFeasible P_next := by
  obtain ⟨_, _, _, _, _, hz, hlam, heq, _, hnext⟩ := hstep
  exact mem_dualRelaxedPrimalFeasible_pruned hz hlam heq hnext

end IRStepDefs
end IterativeRefinement

/-! ### 2. Proposition `L801–806`: Monotonicity across IR iterations -/

section IRMonotonicity

/-- Enlarging `𝒞` monotonically lowers `P.dualRelaxedOptVal 𝒞`. -/
theorem dualRelaxedOptVal_antitone {Z H : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : ConicTensorProgram Z H} {𝒞₁ 𝒞₂ : Finset H} (hsub : 𝒞₁ ⊆ 𝒞₂) :
    P.dualRelaxedOptVal 𝒞₂ ≤ P.dualRelaxedOptVal 𝒞₁ := by
  classical
  rw [ConicTensorProgram.dualRelaxedOptVal_def, ConicTensorProgram.dualRelaxedOptVal_def,
    le_sInf_iff, Set.forall_mem_image]
  intro z hz
  obtain ⟨hzZ, lam, hlam, heq⟩ := ConicTensorProgram.mem_dualRelaxedPrimalFeasible_iff.mp hz
  let lamExt : H → ℝ := fun q ↦ if hq : q ∈ 𝒞₁ then lam ⟨q, hq⟩ else 0
  refine sInf_le ⟨z, ConicTensorProgram.mem_dualRelaxedPrimalFeasible_iff.mpr
    ⟨hzZ, fun p ↦ lamExt p.1, fun p ↦ by
      dsimp [lamExt]; split_ifs with hp
      · exact hlam ⟨p.1, hp⟩
      · exact le_rfl, ?_⟩, rfl⟩
  rw [heq]
  have h1 : (∑ q : ↥(𝒞₁ : Set H), lam q • q.1) = ∑ q ∈ 𝒞₁, lamExt q • q := by
    rw [← Finset.sum_coe_sort 𝒞₁ (fun q ↦ lamExt q • q)]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [lamExt]
  have h2 : (∑ q ∈ 𝒞₁, lamExt q • q) = ∑ q ∈ 𝒞₂, lamExt q • q :=
    Finset.sum_subset hsub fun q _ hnot ↦ by simp [lamExt, hnot]
  exact h1.trans (h2.trans (Finset.sum_coe_sort 𝒞₂ (fun q ↦ lamExt q • q)).symm)

private lemma ir_dualRelaxedOptVal_le_aux {Z H : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {P : ConicTensorProgram Z H} {P_mid P''₁ P''₂ : Finset H} {lam''₁ : H → ℝ} {z_mid : Z}
    (hz : z_mid ∈ P.coneZ) (hlam : ∀ p ∈ P''₁, 0 ≤ lam''₁ p)
    (heq : P.linMap z_mid + P.offset = ∑ p ∈ P''₁, lam''₁ p • p)
    (hmin : ∀ z' ∈ P.dualRelaxedPrimalFeasible P''₁, inner ℝ P.cost z_mid ≤ inner ℝ P.cost z')
    (hmid_feas : z_mid ∈ P.dualRelaxedPrimalFeasible P_mid) (hmid_sub : P_mid ⊆ P''₂) :
    P.dualRelaxedOptVal P''₂ ≤ P.dualRelaxedOptVal P''₁ := by
  have hz_feas₁ : z_mid ∈ P.dualRelaxedPrimalFeasible P''₁ :=
    ConicTensorProgram.mem_dualRelaxedPrimalFeasible_iff.mpr
      ⟨hz, fun p ↦ lam''₁ p.1, fun p ↦ hlam p.1 p.2,
        heq.trans (Finset.sum_coe_sort P''₁ (fun p ↦ lam''₁ p • p)).symm⟩
  have hopt₁ : P.dualRelaxedOptVal P''₁ = (inner ℝ P.cost z_mid : EReal) :=
    le_antisymm
      (by rw [ConicTensorProgram.dualRelaxedOptVal_def]; exact sInf_le ⟨z_mid, hz_feas₁, rfl⟩)
      (by
        rw [ConicTensorProgram.dualRelaxedOptVal_def, le_sInf_iff, Set.forall_mem_image]
        exact fun z' hz' ↦ EReal.coe_le_coe_iff.mpr (hmin z' hz'))
  have hmid_le : P.dualRelaxedOptVal P_mid ≤ P.dualRelaxedOptVal P''₁ := by
    rw [hopt₁, ConicTensorProgram.dualRelaxedOptVal_def]; exact sInf_le ⟨z_mid, hmid_feas, rfl⟩
  exact (dualRelaxedOptVal_antitone hmid_sub).trans hmid_le

variable {m : ℕ} {d : Fin m → ℕ} {r : ℕ} {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- Unconditional monotonicity across two consecutive `IsIRStepReal` iterations (`Prop L801–806`):
`P.dualRelaxedOptVal P''_{k+1} ≤ P.dualRelaxedOptVal P''_k`, with independent LADMM iterates
`z'₁, z'₂` and cutting-plane iterates `z_mid, z_next`. -/
theorem IsIRStepReal.dualRelaxedOptVal_le {P : ConicTensorProgram Z (RealTensorSpace d)}
    {ζ₁ ζ₂ : ℝ} {P₁ P_mid P₂ P'₁ P''₁ P'₂ P''₂ : Finset (RealTensorSpace d)}
    {z₁ z'₁ z_mid z'₂ z_next : Z} {lam₁ lam''₁ lam_mid lam''₂ : RealTensorSpace d → ℝ}
    {χ₁ χ'₁ χ₂ χ'₂ : RealTensorSpace d} {x₁ x'₁ x₂ x'₂ : RealLiftSpace d r}
    (h1 : IsIRStepReal P ζ₁ P₁ z₁ lam₁ χ₁ x₁ z'₁ x'₁ χ'₁ P'₁ P''₁ lam''₁ z_mid P_mid)
    (h2 : IsIRStepReal P ζ₂ P_mid z_mid lam_mid χ₂ x₂ z'₂ x'₂ χ'₂ P'₂ P''₂ lam''₂ z_next P₂) :
    P.dualRelaxedOptVal P''₂ ≤ P.dualRelaxedOptVal P''₁ := by
  have hmid := IsIRStepReal.mem_dualRelaxedPrimalFeasible_next h1
  obtain ⟨_, _, _, _, _, hz, hlam, heq, hmin, _⟩ := h1
  obtain ⟨_, _, _, hP'₂, hsub₂, _⟩ := h2
  exact ir_dualRelaxedOptVal_le_aux hz hlam heq hmin hmid
    (fun p hp ↦ hsub₂ ((hP'₂ p).mpr (.inl hp)))

/-- Monotonicity of `ub_relax = P.relaxedDualOptVal` across `IsIRStepReal` iterations under strong
duality at `P''_k` (`paperv2.tex` `Prop L801–806`), with independent LADMM iterates `z'₁, z'₂` and
cutting-plane iterates `z_mid, z_next`. -/
theorem IsIRStepReal.relaxedDualOptVal_le_of_strongDuality [CompleteSpace Z]
    {P : ConicTensorProgram Z (RealTensorSpace d)} {ζ₁ ζ₂ : ℝ}
    {P₁ P_mid P₂ P'₁ P''₁ P'₂ P''₂ : Finset (RealTensorSpace d)} {z₁ z'₁ z_mid z'₂ z_next : Z}
    {lam₁ lam''₁ lam_mid lam''₂ : RealTensorSpace d → ℝ} {χ₁ χ'₁ χ₂ χ'₂ : RealTensorSpace d}
    {x₁ x'₁ x₂ x'₂ : RealLiftSpace d r}
    (h1 : IsIRStepReal P ζ₁ P₁ z₁ lam₁ χ₁ x₁ z'₁ x'₁ χ'₁ P'₁ P''₁ lam''₁ z_mid P_mid)
    (h2 : IsIRStepReal P ζ₂ P_mid z_mid lam_mid χ₂ x₂ z'₂ x'₂ χ'₂ P'₂ P''₂ lam''₂ z_next P₂)
    (hsd : P.relaxedDualOptVal P''₁ = P.dualRelaxedOptVal P''₁) :
    P.relaxedDualOptVal P''₂ ≤ P.relaxedDualOptVal P''₁ :=
  (P.relaxedDualOptVal_le_dualRelaxedOptVal P''₂).trans
    ((IsIRStepReal.dualRelaxedOptVal_le h1 h2).trans_eq hsd.symm)

/-- Unconditional monotonicity across two consecutive `IsIRStepHerm` iterations (`Prop L801–806`),
with independent LADMM iterates `z'₁, z'₂` and cutting-plane iterates `z_mid, z_next`. -/
theorem IsIRStepHerm.dualRelaxedOptVal_le {P : ConicTensorProgram Z (HermTensorSpace d)}
    {ζ₁ ζ₂ : ℝ} {P₁ P_mid P₂ P'₁ P''₁ P'₂ P''₂ : Finset (HermTensorSpace d)}
    {z₁ z'₁ z_mid z'₂ z_next : Z} {lam₁ lam''₁ lam_mid lam''₂ : HermTensorSpace d → ℝ}
    {χ₁ χ'₁ χ₂ χ'₂ : HermTensorSpace d} {x₁ x'₁ x₂ x'₂ : HermLiftSpace d r}
    (h1 : IsIRStepHerm P ζ₁ P₁ z₁ lam₁ χ₁ x₁ z'₁ x'₁ χ'₁ P'₁ P''₁ lam''₁ z_mid P_mid)
    (h2 : IsIRStepHerm P ζ₂ P_mid z_mid lam_mid χ₂ x₂ z'₂ x'₂ χ'₂ P'₂ P''₂ lam''₂ z_next P₂) :
    P.dualRelaxedOptVal P''₂ ≤ P.dualRelaxedOptVal P''₁ := by
  have hmid := IsIRStepHerm.mem_dualRelaxedPrimalFeasible_next h1
  obtain ⟨_, _, _, _, _, hz, hlam, heq, hmin, _⟩ := h1
  obtain ⟨_, _, _, hP'₂, hsub₂, _⟩ := h2
  exact ir_dualRelaxedOptVal_le_aux hz hlam heq hmin hmid
    (fun p hp ↦ hsub₂ ((hP'₂ p).mpr (.inl hp)))

/-- Monotonicity of `ub_relax = P.relaxedDualOptVal` across `IsIRStepHerm` iterations under strong
duality at `P''_k` (`paperv2.tex` `Prop L801–806`), with independent LADMM iterates `z'₁, z'₂` and
cutting-plane iterates `z_mid, z_next`. -/
theorem IsIRStepHerm.relaxedDualOptVal_le_of_strongDuality [CompleteSpace Z]
    {P : ConicTensorProgram Z (HermTensorSpace d)} {ζ₁ ζ₂ : ℝ}
    {P₁ P_mid P₂ P'₁ P''₁ P'₂ P''₂ : Finset (HermTensorSpace d)} {z₁ z'₁ z_mid z'₂ z_next : Z}
    {lam₁ lam''₁ lam_mid lam''₂ : HermTensorSpace d → ℝ} {χ₁ χ'₁ χ₂ χ'₂ : HermTensorSpace d}
    {x₁ x'₁ x₂ x'₂ : HermLiftSpace d r}
    (h1 : IsIRStepHerm P ζ₁ P₁ z₁ lam₁ χ₁ x₁ z'₁ x'₁ χ'₁ P'₁ P''₁ lam''₁ z_mid P_mid)
    (h2 : IsIRStepHerm P ζ₂ P_mid z_mid lam_mid χ₂ x₂ z'₂ x'₂ χ'₂ P'₂ P''₂ lam''₂ z_next P₂)
    (hsd : P.relaxedDualOptVal P''₁ = P.dualRelaxedOptVal P''₁) :
    P.relaxedDualOptVal P''₂ ≤ P.relaxedDualOptVal P''₁ :=
  (P.relaxedDualOptVal_le_dualRelaxedOptVal P''₂).trans
    ((IsIRStepHerm.dualRelaxedOptVal_le h1 h2).trans_eq hsd.symm)

end IRMonotonicity

/-! ### 3. Remark `rmk.crossover` (`L808–811`) -/

section Crossover

/-- Abstract crossover theorem (`paperv2.tex` `rmk.crossover`, `L808–811`): any `z` feasible for
`(DRelDSDTO)` over `P_cp ∪ R` (with `P_cp, R ⊆ P.coneT`) is primal feasible for `(SDTO)` and
provides a certified upper bound `P.primalOptVal ≤ (inner ℝ P.cost z : EReal)`. -/
theorem crossover_primalFeasible_and_primalOptVal_le {Z H : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [DecidableEq H]
    {P : ConicTensorProgram Z H} {P_cp R : Finset H}
    (hPcp : (P_cp : Set H) ⊆ (P.coneT : Set H)) (hR : (R : Set H) ⊆ (P.coneT : Set H))
    {z : Z} (hz : z ∈ P.dualRelaxedPrimalFeasible (P_cp ∪ R)) :
    z ∈ P.primalFeasible ∧ P.primalOptVal ≤ (inner ℝ P.cost z : EReal) := by
  obtain ⟨hzZ, lam, hlam, heq⟩ := ConicTensorProgram.mem_dualRelaxedPrimalFeasible_iff.mp hz
  have hsub : ((P_cp ∪ R : Finset H) : Set H) ⊆ (P.coneT : Set H) := by
    rw [Finset.coe_union]; exact Set.union_subset hPcp hR
  have hzP : z ∈ P.primalFeasible := ConicTensorProgram.mem_primalFeasible_iff.mpr
    ⟨hzZ, heq ▸ Submodule.sum_mem P.coneT.toPointedCone fun p _ ↦
      P.coneT.smul_mem (hsub p.2) (hlam p)⟩
  exact ⟨hzP, P.primalOptVal_le_of_primalFeasible hzP⟩

/-- Real crossover theorem (`rmk.crossover`, `L808–811`) for `P_cp ∪ realActiveRays d r x`. -/
theorem crossover_real_primalFeasible_and_primalOptVal_le {m : ℕ} {d : Fin m → ℕ} {r : ℕ}
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [DecidableEq (RealTensorSpace d)]
    {P : ConicTensorProgram Z (RealTensorSpace d)} (hcone : P.coneT = realPsdtCone d)
    {P_cp : Finset (RealTensorSpace d)}
    (hPcp : (P_cp : Set (RealTensorSpace d)) ⊆ (realPsdtCone d : Set (RealTensorSpace d)))
    (x : RealLiftSpace d r) {z : Z}
    (hz : z ∈ P.dualRelaxedPrimalFeasible (P_cp ∪ realActiveRays d r x)) :
    z ∈ P.primalFeasible ∧ P.primalOptVal ≤ (inner ℝ P.cost z : EReal) :=
  crossover_primalFeasible_and_primalOptVal_le (hcone ▸ hPcp)
    (hcone ▸ realActiveRays_subset_realPsdtCone d r x) hz

/-- Hermitian crossover theorem (`rmk.crossover`, `L808–811`) for `P_cp ∪ hermActiveRays d r x`. -/
theorem crossover_herm_primalFeasible_and_primalOptVal_le {m : ℕ} {d : Fin m → ℕ} {r : ℕ}
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [DecidableEq (HermTensorSpace d)]
    {P : ConicTensorProgram Z (HermTensorSpace d)} (hcone : P.coneT = hermPsdtCone d)
    {P_cp : Finset (HermTensorSpace d)}
    (hPcp : (P_cp : Set (HermTensorSpace d)) ⊆ (hermPsdtCone d : Set (HermTensorSpace d)))
    (x : HermLiftSpace d r) {z : Z}
    (hz : z ∈ P.dualRelaxedPrimalFeasible (P_cp ∪ hermActiveRays d r x)) :
    z ∈ P.primalFeasible ∧ P.primalOptVal ≤ (inner ℝ P.cost z : EReal) :=
  crossover_primalFeasible_and_primalOptVal_le (hcone ▸ hPcp)
    (hcone ▸ hermActiveRays_subset_hermPsdtCone d r x) hz

/-- Convex-hull specialization of `rmk.crossover` (`L810`). -/
theorem crossover_of_mem_convexHull {Z H : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [DecidableEq H]
    {P : ConicTensorProgram Z H} {P_cp R : Finset H}
    (hPcp : (P_cp : Set H) ⊆ (P.coneT : Set H)) (hR : (R : Set H) ⊆ (P.coneT : Set H))
    {z : Z} (hzZ : z ∈ P.coneZ)
    (hconv : P.linMap z + P.offset ∈ convexHull ℝ ((P_cp ∪ R : Finset H) : Set H)) :
    z ∈ P.dualRelaxedPrimalFeasible (P_cp ∪ R) ∧
      z ∈ P.primalFeasible ∧ P.primalOptVal ≤ (inner ℝ P.cost z : EReal) := by
  obtain ⟨w, hw_nn, _, hw_sum⟩ := Finset.mem_convexHull'.mp hconv
  have hzDR : z ∈ P.dualRelaxedPrimalFeasible (P_cp ∪ R) :=
    ConicTensorProgram.mem_dualRelaxedPrimalFeasible_iff.mpr ⟨hzZ, fun p ↦ w p.1,
      fun p ↦ hw_nn p.1 p.2,
      hw_sum.symm.trans (Finset.sum_coe_sort (P_cp ∪ R) fun p ↦ w p • p).symm⟩
  exact ⟨hzDR, crossover_primalFeasible_and_primalOptVal_le hPcp hR hzDR⟩

end Crossover

attribute [nolint defsWithUnderscore]
  realReconstructLift hermReconstructLift IsIRStepReal IsIRStepHerm

end Papers.arxiv_2511_05258
