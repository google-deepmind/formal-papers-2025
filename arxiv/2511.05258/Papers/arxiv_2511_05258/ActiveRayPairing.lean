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

public import Papers.arxiv_2511_05258.LiftedADMM

/-!
# Active Extreme-Ray Extraction and Pairing Lemma

Formalization of `paperv2.tex` (`arXiv:2511.05258`,
Section 3.2, `L720–745`):
- **Finite active extreme rays (`R(x)`, `L724–729`)**: `realActiveRays`, `hermActiveRays`,
  multiplicity weights `realRayMult`/`hermRayMult`, extreme-ray membership, `.card ≤ r`, and
  multiplicity-weighted decomposition of `realLiftMap`/`hermLiftMap`.
- **Pairing lemma (`lem.pair`, `L737–743`)**: inequality `ub_relax ≤ ub_heur`, sharp equality
  characterization under primal optimality in `(DRelDSDTO)` and strong duality, a certified
  equality witness, and an explicit `D = 1` counterexample refuting the verbatim equality claim.

## Main declarations

- `Papers.arxiv_2511_05258.realActiveRays`, `Papers.arxiv_2511_05258.hermActiveRays`,
  `Papers.arxiv_2511_05258.realRayMult`, `Papers.arxiv_2511_05258.hermRayMult`.
- `Papers.arxiv_2511_05258.relaxedDualOptVal_realActiveRays_le`,
  `Papers.arxiv_2511_05258.relaxedDualOptVal_hermActiveRays_le`,
  `Papers.arxiv_2511_05258.relaxedDualOptVal_eq_inner_cost_iff_of_mem_dualRelaxedPrimalFeasible`,
  `Papers.arxiv_2511_05258.relaxedDualOptVal_realActiveRays_eq_iff`,
  `Papers.arxiv_2511_05258.counterexample_lem_pair_equality_false`,
  `Papers.arxiv_2511_05258.witness_lem_pair_equality`.

## Source correspondence

Corresponds to `paperv2.tex` (`arXiv:2511.05258`, Section 3.2):
- `L724–729`: `realActiveRays`, `hermActiveRays`, `realLiftMap_eq_sum_realActiveRays`,
  `hermLiftMap_eq_sum_hermActiveRays`.
- Lemma 2 (`L737–743`): `relaxedDualOptVal_realActiveRays_le`,
  `relaxedDualOptVal_hermActiveRays_le`, `counterexample_lem_pair_equality_false`.

## Formalization notes

- `paperv2.tex` (`L737–743`): claims that if `R(x)` is affinely independent
  and `A` is injective then `ub_heur = ub_relax`. Even on `D = 1` (`RealTensorSpace ![1]`) with
  `A = id` (injective) and singleton `R(x) = {I}` (affinely independent), freeing `(z, λ)` in
  `(DRelDSDTO)` gives `ub_relax = 0 < 1 = ub_heur` (`counterexample_lem_pair_equality_false`).
-/

public section

namespace Papers.arxiv_2511_05258

/-! ### 1. Finite extreme-ray extraction `R(x)` (`L724–729`) -/

section ActiveRays

private lemma sum_eq_sum_erase_zero_mult {E : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq E] {r : ℕ} (f : Fin r → E) :
    (∑ i : Fin r, f i) = ∑ p ∈ (Finset.univ.image f).erase 0,
      ((Finset.univ.filter fun i : Fin r ↦ f i = p).card : ℝ) • p := by
  have hfib : (∑ i : Fin r, f i) = ∑ p ∈ Finset.univ.image f,
      ((Finset.univ.filter fun i : Fin r ↦ f i = p).card : ℝ) • p :=
    (Finset.sum_fiberwise_of_maps_to (fun i _ ↦ Finset.mem_image_of_mem f (Finset.mem_univ i))
      f).symm.trans (Finset.sum_congr rfl fun p _ ↦
        (Finset.sum_congr rfl fun _ hi ↦ (Finset.mem_filter.mp hi).2).trans
          (by simp [Nat.cast_smul_eq_nsmul]))
  rw [hfib]; symm
  refine Finset.sum_subset (Finset.erase_subset 0 _) fun p hp hnot ↦ ?_
  have hp0 : p = 0 := by by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, hp⟩)
  simp [hp0]

variable {m : ℕ}

/-- Finite set `R(x)` of nonzero rank-one extreme rays extracted from `x : RealLiftSpace d r`. -/
noncomputable def realActiveRays (d : Fin m → ℕ) (r : ℕ) (x : RealLiftSpace d r) :
    Finset (RealTensorSpace d) := by
  classical
  exact (Finset.univ.image (realLiftRays d r x)).erase 0

@[simp, grind =] lemma mem_realActiveRays_iff {d : Fin m → ℕ} {r : ℕ} {x : RealLiftSpace d r}
    {p : RealTensorSpace d} :
    p ∈ realActiveRays d r x ↔ p ≠ 0 ∧ ∃ i : Fin r, realLiftRays d r x i = p := by
  classical
  rw [realActiveRays, Finset.mem_erase, Finset.mem_image]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi⟩⟩

lemma realActiveRays_def (d : Fin m → ℕ) [DecidableEq (RealTensorSpace d)] (r : ℕ)
    (x : RealLiftSpace d r) :
    realActiveRays d r x = (Finset.univ.image (realLiftRays d r x)).erase 0 := by
  ext p; rw [mem_realActiveRays_iff, Finset.mem_erase, Finset.mem_image]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩

/-- Every element of `realActiveRays d r x` spans an extreme ray of `realPsdtCone d`. -/
theorem isExtremeRay_of_mem_realActiveRays {d : Fin m → ℕ} {r : ℕ} {x : RealLiftSpace d r}
    {p : RealTensorSpace d} (hp : p ∈ realActiveRays d r x) :
    IsExtremeRay (realPsdtCone d) p := by
  obtain ⟨hne, i, rfl⟩ := mem_realActiveRays_iff.mp hp
  exact isExtremeRay_realLiftRays x hne

/-- `realActiveRays d r x` is contained in `realPsdtCone d`. -/
theorem realActiveRays_subset_realPsdtCone (d : Fin m → ℕ) (r : ℕ) (x : RealLiftSpace d r) :
    (realActiveRays d r x : Set (RealTensorSpace d)) ⊆ (realPsdtCone d : Set (RealTensorSpace d)) :=
  fun _ hp ↦ (isExtremeRay_of_mem_realActiveRays hp).2.1

/-- Cardinality of `realActiveRays d r x` is at most `r`. -/
theorem realActiveRays_card_le (d : Fin m → ℕ) (r : ℕ) (x : RealLiftSpace d r) :
    (realActiveRays d r x).card ≤ r := by
  classical
  exact (Finset.card_le_card (Finset.erase_subset 0 _)).trans
    (Finset.card_image_le.trans_eq (Finset.card_fin r))

/-- Multiplicity of ray `p` among the components of `x : RealLiftSpace d r`. -/
noncomputable def realRayMult (d : Fin m → ℕ) (r : ℕ) (x : RealLiftSpace d r)
    (p : RealTensorSpace d) : ℝ :=
  (Nat.card {i : Fin r // realLiftRays d r x i = p} : ℝ)

lemma realRayMult_def (d : Fin m → ℕ) (r : ℕ) (x : RealLiftSpace d r) (p : RealTensorSpace d) :
    realRayMult d r x p = (Nat.card {i : Fin r // realLiftRays d r x i = p} : ℝ) := by rfl

@[simp, grind =] lemma realRayMult_apply (d : Fin m → ℕ) (r : ℕ) (x : RealLiftSpace d r)
    (p : RealTensorSpace d) :
    realRayMult d r x p = (Nat.card {i : Fin r // realLiftRays d r x i = p} : ℝ) := by rfl

theorem realRayMult_nonneg (d : Fin m → ℕ) (r : ℕ) (x : RealLiftSpace d r)
    (p : RealTensorSpace d) : 0 ≤ realRayMult d r x p := Nat.cast_nonneg _

theorem realRayMult_pos_of_mem {d : Fin m → ℕ} {r : ℕ} {x : RealLiftSpace d r}
    {p : RealTensorSpace d} (hp : p ∈ realActiveRays d r x) : 0 < realRayMult d r x p := by
  obtain ⟨_, i, hi⟩ := mem_realActiveRays_iff.mp hp
  have : Nonempty {j : Fin r // realLiftRays d r x j = p} := ⟨⟨i, hi⟩⟩
  rw [realRayMult_apply, Nat.cast_pos]; exact Nat.card_pos

/-- `realLiftMap d r x` equals the multiplicity-weighted sum over `realActiveRays d r x`. -/
theorem realLiftMap_eq_sum_realActiveRays (d : Fin m → ℕ) (r : ℕ) (x : RealLiftSpace d r) :
    realLiftMap d r x = ∑ p ∈ realActiveRays d r x, realRayMult d r x p • p := by
  classical
  rw [← sum_realLiftRays_eq_realLiftMap, realActiveRays_def]
  refine (sum_eq_sum_erase_zero_mult (realLiftRays d r x)).trans (Finset.sum_congr rfl fun p _ ↦ ?_)
  congr 2; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Finite set `R(x)` of nonzero rank-one extreme rays extracted from `x : HermLiftSpace d r`. -/
noncomputable def hermActiveRays (d : Fin m → ℕ) (r : ℕ) (x : HermLiftSpace d r) :
    Finset (HermTensorSpace d) := by
  classical
  exact (Finset.univ.image (hermLiftRays d r x)).erase 0

@[simp, grind =] lemma mem_hermActiveRays_iff {d : Fin m → ℕ} {r : ℕ} {x : HermLiftSpace d r}
    {p : HermTensorSpace d} :
    p ∈ hermActiveRays d r x ↔ p ≠ 0 ∧ ∃ i : Fin r, hermLiftRays d r x i = p := by
  classical
  rw [hermActiveRays, Finset.mem_erase, Finset.mem_image]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi⟩⟩

lemma hermActiveRays_def (d : Fin m → ℕ) [DecidableEq (HermTensorSpace d)] (r : ℕ)
    (x : HermLiftSpace d r) :
    hermActiveRays d r x = (Finset.univ.image (hermLiftRays d r x)).erase 0 := by
  ext p; rw [mem_hermActiveRays_iff, Finset.mem_erase, Finset.mem_image]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨i, hi⟩ ↦ ⟨i, Finset.mem_univ i, hi⟩, fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩⟩

/-- Every element of `hermActiveRays d r x` spans an extreme ray of `hermPsdtCone d`. -/
theorem isExtremeRay_of_mem_hermActiveRays {d : Fin m → ℕ} {r : ℕ} {x : HermLiftSpace d r}
    {p : HermTensorSpace d} (hp : p ∈ hermActiveRays d r x) :
    IsExtremeRay (hermPsdtCone d) p := by
  obtain ⟨hne, i, rfl⟩ := mem_hermActiveRays_iff.mp hp
  exact isExtremeRay_hermLiftRays x hne

/-- `hermActiveRays d r x` is contained in `hermPsdtCone d`. -/
theorem hermActiveRays_subset_hermPsdtCone (d : Fin m → ℕ) (r : ℕ) (x : HermLiftSpace d r) :
    (hermActiveRays d r x : Set (HermTensorSpace d)) ⊆ (hermPsdtCone d : Set (HermTensorSpace d)) :=
  fun _ hp ↦ (isExtremeRay_of_mem_hermActiveRays hp).2.1

/-- Cardinality of `hermActiveRays d r x` is at most `r`. -/
theorem hermActiveRays_card_le (d : Fin m → ℕ) (r : ℕ) (x : HermLiftSpace d r) :
    (hermActiveRays d r x).card ≤ r := by
  classical
  exact (Finset.card_le_card (Finset.erase_subset 0 _)).trans
    (Finset.card_image_le.trans_eq (Finset.card_fin r))

/-- Multiplicity of ray `p` among the components of `x : HermLiftSpace d r`. -/
noncomputable def hermRayMult (d : Fin m → ℕ) (r : ℕ) (x : HermLiftSpace d r)
    (p : HermTensorSpace d) : ℝ :=
  (Nat.card {i : Fin r // hermLiftRays d r x i = p} : ℝ)

lemma hermRayMult_def (d : Fin m → ℕ) (r : ℕ) (x : HermLiftSpace d r) (p : HermTensorSpace d) :
    hermRayMult d r x p = (Nat.card {i : Fin r // hermLiftRays d r x i = p} : ℝ) := by rfl

@[simp, grind =] lemma hermRayMult_apply (d : Fin m → ℕ) (r : ℕ) (x : HermLiftSpace d r)
    (p : HermTensorSpace d) :
    hermRayMult d r x p = (Nat.card {i : Fin r // hermLiftRays d r x i = p} : ℝ) := by rfl

theorem hermRayMult_nonneg (d : Fin m → ℕ) (r : ℕ) (x : HermLiftSpace d r)
    (p : HermTensorSpace d) : 0 ≤ hermRayMult d r x p := Nat.cast_nonneg _

theorem hermRayMult_pos_of_mem {d : Fin m → ℕ} {r : ℕ} {x : HermLiftSpace d r}
    {p : HermTensorSpace d} (hp : p ∈ hermActiveRays d r x) : 0 < hermRayMult d r x p := by
  obtain ⟨_, i, hi⟩ := mem_hermActiveRays_iff.mp hp
  have : Nonempty {j : Fin r // hermLiftRays d r x j = p} := ⟨⟨i, hi⟩⟩
  rw [hermRayMult_apply, Nat.cast_pos]; exact Nat.card_pos

/-- `hermLiftMap d r x` equals the multiplicity-weighted sum over `hermActiveRays d r x`. -/
theorem hermLiftMap_eq_sum_hermActiveRays (d : Fin m → ℕ) (r : ℕ) (x : HermLiftSpace d r) :
    hermLiftMap d r x = ∑ p ∈ hermActiveRays d r x, hermRayMult d r x p • p := by
  classical
  rw [← sum_hermLiftRays_eq_hermLiftMap, hermActiveRays_def]
  refine (sum_eq_sum_erase_zero_mult (hermLiftRays d r x)).trans (Finset.sum_congr rfl fun p _ ↦ ?_)
  congr 2; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

end ActiveRays

/-! ### 2. Pairing lemma (`lem.pair`, `L737–743`), equality counterexample, and sharp form -/

section PairingLemma

private lemma relaxedDualOptVal_insert_zero {Z H : Type*} [NormedAddCommGroup Z]
    [InnerProductSpace ℝ Z] [CompleteSpace Z] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [DecidableEq H] (P : ConicTensorProgram Z H) (𝒞 : Finset H) :
    P.relaxedDualOptVal (insert 0 𝒞) = P.relaxedDualOptVal 𝒞 := by
  have hset : P.relaxedDualFeasible (insert 0 𝒞) = P.relaxedDualFeasible 𝒞 := by
    ext yStar
    simp only [ConicTensorProgram.mem_relaxedDualFeasible_iff, Finset.mem_insert,
      forall_eq_or_imp, inner_zero_right, le_refl, true_and]
  rw [ConicTensorProgram.relaxedDualOptVal_def, ConicTensorProgram.relaxedDualOptVal_def, hset]

/-- Any real lifted-feasible `(z, x)` makes `z` feasible for `(DRelDSDTO)` over
`realActiveRays d r x`. -/
theorem mem_dualRelaxedPrimalFeasible_realActiveRays {m : ℕ} {d : Fin m → ℕ} {r : ℕ}
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : ConicTensorProgram Z (RealTensorSpace d)} {z : Z} {x : RealLiftSpace d r}
    (hzx : (z, x) ∈ liftedPrimalFeasibleReal P r) :
    z ∈ P.dualRelaxedPrimalFeasible (realActiveRays d r x) := by
  rw [mem_liftedPrimalFeasibleReal_iff] at hzx
  rw [ConicTensorProgram.mem_dualRelaxedPrimalFeasible_iff]
  refine ⟨hzx.1, fun p ↦ realRayMult d r x p.1, fun p ↦ realRayMult_nonneg d r x p.1, ?_⟩
  rw [hzx.2, realLiftMap_eq_sum_realActiveRays]
  exact (Finset.sum_coe_sort (realActiveRays d r x) (fun p ↦ realRayMult d r x p • p)).symm

/-- Pairing upper bound on `(DRelDSDTO)` (`lem.pair`, real case). -/
theorem dualRelaxedOptVal_realActiveRays_le {m : ℕ} {d : Fin m → ℕ} {r : ℕ}
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : ConicTensorProgram Z (RealTensorSpace d)} {z : Z} {x : RealLiftSpace d r}
    (hzx : (z, x) ∈ liftedPrimalFeasibleReal P r) :
    P.dualRelaxedOptVal (realActiveRays d r x) ≤ (inner ℝ P.cost z : EReal) := by
  rw [ConicTensorProgram.dualRelaxedOptVal_def]
  exact sInf_le ⟨z, mem_dualRelaxedPrimalFeasible_realActiveRays hzx, rfl⟩

/-- Pairing inequality `ub_relax ≤ ub_heur` (`paperv2.tex` `lem.pair`, real case), connected to
`relaxedDualOptVal_le_of_liftedPrimalFeasibleReal`. -/
theorem relaxedDualOptVal_realActiveRays_le {m : ℕ} {d : Fin m → ℕ} {r : ℕ}
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {P : ConicTensorProgram Z (RealTensorSpace d)} {z : Z} {x : RealLiftSpace d r}
    (hzx : (z, x) ∈ liftedPrimalFeasibleReal P r) :
    P.relaxedDualOptVal (realActiveRays d r x) ≤ (inner ℝ P.cost z : EReal) := by
  classical
  rw [← relaxedDualOptVal_insert_zero]
  refine relaxedDualOptVal_le_of_liftedPrimalFeasibleReal hzx fun i ↦ ?_
  by_cases h0 : realLiftRays d r x i = 0
  · rw [h0]; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (mem_realActiveRays_iff.mpr ⟨h0, i, rfl⟩)

/-- Any Hermitian lifted-feasible `(z, x)` makes `z` feasible for `(DRelDSDTO)` over
`hermActiveRays d r x`. -/
theorem mem_dualRelaxedPrimalFeasible_hermActiveRays {m : ℕ} {d : Fin m → ℕ} {r : ℕ}
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : ConicTensorProgram Z (HermTensorSpace d)} {z : Z} {x : HermLiftSpace d r}
    (hzx : (z, x) ∈ liftedPrimalFeasibleHerm P r) :
    z ∈ P.dualRelaxedPrimalFeasible (hermActiveRays d r x) := by
  rw [mem_liftedPrimalFeasibleHerm_iff] at hzx
  rw [ConicTensorProgram.mem_dualRelaxedPrimalFeasible_iff]
  refine ⟨hzx.1, fun p ↦ hermRayMult d r x p.1, fun p ↦ hermRayMult_nonneg d r x p.1, ?_⟩
  rw [hzx.2, hermLiftMap_eq_sum_hermActiveRays]
  exact (Finset.sum_coe_sort (hermActiveRays d r x) (fun p ↦ hermRayMult d r x p • p)).symm

/-- Pairing upper bound on `(DRelDSDTO)` (`lem.pair`, Hermitian case). -/
theorem dualRelaxedOptVal_hermActiveRays_le {m : ℕ} {d : Fin m → ℕ} {r : ℕ}
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    {P : ConicTensorProgram Z (HermTensorSpace d)} {z : Z} {x : HermLiftSpace d r}
    (hzx : (z, x) ∈ liftedPrimalFeasibleHerm P r) :
    P.dualRelaxedOptVal (hermActiveRays d r x) ≤ (inner ℝ P.cost z : EReal) := by
  rw [ConicTensorProgram.dualRelaxedOptVal_def]
  exact sInf_le ⟨z, mem_dualRelaxedPrimalFeasible_hermActiveRays hzx, rfl⟩

/-- Pairing inequality `ub_relax ≤ ub_heur` (`paperv2.tex` `lem.pair`, Hermitian case), connected
to `relaxedDualOptVal_le_of_liftedPrimalFeasibleHerm`. -/
theorem relaxedDualOptVal_hermActiveRays_le {m : ℕ} {d : Fin m → ℕ} {r : ℕ}
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {P : ConicTensorProgram Z (HermTensorSpace d)} {z : Z} {x : HermLiftSpace d r}
    (hzx : (z, x) ∈ liftedPrimalFeasibleHerm P r) :
    P.relaxedDualOptVal (hermActiveRays d r x) ≤ (inner ℝ P.cost z : EReal) := by
  classical
  rw [← relaxedDualOptVal_insert_zero]
  refine relaxedDualOptVal_le_of_liftedPrimalFeasibleHerm hzx fun i ↦ ?_
  by_cases h0 : hermLiftRays d r x i = 0
  · rw [h0]; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (mem_hermActiveRays_iff.mpr ⟨h0, i, rfl⟩)

/-- Sharp equality characterization for `lem.pair`: for any `z ∈ P.dualRelaxedPrimalFeasible 𝒞`,
`P.relaxedDualOptVal 𝒞 = (inner ℝ P.cost z : EReal)` holds if and only if `z` is optimal for
`(DRelDSDTO)` over `𝒞` and strong duality `P.relaxedDualOptVal 𝒞 = P.dualRelaxedOptVal 𝒞`
holds. -/
theorem relaxedDualOptVal_eq_inner_cost_iff_of_mem_dualRelaxedPrimalFeasible
    {Z H : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : ConicTensorProgram Z H} {𝒞 : Finset H} {z : Z}
    (hz : z ∈ P.dualRelaxedPrimalFeasible 𝒞) :
    P.relaxedDualOptVal 𝒞 = (inner ℝ P.cost z : EReal) ↔
      (∀ z' ∈ P.dualRelaxedPrimalFeasible 𝒞, inner ℝ P.cost z ≤ inner ℝ P.cost z') ∧
        P.relaxedDualOptVal 𝒞 = P.dualRelaxedOptVal 𝒞 := by
  have hweak := P.relaxedDualOptVal_le_dualRelaxedOptVal 𝒞
  have hupper : P.dualRelaxedOptVal 𝒞 ≤ (inner ℝ P.cost z : EReal) := by
    rw [ConicTensorProgram.dualRelaxedOptVal_def]; exact sInf_le ⟨z, hz, rfl⟩
  refine ⟨fun heq ↦ ⟨fun z' hz' ↦ ?_, le_antisymm hweak (heq ▸ hupper)⟩, fun ⟨hopt, hsd⟩ ↦ ?_⟩
  · have hle : (inner ℝ P.cost z : EReal) ≤ (inner ℝ P.cost z' : EReal) := by
      rw [← heq]; exact hweak.trans (by
        rw [ConicTensorProgram.dualRelaxedOptVal_def]; exact sInf_le ⟨z', hz', rfl⟩)
    exact EReal.coe_le_coe_iff.mp hle
  · have hlb : (inner ℝ P.cost z : EReal) ≤ P.dualRelaxedOptVal 𝒞 := by
      rw [ConicTensorProgram.dualRelaxedOptVal_def, le_sInf_iff, Set.forall_mem_image]
      exact fun z' hz' ↦ EReal.coe_le_coe_iff.mpr (hopt z' hz')
    exact hsd.trans (le_antisymm hupper hlb)

/-- Sharp equality form of `lem.pair` (real lifted case). -/
theorem relaxedDualOptVal_realActiveRays_eq_iff {m : ℕ} {d : Fin m → ℕ} {r : ℕ}
    {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    {P : ConicTensorProgram Z (RealTensorSpace d)} {z : Z} {x : RealLiftSpace d r}
    (hzx : (z, x) ∈ liftedPrimalFeasibleReal P r) :
    P.relaxedDualOptVal (realActiveRays d r x) = (inner ℝ P.cost z : EReal) ↔
      (∀ z' ∈ P.dualRelaxedPrimalFeasible (realActiveRays d r x),
        inner ℝ P.cost z ≤ inner ℝ P.cost z') ∧
        P.relaxedDualOptVal (realActiveRays d r x) = P.dualRelaxedOptVal (realActiveRays d r x) :=
  relaxedDualOptVal_eq_inner_cost_iff_of_mem_dualRelaxedPrimalFeasible
    (mem_dualRelaxedPrimalFeasible_realActiveRays hzx)

private lemma realId_one_smul_ray {c : ℝ} (hc : 0 < c) :
    let d : Fin 1 → ℕ := fun _ ↦ 1
    c • realId d =
      realProdTensor (fun _ : Fin 1 ↦ EuclideanSpace.single (0 : Fin 1) (Real.sqrt c)) := by
  intro d; ext σ τ
  have hσ : σ = fun _ ↦ 0 := funext fun k ↦ Fin.eq_zero (σ k)
  have hτ : τ = fun _ ↦ 0 := funext fun k ↦ Fin.eq_zero (τ k)
  subst hσ hτ
  simp [toMatrix_realProdTensor_apply, Real.mul_self_sqrt hc.le]

private lemma realId_one_ne_zero : realId (fun _ : Fin 1 ↦ 1) ≠ 0 := by
  intro h0
  have h := congrArg (fun M : RealTensorSpace (fun _ : Fin 1 ↦ 1) ↦
    M.toMatrix (fun _ ↦ 0) (fun _ ↦ 0)) h0
  simp [toMatrix_realId] at h

private lemma inner_realId_one_nonneg {z : RealTensorSpace (fun _ : Fin 1 ↦ 1)}
    (hz : z ∈ realPsdtCone (fun _ : Fin 1 ↦ 1)) :
    0 ≤ inner ℝ (realId (fun _ : Fin 1 ↦ 1)) z := by
  rw [inner_realId_left, Matrix.trace]
  exact Finset.sum_nonneg fun _ _ ↦ (realPsdtCone_le_psdCone _ hz).diag_nonneg

private lemma inner_realId_one_self :
    inner ℝ (realId (fun _ : Fin 1 ↦ 1)) (realId (fun _ : Fin 1 ↦ 1)) = 1 := by
  rw [inner_realId_left, toMatrix_realId, Matrix.trace_one, card_tensorIdx_eq, ambientDim_def]
  simp

/-- **Explicit counterexample refuting the verbatim equality claim of `lem.pair` (`L737–743`)**:
on `RealTensorSpace ![1]` with `coneZ = coneT = realPsdtCone`, `A = id`, `a = 0`, `c = realId`,
`z = realId`, and `x` lifting `realId`, `R(x) = {realId}` is affinely and linearly independent and
`(z, x)` is lifted-feasible with `ub_heur = 1`, yet `0 ∈ P.dualRelaxedPrimalFeasible {realId}`
gives `ub_relax = dualRelaxedOptVal = 0 < 1`. -/
theorem counterexample_lem_pair_equality_false :
    let d : Fin 1 → ℕ := fun _ ↦ 1
    let P : ConicTensorProgram (RealTensorSpace d) (RealTensorSpace d) :=
      ⟨realPsdtCone d, realPsdtCone d, .id ℝ _, 0, realId d⟩
    let z : RealTensorSpace d := realId d
    let x : RealLiftSpace d 1 :=
      WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ EuclideanSpace.single (0 : Fin 1) 1
    (z, x) ∈ liftedPrimalFeasibleReal P 1 ∧
      realActiveRays d 1 x = {realId d} ∧
      AffineIndependent ℝ (fun p : ↥(realActiveRays d 1 x : Set (RealTensorSpace d)) ↦
        (p : RealTensorSpace d)) ∧
      LinearIndependent ℝ (fun p : ↥(realActiveRays d 1 x : Set (RealTensorSpace d)) ↦
        (p : RealTensorSpace d)) ∧
      Function.Injective P.linMap ∧
      inner ℝ P.cost z = 1 ∧ inner ℝ P.cost (realLiftMap d 1 x) = 1 ∧
      (0 : RealTensorSpace d) ∈ P.dualRelaxedPrimalFeasible (realActiveRays d 1 x) ∧
      P.dualRelaxedOptVal (realActiveRays d 1 x) = (0 : EReal) ∧
      P.relaxedDualOptVal (realActiveRays d 1 x) = (0 : EReal) ∧
      P.relaxedDualOptVal (realActiveRays d 1 x) < (inner ℝ P.cost z : EReal) := by
  intro d P z x
  have h1 : realProdTensor (fun _ : Fin 1 ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      realId d := by
    simpa [Real.sqrt_one] using (realId_one_smul_ray one_pos).symm
  have hlift : realLiftMap d 1 x = realId d := by
    rw [realLiftMap_def, Fin.sum_univ_one]; exact h1
  have hfeas : (z, x) ∈ liftedPrimalFeasibleReal P 1 := by
    rw [mem_liftedPrimalFeasibleReal_iff]
    exact ⟨realId_mem_realPsdtCone d,
      by change realId d + 0 = realLiftMap d 1 x; rw [add_zero, hlift]⟩
  have hray0 : realLiftRays d 1 x 0 = realId d := by rw [realLiftRays_apply]; exact h1
  have hR : realActiveRays d 1 x = {realId d} := by
    ext p; rw [mem_realActiveRays_iff, Finset.mem_singleton]
    exact ⟨fun ⟨_, i, hi⟩ ↦ by rw [Fin.eq_zero i, hray0] at hi; exact hi.symm,
      fun hp ↦ hp ▸ ⟨realId_one_ne_zero, 0, hray0⟩⟩
  have hsub : Subsingleton ↥(realActiveRays d 1 x : Set (RealTensorSpace d)) := ⟨fun a b ↦
    Subtype.ext (by
      obtain ⟨_, i, hi⟩ := mem_realActiveRays_iff.mp a.2
      obtain ⟨_, j, hj⟩ := mem_realActiveRays_iff.mp b.2
      rw [Fin.eq_zero i, hray0] at hi; rw [Fin.eq_zero j, hray0] at hj
      exact hi.symm.trans hj)⟩
  have hlin : LinearIndependent ℝ (fun p : ↥(realActiveRays d 1 x : Set (RealTensorSpace d)) ↦
      (p : RealTensorSpace d)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg p
    have hp : (p : RealTensorSpace d) = realId d := by
      obtain ⟨_, i, hi⟩ := mem_realActiveRays_iff.mp p.2
      rw [Fin.eq_zero i, hray0] at hi; exact hi.symm
    have hsum : (∑ q : ↥(realActiveRays d 1 x : Set (RealTensorSpace d)),
        g q • (q : RealTensorSpace d)) = g p • realId d := by
      rw [Finset.sum_eq_single p (fun _ _ hqp ↦ False.elim (hqp (Subsingleton.elim _ _)))
        (fun hm ↦ False.elim (hm (Finset.mem_univ p))), hp]
    rw [hsum] at hg; exact (smul_eq_zero.mp hg).resolve_right realId_one_ne_zero
  have h0_feas : (0 : RealTensorSpace d) ∈ P.dualRelaxedPrimalFeasible (realActiveRays d 1 x) := by
    rw [ConicTensorProgram.mem_dualRelaxedPrimalFeasible_iff]
    exact ⟨(realPsdtCone d).zero_mem, fun _ ↦ 0, fun _ ↦ le_rfl,
      by change (0 : RealTensorSpace d) + 0 = _; simp⟩
  have hdual_opt : P.dualRelaxedOptVal (realActiveRays d 1 x) = (0 : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [ConicTensorProgram.dualRelaxedOptVal_def]
      exact (sInf_le (Set.mem_image_of_mem _ h0_feas)).trans_eq (by simp)
    · rw [ConicTensorProgram.dualRelaxedOptVal_def, le_sInf_iff, Set.forall_mem_image]
      intro z' hz'; rw [ConicTensorProgram.mem_dualRelaxedPrimalFeasible_iff] at hz'
      rw [EReal.coe_nonneg]; exact inner_realId_one_nonneg hz'.1
  have hy0 : (0 : RealTensorSpace d) ∈ P.relaxedDualFeasible (realActiveRays d 1 x) := by
    rw [ConicTensorProgram.mem_relaxedDualFeasible_iff]
    refine ⟨fun _ _ ↦ by simp, ?_⟩
    dsimp [P]; rw [map_zero, neg_zero, zero_add]
    exact realPsdtCone_le_innerDual d (realId_mem_realPsdtCone d)
  have hrel_opt : P.relaxedDualOptVal (realActiveRays d 1 x) = (0 : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [ConicTensorProgram.relaxedDualOptVal_def, sSup_le_iff, Set.forall_mem_image]
      intro yStar _; change (inner ℝ (-(0 : RealTensorSpace d)) yStar : EReal) ≤ 0; simp
    · rw [ConicTensorProgram.relaxedDualOptVal_def]
      exact (by simp : (0 : EReal) = (inner ℝ (-P.offset) (0 : RealTensorSpace d) : EReal)) ▸
        le_sSup ⟨0, hy0, rfl⟩
  refine ⟨hfeas, hR, affineIndependent_of_subsingleton _ _, hlin, Function.injective_id,
    inner_realId_one_self, by rw [hlift]; exact inner_realId_one_self,
    h0_feas, hdual_opt, hrel_opt, ?_⟩
  rw [hrel_opt, inner_realId_one_self]; exact EReal.coe_lt_coe_iff.mpr one_pos

/-- Certified positive witness for the sharp equality form of `lem.pair`: on
`RealTensorSpace ![1]` with `A = -id`, `a = realId`, `c = realId`, `z = 0`, and `x` lifting
`realId`, `z` is optimal for `(DRelDSDTO)` over `R(x) = {realId}`, strong duality holds, and
`ub_relax = ⟨c, z⟩ = 0`. -/
theorem witness_lem_pair_equality :
    let d : Fin 1 → ℕ := fun _ ↦ 1
    let P : ConicTensorProgram (RealTensorSpace d) (RealTensorSpace d) :=
      ⟨realPsdtCone d, realPsdtCone d, -(.id ℝ _), realId d, realId d⟩
    let z : RealTensorSpace d := 0
    let x : RealLiftSpace d 1 :=
      WithLp.toLp 2 fun _ ↦ WithLp.toLp 2 fun _ ↦ EuclideanSpace.single (0 : Fin 1) 1
    (z, x) ∈ liftedPrimalFeasibleReal P 1 ∧
      realActiveRays d 1 x = {realId d} ∧
      Function.Injective P.linMap ∧
      P.relaxedDualOptVal (realActiveRays d 1 x) = P.dualRelaxedOptVal (realActiveRays d 1 x) ∧
      P.relaxedDualOptVal (realActiveRays d 1 x) = (inner ℝ P.cost z : EReal) := by
  intro d P z x
  have h1 : realProdTensor (fun _ : Fin 1 ↦ EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) =
      realId d := by
    simpa [Real.sqrt_one] using (realId_one_smul_ray one_pos).symm
  have hlift : realLiftMap d 1 x = realId d := by rw [realLiftMap_def, Fin.sum_univ_one]; exact h1
  have hfeas : (z, x) ∈ liftedPrimalFeasibleReal P 1 := by
    rw [mem_liftedPrimalFeasibleReal_iff]
    exact ⟨(realPsdtCone d).zero_mem, by
      change -(0 : RealTensorSpace d) + realId d = realLiftMap d 1 x
      rw [neg_zero, zero_add, hlift]⟩
  have hray0 : realLiftRays d 1 x 0 = realId d := by rw [realLiftRays_apply]; exact h1
  have hR : realActiveRays d 1 x = {realId d} := by
    ext p; rw [mem_realActiveRays_iff, Finset.mem_singleton]
    exact ⟨fun ⟨_, i, hi⟩ ↦ by rw [Fin.eq_zero i, hray0] at hi; exact hi.symm,
      fun hp ↦ hp ▸ ⟨realId_one_ne_zero, 0, hray0⟩⟩
  have h0_dual : (0 : RealTensorSpace d) ∈ P.relaxedDualFeasible (realActiveRays d 1 x) := by
    rw [ConicTensorProgram.mem_relaxedDualFeasible_iff]
    refine ⟨fun _ _ ↦ by simp, ?_⟩
    dsimp [P]; rw [map_zero, neg_zero, zero_add]
    exact realPsdtCone_le_innerDual d (realId_mem_realPsdtCone d)
  have hrel0 : P.relaxedDualOptVal (realActiveRays d 1 x) = (0 : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [ConicTensorProgram.relaxedDualOptVal_def, sSup_le_iff, Set.forall_mem_image]
      intro yStar hyStar
      rw [ConicTensorProgram.mem_relaxedDualFeasible_iff] at hyStar
      have hge := hyStar.1 (realId d) (by rw [hR]; simp)
      change (inner ℝ (-realId d) yStar : EReal) ≤ 0
      rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff, inner_neg_left,
        real_inner_comm]
      linarith
    · rw [ConicTensorProgram.relaxedDualOptVal_def]
      exact (by simp : (0 : EReal) = (inner ℝ (-P.offset) (0 : RealTensorSpace d) : EReal)) ▸
        le_sSup ⟨0, h0_dual, rfl⟩
  have hdual0 : P.dualRelaxedOptVal (realActiveRays d 1 x) = (0 : EReal) := by
    refine le_antisymm ((dualRelaxedOptVal_realActiveRays_le hfeas).trans_eq (by simp [z])) ?_
    rw [ConicTensorProgram.dualRelaxedOptVal_def, le_sInf_iff, Set.forall_mem_image]
    intro z' hz'; rw [ConicTensorProgram.mem_dualRelaxedPrimalFeasible_iff] at hz'
    rw [EReal.coe_nonneg]; exact inner_realId_one_nonneg hz'.1
  refine ⟨hfeas, hR, neg_injective, hrel0.trans hdual0.symm, by rw [hrel0]; simp [z]⟩

end PairingLemma

attribute [nolint defsWithUnderscore]
  realActiveRays realRayMult hermActiveRays hermRayMult

end Papers.arxiv_2511_05258
