module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Mathijs Fraaije,
   "Tropical sampling from Feynman measures", arXiv:2504.09613 (v2),
   https://arxiv.org/abs/2504.09613, DOI: https://doi.org/10.1016/j.cpc.2025.109846. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Tropical Flattening Coordinate Transformation and Sector Jacobians

Formalizes the tropical parameter transformation `κ ← κ * ξ^{1/ω}` and sector flattening change
of variables (`Sec 2.3`, `feynsamp.tex:152-168`; `App A`, `feynsamp.tex:1174-1256`) on ordered
gauge sectors under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2504.09613».tropKappaSeq`, `Papers.«arxiv-2504.09613».tropSectorEval`,
  `Papers.«arxiv-2504.09613».tropFlatten`, `Papers.«arxiv-2504.09613».tropGaugeSector`.
- `Papers.«arxiv-2504.09613».mem_tropGaugeSector_iff_existsUnique_tropFlatten`,
  `Papers.«arxiv-2504.09613».hasFDerivAt_tropFlatten`,
  `Papers.«arxiv-2504.09613».det_fderiv_tropFlatten`,
  `Papers.«arxiv-2504.09613».omegaNext`.
- `Papers.«arxiv-2504.09613».lintegral_tropGaugeSector_tropFlatten`,
  `Papers.«arxiv-2504.09613».integral_tropGaugeSector_tropFlatten`.

## Source correspondence

- Section 2.3 (`feynsamp.tex:152-166`) and Appendix A (`feynsamp.tex:1174-1256`): recursive
  scale sequence `κ`, flattening diffeomorphism `(0, 1)^m → tropGaugeSector m`, and exact
  Jacobian cancellation of sector power weights.
-/

public section

namespace Papers.arxiv_2504_09613

open Set MeasureTheory
open scoped ENNReal

/-! ### Continuous Parameter Map, Flattening Jacobian, and Gauge Sectors -/

section FlatteningAndJacobian

private lemma fin_Iic_succ {n : ℕ} (i : Fin n) :
    Finset.Iic i.succ = insert i.succ (Finset.Iic i.castSucc) :=
  Finset.ext fun _ ↦ by
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.ext_iff, Fin.le_def, Fin.val_succ,
      Fin.val_castSucc]; omega

private lemma notMem_Iic_castSucc {n : ℕ} (i : Fin n) : i.succ ∉ Finset.Iic i.castSucc := by
  simp only [Finset.mem_Iic, Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega

private lemma fin_Iic_zero (n : ℕ) : Finset.Iic (0 : Fin (n + 1)) = {0} :=
  Finset.ext fun _ ↦ by simp

private lemma prod_lt_one_of_pos_of_lt_one {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ} (h0 : ∀ i ∈ s, 0 < f i) (h1 : ∀ i ∈ s, f i < 1) : ∏ i ∈ s, f i < 1 := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using h1 a (Finset.mem_singleton_self a)
  | cons a s hna _ ih =>
    rw [Finset.prod_cons]
    have ha : a ∈ Finset.cons a s hna := Finset.mem_cons_self a s
    exact (mul_lt_mul_of_pos_left (ih (fun i hi ↦ h0 i (Finset.mem_cons_of_mem hi))
      fun i hi ↦ h1 i (Finset.mem_cons_of_mem hi)) (h0 a ha)).trans
      (by rw [mul_one]; exact h1 a ha)

/-- Recursive tropical scale sequence `κ_0 = 1`, `κ_{i+1} = κ_i * ξ_i^{1 / ω_i}`. -/
noncomputable def tropKappaSeq {m : ℕ} (ωs ξ : Fin m → ℝ) : Fin (m + 1) → ℝ :=
  Fin.induction (motive := fun _ ↦ ℝ) 1 (fun i acc ↦ acc * (ξ i) ^ (ωs i)⁻¹)

/-- Initial scale `κ_0 = 1`. -/
@[simp] theorem tropKappaSeq_zero {m : ℕ} (ωs ξ : Fin m → ℝ) : tropKappaSeq ωs ξ 0 = 1 :=
  Fin.induction_zero _ _

/-- Recursive step `κ_{i+1} = κ_i * ξ_i^{1 / ω_i}`. -/
@[simp] theorem tropKappaSeq_succ {m : ℕ} (ωs ξ : Fin m → ℝ) (i : Fin m) :
    tropKappaSeq ωs ξ i.succ = tropKappaSeq ωs ξ i.castSucc * (ξ i) ^ (ωs i)⁻¹ :=
  Fin.induction_succ _ _ i

/-- Partial-product evaluation `y_j = ∏_{k ≤ j} ξ_k^{1 / ω_k}` along sector parameters. -/
noncomputable def tropSectorEval {m : ℕ} (ωs ξ : Fin m → ℝ) (j : Fin m) : ℝ :=
  ∏ k ∈ Finset.Iic j, (ξ k) ^ (ωs k)⁻¹

/-- Unfolding characterization of `tropSectorEval`. -/
theorem tropSectorEval_def {m : ℕ} (ωs ξ : Fin m → ℝ) :
    tropSectorEval ωs ξ = fun j ↦ ∏ k ∈ Finset.Iic j, (ξ k) ^ (ωs k)⁻¹ := by
  funext j; rw [tropSectorEval]

/-- Pointwise evaluation of `tropSectorEval`. -/
@[simp] theorem tropSectorEval_apply {m : ℕ} (ωs ξ : Fin m → ℝ) (j : Fin m) :
    tropSectorEval ωs ξ j = ∏ k ∈ Finset.Iic j, (ξ k) ^ (ωs k)⁻¹ := by rw [tropSectorEval_def]

/-- `tropKappaSeq ωs ξ j.succ` agrees with `tropSectorEval ωs ξ j`. -/
theorem tropKappaSeq_succ_eq_tropSectorEval {m : ℕ} (ωs ξ : Fin m → ℝ) (j : Fin m) :
    tropKappaSeq ωs ξ j.succ = tropSectorEval ωs ξ j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt j.isLt)
  induction j using Fin.induction with
  | zero =>
    rw [tropKappaSeq_succ, Fin.castSucc_zero, tropKappaSeq_zero, one_mul, tropSectorEval_apply,
      fin_Iic_zero, Finset.prod_singleton]
  | succ i ih =>
    rw [tropKappaSeq_succ, show i.succ.castSucc = i.castSucc.succ from rfl, ih,
      tropSectorEval_apply, tropSectorEval_apply, fin_Iic_succ,
      Finset.prod_insert (notMem_Iic_castSucc i), mul_comm]

/-- Flattening map `ξ ↦ (y_0, ..., y_{m-1})` with `y_j = ∏_{k ≤ j} ξ_k^{1 / ω_k}`. -/
noncomputable def tropFlatten {m : ℕ} (ωs ξ : Fin m → ℝ) : Fin m → ℝ := tropSectorEval ωs ξ

/-- Unfolding characterization of `tropFlatten`. -/
theorem tropFlatten_def {m : ℕ} (ωs ξ : Fin m → ℝ) :
    tropFlatten ωs ξ = tropSectorEval ωs ξ := by rw [tropFlatten]

/-- Pointwise evaluation of `tropFlatten`. -/
@[simp] theorem tropFlatten_apply {m : ℕ} (ωs ξ : Fin m → ℝ) (j : Fin m) :
    tropFlatten ωs ξ j = ∏ k ∈ Finset.Iic j, (ξ k) ^ (ωs k)⁻¹ := by
  rw [tropFlatten_def, tropSectorEval_apply]

/-- Positivity of `tropFlatten ωs ξ` when all coordinates of `ξ` are positive. -/
theorem tropFlatten_pos {m : ℕ} (ωs : Fin m → ℝ) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i)
    (j : Fin m) : 0 < tropFlatten ωs ξ j := by
  rw [tropFlatten_apply]; exact Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (hξ k) _

/-- `tropFlatten ωs ξ j < 1` when `ξ ∈ (0, 1)^m` and `ωs > 0`. -/
theorem tropFlatten_lt_one {m : ℕ} {ωs ξ : Fin m → ℝ} (hω : ∀ i, 0 < ωs i)
    (hξ : ∀ i, ξ i ∈ Ioo (0 : ℝ) 1) (j : Fin m) : tropFlatten ωs ξ j < 1 := by
  rw [tropFlatten_apply]
  exact prod_lt_one_of_pos_of_lt_one ⟨j, Finset.mem_Iic.mpr le_rfl⟩
    (fun k _ ↦ Real.rpow_pos_of_pos (hξ k).1 _)
    fun k _ ↦ Real.rpow_lt_one (hξ k).1.le (hξ k).2 (inv_pos.mpr (hω k))

/-- Strict antitonicity of `tropFlatten ωs ξ` when `ξ ∈ (0, 1)^m` and `ωs > 0`. -/
theorem tropFlatten_strictAnti {m : ℕ} {ωs ξ : Fin m → ℝ} (hω : ∀ i, 0 < ωs i)
    (hξ : ∀ i, ξ i ∈ Ioo (0 : ℝ) 1) : StrictAnti (tropFlatten ωs ξ) := fun i j hij ↦ by
  have hun : Finset.Iic j = Finset.Iic i ∪ Finset.Ioc i j :=
    Finset.ext fun _ ↦ by simp only [Finset.mem_Iic, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Iic i) (Finset.Ioc i j) := Finset.disjoint_left.mpr
    fun k h1 h2 ↦ by simp only [Finset.mem_Iic, Finset.mem_Ioc] at h1 h2; omega
  rw [tropFlatten_apply, tropFlatten_apply, hun, Finset.prod_union hdisj]
  exact mul_lt_of_lt_one_right (Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (hξ k).1 _)
    (prod_lt_one_of_pos_of_lt_one ⟨j, Finset.mem_Ioc.mpr ⟨hij, le_rfl⟩⟩
      (fun k _ ↦ Real.rpow_pos_of_pos (hξ k).1 _)
      fun k _ ↦ Real.rpow_lt_one (hξ k).1.le (hξ k).2 (inv_pos.mpr (hω k)))

/-- Ordered open gauge sector `{y : Fin m → ℝ | 1 > y_0 > ... > y_{m-1} > 0}`. -/
def tropGaugeSector (m : ℕ) : Set (Fin m → ℝ) :=
  {y | (∀ i, 0 < y i) ∧ (∀ i, y i < 1) ∧ ∀ i j, i < j → y j < y i}

/-- Unfolding characterization of `tropGaugeSector`. -/
theorem tropGaugeSector_def (m : ℕ) :
    tropGaugeSector m = {y | (∀ i, 0 < y i) ∧ (∀ i, y i < 1) ∧ ∀ i j, i < j → y j < y i} := by
  rw [tropGaugeSector]

/-- Membership characterization for `tropGaugeSector`. -/
@[simp] theorem mem_tropGaugeSector_iff (m : ℕ) (y : Fin m → ℝ) :
    y ∈ tropGaugeSector m ↔ (∀ i, 0 < y i) ∧ (∀ i, y i < 1) ∧ ∀ i j, i < j → y j < y i := by
  rw [tropGaugeSector_def]; rfl

/-- `tropGaugeSector m` is measurable. -/
theorem measurableSet_tropGaugeSector (m : ℕ) : MeasurableSet (tropGaugeSector m) := by
  rw [show tropGaugeSector m = (⋂ i : Fin m, {y | 0 < y i}) ∩ (⋂ i : Fin m, {y | y i < 1}) ∩
      (⋂ p : {p : Fin m × Fin m // p.1 < p.2}, {y | y p.1.2 < y p.1.1}) from by
    ext y; simp [mem_tropGaugeSector_iff, and_assoc]]
  exact ((MeasurableSet.iInter fun i ↦ (isOpen_lt continuous_const
      (continuous_apply i)).measurableSet).inter (MeasurableSet.iInter fun i ↦
      (isOpen_lt (continuous_apply i) continuous_const).measurableSet)).inter
    (MeasurableSet.iInter fun p ↦ (isOpen_lt (continuous_apply p.1.2)
      (continuous_apply p.1.1)).measurableSet)

private noncomputable def tropUnflatten {m : ℕ} (ωs y : Fin m → ℝ) (i : Fin m) : ℝ :=
  (y i / Fin.cons (α := fun _ ↦ ℝ) 1 y i.castSucc) ^ ωs i

private theorem tropUnflatten_right_inv {m : ℕ} {ωs y : Fin m → ℝ} (hω : ∀ i, 0 < ωs i)
    (hy : y ∈ tropGaugeSector m) :
    (tropUnflatten ωs y ∈ Set.univ.pi fun _ ↦ Ioo (0 : ℝ) 1) ∧
      tropFlatten ωs (tropUnflatten ωs y) = y := by
  rcases m with _ | n
  · exact ⟨fun i ↦ Fin.elim0 i, by ext i; exact Fin.elim0 i⟩
  · have hy' := (mem_tropGaugeSector_iff (n + 1) y).mp hy
    have hlt (i : Fin (n + 1)) : y i < Fin.cons (α := fun _ ↦ ℝ) 1 y i.castSucc :=
      Fin.cases (by simpa using hy'.2.1 0)
        (fun j ↦ hy'.2.2 j.castSucc j.succ Fin.castSucc_lt_succ) i
    have hpos (i : Fin (n + 1)) : 0 < Fin.cons (α := fun _ ↦ ℝ) 1 y i.castSucc :=
      (hy'.1 i).trans (hlt i)
    refine ⟨fun i _ ↦ ⟨Real.rpow_pos_of_pos (div_pos (hy'.1 i) (hpos i)) _,
        Real.rpow_lt_one (div_pos (hy'.1 i) (hpos i)).le ((div_lt_one (hpos i)).mpr (hlt i))
          (hω i)⟩, ?_⟩
    have hfac (k : Fin (n + 1)) :
        (tropUnflatten ωs y k) ^ (ωs k)⁻¹ = y k / Fin.cons (α := fun _ ↦ ℝ) 1 y k.castSucc :=
      Real.rpow_rpow_inv (div_pos (hy'.1 k) (hpos k)).le (hω k).ne'
    ext j; rw [tropFlatten_apply]; simp_rw [hfac]
    induction j using Fin.induction with
    | zero => rw [fin_Iic_zero, Finset.prod_singleton, Fin.castSucc_zero, Fin.cons_zero, div_one]
    | succ i ih =>
      rw [fin_Iic_succ, Finset.prod_insert (notMem_Iic_castSucc i), ih,
        show i.succ.castSucc = i.castSucc.succ from rfl, Fin.cons_succ]
      exact div_mul_cancel₀ _ (hy'.1 i.castSucc).ne'

private theorem tropUnflatten_tropFlatten {m : ℕ} {ωs ξ : Fin m → ℝ} (hω : ∀ i, 0 < ωs i)
    (hξ : ξ ∈ Set.univ.pi fun _ ↦ Ioo (0 : ℝ) 1) : tropUnflatten ωs (tropFlatten ωs ξ) = ξ := by
  rcases m with _ | n
  · ext i; exact Fin.elim0 i
  · have hξ0 (i) : 0 < ξ i := (hξ i trivial).1
    ext i; dsimp only [tropUnflatten]; induction i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, Fin.cons_zero, div_one, tropFlatten_apply, fin_Iic_zero,
        Finset.prod_singleton]; exact Real.rpow_inv_rpow (hξ0 0).le (hω 0).ne'
    | succ j =>
      rw [show j.succ.castSucc = j.castSucc.succ from rfl, Fin.cons_succ, tropFlatten_apply,
        tropFlatten_apply, fin_Iic_succ, Finset.prod_insert (notMem_Iic_castSucc j),
        mul_div_cancel_right₀ _ (Finset.prod_pos fun k _ ↦ Real.rpow_pos_of_pos (hξ0 k) _).ne']
      exact Real.rpow_inv_rpow (hξ0 j.succ).le (hω j.succ).ne'

/-- Unique invertibility of `tropFlatten ωs` between `(0, 1)^m` and `tropGaugeSector m`. -/
theorem mem_tropGaugeSector_iff_existsUnique_tropFlatten {m : ℕ} {ωs : Fin m → ℝ}
    (hω : ∀ i, 0 < ωs i) (y : Fin m → ℝ) :
    y ∈ tropGaugeSector m ↔ ∃! ξ ∈ Set.univ.pi fun _ ↦ Ioo (0 : ℝ) 1, tropFlatten ωs ξ = y :=
  ⟨fun hy ↦ ⟨tropUnflatten ωs y, tropUnflatten_right_inv hω hy,
      fun _ ⟨hξm, hξeq⟩ ↦ by rw [← hξeq, tropUnflatten_tropFlatten hω hξm]⟩,
    fun ⟨_, ⟨hξm, hξeq⟩, _⟩ ↦ hξeq ▸ (mem_tropGaugeSector_iff m _).mpr
      ⟨tropFlatten_pos ωs fun i ↦ (hξm i trivial).1,
      tropFlatten_lt_one hω fun i ↦ hξm i trivial,
      tropFlatten_strictAnti hω fun i ↦ hξm i trivial⟩⟩

private theorem image_tropFlatten_eq_tropGaugeSector {m : ℕ} {ωs : Fin m → ℝ}
    (hω : ∀ i, 0 < ωs i) :
    tropFlatten ωs '' (Set.univ.pi fun _ ↦ Ioo (0 : ℝ) 1) = tropGaugeSector m := by
  ext y; rw [Set.mem_image, mem_tropGaugeSector_iff_existsUnique_tropFlatten hω y]
  exact ⟨fun ⟨ξ, h⟩ ↦ ⟨ξ, h, fun _ h' ↦ by
      rw [← tropUnflatten_tropFlatten hω h'.1, h'.2, ← h.2, tropUnflatten_tropFlatten hω h.1]⟩,
    fun ⟨ξ, hξ, _⟩ ↦ ⟨ξ, hξ⟩⟩

private theorem injOn_tropFlatten {m : ℕ} {ωs : Fin m → ℝ} (hω : ∀ i, 0 < ωs i) :
    Set.InjOn (tropFlatten ωs) (Set.univ.pi fun _ ↦ Ioo (0 : ℝ) 1) := fun _ h₁ _ h₂ heq ↦ by
  rw [← tropUnflatten_tropFlatten hω h₁, heq, tropUnflatten_tropFlatten hω h₂]

/-- Derivative linear map of `tropFlatten ωs` at `ξ`. -/
noncomputable def tropFlattenFDeriv {m : ℕ} (ωs ξ : Fin m → ℝ) :
    (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    ∑ k ∈ Finset.Iic j, (tropFlatten ωs ξ j * (ωs k)⁻¹ * (ξ k)⁻¹) • ContinuousLinearMap.proj k

/-- Fréchet differentiability of `tropFlatten ωs` at any positive point `ξ`. -/
theorem hasFDerivAt_tropFlatten {m : ℕ} (ωs : Fin m → ℝ) {ξ : Fin m → ℝ} (hξ : ∀ i, 0 < ξ i) :
    HasFDerivAt (tropFlatten ωs) (tropFlattenFDeriv ωs ξ) ξ := by
  rw [show tropFlatten ωs = fun x j ↦ ∏ k ∈ Finset.Iic j, (x k) ^ (ωs k)⁻¹ from
    funext fun x ↦ funext fun j ↦ tropFlatten_apply ωs x j]
  refine hasFDerivAt_pi.mpr fun j ↦ ?_
  have hfk (k : Fin m) : HasFDerivAt (fun x : Fin m → ℝ ↦ (x k) ^ (ωs k)⁻¹)
      (((ωs k)⁻¹ * (ξ k) ^ ((ωs k)⁻¹ - 1)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k) ξ :=
    HasDerivAt.comp_hasFDerivAt (𝕜' := ℝ) ξ
      (Real.hasDerivAt_rpow_const (Or.inl (hξ k).ne')) (hasFDerivAt_apply k ξ)
  convert HasFDerivAt.finsetProd fun k _ ↦ hfk k using 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [smul_smul, Real.rpow_sub (hξ k), Real.rpow_one, div_eq_mul_inv]; congr 1
  have hmul := Finset.prod_erase_mul (Finset.Iic j) (fun l ↦ (ξ l) ^ (ωs l)⁻¹) hk
  rw [← tropFlatten_apply] at hmul; rw [← hmul]; ring

/-- Jacobian determinant of `tropFlatten ωs` at `ξ`. -/
theorem det_fderiv_tropFlatten {m : ℕ} (ωs ξ : Fin m → ℝ) :
    (tropFlattenFDeriv ωs ξ).det = ∏ k : Fin m, (tropFlatten ωs ξ k * (ωs k)⁻¹ * (ξ k)⁻¹) := by
  let M : Matrix (Fin m) (Fin m) ℝ := LinearMap.toMatrix' (tropFlattenFDeriv ωs ξ)
  have hM (j k : Fin m) : M j k =
      if k ≤ j then tropFlatten ωs ξ j * (ωs k)⁻¹ * (ξ k)⁻¹ else 0 := by
    simp only [M, LinearMap.toMatrix'_apply, tropFlattenFDeriv, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_pi', sum_apply, smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_Iic]
  have htri : M.IsLowerTriangular := fun j k hjk ↦ by
    rw [hM, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (OrderDual.toDual_lt_toDual.mp hjk))]
  change LinearMap.det (tropFlattenFDeriv ωs ξ : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ)) = _
  rw [← LinearMap.det_toMatrix', M.det_of_isLowerTriangular htri]
  exact Finset.prod_congr rfl fun k _ ↦
    by rw [hM, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]

/-- Successor weight `ω_{k+1}` along a sector chain, equal to `0` at the final step. -/
noncomputable def omegaNext {m : ℕ} (ωs : Fin m → ℝ) (k : Fin m) : ℝ :=
  if h : k.1 + 1 < m then ωs ⟨k.1 + 1, h⟩ else 0

/-- Unfolding characterization of `omegaNext`. -/
theorem omegaNext_def {m : ℕ} (ωs : Fin m → ℝ) (k : Fin m) :
    omegaNext ωs k = if h : k.1 + 1 < m then ωs ⟨k.1 + 1, h⟩ else 0 := by rw [omegaNext]

private theorem sum_Ici_sub_omegaNext {m : ℕ} (ωs : Fin m → ℝ) (j : Fin m) :
    ∑ k ∈ Finset.Ici j, (ωs k - omegaNext ωs k) = ωs j := by
  suffices h : ∀ d : ℕ, ∀ j : Fin m, m - 1 - j.1 = d →
      ∑ k ∈ Finset.Ici j, (ωs k - omegaNext ωs k) = ωs j from h (m - 1 - j.1) j rfl
  intro d; induction d with
  | zero =>
    intro j _
    have hnot : ¬ j.1 + 1 < m := by have := j.isLt; omega
    have hIci : Finset.Ici j = {j} := Finset.ext fun k ↦ by
      simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
      have := k.isLt; omega
    simp only [hIci, Finset.sum_singleton, omegaNext_def, hnot, ↓reduceDIte, sub_zero]
  | succ d ih =>
    intro j hd; have hlt : j.1 + 1 < m := by have := j.isLt; omega
    let j' : Fin m := ⟨j.1 + 1, hlt⟩
    have hIci : Finset.Ici j = insert j (Finset.Ici j') := Finset.ext fun k ↦ by
      simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff, j']; omega
    rw [hIci, Finset.sum_insert (by simp only [Finset.mem_Ici, Fin.le_def, j']; omega),
      ih j' (by dsimp [j']; omega)]; simp only [omegaNext_def, hlt, ↓reduceDIte]; ring

private theorem abs_det_tropFlatten_mul_rpow {m : ℕ} {ωs ξ α : Fin m → ℝ} (hω : ∀ i, 0 < ωs i)
    (hξ : ∀ i, 0 < ξ i) (hα : ∀ k, α k = ωs k - omegaNext ωs k - 1) :
    |(tropFlattenFDeriv ωs ξ).det| * ∏ k : Fin m, (tropFlatten ωs ξ k) ^ (α k) =
      ∏ k : Fin m, (ωs k)⁻¹ := by
  have hypos := tropFlatten_pos ωs hξ
  have hdet : |(tropFlattenFDeriv ωs ξ).det| =
      ∏ k : Fin m, (tropFlatten ωs ξ k * (ωs k)⁻¹ * (ξ k)⁻¹) := by
    rw [det_fderiv_tropFlatten, abs_of_pos (Finset.prod_pos fun k _ ↦
      mul_pos (mul_pos (hypos k) (inv_pos.mpr (hω k))) (inv_pos.mpr (hξ k)))]
  have hexp : ∏ k : Fin m, (tropFlatten ωs ξ k * (tropFlatten ωs ξ k) ^ (α k)) =
      ∏ k : Fin m, (tropFlatten ωs ξ k) ^ (ωs k - omegaNext ωs k) :=
    Finset.prod_congr rfl fun k _ ↦ by
      rw [mul_comm, ← Real.rpow_add_one (hypos k).ne', hα k, sub_add_cancel]
  have hswap :
      ∏ k : Fin m, (tropFlatten ωs ξ k) ^ (ωs k - omegaNext ωs k) = ∏ j : Fin m, ξ j := by
    simp_rw [tropFlatten_apply, ← Real.finsetProd_rpow _ _
      (fun j _ ↦ (Real.rpow_pos_of_pos (hξ j) _).le), ← Real.rpow_mul (hξ _).le]
    rw [Finset.prod_comm' (t' := Finset.univ) (s' := Finset.Ici) (fun _ _ ↦ by simp)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_sum_of_pos (hξ j), ← Finset.mul_sum, sum_Ici_sub_omegaNext,
      inv_mul_cancel₀ (hω j).ne', Real.rpow_one]
  rw [hdet]; simp_rw [Finset.prod_mul_distrib]
  calc (∏ k, tropFlatten ωs ξ k) * (∏ k, (ωs k)⁻¹) * (∏ k, (ξ k)⁻¹) *
        ∏ k, (tropFlatten ωs ξ k) ^ α k
    _ = (∏ k, (ωs k)⁻¹) * ((∏ k, (ξ k)⁻¹) *
          ∏ k, (tropFlatten ωs ξ k * (tropFlatten ωs ξ k) ^ α k)) := by
      simp_rw [Finset.prod_mul_distrib]; ring
    _ = (∏ k, (ωs k)⁻¹) * ∏ k : Fin m, ((ξ k)⁻¹ * ξ k) := by
      rw [hexp, hswap, Finset.prod_mul_distrib]
    _ = ∏ k : Fin m, (ωs k)⁻¹ := by
      rw [Finset.prod_eq_one fun k _ ↦ inv_mul_cancel₀ (hξ k).ne', mul_one]

/-- Flattening Lebesgue integral identity over `tropGaugeSector m`. -/
theorem lintegral_tropGaugeSector_tropFlatten {m : ℕ} {ωs α : Fin m → ℝ} (hω : ∀ i, 0 < ωs i)
    (hα : ∀ k, α k = ωs k - omegaNext ωs k - 1) (g : (Fin m → ℝ) → ℝ≥0∞) :
    ∫⁻ y in tropGaugeSector m, (∏ k : Fin m, ENNReal.ofReal ((y k) ^ (α k))) * g y =
      (∏ k : Fin m, ENNReal.ofReal (ωs k)⁻¹) *
        ∫⁻ ξ in Set.univ.pi (fun _ ↦ Ioo (0 : ℝ) 1), g (tropFlatten ωs ξ) := by
  let s : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Ioo (0 : ℝ) 1
  have hs : MeasurableSet s := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  rw [← image_tropFlatten_eq_tropGaugeSector hω,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
      (fun ξ hξ ↦ (hasFDerivAt_tropFlatten ωs fun i ↦ (hξ i trivial).1).hasFDerivWithinAt)
      (injOn_tropFlatten hω),
    setLIntegral_congr_fun hs fun ξ hξ ↦ by
      have hξp : ∀ i, 0 < ξ i := fun i ↦ (hξ i trivial).1
      rw [← ENNReal.ofReal_prod_of_nonneg fun k _ ↦
          Real.rpow_nonneg (tropFlatten_pos ωs hξp k).le _,
        ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), abs_det_tropFlatten_mul_rpow hω hξp hα,
        ENNReal.ofReal_prod_of_nonneg fun k _ ↦ (inv_pos.mpr (hω k)).le],
    lintegral_const_mul' _ _ (ENNReal.prod_ne_top fun k _ ↦ ENNReal.ofReal_ne_top)]

/-- Flattening Bochner integral identity over `tropGaugeSector m`. -/
theorem integral_tropGaugeSector_tropFlatten {m : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ωs α : Fin m → ℝ} (hω : ∀ i, 0 < ωs i)
    (hα : ∀ k, α k = ωs k - omegaNext ωs k - 1) (g : (Fin m → ℝ) → F) :
    ∫ y in tropGaugeSector m, (∏ k : Fin m, (y k) ^ (α k)) • g y =
      (∏ k : Fin m, (ωs k)⁻¹) •
        ∫ ξ in Set.univ.pi (fun _ ↦ Ioo (0 : ℝ) 1), g (tropFlatten ωs ξ) := by
  let s : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Ioo (0 : ℝ) 1
  have hs : MeasurableSet s := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  rw [← image_tropFlatten_eq_tropGaugeSector hω,
    integral_image_eq_integral_abs_det_fderiv_smul volume hs
      (fun ξ hξ ↦ (hasFDerivAt_tropFlatten ωs fun i ↦ (hξ i trivial).1).hasFDerivWithinAt)
      (injOn_tropFlatten hω),
    setIntegral_congr_fun hs fun ξ hξ ↦ by
      rw [smul_smul, abs_det_tropFlatten_mul_rpow hω (fun i ↦ (hξ i trivial).1) hα],
    integral_smul]

end FlatteningAndJacobian

end Papers.arxiv_2504_09613
