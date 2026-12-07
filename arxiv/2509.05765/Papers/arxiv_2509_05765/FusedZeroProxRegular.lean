module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Pengcheng Wu, Yaohua Hu, Shaohua
   Pan, Xiaoqi Yang, "A Globalized Semismooth Newton Method for Prox-regular Optimization
   Problems", arXiv:2509.05765, https://arxiv.org/abs/2509.05765v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05765.ClusterProperties
public import Papers.arxiv_2509_05765.FusedSeparableProx

import PaperLib.Optimization.VariationalAnalysis.ProxRegularity

/-!
# Fused Zero-Norm Box Regularizer: Prox-Regularity and Cluster Modulus Bounds

Formalizes `Eq. (31)`(ii) (`g(x) = λ ‖x‖₀ + λ₀ ‖B x‖₀ + δ_Ω(x)` for `0 ≤ λ`,
`0 ≤ λ₀`, `B ∈ ℝ^{p × n}`, and box `Ω = [l, u]`), global variational properties, the support
subspace `𝒮(x)`, unconditional `0`-prox-regularity on `Ω`, and `IsClusterProxModulusBounded` from
Yuqia Wu, Pengcheng Wu, Yaohua Hu, Shaohua Pan, and Xiaoqi Yang, *A Globalized Semismooth Newton
Method for Prox-regular Optimization Problems* (`arXiv:2509.05765v1`), under standard Lean axioms.

## Main declarations

- `fusedZeroMatrixBoxReg`, `forwardDiffMatrix`, `fusedZeroBoxReg_eq_fusedZeroMatrixBoxReg`:
  matrix-general fused zero-norm plus box regularizer and Appendix A forward-difference identity.
- `effDom_fusedZeroMatrixBoxReg`, `mem_interior_boxSet_iff`,
  `isProperPotential_fusedZeroMatrixBoxReg`, `lowerSemicontinuous_fusedZeroMatrixBoxReg`,
  `highOrderProxThreshold_fusedZeroMatrixBoxReg`, `isProxRegularAt_fusedZeroMatrixBoxReg`,
  `isProxRegularObjective_fusedZeroMatrixBoxReg`: global regularity and `0`-prox-regularity.
- `effSubspace`, `hasProxModulusLtAt_fusedZeroMatrixBoxReg`,
  `isClusterProxModulusBounded_fusedZeroMatrixBoxReg`: support subspace and unconditional cluster
  prox-regularity modulus bound `r = 0 < L̃`.
-/

public section

namespace Papers.arxiv_2509_05765

open Filter Set VariationalAnalysis
open scoped Topology ENNReal NNReal RealInnerProductSpace

/-! ### Carriers, Global Properties, and Box Interior -/

section CarriersAndGlobal

variable {p n : ℕ}

/-- Matrix-general fused zero-norm plus box regularizer (`Eq. (31)`(ii),
`Final_version.tex:900-901`):
`g(x) = λ ‖x‖₀ + λ₀ ‖B x‖₀ + δ_{[l, u]}(x)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def fusedZeroMatrixBoxReg (lam lam₀ : ℝ) (B : Matrix (Fin p) (Fin n) ℝ)
    (l u x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((lam * (zeroNormCount x : ℝ) +
    lam₀ * (zeroNormCount (B.toEuclideanLin x) : ℝ) : ℝ) : EReal) +
    charIndicator (boxSet l u) x

theorem fusedZeroMatrixBoxReg_def (lam lam₀ : ℝ) (B : Matrix (Fin p) (Fin n) ℝ)
    (l u : EuclideanSpace ℝ (Fin n)) :
    fusedZeroMatrixBoxReg lam lam₀ B l u = fun x ↦
      ((lam * (zeroNormCount x : ℝ) +
        lam₀ * (zeroNormCount (B.toEuclideanLin x) : ℝ) : ℝ) : EReal) +
        charIndicator (boxSet l u) x := by rfl

@[simp, grind =]
theorem fusedZeroMatrixBoxReg_apply (lam lam₀ : ℝ) (B : Matrix (Fin p) (Fin n) ℝ)
    (l u x : EuclideanSpace ℝ (Fin n)) :
    fusedZeroMatrixBoxReg lam lam₀ B l u x =
      ((lam * (zeroNormCount x : ℝ) +
        lam₀ * (zeroNormCount (B.toEuclideanLin x) : ℝ) : ℝ) : EReal) +
        charIndicator (boxSet l u) x := by rfl

/-- First-order forward-difference matrix `B ∈ ℝ^{(n-1) × n}` (`(B x)_i = x_i - x_{i+1}`). -/
def forwardDiffMatrix (n : ℕ) : Matrix (Fin (n - 1)) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if (j : ℕ) = (i : ℕ) then 1 else if (j : ℕ) = (i : ℕ) + 1 then -1 else 0

theorem forwardDiffMatrix_toEuclideanLin_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin (n - 1)) :
    ((forwardDiffMatrix n).toEuclideanLin x) i =
      x ⟨i.1, by omega⟩ - x ⟨i.1 + 1, by omega⟩ := by
  have hi₁ : (i.1 : ℕ) < n := by omega
  have hi₂ : i.1 + 1 < n := by omega
  have heval : ((forwardDiffMatrix n).toEuclideanLin x) i =
      ∑ j : Fin n, forwardDiffMatrix n i j * x j := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  rw [heval]
  let j₁ : Fin n := ⟨i.1, hi₁⟩
  let j₂ : Fin n := ⟨i.1 + 1, hi₂⟩
  have hjne : j₁ ≠ j₂ := fun h ↦ by
    have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega
  have hterm : ∀ j : Fin n, forwardDiffMatrix n i j * x j =
      (if j = j₁ then x j₁ else 0) + (if j = j₂ then -x j₂ else 0) := fun j ↦ by
    simp only [forwardDiffMatrix, Matrix.of_apply]
    by_cases h1 : (j : ℕ) = (i : ℕ)
    · have hj1 : j = j₁ := Fin.ext h1
      subst hj1
      simp [show (j₁ : ℕ) = (i : ℕ) from rfl, hjne]
    · by_cases h2 : (j : ℕ) = (i : ℕ) + 1
      · have hj2 : j = j₂ := Fin.ext h2
        subst hj2
        simp [show (j₂ : ℕ) = (i : ℕ) + 1 from rfl, hjne.symm]
      · have hj1 : j ≠ j₁ := fun h ↦ h1 (congrArg Fin.val h)
        have hj2 : j ≠ j₂ := fun h ↦ h2 (congrArg Fin.val h)
        simp [h1, h2, hj1, hj2]
  simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- The Appendix A regularizer `fusedZeroBoxReg` coincides with `fusedZeroMatrixBoxReg` for the
forward-difference matrix `forwardDiffMatrix n`. -/
theorem fusedZeroBoxReg_eq_fusedZeroMatrixBoxReg (lam lam₀ : ℝ)
    (l u : EuclideanSpace ℝ (Fin n)) :
    fusedZeroBoxReg lam₀ lam l u = fusedZeroMatrixBoxReg lam lam₀ (forwardDiffMatrix n) l u := by
  classical
  ext x
  have hcnt : zeroNormCount ((forwardDiffMatrix n).toEuclideanLin x) = fusedJumpCount x := by
    rw [zeroNormCount_def, fusedJumpCount_def]
    congr 1; ext i
    rw [Finset.mem_filter, Finset.mem_filter, forwardDiffMatrix_toEuclideanLin_apply]
    simp [sub_ne_zero]
  rw [fusedZeroBoxReg_apply, fusedZeroMatrixBoxReg_apply, hcnt, add_comm (lam * _)]

@[simp]
theorem effDom_fusedZeroMatrixBoxReg (lam lam₀ : ℝ) (B : Matrix (Fin p) (Fin n) ℝ)
    (l u : EuclideanSpace ℝ (Fin n)) :
    effDom (fusedZeroMatrixBoxReg lam lam₀ B l u) = boxSet l u := by
  ext x; rw [mem_effDom_iff, fusedZeroMatrixBoxReg_apply]
  by_cases hx : x ∈ boxSet l u
  · rw [charIndicator_of_mem hx, add_zero]
    exact ⟨fun _ ↦ hx, fun _ ↦ EReal.coe_ne_top _⟩
  · rw [charIndicator_of_notMem hx, EReal.coe_add_top]
    exact ⟨fun h ↦ False.elim (h rfl), fun h ↦ False.elim (hx h)⟩

theorem fusedZeroMatrixBoxReg_ne_bot (lam lam₀ : ℝ) (B : Matrix (Fin p) (Fin n) ℝ)
    (l u x : EuclideanSpace ℝ (Fin n)) :
    fusedZeroMatrixBoxReg lam lam₀ B l u x ≠ ⊥ := by
  rw [fusedZeroMatrixBoxReg_apply]
  intro h
  rcases EReal.add_eq_bot_iff.1 h with h1 | h2
  · exact EReal.coe_ne_bot _ h1
  · exact charIndicator_ne_bot _ _ h2

theorem fusedZeroMatrixBoxReg_of_mem {lam lam₀ : ℝ} {B : Matrix (Fin p) (Fin n) ℝ}
    {l u x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ boxSet l u) :
    fusedZeroMatrixBoxReg lam lam₀ B l u x =
      ((lam * (zeroNormCount x : ℝ) +
        lam₀ * (zeroNormCount (B.toEuclideanLin x) : ℝ) : ℝ) : EReal) := by
  rw [fusedZeroMatrixBoxReg_apply, charIndicator_of_mem hx, add_zero]

theorem toReal_fusedZeroMatrixBoxReg_of_mem {lam lam₀ : ℝ} {B : Matrix (Fin p) (Fin n) ℝ}
    {l u x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ boxSet l u) :
    (fusedZeroMatrixBoxReg lam lam₀ B l u x).toReal =
      lam * (zeroNormCount x : ℝ) + lam₀ * (zeroNormCount (B.toEuclideanLin x) : ℝ) := by
  rw [fusedZeroMatrixBoxReg_of_mem hx, EReal.toReal_coe]

theorem fusedZeroMatrixBoxReg_nonneg {lam lam₀ : ℝ} (hlam : 0 ≤ lam) (hlam₀ : 0 ≤ lam₀)
    (B : Matrix (Fin p) (Fin n) ℝ) (l u x : EuclideanSpace ℝ (Fin n)) :
    (0 : EReal) ≤ fusedZeroMatrixBoxReg lam lam₀ B l u x := by
  rw [fusedZeroMatrixBoxReg_apply]
  exact add_nonneg (EReal.coe_nonneg.2 (by positivity)) (charIndicator_nonneg _ _)

theorem isClosed_boxSet (l u : EuclideanSpace ℝ (Fin n)) : IsClosed (boxSet l u) := by
  have heq : boxSet l u = ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹'
      Set.Icc (l i) (u i) := by
    ext x; simp [mem_boxSet_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (EuclideanSpace.proj i).continuous

theorem convex_boxSet (l u : EuclideanSpace ℝ (Fin n)) : Convex ℝ (boxSet l u) := by
  intro x hx y hy a b ha hb hab
  rw [mem_boxSet_iff] at hx hy ⊢
  intro i
  simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    (convex_Icc (l i) (u i)) (hx i) (hy i) ha hb hab

/-- Exact coordinatewise characterization of `interior (boxSet l u)`. -/
theorem mem_interior_boxSet_iff {l u x : EuclideanSpace ℝ (Fin n)} :
    x ∈ interior (boxSet l u) ↔ ∀ i : Fin n, l i < x i ∧ x i < u i := by
  constructor
  · intro hx i
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
    have hnorm1 : ‖(r / 2) • EuclideanSpace.single i (1 : ℝ)‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
      linarith
    have hm : x - (r / 2) • EuclideanSpace.single i (1 : ℝ) ∈ boxSet l u := by
      refine hball (Metric.mem_ball.2 ?_)
      simpa [dist_eq_norm, sub_eq_add_neg] using hnorm1
    have hp : x + (r / 2) • EuclideanSpace.single i (1 : ℝ) ∈ boxSet l u := by
      refine hball (Metric.mem_ball.2 ?_)
      simpa [dist_eq_norm] using hnorm1
    have h1 := (mem_boxSet_iff.1 hm i).1
    have h2 := (mem_boxSet_iff.1 hp i).2
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single,
      PiLp.single_apply, ↓reduceIte, smul_eq_mul, mul_one] at h1 h2
    exact ⟨by linarith, by linarith⟩
  · intro h
    let U : Set (EuclideanSpace ℝ (Fin n)) :=
      ⋂ i : Fin n, (fun w : EuclideanSpace ℝ (Fin n) ↦ w i) ⁻¹' Set.Ioo (l i) (u i)
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
    have hU_sub : U ⊆ boxSet l u := fun w hw ↦ mem_boxSet_iff.2 fun i ↦
      Set.Ioo_subset_Icc_self (Set.mem_iInter.1 hw i)
    exact hU_open.subset_interior_iff.2 hU_sub (Set.mem_iInter.2 fun i ↦ h i)

theorem isProperPotential_fusedZeroMatrixBoxReg (lam lam₀ : ℝ) (B : Matrix (Fin p) (Fin n) ℝ)
    {l u : EuclideanSpace ℝ (Fin n)} (hne : (boxSet l u).Nonempty) :
    IsProperPotential (fusedZeroMatrixBoxReg lam lam₀ B l u) := by
  refine ⟨fusedZeroMatrixBoxReg_ne_bot lam lam₀ B l u, ?_⟩
  obtain ⟨x₀, hx₀⟩ := hne
  exact ⟨x₀, by rw [← mem_effDom_iff, effDom_fusedZeroMatrixBoxReg]; exact hx₀⟩

private lemma lowerSemicontinuous_zeroNormCount :
    LowerSemicontinuous (fun x : EuclideanSpace ℝ (Fin n) ↦ (zeroNormCount x : ℝ)) := by
  let ind : ℝ → ℝ := Set.indicator {t : ℝ | t ≠ 0} fun _ ↦ (1 : ℝ)
  have hind : LowerSemicontinuous ind := isOpen_ne.lowerSemicontinuous_indicator zero_le_one
  have hind_eq : ∀ r : ℝ, ind r = if r = 0 then 0 else 1 := fun r ↦ by
    dsimp only [ind]; rw [Set.indicator_apply]; by_cases hr : r = 0 <;> simp [hr]
  have hsum_set : ∀ s : Finset (Fin n),
      LowerSemicontinuous fun x : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ s, ind (x i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using lowerSemicontinuous_const
    | insert i s hi ih =>
      simpa [Finset.sum_insert hi] using (hind.comp (EuclideanSpace.proj i).continuous).add ih
  have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ (zeroNormCount x : ℝ)) =
      fun x ↦ ∑ i : Fin n, ind (x i) := by
    classical
    funext x
    simp only [zeroNormCount_def, hind_eq, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : x i = 0 <;> simp [hi]
  rw [heq]; exact hsum_set Finset.univ

private lemma lowerSemicontinuous_const_mul {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    {c : ℝ} (hc : 0 ≤ c) (hf : LowerSemicontinuous f) :
    LowerSemicontinuous (fun x ↦ c * f x) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simpa using lowerSemicontinuous_const
  · intro x r hr
    exact (hf x (r / c) ((div_lt_iff₀ hc_pos).2 (by simpa [mul_comm] using hr))).mono
      fun y hy ↦ by
        dsimp only at hy ⊢; rw [gt_iff_lt] at hy ⊢
        exact ((div_lt_iff₀ hc_pos).1 hy).trans_eq (mul_comm _ _)

theorem lowerSemicontinuous_fusedZeroMatrixBoxReg {lam lam₀ : ℝ} (hlam : 0 ≤ lam)
    (hlam₀ : 0 ≤ lam₀) (B : Matrix (Fin p) (Fin n) ℝ) (l u : EuclideanSpace ℝ (Fin n)) :
    LowerSemicontinuous (fusedZeroMatrixBoxReg lam lam₀ B l u) := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    lam * (zeroNormCount x : ℝ) + lam₀ * (zeroNormCount (B.toEuclideanLin x) : ℝ)
  have hφ_lsc : LowerSemicontinuous φ :=
    (lowerSemicontinuous_const_mul hlam lowerSemicontinuous_zeroNormCount).add
      (lowerSemicontinuous_const_mul hlam₀
        (lowerSemicontinuous_zeroNormCount.comp
          (B.toEuclideanLin).toContinuousLinearMap.continuous))
  intro x₀ a ha
  by_cases hx₀ : x₀ ∈ boxSet l u
  · rw [fusedZeroMatrixBoxReg_of_mem hx₀] at ha
    cases a using EReal.rec with
    | bot =>
      exact Filter.Eventually.of_forall fun y ↦
        (EReal.bot_lt_coe 0).trans_le (fusedZeroMatrixBoxReg_nonneg hlam hlam₀ B l u y)
    | top => exact False.elim (not_lt.2 le_top ha)
    | coe r =>
      have hr : r < φ x₀ := EReal.coe_lt_coe_iff.1 ha
      refine (hφ_lsc x₀ r hr).mono fun y hy ↦ ?_
      dsimp only at hy ⊢
      by_cases hy_mem : y ∈ boxSet l u
      · rw [fusedZeroMatrixBoxReg_of_mem hy_mem]; exact EReal.coe_lt_coe_iff.2 hy
      · rw [fusedZeroMatrixBoxReg_apply, charIndicator_of_notMem hy_mem, EReal.coe_add_top]
        exact EReal.coe_lt_top r
  · have hopen : IsOpen (boxSet l u)ᶜ := (isClosed_boxSet l u).isOpen_compl
    have ha_lt_top : a < ⊤ := by
      have hg_top : fusedZeroMatrixBoxReg lam lam₀ B l u x₀ = ⊤ := by
        rw [fusedZeroMatrixBoxReg_apply, charIndicator_of_notMem hx₀, EReal.coe_add_top]
      rwa [hg_top] at ha
    refine Filter.eventually_of_mem (hopen.mem_nhds hx₀) fun y hy ↦ ?_
    dsimp only
    rwa [fusedZeroMatrixBoxReg_apply, charIndicator_of_notMem hy, EReal.coe_add_top]

theorem highOrderProxThreshold_fusedZeroMatrixBoxReg {lam lam₀ : ℝ} (hlam : 0 ≤ lam)
    (hlam₀ : 0 ≤ lam₀) (B : Matrix (Fin p) (Fin n) ℝ) (l u : EuclideanSpace ℝ (Fin n)) :
    highOrderProxThreshold (fusedZeroMatrixBoxReg lam lam₀ B l u) 2 = ⊤ :=
  highOrderProxThreshold_eq_top_of_bddBelow (c := 0) two_pos
    (fusedZeroMatrixBoxReg_nonneg hlam hlam₀ B l u)

end CarriersAndGlobal

/-! ### Support Subspace, `0`-Prox-Regularity, and Cluster Modulus Bound -/

section ProxRegularAndModulus

variable {p n : ℕ}

/-- Linear subspace `𝒮(x) = {z | (0 < λ → supp(z) ⊆ supp(x)) ∧ (0 < λ₀ → supp(Bz) ⊆ supp(Bx))}`
extending Proposition 5.2 (`Final_version.tex:912`) uniformly to `0 ≤ λ`, `0 ≤ λ₀`. -/
def effSubspace (lam lam₀ : ℝ) (B : Matrix (Fin p) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) where
  carrier := {z : EuclideanSpace ℝ (Fin n) |
    (0 < lam → ∀ i : Fin n, x i = 0 → z i = 0) ∧
    (0 < lam₀ → ∀ j : Fin p, (B.toEuclideanLin x) j = 0 → (B.toEuclideanLin z) j = 0)}
  add_mem' {a b} ha hb := by
    refine ⟨fun h i hi ↦ ?_, fun h j hj ↦ ?_⟩
    · simp [PiLp.add_apply, ha.1 h i hi, hb.1 h i hi]
    · simp [map_add, PiLp.add_apply, ha.2 h j hj, hb.2 h j hj]
  zero_mem' := by refine ⟨fun _ _ _ ↦ rfl, fun _ j _ ↦ by simp⟩
  smul_mem' c {a} ha := by
    refine ⟨fun h i hi ↦ ?_, fun h j hj ↦ ?_⟩
    · simp [PiLp.smul_apply, ha.1 h i hi]
    · simp [map_smul, PiLp.smul_apply, ha.2 h j hj]

@[grind =]
theorem mem_effSubspace_iff {lam lam₀ : ℝ} {B : Matrix (Fin p) (Fin n) ℝ}
    {x z : EuclideanSpace ℝ (Fin n)} :
    z ∈ effSubspace lam lam₀ B x ↔
      (0 < lam → ∀ i : Fin n, x i = 0 → z i = 0) ∧
      (0 < lam₀ → ∀ j : Fin p, (B.toEuclideanLin x) j = 0 → (B.toEuclideanLin z) j = 0) := by
  rfl

theorem mem_effSubspace_iff_subset_vecSupport {lam lam₀ : ℝ} (hlam : 0 < lam) (hlam₀ : 0 < lam₀)
    {B : Matrix (Fin p) (Fin n) ℝ} {x z : EuclideanSpace ℝ (Fin n)} :
    z ∈ effSubspace lam lam₀ B x ↔
      vecSupport z ⊆ vecSupport x ∧
        vecSupport (B.toEuclideanLin z) ⊆ vecSupport (B.toEuclideanLin x) := by
  rw [mem_effSubspace_iff]
  simp only [hlam, hlam₀, true_imp_iff, Set.subset_def, mem_vecSupport_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨fun i hi ↦ mt (h1 i) hi, fun j hj ↦ mt (h2 j) hj⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun i ↦ not_imp_not.1 (h1 i), fun j ↦ not_imp_not.1 (h2 j)⟩

theorem zeroNormCount_le_of_support {m : ℕ} {a b : EuclideanSpace ℝ (Fin m)}
    (h : ∀ i : Fin m, b i = 0 → a i = 0) : zeroNormCount a ≤ zeroNormCount b := by
  classical
  rw [zeroNormCount_def, zeroNormCount_def]
  exact Finset.card_le_card fun i hi ↦ by
    rw [Finset.mem_filter] at hi ⊢
    exact ⟨Finset.mem_univ i, fun hb ↦ hi.2 (h i hb)⟩

theorem fusedZeroMatrixBoxReg_le_of_mem_effSubspace {lam lam₀ : ℝ} (hlam : 0 ≤ lam)
    (hlam₀ : 0 ≤ lam₀) {B : Matrix (Fin p) (Fin n) ℝ} {l u x z : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ boxSet l u) (hz : z ∈ boxSet l u) (hsub : z ∈ effSubspace lam lam₀ B x) :
    fusedZeroMatrixBoxReg lam lam₀ B l u z ≤ fusedZeroMatrixBoxReg lam lam₀ B l u x := by
  rw [fusedZeroMatrixBoxReg_of_mem hx, fusedZeroMatrixBoxReg_of_mem hz, EReal.coe_le_coe_iff]
  rw [mem_effSubspace_iff] at hsub
  have h1 : lam * (zeroNormCount z : ℝ) ≤ lam * (zeroNormCount x : ℝ) := by
    rcases eq_or_lt_of_le hlam with rfl | hp
    · simp
    · exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.2 (zeroNormCount_le_of_support (hsub.1 hp))) hp.le
  have h2 : lam₀ * (zeroNormCount (B.toEuclideanLin z) : ℝ) ≤
      lam₀ * (zeroNormCount (B.toEuclideanLin x) : ℝ) := by
    rcases eq_or_lt_of_le hlam₀ with rfl | hp
    · simp
    · exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.2 (zeroNormCount_le_of_support (hsub.2 hp))) hp.le
  exact add_le_add h1 h2

theorem fusedZeroMatrixBoxReg_eq_of_support_iff {lam lam₀ : ℝ} (hlam : 0 ≤ lam)
    (hlam₀ : 0 ≤ lam₀) {B : Matrix (Fin p) (Fin n) ℝ} {l u x z : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ boxSet l u) (hz : z ∈ boxSet l u)
    (h1 : 0 < lam → ∀ i : Fin n, z i = 0 ↔ x i = 0)
    (h2 : 0 < lam₀ → ∀ j : Fin p, (B.toEuclideanLin z) j = 0 ↔ (B.toEuclideanLin x) j = 0) :
    fusedZeroMatrixBoxReg lam lam₀ B l u z = fusedZeroMatrixBoxReg lam lam₀ B l u x :=
  le_antisymm
    (fusedZeroMatrixBoxReg_le_of_mem_effSubspace hlam hlam₀ hx hz
      (mem_effSubspace_iff.2 ⟨fun h i hi ↦ (h1 h i).2 hi, fun h j hj ↦ (h2 h j).2 hj⟩))
    (fusedZeroMatrixBoxReg_le_of_mem_effSubspace hlam hlam₀ hz hx
      (mem_effSubspace_iff.2 ⟨fun h i hi ↦ (h1 h i).1 hi, fun h j hj ↦ (h2 h j).1 hj⟩))

private lemma eventually_ray_coord_zero_iff (a b : ℝ) (h0 : a = 0 → b = 0) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), a + t * (b - a) = 0 ↔ a = 0 := by
  by_cases ha : a = 0
  · rw [ha, h0 ha]; simp
  · have hcont : ContinuousAt (fun t : ℝ ↦ a + t * (b - a)) 0 := by fun_prop
    filter_upwards [(hcont.eventually_ne (by simpa using ha)).filter_mono nhdsWithin_le_nhds]
      with t ht
    simp [ha, ht]

private lemma innerFrechetSubdiff_fusedZeroMatrixBoxReg_inner_le_zero {lam lam₀ : ℝ}
    (hlam : 0 ≤ lam) (hlam₀ : 0 ≤ lam₀) {B : Matrix (Fin p) (Fin n) ℝ}
    {l u z v z' : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ boxSet l u) (hv : v ∈ innerFrechetSubdiff (fusedZeroMatrixBoxReg lam lam₀ B l u) z)
    (hz' : z' ∈ boxSet l u) (hsub : z' ∈ effSubspace lam lam₀ B z) : ⟪v, z' - z⟫ ≤ 0 := by
  have hg_top : fusedZeroMatrixBoxReg lam lam₀ B l u z ≠ ⊤ := by
    rw [← mem_effDom_iff, effDom_fusedZeroMatrixBoxReg]; exact hz
  have hg_bot : fusedZeroMatrixBoxReg lam lam₀ B l u z ≠ ⊥ :=
    fusedZeroMatrixBoxReg_ne_bot lam lam₀ B l u z
  have hsub' := mem_effSubspace_iff.1 hsub
  let y : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ z + t • (z' - z)
  have hy_support_x : 0 < lam → ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ∀ i : Fin n, y t i = 0 ↔ z i = 0 := fun hp ↦ Filter.eventually_all.2 fun i ↦ by
    simpa only [y, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] using
      eventually_ray_coord_zero_iff (z i) (z' i) (hsub'.1 hp i)
  have hy_support_B : 0 < lam₀ → ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      ∀ j : Fin p, (B.toEuclideanLin (y t)) j = 0 ↔ (B.toEuclideanLin z) j = 0 :=
    fun hp ↦ Filter.eventually_all.2 fun j ↦ by
      have heq : ∀ t : ℝ, (B.toEuclideanLin (y t)) j =
          (B.toEuclideanLin z) j + t * ((B.toEuclideanLin z') j - (B.toEuclideanLin z) j) :=
        fun t ↦ by
          simp [y, map_add, map_sub, map_smul, PiLp.add_apply, PiLp.sub_apply,
            PiLp.smul_apply, smul_eq_mul]
      simp_rw [heq]
      exact eventually_ray_coord_zero_iff _ _ (hsub'.2 hp j)
  have hev_g : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      fusedZeroMatrixBoxReg lam lam₀ B l u (y t) = fusedZeroMatrixBoxReg lam lam₀ B l u z := by
    have h1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        0 < lam → ∀ i : Fin n, y t i = 0 ↔ z i = 0 := by
      by_cases hp : 0 < lam
      · exact (hy_support_x hp).mono fun t ht _ ↦ ht
      · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (hp h)
    have h2 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        0 < lam₀ → ∀ j : Fin p, (B.toEuclideanLin (y t)) j = 0 ↔ (B.toEuclideanLin z) j = 0 := by
      by_cases hp : 0 < lam₀
      · exact (hy_support_B hp).mono fun t ht _ ↦ ht
      · exact Filter.Eventually.of_forall fun _ h ↦ False.elim (hp h)
    filter_upwards [Ioo_mem_nhdsGT one_pos, h1, h2] with t ht ht1 ht2
    have hyt_mem : y t ∈ boxSet l u := by
      have hconv : y t = (1 - t) • z + t • z' := by dsimp [y]; module
      rw [hconv]
      exact convex_boxSet l u hz hz' (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    exact fusedZeroMatrixBoxReg_eq_of_support_iff hlam hlam₀ hz hyt_mem ht1 ht2
  have hbound : ∀ ε > (0 : ℝ), ⟪v, z' - z⟫ ≤ ε * ‖z' - z‖ := fun ε hε ↦ by
    obtain ⟨_, _, hfre⟩ := mem_innerFrechetSubdiff_iff_exists_pos.1 hv
    obtain ⟨δ, hδ, hstep⟩ := hfre ε hε
    have hsm : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t ∧ ‖y t - z‖ < δ := by
      filter_upwards [Ioo_mem_nhdsGT (div_pos hδ (by positivity : 0 < ‖z' - z‖ + 1))] with t ht
      refine ⟨ht.1, ?_⟩
      rw [show y t - z = t • (z' - z) by simp [y], norm_smul, Real.norm_of_nonneg ht.1.le]
      calc t * ‖z' - z‖ ≤ t * (‖z' - z‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht.1.le
        _ < (δ / (‖z' - z‖ + 1)) * (‖z' - z‖ + 1) := mul_lt_mul_of_pos_right ht.2 (by positivity)
        _ = δ := div_mul_cancel₀ _ (by positivity)
    obtain ⟨t, hgt, ⟨ht0, htn⟩⟩ := (hev_g.and hsm).exists
    have hle := hstep (y t) htn
    rw [hgt, show y t - z = t • (z' - z) by simp [y], real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht0.le] at hle
    conv_rhs at hle => rw [← EReal.coe_toReal hg_top hg_bot]
    rw [EReal.coe_le_coe_iff] at hle
    have ht_ineq : t * ⟪v, z' - z⟫ ≤ t * (ε * ‖z' - z‖) := by linarith
    exact le_of_mul_le_mul_left ht_ineq ht0
  by_contra hpos; push Not at hpos
  have hbad := hbound (⟪v, z' - z⟫ / (2 * (‖z' - z‖ + 1))) (div_pos hpos (by positivity))
  have hlt : (⟪v, z' - z⟫ / (2 * (‖z' - z‖ + 1))) * ‖z' - z‖ < ⟪v, z' - z⟫ := by
    have h1 : ‖z' - z‖ / (2 * (‖z' - z‖ + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; linarith [norm_nonneg (z' - z)]
    nlinarith [show (⟪v, z' - z⟫ / (2 * (‖z' - z‖ + 1))) * ‖z' - z‖ =
      ⟪v, z' - z⟫ * (‖z' - z‖ / (2 * (‖z' - z‖ + 1))) by ring]
  linarith

theorem zero_modulus_quad_minorant_fusedZeroMatrixBoxReg {lam lam₀ : ℝ} (hlam : 0 ≤ lam)
    (hlam₀ : 0 ≤ lam₀) (B : Matrix (Fin p) (Fin n) ℝ)
    (l u xBar vBar : EuclideanSpace ℝ (Fin n)) (hxBar : xBar ∈ boxSet l u) :
    ∃ ε > (0 : ℝ),
      ∀ z ∈ Metric.closedBall xBar ε, ∀ z' ∈ Metric.closedBall xBar ε,
        fusedZeroMatrixBoxReg lam lam₀ B l u z ≤
          (((fusedZeroMatrixBoxReg lam lam₀ B l u xBar).toReal + ε : ℝ) : EReal) →
          ∀ v ∈ innerLimitingSubdiff (fusedZeroMatrixBoxReg lam lam₀ B l u) z ∩
            Metric.closedBall vBar ε,
            (((fusedZeroMatrixBoxReg lam lam₀ B l u z).toReal + ⟪v, z' - z⟫ : ℝ) : EReal) ≤
              fusedZeroMatrixBoxReg lam lam₀ B l u z' := by
  classical
  let S₁ : Finset ℝ :=
    insert 1 ((Finset.univ.filter fun i : Fin n ↦ xBar i ≠ 0).image fun i ↦ |xBar i|)
  have hS₁ : S₁.Nonempty := Finset.insert_nonempty _ _
  let d₁ : ℝ := S₁.min' hS₁
  have hd₁ : 0 < d₁ := (Finset.lt_min'_iff S₁ hS₁).2 fun r hr ↦ by
    rcases Finset.mem_insert.1 hr with rfl | hr'
    · exact zero_lt_one
    · rcases Finset.mem_image.1 hr' with ⟨i, hi, rfl⟩
      exact abs_pos.2 (Finset.mem_filter.1 hi).2
  have hd₁_le : ∀ i : Fin n, xBar i ≠ 0 → d₁ ≤ |xBar i| := fun i hi ↦
    Finset.min'_le S₁ _ (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩))
  let S₂ : Finset ℝ := insert 1 ((Finset.univ.filter fun j : Fin p ↦
    (B.toEuclideanLin xBar) j ≠ 0).image fun j ↦ |(B.toEuclideanLin xBar) j|)
  have hS₂ : S₂.Nonempty := Finset.insert_nonempty _ _
  let d₂ : ℝ := S₂.min' hS₂
  have hd₂ : 0 < d₂ := (Finset.lt_min'_iff S₂ hS₂).2 fun r hr ↦ by
    rcases Finset.mem_insert.1 hr with rfl | hr'
    · exact zero_lt_one
    · rcases Finset.mem_image.1 hr' with ⟨j, hj, rfl⟩
      exact abs_pos.2 (Finset.mem_filter.1 hj).2
  have hd₂_le : ∀ j : Fin p, (B.toEuclideanLin xBar) j ≠ 0 →
      d₂ ≤ |(B.toEuclideanLin xBar) j| := fun j hj ↦
    Finset.min'_le S₂ _ (Finset.mem_insert_of_mem
      (Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, rfl⟩))
  let nB : ℝ := ‖(B.toEuclideanLin).toContinuousLinearMap‖ + 1
  have hnB : 0 < nB := by dsimp [nB]; positivity
  let m₁ : ℝ := if 0 < lam then lam else 1
  let m₂ : ℝ := if 0 < lam₀ then lam₀ else 1
  let m : ℝ := min m₁ m₂
  have hm₁ : 0 < m₁ := by dsimp [m₁]; split_ifs with h <;> [exact h; exact zero_lt_one]
  have hm₂ : 0 < m₂ := by dsimp [m₂]; split_ifs with h <;> [exact h; exact zero_lt_one]
  have hm : 0 < m := lt_min hm₁ hm₂
  let ε : ℝ := min (min (d₁ / 4) (d₂ / (4 * nB))) (min (m / 4) (min 1 (m / (2 * (‖vBar‖ + 1)))))
  have hε : 0 < ε := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (lt_min zero_lt_one (by positivity)))
  have hε_d₁ : ε ≤ d₁ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_d₂ : ε ≤ d₂ / (4 * nB) := (min_le_left _ _).trans (min_le_right _ _)
  have hε_m4 : ε ≤ m / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_1 : ε ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_mv : ε ≤ m / (2 * (‖vBar‖ + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h2ε_d₁ : 2 * ε < d₁ := by linarith
  have h2ε_d₂ : 2 * ε * ‖(B.toEuclideanLin).toContinuousLinearMap‖ < d₂ := by
    have h1 : 2 * ε ≤ d₂ / (2 * nB) := calc
      2 * ε ≤ 2 * (d₂ / (4 * nB)) := by linarith
      _ = d₂ / (2 * nB) := by ring
    have h2 : ‖(B.toEuclideanLin).toContinuousLinearMap‖ < nB := by dsimp [nB]; linarith
    calc 2 * ε * ‖(B.toEuclideanLin).toContinuousLinearMap‖
        ≤ (d₂ / (2 * nB)) * nB := mul_le_mul h1 h2.le (norm_nonneg _) (by positivity)
      _ = d₂ / 2 := by field_simp [hnB.ne']
      _ < d₂ := half_lt_self hd₂
  have hsupp_near : ∀ w : EuclideanSpace ℝ (Fin n), ‖w - xBar‖ < 2 * ε →
      (∀ i : Fin n, xBar i ≠ 0 → w i ≠ 0) ∧
        (∀ j : Fin p, (B.toEuclideanLin xBar) j ≠ 0 → (B.toEuclideanLin w) j ≠ 0) :=
    fun w hw ↦ ⟨fun i hi h0 ↦ by
      have hc : |w i - xBar i| ≤ ‖w - xBar‖ := by
        simpa [PiLp.sub_apply] using PiLp.norm_apply_le (w - xBar) i
      rw [h0, zero_sub, abs_neg] at hc; linarith [hd₁_le i hi],
      fun j hj h0 ↦ by
        have hc : |(B.toEuclideanLin w) j - (B.toEuclideanLin xBar) j| ≤
            ‖(B.toEuclideanLin).toContinuousLinearMap (w - xBar)‖ := by
          simpa [map_sub, PiLp.sub_apply] using
            PiLp.norm_apply_le ((B.toEuclideanLin).toContinuousLinearMap (w - xBar)) j
        rw [h0, zero_sub, abs_neg] at hc
        have hnb := hc.trans ((B.toEuclideanLin).toContinuousLinearMap.le_opNorm (w - xBar))
        have hmul := mul_le_mul_of_nonneg_left hw.le
          (norm_nonneg (B.toEuclideanLin).toContinuousLinearMap)
        linarith [hd₂_le j hj]⟩
  have hstab : ∀ w ∈ boxSet l u, ‖w - xBar‖ < 2 * ε →
      (fusedZeroMatrixBoxReg lam lam₀ B l u w).toReal <
        (fusedZeroMatrixBoxReg lam lam₀ B l u xBar).toReal + m →
      (0 < lam → ∀ i : Fin n, w i = 0 ↔ xBar i = 0) ∧
      (0 < lam₀ → ∀ j : Fin p, (B.toEuclideanLin w) j = 0 ↔ (B.toEuclideanLin xBar) j = 0) ∧
      effSubspace lam lam₀ B w = effSubspace lam lam₀ B xBar ∧
      (fusedZeroMatrixBoxReg lam lam₀ B l u w).toReal =
        (fusedZeroMatrixBoxReg lam lam₀ B l u xBar).toReal := by
    intro w hw hwn hwg
    obtain ⟨hwx, hwB⟩ := hsupp_near w hwn
    have hx_le_w : zeroNormCount xBar ≤ zeroNormCount w :=
      zeroNormCount_le_of_support fun i hw0 ↦ not_not.1 fun hx0 ↦ hwx i hx0 hw0
    have hBx_le_Bw : zeroNormCount (B.toEuclideanLin xBar) ≤
        zeroNormCount (B.toEuclideanLin w) :=
      zeroNormCount_le_of_support fun j hw0 ↦ not_not.1 fun hx0 ↦ hwB j hx0 hw0
    rw [toReal_fusedZeroMatrixBoxReg_of_mem hw, toReal_fusedZeroMatrixBoxReg_of_mem hxBar] at hwg
    have h1 : 0 < lam → ∀ i : Fin n, w i = 0 ↔ xBar i = 0 := fun hp ↦ by
      have hm_le : m ≤ lam := (min_le_left _ _).trans (by simp [m₁, hp])
      have hcard_le : zeroNormCount w ≤ zeroNormCount xBar := by
        by_contra hlt; push Not at hlt
        have h1' : (zeroNormCount xBar : ℝ) + 1 ≤ zeroNormCount w := by exact_mod_cast hlt
        have h2' : lam * (zeroNormCount xBar : ℝ) + lam ≤ lam * (zeroNormCount w : ℝ) := by
          nlinarith
        have h3' : lam₀ * (zeroNormCount (B.toEuclideanLin xBar) : ℝ) ≤
            lam₀ * (zeroNormCount (B.toEuclideanLin w) : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.2 hBx_le_Bw) hlam₀
        linarith
      have hsub_fin : Finset.univ.filter (fun i : Fin n ↦ xBar i ≠ 0) ⊆
          Finset.univ.filter (fun i : Fin n ↦ w i ≠ 0) := fun i hi ↦ by
        rw [Finset.mem_filter] at hi ⊢; exact ⟨Finset.mem_univ _, hwx i hi.2⟩
      rw [zeroNormCount_def, zeroNormCount_def] at hcard_le
      have heq_fin := Finset.eq_of_subset_of_card_le hsub_fin hcard_le
      intro i
      have hmem := iff_of_eq (congrArg (fun S : Finset (Fin n) ↦ i ∈ S) heq_fin)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      simpa only [ne_eq, not_not] using (not_iff_not.2 hmem).symm
    have h2 : 0 < lam₀ → ∀ j : Fin p,
        (B.toEuclideanLin w) j = 0 ↔ (B.toEuclideanLin xBar) j = 0 := fun hp ↦ by
      have hm_le : m ≤ lam₀ := (min_le_right _ _).trans (by simp [m₂, hp])
      have hcard_le : zeroNormCount (B.toEuclideanLin w) ≤
          zeroNormCount (B.toEuclideanLin xBar) := by
        by_contra hlt; push Not at hlt
        have h1' : (zeroNormCount (B.toEuclideanLin xBar) : ℝ) + 1 ≤
            zeroNormCount (B.toEuclideanLin w) := by exact_mod_cast hlt
        have h2' : lam₀ * (zeroNormCount (B.toEuclideanLin xBar) : ℝ) + lam₀ ≤
            lam₀ * (zeroNormCount (B.toEuclideanLin w) : ℝ) := by nlinarith
        have h3' : lam * (zeroNormCount xBar : ℝ) ≤ lam * (zeroNormCount w : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.2 hx_le_w) hlam
        linarith
      have hsub_fin : Finset.univ.filter (fun j : Fin p ↦ (B.toEuclideanLin xBar) j ≠ 0) ⊆
          Finset.univ.filter (fun j : Fin p ↦ (B.toEuclideanLin w) j ≠ 0) := fun j hj ↦ by
        rw [Finset.mem_filter] at hj ⊢; exact ⟨Finset.mem_univ _, hwB j hj.2⟩
      rw [zeroNormCount_def, zeroNormCount_def] at hcard_le
      have heq_fin := Finset.eq_of_subset_of_card_le hsub_fin hcard_le
      intro j
      have hmem := iff_of_eq (congrArg (fun S : Finset (Fin p) ↦ j ∈ S) heq_fin)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      simpa only [ne_eq, not_not] using (not_iff_not.2 hmem).symm
    have heff : effSubspace lam lam₀ B w = effSubspace lam lam₀ B xBar := by
      ext y; rw [mem_effSubspace_iff, mem_effSubspace_iff]
      exact ⟨fun ⟨a, b⟩ ↦ ⟨fun hp i hi ↦ a hp i ((h1 hp i).2 hi),
          fun hp j hj ↦ b hp j ((h2 hp j).2 hj)⟩,
        fun ⟨a, b⟩ ↦ ⟨fun hp i hi ↦ a hp i ((h1 hp i).1 hi),
          fun hp j hj ↦ b hp j ((h2 hp j).1 hj)⟩⟩
    have hg_eq : (fusedZeroMatrixBoxReg lam lam₀ B l u w).toReal =
        (fusedZeroMatrixBoxReg lam lam₀ B l u xBar).toReal :=
      congrArg EReal.toReal (fusedZeroMatrixBoxReg_eq_of_support_iff hlam hlam₀ hxBar hw h1 h2)
    exact ⟨h1, h2, heff, hg_eq⟩
  refine ⟨ε, hε, fun z hz z' hz' hgz v hv ↦ ?_⟩
  by_cases hz'_mem : z' ∈ boxSet l u
  swap
  · have htop : fusedZeroMatrixBoxReg lam lam₀ B l u z' = ⊤ := by
      rw [fusedZeroMatrixBoxReg_apply, charIndicator_of_notMem hz'_mem, EReal.coe_add_top]
    rw [htop]; exact le_top
  have hz_bot : fusedZeroMatrixBoxReg lam lam₀ B l u z ≠ ⊥ :=
    ne_bot_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.1 hv.1)
  have hz_top : fusedZeroMatrixBoxReg lam lam₀ B l u z ≠ ⊤ :=
    ne_top_of_mem_limitingSubdiff (mem_innerLimitingSubdiff_iff.1 hv.1)
  have hz_mem : z ∈ boxSet l u := by
    rwa [← effDom_fusedZeroMatrixBoxReg lam lam₀ B l u, mem_effDom_iff]
  have hzn : ‖z - xBar‖ < 2 * ε := by
    have h := Metric.mem_closedBall.1 hz; rw [dist_eq_norm] at h; linarith
  have hzg : (fusedZeroMatrixBoxReg lam lam₀ B l u z).toReal <
      (fusedZeroMatrixBoxReg lam lam₀ B l u xBar).toReal + m := by
    rw [← EReal.coe_toReal hz_top hz_bot, EReal.coe_le_coe_iff] at hgz
    linarith
  obtain ⟨hz1, hz2, hzeff, hzg_eq⟩ := hstab z hz_mem hzn hzg
  by_cases hz'eff : z' ∈ effSubspace lam lam₀ B z
  · obtain ⟨_, _, uSeq, dSeq, hd_mem, hu_lim, hgu_lim, hd_lim⟩ :=
      mem_innerLimitingSubdiff_iff_exists_seq.1 hv.1
    have hu_near : ∀ᶠ k in atTop, uSeq k ∈ Metric.ball xBar (2 * ε) :=
      hu_lim.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.2 (by rwa [dist_eq_norm])))
    have hgu_lt : ∀ᶠ k in atTop, (fusedZeroMatrixBoxReg lam lam₀ B l u (uSeq k)).toReal <
        (fusedZeroMatrixBoxReg lam lam₀ B l u xBar).toReal + m := by
      rw [hzg_eq] at hgu_lim
      exact hgu_lim.eventually (Iio_mem_nhds (by linarith))
    have hinner_le : ∀ᶠ k in atTop, ⟪dSeq k, z' - uSeq k⟫ ≤ 0 := by
      filter_upwards [hu_near, hgu_lt] with k huk hguk
      have huk_top : fusedZeroMatrixBoxReg lam lam₀ B l u (uSeq k) ≠ ⊤ :=
        ne_top_of_mem_limitingSubdiff
          (innerFrechetSubdiff_subset_innerLimitingSubdiff _ _ (hd_mem k))
      have huk_mem : uSeq k ∈ boxSet l u := by
        rwa [← effDom_fusedZeroMatrixBoxReg lam lam₀ B l u, mem_effDom_iff]
      have huk_norm : ‖uSeq k - xBar‖ < 2 * ε := by simpa [Metric.mem_ball, dist_eq_norm] using huk
      obtain ⟨_, _, hukeff, _⟩ := hstab (uSeq k) huk_mem huk_norm hguk
      have hz'k : z' ∈ effSubspace lam lam₀ B (uSeq k) := by rwa [hukeff, ← hzeff]
      exact innerFrechetSubdiff_fusedZeroMatrixBoxReg_inner_le_zero hlam hlam₀ huk_mem
        (hd_mem k) hz'_mem hz'k
    have hinner_v : ⟪v, z' - z⟫ ≤ 0 :=
      le_of_tendsto (hd_lim.inner (tendsto_const_nhds.sub hu_lim)) hinner_le
    have hz'n : ‖z' - xBar‖ < 2 * ε := by
      have h := Metric.mem_closedBall.1 hz'; rw [dist_eq_norm] at h; linarith
    obtain ⟨hz'x, hz'B⟩ := hsupp_near z' hz'n
    have hz'1 : 0 < lam → ∀ i : Fin n, z' i = 0 ↔ z i = 0 := fun hp i ↦
      ⟨fun h0 ↦ by by_contra hne; exact hz'x i (mt (hz1 hp i).2 hne) h0,
        (mem_effSubspace_iff.1 hz'eff).1 hp i⟩
    have hz'2 : 0 < lam₀ → ∀ j : Fin p,
        (B.toEuclideanLin z') j = 0 ↔ (B.toEuclideanLin z) j = 0 := fun hp j ↦
      ⟨fun h0 ↦ by by_contra hne; exact hz'B j (mt (hz2 hp j).2 hne) h0,
        (mem_effSubspace_iff.1 hz'eff).2 hp j⟩
    have hgz'_eq :
        fusedZeroMatrixBoxReg lam lam₀ B l u z' = fusedZeroMatrixBoxReg lam lam₀ B l u z :=
      fusedZeroMatrixBoxReg_eq_of_support_iff hlam hlam₀ hz_mem hz'_mem hz'1 hz'2
    rw [hgz'_eq]
    conv_rhs => rw [← EReal.coe_toReal hz_top hz_bot]
    rw [EReal.coe_le_coe_iff]
    linarith
  · have hz'n : ‖z' - xBar‖ < 2 * ε := by
      have h := Metric.mem_closedBall.1 hz'; rw [dist_eq_norm] at h; linarith
    obtain ⟨hz'x, hz'B⟩ := hsupp_near z' hz'n
    have hle_x : 0 < lam → zeroNormCount z ≤ zeroNormCount z' := fun hp ↦
      zeroNormCount_le_of_support fun i h0 ↦
        by by_contra hne; exact hz'x i (mt (hz1 hp i).2 hne) h0
    have hle_B : 0 < lam₀ →
        zeroNormCount (B.toEuclideanLin z) ≤ zeroNormCount (B.toEuclideanLin z') := fun hp ↦
      zeroNormCount_le_of_support fun j h0 ↦
        by by_contra hne; exact hz'B j (mt (hz2 hp j).2 hne) h0
    have hstrict_x : ∀ i₀ : Fin n, 0 < lam → z i₀ = 0 → z' i₀ ≠ 0 →
        (fusedZeroMatrixBoxReg lam lam₀ B l u z).toReal + m ≤
          (fusedZeroMatrixBoxReg lam lam₀ B l u z').toReal := fun i₀ hp hzi₀ hz'i₀ ↦ by
      let Sz := Finset.univ.filter fun i : Fin n ↦ z i ≠ 0
      let Sz' := Finset.univ.filter fun i : Fin n ↦ z' i ≠ 0
      have hss : Sz ⊂ Sz' := Finset.ssubset_iff_subset_ne.2
        ⟨fun i hi ↦ by
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_univ _, hz'x i (mt (hz1 hp i).2 hi.2)⟩,
        fun heq ↦ hz'i₀ (by
          have hi₀ : i₀ ∉ Sz := by simp [Sz, hzi₀]
          have hi₀' : i₀ ∈ Sz' := Finset.mem_filter.2 ⟨Finset.mem_univ _, hz'i₀⟩
          exact absurd (heq ▸ hi₀') hi₀)⟩
      have hcard : zeroNormCount z + 1 ≤ zeroNormCount z' := by
        rw [zeroNormCount_def, zeroNormCount_def]; exact Finset.card_lt_card hss
      have hm_le : m ≤ lam := (min_le_left _ _).trans (by simp [m₁, hp])
      have h1 : lam * (zeroNormCount z : ℝ) + lam ≤ lam * (zeroNormCount z' : ℝ) := by
        have hcr : (zeroNormCount z : ℝ) + 1 ≤ zeroNormCount z' := by exact_mod_cast hcard
        nlinarith
      have h2 : lam₀ * (zeroNormCount (B.toEuclideanLin z) : ℝ) ≤
          lam₀ * (zeroNormCount (B.toEuclideanLin z') : ℝ) := by
        rcases eq_or_lt_of_le hlam₀ with rfl | hp₀
        · simp
        · exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hle_B hp₀)) hp₀.le
      rw [toReal_fusedZeroMatrixBoxReg_of_mem hz_mem, toReal_fusedZeroMatrixBoxReg_of_mem hz'_mem]
      linarith
    have hstrict_B : ∀ j₀ : Fin p, 0 < lam₀ → (B.toEuclideanLin z) j₀ = 0 →
        (B.toEuclideanLin z') j₀ ≠ 0 →
        (fusedZeroMatrixBoxReg lam lam₀ B l u z).toReal + m ≤
          (fusedZeroMatrixBoxReg lam lam₀ B l u z').toReal := fun j₀ hp hzj₀ hz'j₀ ↦ by
      let Sz := Finset.univ.filter fun j : Fin p ↦ (B.toEuclideanLin z) j ≠ 0
      let Sz' := Finset.univ.filter fun j : Fin p ↦ (B.toEuclideanLin z') j ≠ 0
      have hss : Sz ⊂ Sz' := Finset.ssubset_iff_subset_ne.2
        ⟨fun j hj ↦ by
          rw [Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ _, hz'B j (mt (hz2 hp j).2 hj.2)⟩,
        fun heq ↦ hz'j₀ (by
          have hj₀ : j₀ ∉ Sz := by
            dsimp only [Sz]
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not]
            exact hzj₀
          have hj₀' : j₀ ∈ Sz' := Finset.mem_filter.2 ⟨Finset.mem_univ _, hz'j₀⟩
          exact absurd (heq ▸ hj₀') hj₀)⟩
      have hcard : zeroNormCount (B.toEuclideanLin z) + 1 ≤
          zeroNormCount (B.toEuclideanLin z') := by
        rw [zeroNormCount_def, zeroNormCount_def]; exact Finset.card_lt_card hss
      have hm_le : m ≤ lam₀ := (min_le_right _ _).trans (by simp [m₂, hp])
      have h2 : lam₀ * (zeroNormCount (B.toEuclideanLin z) : ℝ) + lam₀ ≤
          lam₀ * (zeroNormCount (B.toEuclideanLin z') : ℝ) := by
        have hcr : (zeroNormCount (B.toEuclideanLin z) : ℝ) + 1 ≤
            zeroNormCount (B.toEuclideanLin z') := by exact_mod_cast hcard
        nlinarith
      have h1 : lam * (zeroNormCount z : ℝ) ≤ lam * (zeroNormCount z' : ℝ) := by
        rcases eq_or_lt_of_le hlam with rfl | hp₁
        · simp
        · exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 (hle_x hp₁)) hp₁.le
      rw [toReal_fusedZeroMatrixBoxReg_of_mem hz_mem, toReal_fusedZeroMatrixBoxReg_of_mem hz'_mem]
      linarith
    have hgz'_jump : (fusedZeroMatrixBoxReg lam lam₀ B l u z).toReal + m ≤
        (fusedZeroMatrixBoxReg lam lam₀ B l u z').toReal := by
      rw [mem_effSubspace_iff, not_and_or] at hz'eff; push Not at hz'eff
      rcases hz'eff with ⟨hp, i₀, hzi₀, hz'i₀⟩ | ⟨hp, j₀, hzj₀, hz'j₀⟩
      · exact hstrict_x i₀ hp hzi₀ hz'i₀
      · exact hstrict_B j₀ hp hzj₀ hz'j₀
    have hv_norm : ‖v‖ ≤ ‖vBar‖ + 1 := by
      have hv_d : ‖v - vBar‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv.2
      have hv_t : ‖v‖ ≤ ‖vBar‖ + ‖v - vBar‖ := by
        simpa [add_sub_cancel] using norm_add_le vBar (v - vBar)
      linarith
    have hdz_norm : ‖z' - z‖ ≤ 2 * ε := by
      have hz_d : ‖z - xBar‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hz'_d : ‖z' - xBar‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz'
      rw [show z' - z = (z' - xBar) - (z - xBar) by abel]
      linarith [norm_sub_le (z' - xBar) (z - xBar)]
    have h2ε_m : (‖vBar‖ + 1) * (2 * ε) ≤ m := by
      calc (‖vBar‖ + 1) * (2 * ε) ≤ (‖vBar‖ + 1) * (2 * (m / (2 * (‖vBar‖ + 1)))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = m := by field_simp [show ‖vBar‖ + 1 ≠ 0 by positivity]
    have hinner_bd : ⟪v, z' - z⟫ ≤ m :=
      (real_inner_le_norm v (z' - z)).trans
        ((mul_le_mul hv_norm hdz_norm (norm_nonneg _) (by positivity)).trans h2ε_m)
    have hz'_bot : fusedZeroMatrixBoxReg lam lam₀ B l u z' ≠ ⊥ :=
      fusedZeroMatrixBoxReg_ne_bot lam lam₀ B l u z'
    have hz'_top : fusedZeroMatrixBoxReg lam lam₀ B l u z' ≠ ⊤ := by
      rw [← mem_effDom_iff, effDom_fusedZeroMatrixBoxReg]; exact hz'_mem
    rw [← EReal.coe_toReal hz'_top hz'_bot, EReal.coe_le_coe_iff]
    linarith

/-- Unconditional `0`-prox-regularity of `fusedZeroMatrixBoxReg` on `boxSet l u`. -/
theorem isProxRegularAt_fusedZeroMatrixBoxReg {lam lam₀ : ℝ} (hlam : 0 ≤ lam) (hlam₀ : 0 ≤ lam₀)
    (B : Matrix (Fin p) (Fin n) ℝ) {l u xBar : EuclideanSpace ℝ (Fin n)}
    (hxBar : xBar ∈ boxSet l u) :
    IsProxRegularAt (fusedZeroMatrixBoxReg lam lam₀ B l u) xBar := by
  have hbot : fusedZeroMatrixBoxReg lam lam₀ B l u xBar ≠ ⊥ :=
    fusedZeroMatrixBoxReg_ne_bot lam lam₀ B l u xBar
  have htop : fusedZeroMatrixBoxReg lam lam₀ B l u xBar ≠ ⊤ := by
    rw [← mem_effDom_iff, effDom_fusedZeroMatrixBoxReg]; exact hxBar
  have hlsc :=
    (lowerSemicontinuous_fusedZeroMatrixBoxReg hlam hlam₀ B l u).isLocallyLowerSemicontinuousAt
      hbot htop
  refine ⟨hlsc, fun vBar hvBar ↦ ?_⟩
  obtain ⟨ε, hε, hmin⟩ :=
    zero_modulus_quad_minorant_fusedZeroMatrixBoxReg hlam hlam₀ B l u xBar vBar hxBar
  refine ⟨hlsc, hvBar, ε, hε, 0, le_rfl, fun z hz z' hz' hgz v hv ↦ ?_⟩
  simpa using hmin z hz z' hz' hgz v hv

/-- Unconditional verification of Assumption 2 (`IsProxRegularObjective`) for
`g(x) = λ ‖x‖₀ + λ₀ ‖B x‖₀ + δ_{[l, u]}(x)`. -/
theorem isProxRegularObjective_fusedZeroMatrixBoxReg {lam lam₀ : ℝ} (hlam : 0 ≤ lam)
    (hlam₀ : 0 ≤ lam₀) (B : Matrix (Fin p) (Fin n) ℝ) (l u : EuclideanSpace ℝ (Fin n)) (L : ℝ) :
    IsProxRegularObjective (fusedZeroMatrixBoxReg lam lam₀ B l u) L := by
  rw [isProxRegularObjective_iff]
  refine ⟨fun x hx ↦ isProxRegularAt_fusedZeroMatrixBoxReg hlam hlam₀ B ?_, ?_⟩
  · rwa [← effDom_fusedZeroMatrixBoxReg lam lam₀ B l u]
  · rw [highOrderProxThreshold_fusedZeroMatrixBoxReg hlam hlam₀ B l u]; exact le_top

/-- Unconditional verification of `HasProxModulusLtAt` (`r = 0 < lTilde`) for
`fusedZeroMatrixBoxReg` at any feasible point `xStar ∈ dom g`. -/
theorem hasProxModulusLtAt_fusedZeroMatrixBoxReg (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {lam lam₀ lTilde : ℝ} (hlam : 0 ≤ lam) (hlam₀ : 0 ≤ lam₀) (hlTilde : 0 < lTilde)
    (B : Matrix (Fin p) (Fin n) ℝ) {l u xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ boxSet l u) :
    HasProxModulusLtAt f (fusedZeroMatrixBoxReg lam lam₀ B l u) lTilde xStar := by
  obtain ⟨ε, hε, hmin⟩ := zero_modulus_quad_minorant_fusedZeroMatrixBoxReg
    hlam hlam₀ B l u xStar (-gradient f xStar) hxStar
  rw [hasProxModulusLtAt_iff]
  refine ⟨ε, hε, 0, hlTilde, fun z hz z' hz' hgz v hv ↦ ?_⟩
  simpa using hmin z hz z' hz' hgz v hv

/-- Unconditional verification of `IsClusterProxModulusBounded` for `g = fusedZeroMatrixBoxReg`
along any bounded `PGSSN` run. -/
theorem isClusterProxModulusBounded_fusedZeroMatrixBoxReg
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {lam lam₀ β α γBar L lTilde τ ϱ ςLow ςHigh σLow σHigh L₂ : ℝ}
    {B : Matrix (Fin p) (Fin n) ℝ} {l u : EuclideanSpace ℝ (Fin n)}
    {x y d : ℕ → EuclideanSpace ℝ (Fin n)} {γ γTilde σ ς : ℕ → ℝ}
    {H : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} {m lSeq : ℕ → ℕ}
    (hlam : 0 ≤ lam) (hlam₀ : 0 ≤ lam₀)
    (hreg : IsCompositeRegular O f (fusedZeroMatrixBoxReg lam lam₀ B l u) L L₂)
    (hrun : IsPGSSNRun O f (fusedZeroMatrixBoxReg lam lam₀ B l u) β α γBar L lTilde τ ϱ ςLow
      ςHigh σLow σHigh x y d γ γTilde σ ς H m lSeq)
    (hbdd : Bornology.IsBounded (Set.range x)) :
    IsClusterProxModulusBounded f (fusedZeroMatrixBoxReg lam lam₀ B l u) lTilde x := by
  rw [isClusterProxModulusBounded_iff]
  intro xStar hxStar
  have hxStar_dom := seqClusterSet_subset_effDom hreg
    (isProxRegularObjective_fusedZeroMatrixBoxReg hlam hlam₀ B l u L) hrun hbdd hxStar
  rw [effDom_fusedZeroMatrixBoxReg] at hxStar_dom
  have hL : 0 < L := (isCompositeRegular_iff.1 hreg).2.2.2.1
  rcases isPGSSNConstants_iff.1 (isPGSSNRun_iff.1 hrun).1 with ⟨_, _, hα, _, hlTilde, _⟩
  exact hasProxModulusLtAt_fusedZeroMatrixBoxReg f hlam hlam₀ (by linarith) B hxStar_dom

end ProxRegularAndModulus

end Papers.arxiv_2509_05765
