module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaia Marangon, Antonio Ponno, Lorenzo
   Zanelli, "From Klein-Gordon-Wave to Schrödinger-Wave: a Normal Form Approach",
   arXiv:2504.20576 (v2), https://arxiv.org/abs/2504.20576, DOI:
   https://doi.org/10.1088/1751-8121/ae31c4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20576.FlowAveraging

/-!
# First-Order Normal Form Correction `Z_1` and Generating Hamiltonian `G_1`

This module formalizes the first-order Birkhoff normal-form computation for the rescaled
Klein--Gordon--Wave (KGW) Hamiltonian `H_ε = H_0 + ε H_1` on `BirkhoffPhaseSpace E` under standard
Lean axioms (`arXiv:2504.20576v2`, Marangon, Ponno, and Zanelli):

1. **General homological averaging lemma**: when `flowAvg` commutes with `L_k` on `G` and
   `⟨G⟩ = 0` (in particular on finite sums of nonzero-degree phase-homogeneous functionals),
   `⟨L_{H_0} G⟩ = 0`, so `-L_{H_0} G + F = Z` with `{Z, h} = 0` implies `Z = ⟨F⟩`.
2. **First-order normal-form correction `Z_1 = ⟨H_1⟩`**: phase-homogeneous decomposition of `H_1`
   into degrees `0`, `-2`, and `+2`, explicit integral formula `kgwZ1_eq_explicit`, variational
   gradient `varGradAt_kgwZ1`, reality `isRealSymplecticGrad_varGradAt_kgwZ1`, and `{Z_1, h} = 0`.
3. **First-order generating Hamiltonian `G_1`**: deviation formula `flowDev_kgwH1_eq`, monomial
   `L_k` lowering rules, the four-step `L_h^{-1}`/`L_k` operator chain terminating at degree `1`,
   infinite Neumann-series sum `hasSum_neumann_kgwG1`, homological equation
   `firstOrder_homological_eq`, variational gradient `varGradAt_kgwG1`, and reality of `G_1`.

## Main declarations

- `Papers.«arxiv-2504.20576».flowAvg_lieDeriv_kgwH0_eq_zero`,
  `Papers.«arxiv-2504.20576».homological_eq_imp_eq_flowAvg`,
  `Papers.«arxiv-2504.20576».flowAvg_lieDeriv_kgwK_sum`
- `Papers.«arxiv-2504.20576».kgwZ1`, `Papers.«arxiv-2504.20576».kgwZ1Explicit`,
  `Papers.«arxiv-2504.20576».kgwH1_decomp`, `Papers.«arxiv-2504.20576».kgwZ1_eq_explicit`,
  `Papers.«arxiv-2504.20576».varGradAt_kgwZ1`,
  `Papers.«arxiv-2504.20576».fieldPoissonBracket_kgwZ1_kgwH`
- `Papers.«arxiv-2504.20576».flowDev_kgwH1_eq`,
  `Papers.«arxiv-2504.20576».fieldPoissonBracket_integral_mul_phi_pow_kgwK`,
  `Papers.«arxiv-2504.20576».fieldPoissonBracket_integral_phi_pow_kgwK`
- `Papers.«arxiv-2504.20576».lieDerivHInv_flowDev_kgwH1_eq`,
  `Papers.«arxiv-2504.20576».lieDeriv_kgwK_lieDerivHInv_flowDev_kgwH1_eq`,
  `Papers.«arxiv-2504.20576».lieDerivHInv_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwH1_eq`,
  `Papers.«arxiv-2504.20576».lieDeriv_kgwK_iterate_two_kgwH1_eq_zero`
- `Papers.«arxiv-2504.20576».kgwG1`, `Papers.«arxiv-2504.20576».kgwG1_eq_explicit`,
  `Papers.«arxiv-2504.20576».hasSum_neumann_kgwG1`,
  `Papers.«arxiv-2504.20576».firstOrder_homological_eq`,
  `Papers.«arxiv-2504.20576».varGradAt_kgwG1`,
  `Papers.«arxiv-2504.20576».isRealSymplecticGrad_varGradAt_kgwG1`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.20576v2`):
- Section 3, Theorem 1 (`\label{thm:normalForm}`, `\eqref{eq:Zdef_mainRes}`,
  `\eqref{eq:G1def_mainRes}`, lines 444--474): definitions and explicit formulas for `Z_1`, `G_1`.
- Section 4 & Subsection 4.1 (`\label{sec:normalFormComputation}`, `\eqref{eq:KGW_firstOrdHomol}`,
  `\eqref{eq:Z1def_fistOrder}`, lines 653--729): homological averaging and derivation of `Z_1`.
- Subsection 4.2 (`\eqref{eq:operatorSeries}`, lines 731--816): deviation `\delta H_1`, monomial
  `L_k` lowering identity, four-step operator chain, and explicit formula for `G_1`.

-/

public section

noncomputable section

namespace Papers.arxiv_2504_20576

open MeasureTheory Filter
open scoped SchwartzMap LineDeriv Laplacian Topology

/-! ### 1. General Homological Averaging Lemma -/

section HomologicalAveraging

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Averaging `L_{H_0} G = L_h G + L_k G` along the `2π`-periodic flow `flowH` eliminates `L_h G`
by periodicity, leaving `⟨L_{H_0} G⟩ = ⟨L_k G⟩`. -/
theorem flowAvg_lieDeriv_kgwH0_eq_flowAvg_lieDeriv_kgwK {G : BirkhoffPhaseSpace E → ℂ}
    (hG : HasVarGrad G) (hHG : HasVarGrad (lieDeriv kgwH G))
    (hKG : HasVarGrad (lieDeriv kgwK G)) :
    flowAvg (lieDeriv kgwH0 G) = flowAvg (lieDeriv kgwK G) := by
  have hsum : lieDeriv kgwH0 G = lieDeriv kgwH G + lieDeriv kgwK G := funext (lieDeriv_kgwH0 G)
  ext w; rw [hsum, flowAvg_add hHG hKG w, flowAvg_lieDeriv_kgwH_of_hasVarGrad hG hHG w, zero_add]

/-- When `flowAvg` commutes with `lieDeriv kgwK` on `G`, `⟨L_{H_0} G⟩ = L_k ⟨G⟩`. -/
theorem flowAvg_lieDeriv_kgwH0_eq_lieDeriv_kgwK_flowAvg {G : BirkhoffPhaseSpace E → ℂ}
    (hG : HasVarGrad G) (hHG : HasVarGrad (lieDeriv kgwH G))
    (hKG : HasVarGrad (lieDeriv kgwK G))
    (hcomm : flowAvg (lieDeriv kgwK G) = lieDeriv kgwK (flowAvg G)) :
    flowAvg (lieDeriv kgwH0 G) = lieDeriv kgwK (flowAvg G) := by
  rw [flowAvg_lieDeriv_kgwH0_eq_flowAvg_lieDeriv_kgwK hG hHG hKG, hcomm]

/-- If `flowAvg` commutes with `lieDeriv kgwK` on `G` and `⟨G⟩ = 0`, then `⟨L_{H_0} G⟩ = 0`. -/
theorem flowAvg_lieDeriv_kgwH0_eq_zero {G : BirkhoffPhaseSpace E → ℂ}
    (hG : HasVarGrad G) (hHG : HasVarGrad (lieDeriv kgwH G))
    (hKG : HasVarGrad (lieDeriv kgwK G))
    (hcomm : flowAvg (lieDeriv kgwK G) = lieDeriv kgwK (flowAvg G)) (havg : flowAvg G = 0) :
    flowAvg (lieDeriv kgwH0 G) = 0 := by
  rw [flowAvg_lieDeriv_kgwH0_eq_lieDeriv_kgwK_flowAvg hG hHG hKG hcomm, havg]
  ext w; exact lieDeriv_const_right kgwK 0 w

/-- General homological averaging principle: if `-L_{H_0} G + F = Z` where `⟨G⟩ = 0`, `flowAvg`
commutes with `L_k` on `G`, and `{Z, h} = 0`, then `Z = ⟨F⟩`. -/
theorem homological_eq_imp_eq_flowAvg {G F Z : BirkhoffPhaseSpace E → ℂ}
    (hG : HasVarGrad G) (hHG : HasVarGrad (lieDeriv kgwH G))
    (hKG : HasVarGrad (lieDeriv kgwK G))
    (hcomm : flowAvg (lieDeriv kgwK G) = lieDeriv kgwK (flowAvg G))
    (havg : flowAvg G = 0) (hF : HasVarGrad F) (hZ : HasVarGrad Z)
    (hZh : fieldPoissonBracket Z kgwH = 0) (hhom : -lieDeriv kgwH0 G + F = Z) :
    Z = flowAvg F := by
  have hLH0_grad : HasVarGrad (lieDeriv kgwH0 G) :=
    (hHG.add hKG).congr fun w ↦ (lieDeriv_kgwH0 G w).symm
  have hZ_avg : flowAvg Z = Z :=
    flowAvg_eq_self_of_lieDeriv_kgwH_eq_zero hZ (by rw [lieDeriv_def]; exact hZh)
  have hzero := flowAvg_lieDeriv_kgwH0_eq_zero hG hHG hKG hcomm havg
  have hneg : -lieDeriv kgwH0 G = (-1 : ℂ) • lieDeriv kgwH0 G := by ext u; simp
  ext w
  rw [← congrFun hZ_avg w, ← hhom, flowAvg_add hLH0_grad.neg hF w, hneg, flowAvg_smul,
    congrFun hzero w, Pi.zero_apply, mul_zero, zero_add]

/-- Commutation `⟨L_k G⟩ = L_k ⟨G⟩` for any differentiable phase-homogeneous functional `G`. -/
theorem flowAvg_lieDeriv_kgwK_of_isPhaseHomogeneous {m : ℤ} {G : BirkhoffPhaseSpace E → ℂ}
    (hm : IsPhaseHomogeneous m G) (hG : HasVarGrad G) :
    flowAvg (lieDeriv kgwK G) = lieDeriv kgwK (flowAvg G) := by
  by_cases hm0 : m = 0
  · subst hm0; rw [hm.flowAvg_eq_self, (hm.lieDeriv_kgwK hG).flowAvg_eq_self]
  · rw [hm.flowAvg_eq_zero hm0, (hm.lieDeriv_kgwK hG).flowAvg_eq_zero hm0]
    ext w; exact (lieDeriv_const_right kgwK 0 w).symm

/-- Commutation `⟨L_k (∑ᵢ Gᵢ)⟩ = L_k ⟨∑ᵢ Gᵢ⟩` on finite sums of phase-homogeneous functionals. -/
theorem flowAvg_lieDeriv_kgwK_sum {ι : Type*} (s : Finset ι) {m : ι → ℤ}
    {G : ι → BirkhoffPhaseSpace E → ℂ} (hm : ∀ i ∈ s, IsPhaseHomogeneous (m i) (G i))
    (hG : ∀ i ∈ s, HasVarGrad (G i)) (hKG : ∀ i ∈ s, HasVarGrad (lieDeriv kgwK (G i))) :
    flowAvg (lieDeriv kgwK (∑ i ∈ s, G i)) = lieDeriv kgwK (flowAvg (∑ i ∈ s, G i)) := by
  have hK_eq : lieDeriv kgwK (∑ i ∈ s, G i) = ∑ i ∈ s, lieDeriv kgwK (G i) := by
    ext w; rw [lieDeriv_sum_right kgwK s hG w, Finset.sum_apply]
  have havg_eq : flowAvg (∑ i ∈ s, G i) = ∑ i ∈ s, flowAvg (G i) := by
    ext w; rw [flowAvg_sum s hG w, Finset.sum_apply]
  have havg_grad : ∀ i ∈ s, HasVarGrad (flowAvg (G i)) := fun i hi ↦ by
    by_cases h0 : m i = 0
    · have hmi : IsPhaseHomogeneous 0 (G i) := h0 ▸ hm i hi
      rw [hmi.flowAvg_eq_self]; exact hG i hi
    · rw [(hm i hi).flowAvg_eq_zero h0]; exact HasVarGrad.zero
  ext w; rw [hK_eq, havg_eq, flowAvg_sum s hKG w, lieDeriv_sum_right kgwK s havg_grad w]
  exact Finset.sum_congr rfl fun i hi ↦
    congrArg (· w) (flowAvg_lieDeriv_kgwK_of_isPhaseHomogeneous (hm i hi) (hG i hi))

/-- Vanishing of `⟨L_{H_0} (∑ᵢ Gᵢ)⟩` on finite sums of nonzero-degree phase-homogeneous terms. -/
theorem flowAvg_lieDeriv_kgwH0_sum_eq_zero {ι : Type*} (s : Finset ι) {m : ι → ℤ}
    {G : ι → BirkhoffPhaseSpace E → ℂ} (hm : ∀ i ∈ s, IsPhaseHomogeneous (m i) (G i))
    (hm0 : ∀ i ∈ s, m i ≠ 0) (hG : ∀ i ∈ s, HasVarGrad (G i))
    (hKG : ∀ i ∈ s, HasVarGrad (lieDeriv kgwK (G i))) :
    flowAvg (lieDeriv kgwH0 (∑ i ∈ s, G i)) = 0 := by
  have hHG_i : ∀ i ∈ s, HasVarGrad (lieDeriv kgwH (G i)) := fun i hi ↦ by
    rw [(hm i hi).lieDeriv_kgwH_eq (hG i hi)]; exact (hG i hi).smul _
  have hHG : HasVarGrad (lieDeriv kgwH (∑ i ∈ s, G i)) :=
    (HasVarGrad.sum s hHG_i).congr fun w ↦ by
      rw [Finset.sum_apply, ← lieDeriv_sum_right kgwH s hG w]
  have hKG_sum : HasVarGrad (lieDeriv kgwK (∑ i ∈ s, G i)) :=
    (HasVarGrad.sum s hKG).congr fun w ↦ by
      rw [Finset.sum_apply, ← lieDeriv_sum_right kgwK s hG w]
  have havg : flowAvg (∑ i ∈ s, G i) = 0 := by
    ext w; rw [flowAvg_sum s hG w, Pi.zero_apply]
    exact Finset.sum_eq_zero fun i hi ↦ congrFun ((hm i hi).flowAvg_eq_zero (hm0 i hi)) w
  exact flowAvg_lieDeriv_kgwH0_eq_zero (HasVarGrad.sum s hG) hHG hKG_sum
    (flowAvg_lieDeriv_kgwK_sum s hm hG hKG) havg

end HomologicalAveraging

/-! ### 2. Phase-Homogeneous Building Blocks and First-Order Correction `Z_1` -/

section PolynomialPhiHelper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def schwartzMulPow (f g : 𝓢(E, ℂ)) : ℕ → 𝓢(E, ℂ)
  | 0 => f
  | k + 1 => schwartzMul (schwartzMulPow f g k) g

private lemma schwartzMulPow_apply (f g : 𝓢(E, ℂ)) (n : ℕ) (x : E) :
    schwartzMulPow f g n x = f x * g x ^ n := by
  induction n with
  | zero => simp [schwartzMulPow]
  | succ k ih => simp [schwartzMulPow, ih, pow_succ, mul_assoc]

private def HasPhiFDerivAt0 {m : ℕ} (Φ : (Fin m → ℝ) → 𝓢(E, ℂ))
    (f₀ : 𝓢(E, ℂ)) (df : Fin m → 𝓢(E, ℂ)) : Prop :=
  Φ 0 = f₀ ∧ ∃ (r : ℕ) (c : Fin r → (Fin m → ℝ) → ℂ)
    (dc : Fin r → (Fin m → ℝ) →L[ℝ] ℂ) (g : Fin r → 𝓢(E, ℂ)),
    (∀ a, HasFDerivAt (c a) (dc a) 0) ∧ (∀ p, Φ p = ∑ a, c a p • g a) ∧
    (∀ j x, ∑ a, dc a (Pi.single j 1) * g a x = df j x)

private lemma hasPhiFDerivAt0_const {m : ℕ} (f : 𝓢(E, ℂ)) :
    HasPhiFDerivAt0 (fun _ : Fin m → ℝ ↦ f) f (fun _ ↦ 0) :=
  ⟨rfl, 1, fun _ _ ↦ 1, fun _ ↦ 0, fun _ ↦ f,
    fun _ ↦ hasFDerivAt_const 1 0, fun _ ↦ by simp, fun _ _ ↦ by simp⟩

private lemma hasPhiFDerivAt0_birkhoffPhi {m : ℕ} (w : BirkhoffPhaseSpace E)
    (δw : Fin m → BirkhoffPhaseSpace E) :
    HasPhiFDerivAt0 (fun p : Fin m → ℝ ↦ birkhoffPhiLM (w + ∑ i, p i • δw i))
      (ofRealSchwartz w.2.1) (fun j ↦ ofRealSchwartz (δw j).2.1) := by
  refine ⟨by simp, m + 1, Fin.cases (fun _ ↦ 1) (fun i p ↦ (p i : ℂ)),
    Fin.cases 0 (fun i ↦ Complex.ofRealCLM.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i)),
    Fin.cases (ofRealSchwartz w.2.1) (fun i ↦ ofRealSchwartz (δw i).2.1), ?_, ?_, ?_⟩
  · intro a; refine Fin.cases (hasFDerivAt_const 1 (0 : Fin m → ℝ)) (fun i ↦ ?_) a
    exact Complex.ofRealCLM.hasFDerivAt.comp (0 : Fin m → ℝ)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) i).hasFDerivAt
  · intro p; dsimp only; rw [Fin.sum_univ_succ, map_add, map_sum]
    simp only [Fin.cases_zero, one_smul, Fin.cases_succ, map_smul, birkhoffPhiLM_apply]; rfl
  · intro j x; rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero, zero_apply, zero_mul, zero_add, Fin.cases_succ,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, Complex.ofRealCLM_apply,
      Pi.single_apply, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma HasPhiFDerivAt0.mul {m : ℕ} {Φ Ψ : (Fin m → ℝ) → 𝓢(E, ℂ)}
    {a₀ b₀ : 𝓢(E, ℂ)} {da db : Fin m → 𝓢(E, ℂ)}
    (hΦ : HasPhiFDerivAt0 Φ a₀ da) (hΨ : HasPhiFDerivAt0 Ψ b₀ db) :
    HasPhiFDerivAt0 (fun p ↦ schwartzMul (Φ p) (Ψ p))
      (schwartzMul a₀ b₀) (fun j ↦ schwartzMul a₀ (db j) + schwartzMul (da j) b₀) := by
  rcases hΦ with ⟨hΦ0, r₁, c₁, dc₁, g₁, hc₁, hΦeq, hda⟩
  rcases hΨ with ⟨hΨ0, r₂, c₂, dc₂, g₂, hc₂, hΨeq, hdb⟩
  let eqv := finProdFinEquiv (m := r₁) (n := r₂)
  refine ⟨by simp [hΦ0, hΨ0], r₁ * r₂, fun k p ↦ c₁ (eqv.symm k).1 p * c₂ (eqv.symm k).2 p,
    fun k ↦ c₁ (eqv.symm k).1 0 • dc₂ (eqv.symm k).2 + c₂ (eqv.symm k).2 0 • dc₁ (eqv.symm k).1,
    fun k ↦ schwartzMul (g₁ (eqv.symm k).1) (g₂ (eqv.symm k).2),
    fun k ↦ (hc₁ _).fun_mul (hc₂ _), ?_, ?_⟩
  · intro p; ext x; rw [← eqv.sum_comp]
    simp only [schwartzMul_apply, hΦeq p, hΨeq p, sum_apply, smul_apply, smul_eq_mul,
      eqv.symm_apply_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_; ring
  · intro j x
    have ha0 : ∑ a, c₁ a 0 * g₁ a x = a₀ x := by
      have h := congrArg (· x) (hΦeq 0); simpa [hΦ0, sum_apply, smul_apply] using h.symm
    have hb0 : ∑ b, c₂ b 0 * g₂ b x = b₀ x := by
      have h := congrArg (· x) (hΨeq 0); simpa [hΨ0, sum_apply, smul_apply] using h.symm
    rw [← eqv.sum_comp]
    simp only [eqv.symm_apply_apply, Fintype.sum_prod_type, add_apply, smul_apply, smul_eq_mul,
      schwartzMul_apply]
    have hsplit : (∑ a, ∑ b, (c₁ a 0 * dc₂ b (Pi.single j 1) + c₂ b 0 * dc₁ a (Pi.single j 1)) *
        (g₁ a x * g₂ b x)) = (∑ a, c₁ a 0 * g₁ a x) * (∑ b, dc₂ b (Pi.single j 1) * g₂ b x) +
        (∑ a, dc₁ a (Pi.single j 1) * g₁ a x) * (∑ b, c₂ b 0 * g₂ b x) := by
      simp_rw [Finset.sum_mul]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ ?_; ring
    rw [hsplit, ha0, hb0, hda j x, hdb j x]

private lemma HasPhiFDerivAt0.mulPow_birkhoffPhi {m : ℕ} {Ψ : (Fin m → ℝ) → 𝓢(E, ℂ)}
    {a₀ : 𝓢(E, ℂ)} {da : Fin m → 𝓢(E, ℂ)} (hΨ : HasPhiFDerivAt0 Ψ a₀ da) (k : ℕ)
    (w : BirkhoffPhaseSpace E) (δw : Fin m → BirkhoffPhaseSpace E) :
    HasPhiFDerivAt0
      (fun p : Fin m → ℝ ↦ schwartzMulPow (Ψ p) (birkhoffPhiLM (w + ∑ i, p i • δw i)) k)
      (schwartzMulPow a₀ (ofRealSchwartz w.2.1) k)
      (fun j ↦ schwartzMulPow (da j) (ofRealSchwartz w.2.1) k +
        (k : ℂ) • schwartzMul (schwartzMulPow a₀ (ofRealSchwartz w.2.1) (k - 1))
          (ofRealSchwartz (δw j).2.1)) := by
  induction k with
  | zero =>
    rcases hΨ with ⟨h0, r, c, dc, g, hc, heq, hdf⟩
    exact ⟨h0, r, c, dc, g, hc, heq, fun j x ↦ (hdf j x).trans (by simp [schwartzMulPow])⟩
  | succ l ih =>
    rcases ih.mul (hasPhiFDerivAt0_birkhoffPhi w δw) with ⟨h0, r, c, dc, g, hc, heq, hdf⟩
    refine ⟨h0, r, c, dc, g, hc, heq, fun j x ↦ (hdf j x).trans ?_⟩
    cases l with
    | zero => simp [schwartzMulPow, add_comm]
    | succ q =>
      simp only [Nat.add_sub_cancel, add_apply, smul_apply, schwartzMul_apply,
        schwartzMulPow_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]; ring

section FirstOrderMain

variable [FiniteDimensional ℝ E]

/-- Bilinear expansion of `∇(f + f*) · ∇(f + f*)` into `2 ∇f · ∇f* + (∇f)² + (∇f*)²`. -/
theorem gradDot_add_conjSchwartz_self (f : 𝓢(E, ℂ)) :
    gradDot (f + conjSchwartz f) (f + conjSchwartz f) =
      (2 : ℂ) • gradDot f (conjSchwartz f) + gradDot f f +
        gradDot (conjSchwartz f) (conjSchwartz f) := by
  rw [gradDot_add_left, gradDot_add_right, gradDot_add_right, gradDot_comm (conjSchwartz f) f]
  ext x; simp; ring

variable [MeasurableSpace E] [BorelSpace E]

private lemma exp_neg_I_sq (s : ℝ) :
    Complex.exp (-Complex.I * (s : ℂ)) * Complex.exp (-Complex.I * (s : ℂ)) =
      Complex.exp (Complex.I * ((-2 : ℤ) : ℂ) * (s : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma exp_pos_I_sq (s : ℝ) :
    Complex.exp (Complex.I * (s : ℂ)) * Complex.exp (Complex.I * (s : ℂ)) =
      Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (s : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma exp_neg_I_mul_pos_I (s : ℝ) :
    Complex.exp (-Complex.I * (s : ℂ)) * Complex.exp (Complex.I * (s : ℂ)) = 1 := by
  rw [← Complex.exp_add]; simp

private lemma inv_I_mul_neg_two : (Complex.I * ((-2 : ℤ) : ℂ))⁻¹ = Complex.I / 2 := by
  apply inv_eq_of_mul_eq_one_right; push_cast
  calc Complex.I * (-2 : ℂ) * (Complex.I / 2) = -Complex.I ^ 2 := by ring
    _ = 1 := by rw [Complex.I_sq]; ring

private lemma inv_I_mul_pos_two : (Complex.I * ((2 : ℤ) : ℂ))⁻¹ = -(Complex.I / 2) := by
  apply inv_eq_of_mul_eq_one_right; push_cast
  calc Complex.I * (2 : ℂ) * -(Complex.I / 2) = -Complex.I ^ 2 := by ring
    _ = 1 := by rw [Complex.I_sq]; ring

private lemma integral_ofReal_mul_sq_add_star_sq (φ : 𝓢(E, ℝ)) (ψ : 𝓢(E, ℂ)) :
    (∫ x, (φ x : ℂ) * (ψ x ^ 2 + star (ψ x) ^ 2)) =
      (∫ x, (φ x : ℂ) * (ψ x * ψ x)) + ∫ x, (φ x : ℂ) * (star (ψ x) * star (ψ x)) := by
  have h := integral_add (μ := volume)
    (schwartzMul (ofRealSchwartz φ) (schwartzMul ψ ψ)).integrable
    (schwartzMul (ofRealSchwartz φ) (schwartzMul (conjSchwartz ψ) (conjSchwartz ψ))).integrable
  simpa [schwartzMul_apply, ofRealSchwartz_apply, conjSchwartz_apply, sq, mul_add] using h

private lemma integral_ofReal_mul_sq_sub_star_sq (φ : 𝓢(E, ℝ)) (ψ : 𝓢(E, ℂ)) :
    (∫ x, (φ x : ℂ) * (ψ x ^ 2 - star (ψ x) ^ 2)) =
      (∫ x, (φ x : ℂ) * (ψ x * ψ x)) - ∫ x, (φ x : ℂ) * (star (ψ x) * star (ψ x)) := by
  have h := integral_sub (μ := volume)
    (schwartzMul (ofRealSchwartz φ) (schwartzMul ψ ψ)).integrable
    (schwartzMul (ofRealSchwartz φ) (schwartzMul (conjSchwartz ψ) (conjSchwartz ψ))).integrable
  simpa [schwartzMul_apply, ofRealSchwartz_apply, conjSchwartz_apply, sq, mul_sub] using h

private def intGradPhiSq (w : BirkhoffPhaseSpace E) : ℂ :=
  ∫ x, gradDot (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.1) x
private def intGradPsiAbsSq (w : BirkhoffPhaseSpace E) : ℂ :=
  ∫ x, gradDot w.1 (conjSchwartz w.1) x
private def intGradPsiSq (w : BirkhoffPhaseSpace E) : ℂ := ∫ x, gradDot w.1 w.1 x
private def intGradPsiConjSq (w : BirkhoffPhaseSpace E) : ℂ :=
  ∫ x, gradDot (conjSchwartz w.1) (conjSchwartz w.1) x
private def intPhiPsiAbsSq (w : BirkhoffPhaseSpace E) : ℂ :=
  ∫ x, (w.2.1 x : ℂ) * (w.1 x * star (w.1 x))
private def intPhiPsiSq (w : BirkhoffPhaseSpace E) : ℂ := ∫ x, (w.2.1 x : ℂ) * (w.1 x * w.1 x)
private def intPhiPsiConjSq (w : BirkhoffPhaseSpace E) : ℂ :=
  ∫ x, (w.2.1 x : ℂ) * (star (w.1 x) * star (w.1 x))
private def intPPhiPsiSq (w : BirkhoffPhaseSpace E) : ℂ := ∫ x, (w.2.2 x : ℂ) * (w.1 x * w.1 x)
private def intPPhiPsiConjSq (w : BirkhoffPhaseSpace E) : ℂ :=
  ∫ x, (w.2.2 x : ℂ) * (star (w.1 x) * star (w.1 x))

private lemma isPhaseHomogeneous_intGradPhiSq :
    IsPhaseHomogeneous 0 (intGradPhiSq (E := E)) := by
  rw [isPhaseHomogeneous_def]; intro _ _; simp [intGradPhiSq]

private lemma isPhaseHomogeneous_intGradPsiAbsSq :
    IsPhaseHomogeneous 0 (intGradPsiAbsSq (E := E)) := by
  rw [isPhaseHomogeneous_def]; intro s w
  rw [intGradPsiAbsSq, intGradPsiAbsSq, conjSchwartz_flowH_fst, flowH_fst,
    gradDot_smul_left, gradDot_smul_right, ← mul_smul, exp_neg_I_mul_pos_I, one_smul]
  simp

private lemma isPhaseHomogeneous_intGradPsiSq :
    IsPhaseHomogeneous (-2) (intGradPsiSq (E := E)) := by
  rw [isPhaseHomogeneous_def]; intro s w
  simp only [intGradPsiSq, flowH_fst, gradDot_smul_left, gradDot_smul_right, smul_apply,
    smul_eq_mul, ← mul_assoc, exp_neg_I_sq, integral_const_mul]

private lemma isPhaseHomogeneous_intGradPsiConjSq :
    IsPhaseHomogeneous 2 (intGradPsiConjSq (E := E)) := by
  rw [isPhaseHomogeneous_def]; intro s w
  simp only [intGradPsiConjSq, conjSchwartz_flowH_fst, gradDot_smul_left, gradDot_smul_right,
    smul_apply, smul_eq_mul, ← mul_assoc, exp_pos_I_sq, integral_const_mul]

private lemma isPhaseHomogeneous_intPhiPsiAbsSq :
    IsPhaseHomogeneous 0 (intPhiPsiAbsSq (E := E)) := by
  rw [isPhaseHomogeneous_def]; intro s w
  simp only [intPhiPsiAbsSq, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
    flowH_snd_fst]
  congr 1; ext x
  have hconj := congrArg (· x) (conjSchwartz_flowH_fst s w)
  simp only [conjSchwartz_apply, smul_apply, smul_eq_mul] at hconj
  rw [hconj, flowH_fst, smul_apply, smul_eq_mul]
  calc
    (w.2.1 x : ℂ) * (Complex.exp (-Complex.I * (s : ℂ)) * w.1 x *
        (Complex.exp (Complex.I * (s : ℂ)) * star (w.1 x)))
      = (Complex.exp (-Complex.I * (s : ℂ)) * Complex.exp (Complex.I * (s : ℂ))) *
          ((w.2.1 x : ℂ) * (w.1 x * star (w.1 x))) := by ring
    _ = (w.2.1 x : ℂ) * (w.1 x * star (w.1 x)) := by rw [exp_neg_I_mul_pos_I, one_mul]

private lemma isPhaseHomogeneous_ofReal_psiSq (L : BirkhoffPhaseSpace E → 𝓢(E, ℝ))
    (hL : ∀ s w, L (flowH s w) = L w) :
    IsPhaseHomogeneous (-2) (fun w ↦ ∫ x, (L w x : ℂ) * (w.1 x * w.1 x)) := by
  rw [isPhaseHomogeneous_def]; intro s w
  rw [← integral_const_mul]; congr 1; ext x
  simp only [hL s w, flowH_fst, smul_apply, smul_eq_mul]; rw [← exp_neg_I_sq]; ring

private lemma isPhaseHomogeneous_ofReal_psiConjSq (L : BirkhoffPhaseSpace E → 𝓢(E, ℝ))
    (hL : ∀ s w, L (flowH s w) = L w) :
    IsPhaseHomogeneous 2 (fun w ↦ ∫ x, (L w x : ℂ) * (star (w.1 x) * star (w.1 x))) := by
  rw [isPhaseHomogeneous_def]; intro s w
  rw [← integral_const_mul]; congr 1; ext x
  have hconj := congrArg (· x) (conjSchwartz_flowH_fst s w)
  simp only [conjSchwartz_apply, smul_apply, smul_eq_mul] at hconj
  rw [hL s w, hconj, ← exp_pos_I_sq]; ring

private lemma isPhaseHomogeneous_intPhiPsiSq :
    IsPhaseHomogeneous (-2) (intPhiPsiSq (E := E)) :=
  isPhaseHomogeneous_ofReal_psiSq (fun w ↦ w.2.1) flowH_snd_fst

private lemma isPhaseHomogeneous_intPhiPsiConjSq :
    IsPhaseHomogeneous 2 (intPhiPsiConjSq (E := E)) :=
  isPhaseHomogeneous_ofReal_psiConjSq (fun w ↦ w.2.1) flowH_snd_fst

private lemma isPhaseHomogeneous_intPPhiPsiSq :
    IsPhaseHomogeneous (-2) (intPPhiPsiSq (E := E)) :=
  isPhaseHomogeneous_ofReal_psiSq (fun w ↦ w.2.2) flowH_snd_snd

private lemma isPhaseHomogeneous_intPPhiPsiConjSq :
    IsPhaseHomogeneous 2 (intPPhiPsiConjSq (E := E)) :=
  isPhaseHomogeneous_ofReal_psiConjSq (fun w ↦ w.2.2) flowH_snd_snd

private lemma hasVarGradAt_intGradPhiSq (w : BirkhoffPhaseSpace E) :
    HasVarGradAt intGradPhiSq ⟨0, 0, -(2 : ℂ) • Δ (ofRealSchwartz w.2.1), 0⟩ w := by
  refine ((hasVarGradAt_integral_gradDot hasBirkhoffAdjoint_birkhoffPhiLM
    hasBirkhoffAdjoint_birkhoffPhiLM w).congr fun u ↦ by simp [intGradPhiSq]).congr_grad ?_
  ext1
  · simp
  · simp
  · ext x; simp; ring
  · simp

private lemma hasVarGradAt_intGradPsiAbsSq (w : BirkhoffPhaseSpace E) :
    HasVarGradAt intGradPsiAbsSq ⟨-Δ (conjSchwartz w.1), -Δ w.1, 0, 0⟩ w :=
  ((hasVarGradAt_integral_gradDot hasBirkhoffAdjoint_birkhoffPsiLM
    hasBirkhoffAdjoint_birkhoffPsiConjLM w).congr fun u ↦ by simp [intGradPsiAbsSq]).congr_grad
    (by ext <;> simp)

private lemma hasVarGradAt_intGradPsiSq (w : BirkhoffPhaseSpace E) :
    HasVarGradAt intGradPsiSq ⟨-(2 : ℂ) • Δ w.1, 0, 0, 0⟩ w := by
  refine ((hasVarGradAt_integral_gradDot hasBirkhoffAdjoint_birkhoffPsiLM
    hasBirkhoffAdjoint_birkhoffPsiLM w).congr fun u ↦ by simp [intGradPsiSq]).congr_grad ?_
  ext1
  · ext x; simp; ring
  · simp
  · simp
  · simp

private lemma hasVarGradAt_intGradPsiConjSq (w : BirkhoffPhaseSpace E) :
    HasVarGradAt intGradPsiConjSq ⟨0, -(2 : ℂ) • Δ (conjSchwartz w.1), 0, 0⟩ w := by
  refine ((hasVarGradAt_integral_gradDot hasBirkhoffAdjoint_birkhoffPsiConjLM
    hasBirkhoffAdjoint_birkhoffPsiConjLM w).congr
    fun u ↦ by simp [intGradPsiConjSq]).congr_grad ?_
  ext1
  · simp
  · ext x; simp; ring
  · simp
  · simp

private lemma hasVarGradAt_intPhiPsiAbsSq (w : BirkhoffPhaseSpace E) :
    HasVarGradAt intPhiPsiAbsSq
      ⟨schwartzMul (ofRealSchwartz w.2.1) (conjSchwartz w.1),
       schwartzMul (ofRealSchwartz w.2.1) w.1, schwartzMul w.1 (conjSchwartz w.1), 0⟩ w :=
  ((hasVarGradAt_integral_mul₃ hasBirkhoffAdjoint_birkhoffPhiLM
    hasBirkhoffAdjoint_birkhoffPsiLM hasBirkhoffAdjoint_birkhoffPsiConjLM w).congr
    fun u ↦ by simp [intPhiPsiAbsSq, mul_assoc]).congr_grad (by ext <;> simp)

private lemma hasVarGradAt_intPhiPsiSq (w : BirkhoffPhaseSpace E) :
    HasVarGradAt intPhiPsiSq
      ⟨(2 : ℂ) • schwartzMul (ofRealSchwartz w.2.1) w.1, 0, schwartzMul w.1 w.1, 0⟩ w := by
  refine ((hasVarGradAt_integral_mul₃ hasBirkhoffAdjoint_birkhoffPhiLM
    hasBirkhoffAdjoint_birkhoffPsiLM hasBirkhoffAdjoint_birkhoffPsiLM w).congr
    fun u ↦ by simp [intPhiPsiSq, mul_assoc]).congr_grad ?_
  ext1
  · ext x; simp; ring
  · simp
  · simp
  · simp

private lemma hasVarGradAt_intPhiPsiConjSq (w : BirkhoffPhaseSpace E) :
    HasVarGradAt intPhiPsiConjSq
      ⟨0, (2 : ℂ) • schwartzMul (ofRealSchwartz w.2.1) (conjSchwartz w.1),
       schwartzMul (conjSchwartz w.1) (conjSchwartz w.1), 0⟩ w := by
  refine ((hasVarGradAt_integral_mul₃ hasBirkhoffAdjoint_birkhoffPhiLM
    hasBirkhoffAdjoint_birkhoffPsiConjLM hasBirkhoffAdjoint_birkhoffPsiConjLM w).congr
    fun u ↦ by simp [intPhiPsiConjSq, mul_assoc]).congr_grad ?_
  ext1
  · simp
  · ext x; simp; ring
  · simp
  · simp

private lemma hasVarGradAt_intPPhiPsiSq (w : BirkhoffPhaseSpace E) :
    HasVarGradAt intPPhiPsiSq
      ⟨(2 : ℂ) • schwartzMul (ofRealSchwartz w.2.2) w.1, 0, 0, schwartzMul w.1 w.1⟩ w := by
  refine ((hasVarGradAt_integral_mul₃ hasBirkhoffAdjoint_birkhoffPPhiLM
    hasBirkhoffAdjoint_birkhoffPsiLM hasBirkhoffAdjoint_birkhoffPsiLM w).congr
    fun u ↦ by simp [intPPhiPsiSq, mul_assoc]).congr_grad ?_
  ext1
  · ext x; simp; ring
  · simp
  · simp
  · simp

private lemma hasVarGradAt_intPPhiPsiConjSq (w : BirkhoffPhaseSpace E) :
    HasVarGradAt intPPhiPsiConjSq
      ⟨0, (2 : ℂ) • schwartzMul (ofRealSchwartz w.2.2) (conjSchwartz w.1),
       0, schwartzMul (conjSchwartz w.1) (conjSchwartz w.1)⟩ w := by
  refine ((hasVarGradAt_integral_mul₃ hasBirkhoffAdjoint_birkhoffPPhiLM
    hasBirkhoffAdjoint_birkhoffPsiConjLM hasBirkhoffAdjoint_birkhoffPsiConjLM w).congr
    fun u ↦ by simp [intPPhiPsiConjSq, mul_assoc]).congr_grad ?_
  ext1
  · simp
  · ext x; simp; ring
  · simp
  · simp

/-- First-order normal-form correction `Z_1 := ⟨H_1⟩` on `BirkhoffPhaseSpace E`. -/
def kgwZ1 : BirkhoffPhaseSpace E → ℂ := flowAvg kgwH1

theorem kgwZ1_def : kgwZ1 (E := E) = flowAvg kgwH1 := by rfl
theorem kgwZ1_eq_flowAvg : kgwZ1 (E := E) = flowAvg kgwH1 := by rfl
@[simp] theorem kgwZ1_apply (w : BirkhoffPhaseSpace E) : kgwZ1 w = flowAvg kgwH1 w := by rfl

/-- Explicit Schrödinger--Wave interaction integral
`∫ (|∇ϕ|² / 2 + |∇ψ|² / 2 + ϕ |ψ|²)` representing the phase-invariant part of `H_1`. -/
def kgwZ1Explicit (w : BirkhoffPhaseSpace E) : ℂ :=
  (1 / 2 : ℂ) * (∫ x, gradDot (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.1) x) +
    (1 / 2 : ℂ) * (∫ x, gradDot w.1 (conjSchwartz w.1) x) +
    ∫ x, (w.2.1 x : ℂ) * (w.1 x * star (w.1 x))

theorem kgwZ1Explicit_def (w : BirkhoffPhaseSpace E) :
    kgwZ1Explicit w =
      (1 / 2 : ℂ) * (∫ x, gradDot (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.1) x) +
        (1 / 2 : ℂ) * (∫ x, gradDot w.1 (conjSchwartz w.1) x) +
        ∫ x, (w.2.1 x : ℂ) * (w.1 x * star (w.1 x)) := by rfl

/-- Decomposition of the perturbation Hamiltonian `kgwH1` into its phase-invariant component
`kgwZ1Explicit` and its oscillating degree-`±2` components. -/
theorem kgwH1_decomp (w : BirkhoffPhaseSpace E) :
    kgwH1 w =
      kgwZ1Explicit w +
        ((1 / 4 : ℂ) * (∫ x, gradDot w.1 w.1 x) +
          (1 / 4 : ℂ) * (∫ x, gradDot (conjSchwartz w.1) (conjSchwartz w.1) x) +
          (1 / 2 : ℂ) * (∫ x, (w.2.1 x : ℂ) * (w.1 x * w.1 x)) +
          (1 / 2 : ℂ) * (∫ x, (w.2.1 x : ℂ) * (star (w.1 x) * star (w.1 x)))) := by
  rw [kgwH1_def, kgwZ1Explicit_def]
  have hgrad : ∫ x, gradDot (w.1 + conjSchwartz w.1) (w.1 + conjSchwartz w.1) x =
      (2 : ℂ) * (∫ x, gradDot w.1 (conjSchwartz w.1) x) +
        (∫ x, gradDot w.1 w.1 x) + (∫ x, gradDot (conjSchwartz w.1) (conjSchwartz w.1) x) := by
    rw [gradDot_add_conjSchwartz_self]
    have hi1 := integral_add (μ := volume)
      ((2 : ℂ) • gradDot w.1 (conjSchwartz w.1) + gradDot w.1 w.1).integrable
      (gradDot (conjSchwartz w.1) (conjSchwartz w.1)).integrable
    have hi2 := integral_add (μ := volume)
      ((2 : ℂ) • gradDot w.1 (conjSchwartz w.1)).integrable (gradDot w.1 w.1).integrable
    simp only [add_apply, smul_apply, smul_eq_mul] at hi1 hi2
    simp_rw [add_apply, smul_apply, smul_eq_mul]
    rw [hi1, hi2, integral_const_mul]
  have hyuk : ∫ x, (w.2.1 x : ℂ) * (w.1 x + star (w.1 x)) * (w.1 x + star (w.1 x)) =
      (2 : ℂ) * (∫ x, (w.2.1 x : ℂ) * (w.1 x * star (w.1 x))) +
        ((∫ x, (w.2.1 x : ℂ) * (w.1 x * w.1 x)) +
          ∫ x, (w.2.1 x : ℂ) * (star (w.1 x) * star (w.1 x))) := by
    have hsplit := integral_add (μ := volume)
      ((2 : ℂ) •
        schwartzMul (ofRealSchwartz w.2.1) (schwartzMul w.1 (conjSchwartz w.1))).integrable
      (schwartzMul (ofRealSchwartz w.2.1)
        (schwartzMul w.1 w.1 + schwartzMul (conjSchwartz w.1) (conjSchwartz w.1))).integrable
    have hpt : (fun x ↦ (w.2.1 x : ℂ) * (w.1 x + star (w.1 x)) * (w.1 x + star (w.1 x))) =
        fun x ↦ (2 : ℂ) * ((w.2.1 x : ℂ) * (w.1 x * star (w.1 x))) +
          (w.2.1 x : ℂ) * (w.1 x ^ 2 + star (w.1 x) ^ 2) := by ext x; ring
    simp only [smul_apply, add_apply, schwartzMul_apply, ofRealSchwartz_apply, conjSchwartz_apply,
      smul_eq_mul, ← sq] at hsplit
    rw [hpt, hsplit, integral_const_mul, integral_ofReal_mul_sq_add_star_sq]
  rw [hgrad, hyuk]; ring

/-- `kgwZ1Explicit` is phase-invariant (degree `0`) under the harmonic-oscillator flow `flowH`. -/
theorem isPhaseHomogeneous_kgwZ1Explicit :
    IsPhaseHomogeneous 0 (kgwZ1Explicit (E := E)) :=
  ((isPhaseHomogeneous_intGradPhiSq.smul (1 / 2 : ℂ)).add
    (isPhaseHomogeneous_intGradPsiAbsSq.smul (1 / 2 : ℂ))).add
    isPhaseHomogeneous_intPhiPsiAbsSq

/-- The purely holomorphic component `(1/4) ∫ (∇ψ)² + (1/2) ∫ ϕ ψ²` of `kgwH1` is
phase-homogeneous of degree `-2` under `flowH`. -/
theorem isPhaseHomogeneous_kgwH1_neg_two :
    IsPhaseHomogeneous (-2) (fun w : BirkhoffPhaseSpace E ↦
      (1 / 4 : ℂ) * (∫ x, gradDot w.1 w.1 x) +
        (1 / 2 : ℂ) * ∫ x, (w.2.1 x : ℂ) * (w.1 x * w.1 x)) :=
  (isPhaseHomogeneous_intGradPsiSq.smul (1 / 4 : ℂ)).add
    (isPhaseHomogeneous_intPhiPsiSq.smul (1 / 2 : ℂ))

/-- The purely anti-holomorphic component `(1/4) ∫ (∇ψ*)² + (1/2) ∫ ϕ (ψ*)²` of `kgwH1` is
phase-homogeneous of degree `2` under `flowH`. -/
theorem isPhaseHomogeneous_kgwH1_pos_two :
    IsPhaseHomogeneous 2 (fun w : BirkhoffPhaseSpace E ↦
      (1 / 4 : ℂ) * (∫ x, gradDot (conjSchwartz w.1) (conjSchwartz w.1) x) +
        (1 / 2 : ℂ) * ∫ x, (w.2.1 x : ℂ) * (star (w.1 x) * star (w.1 x))) :=
  (isPhaseHomogeneous_intGradPsiConjSq.smul (1 / 4 : ℂ)).add
    (isPhaseHomogeneous_intPhiPsiConjSq.smul (1 / 2 : ℂ))

private def gradZ1 (w : BirkhoffPhaseSpace E) : VarGrad E :=
  ⟨-(1 / 2 : ℂ) • Δ (conjSchwartz w.1) + schwartzMul (ofRealSchwartz w.2.1) (conjSchwartz w.1),
   -(1 / 2 : ℂ) • Δ w.1 + schwartzMul (ofRealSchwartz w.2.1) w.1,
   -Δ (ofRealSchwartz w.2.1) + schwartzMul w.1 (conjSchwartz w.1), 0⟩

private lemma hasVarGradAt_kgwZ1Explicit (w : BirkhoffPhaseSpace E) :
    HasVarGradAt kgwZ1Explicit (gradZ1 w) w := by
  refine ((((hasVarGradAt_intGradPhiSq w).const_mul (1 / 2 : ℂ)).add
    ((hasVarGradAt_intGradPsiAbsSq w).const_mul (1 / 2 : ℂ))).add
    (hasVarGradAt_intPhiPsiAbsSq w)).congr_grad ?_
  ext1
  · ext x; simp [gradZ1]
  · ext x; simp [gradZ1]
  · ext x; simp [gradZ1]
  · simp [gradZ1]

/-- Explicit integral formula for the first-order normal-form correction `Z_1 = ⟨H_1⟩`:
`Z_1 = ∫ (|∇ϕ|² / 2 + |∇ψ|² / 2 + ϕ |ψ|²)`. -/
theorem kgwZ1_eq_explicit (w : BirkhoffPhaseSpace E) :
    kgwZ1 w =
      (1 / 2 : ℂ) * (∫ x, gradDot (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.1) x) +
        (1 / 2 : ℂ) * (∫ x, gradDot w.1 (conjSchwartz w.1) x) +
        ∫ x, (w.2.1 x : ℂ) * (w.1 x * star (w.1 x)) := by
  set Fneg : BirkhoffPhaseSpace E → ℂ := fun u ↦
    (1 / 4 : ℂ) * (∫ x, gradDot u.1 u.1 x) + (1 / 2 : ℂ) * ∫ x, (u.2.1 x : ℂ) * (u.1 x * u.1 x)
  set Fpos : BirkhoffPhaseSpace E → ℂ := fun u ↦
    (1 / 4 : ℂ) * (∫ x, gradDot (conjSchwartz u.1) (conjSchwartz u.1) x) +
      (1 / 2 : ℂ) * ∫ x, (u.2.1 x : ℂ) * (star (u.1 x) * star (u.1 x))
  have hZ0 : HasVarGrad (kgwZ1Explicit (E := E)) :=
    HasVarGrad.of_forall hasVarGradAt_kgwZ1Explicit
  have hneg : HasVarGrad Fneg :=
    ((HasVarGrad.of_forall hasVarGradAt_intGradPsiSq).const_mul (1 / 4 : ℂ)).add
      ((HasVarGrad.of_forall hasVarGradAt_intPhiPsiSq).const_mul (1 / 2 : ℂ))
  have hpos : HasVarGrad Fpos :=
    ((HasVarGrad.of_forall hasVarGradAt_intGradPsiConjSq).const_mul (1 / 4 : ℂ)).add
      ((HasVarGrad.of_forall hasVarGradAt_intPhiPsiConjSq).const_mul (1 / 2 : ℂ))
  have hdecomp : kgwH1 (E := E) = kgwZ1Explicit + (Fneg + Fpos) := by
    ext u; rw [kgwH1_decomp]; simp [Fneg, Fpos]; ring
  rw [kgwZ1_apply, hdecomp, flowAvg_add hZ0 (hneg.add hpos) w, flowAvg_add hneg hpos w,
    congrFun isPhaseHomogeneous_kgwZ1Explicit.flowAvg_eq_self w,
    congrFun (isPhaseHomogeneous_kgwH1_neg_two.flowAvg_eq_zero (by decide)) w,
    congrFun (isPhaseHomogeneous_kgwH1_pos_two.flowAvg_eq_zero (by decide)) w]
  simp [kgwZ1Explicit_def]

/-- Pointwise Schwartz variational gradient of `kgwZ1` on `BirkhoffPhaseSpace E`. -/
theorem hasVarGradAt_kgwZ1 (w : BirkhoffPhaseSpace E) :
    HasVarGradAt kgwZ1
      ⟨-(1 / 2 : ℂ) • Δ (conjSchwartz w.1) +
          schwartzMul (ofRealSchwartz w.2.1) (conjSchwartz w.1),
       -(1 / 2 : ℂ) • Δ w.1 + schwartzMul (ofRealSchwartz w.2.1) w.1,
       -Δ (ofRealSchwartz w.2.1) + schwartzMul w.1 (conjSchwartz w.1), 0⟩ w :=
  (hasVarGradAt_kgwZ1Explicit w).congr fun u ↦ (kgwZ1_eq_explicit u).symm

/-- Global Schwartz variational differentiability of `kgwZ1`. -/
theorem hasVarGrad_kgwZ1 : HasVarGrad (kgwZ1 (E := E)) := HasVarGrad.of_forall hasVarGradAt_kgwZ1

@[simp] theorem varGradAt_kgwZ1 (w : BirkhoffPhaseSpace E) :
    varGradAt kgwZ1 w =
      ⟨-(1 / 2 : ℂ) • Δ (conjSchwartz w.1) +
          schwartzMul (ofRealSchwartz w.2.1) (conjSchwartz w.1),
       -(1 / 2 : ℂ) • Δ w.1 + schwartzMul (ofRealSchwartz w.2.1) w.1,
       -Δ (ofRealSchwartz w.2.1) + schwartzMul w.1 (conjSchwartz w.1), 0⟩ :=
  (hasVarGradAt_kgwZ1 w).varGradAt_eq

/-- Reality of the variational gradient of `kgwZ1` (`Z_1` is a real-valued Hamiltonian). -/
theorem isRealSymplecticGrad_varGradAt_kgwZ1 (w : BirkhoffPhaseSpace E) :
    IsRealSymplecticGrad (varGradAt kgwZ1 w) := by
  rw [varGradAt_kgwZ1, isRealSymplecticGrad_def]
  refine ⟨?_, ?_, fun _ ↦ rfl⟩
  · rw [conjSchwartz_add, conjSchwartz_smul, conjSchwartz_laplacian, conjSchwartz_conjSchwartz,
      conjSchwartz_schwartzMul, conjSchwartz_ofRealSchwartz, conjSchwartz_conjSchwartz]
    simp
  · intro x
    have hlap : Δ (ofRealSchwartz w.2.1) x = ((Δ w.2.1 x : ℝ) : ℂ) := by
      rw [← ofRealSchwartz_laplacian, ofRealSchwartz_apply]
    simp only [add_apply, neg_apply, schwartzMul_apply, conjSchwartz_apply, hlap,
      Complex.add_im, Complex.neg_im, Complex.ofReal_im, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im]; ring

/-- Normal-form commutation `{Z_1, h} = 0` between `kgwZ1` and `kgwH`. -/
@[simp] theorem fieldPoissonBracket_kgwZ1_kgwH (w : BirkhoffPhaseSpace E) :
    fieldPoissonBracket kgwZ1 kgwH w = 0 := by
  rw [← lieDeriv_apply, kgwZ1_def]; exact lieDeriv_kgwH_flowAvg hasVarGrad_kgwZ1 w

/-- Vanishing Lie derivative `L_h Z_1 = 0` of `kgwZ1` along the harmonic-oscillator flow. -/
@[simp] theorem lieDeriv_kgwH_kgwZ1 (w : BirkhoffPhaseSpace E) :
    lieDeriv kgwH kgwZ1 w = 0 := by
  rw [lieDeriv_apply, fieldPoissonBracket_kgwZ1_kgwH]

/-! ### 3. Monomial `L_k` Lowering Identity and First-Order Generator `G_1` -/

/-- Explicit integral formula for the mean-zero deviation `{H_1} = H_1 - ⟨H_1⟩`. -/
theorem flowDev_kgwH1_eq (w : BirkhoffPhaseSpace E) :
    flowDev kgwH1 w =
      (1 / 4 : ℂ) * (∫ x, gradDot w.1 w.1 x + gradDot (conjSchwartz w.1) (conjSchwartz w.1) x) +
        (1 / 2 : ℂ) * ∫ x, (w.2.1 x : ℂ) * (w.1 x ^ 2 + star (w.1 x) ^ 2) := by
  rw [flowDev_apply, ← kgwZ1_apply, kgwH1_decomp w, kgwZ1_eq_explicit w, ← kgwZ1Explicit_def,
    integral_add (gradDot w.1 w.1).integrable
      (gradDot (conjSchwartz w.1) (conjSchwartz w.1)).integrable,
    integral_ofReal_mul_sq_add_star_sq]
  ring

private lemma HasPhiFDerivAt0.hasFDerivAt_integral {m : ℕ}
    {Φ : (Fin m → ℝ) → 𝓢(E, ℂ)} {f₀ : 𝓢(E, ℂ)} {df : Fin m → 𝓢(E, ℂ)}
    (hΦ : HasPhiFDerivAt0 Φ f₀ df) :
    HasFDerivAt (fun p : Fin m → ℝ ↦ ∫ x, Φ p x)
      (∑ j, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).smulRight
        (∫ x, df j x)) 0 := by
  rcases hΦ with ⟨_, r, c, dc, g, hc, hΦeq, hdf⟩
  have hint : ∀ p : Fin m → ℝ, ∫ x, Φ p x = ∑ a, c a p * ∫ x, g a x := fun p ↦ by
    rw [hΦeq p]; simp_rw [sum_apply, smul_apply, smul_eq_mul]
    have hsum_int := integral_finsetSum (μ := volume) (Finset.univ : Finset (Fin r))
      fun a _ ↦ (c a p • g a).integrable
    simp only [smul_apply, smul_eq_mul] at hsum_int
    rw [hsum_int]; exact Finset.sum_congr rfl fun a _ ↦ integral_const_mul (c a p) _
  have hsum : HasFDerivAt (fun p : Fin m → ℝ ↦ ∑ a : Fin r, c a p * ∫ x, g a x)
      (∑ a : Fin r, (∫ x, g a x) • dc a) 0 := by
    convert HasFDerivAt.sum (u := Finset.univ) fun a _ ↦ (hc a).mul_const (∫ x, g a x)
    simp [Finset.sum_apply]
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall hint)).congr_fderiv ?_
  ext p
  have hp : p = ∑ j : Fin m, p j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hp, map_sum]
  simp only [ContinuousLinearMap.map_smul, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [Complex.real_smul, ← mul_assoc, mul_comm _ (p j : ℂ), mul_assoc, ← Finset.mul_sum]
  congr 1
  calc
    ∑ a : Fin r, (∫ x, g a x) * dc a (Pi.single j 1)
      = ∑ a : Fin r, ∫ x, dc a (Pi.single j 1) * g a x :=
          Finset.sum_congr rfl fun a _ ↦ by rw [mul_comm, ← integral_const_mul]
    _ = ∫ x, ∑ a : Fin r, dc a (Pi.single j 1) * g a x :=
          (integral_finsetSum (μ := volume) _ fun a _ ↦
            (dc a (Pi.single j 1) • g a).integrable).symm
    _ = ∫ x, df j x := by simp_rw [hdf j]

private lemma hasVarGradAt_integral_mul_phi_pow (f : 𝓢(E, ℂ)) (n : ℕ)
    (w : BirkhoffPhaseSpace E) :
    HasVarGradAt (fun u ↦ ∫ x, f x * (u.2.1 x : ℂ) ^ n)
      ⟨0, 0, (n : ℂ) • schwartzMulPow f (ofRealSchwartz w.2.1) (n - 1), 0⟩ w := by
  rw [hasVarGradAt_def]; intro m δw
  refine (((hasPhiFDerivAt0_const f).mulPow_birkhoffPhi n w
    δw).hasFDerivAt_integral.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ by
      simp [schwartzMulPow_apply, birkhoffPhiLM_apply])).congr_fderiv ?_
  ext p
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  simp [varGradPair_def, smul_apply, schwartzMul_apply, schwartzMulPow_apply,
    ofRealSchwartz_apply, mul_assoc]

private lemma hasVarGradAt_integral_phi_pow {n : ℕ} (hn : 2 ≤ n) (w : BirkhoffPhaseSpace E) :
    HasVarGradAt (fun u ↦ ∫ x, (u.2.1 x : ℂ) ^ n)
      ⟨0, 0, (n : ℂ) • schwartzMulPow (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.1) (n - 2),
       0⟩ w := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [hasVarGradAt_def]; intro m δw
  refine (((hasPhiFDerivAt0_birkhoffPhi w δw).mulPow_birkhoffPhi (k + 1) w
    δw).hasFDerivAt_integral.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun p ↦ by
      simp [schwartzMulPow_apply, birkhoffPhiLM_apply, pow_succ'])).congr_fderiv ?_
  ext p
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
  simp only [varGradPair_def, zero_apply, zero_mul, add_zero, zero_add, Nat.add_sub_cancel,
    add_apply, smul_apply, schwartzMul_apply, schwartzMulPow_apply, ofRealSchwartz_apply,
    smul_eq_mul, pow_succ', Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  congr 1; ext x; ring

private lemma lieDeriv_kgwK_eq_integral_dPhi_mul_pPhi (A : BirkhoffPhaseSpace E → ℂ)
    (w : BirkhoffPhaseSpace E) :
    lieDeriv kgwK A w = ∫ x, (varGradAt A w).dPhi x * (w.2.2 x : ℂ) := by
  simp [lieDeriv_apply, fieldPoissonBracket_def]

/-- Poisson bracket lowering rule `{∫ f ϕ^n, k} = ∫ f (n ϕ^{n-1} p_ϕ)` for any Schwartz weight
`f : 𝓢(E, ℂ)` and natural exponent `n : ℕ`. -/
theorem fieldPoissonBracket_integral_mul_phi_pow_kgwK (f : 𝓢(E, ℂ)) (n : ℕ)
    (w : BirkhoffPhaseSpace E) :
    fieldPoissonBracket (fun u ↦ ∫ x, f x * (u.2.1 x : ℂ) ^ n) kgwK w =
      ∫ x, f x * ((n : ℂ) * (w.2.1 x : ℂ) ^ (n - 1) * (w.2.2 x : ℂ)) := by
  rw [← lieDeriv_apply, lieDeriv_kgwK_eq_integral_dPhi_mul_pPhi,
    (hasVarGradAt_integral_mul_phi_pow f n w).varGradAt_eq]
  congr 1; ext x
  simp only [smul_apply, schwartzMulPow_apply, ofRealSchwartz_apply, smul_eq_mul]; ring

/-- Lie derivative lowering rule `L_k (∫ f ϕ^n) = ∫ f (n ϕ^{n-1} p_ϕ)` for any Schwartz weight
`f : 𝓢(E, ℂ)` and natural exponent `n : ℕ`. -/
theorem lieDeriv_kgwK_integral_mul_phi_pow (f : 𝓢(E, ℂ)) (n : ℕ) (w : BirkhoffPhaseSpace E) :
    lieDeriv kgwK (fun u ↦ ∫ x, f x * (u.2.1 x : ℂ) ^ n) w =
      ∫ x, f x * ((n : ℂ) * (w.2.1 x : ℂ) ^ (n - 1) * (w.2.2 x : ℂ)) := by
  rw [lieDeriv_apply]; exact fieldPoissonBracket_integral_mul_phi_pow_kgwK f n w

/-- Unweighted monomial Poisson bracket lowering rule `{∫ ϕ^n, k} = ∫ n ϕ^{n-1} p_ϕ` on
`BirkhoffPhaseSpace E` for every integer degree `n ≥ 2`. -/
theorem fieldPoissonBracket_integral_phi_pow_kgwK {n : ℕ} (hn : 2 ≤ n)
    (w : BirkhoffPhaseSpace E) :
    fieldPoissonBracket (fun u ↦ ∫ x, (u.2.1 x : ℂ) ^ n) kgwK w =
      ∫ x, (n : ℂ) * (w.2.1 x : ℂ) ^ (n - 1) * (w.2.2 x : ℂ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [← lieDeriv_apply, lieDeriv_kgwK_eq_integral_dPhi_mul_pPhi,
    (hasVarGradAt_integral_phi_pow hn w).varGradAt_eq, show k + 2 - 1 = k + 1 by omega]
  congr 1; ext x
  simp only [Nat.add_sub_cancel, smul_apply, schwartzMulPow_apply, ofRealSchwartz_apply,
    smul_eq_mul, pow_succ']

/-- Unweighted monomial Lie derivative lowering rule `L_k (∫ ϕ^n) = ∫ n ϕ^{n-1} p_ϕ` on
`BirkhoffPhaseSpace E` for every integer degree `n ≥ 2`. -/
theorem lieDeriv_kgwK_integral_phi_pow {n : ℕ} (hn : 2 ≤ n) (w : BirkhoffPhaseSpace E) :
    lieDeriv kgwK (fun u ↦ ∫ x, (u.2.1 x : ℂ) ^ n) w =
      ∫ x, (n : ℂ) * (w.2.1 x : ℂ) ^ (n - 1) * (w.2.2 x : ℂ) := by
  rw [lieDeriv_apply]; exact fieldPoissonBracket_integral_phi_pow_kgwK hn w

/-- First operator-chain identity: explicit integral formula for `L_h^{-1} {H_1}`. -/
theorem lieDerivHInv_flowDev_kgwH1_eq (w : BirkhoffPhaseSpace E) :
    lieDerivHInv (flowDev kgwH1) w =
      (Complex.I / 8) *
          (∫ x, gradDot w.1 w.1 x - gradDot (conjSchwartz w.1) (conjSchwartz w.1) x) +
        (Complex.I / 4) * ∫ x, (w.2.1 x : ℂ) * (w.1 x ^ 2 - star (w.1 x) ^ 2) := by
  set Fneg : BirkhoffPhaseSpace E → ℂ := (1 / 4 : ℂ) • intGradPsiSq + (1 / 2 : ℂ) • intPhiPsiSq
  set Fpos : BirkhoffPhaseSpace E → ℂ :=
    (1 / 4 : ℂ) • intGradPsiConjSq + (1 / 2 : ℂ) • intPhiPsiConjSq
  have hneg_grad : HasVarGrad Fneg :=
    ((HasVarGrad.of_forall hasVarGradAt_intGradPsiSq).smul (1 / 4 : ℂ)).add
      ((HasVarGrad.of_forall hasVarGradAt_intPhiPsiSq).smul (1 / 2 : ℂ))
  have hpos_grad : HasVarGrad Fpos :=
    ((HasVarGrad.of_forall hasVarGradAt_intGradPsiConjSq).smul (1 / 4 : ℂ)).add
      ((HasVarGrad.of_forall hasVarGradAt_intPhiPsiConjSq).smul (1 / 2 : ℂ))
  have hHomNeg : IsPhaseHomogeneous (-2) Fneg :=
    (isPhaseHomogeneous_intGradPsiSq.smul (1 / 4 : ℂ)).add
      (isPhaseHomogeneous_intPhiPsiSq.smul (1 / 2 : ℂ))
  have hHomPos : IsPhaseHomogeneous 2 Fpos :=
    (isPhaseHomogeneous_intGradPsiConjSq.smul (1 / 4 : ℂ)).add
      (isPhaseHomogeneous_intPhiPsiConjSq.smul (1 / 2 : ℂ))
  have hdev : flowDev (kgwH1 (E := E)) = Fneg + Fpos := by
    ext u
    rw [flowDev_kgwH1_eq u,
      integral_add (gradDot u.1 u.1).integrable
        (gradDot (conjSchwartz u.1) (conjSchwartz u.1)).integrable,
      integral_ofReal_mul_sq_add_star_sq]
    simp only [Fneg, Fpos, Pi.add_apply, Pi.smul_apply, smul_eq_mul, intGradPsiSq,
      intGradPsiConjSq, intPhiPsiSq, intPhiPsiConjSq]; ring
  rw [hdev, lieDerivHInv_add hneg_grad hpos_grad w,
    congrFun (hHomNeg.lieDerivHInv_eq (by decide)) w,
    congrFun (hHomPos.lieDerivHInv_eq (by decide)) w,
    inv_I_mul_neg_two, inv_I_mul_pos_two,
    integral_sub (gradDot w.1 w.1).integrable
      (gradDot (conjSchwartz w.1) (conjSchwartz w.1)).integrable,
    integral_ofReal_mul_sq_sub_star_sq]
  simp only [Fneg, Fpos, Pi.smul_apply, Pi.add_apply, smul_eq_mul, intGradPsiSq, intGradPsiConjSq,
    intPhiPsiSq, intPhiPsiConjSq]; ring

private lemma hasVarGradAt_lieDerivHInv_flowDev_kgwH1 (w : BirkhoffPhaseSpace E) :
    HasVarGradAt (lieDerivHInv (flowDev kgwH1))
      ⟨-(Complex.I / 4) • Δ w.1 + (Complex.I / 2) • schwartzMul (ofRealSchwartz w.2.1) w.1,
       (Complex.I / 4) • Δ (conjSchwartz w.1) -
         (Complex.I / 2) • schwartzMul (ofRealSchwartz w.2.1) (conjSchwartz w.1),
       (Complex.I / 4) •
         (schwartzMul w.1 w.1 - schwartzMul (conjSchwartz w.1) (conjSchwartz w.1)),
       0⟩ w := by
  have h1 := ((hasVarGradAt_intGradPsiSq w).sub (hasVarGradAt_intGradPsiConjSq w)).const_mul
    (Complex.I / 8)
  have h2 := ((hasVarGradAt_intPhiPsiSq w).sub (hasVarGradAt_intPhiPsiConjSq w)).const_mul
    (Complex.I / 4)
  refine ((h1.add h2).congr fun u ↦ ?_).congr_grad ?_
  · rw [lieDerivHInv_flowDev_kgwH1_eq u,
      integral_sub (gradDot u.1 u.1).integrable
        (gradDot (conjSchwartz u.1) (conjSchwartz u.1)).integrable,
      integral_ofReal_mul_sq_sub_star_sq]; rfl
  · ext1
    · ext x; simp; ring
    · ext x; simp; ring
    · ext x; simp
    · simp

/-- Global Schwartz variational differentiability of `L_h^{-1} {H_1}`. -/
theorem hasVarGrad_lieDerivHInv_flowDev_kgwH1 :
    HasVarGrad (lieDerivHInv (flowDev (kgwH1 (E := E)))) :=
  HasVarGrad.of_forall hasVarGradAt_lieDerivHInv_flowDev_kgwH1

/-- Second operator-chain identity: `L_k (L_h^{-1} {H_1}) = (i / 4) ∫ p_ϕ (ψ² - (ψ*)²)`. -/
theorem lieDeriv_kgwK_lieDerivHInv_flowDev_kgwH1_eq (w : BirkhoffPhaseSpace E) :
    lieDeriv kgwK (lieDerivHInv (flowDev kgwH1)) w =
      (Complex.I / 4) * ∫ x, (w.2.2 x : ℂ) * (w.1 x ^ 2 - star (w.1 x) ^ 2) := by
  rw [lieDeriv_kgwK_eq_integral_dPhi_mul_pPhi,
    (hasVarGradAt_lieDerivHInv_flowDev_kgwH1 w).varGradAt_eq, ← integral_const_mul]
  congr 1; ext x
  simp only [smul_apply, sub_apply, schwartzMul_apply, conjSchwartz_apply, smul_eq_mul, sq]; ring

private lemma lieDeriv_kgwK_lieDerivHInv_flowDev_kgwH1_eq_sub :
    lieDeriv kgwK (lieDerivHInv (flowDev (kgwH1 (E := E)))) =
      (Complex.I / 4) • intPPhiPsiSq - (Complex.I / 4) • intPPhiPsiConjSq := by
  ext w; rw [lieDeriv_kgwK_lieDerivHInv_flowDev_kgwH1_eq w, integral_ofReal_mul_sq_sub_star_sq]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, intPPhiPsiSq, intPPhiPsiConjSq]; ring

/-- Global Schwartz variational differentiability of `L_k (L_h^{-1} {H_1})`. -/
theorem hasVarGrad_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwH1 :
    HasVarGrad (lieDeriv kgwK (lieDerivHInv (flowDev (kgwH1 (E := E))))) := by
  rw [lieDeriv_kgwK_lieDerivHInv_flowDev_kgwH1_eq_sub]
  exact ((HasVarGrad.of_forall hasVarGradAt_intPPhiPsiSq).smul (Complex.I / 4)).sub
    ((HasVarGrad.of_forall hasVarGradAt_intPPhiPsiConjSq).smul (Complex.I / 4))

/-- Zero `flowH`-average property `⟨L_k (L_h^{-1} {H_1})⟩ = 0`. -/
theorem flowAvg_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwH1 :
    flowAvg (lieDeriv kgwK (lieDerivHInv (flowDev (kgwH1 (E := E))))) = 0 := by
  rw [lieDeriv_kgwK_lieDerivHInv_flowDev_kgwH1_eq_sub]
  have h₁ := (HasVarGrad.of_forall (hasVarGradAt_intPPhiPsiSq (E := E))).smul (Complex.I / 4)
  have h₂ := (HasVarGrad.of_forall (hasVarGradAt_intPPhiPsiConjSq (E := E))).smul (Complex.I / 4)
  ext w; rw [flowAvg_sub h₁ h₂ w,
    congrFun ((isPhaseHomogeneous_intPPhiPsiSq.smul (Complex.I / 4)).flowAvg_eq_zero
      (by decide)) w,
    congrFun ((isPhaseHomogeneous_intPPhiPsiConjSq.smul (Complex.I / 4)).flowAvg_eq_zero
      (by decide)) w]; simp

/-- Third operator-chain identity: `L_h^{-1} L_k L_h^{-1} {H_1} = -(1 / 8) ∫ p_ϕ (ψ² + (ψ*)²)`. -/
theorem lieDerivHInv_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwH1_eq (w : BirkhoffPhaseSpace E) :
    ((lieDerivHInv ∘ lieDeriv kgwK) (lieDerivHInv (flowDev kgwH1))) w =
      -(1 / 8 : ℂ) * ∫ x, (w.2.2 x : ℂ) * (w.1 x ^ 2 + star (w.1 x) ^ 2) := by
  dsimp only [Function.comp_apply]; rw [lieDeriv_kgwK_lieDerivHInv_flowDev_kgwH1_eq_sub]
  have h₁ := (HasVarGrad.of_forall (hasVarGradAt_intPPhiPsiSq (E := E))).smul (Complex.I / 4)
  have h₂ := (HasVarGrad.of_forall (hasVarGradAt_intPPhiPsiConjSq (E := E))).smul (Complex.I / 4)
  rw [lieDerivHInv_sub h₁ h₂ w, lieDerivHInv_smul, lieDerivHInv_smul,
    congrFun (isPhaseHomogeneous_intPPhiPsiSq.lieDerivHInv_eq (by decide)) w,
    congrFun (isPhaseHomogeneous_intPPhiPsiConjSq.lieDerivHInv_eq (by decide)) w,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, inv_I_mul_neg_two, inv_I_mul_pos_two,
    integral_ofReal_mul_sq_add_star_sq, ← intPPhiPsiSq, ← intPPhiPsiConjSq]
  calc
    Complex.I / 4 * (Complex.I / 2 * intPPhiPsiSq w) -
        Complex.I / 4 * (-(Complex.I / 2) * intPPhiPsiConjSq w)
      = (Complex.I ^ 2 / 8) * (intPPhiPsiSq w + intPPhiPsiConjSq w) := by ring
    _ = -(1 / 8 : ℂ) * (intPPhiPsiSq w + intPPhiPsiConjSq w) := by rw [Complex.I_sq]; ring

private lemma hasVarGradAt_lieDerivHInv_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwH1
    (w : BirkhoffPhaseSpace E) :
    HasVarGradAt ((lieDerivHInv ∘ lieDeriv kgwK) (lieDerivHInv (flowDev kgwH1)))
      ⟨-(1 / 4 : ℂ) • schwartzMul (ofRealSchwartz w.2.2) w.1,
       -(1 / 4 : ℂ) • schwartzMul (ofRealSchwartz w.2.2) (conjSchwartz w.1), 0,
       -(1 / 8 : ℂ) •
         (schwartzMul w.1 w.1 + schwartzMul (conjSchwartz w.1) (conjSchwartz w.1))⟩ w := by
  refine ((((hasVarGradAt_intPPhiPsiSq w).add (hasVarGradAt_intPPhiPsiConjSq w)).const_mul
    (-(1 / 8 : ℂ))).congr fun u ↦ ?_).congr_grad ?_
  · rw [lieDerivHInv_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwH1_eq u,
      integral_ofReal_mul_sq_add_star_sq]; rfl
  · ext1
    · ext x; simp; ring
    · ext x; simp; ring
    · simp
    · ext x; simp

/-- Global Schwartz variational differentiability of `L_h^{-1} L_k L_h^{-1} {H_1}`. -/
theorem hasVarGrad_lieDerivHInv_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwH1 :
    HasVarGrad ((lieDerivHInv ∘ lieDeriv kgwK) (lieDerivHInv (flowDev (kgwH1 (E := E))))) :=
  HasVarGrad.of_forall hasVarGradAt_lieDerivHInv_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwH1

/-- Fourth operator-chain identity: `L_k (L_h^{-1} L_k L_h^{-1} {H_1}) = 0`, terminating the
Neumann series for `(1 + L_h^{-1} L_k)^{-1} L_h^{-1} {H_1}` at degree `1`. -/
theorem lieDeriv_kgwK_iterate_two_kgwH1_eq_zero :
    lieDeriv kgwK
      ((lieDerivHInv ∘ lieDeriv kgwK) (lieDerivHInv (flowDev (kgwH1 (E := E))))) = 0 := by
  ext w; rw [lieDeriv_kgwK_eq_integral_dPhi_mul_pPhi,
    (hasVarGradAt_lieDerivHInv_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwH1 w).varGradAt_eq]; simp

/-- First-order generating Hamiltonian `G_1 := (1 - L_h^{-1} L_k) L_h^{-1} {H_1}` defined via
`homologicalGen 1 kgwH1`. -/
def kgwG1 : BirkhoffPhaseSpace E → ℂ := homologicalGen 1 kgwH1

theorem kgwG1_def : kgwG1 (E := E) = homologicalGen 1 kgwH1 := by rfl
theorem kgwG1_apply (w : BirkhoffPhaseSpace E) : kgwG1 w = homologicalGen 1 kgwH1 w := by rfl

/-- Explicit integral formula for the first-order generating Hamiltonian `kgwG1`:
`G_1 = ∫ ((i / 8) ((∇ψ)² - (∇ψ*)²) + (i / 4) ϕ (ψ² - (ψ*)²) + (1 / 8) p_ϕ (ψ² + (ψ*)²))`. -/
theorem kgwG1_eq_explicit (w : BirkhoffPhaseSpace E) :
    kgwG1 w =
      (Complex.I / 8) *
          (∫ x, gradDot w.1 w.1 x - gradDot (conjSchwartz w.1) (conjSchwartz w.1) x) +
        (Complex.I / 4) * (∫ x, (w.2.1 x : ℂ) * (w.1 x ^ 2 - star (w.1 x) ^ 2)) +
        (1 / 8 : ℂ) * ∫ x, (w.2.2 x : ℂ) * (w.1 x ^ 2 + star (w.1 x) ^ 2) := by
  rw [kgwG1_apply, homologicalGen_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Pi.add_apply, pow_zero, one_smul, pow_one, Function.iterate_zero_apply,
    Function.iterate_one, neg_one_smul, Pi.neg_apply]
  rw [lieDerivHInv_flowDev_kgwH1_eq w,
    lieDerivHInv_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwH1_eq w]; ring

private lemma neumann_term_kgwG1_eq_zero {m : ℕ} (hm : 2 ≤ m) :
    (lieDerivHInv ∘ lieDeriv kgwK)^[m] (lieDerivHInv (flowDev (kgwH1 (E := E)))) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  induction k with
  | zero =>
    change lieDerivHInv (lieDeriv kgwK
      ((lieDerivHInv ∘ lieDeriv kgwK) (lieDerivHInv (flowDev kgwH1)))) = 0
    rw [lieDeriv_kgwK_iterate_two_kgwH1_eq_zero]; ext w; exact lieDerivHInv_zero w
  | succ j ih =>
    rw [show j + 1 + 2 = (j + 2) + 1 by omega, Function.iterate_succ_apply', ih (by omega)]
    ext w
    have h0 : lieDeriv kgwK (0 : BirkhoffPhaseSpace E → ℂ) = 0 :=
      funext (lieDeriv_const_right kgwK 0)
    simp [h0]

/-- Exact convergence of the full infinite operator Neumann series
`∑_{m=0}^∞ (-1)^m ((L_h^{-1} L_k)^m L_h^{-1} {H_1})(w)` to `kgwG1 w`. -/
theorem hasSum_neumann_kgwG1 (w : BirkhoffPhaseSpace E) :
    HasSum
      (fun m : ℕ ↦
        ((-1 : ℂ) ^ m) * ((lieDerivHInv ∘ lieDeriv kgwK)^[m] (lieDerivHInv (flowDev kgwH1))) w)
      (kgwG1 w) := by
  have heq : kgwG1 w = ∑ m ∈ Finset.range 2,
      ((-1 : ℂ) ^ m) * ((lieDerivHInv ∘ lieDeriv kgwK)^[m] (lieDerivHInv (flowDev kgwH1))) w := by
    rw [kgwG1_apply, homologicalGen_def, Finset.sum_apply]; rfl
  rw [heq]; exact hasSum_sum_of_ne_finset_zero fun m hm ↦ by
    rw [neumann_term_kgwG1_eq_zero (Nat.le_of_not_lt (Finset.mem_range.not.mp hm)),
      Pi.zero_apply, mul_zero]

private lemma homologicalGen_one_kgwH1_props :
    HasVarGrad (kgwG1 (E := E)) ∧ flowAvg (kgwG1 (E := E)) = 0 ∧
      lieDeriv kgwH0 (kgwG1 (E := E)) = flowDev kgwH1 ∧
      -lieDeriv kgwH0 (kgwG1 (E := E)) + kgwH1 = kgwZ1 := by
  rw [kgwG1_def, kgwZ1_def]
  refine homologicalGen_solves 1 hasVarGrad_kgwH1 (fun m hm ↦ ?_) (fun m hm ↦ ?_)
    lieDeriv_kgwK_iterate_two_kgwH1_eq_zero
  · interval_cases m
    · exact hasVarGrad_lieDerivHInv_flowDev_kgwH1
    · exact hasVarGrad_lieDerivHInv_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwH1
  · interval_cases m
    exact ⟨hasVarGrad_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwH1,
      flowAvg_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwH1⟩

/-- Global Schwartz variational differentiability of `kgwG1`. -/
theorem hasVarGrad_kgwG1 : HasVarGrad (kgwG1 (E := E)) := homologicalGen_one_kgwH1_props.1

/-- Zero `flowH`-average property `⟨G_1⟩ = 0` of the first-order generator `kgwG1`. -/
theorem flowAvg_kgwG1 : flowAvg (kgwG1 (E := E)) = 0 := homologicalGen_one_kgwH1_props.2.1

/-- Homological equation in deviation form: `L_{H_0} G_1 = {H_1}`. -/
theorem lieDeriv_kgwH0_kgwG1 : lieDeriv kgwH0 (kgwG1 (E := E)) = flowDev kgwH1 :=
  homologicalGen_one_kgwH1_props.2.2.1

/-- First-order homological equation `-L_{H_0} G_1 + H_1 = Z_1` on `BirkhoffPhaseSpace E`. -/
theorem firstOrder_homological_eq : -lieDeriv kgwH0 (kgwG1 (E := E)) + kgwH1 = kgwZ1 :=
  homologicalGen_one_kgwH1_props.2.2.2

/-- Antisymmetric Lie-derivative form `L_{G_1} H_0 = Z_1 - H_1` of the first-order homological
equation. -/
theorem lieDeriv_kgwG1_kgwH0 : lieDeriv kgwG1 (kgwH0 (E := E)) = kgwZ1 - kgwH1 := by
  ext w; have h := congrFun (firstOrder_homological_eq (E := E)) w
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at h ⊢
  rw [lieDeriv_antisymm kgwG1 kgwH0 w]; linear_combination h

/-- Pointwise Schwartz variational gradient of the first-order generating Hamiltonian `kgwG1`. -/
theorem hasVarGradAt_kgwG1 (w : BirkhoffPhaseSpace E) :
    HasVarGradAt kgwG1
      ⟨-(Complex.I / 4) • Δ w.1 + (Complex.I / 2) • schwartzMul (ofRealSchwartz w.2.1) w.1 +
          (1 / 4 : ℂ) • schwartzMul (ofRealSchwartz w.2.2) w.1,
       (Complex.I / 4) • Δ (conjSchwartz w.1) -
          (Complex.I / 2) • schwartzMul (ofRealSchwartz w.2.1) (conjSchwartz w.1) +
          (1 / 4 : ℂ) • schwartzMul (ofRealSchwartz w.2.2) (conjSchwartz w.1),
       (Complex.I / 4) •
          (schwartzMul w.1 w.1 - schwartzMul (conjSchwartz w.1) (conjSchwartz w.1)),
       (1 / 8 : ℂ) • (schwartzMul w.1 w.1 + schwartzMul (conjSchwartz w.1) (conjSchwartz w.1))⟩
      w := by
  refine (((hasVarGradAt_lieDerivHInv_flowDev_kgwH1 w).sub
    (hasVarGradAt_lieDerivHInv_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwH1 w)).congr
    fun u ↦ ?_).congr_grad ?_
  · rw [kgwG1_apply, homologicalGen_def, Finset.sum_range_succ, Finset.sum_range_one]
    simp [sub_eq_add_neg]
  · ext1
    · ext x; simp
    · ext x; simp
    · ext x; simp
    · ext x; simp; ring

@[simp] theorem varGradAt_kgwG1 (w : BirkhoffPhaseSpace E) :
    varGradAt kgwG1 w =
      ⟨-(Complex.I / 4) • Δ w.1 + (Complex.I / 2) • schwartzMul (ofRealSchwartz w.2.1) w.1 +
          (1 / 4 : ℂ) • schwartzMul (ofRealSchwartz w.2.2) w.1,
       (Complex.I / 4) • Δ (conjSchwartz w.1) -
          (Complex.I / 2) • schwartzMul (ofRealSchwartz w.2.1) (conjSchwartz w.1) +
          (1 / 4 : ℂ) • schwartzMul (ofRealSchwartz w.2.2) (conjSchwartz w.1),
       (Complex.I / 4) •
          (schwartzMul w.1 w.1 - schwartzMul (conjSchwartz w.1) (conjSchwartz w.1)),
       (1 / 8 : ℂ) • (schwartzMul w.1 w.1 + schwartzMul (conjSchwartz w.1) (conjSchwartz w.1))⟩ :=
  (hasVarGradAt_kgwG1 w).varGradAt_eq

/-- Reality of the variational gradient of `kgwG1` (`G_1` is a real-valued Hamiltonian
generator). -/
theorem isRealSymplecticGrad_varGradAt_kgwG1 (w : BirkhoffPhaseSpace E) :
    IsRealSymplecticGrad (varGradAt kgwG1 w) := by
  rw [varGradAt_kgwG1, isRealSymplecticGrad_def]
  refine ⟨?_, ?_, ?_⟩
  · have hI4 : star (-(Complex.I / 4)) = Complex.I / 4 := by simp [Complex.conj_I]; ring
    have hI2 : star (Complex.I / 2) = -(Complex.I / 2) := by simp [Complex.conj_I]; ring
    have h14 : star (1 / 4 : ℂ) = (1 / 4 : ℂ) := by simp
    rw [conjSchwartz_add, conjSchwartz_add, conjSchwartz_smul, conjSchwartz_smul,
      conjSchwartz_smul, conjSchwartz_laplacian, conjSchwartz_schwartzMul,
      conjSchwartz_schwartzMul, conjSchwartz_ofRealSchwartz, conjSchwartz_ofRealSchwartz,
      hI4, hI2, h14, sub_eq_add_neg, ← neg_smul]
  · intro x
    simp only [smul_apply, sub_apply, schwartzMul_apply, conjSchwartz_apply, smul_eq_mul]
    set z : ℂ := w.1 x
    simp only [Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.mul_re,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  · intro x
    simp only [smul_apply, add_apply, schwartzMul_apply, conjSchwartz_apply, smul_eq_mul]
    set z : ℂ := w.1 x
    simp only [Complex.mul_im, Complex.add_im, Complex.add_re, Complex.mul_re,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

end FirstOrderMain

end PolynomialPhiHelper

end Papers.arxiv_2504_20576
