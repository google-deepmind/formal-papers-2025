module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Weihs, Jingmin Sun, Zecheng Zhang,
   Hayden Schaeffer, "A Deep Learning Framework for Multi-Operator Learning: Architectures and
   Approximation Theory", arXiv:2510.25379 (v1), https://arxiv.org/abs/2510.25379. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25379.MultiOperatorScaling
public import Papers.arxiv_2510_25379.SingleOperatorUniform

/-!
# Finite-Basis Reconstruction and Fixed-ε Multi-Operator Scaling (Remark 3.18)

Formalizes the finite orthonormal-basis / stable linear reconstruction machinery (`Liu et al.,
Assumption 4`) and fixed-`ε` multi-operator ReLU scaling laws underlying `Remark 3.18`
(`L1379–1381`) of Weihs–Sun–Zhang–Schaeffer (`arXiv:2510.25379v1`) under standard Lean axioms. For
the single-iterated logarithmic and algebraic parameter-budget rates, see
`Papers.«arxiv-2510.25379».MultiOperatorRates`.

## Main declarations

- **Finite-basis linear reconstruction**:
  `basisReconstruct`, `basisReconstruct_def`, `basisReconstruct_apply`,
  `basisReconstruct_eq_of_orthonormal`, `basisReconstruct_sampleAtCenters_eq_of_collocation`,
  `basisReconstruct_mem_boundedCubeBall`, `supCubeDist_basisReconstruct_le`.
- **Finite-basis functional and multi-operator scaling**:
  `exists_finite_basis_functional_scaling_approx`, `exists_mno_scaling_approx_finite_basis_W`,
  `exists_mno_scaling_approx_finite_basis_WU`.
-/

public section

namespace Papers.arxiv_2510_25379

open MeasureTheory NeuralNetwork Set

/-! ### Section 1: Finite-Basis Reconstruction, Stability, and Functional Scaling -/

/-- Linear reconstruction `∑ m, z m * ψ m x` from discrete sensor coordinates `z ∈ ℝ^{n_c}`
along a reconstruction basis `ψ : Fin n_c → (EuclideanSpace ℝ (Fin d) → ℝ)`. -/
@[expose] noncomputable def basisReconstruct {d n_c : ℕ}
    (ψ : Fin n_c → (EuclideanSpace ℝ (Fin d) → ℝ))
    (z : EuclideanSpace ℝ (Fin n_c)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ m : Fin n_c, z m * ψ m x

lemma basisReconstruct_def {d n_c : ℕ}
    (ψ : Fin n_c → (EuclideanSpace ℝ (Fin d) → ℝ))
    (z : EuclideanSpace ℝ (Fin n_c)) (x : EuclideanSpace ℝ (Fin d)) :
    basisReconstruct ψ z x = ∑ m : Fin n_c, z m * ψ m x := by rfl

@[simp, grind =]
lemma basisReconstruct_apply {d n_c : ℕ}
    (ψ : Fin n_c → (EuclideanSpace ℝ (Fin d) → ℝ))
    (z : EuclideanSpace ℝ (Fin n_c)) (x : EuclideanSpace ℝ (Fin d)) :
    basisReconstruct ψ z x = ∑ m : Fin n_c, z m * ψ m x := by rfl

private lemma continuousOn_basisReconstruct {d n_c : ℕ} {γ : ℝ} (z : EuclideanSpace ℝ (Fin n_c))
    {ψ : Fin n_c → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hψ : ∀ m, ContinuousOn (ψ m) (hypercube d γ)) :
    ContinuousOn (basisReconstruct ψ z) (hypercube d γ) := by
  have hS : ∀ S : Finset (Fin n_c),
      ContinuousOn (fun x ↦ ∑ m ∈ S, z m * ψ m x) (hypercube d γ) := fun S ↦ by
    induction S using Finset.cons_induction with
    | empty => simp only [Finset.sum_empty]; exact continuousOn_const
    | cons m s _ ih =>
        simpa only [Finset.sum_cons] using (continuousOn_const.fun_mul (hψ m)).fun_add ih
  have hsum : basisReconstruct ψ z = fun x ↦ ∑ m ∈ Finset.univ, z m * ψ m x := by
    ext x; exact basisReconstruct_apply ψ z x
  rw [hsum]; exact hS Finset.univ

/-- Exact `L^2([-γ, γ]^d)` orthonormal-basis expansion: every element of `span(φ)` is recovered
pointwise by `basisReconstruct φ` applied to its `L^2` Fourier inner-product coefficients. -/
theorem basisReconstruct_eq_of_orthonormal {d n_c : ℕ} {γ : ℝ}
    {φ : Fin n_c → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hφ_cont : ∀ i, ContinuousOn (φ i) (hypercube d γ))
    (hφ_ortho : ∀ i j : Fin n_c,
      ∫ x in hypercube d γ, φ i x * φ j x = if i = j then 1 else 0)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : u ∈ Submodule.span ℝ (Set.range φ)) :
    let coeffs : EuclideanSpace ℝ (Fin n_c) :=
      WithLp.toLp 2 fun k ↦ ∫ x in hypercube d γ, u x * φ k x
    ∀ x, basisReconstruct φ coeffs x = u x := by
  intro coeffs x
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  have hu_eq : ∀ y, u y = ∑ j : Fin n_c, a j * φ j y := fun y ↦ by
    have := congrFun ha y; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have hcoeff : ∀ k : Fin n_c, coeffs k = a k := fun k ↦ by
    have hint : ∀ j ∈ (Finset.univ : Finset (Fin n_c)),
        IntegrableOn (fun y ↦ a j * (φ j y * φ k y)) (hypercube d γ) volume := fun j _ ↦
      ((continuousOn_const.mul ((hφ_cont j).mul (hφ_cont k))).integrableOn_compact
        (isCompact_hypercube d γ))
    change (∫ y in hypercube d γ, u y * φ k y) = a k
    simp_rw [hu_eq, Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ hint]
    simp_rw [integral_const_mul, hφ_ortho, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [basisReconstruct_apply, hu_eq x]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hcoeff k]

/-- Exact linear reconstruction on `span(φ)` from samples at unisolvent sensor points `y`
admitting a left inverse `B` to `(φ k (y m))` (`Assumption 4` of Liu et al.). -/
theorem basisReconstruct_sampleAtCenters_eq_of_collocation {d n_c : ℕ}
    {φ : Fin n_c → (EuclideanSpace ℝ (Fin d) → ℝ)}
    {y : Fin n_c → EuclideanSpace ℝ (Fin d)} (B : Matrix (Fin n_c) (Fin n_c) ℝ)
    (hB : ∀ j k : Fin n_c, (∑ m : Fin n_c, B j m * φ k (y m)) = if j = k then 1 else 0)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : u ∈ Submodule.span ℝ (Set.range φ)) :
    let ψ : Fin n_c → (EuclideanSpace ℝ (Fin d) → ℝ) := fun m x ↦ ∑ j : Fin n_c, B j m * φ j x
    ∀ x, basisReconstruct ψ (sampleAtCenters y u) x = u x := by
  intro ψ x
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  have hu_eq : ∀ z, u z = ∑ k : Fin n_c, a k * φ k z := fun z ↦ by
    have := congrFun ha z; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  rw [basisReconstruct_apply, hu_eq x]
  calc ∑ m : Fin n_c, sampleAtCenters y u m * ψ m x
      = ∑ m : Fin n_c, ∑ k : Fin n_c, ∑ j : Fin n_c,
          a k * (B j m * φ k (y m)) * φ j x := Finset.sum_congr rfl fun m _ ↦ by
        rw [sampleAtCenters_apply, hu_eq (y m), Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [ψ]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ j : Fin n_c, ∑ k : Fin n_c, a k * (∑ m : Fin n_c, B j m * φ k (y m)) * φ j x := by
        calc ∑ m : Fin n_c, ∑ k : Fin n_c, ∑ j : Fin n_c, a k * (B j m * φ k (y m)) * φ j x
            = ∑ k : Fin n_c, ∑ m : Fin n_c, ∑ j : Fin n_c,
                a k * (B j m * φ k (y m)) * φ j x := Finset.sum_comm
          _ = ∑ k : Fin n_c, ∑ j : Fin n_c, ∑ m : Fin n_c,
                a k * (B j m * φ k (y m)) * φ j x :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ j : Fin n_c, ∑ k : Fin n_c, ∑ m : Fin n_c,
                a k * (B j m * φ k (y m)) * φ j x := Finset.sum_comm
          _ = ∑ j : Fin n_c, ∑ k : Fin n_c,
                a k * (∑ m : Fin n_c, B j m * φ k (y m)) * φ j x :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                (Finset.sum_mul _ _ _).symm.trans (by rw [← Finset.mul_sum])
    _ = ∑ j : Fin n_c, a j * φ j x := Finset.sum_congr rfl fun j _ ↦ by
        simp_rw [hB j, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
        rw [Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]

/-- Stability boundedness: if `∑ m, |ψ m x| ≤ Λ` and `z ∈ hypercube n_c β`, then
`basisReconstruct ψ z ∈ BoundedCubeBall d γ (Λ * β)`. -/
theorem basisReconstruct_mem_boundedCubeBall {d n_c : ℕ} {γ β Λ : ℝ} (hβ : 0 ≤ β)
    {ψ : Fin n_c → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hψ_cont : ∀ m, ContinuousOn (ψ m) (hypercube d γ))
    (hψ_stab : ∀ x ∈ hypercube d γ, (∑ m : Fin n_c, |ψ m x|) ≤ Λ)
    {z : EuclideanSpace ℝ (Fin n_c)} (hz : z ∈ hypercube n_c β) :
    basisReconstruct ψ z ∈ BoundedCubeBall d γ (Λ * β) := by
  rw [mem_boundedCubeBall_iff]
  refine ⟨(continuousOn_basisReconstruct z hψ_cont).aestronglyMeasurable
    (isCompact_hypercube d γ).isClosed.measurableSet, fun x hx ↦ ?_⟩
  rw [basisReconstruct_apply]
  calc |∑ m : Fin n_c, z m * ψ m x|
      ≤ ∑ m : Fin n_c, |z m| * |ψ m x| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ abs_mul _ _)
    _ ≤ ∑ m : Fin n_c, β * |ψ m x| := Finset.sum_le_sum fun m _ ↦
        mul_le_mul_of_nonneg_right (abs_le.mpr (mem_hypercube_iff.mp hz m)) (abs_nonneg _)
    _ = β * ∑ m : Fin n_c, |ψ m x| := (Finset.mul_sum _ _ _).symm
    _ ≤ Λ * β := (mul_le_mul_of_nonneg_left (hψ_stab x hx) hβ).trans_eq (mul_comm _ _)

/-- Stability Lipschitz bound: `supCubeDist d γ (basisReconstruct ψ z₁) (basisReconstruct ψ z₂)
≤ Λ * ‖z₁ - z₂‖` whenever `∑ m, |ψ m x| ≤ Λ` on `hypercube d γ`. -/
theorem supCubeDist_basisReconstruct_le {d n_c : ℕ} {γ Λ : ℝ} (hγ : 0 ≤ γ)
    {ψ : Fin n_c → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hψ_stab : ∀ x ∈ hypercube d γ, (∑ m : Fin n_c, |ψ m x|) ≤ Λ)
    (z₁ z₂ : EuclideanSpace ℝ (Fin n_c)) :
    supCubeDist d γ (basisReconstruct ψ z₁) (basisReconstruct ψ z₂) ≤ Λ * ‖z₁ - z₂‖ := by
  have hcoord : ∀ m : Fin n_c, |z₁ m - z₂ m| ≤ ‖z₁ - z₂‖ := fun m ↦ by
    have hsq : |z₁ m - z₂ m| ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm := Finset.single_le_sum (f := fun k : Fin n_c ↦ ‖(z₁ - z₂) k‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m)
      simpa only [PiLp.sub_apply, Real.norm_eq_abs] using hterm
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  refine supCubeDist_le hγ fun x hx ↦ ?_
  rw [basisReconstruct_apply, basisReconstruct_apply, ← Finset.sum_sub_distrib]
  calc |∑ m : Fin n_c, (z₁ m * ψ m x - z₂ m * ψ m x)|
      ≤ ∑ m : Fin n_c, |z₁ m * ψ m x - z₂ m * ψ m x| :=
        Finset.abs_sum_le_sum_abs (fun m ↦ z₁ m * ψ m x - z₂ m * ψ m x) Finset.univ
    _ = ∑ m : Fin n_c, |z₁ m - z₂ m| * |ψ m x| :=
        Finset.sum_congr rfl fun m _ ↦ by rw [← sub_mul, abs_mul]
    _ ≤ ∑ m : Fin n_c, ‖z₁ - z₂‖ * |ψ m x| :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right (hcoord m) (abs_nonneg _)
    _ = ‖z₁ - z₂‖ * ∑ m : Fin n_c, |ψ m x| := (Finset.mul_sum _ _ _).symm
    _ ≤ Λ * ‖z₁ - z₂‖ :=
        (mul_le_mul_of_nonneg_left (hψ_stab x hx) (norm_nonneg _)).trans_eq (mul_comm _ _)

private lemma mem_boundedCubeBall_of_reconstruct {d n_c : ℕ} {γ β β' : ℝ} (hβ : β ≤ β')
    {c : Fin n_c → EuclideanSpace ℝ (Fin d)} {ψ : Fin n_c → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hψ_cont : ∀ m, ContinuousOn (ψ m) (hypercube d γ))
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_bdd : ∀ x ∈ hypercube d γ, |u x| ≤ β)
    (hu_rec : ∀ x ∈ hypercube d γ, u x = basisReconstruct ψ (sampleAtCenters c u) x) :
    u ∈ BoundedCubeBall d γ β' := by
  rw [mem_boundedCubeBall_iff]
  have hc : ContinuousOn u (hypercube d γ) :=
    (continuousOn_basisReconstruct (sampleAtCenters c u) hψ_cont).congr (fun x hx ↦ hu_rec x hx)
  exact ⟨hc.aestronglyMeasurable (isCompact_hypercube d γ).isClosed.measurableSet,
    fun x hx ↦ (hu_bdd x hx).trans hβ⟩

/-- Functional scaling law on a fixed finite-dimensional function space with stable linear
reconstruction grid `(c, ψ)` of dimension `n_c` independent of `ε`. -/
theorem exists_finite_basis_functional_scaling_approx {β_U Λ L_f : ℝ}
    (hβ_U : 0 < β_U) (hΛ : 0 < Λ) (hL_f : 0 < L_f) :
    ∃ C_grid C_L C_K C_κ : ℝ, 0 < C_grid ∧ 0 < C_L ∧ 0 < C_K ∧ 0 < C_κ ∧
      ∀ {d_U n_c : ℕ}, 1 ≤ n_c → ∀ {γ_U : ℝ}, 0 ≤ γ_U →
        ∀ {c : Fin n_c → EuclideanSpace ℝ (Fin d_U)}
          {ψ : Fin n_c → (EuclideanSpace ℝ (Fin d_U) → ℝ)},
          (∀ m, c m ∈ hypercube d_U γ_U) → (∀ m, ContinuousOn (ψ m) (hypercube d_U γ_U)) →
          (∀ x ∈ hypercube d_U γ_U, (∑ m : Fin n_c, |ψ m x|) ≤ Λ) →
          ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 → let P := max 2 ⌈C_grid * Real.sqrt n_c / ε⌉₊
            ∃ (L K : ℕ) (κ : ℝ) (l : Fin (P ^ n_c) → EuclideanSpace ℝ (Fin n_c) → ℝ)
              (u_k : Fin (P ^ n_c) → (EuclideanSpace ℝ (Fin d_U) → ℝ)),
              (L : ℝ) ≤ C_L * ((n_c : ℝ) ^ 2 * Real.log n_c + (n_c : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
              (K : ℝ) ≤ C_K * ((n_c : ℝ) ^ 2 * Real.log n_c + (n_c : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
              κ ≤ C_κ * (n_c : ℝ) ^ ((n_c : ℝ) / 2 + 1) * ε ^ (-(n_c : ℝ) - 1) ∧
              InReluClass (hypercube n_c β_U) L (2 * n_c) K κ 1 l ∧
              (∀ p z, 0 ≤ l p z ∧ l p z ≤ 1) ∧
              (∀ z ∈ hypercube n_c β_U, (∑ p : Fin (P ^ n_c), l p z) = 1) ∧
              (∀ p, u_k p ∈ BoundedCubeBall d_U γ_U (max β_U (Λ * β_U))) ∧
              ∀ {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)},
                (∀ u ∈ U, ∀ x ∈ hypercube d_U γ_U, |u x| ≤ β_U) →
                (∀ u ∈ U, ∀ x ∈ hypercube d_U γ_U,
                  u x = basisReconstruct ψ (sampleAtCenters c u) x) →
                ∀ f : (EuclideanSpace ℝ (Fin d_U) → ℝ) → ℝ,
                  (∀ u₁ ∈ BoundedCubeBall d_U γ_U (max β_U (Λ * β_U)),
                    ∀ u₂ ∈ BoundedCubeBall d_U γ_U (max β_U (Λ * β_U)),
                      |f u₁ - f u₂| ≤ L_f * supCubeDist d_U γ_U u₁ u₂) →
                  ∀ u ∈ U,
                    |f u - ∑ p : Fin (P ^ n_c), f (u_k p) * l p (sampleAtCenters c u)| ≤ ε := by
  obtain ⟨C_grid, C_L, C_K, C_κ, hCg, hCL, hCK, hCκ, hmain⟩ :=
    exists_relu_lipschitz_grid_approx_small_eps hβ_U (mul_pos hL_f hΛ)
  refine ⟨C_grid, C_L, C_K, C_κ, hCg, hCL, hCK, hCκ, ?_⟩
  intro d_U n_c hn_c γ_U hγ_U c ψ hc_mem hψ_cont hψ_stab ε hε hε_half P
  obtain ⟨L, K, κ, l, hL, hK, hκ, hl_class, hl_bdd, hl_sum, happr⟩ := hmain hn_c hε hε_half
  let β' := max β_U (Λ * β_U)
  let u_k : Fin (P ^ n_c) → (EuclideanSpace ℝ (Fin d_U) → ℝ) :=
    fun p ↦ basisReconstruct ψ (uniformGridPoint n_c β_U P p)
  have hmem_ball : ∀ z ∈ hypercube n_c β_U, basisReconstruct ψ z ∈ BoundedCubeBall d_U γ_U β' :=
    fun z hz ↦ by
      have h1 := basisReconstruct_mem_boundedCubeBall hβ_U.le hψ_cont hψ_stab hz
      rw [mem_boundedCubeBall_iff] at h1 ⊢
      exact ⟨h1.1, fun x hx ↦ (h1.2 x hx).trans (le_max_right _ _)⟩
  refine ⟨L, K, κ, l, u_k, hL, hK, hκ, hl_class, hl_bdd, hl_sum,
    fun p ↦ hmem_ball _ (uniformGridPoint_mem_hypercube hβ_U.le p), ?_⟩
  intro U hU_bdd hU_rec f hf u hu
  have hu_samp_mem : sampleAtCenters c u ∈ hypercube n_c β_U := mem_hypercube_iff.mpr fun m ↦ by
    rw [sampleAtCenters_apply]; exact abs_le.mp (hU_bdd u hu (c m) (hc_mem m))
  have hu_ball : u ∈ BoundedCubeBall d_U γ_U β' :=
    mem_boundedCubeBall_of_reconstruct (le_max_left _ _) hψ_cont (hU_bdd u hu) (hU_rec u hu)
  have hdist0 : supCubeDist d_U γ_U u (basisReconstruct ψ (sampleAtCenters c u)) = 0 :=
    le_antisymm (supCubeDist_le hγ_U fun x hx ↦ by rw [hU_rec u hu x hx, sub_self, abs_zero])
      (supCubeDist_nonneg _ _)
  have hfu_eq : f u = f (basisReconstruct ψ (sampleAtCenters c u)) := by
    have hdiff := hf u hu_ball _ (hmem_ball _ hu_samp_mem); rw [hdist0, mul_zero] at hdiff
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hdiff (abs_nonneg _)))
  have hlip : ∀ z₁ ∈ hypercube n_c β_U, ∀ z₂ ∈ hypercube n_c β_U,
      |f (basisReconstruct ψ z₁) - f (basisReconstruct ψ z₂)| ≤ (L_f * Λ) * ‖z₁ - z₂‖ :=
    fun z₁ hz₁ z₂ hz₂ ↦ (hf _ (hmem_ball z₁ hz₁) _ (hmem_ball z₂ hz₂)).trans
      ((mul_le_mul_of_nonneg_left (supCubeDist_basisReconstruct_le hγ_U hψ_stab z₁ z₂)
        hL_f.le).trans_eq (by ring))
  simpa only [u_k, hfu_eq] using happr (fun z ↦ f (basisReconstruct ψ z)) hlip _ hu_samp_mem

/-! ### Section 2: Private Scaling and Error-Combination Helpers -/

private lemma rpow_neg_add_one_basis {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ε ^ (-a - 1) = (ε⁻¹) ^ (a + 1) := by
  rw [Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]; congr 1; ring

private lemma ceil_max_le_basis {A ε : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    ((max 2 ⌈A / ε⌉₊ : ℕ) : ℝ) ≤ (A + 1) * ε⁻¹ := by
  have hinv2 : (2 : ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith only [hε_half])
  have hceil : (⌈A / ε⌉₊ : ℝ) ≤ A * ε⁻¹ + 1 := by
    simpa [div_eq_mul_inv] using (Nat.ceil_lt_add_one (by positivity : 0 ≤ A / ε)).le
  push_cast
  exact max_le (by nlinarith only [hA, hinv2]) (by linarith only [hceil, hinv2])

private lemma half_eps_log_le_basis {ε : ℝ} (hε : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    Real.log ((ε / 2)⁻¹) ≤ 2 * Real.log (ε⁻¹) := by
  have hinv2 : (2 : ℝ) ≤ ε⁻¹ := (le_inv_comm₀ (by norm_num) hε).mpr (by linarith only [hε_half])
  rw [show (ε / 2)⁻¹ = 2 * ε⁻¹ by ring, Real.log_mul (by norm_num) (inv_ne_zero hε.ne')]
  linarith [Real.log_le_log (by norm_num) hinv2]

private lemma weighted_sum_approx_err_basis {M : ℕ} (hM : 1 ≤ M) {target err : ℝ}
    {f g w : Fin M → ℝ} (hw : ∀ i, |w i| ≤ 1) (h1 : |target - ∑ i, f i * w i| ≤ err / 2)
    (h2 : ∀ i, |f i - g i| ≤ err / (2 * (M : ℝ))) : |target - ∑ i, g i * w i| ≤ err := by
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hsum : |∑ i, f i * w i - ∑ i, g i * w i| ≤ err / 2 := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ i, (f i * w i - g i * w i)| ≤ ∑ i, |(f i - g i) * w i| := by
          simpa only [sub_mul] using Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin M, (err / (2 * (M : ℝ))) * 1 := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul (h2 i) (hw i) (abs_nonneg _)
            (le_trans (abs_nonneg _) (h2 i))
      _ = err / 2 := by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp
  linarith [h1, abs_sub_le target (∑ i, f i * w i) (∑ i, g i * w i)]

private lemma eval_lip_on_ball_basis {d_U d_V : ℕ} {γ_U γ_V β_U β_V L_V L_G r : ℝ}
    (hγ_U : 0 < γ_U) (hL_G : 0 < L_G) (hr : 1 ≤ r)
    {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)} (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {G : (EuclideanSpace ℝ (Fin d_U) → ℝ) → (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hGV : ∀ u ∈ BoundedCubeBall d_U γ_U β_U, G u ∈ V)
    (hG_lip : ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
      supCubeDist d_V γ_V (G u₁) (G u₂) ≤ L_G * lpCubeDist d_U γ_U r u₁ u₂)
    {x : EuclideanSpace ℝ (Fin d_V)} (hx : x ∈ hypercube d_V γ_V) :
    ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
      |G u₁ x - G u₂ x| ≤ (L_G * ((2 * γ_U) ^ d_U) ^ (1 / r)) * supCubeDist d_U γ_U u₁ u₂ := by
  intro u₁ hu₁ u₂ hu₂
  have hbdd : ∀ y ∈ hypercube d_V γ_V, |G u₁ y - G u₂ y| ≤ 2 * β_V := fun y hy ↦ by
    linarith [abs_sub (G u₁ y) (G u₂ y),
      (isLipschitzBoundedSet_iff.mp hV).2 (G u₁) (hGV u₁ hu₁) y hy,
      (isLipschitzBoundedSet_iff.mp hV).2 (G u₂) (hGV u₂ hu₂) y hy]
  calc |G u₁ x - G u₂ x| ≤ supCubeDist d_V γ_V (G u₁) (G u₂) := le_supCubeDist hbdd hx
    _ ≤ L_G * lpCubeDist d_U γ_U r u₁ u₂ := hG_lip u₁ hu₁ u₂ hu₂
    _ ≤ L_G * (((2 * γ_U) ^ d_U) ^ (1 / r) * supCubeDist d_U γ_U u₁ u₂) :=
        mul_le_mul_of_nonneg_left (lpCubeDist_le_meas_mul_supCubeDist hγ_U.le hr hu₁ hu₂) hL_G.le
    _ = _ := by ring

private lemma mno_triple_err_basis {d_W d_U d_V n_cW n_cU P N H : ℕ}
    {γ_W γ_U γ_V β_W' β_U' β_V L_V L_G L_calG r_G r_calG ε : ℝ}
    (hγ_W : 0 < γ_W) (hγ_U : 0 < γ_U) (hγ_V : 0 < γ_V)
    (hL_G : 0 < L_G) (hL_calG : 0 < L_calG) (hr_G : 1 ≤ r_G) (hr_calG : 1 ≤ r_calG)
    (hP1 : 1 ≤ P) (hN1 : 1 ≤ N)
    {W : Set (EuclideanSpace ℝ (Fin d_W) → ℝ)} {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)}
    {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)} (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {G : (EuclideanSpace ℝ (Fin d_W) → ℝ) → (EuclideanSpace ℝ (Fin d_U) → ℝ) →
      (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hG_range : ∀ α ∈ BoundedCubeBall d_W γ_W β_W',
      (∀ u ∈ BoundedCubeBall d_U γ_U β_U', G α u ∈ V) ∧
      ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U', ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U',
        supCubeDist d_V γ_V (G α u₁) (G α u₂) ≤ L_calG * lpCubeDist d_U γ_U r_calG u₁ u₂)
    (hG_lip : ∀ α₁ ∈ BoundedCubeBall d_W γ_W β_W', ∀ α₂ ∈ BoundedCubeBall d_W γ_W β_W',
      ∀ u ∈ BoundedCubeBall d_U γ_U β_U',
        supCubeDist d_V γ_V (G α₁ u) (G α₂ u) ≤ L_G * lpCubeDist d_W γ_W r_G α₁ α₂)
    (hU_sub : ∀ u ∈ U, u ∈ BoundedCubeBall d_U γ_U β_U')
    (y : Fin n_cW → EuclideanSpace ℝ (Fin d_W)) (c : Fin n_cU → EuclideanSpace ℝ (Fin d_U))
    (l : Fin (P ^ n_cW) → (EuclideanSpace ℝ (Fin n_cW) → ℝ))
    (α_p : Fin (P ^ n_cW) → (EuclideanSpace ℝ (Fin d_W) → ℝ))
    (τ : Fin (N ^ d_V) → (EuclideanSpace ℝ (Fin d_V) → ℝ))
    (b : Fin (H ^ n_cU) → (EuclideanSpace ℝ (Fin n_cU) → ℝ))
    (u_k : Fin (H ^ n_cU) → (EuclideanSpace ℝ (Fin d_U) → ℝ))
    (hαp : ∀ p, α_p p ∈ BoundedCubeBall d_W γ_W β_W') (hl_bdd : ∀ p z, 0 ≤ l p z ∧ l p z ≤ 1)
    (hW_appr : ∀ f : (EuclideanSpace ℝ (Fin d_W) → ℝ) → ℝ,
      (∀ α₁ ∈ BoundedCubeBall d_W γ_W β_W', ∀ α₂ ∈ BoundedCubeBall d_W γ_W β_W',
        |f α₁ - f α₂| ≤ (L_G * ((2 * γ_W) ^ d_W) ^ (1 / r_G)) * supCubeDist d_W γ_W α₁ α₂) →
      ∀ α ∈ W, |f α - ∑ p, f (α_p p) * l p (sampleAtCenters y α)| ≤ ε / 2)
    (hτ_bdd : ∀ ℓ x, 0 ≤ τ ℓ x ∧ τ ℓ x ≤ 1)
    (hτ_appr : ∀ v ∈ V, ∀ x ∈ hypercube d_V γ_V,
      |v x - ∑ ℓ, v (uniformGridPoint d_V γ_V N ℓ) * τ ℓ x| ≤ (ε / (2 * (P : ℝ) ^ n_cW)) / 2)
    (hU_appr : ∀ f : (EuclideanSpace ℝ (Fin d_U) → ℝ) → ℝ,
      (∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U', ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U',
        |f u₁ - f u₂| ≤ (L_calG * ((2 * γ_U) ^ d_U) ^ (1 / r_calG)) * supCubeDist d_U γ_U u₁ u₂) →
      ∀ u ∈ U, |f u - ∑ k, f (u_k k) * b k (sampleAtCenters c u)| ≤
        (ε / (2 * (P : ℝ) ^ n_cW)) / (2 * (N : ℝ) ^ d_V)) (hε : 0 ≤ ε) :
    (∀ α ∈ W, ∀ u ∈ U,
      supCubeDist d_V γ_V (G α u)
        (fun x ↦ ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ d_V),
          G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
            l p (sampleAtCenters y α) * b k (sampleAtCenters c u) * τ ℓ x) ≤ ε ∧
      ∀ x ∈ hypercube d_V γ_V,
        |G α u x - ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ d_V),
          G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
            l p (sampleAtCenters y α) * b k (sampleAtCenters c u) * τ ℓ x| ≤ ε) ∧
    sSup (Set.range fun q : W × U × hypercube d_V γ_V ↦
      |G q.1.1 q.2.1.1 q.2.2.1 -
        ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ d_V),
          G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
            l p (sampleAtCenters y q.1.1) * b k (sampleAtCenters c q.2.1.1) *
            τ ℓ q.2.2.1|) ≤ ε := by
  have hpt : ∀ α ∈ W, ∀ u ∈ U, ∀ x ∈ hypercube d_V γ_V,
      |G α u x - ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ d_V),
        G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
          l p (sampleAtCenters y α) * b k (sampleAtCenters c u) * τ ℓ x| ≤ ε := by
    intro α hα u hu x hx
    have hu_ball := hU_sub u hu
    have hs1 : |G α u x - ∑ p, G (α_p p) u x * l p (sampleAtCenters y α)| ≤ ε / 2 :=
      hW_appr (fun α' ↦ G α' u x) (eval_lip_on_ball_basis hγ_W hL_G hr_G hV
        (fun α' hα' ↦ (hG_range α' hα').1 u hu_ball)
        (fun α₁ h₁ α₂ h₂ ↦ hG_lip α₁ h₁ α₂ h₂ u hu_ball) hx) α hα
    have hs2 : ∀ p, |G (α_p p) u x - ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ d_V),
        G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
          b k (sampleAtCenters c u) * τ ℓ x| ≤ ε / (2 * ((P ^ n_cW : ℕ) : ℝ)) := fun p ↦ by
      rw [Nat.cast_pow, Finset.sum_comm]; simp_rw [← Finset.sum_mul]
      refine weighted_sum_approx_err_basis (Nat.one_le_pow d_V N hN1)
        (fun ℓ ↦ abs_le.mpr ⟨by linarith [(hτ_bdd ℓ x).1], (hτ_bdd ℓ x).2⟩)
        (hτ_appr _ ((hG_range (α_p p) (hαp p)).1 u hu_ball) x hx) fun ℓ ↦ ?_
      rw [Nat.cast_pow]
      exact hU_appr (fun w ↦ G (α_p p) w (uniformGridPoint d_V γ_V N ℓ))
        (eval_lip_on_ball_basis hγ_U hL_calG hr_calG hV (hG_range (α_p p) (hαp p)).1
          (hG_range (α_p p) (hαp p)).2 (uniformGridPoint_mem_hypercube hγ_V.le ℓ)) u hu
    have hsum_eq : (∑ p, ∑ k, ∑ ℓ, G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
          l p (sampleAtCenters y α) * b k (sampleAtCenters c u) * τ ℓ x) =
        ∑ p, (∑ k, ∑ ℓ, G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
          b k (sampleAtCenters c u) * τ ℓ x) * l p (sampleAtCenters y α) :=
      Finset.sum_congr rfl fun p _ ↦ by
        simp_rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ by ring
    rw [hsum_eq]; exact weighted_sum_approx_err_basis (Nat.one_le_pow n_cW P hP1)
      (fun p ↦ abs_le.mpr ⟨by linarith [(hl_bdd p (sampleAtCenters y α)).1],
        (hl_bdd p (sampleAtCenters y α)).2⟩) hs1 hs2
  refine ⟨fun α hα u hu ↦ ⟨supCubeDist_le hγ_V.le (hpt α hα u hu), hpt α hα u hu⟩,
    Real.sSup_le ?_ hε⟩
  rintro _ ⟨⟨α, u, x⟩, rfl⟩; exact hpt α.1 α.2 u.1 u.2 x.1 x.2

/-! ### Section 3: Fixed-ε Finite-Basis Multi-Operator Scaling Laws -/

/-- Fixed-`ε` quantitative multi-operator ReLU scaling law when the parameter space `W` admits a
stable linear reconstruction grid `(y, ψ_W)` of fixed dimension `n_cW` independent of `ε`, while
`U` and `V` are general Lipschitz-bounded function spaces. -/
theorem exists_mno_scaling_approx_finite_basis_W {d_W d_U d_V n_cW : ℕ}
    (hd_V : 1 ≤ d_V) (hn_cW : 1 ≤ n_cW)
    {γ_W γ_U γ_V β_W β_U β_V L_U L_V Λ_W L_G L_calG r_G r_calG : ℝ}
    (hγ_W : 0 < γ_W) (hγ_U : 0 < γ_U) (hγ_V : 0 < γ_V)
    (hβ_W : 0 < β_W) (hβ_U : 0 < β_U)
    (hL_U : 0 < L_U) (hL_V : 0 < L_V) (hΛ_W : 0 < Λ_W)
    (hL_G : 0 < L_G) (hL_calG : 0 < L_calG) (hr_G : 1 ≤ r_G) (hr_calG : 1 ≤ r_calG)
    {y : Fin n_cW → EuclideanSpace ℝ (Fin d_W)}
    {ψ_W : Fin n_cW → (EuclideanSpace ℝ (Fin d_W) → ℝ)}
    (hy_mem : ∀ m, y m ∈ hypercube d_W γ_W)
    (hψW_cont : ∀ m, ContinuousOn (ψ_W m) (hypercube d_W γ_W))
    (hψW_stab : ∀ α_x ∈ hypercube d_W γ_W, (∑ m : Fin n_cW, |ψ_W m α_x|) ≤ Λ_W)
    {W : Set (EuclideanSpace ℝ (Fin d_W) → ℝ)}
    (hW_bdd : ∀ α ∈ W, ∀ α_x ∈ hypercube d_W γ_W, |α α_x| ≤ β_W)
    (hW_rec : ∀ α ∈ W, ∀ α_x ∈ hypercube d_W γ_W,
      α α_x = basisReconstruct ψ_W (sampleAtCenters y α) α_x)
    {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)} (hU : IsLipschitzBoundedSet d_U γ_U L_U β_U U)
    {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)} (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {G : (EuclideanSpace ℝ (Fin d_W) → ℝ) → (EuclideanSpace ℝ (Fin d_U) → ℝ) →
      (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hG_range : ∀ α ∈ BoundedCubeBall d_W γ_W (max β_W (Λ_W * β_W)),
      (∀ u ∈ BoundedCubeBall d_U γ_U β_U, G α u ∈ V) ∧
      ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
        supCubeDist d_V γ_V (G α u₁) (G α u₂) ≤ L_calG * lpCubeDist d_U γ_U r_calG u₁ u₂)
    (hG_lip : ∀ α₁ ∈ BoundedCubeBall d_W γ_W (max β_W (Λ_W * β_W)),
      ∀ α₂ ∈ BoundedCubeBall d_W γ_W (max β_W (Λ_W * β_W)),
      ∀ u ∈ BoundedCubeBall d_U γ_U β_U,
        supCubeDist d_V γ_V (G α₁ u) (G α₂ u) ≤ L_G * lpCubeDist d_W γ_W r_G α₁ α₂) :
    ∃ C_V C_δ C' C_gridW C_K1 C_K2 C_K3 : ℝ,
      0 < C_V ∧ 0 < C_δ ∧ 0 < C' ∧ 0 < C_gridW ∧ 0 < C_K1 ∧ 0 < C_K2 ∧ 0 < C_K3 ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        let P := max 2 ⌈C_gridW * Real.sqrt n_cW / (ε / 2)⌉₊
        let ε₁ := ε / (2 * (P : ℝ) ^ n_cW)
        let N := max 2 ⌈C_V * Real.sqrt d_V / (ε₁ / 2)⌉₊
        let M_N := 2 * C_V * Real.sqrt d_V + 1
        let δ := C_δ * ε₁ ^ (d_V + 1)
        ∀ {n_cU : ℕ} (c : Fin n_cU → EuclideanSpace ℝ (Fin d_U)),
          (∀ m, c m ∈ hypercube d_U γ_U) →
          (∀ u_x ∈ hypercube d_U γ_U, ∃ m : Fin n_cU, u_x ∈ Metric.ball (c m) δ) →
          let H := max 2 ⌈C' * Real.sqrt n_cU / (ε₁ / (2 * (N : ℝ) ^ d_V))⌉₊
          ∃ (L_1 K_1 : ℕ) (κ_1 : ℝ) (τ : Fin (N ^ d_V) → EuclideanSpace ℝ (Fin d_V) → ℝ)
            (L_2 K_2 : ℕ) (κ_2 : ℝ) (b : Fin (H ^ n_cU) → EuclideanSpace ℝ (Fin n_cU) → ℝ)
            (u_k : Fin (H ^ n_cU) → EuclideanSpace ℝ (Fin d_U) → ℝ)
            (L_3 K_3 : ℕ) (κ_3 : ℝ) (l : Fin (P ^ n_cW) → EuclideanSpace ℝ (Fin n_cW) → ℝ)
            (α_p : Fin (P ^ n_cW) → EuclideanSpace ℝ (Fin d_W) → ℝ),
            (P : ℝ) ≤ (2 * C_gridW * Real.sqrt n_cW + 1) * ε⁻¹ ∧
            (N : ℝ) ≤ M_N * ε₁⁻¹ ∧
            (H : ℝ) ≤ (2 * C' * M_N ^ d_V + 1) * Real.sqrt n_cU * ε₁ ^ (-(d_V : ℝ) - 1) ∧
            (K_1 : ℝ) ≤ C_K1 * ((d_V : ℝ) ^ 2 * Real.log d_V + (d_V : ℝ) ^ 2 * Real.log (ε₁⁻¹)) ∧
            (K_2 : ℝ) ≤ C_K2 * ((n_cU : ℝ) ^ 2 * Real.log n_cU +
              (n_cU : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (ε₁⁻¹) +
              (n_cU : ℝ) ^ 2 * Real.log (2 * M_N ^ d_V)) ∧
            (K_3 : ℝ) ≤ 2 * C_K3 * ((n_cW : ℝ) ^ 2 * Real.log n_cW +
              (n_cW : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
            InReluClass (hypercube d_V γ_V) L_1 (2 * d_V) K_1 κ_1 1 τ ∧
            InReluClass (hypercube n_cU β_U) L_2 (2 * n_cU) K_2 κ_2 1 b ∧
            InReluClass (hypercube n_cW β_W) L_3 (2 * n_cW) K_3 κ_3 1 l ∧
            (∀ k, u_k k ∈ BoundedCubeBall d_U γ_U β_U) ∧
            (∀ p, α_p p ∈ BoundedCubeBall d_W γ_W (max β_W (Λ_W * β_W))) ∧
            (∀ α ∈ W, ∀ u ∈ U, supCubeDist d_V γ_V (G α u)
                (fun x ↦ ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ d_V),
                  G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
                    l p (sampleAtCenters y α) * b k (sampleAtCenters c u) * τ ℓ x) ≤ ε ∧
              ∀ x ∈ hypercube d_V γ_V, |G α u x - ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU),
                ∑ ℓ : Fin (N ^ d_V), G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
                  l p (sampleAtCenters y α) * b k (sampleAtCenters c u) * τ ℓ x| ≤ ε) ∧
            sSup (Set.range fun q : W × U × hypercube d_V γ_V ↦ |G q.1.1 q.2.1.1 q.2.2.1 -
              ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ d_V),
                G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
                  l p (sampleAtCenters y q.1.1) * b k (sampleAtCenters c q.2.1.1) *
                  τ ℓ q.2.2.1|) ≤ ε := by
  obtain ⟨C_V, _, C_K1_0, _, hCV, _, hCK1_0, _, hV_approx⟩ :=
    exists_function_scaling_approx hγ_V hL_V
  set L_fU : ℝ := L_calG * ((2 * γ_U) ^ d_U) ^ (1 / r_calG)
  set L_fW : ℝ := L_G * ((2 * γ_W) ^ d_W) ^ (1 / r_G)
  obtain ⟨C', _, C_K2_0, _, hC', _, hCK2_0, _, hU_approx⟩ :=
    exists_functional_scaling_approx hβ_U (by positivity : 0 < L_fU)
  obtain ⟨C_gridW, _, C_K3_0, _, hCgW, _, hCK3_0, _, hW_approx⟩ :=
    exists_finite_basis_functional_scaling_approx hβ_W hΛ_W (by positivity : 0 < L_fW)
  set M_N0 : ℝ := 2 * C_V * Real.sqrt d_V + 1
  set C_δ : ℝ := 1 / (4 * L_fU * L_U * M_N0 ^ d_V)
  refine ⟨C_V, C_δ, C', C_gridW, 2 * C_K1_0, C_K2_0, C_K3_0,
    hCV, by positivity, hC', hCgW, by positivity, hCK2_0, hCK3_0, ?_⟩
  intro ε hε hε_half P ε₁ N M_N δ n_cU c hc_mem hc_cov H
  have hP1 : 1 ≤ P := le_trans (by decide) (le_max_left 2 _)
  have hP_pow1 : (1 : ℝ) ≤ (P : ℝ) ^ n_cW := one_le_pow₀ (by exact_mod_cast hP1)
  have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; positivity
  have hε₁_half : ε₁ ≤ 1 / 2 :=
    (div_le_iff₀ (by positivity)).mpr (by change ε ≤ _; nlinarith only [hε_half, hP_pow1])
  have hN1 : 1 ≤ N := le_trans (by decide) (le_max_left 2 _)
  have hN_pow1 : (1 : ℝ) ≤ (N : ℝ) ^ d_V := one_le_pow₀ (by exact_mod_cast hN1)
  set ε₂ : ℝ := ε₁ / (2 * (N : ℝ) ^ d_V)
  have hε₂_pos : 0 < ε₂ := by dsimp [ε₂]; positivity
  have hε₂_half : ε₂ ≤ 1 / 2 :=
    (div_le_iff₀ (by positivity)).mpr (by change ε₁ ≤ _; nlinarith only [hε₁_half, hN_pow1])
  have hncU1 : 1 ≤ n_cU := by
    obtain ⟨x₀, hx₀⟩ := nonempty_hypercube d_U hγ_U.le; exact Fin.pos (hc_cov x₀ hx₀).choose
  obtain ⟨L_3, K_3, κ_3, l, α_p, _, hK3, _, hl_class, hl_bdd, _, hαp, hfW_appr⟩ :=
    hW_approx hn_cW hγ_W.le hy_mem hψW_cont hψW_stab (half_pos hε) (by linarith)
  obtain ⟨L_1, K_1, κ_1, τ, _, hK1, _, hτ_class, hτ_bdd, _, hτ_appr⟩ :=
    hV_approx hd_V (half_pos hε₁_pos) (by linarith)
  have hP_le : (P : ℝ) ≤ (2 * C_gridW * Real.sqrt n_cW + 1) * ε⁻¹ := by
    simpa only [P, show C_gridW * Real.sqrt n_cW / (ε / 2) =
        2 * C_gridW * Real.sqrt n_cW / ε by ring]
      using ceil_max_le_basis (by positivity : 0 ≤ 2 * C_gridW * Real.sqrt n_cW) hε hε_half
  have hN_le : (N : ℝ) ≤ M_N * ε₁⁻¹ := by
    simpa only [N, M_N, show C_V * Real.sqrt d_V / (ε₁ / 2) = 2 * C_V * Real.sqrt d_V / ε₁ by ring]
      using ceil_max_le_basis (by positivity : 0 ≤ 2 * C_V * Real.sqrt d_V) hε₁_pos hε₁_half
  have hδ_le : δ ≤ (1 / (2 * L_fU * L_U)) * ε₂ := by
    have hpowN : (N : ℝ) ^ d_V ≤ M_N ^ d_V * (ε₁⁻¹) ^ d_V :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le d_V).trans_eq (mul_pow _ _ _)
    have he1 : ε₁ ^ (d_V + 1) * (2 * (N : ℝ) ^ d_V) ≤ ε₁ * (2 * M_N ^ d_V) := calc
      ε₁ ^ (d_V + 1) * (2 * (N : ℝ) ^ d_V)
          ≤ ε₁ ^ (d_V + 1) * (2 * (M_N ^ d_V * (ε₁⁻¹) ^ d_V)) := by gcongr
        _ = ε₁ * (2 * M_N ^ d_V) * (ε₁ * ε₁⁻¹) ^ d_V := by rw [pow_succ', mul_pow]; ring
        _ = ε₁ * (2 * M_N ^ d_V) := by rw [mul_inv_cancel₀ hε₁_pos.ne', one_pow, mul_one]
    have he2 : ε₁ ^ (d_V + 1) / (2 * M_N ^ d_V) ≤ ε₂ := by
      rw [show ε₂ = ε₁ / (2 * (N : ℝ) ^ d_V) from rfl,
        div_le_div_iff₀ (by positivity) (by positivity)]
      exact he1
    exact (mul_le_mul_of_nonneg_left he2 (by positivity : 0 ≤ 1 / (2 * L_fU * L_U))).trans_eq'
      (by dsimp [δ, C_δ, M_N, M_N0]; ring)
  have hc_cov' : ∀ u_x ∈ hypercube d_U γ_U,
      ∃ m : Fin n_cU, u_x ∈ Metric.ball (c m) ((1 / (2 * L_fU * L_U)) * ε₂) := fun u_x hu_x ↦
    let ⟨m, hm⟩ := hc_cov u_x hu_x; ⟨m, Metric.ball_subset_ball hδ_le hm⟩
  obtain ⟨L_2, K_2, κ_2, b, u_k, _, hK2, _, hb_class, _, _, huk, hfU_appr⟩ :=
    hU_approx hγ_U hL_U hε₂_pos hε₂_half c hc_mem hc_cov'
  have hε₂_inv : ε₂⁻¹ ≤ 2 * M_N ^ d_V * (ε₁⁻¹) ^ (d_V + 1) := by
    have hpowN : (N : ℝ) ^ d_V ≤ M_N ^ d_V * (ε₁⁻¹) ^ d_V :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hN_le d_V).trans_eq (mul_pow _ _ _)
    calc ε₂⁻¹ = 2 * (N : ℝ) ^ d_V * ε₁⁻¹ := by dsimp [ε₂]; field_simp [hε₁_pos.ne']
      _ ≤ 2 * (M_N ^ d_V * (ε₁⁻¹) ^ d_V) * ε₁⁻¹ := by gcongr
      _ = 2 * M_N ^ d_V * (ε₁⁻¹) ^ (d_V + 1) := by rw [pow_succ]; ring
  have hH_le : (H : ℝ) ≤ (2 * C' * M_N ^ d_V + 1) * Real.sqrt n_cU * ε₁ ^ (-(d_V : ℝ) - 1) := by
    have hsq1 : (1 : ℝ) ≤ Real.sqrt n_cU :=
      Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hncU1)
    have hε₁_inv2 : (2 : ℝ) ≤ ε₁⁻¹ :=
      (le_inv_comm₀ (by norm_num) hε₁_pos).mpr (by linarith only [hε₁_half])
    have hinv_ge2 : (2 : ℝ) ≤ (ε₁⁻¹) ^ (d_V + 1) :=
      hε₁_inv2.trans (le_self_pow₀ (by linarith only [hε₁_inv2]) (by omega))
    have hsum2 : 2 ≤ Real.sqrt n_cU * (ε₁⁻¹) ^ (d_V + 1) := by nlinarith only [hsq1, hinv_ge2]
    have hnum : C' * Real.sqrt n_cU / ε₂ ≤
        2 * C' * M_N ^ d_V * (Real.sqrt n_cU * (ε₁⁻¹) ^ (d_V + 1)) := by
      rw [div_eq_mul_inv]
      exact (mul_le_mul_of_nonneg_left hε₂_inv (by positivity)).trans_eq (by ring)
    have hceil := (Nat.ceil_lt_add_one (by positivity : 0 ≤ C' * Real.sqrt n_cU / ε₂)).le
    set S : ℝ := Real.sqrt n_cU * (ε₁⁻¹) ^ (d_V + 1)
    have hrhs : (2 * C' * M_N ^ d_V + 1) * Real.sqrt n_cU * ε₁ ^ (-(d_V : ℝ) - 1) =
        2 * C' * M_N ^ d_V * S + S := by
      rw [rpow_neg_add_one_basis hε₁_pos,
        show (d_V : ℝ) + 1 = ((d_V + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      dsimp only [S]; ring
    rw [hrhs]
    dsimp only [H]
    rw [show ε₁ / (2 * (N : ℝ) ^ d_V) = ε₂ from rfl]
    push_cast
    exact max_le
      (by
        have h0 : 0 ≤ 2 * C' * M_N ^ d_V := by positivity
        nlinarith only [hsum2, h0])
      (by linarith only [hceil, hnum, hsum2])
  have hK3' : (K_3 : ℝ) ≤ 2 * C_K3_0 * ((n_cW : ℝ) ^ 2 * Real.log n_cW +
      (n_cW : ℝ) ^ 2 * Real.log (ε⁻¹)) := by
    have h1 := mul_le_mul_of_nonneg_left (half_eps_log_le_basis hε hε_half) (sq_nonneg (n_cW : ℝ))
    have h2 : 0 ≤ (n_cW : ℝ) ^ 2 * Real.log n_cW :=
      mul_nonneg (sq_nonneg _) (Real.log_nonneg (by exact_mod_cast hn_cW))
    exact hK3.trans (by nlinarith only [h1, h2, hCK3_0])
  have hK1' : (K_1 : ℝ) ≤ (2 * C_K1_0) * ((d_V : ℝ) ^ 2 * Real.log d_V +
      (d_V : ℝ) ^ 2 * Real.log (ε₁⁻¹)) := by
    have h1 :=
      mul_le_mul_of_nonneg_left (half_eps_log_le_basis hε₁_pos hε₁_half) (sq_nonneg (d_V : ℝ))
    have h2 : 0 ≤ (d_V : ℝ) ^ 2 * Real.log d_V :=
      mul_nonneg (sq_nonneg _) (Real.log_nonneg (by exact_mod_cast hd_V))
    exact hK1.trans (by nlinarith only [h1, h2, hCK1_0])
  have hK2' : (K_2 : ℝ) ≤ C_K2_0 * ((n_cU : ℝ) ^ 2 * Real.log n_cU +
      (n_cU : ℝ) ^ 2 * ((d_V : ℝ) + 1) * Real.log (ε₁⁻¹) +
      (n_cU : ℝ) ^ 2 * Real.log (2 * M_N ^ d_V)) := by
    have hlog := Real.log_le_log (inv_pos.mpr hε₂_pos) hε₂_inv
    rw [Real.log_mul (by positivity) (pow_pos (inv_pos.mpr hε₁_pos) _).ne', Real.log_pow] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (sq_nonneg (n_cU : ℝ))
    exact hK2.trans (by push_cast at hmul; nlinarith only [hmul, hCK2_0])
  have herr := mno_triple_err_basis hγ_W hγ_U hγ_V hL_G hL_calG hr_G hr_calG hP1 hN1 hV hG_range
    hG_lip (fun u hu ↦ subset_boundedCubeBall_of_isLipschitzBoundedSet hL_U.le hU hu) y c l α_p
    τ b u_k hαp hl_bdd (fun f hf ↦ hfW_appr hW_bdd hW_rec f hf) hτ_bdd
    (fun v hv x hx ↦ (hτ_appr hV v hv).2 x hx) (fun f hf u hu ↦ hfU_appr hU f hf u hu) hε.le
  exact ⟨L_1, K_1, κ_1, τ, L_2, K_2, κ_2, b, u_k, L_3, K_3, κ_3, l, α_p,
    hP_le, hN_le, hH_le, hK1', hK2', hK3', hτ_class, hb_class, hl_class, huk, hαp, herr.1, herr.2⟩

/-- Fixed-`ε` quantitative multi-operator ReLU scaling law when both `W` and `U` admit stable
linear reconstruction grids `(y, ψ_W)` and `(c, ψ_U)` of fixed dimensions `n_cW, n_cU`
independent of `ε`, yielding polynomial parameter counts in `ε⁻¹`. -/
theorem exists_mno_scaling_approx_finite_basis_WU {d_W d_U d_V n_cW n_cU : ℕ}
    (hd_V : 1 ≤ d_V) (hn_cW : 1 ≤ n_cW) (hn_cU : 1 ≤ n_cU)
    {γ_W γ_U γ_V β_W β_U β_V L_V Λ_W Λ_U L_G L_calG r_G r_calG : ℝ}
    (hγ_W : 0 < γ_W) (hγ_U : 0 < γ_U) (hγ_V : 0 < γ_V)
    (hβ_W : 0 < β_W) (hβ_U : 0 < β_U)
    (hL_V : 0 < L_V) (hΛ_W : 0 < Λ_W) (hΛ_U : 0 < Λ_U)
    (hL_G : 0 < L_G) (hL_calG : 0 < L_calG) (hr_G : 1 ≤ r_G) (hr_calG : 1 ≤ r_calG)
    {y : Fin n_cW → EuclideanSpace ℝ (Fin d_W)}
    {ψ_W : Fin n_cW → (EuclideanSpace ℝ (Fin d_W) → ℝ)}
    (hy_mem : ∀ m, y m ∈ hypercube d_W γ_W)
    (hψW_cont : ∀ m, ContinuousOn (ψ_W m) (hypercube d_W γ_W))
    (hψW_stab : ∀ α_x ∈ hypercube d_W γ_W, (∑ m : Fin n_cW, |ψ_W m α_x|) ≤ Λ_W)
    {W : Set (EuclideanSpace ℝ (Fin d_W) → ℝ)}
    (hW_bdd : ∀ α ∈ W, ∀ α_x ∈ hypercube d_W γ_W, |α α_x| ≤ β_W)
    (hW_rec : ∀ α ∈ W, ∀ α_x ∈ hypercube d_W γ_W,
      α α_x = basisReconstruct ψ_W (sampleAtCenters y α) α_x)
    {c : Fin n_cU → EuclideanSpace ℝ (Fin d_U)}
    {ψ_U : Fin n_cU → (EuclideanSpace ℝ (Fin d_U) → ℝ)}
    (hc_mem : ∀ m, c m ∈ hypercube d_U γ_U)
    (hψU_cont : ∀ m, ContinuousOn (ψ_U m) (hypercube d_U γ_U))
    (hψU_stab : ∀ u_x ∈ hypercube d_U γ_U, (∑ m : Fin n_cU, |ψ_U m u_x|) ≤ Λ_U)
    {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)}
    (hU_bdd : ∀ u ∈ U, ∀ u_x ∈ hypercube d_U γ_U, |u u_x| ≤ β_U)
    (hU_rec : ∀ u ∈ U, ∀ u_x ∈ hypercube d_U γ_U,
      u u_x = basisReconstruct ψ_U (sampleAtCenters c u) u_x)
    {V : Set (EuclideanSpace ℝ (Fin d_V) → ℝ)} (hV : IsLipschitzBoundedSet d_V γ_V L_V β_V V)
    {G : (EuclideanSpace ℝ (Fin d_W) → ℝ) → (EuclideanSpace ℝ (Fin d_U) → ℝ) →
      (EuclideanSpace ℝ (Fin d_V) → ℝ)}
    (hG_range : ∀ α ∈ BoundedCubeBall d_W γ_W (max β_W (Λ_W * β_W)),
      (∀ u ∈ BoundedCubeBall d_U γ_U (max β_U (Λ_U * β_U)), G α u ∈ V) ∧
      ∀ u₁ ∈ BoundedCubeBall d_U γ_U (max β_U (Λ_U * β_U)),
        ∀ u₂ ∈ BoundedCubeBall d_U γ_U (max β_U (Λ_U * β_U)),
        supCubeDist d_V γ_V (G α u₁) (G α u₂) ≤ L_calG * lpCubeDist d_U γ_U r_calG u₁ u₂)
    (hG_lip : ∀ α₁ ∈ BoundedCubeBall d_W γ_W (max β_W (Λ_W * β_W)),
      ∀ α₂ ∈ BoundedCubeBall d_W γ_W (max β_W (Λ_W * β_W)),
      ∀ u ∈ BoundedCubeBall d_U γ_U (max β_U (Λ_U * β_U)),
        supCubeDist d_V γ_V (G α₁ u) (G α₂ u) ≤ L_G * lpCubeDist d_W γ_W r_G α₁ α₂) :
    ∃ C_V C_gridW C_gridU C_K1 C_K2 C_K3 : ℝ,
      0 < C_V ∧ 0 < C_gridW ∧ 0 < C_gridU ∧ 0 < C_K1 ∧ 0 < C_K2 ∧ 0 < C_K3 ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        let P := max 2 ⌈C_gridW * Real.sqrt n_cW / (ε / 2)⌉₊
        let ε₁ := ε / (2 * (P : ℝ) ^ n_cW)
        let N := max 2 ⌈C_V * Real.sqrt d_V / (ε₁ / 2)⌉₊
        let ε₂ := ε₁ / (2 * (N : ℝ) ^ d_V)
        let H := max 2 ⌈C_gridU * Real.sqrt n_cU / ε₂⌉₊
        ∃ (L_1 K_1 : ℕ) (κ_1 : ℝ) (τ : Fin (N ^ d_V) → EuclideanSpace ℝ (Fin d_V) → ℝ)
          (L_2 K_2 : ℕ) (κ_2 : ℝ) (b : Fin (H ^ n_cU) → EuclideanSpace ℝ (Fin n_cU) → ℝ)
          (u_k : Fin (H ^ n_cU) → EuclideanSpace ℝ (Fin d_U) → ℝ)
          (L_3 K_3 : ℕ) (κ_3 : ℝ) (l : Fin (P ^ n_cW) → EuclideanSpace ℝ (Fin n_cW) → ℝ)
          (α_p : Fin (P ^ n_cW) → EuclideanSpace ℝ (Fin d_W) → ℝ),
          (P : ℝ) ≤ (2 * C_gridW * Real.sqrt n_cW + 1) * ε⁻¹ ∧
          (N : ℝ) ≤ (2 * C_V * Real.sqrt d_V + 1) * ε₁⁻¹ ∧
          (H : ℝ) ≤ (C_gridU * Real.sqrt n_cU + 1) * ε₂⁻¹ ∧
          (K_1 : ℝ) ≤ C_K1 * ((d_V : ℝ) ^ 2 * Real.log d_V +
            (d_V : ℝ) ^ 2 * Real.log ((ε₁ / 2)⁻¹)) ∧
          (K_2 : ℝ) ≤ C_K2 * ((n_cU : ℝ) ^ 2 * Real.log n_cU +
            (n_cU : ℝ) ^ 2 * Real.log (ε₂⁻¹)) ∧
          (K_3 : ℝ) ≤ C_K3 * ((n_cW : ℝ) ^ 2 * Real.log n_cW +
            (n_cW : ℝ) ^ 2 * Real.log ((ε / 2)⁻¹)) ∧
          InReluClass (hypercube d_V γ_V) L_1 (2 * d_V) K_1 κ_1 1 τ ∧
          InReluClass (hypercube n_cU β_U) L_2 (2 * n_cU) K_2 κ_2 1 b ∧
          InReluClass (hypercube n_cW β_W) L_3 (2 * n_cW) K_3 κ_3 1 l ∧
          (∀ k, u_k k ∈ BoundedCubeBall d_U γ_U (max β_U (Λ_U * β_U))) ∧
          (∀ p, α_p p ∈ BoundedCubeBall d_W γ_W (max β_W (Λ_W * β_W))) ∧
          (∀ α ∈ W, ∀ u ∈ U, supCubeDist d_V γ_V (G α u)
              (fun x ↦ ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ d_V),
                G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
                  l p (sampleAtCenters y α) * b k (sampleAtCenters c u) * τ ℓ x) ≤ ε ∧
            ∀ x ∈ hypercube d_V γ_V, |G α u x - ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU),
              ∑ ℓ : Fin (N ^ d_V), G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
                l p (sampleAtCenters y α) * b k (sampleAtCenters c u) * τ ℓ x| ≤ ε) ∧
          sSup (Set.range fun q : W × U × hypercube d_V γ_V ↦ |G q.1.1 q.2.1.1 q.2.2.1 -
            ∑ p : Fin (P ^ n_cW), ∑ k : Fin (H ^ n_cU), ∑ ℓ : Fin (N ^ d_V),
              G (α_p p) (u_k k) (uniformGridPoint d_V γ_V N ℓ) *
                l p (sampleAtCenters y q.1.1) * b k (sampleAtCenters c q.2.1.1) *
                τ ℓ q.2.2.1|) ≤ ε := by
  obtain ⟨C_V, _, C_K1_0, _, hCV, _, hCK1_0, _, hV_approx⟩ :=
    exists_function_scaling_approx hγ_V hL_V
  set L_fU : ℝ := L_calG * ((2 * γ_U) ^ d_U) ^ (1 / r_calG)
  set L_fW : ℝ := L_G * ((2 * γ_W) ^ d_W) ^ (1 / r_G)
  obtain ⟨C_gridU, _, C_K2_0, _, hCgU, _, hCK2_0, _, hU_approx⟩ :=
    exists_finite_basis_functional_scaling_approx hβ_U hΛ_U (by positivity : 0 < L_fU)
  obtain ⟨C_gridW, _, C_K3_0, _, hCgW, _, hCK3_0, _, hW_approx⟩ :=
    exists_finite_basis_functional_scaling_approx hβ_W hΛ_W (by positivity : 0 < L_fW)
  refine ⟨C_V, C_gridW, C_gridU, C_K1_0, C_K2_0, C_K3_0,
    hCV, hCgW, hCgU, hCK1_0, hCK2_0, hCK3_0, ?_⟩
  intro ε hε hε_half P ε₁ N ε₂ H
  have hP1 : 1 ≤ P := le_trans (by decide) (le_max_left 2 _)
  have hP_pow1 : (1 : ℝ) ≤ (P : ℝ) ^ n_cW := one_le_pow₀ (by exact_mod_cast hP1)
  have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; positivity
  have hε₁_half : ε₁ ≤ 1 / 2 :=
    (div_le_iff₀ (by positivity)).mpr (by change ε ≤ _; nlinarith only [hε_half, hP_pow1])
  have hN1 : 1 ≤ N := le_trans (by decide) (le_max_left 2 _)
  have hN_pow1 : (1 : ℝ) ≤ (N : ℝ) ^ d_V := one_le_pow₀ (by exact_mod_cast hN1)
  have hε₂_pos : 0 < ε₂ := by dsimp [ε₂]; positivity
  have hε₂_half : ε₂ ≤ 1 / 2 :=
    (div_le_iff₀ (by positivity)).mpr (by change ε₁ ≤ _; nlinarith only [hε₁_half, hN_pow1])
  obtain ⟨L_3, K_3, κ_3, l, α_p, _, hK3, _, hl_class, hl_bdd, _, hαp, hfW_appr⟩ :=
    hW_approx hn_cW hγ_W.le hy_mem hψW_cont hψW_stab (half_pos hε) (by linarith)
  obtain ⟨L_1, K_1, κ_1, τ, _, hK1, _, hτ_class, hτ_bdd, _, hτ_appr⟩ :=
    hV_approx hd_V (half_pos hε₁_pos) (by linarith)
  obtain ⟨L_2, K_2, κ_2, b, u_k, _, hK2, _, hb_class, _, _, huk, hfU_appr⟩ :=
    hU_approx hn_cU hγ_U.le hc_mem hψU_cont hψU_stab hε₂_pos hε₂_half
  have hP_le : (P : ℝ) ≤ (2 * C_gridW * Real.sqrt n_cW + 1) * ε⁻¹ := by
    simpa only [P, show C_gridW * Real.sqrt n_cW / (ε / 2) =
        2 * C_gridW * Real.sqrt n_cW / ε by ring]
      using ceil_max_le_basis (by positivity : 0 ≤ 2 * C_gridW * Real.sqrt n_cW) hε hε_half
  have hN_le : (N : ℝ) ≤ (2 * C_V * Real.sqrt d_V + 1) * ε₁⁻¹ := by
    simpa only [N, show C_V * Real.sqrt d_V / (ε₁ / 2) = 2 * C_V * Real.sqrt d_V / ε₁ by ring]
      using ceil_max_le_basis (by positivity : 0 ≤ 2 * C_V * Real.sqrt d_V) hε₁_pos hε₁_half
  have hH_le : (H : ℝ) ≤ (C_gridU * Real.sqrt n_cU + 1) * ε₂⁻¹ :=
    ceil_max_le_basis (by positivity : 0 ≤ C_gridU * Real.sqrt n_cU) hε₂_pos hε₂_half
  have herr := mno_triple_err_basis hγ_W hγ_U hγ_V hL_G hL_calG hr_G hr_calG hP1 hN1 hV hG_range
    hG_lip (fun u hu ↦ mem_boundedCubeBall_of_reconstruct (le_max_left _ _) hψU_cont
      (hU_bdd u hu) (hU_rec u hu)) y c l α_p τ b u_k hαp hl_bdd
    (fun f hf ↦ hfW_appr hW_bdd hW_rec f hf) hτ_bdd
    (fun v hv x hx ↦ (hτ_appr hV v hv).2 x hx) (fun f hf ↦ hfU_appr hU_bdd hU_rec f hf) hε.le
  exact ⟨L_1, K_1, κ_1, τ, L_2, K_2, κ_2, b, u_k, L_3, K_3, κ_3, l, α_p,
    hP_le, hN_le, hH_le, hK1, hK2, hK3, hτ_class, hb_class, hl_class, huk, hαp, herr.1, herr.2⟩

end Papers.arxiv_2510_25379
