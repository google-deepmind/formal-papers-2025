module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher D. Sinclair, Jonathan M. Wells,
   "Hyperpfaffian Correlations for Beta-Ensembles: Beta an Even Square Integer",
   arXiv:2509.05487 (v2), https://arxiv.org/abs/2509.05487. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05487.BetaEnsemble
public import Papers.arxiv_2509_05487.WronskianBlade

import Mathlib.MeasureTheory.Integral.Pi

/-!
# Hyperpfaffian Partition and Correlation Functions for Even-Square Beta-Ensembles

Formalizes Section 4 opening (`\label{sec:results}`, L571–628, including `\label{eq:Z}` and
`\label{thm:main}`) and Section 5.1 (L1308–1383) of Christopher D. Sinclair and Jonathan M. Wells,
*Hyperpfaffian Correlations for Beta-Ensembles: Beta an Even Square Integer* (`arXiv:2509.05487v2`).

## Main declarations

* `weightedPolyBlade`, `topIntegral_prod_weightedPolyBlade`,
  `unifiedJointDensity_eq_topIntegral_weightedPolyBlade`,
  `unifiedPartitionFn_eq_integral_topIntegral_weightedPolyBlade`,
  `unifiedCorrelationFn_eq_integral_topIntegral_weightedPolyBlade`: weighted Hasse-jet `L`-blade
  `\widetilde{\omega}(x) = u(x)\,\omega(x)` and top-integral density/partition/correlation forms.
* `integralExteriorPower`, `integralExteriorPowerReal`, `integralExteriorPower_eq_of_basis`,
  `map_integralExteriorPower`, `integral_pi_topIntegral_mul_prod`: coordinatewise Bochner integrals
  on `⋀[ℂ]^L V` and `⋀[ℝ]^L V`, basis independence, `exteriorPower.map` commutation, and Fubini.
* `gramVector`, `realGramVector`, `unifiedPartitionFn_eq_hyperpfaffianVec`,
  `betaPartitionFn_eq_hyperpfaffianVec_real`, `unifiedCorrelationFn_eq_topIntegral_gramVector`,
  `hyperpfaffianVec_gramVector_eq`, `topIntegral_prod_weightedPolyBlade_mul_gramVector_pow_eq`:
  Gram `L`-vectors `\gamma`, moment bounds, `eq:Z` formulas, and polynomial-basis invariance.
* `nodeShiftPoly`, `nodeFactorPoly`, `nodesProdPoly`, `adaptedMonicFamily`,
  `isCompleteMonicFamily_adaptedMonicFamily`, `prod_polyBlade_adaptedMonicFamily`,
  `shiftedTailBlade`: adapted family `\mathbf{q}_{\mathbf{y}}`, prefix blade, and
  `\eta_{\mathbf{y}}`.
* `correlationGramVector`, `realCorrelationGramVector`, `hyperpfaffianVec_correlationGramVector_eq`,
  `correlationGramVector_eq_integralExteriorPower_shiftedTailBlade`,
  `unifiedCorrelationFn_eq_hyperpfaffian`, `betaCorrelationFn_eq_hyperpfaffian_of_isBetaGauge`,
  `betaCorrelationFn_eq_hyperpfaffian_real`: correlation Gram `L`-vectors `\gamma_{\mathbf{y}}` and
  the hyperpfaffian `m`-point correlation theorem in unified, gauged, and real forms.

## Source correspondence

* `arXiv:2509.05487v2`, Section 4 opening (`pfaffianext2_revised.tex`, L571–615, `\label{eq:Z}`):
  `weightedPolyBlade`–`unifiedCorrelationFn_eq_integral_topIntegral_weightedPolyBlade`,
  `integralExteriorPower`–`integral_pi_topIntegral_mul_prod_real`, `gramVector`, `realGramVector`,
  `unifiedPartitionFn_eq_hyperpfaffianVec`, `betaPartitionFn_eq_hyperpfaffianVec_real`,
  `unifiedCorrelationFn_eq_topIntegral_gramVector`, `hyperpfaffianVec_gramVector_eq`,
  `topIntegral_prod_weightedPolyBlade_mul_gramVector_pow_eq`.
* `arXiv:2509.05487v2`, Section 4 (`\label{thm:main}`, L616–628) & Section 5.1 (L1308–1383):
  `nodeShiftPoly`–`adaptedMonicFamily`, `isCompleteMonicFamily_adaptedMonicFamily`,
  `prod_polyBlade_adaptedMonicFamily`, `topIntegral_prefixIndices_mul_pow_pi`, `shiftedTailBlade`,
  `unifiedCorrelationFn_eq_hyperpfaffian_shiftedTailBlade`, `correlationGramVector`,
  `realCorrelationGramVector`, `unifiedCorrelationFn_eq_hyperpfaffian`,
  `betaCorrelationFn_eq_hyperpfaffian_of_isBetaGauge`, `betaCorrelationFn_eq_hyperpfaffian_real`.
-/

public section
noncomputable section
open MeasureTheory Polynomial Matrix
open scoped BigOperators

namespace Papers.arxiv_2509_05487

/-! ### 1. Weighted Polynomial Blades and Pointwise Top-Integral Identities -/

/-- Weighted polynomial Hasse-jet `L`-blade `\widetilde{\omega}(x) = u(x) • \omega(coord x)`. -/
def weightedPolyBlade {W R : Type*} [CommRing R] {N : ℕ} (coord : W → R) (L : ℕ)
    (p : Fin N → R[X]) (u : W → R) (x : W) : ⋀[R]^L (Fin N → R) :=
  u x • polyBlade L p (coord x)

/-- Definitional unfolding of `weightedPolyBlade`. -/
theorem weightedPolyBlade_def {W R : Type*} [CommRing R] {N : ℕ} (coord : W → R) (L : ℕ)
    (p : Fin N → R[X]) (u : W → R) (x : W) :
    weightedPolyBlade coord L p u x = u x • polyBlade L p (coord x) := by rfl

@[simp, grind =]
theorem repr_weightedPolyBlade {W R : Type*} [CommRing R] {N L : ℕ} (coord : W → R)
    (p : Fin N → R[X]) (u : W → R) (x : W) (t : Set.powersetCard (Fin N) L) :
    ((Pi.basisFun R (Fin N)).exteriorPower L).repr (weightedPolyBlade coord L p u x) t =
      wronskianEval (fun k ↦ p (Set.powersetCard.ofFinEmbEquiv.symm t k)) (coord x) * u x := by
  rw [weightedPolyBlade_def, map_smul, Finsupp.smul_apply, repr_polyBlade, smul_eq_mul, mul_comm]

/-- Grassmann coordinate expansion of `weightedPolyBlade`. -/
theorem weightedPolyBlade_eq_sum_wronskianEval {W R : Type*} [CommRing R] {N L : ℕ}
    (coord : W → R) (p : Fin N → R[X]) (u : W → R) (x : W) :
    weightedPolyBlade coord L p u x = ∑ t : Set.powersetCard (Fin N) L,
      (wronskianEval (fun k ↦ p (Set.powersetCard.ofFinEmbEquiv.symm t k)) (coord x) * u x) •
        (Pi.basisFun R (Fin N)).exteriorPower L t := by
  conv_lhs =>
    rw [← ((Pi.basisFun R (Fin N)).exteriorPower L).sum_repr (weightedPolyBlade coord L p u x)]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [repr_weightedPolyBlade]

private lemma list_prod_smul_eq_prod_smul {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] : ∀ {k : ℕ} (c : Fin k → R) (a : Fin k → A),
      (List.ofFn fun j : Fin k ↦ c j • a j).prod = (∏ j : Fin k, c j) • (List.ofFn a).prod
  | 0, _, _ => by simp
  | k + 1, c, a => by
    rw [List.ofFn_succ, List.prod_cons,
      show (fun i : Fin k ↦ c i.succ • a i.succ) = fun i ↦ Fin.tail c i • Fin.tail a i from rfl,
      list_prod_smul_eq_prod_smul (Fin.tail c) (Fin.tail a), smul_mul_smul_comm,
      Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]; rfl

/-- Factoring scalar weights out of an ordered exterior product of `weightedPolyBlade` values. -/
theorem list_prod_weightedPolyBlade {W R : Type*} [CommRing R] {N L k : ℕ} (coord : W → R)
    (p : Fin N → R[X]) (u : W → R) (z : Fin k → W) :
    (List.ofFn fun j : Fin k ↦ (weightedPolyBlade coord L p u (z j) :
        ExteriorAlgebra R (Fin N → R))).prod = (∏ j : Fin k, u (z j)) •
      (List.ofFn fun j : Fin k ↦ (polyBlade L p (coord (z j)) :
        ExteriorAlgebra R (Fin N → R))).prod := by
  simp_rw [weightedPolyBlade_def, SetLike.val_smul]; exact list_prod_smul_eq_prod_smul _ _

/-- **Weighted confluent Vandermonde blade identity.** -/
theorem topIntegral_prod_weightedPolyBlade {W R : Type*} [CommRing R] {L M : ℕ} (coord : W → R)
    {p : Fin (L * M) → R[X]} (hp : Polynomial.IsCompleteMonicFamily p) (u : W → R)
    (x : Fin M → W) :
    (Pi.basisFun R (Fin (L * M))).topIntegral (List.ofFn fun m : Fin M ↦
        (weightedPolyBlade coord L p u (x m) : ExteriorAlgebra R (Fin (L * M) → R))).prod =
      (∏ j : Fin M, ∏ k ∈ Finset.Ioi j, (coord (x k) - coord (x j)) ^ (L ^ 2)) *
        ∏ l : Fin M, u (x l) := by
  rw [list_prod_weightedPolyBlade, map_smul, topIntegral_prod_polyBlade hp (fun m ↦ coord (x m)),
    smul_eq_mul, mul_comm]

private lemma list_ofFn_concatConfig {W α : Type*} {M m : ℕ} (hm : m ≤ M) (g : W → α)
    (y : Fin m → W) (x : Fin (M - m) → W) :
    List.ofFn (fun i : Fin M ↦ g (concatConfig hm y x i)) =
      List.ofFn (fun j : Fin m ↦ g (y j)) ++ List.ofFn (fun k : Fin (M - m) ↦ g (x k)) := by
  refine List.ext_getElem (by simp [Nat.add_sub_of_le hm]) fun n hn₁ _ ↦ ?_
  rw [List.getElem_ofFn]; by_cases hnm : n < m
  · rw [List.getElem_append_left (by simpa using hnm), List.getElem_ofFn,
      concatConfig_lt hm y x ⟨n, by simpa using hn₁⟩ hnm]
  · rw [List.getElem_append_right (by simpa using not_lt.mp hnm),
      concatConfig_ge hm y x _ (not_lt.mp hnm)]; simp

/-- **Exterior top-integral representation of `unifiedJointDensity` for `β = L ^ 2`.** -/
theorem unifiedJointDensity_eq_topIntegral_weightedPolyBlade {W : Type*} [MeasurableSpace W]
    (μ : Measure W) (coord : W → ℂ) {L M : ℕ} {p : Fin (L * M) → ℂ[X]}
    (hp : Polynomial.IsCompleteMonicFamily p) (u : W → ℂ) (x : Fin M → W) :
    unifiedJointDensity μ coord M (L ^ 2) u x =
      ((M.factorial : ℂ) * unifiedPartitionFn μ coord M (L ^ 2) u)⁻¹ *
        (Pi.basisFun ℂ (Fin (L * M))).topIntegral (List.ofFn fun m : Fin M ↦
          (weightedPolyBlade coord L p u (x m) : ExteriorAlgebra ℂ (Fin (L * M) → ℂ))).prod := by
  rw [unifiedJointDensity_def, topIntegral_prod_weightedPolyBlade coord hp u x, mul_assoc]

/-- **Exterior top-integral representation of `unifiedPartitionFn` for `β = L ^ 2`.** -/
theorem unifiedPartitionFn_eq_integral_topIntegral_weightedPolyBlade {W : Type*}
    [MeasurableSpace W] (μ : Measure W) (coord : W → ℂ) {L M : ℕ} {p : Fin (L * M) → ℂ[X]}
    (hp : Polynomial.IsCompleteMonicFamily p) (u : W → ℂ) :
    unifiedPartitionFn μ coord M (L ^ 2) u = ((M.factorial : ℂ)⁻¹) * ∫ x : Fin M → W,
      (Pi.basisFun ℂ (Fin (L * M))).topIntegral (List.ofFn fun m : Fin M ↦
        (weightedPolyBlade coord L p u (x m) : ExteriorAlgebra ℂ (Fin (L * M) → ℂ))).prod
      ∂(Measure.pi fun _ : Fin M ↦ μ) := by
  rw [unifiedPartitionFn_def]; simp_rw [topIntegral_prod_weightedPolyBlade coord hp u]

/-- **Exterior top-integral representation of `unifiedCorrelationFn` for `β = L ^ 2`.** -/
theorem unifiedCorrelationFn_eq_integral_topIntegral_weightedPolyBlade {W : Type*}
    [MeasurableSpace W] (μ : Measure W) (coord : W → ℂ) {L M m : ℕ} (hm : m ≤ M)
    {p : Fin (L * M) → ℂ[X]} (hp : Polynomial.IsCompleteMonicFamily p) (u : W → ℂ)
    (y : Fin m → W) :
    unifiedCorrelationFn μ coord hm (L ^ 2) u y =
      (unifiedPartitionFn μ coord M (L ^ 2) u)⁻¹ * (((M - m).factorial : ℂ)⁻¹) *
        ∫ x : Fin (M - m) → W, (Pi.basisFun ℂ (Fin (L * M))).topIntegral
          ((List.ofFn fun j : Fin m ↦ (weightedPolyBlade coord L p u (y j) :
              ExteriorAlgebra ℂ (Fin (L * M) → ℂ))).prod *
            (List.ofFn fun k : Fin (M - m) ↦ (weightedPolyBlade coord L p u (x k) :
              ExteriorAlgebra ℂ (Fin (L * M) → ℂ))).prod)
          ∂(Measure.pi fun _ : Fin (M - m) ↦ μ) := by
  rw [unifiedCorrelationFn_eq_inv_mul_integral, mul_inv, mul_comm (((M - m).factorial : ℂ)⁻¹)]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
  rw [← topIntegral_prod_weightedPolyBlade coord hp u (concatConfig hm y x), list_ofFn_concatConfig
    hm (fun w ↦ (weightedPolyBlade coord L p u w : ExteriorAlgebra ℂ (Fin (L * M) → ℂ))) y x,
    List.prod_append]

/-! ### 2. Basis-Independent Multivector Integration and Multivector Fubini -/

private lemma basis_repr_sum_smul {R E ι : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    [Fintype ι] (B : Module.Basis ι R E) (f : ι → R) (s : ι) :
    B.repr (∑ t : ι, f t • B t) s = f s := by
  classical
  simp [map_sum, map_smul, Module.Basis.repr_self, Finset.sum_apply, Finsupp.single_apply]

private def integralBasisRCLike {𝕜 W ι E : Type*} [RCLike 𝕜] [MeasurableSpace W] [Fintype ι]
    [AddCommGroup E] [Module 𝕜 E] (μ : Measure W) (B : Module.Basis ι 𝕜 E) (F : W → E) : E :=
  ∑ i : ι, (∫ x : W, B.repr (F x) i ∂μ) • B i

private lemma repr_map_eq_sum_repr {𝕜 E₁ E₂ ι₁ ι₂ : Type*} [CommRing 𝕜] [AddCommGroup E₁]
    [Module 𝕜 E₁] [AddCommGroup E₂] [Module 𝕜 E₂] [Fintype ι₁] (B₁ : Module.Basis ι₁ 𝕜 E₁)
    (B₂ : Module.Basis ι₂ 𝕜 E₂) (Φ : E₁ →ₗ[𝕜] E₂) (v : E₁) (j : ι₂) :
    B₂.repr (Φ v) j = ∑ i : ι₁, B₁.repr v i * B₂.repr (Φ (B₁ i)) j := by
  conv_lhs => rw [← B₁.sum_repr v]
  rw [← Module.Basis.coord_apply, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, map_smul, Module.Basis.coord_apply, smul_eq_mul]

private lemma integrable_repr_map_rclike {𝕜 W E₁ E₂ ι₁ ι₂ : Type*} [RCLike 𝕜] [MeasurableSpace W]
    {μ : Measure W} [AddCommGroup E₁] [Module 𝕜 E₁] [AddCommGroup E₂] [Module 𝕜 E₂] [Finite ι₁]
    (B₁ : Module.Basis ι₁ 𝕜 E₁) (B₂ : Module.Basis ι₂ 𝕜 E₂) (Φ : E₁ →ₗ[𝕜] E₂) {F : W → E₁}
    (hF : ∀ i : ι₁, Integrable (fun x ↦ B₁.repr (F x) i) μ) (j : ι₂) :
    Integrable (fun x ↦ B₂.repr (Φ (F x)) j) μ := by
  cases nonempty_fintype ι₁
  simp_rw [fun x ↦ repr_map_eq_sum_repr B₁ B₂ Φ (F x) j]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hF i).mul_const _

private lemma map_integralBasisRCLike {𝕜 W E₁ E₂ ι₁ ι₂ : Type*} [RCLike 𝕜] [MeasurableSpace W]
    (μ : Measure W) [AddCommGroup E₁] [Module 𝕜 E₁] [AddCommGroup E₂] [Module 𝕜 E₂] [Fintype ι₁]
    [Fintype ι₂] (B₁ : Module.Basis ι₁ 𝕜 E₁) (B₂ : Module.Basis ι₂ 𝕜 E₂) (Φ : E₁ →ₗ[𝕜] E₂)
    {F : W → E₁} (hF : ∀ i : ι₁, Integrable (fun x ↦ B₁.repr (F x) i) μ) :
    Φ (integralBasisRCLike μ B₁ F) = integralBasisRCLike μ B₂ (fun x ↦ Φ (F x)) := by
  apply B₂.repr.injective; ext j
  simp only [integralBasisRCLike, basis_repr_sum_smul]
  rw [repr_map_eq_sum_repr B₁ B₂ Φ]; simp_rw [basis_repr_sum_smul B₁ _,
    fun x ↦ repr_map_eq_sum_repr B₁ B₂ Φ (F x) j]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hF i).mul_const _]
  exact Finset.sum_congr rfl fun i _ ↦ (integral_mul_const _ _).symm

private lemma list_prod_sum_eq_sum_list_prod {A ι : Type*} [Semiring A] [Fintype ι] :
    ∀ {k : ℕ} (g : Fin k → ι → A), (List.ofFn fun r : Fin k ↦ ∑ i : ι, g r i).prod =
      ∑ f : Fin k → ι, (List.ofFn fun r : Fin k ↦ g r (f r)).prod
  | 0, _ => by simp
  | k + 1, g => by
    rw [List.ofFn_succ, List.prod_cons, list_prod_sum_eq_sum_list_prod (fun r i ↦ g r.succ i),
      Finset.sum_mul]; simp_rw [Finset.mul_sum]
    let e : (ι × (Fin k → ι)) ≃ (Fin (k + 1) → ι) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun f ↦ (f 0, Fin.tail f),
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> rfl, right_inv := fun f ↦ Fin.cons_self_tail f }
    rw [← Finset.sum_product', Finset.univ_product_univ, ← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [e, List.ofFn_succ]

private lemma topIntegral_mul_list_prod_expand {R κ V : Type*} [CommRing R] [Fintype κ]
    [LinearOrder κ] [AddCommGroup V] [Module R V] (b : Module.Basis κ R V) {L k : ℕ}
    (α : ExteriorAlgebra R V) (v : Fin k → ⋀[R]^L V) :
    b.topIntegral (α * (List.ofFn fun r : Fin k ↦ (v r : ExteriorAlgebra R V)).prod) =
      ∑ f : Fin k → Set.powersetCard κ L, (∏ r : Fin k, (b.exteriorPower L).repr (v r) (f r)) *
        b.topIntegral (α * (List.ofFn fun r : Fin k ↦
          (b.exteriorPower L (f r) : ExteriorAlgebra R V)).prod) := by
  have hexp (r : Fin k) : (v r : ExteriorAlgebra R V) = ∑ s : Set.powersetCard κ L,
      (b.exteriorPower L).repr (v r) s • (b.exteriorPower L s : ExteriorAlgebra R V) := by
    conv_lhs => rw [← (b.exteriorPower L).sum_repr (v r)]
    rw [Submodule.coe_sum]; exact Finset.sum_congr rfl fun _ _ ↦ rfl
  simp_rw [hexp]; rw [list_prod_sum_eq_sum_list_prod, Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun f _ ↦ by
    rw [list_prod_smul_eq_prod_smul, mul_smul_comm, map_smul, smul_eq_mul]

private lemma integral_pi_topIntegral_mul_prod_rclike {𝕜 W κ V : Type*} [RCLike 𝕜]
    [MeasurableSpace W] (μ : Measure W) [SigmaFinite μ] [Fintype κ] [LinearOrder κ]
    [AddCommGroup V] [Module 𝕜 V] (b : Module.Basis κ 𝕜 V) {L : ℕ} (k : ℕ)
    (α : ExteriorAlgebra 𝕜 V) {F : W → ⋀[𝕜]^L V}
    (hF : ∀ s : Set.powersetCard κ L, Integrable (fun x ↦ (b.exteriorPower L).repr (F x) s) μ) :
    ∫ x : Fin k → W, b.topIntegral (α * (List.ofFn fun r : Fin k ↦
        (F (x r) : ExteriorAlgebra 𝕜 V)).prod) ∂(Measure.pi fun _ : Fin k ↦ μ) =
      b.topIntegral (α * (((integralBasisRCLike μ (b.exteriorPower L) F : ⋀[𝕜]^L V) :
        ExteriorAlgebra 𝕜 V) ^ k)) := by
  simp_rw [fun x : Fin k → W ↦ topIntegral_mul_list_prod_expand b α (fun r ↦ F (x r))]
  rw [integral_finsetSum Finset.univ fun f _ ↦
    (Integrable.fintype_prod fun r ↦ hF (f r)).mul_const _]
  let γ : ⋀[𝕜]^L V := integralBasisRCLike μ (b.exteriorPower L) F
  rw [show (γ : ExteriorAlgebra 𝕜 V) ^ k = (List.ofFn fun _ : Fin k ↦
      (γ : ExteriorAlgebra 𝕜 V)).prod from by rw [List.ofFn_const, List.prod_replicate],
    topIntegral_mul_list_prod_expand b α]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [integral_mul_const, integral_fintype_prod_eq_prod
    (f := fun (r : Fin k) (w : W) ↦ (b.exteriorPower L).repr (F w) (f r))]
  congr 1; exact Finset.prod_congr rfl fun r _ ↦ by
    dsimp only [γ, integralBasisRCLike]
    exact (basis_repr_sum_smul (b.exteriorPower L)
      (fun i ↦ ∫ x : W, (b.exteriorPower L).repr (F x) i ∂μ) (f r)).symm

/-- Coordinatewise Bochner integral `\int_W F(x)\,d\mu(x) \in ⋀[ℂ]^L V` relative to `b`. -/
def integralExteriorPower {W κ V : Type*} [MeasurableSpace W] [Fintype κ] [LinearOrder κ]
    [AddCommGroup V] [Module ℂ V] (μ : Measure W) (b : Module.Basis κ ℂ V) {L : ℕ}
    (F : W → ⋀[ℂ]^L V) : ⋀[ℂ]^L V :=
  ∑ t : Set.powersetCard κ L, (∫ x : W, (b.exteriorPower L).repr (F x) t ∂μ) • b.exteriorPower L t

/-- Definitional unfolding of `integralExteriorPower`. -/
theorem integralExteriorPower_def {W κ V : Type*} [MeasurableSpace W] [Fintype κ] [LinearOrder κ]
    [AddCommGroup V] [Module ℂ V] (μ : Measure W) (b : Module.Basis κ ℂ V) {L : ℕ}
    (F : W → ⋀[ℂ]^L V) : integralExteriorPower μ b F = ∑ t : Set.powersetCard κ L,
      (∫ x : W, (b.exteriorPower L).repr (F x) t ∂μ) • b.exteriorPower L t := by rfl

/-- Coordinatewise Bochner integral `\int_W F(x)\,d\mu(x) \in ⋀[ℝ]^L V` relative to `b`. -/
def integralExteriorPowerReal {W κ V : Type*} [MeasurableSpace W] [Fintype κ] [LinearOrder κ]
    [AddCommGroup V] [Module ℝ V] (μ : Measure W) (b : Module.Basis κ ℝ V) {L : ℕ}
    (F : W → ⋀[ℝ]^L V) : ⋀[ℝ]^L V :=
  ∑ t : Set.powersetCard κ L, (∫ x : W, (b.exteriorPower L).repr (F x) t ∂μ) • b.exteriorPower L t

/-- Definitional unfolding of `integralExteriorPowerReal`. -/
theorem integralExteriorPowerReal_def {W κ V : Type*} [MeasurableSpace W] [Fintype κ]
    [LinearOrder κ] [AddCommGroup V] [Module ℝ V] (μ : Measure W) (b : Module.Basis κ ℝ V) {L : ℕ}
    (F : W → ⋀[ℝ]^L V) : integralExteriorPowerReal μ b F = ∑ t : Set.powersetCard κ L,
      (∫ x : W, (b.exteriorPower L).repr (F x) t ∂μ) • b.exteriorPower L t := by rfl

@[simp, grind =]
theorem repr_integralExteriorPower {W κ V : Type*} [MeasurableSpace W] [Fintype κ] [LinearOrder κ]
    [AddCommGroup V] [Module ℂ V] (μ : Measure W) (b : Module.Basis κ ℂ V) {L : ℕ}
    (F : W → ⋀[ℂ]^L V) (t : Set.powersetCard κ L) :
    (b.exteriorPower L).repr (integralExteriorPower μ b F) t =
      ∫ x : W, (b.exteriorPower L).repr (F x) t ∂μ := basis_repr_sum_smul (b.exteriorPower L) _ t

@[simp, grind =]
theorem repr_integralExteriorPowerReal {W κ V : Type*} [MeasurableSpace W] [Fintype κ]
    [LinearOrder κ] [AddCommGroup V] [Module ℝ V] (μ : Measure W) (b : Module.Basis κ ℝ V) {L : ℕ}
    (F : W → ⋀[ℝ]^L V) (t : Set.powersetCard κ L) :
    (b.exteriorPower L).repr (integralExteriorPowerReal μ b F) t =
      ∫ x : W, (b.exteriorPower L).repr (F x) t ∂μ := basis_repr_sum_smul (b.exteriorPower L) _ t

@[simp, grind =]
theorem integralExteriorPower_zero {W κ V : Type*} [MeasurableSpace W] [Fintype κ] [LinearOrder κ]
    [AddCommGroup V] [Module ℂ V] (μ : Measure W) (b : Module.Basis κ ℂ V) (L : ℕ) :
    integralExteriorPower μ b (fun _ : W ↦ (0 : ⋀[ℂ]^L V)) = 0 := by
  simp [integralExteriorPower_def]

@[simp, grind =]
theorem integralExteriorPowerReal_zero {W κ V : Type*} [MeasurableSpace W] [Fintype κ]
    [LinearOrder κ] [AddCommGroup V] [Module ℝ V] (μ : Measure W) (b : Module.Basis κ ℝ V)
    (L : ℕ) : integralExteriorPowerReal μ b (fun _ : W ↦ (0 : ⋀[ℝ]^L V)) = 0 := by
  simp [integralExteriorPowerReal_def]

/-- Coordinatewise integrability transfers along `exteriorPower.map L f` over `ℂ`. -/
theorem integrable_repr_map_exteriorPower {W κ₁ κ₂ V₁ V₂ : Type*} [MeasurableSpace W]
    {μ : Measure W} [Finite κ₁] [LinearOrder κ₁] [LinearOrder κ₂] [AddCommGroup V₁]
    [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂] (b₁ : Module.Basis κ₁ ℂ V₁)
    (b₂ : Module.Basis κ₂ ℂ V₂) {L : ℕ} (f : V₁ →ₗ[ℂ] V₂) {F : W → ⋀[ℂ]^L V₁}
    (hF : ∀ s : Set.powersetCard κ₁ L, Integrable (fun x ↦ (b₁.exteriorPower L).repr (F x) s) μ)
    (t : Set.powersetCard κ₂ L) :
    Integrable (fun x ↦ (b₂.exteriorPower L).repr (exteriorPower.map L f (F x)) t) μ :=
  integrable_repr_map_rclike (b₁.exteriorPower L) (b₂.exteriorPower L) (exteriorPower.map L f) hF t

/-- Coordinatewise integrability transfers along `exteriorPower.map L f` over `ℝ`. -/
theorem integrable_repr_map_exteriorPower_real {W κ₁ κ₂ V₁ V₂ : Type*} [MeasurableSpace W]
    {μ : Measure W} [Finite κ₁] [LinearOrder κ₁] [LinearOrder κ₂] [AddCommGroup V₁]
    [Module ℝ V₁] [AddCommGroup V₂] [Module ℝ V₂] (b₁ : Module.Basis κ₁ ℝ V₁)
    (b₂ : Module.Basis κ₂ ℝ V₂) {L : ℕ} (f : V₁ →ₗ[ℝ] V₂) {F : W → ⋀[ℝ]^L V₁}
    (hF : ∀ s : Set.powersetCard κ₁ L, Integrable (fun x ↦ (b₁.exteriorPower L).repr (F x) s) μ)
    (t : Set.powersetCard κ₂ L) :
    Integrable (fun x ↦ (b₂.exteriorPower L).repr (exteriorPower.map L f (F x)) t) μ :=
  integrable_repr_map_rclike (b₁.exteriorPower L) (b₂.exteriorPower L) (exteriorPower.map L f) hF t

/-- **Commutation of `integralExteriorPower` with `exteriorPower.map`.** -/
theorem map_integralExteriorPower {W κ₁ κ₂ V₁ V₂ : Type*} [MeasurableSpace W] (μ : Measure W)
    [Fintype κ₁] [LinearOrder κ₁] [Fintype κ₂] [LinearOrder κ₂] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] (b₁ : Module.Basis κ₁ ℂ V₁) (b₂ : Module.Basis κ₂ ℂ V₂) {L : ℕ}
    (f : V₁ →ₗ[ℂ] V₂) {F : W → ⋀[ℂ]^L V₁}
    (hF : ∀ s : Set.powersetCard κ₁ L, Integrable (fun x ↦ (b₁.exteriorPower L).repr (F x) s) μ) :
    exteriorPower.map L f (integralExteriorPower μ b₁ F) =
      integralExteriorPower μ b₂ (fun x ↦ exteriorPower.map L f (F x)) :=
  map_integralBasisRCLike μ (b₁.exteriorPower L) (b₂.exteriorPower L) (exteriorPower.map L f) hF

/-- **Commutation of `integralExteriorPowerReal` with `exteriorPower.map`.** -/
theorem map_integralExteriorPowerReal {W κ₁ κ₂ V₁ V₂ : Type*} [MeasurableSpace W] (μ : Measure W)
    [Fintype κ₁] [LinearOrder κ₁] [Fintype κ₂] [LinearOrder κ₂] [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] (b₁ : Module.Basis κ₁ ℝ V₁) (b₂ : Module.Basis κ₂ ℝ V₂) {L : ℕ}
    (f : V₁ →ₗ[ℝ] V₂) {F : W → ⋀[ℝ]^L V₁}
    (hF : ∀ s : Set.powersetCard κ₁ L, Integrable (fun x ↦ (b₁.exteriorPower L).repr (F x) s) μ) :
    exteriorPower.map L f (integralExteriorPowerReal μ b₁ F) =
      integralExteriorPowerReal μ b₂ (fun x ↦ exteriorPower.map L f (F x)) :=
  map_integralBasisRCLike μ (b₁.exteriorPower L) (b₂.exteriorPower L) (exteriorPower.map L f) hF

/-- Coordinatewise integrability of `F : W → ⋀[ℂ]^L V` is basis-independent. -/
theorem integrable_repr_exteriorPower_iff {W κ₁ κ₂ V : Type*} [MeasurableSpace W] {μ : Measure W}
    [Finite κ₁] [LinearOrder κ₁] [Finite κ₂] [LinearOrder κ₂] [AddCommGroup V] [Module ℂ V]
    (b₁ : Module.Basis κ₁ ℂ V) (b₂ : Module.Basis κ₂ ℂ V) {L : ℕ} (F : W → ⋀[ℂ]^L V) :
    (∀ s : Set.powersetCard κ₁ L, Integrable (fun x ↦ (b₁.exteriorPower L).repr (F x) s) μ) ↔
      ∀ t : Set.powersetCard κ₂ L, Integrable (fun x ↦ (b₂.exteriorPower L).repr (F x) t) μ :=
  ⟨fun h t ↦ by simpa using integrable_repr_map_exteriorPower b₁ b₂ LinearMap.id h t,
    fun h s ↦ by simpa using integrable_repr_map_exteriorPower b₂ b₁ LinearMap.id h s⟩

/-- **Basis independence of `integralExteriorPower`.** -/
theorem integralExteriorPower_eq_of_basis {W κ₁ κ₂ V : Type*} [MeasurableSpace W] (μ : Measure W)
    [Fintype κ₁] [LinearOrder κ₁] [Fintype κ₂] [LinearOrder κ₂] [AddCommGroup V] [Module ℂ V]
    (b₁ : Module.Basis κ₁ ℂ V) (b₂ : Module.Basis κ₂ ℂ V) {L : ℕ} {F : W → ⋀[ℂ]^L V}
    (hF : ∀ s : Set.powersetCard κ₁ L, Integrable (fun x ↦ (b₁.exteriorPower L).repr (F x) s) μ) :
    integralExteriorPower μ b₁ F = integralExteriorPower μ b₂ F := by
  simpa using map_integralExteriorPower μ b₁ b₂ LinearMap.id hF

/-- **Basis independence of `integralExteriorPowerReal`.** -/
theorem integralExteriorPowerReal_eq_of_basis {W κ₁ κ₂ V : Type*} [MeasurableSpace W]
    (μ : Measure W) [Fintype κ₁] [LinearOrder κ₁] [Fintype κ₂] [LinearOrder κ₂] [AddCommGroup V]
    [Module ℝ V] (b₁ : Module.Basis κ₁ ℝ V) (b₂ : Module.Basis κ₂ ℝ V) {L : ℕ} {F : W → ⋀[ℝ]^L V}
    (hF : ∀ s : Set.powersetCard κ₁ L, Integrable (fun x ↦ (b₁.exteriorPower L).repr (F x) s) μ) :
    integralExteriorPowerReal μ b₁ F = integralExteriorPowerReal μ b₂ F := by
  simpa using map_integralExteriorPowerReal μ b₁ b₂ LinearMap.id hF

/-- **Multivector Fubini theorem on `W^k` (complex form with left exterior factor).** -/
theorem integral_pi_topIntegral_mul_prod {W κ V : Type*} [MeasurableSpace W] (μ : Measure W)
    [SigmaFinite μ] [Fintype κ] [LinearOrder κ] [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis κ ℂ V) {L : ℕ} (k : ℕ) (α : ExteriorAlgebra ℂ V) {F : W → ⋀[ℂ]^L V}
    (hF : ∀ s : Set.powersetCard κ L, Integrable (fun x ↦ (b.exteriorPower L).repr (F x) s) μ) :
    ∫ x : Fin k → W, b.topIntegral (α * (List.ofFn fun r : Fin k ↦
        (F (x r) : ExteriorAlgebra ℂ V)).prod) ∂(Measure.pi fun _ : Fin k ↦ μ) =
      b.topIntegral (α * ((integralExteriorPower μ b F : ExteriorAlgebra ℂ V) ^ k)) :=
  integral_pi_topIntegral_mul_prod_rclike μ b k α hF

/-- **Multivector Fubini theorem on `W^k` (unweighted exterior power form).** -/
theorem integral_pi_topIntegral_prod {W κ V : Type*} [MeasurableSpace W] (μ : Measure W)
    [SigmaFinite μ] [Fintype κ] [LinearOrder κ] [AddCommGroup V] [Module ℂ V]
    (b : Module.Basis κ ℂ V) {L : ℕ} (k : ℕ) {F : W → ⋀[ℂ]^L V}
    (hF : ∀ s : Set.powersetCard κ L, Integrable (fun x ↦ (b.exteriorPower L).repr (F x) s) μ) :
    ∫ x : Fin k → W, b.topIntegral (List.ofFn fun r : Fin k ↦
        (F (x r) : ExteriorAlgebra ℂ V)).prod ∂(Measure.pi fun _ : Fin k ↦ μ) =
      b.topIntegral ((integralExteriorPower μ b F : ExteriorAlgebra ℂ V) ^ k) := by
  simpa only [one_mul] using integral_pi_topIntegral_mul_prod μ b k 1 hF

/-- **Multivector Fubini theorem on `W^k` (real form with left exterior factor).** -/
theorem integral_pi_topIntegral_mul_prod_real {W κ V : Type*} [MeasurableSpace W] (μ : Measure W)
    [SigmaFinite μ] [Fintype κ] [LinearOrder κ] [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis κ ℝ V) {L : ℕ} (k : ℕ) (α : ExteriorAlgebra ℝ V) {F : W → ⋀[ℝ]^L V}
    (hF : ∀ s : Set.powersetCard κ L, Integrable (fun x ↦ (b.exteriorPower L).repr (F x) s) μ) :
    ∫ x : Fin k → W, b.topIntegral (α * (List.ofFn fun r : Fin k ↦
        (F (x r) : ExteriorAlgebra ℝ V)).prod) ∂(Measure.pi fun _ : Fin k ↦ μ) =
      b.topIntegral (α * ((integralExteriorPowerReal μ b F : ExteriorAlgebra ℝ V) ^ k)) :=
  integral_pi_topIntegral_mul_prod_rclike μ b k α hF

/-! ### 3. Gram `L`-Vectors, Moment Integrability, and Partition/Correlation Formulas -/

private lemma natDegree_hasseDeriv_le {R : Type*} [Semiring R] (r : ℕ) (P : R[X]) :
    (Polynomial.hasseDeriv r P).natDegree ≤ P.natDegree - r := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun d hd ↦ ?_
  rw [Polynomial.hasseDeriv_coeff]
  by_cases hPr : P.natDegree < d + r
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hPr, mul_zero]
  · omega

private lemma strictMono_fin_upper_bound {L N : ℕ} (e : Fin L ↪o Fin N) (k : Fin L) :
    (e k : ℕ) ≤ N - L + k.val := by
  have hsub : (Finset.Ici k).map e.toEmbedding ⊆ Finset.Ici (e k) := fun _ hx ↦
    let ⟨j, hj, hje⟩ := Finset.mem_map.mp hx
    Finset.mem_Ici.mpr (hje ▸ e.monotone (Finset.mem_Ici.mp hj))
  have hcard := (Finset.card_map e.toEmbedding).symm.trans_le (Finset.card_le_card hsub)
  rw [Fin.card_Ici, Fin.card_Ici] at hcard; have hk := k.isLt; have hek := (e k).isLt; omega

/-- **Degree bound on Hasse-Wronskians of degree-bounded polynomial families.** -/
theorem natDegree_hasseWronskian_le {R : Type*} [CommRing R] {L M : ℕ}
    {p : Fin (L * M) → R[X]} (hdeg : ∀ n : Fin (L * M), (p n).natDegree ≤ n.val)
    (t : Set.powersetCard (Fin (L * M)) L) :
    (Polynomial.hasseWronskian
      (fun k ↦ p (Set.powersetCard.ofFinEmbEquiv.symm t k))).natDegree ≤ L ^ 2 * (M - 1) := by
  let e := Set.powersetCard.ofFinEmbEquiv.symm t
  rw [Polynomial.hasseWronskian_def, Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]; refine ⟨Nat.zero_le _, fun σ _ ↦ ?_⟩
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  by_cases hle : ∀ k : Fin L, (σ k).val ≤ (p (e k)).natDegree
  · refine (Polynomial.natDegree_prod_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ ↦ (natDegree_hasseDeriv_le (σ k).val (p (e k))).trans
      (Nat.sub_le_sub_right (hdeg (e k)) _)).trans ?_
    have hadd : (∑ k : Fin L, ((e k).val - (σ k).val)) + ∑ k : Fin L, (σ k).val =
        ∑ k : Fin L, (e k).val := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ Nat.sub_add_cancel ((hle k).trans (hdeg (e k)))
    have hσsum : ∑ k : Fin L, (σ k).val = ∑ k : Fin L, k.val :=
      Equiv.sum_comp σ fun j : Fin L ↦ j.val
    have hebound : ∑ k : Fin L, (e k).val ≤ ∑ k : Fin L, (L * M - L + k.val) :=
      Finset.sum_le_sum fun k _ ↦ strictMono_fin_upper_bound e k
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hebound
    have htarget : L * (L * M - L) = L ^ 2 * (M - 1) := by
      rcases M with _ | M <;> simp [Nat.mul_add, sq]; ring
    omega
  · push Not at hle; obtain ⟨k₀, hk₀⟩ := hle
    rw [Finset.prod_eq_zero (i := k₀) (Finset.mem_univ k₀)
      (Polynomial.hasseDeriv_eq_zero_of_lt_natDegree _ _ hk₀), Polynomial.natDegree_zero]
    exact Nat.zero_le _

private lemma integrable_eval_poly_mul_of_moments_rclike {𝕜 W : Type*} [RCLike 𝕜]
    [MeasurableSpace W] {μ : Measure W} {coord : W → 𝕜} {u : W → 𝕜} {D : ℕ}
    (hmom : ∀ k ≤ D, Integrable (fun x : W ↦ coord x ^ k * u x) μ) {P : 𝕜[X]}
    (hP : P.natDegree ≤ D) : Integrable (fun x : W ↦ P.eval (coord x) * u x) μ := by
  have hfun : (fun x : W ↦ P.eval (coord x) * u x) =
      fun x : W ↦ ∑ k ∈ Finset.range (P.natDegree + 1), P.coeff k * (coord x ^ k * u x) := by
    ext x; rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]; simp_rw [mul_assoc]
  rw [hfun]; exact integrable_finsetSum _ fun k hk ↦
    (hmom k ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hP)).const_mul _

/-- Polynomial-moment integrability implies coordinatewise integrability of
`weightedPolyBlade coord L p u` for degree-bounded `p : Fin (L * M) → ℂ[X]`. -/
theorem integrable_weightedPolyBlade_of_moments {W : Type*} [MeasurableSpace W] {μ : Measure W}
    {coord : W → ℂ} {L M : ℕ} {p : Fin (L * M) → ℂ[X]}
    (hdeg : ∀ n : Fin (L * M), (p n).natDegree ≤ n.val) {u : W → ℂ}
    (hmom : ∀ k ≤ L ^ 2 * (M - 1), Integrable (fun x : W ↦ coord x ^ k * u x) μ)
    (t : Set.powersetCard (Fin (L * M)) L) : Integrable (fun x : W ↦
      ((Pi.basisFun ℂ (Fin (L * M))).exteriorPower L).repr
        (weightedPolyBlade coord L p u x) t) μ := by
  simp_rw [repr_weightedPolyBlade, wronskianEval_def]
  exact integrable_eval_poly_mul_of_moments_rclike hmom (natDegree_hasseWronskian_le hdeg t)

/-- Real polynomial-moment integrability implies coordinatewise integrability of
`weightedPolyBlade coord L p w` over `ℝ`. -/
theorem integrable_weightedPolyBlade_real_of_moments {W : Type*} [MeasurableSpace W]
    {μ : Measure W} {coord : W → ℝ} {L M : ℕ} {p : Fin (L * M) → ℝ[X]}
    (hdeg : ∀ n : Fin (L * M), (p n).natDegree ≤ n.val) {w : W → ℝ}
    (hmom : ∀ k ≤ L ^ 2 * (M - 1), Integrable (fun x : W ↦ coord x ^ k * w x) μ)
    (t : Set.powersetCard (Fin (L * M)) L) : Integrable (fun x : W ↦
      ((Pi.basisFun ℝ (Fin (L * M))).exteriorPower L).repr
        (weightedPolyBlade coord L p w x) t) μ := by
  simp_rw [repr_weightedPolyBlade, wronskianEval_def]
  exact integrable_eval_poly_mul_of_moments_rclike hmom (natDegree_hasseWronskian_le hdeg t)

private def coeffLowerMatrix {R : Type*} [CommRing R] {N : ℕ} (q : Fin N → R[X]) :
    Matrix (Fin N) (Fin N) R := Matrix.of fun n k ↦ (q n).coeff k.val

private lemma det_coeffLowerMatrix_of_isCompleteMonicFamily {R : Type*} [CommRing R] {N : ℕ}
    {q : Fin N → R[X]} (hq : Polynomial.IsCompleteMonicFamily q) :
    (coeffLowerMatrix q).det = 1 := by
  have hq' := (Polynomial.isCompleteMonicFamily_iff q).mp hq
  rw [Matrix.det_of_isLowerTriangular (coeffLowerMatrix q) fun {n k} (hnk : n < k) ↦
    Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hq' n).2.le hnk)]
  exact Finset.prod_eq_one fun n _ ↦ by
    change (q n).coeff n.val = 1; rw [← (hq' n).2]; exact (hq' n).1.leadingCoeff

private lemma poly_eq_sum_coeffLowerMatrix {R : Type*} [CommRing R] {N : ℕ}
    {q : Fin N → R[X]} (hdeg : ∀ n : Fin N, (q n).natDegree ≤ n.val) (n : Fin N) :
    q n = ∑ k : Fin N, Polynomial.C (coeffLowerMatrix q n k) * monomialFamily R N k := by
  by_cases h0 : q n = 0
  · simp [h0, coeffLowerMatrix]
  · simp only [coeffLowerMatrix, Matrix.of_apply, monomialFamily_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ Polynomial.C ((q n).coeff k) * Polynomial.X ^ k) N]
    simpa only [Polynomial.C_mul_X_pow_eq_monomial] using
      Polynomial.as_sum_range' (q n) N (lt_of_le_of_lt (hdeg n) n.isLt)

private lemma polyBlade_eq_map_coeffLowerMatrix {R : Type*} [CommRing R] {N : ℕ} (L : ℕ)
    {q : Fin N → R[X]} (hdeg : ∀ n : Fin N, (q n).natDegree ≤ n.val) (z : R) :
    polyBlade L q z =
      exteriorPower.map L (coeffLowerMatrix q).toLin' (polyBlade L (monomialFamily R N) z) := by
  rw [polyBlade_def, polyBlade_def, exteriorPower.map_apply_ιMulti]; congr 1; funext ℓ n
  simp only [Function.comp_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  conv_lhs => rw [poly_eq_sum_coeffLowerMatrix hdeg n]
  rw [map_sum, Polynomial.eval_finsetSum]; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← Polynomial.smul_eq_C_mul, map_smul, Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
      Polynomial.eval_C]

/-- **Unit-determinant linear equivalence between complete monic blade curves.** -/
theorem exists_det_one_polyBlade_eq_map {R : Type*} [CommRing R] {N : ℕ} (L : ℕ)
    {q₁ q₂ : Fin N → R[X]} (hq₁ : Polynomial.IsCompleteMonicFamily q₁)
    (hq₂ : Polynomial.IsCompleteMonicFamily q₂) :
    ∃ B : Matrix (Fin N) (Fin N) R, B.det = 1 ∧
      ∀ z : R, polyBlade L q₂ z = exteriorPower.map L B.toLin' (polyBlade L q₁ z) := by
  have hq₁' := (Polynomial.isCompleteMonicFamily_iff q₁).mp hq₁
  have hq₂' := (Polynomial.isCompleteMonicFamily_iff q₂).mp hq₂
  have hd₁ := det_coeffLowerMatrix_of_isCompleteMonicFamily hq₁
  refine ⟨coeffLowerMatrix q₂ * (coeffLowerMatrix q₁)⁻¹, ?_, fun z ↦ ?_⟩
  · rw [Matrix.det_mul, det_coeffLowerMatrix_of_isCompleteMonicFamily hq₂, Matrix.det_nonsing_inv,
      hd₁, Ring.inverse_one, mul_one]
  · rw [polyBlade_eq_map_coeffLowerMatrix L (fun n ↦ (hq₂' n).2.le) z,
      polyBlade_eq_map_coeffLowerMatrix L (fun n ↦ (hq₁' n).2.le) z, ← LinearMap.comp_apply,
      ← exteriorPower.map_comp, ← Matrix.toLin'_mul, mul_assoc,
      Matrix.nonsing_inv_mul _ (hd₁ ▸ isUnit_one), mul_one]

/-- Complex **Gram `L`-vector** `\gamma = \int_W \widetilde{\omega}(x)\,d\mu(x)` in
`⋀[ℂ]^L (Fin (L * M) → ℂ)`. -/
def gramVector {W : Type*} [MeasurableSpace W] (μ : Measure W) (coord : W → ℂ)
    (L M : ℕ) (p : Fin (L * M) → ℂ[X]) (u : W → ℂ) : ⋀[ℂ]^L (Fin (L * M) → ℂ) :=
  integralExteriorPower μ (Pi.basisFun ℂ (Fin (L * M))) (weightedPolyBlade coord L p u)

/-- Definitional unfolding of `gramVector`. -/
theorem gramVector_def {W : Type*} [MeasurableSpace W] (μ : Measure W) (coord : W → ℂ)
    (L M : ℕ) (p : Fin (L * M) → ℂ[X]) (u : W → ℂ) : gramVector μ coord L M p u =
      integralExteriorPower μ (Pi.basisFun ℂ (Fin (L * M)))
        (weightedPolyBlade coord L p u) := by rfl

/-- Real **Gram `L`-vector** `\gamma = \int_W \widetilde{\omega}(x)\,d\mu(x)` in
`⋀[ℝ]^L (Fin (L * M) → ℝ)`. -/
def realGramVector {W : Type*} [MeasurableSpace W] (μ : Measure W) (coord : W → ℝ)
    (L M : ℕ) (p : Fin (L * M) → ℝ[X]) (w : W → ℝ) : ⋀[ℝ]^L (Fin (L * M) → ℝ) :=
  integralExteriorPowerReal μ (Pi.basisFun ℝ (Fin (L * M))) (weightedPolyBlade coord L p w)

/-- Definitional unfolding of `realGramVector`. -/
theorem realGramVector_def {W : Type*} [MeasurableSpace W] (μ : Measure W) (coord : W → ℝ)
    (L M : ℕ) (p : Fin (L * M) → ℝ[X]) (w : W → ℝ) : realGramVector μ coord L M p w =
      integralExteriorPowerReal μ (Pi.basisFun ℝ (Fin (L * M)))
        (weightedPolyBlade coord L p w) := by rfl

@[simp, grind =]
theorem repr_gramVector {W : Type*} [MeasurableSpace W] (μ : Measure W) (coord : W → ℂ)
    (L M : ℕ) (p : Fin (L * M) → ℂ[X]) (u : W → ℂ) (t : Set.powersetCard (Fin (L * M)) L) :
    ((Pi.basisFun ℂ (Fin (L * M))).exteriorPower L).repr (gramVector μ coord L M p u) t =
      ∫ x : W, wronskianEval (fun k ↦ p (Set.powersetCard.ofFinEmbEquiv.symm t k))
        (coord x) * u x ∂μ := by
  rw [gramVector_def, repr_integralExteriorPower]; simp_rw [repr_weightedPolyBlade]

@[simp, grind =]
theorem repr_realGramVector {W : Type*} [MeasurableSpace W] (μ : Measure W) (coord : W → ℝ)
    (L M : ℕ) (p : Fin (L * M) → ℝ[X]) (w : W → ℝ) (t : Set.powersetCard (Fin (L * M)) L) :
    ((Pi.basisFun ℝ (Fin (L * M))).exteriorPower L).repr (realGramVector μ coord L M p w) t =
      ∫ x : W, wronskianEval (fun k ↦ p (Set.powersetCard.ofFinEmbEquiv.symm t k))
        (coord x) * w x ∂μ := by
  rw [realGramVector_def, repr_integralExteriorPowerReal]; simp_rw [repr_weightedPolyBlade]

/-- Grassmann basis expansion of `gramVector`. -/
theorem gramVector_eq_sum {W : Type*} [MeasurableSpace W] (μ : Measure W) (coord : W → ℂ)
    (L M : ℕ) (p : Fin (L * M) → ℂ[X]) (u : W → ℂ) :
    gramVector μ coord L M p u = ∑ t : Set.powersetCard (Fin (L * M)) L,
      (∫ x : W, wronskianEval (fun k ↦ p (Set.powersetCard.ofFinEmbEquiv.symm t k)) (coord x) *
        u x ∂μ) • (Pi.basisFun ℂ (Fin (L * M))).exteriorPower L t := by
  rw [gramVector_def, integralExteriorPower_def]; simp_rw [repr_weightedPolyBlade]

/-- Coordinatewise integrability of `weightedPolyBlade` across complete monic families. -/
theorem integrable_weightedPolyBlade_of_isCompleteMonicFamily {W : Type*} [MeasurableSpace W]
    {μ : Measure W} {coord : W → ℂ} {N L : ℕ} {p₁ p₂ : Fin N → ℂ[X]}
    (hp₁ : Polynomial.IsCompleteMonicFamily p₁) (hp₂ : Polynomial.IsCompleteMonicFamily p₂)
    {u : W → ℂ} (hint : ∀ s, Integrable (fun x ↦
      ((Pi.basisFun ℂ (Fin N)).exteriorPower L).repr (weightedPolyBlade coord L p₁ u x) s) μ)
    (t : Set.powersetCard (Fin N) L) : Integrable (fun x ↦
      ((Pi.basisFun ℂ (Fin N)).exteriorPower L).repr (weightedPolyBlade coord L p₂ u x) t) μ := by
  obtain ⟨B, _, hB⟩ := exists_det_one_polyBlade_eq_map L hp₁ hp₂
  simp_rw [fun x : W ↦ show weightedPolyBlade coord L p₂ u x = exteriorPower.map L B.toLin'
    (weightedPolyBlade coord L p₁ u x) from by simp [weightedPolyBlade_def, hB (coord x)]]
  exact integrable_repr_map_exteriorPower (Pi.basisFun ℂ (Fin N)) (Pi.basisFun ℂ (Fin N)) _ hint t

/-- **Invariance of `hyperpfaffianVec` of `gramVector` across complete monic families.** -/
theorem hyperpfaffianVec_gramVector_eq {W : Type*} [MeasurableSpace W] (μ : Measure W)
    (coord : W → ℂ) {L M : ℕ} (hL : Even L) {p₁ p₂ : Fin (L * M) → ℂ[X]}
    (hp₁ : Polynomial.IsCompleteMonicFamily p₁) (hp₂ : Polynomial.IsCompleteMonicFamily p₂)
    {u : W → ℂ} (hint : ∀ s, Integrable (fun x ↦
      ((Pi.basisFun ℂ (Fin (L * M))).exteriorPower L).repr
        (weightedPolyBlade coord L p₁ u x) s) μ) :
    hyperpfaffianVec L M (gramVector μ coord L M p₁ u) =
      hyperpfaffianVec L M (gramVector μ coord L M p₂ u) := by
  obtain ⟨B, hdet, hB⟩ := exists_det_one_polyBlade_eq_map L hp₁ hp₂
  have hgram : gramVector μ coord L M p₂ u =
      exteriorPower.map L B.toLin' (gramVector μ coord L M p₁ u) := by
    rw [gramVector_def, gramVector_def, show weightedPolyBlade coord L p₂ u = fun x : W ↦
        exteriorPower.map L B.toLin' (weightedPolyBlade coord L p₁ u x) from funext fun x ↦ by
        simp [weightedPolyBlade_def, hB (coord x)], ← map_integralExteriorPower _ _ _ _ hint]
  rw [hgram, hyperpfaffianVec_map_toLin' hL B, hdet, one_mul]

/-- **Divided-power exterior identity for `unifiedPartitionFn`.** -/
theorem unifiedPartitionFn_eq_inv_factorial_mul_topIntegral_gramVector {W : Type*}
    [MeasurableSpace W] (μ : Measure W) [SigmaFinite μ] (coord : W → ℂ) {L M : ℕ}
    {p : Fin (L * M) → ℂ[X]} (hp : Polynomial.IsCompleteMonicFamily p) {u : W → ℂ}
    (hint : ∀ s, Integrable (fun x ↦
      ((Pi.basisFun ℂ (Fin (L * M))).exteriorPower L).repr (weightedPolyBlade coord L p u x) s) μ) :
    unifiedPartitionFn μ coord M (L ^ 2) u = ((M.factorial : ℂ)⁻¹) *
      (Pi.basisFun ℂ (Fin (L * M))).topIntegral
        ((gramVector μ coord L M p u : ExteriorAlgebra ℂ (Fin (L * M) → ℂ)) ^ M) := by
  rw [unifiedPartitionFn_eq_integral_topIntegral_weightedPolyBlade μ coord hp u,
    integral_pi_topIntegral_prod μ (Pi.basisFun ℂ (Fin (L * M))) M hint, ← gramVector_def]

/-- **Hyperpfaffian partition function formula (`eq:Z` left, coordinatewise-integrable form).** -/
theorem unifiedPartitionFn_eq_hyperpfaffianVec_of_integrable {W : Type*} [MeasurableSpace W]
    (μ : Measure W) [SigmaFinite μ] (coord : W → ℂ) {L M : ℕ} (hL : Even L) (hL0 : 0 < L)
    {p : Fin (L * M) → ℂ[X]} (hp : Polynomial.IsCompleteMonicFamily p) {u : W → ℂ}
    (hint : ∀ s, Integrable (fun x ↦
      ((Pi.basisFun ℂ (Fin (L * M))).exteriorPower L).repr (weightedPolyBlade coord L p u x) s) μ) :
    unifiedPartitionFn μ coord M (L ^ 2) u = hyperpfaffianVec L M (gramVector μ coord L M p u) := by
  rw [unifiedPartitionFn_eq_inv_factorial_mul_topIntegral_gramVector μ coord hp hint,
    ← hyperpfaffianVec_eq_inv_factorial_mul_topIntegral hL hL0]

/-- **Hyperpfaffian partition function formula (`eq:Z` left, polynomial-moment form).** -/
theorem unifiedPartitionFn_eq_hyperpfaffianVec {W : Type*} [MeasurableSpace W]
    (μ : Measure W) [SigmaFinite μ] (coord : W → ℂ) {L M : ℕ} (hL : Even L) (hL0 : 0 < L)
    {p : Fin (L * M) → ℂ[X]} (hp : Polynomial.IsCompleteMonicFamily p) {u : W → ℂ}
    (hmom : ∀ k ≤ L ^ 2 * (M - 1), Integrable (fun x : W ↦ coord x ^ k * u x) μ) :
    unifiedPartitionFn μ coord M (L ^ 2) u = hyperpfaffianVec L M (gramVector μ coord L M p u) :=
  unifiedPartitionFn_eq_hyperpfaffianVec_of_integrable μ coord hL hL0 hp
    (integrable_weightedPolyBlade_of_moments
      (fun n ↦ ((Polynomial.isCompleteMonicFamily_iff p).mp hp n).2.le) hmom)

private lemma wronskianEval_map_algebraMap_real_complex {L : ℕ} (f : Fin L → ℝ[X]) (x : ℝ) :
    wronskianEval (fun k ↦ (f k).map (algebraMap ℝ ℂ)) (x : ℂ) = ((wronskianEval f x : ℝ) : ℂ) := by
  rw [wronskianEval_eq_det, wronskianEval_eq_det]
  change _ = (algebraMap ℝ ℂ)
    (Matrix.of fun ℓ k : Fin L ↦ (Polynomial.hasseDeriv ℓ.val (f k)).eval x).det
  rw [RingHom.map_det]; congr 1; ext ℓ k
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.of_apply,
    Polynomial.hasseDeriv_map, Polynomial.eval_map]
  symm; exact Polynomial.hom_eval₂ _ (RingHom.id ℝ) (algebraMap ℝ ℂ) x

private lemma isCompleteMonicFamily_map_real_complex {N : ℕ} {p : Fin N → ℝ[X]}
    (hp : Polynomial.IsCompleteMonicFamily p) :
    Polynomial.IsCompleteMonicFamily (fun n ↦ (p n).map (algebraMap ℝ ℂ)) := by
  have hp' := (Polynomial.isCompleteMonicFamily_iff p).mp hp
  exact (Polynomial.isCompleteMonicFamily_iff _).mpr fun n ↦
    ⟨(hp' n).1.map (algebraMap ℝ ℂ), ((hp' n).1.natDegree_map (algebraMap ℝ ℂ)).trans (hp' n).2⟩

/-- Compatibility between `realGramVector` and `gramVector` inside `hyperpfaffianVec`. -/
theorem ofReal_hyperpfaffianVec_realGramVector {W : Type*} [MeasurableSpace W] (μ : Measure W)
    (coordℝ : W → ℝ) (L M : ℕ) (pℝ : Fin (L * M) → ℝ[X]) (w : W → ℝ) :
    ((hyperpfaffianVec L M (realGramVector μ coordℝ L M pℝ w) : ℝ) : ℂ) =
      hyperpfaffianVec L M (gramVector μ (fun x ↦ (coordℝ x : ℂ)) L M
        (fun n ↦ (pℝ n).map (algebraMap ℝ ℂ)) (fun x ↦ (w x : ℂ))) := by
  change (algebraMap ℝ ℂ) (hyperpfaffianVec L M (realGramVector μ coordℝ L M pℝ w)) = _
  rw [hyperpfaffianVec_def, hyperpfaffianVec_def, exteriorPower.hyperpfaffian_def,
    exteriorPower.hyperpfaffian_def, RingHom.map_hyperpfaffianCoeff]
  congr 1; funext t; simp only [Function.comp_apply, repr_realGramVector, repr_gramVector]
  refine (integral_ofReal (𝕜 := ℂ)).symm.trans (integral_congr_ae (Filter.Eventually.of_forall
    fun x ↦ ?_))
  simp [wronskianEval_map_algebraMap_real_complex]

/-- **Real hyperpfaffian partition function formula (`eq:Z` left, coordinatewise form).** -/
theorem betaPartitionFn_eq_hyperpfaffianVec_real_of_integrable {W : Type*} [MeasurableSpace W]
    (μ : Measure W) [SigmaFinite μ] (coordℝ : W → ℝ) {L M : ℕ} (hL : Even L) (hL0 : 0 < L)
    {pℝ : Fin (L * M) → ℝ[X]} (hp : Polynomial.IsCompleteMonicFamily pℝ) {w : W → ℝ}
    (hint : ∀ s, Integrable (fun x ↦
      ((Pi.basisFun ℝ (Fin (L * M))).exteriorPower L).repr
        (weightedPolyBlade coordℝ L pℝ w x) s) μ) :
    betaPartitionFn μ (fun x ↦ (coordℝ x : ℂ)) M (L ^ 2) w =
      hyperpfaffianVec L M (realGramVector μ coordℝ L M pℝ w) := by
  have hL_sq : Even (L ^ 2) := by rw [sq]; exact hL.mul_left L
  apply Complex.ofReal_injective
  rw [ofReal_betaPartitionFn_eq_unifiedPartitionFn μ (isBetaGauge_ofReal_comp coordℝ) M hL_sq w,
    funext (complexEnsembleWeight_one M (L ^ 2) w), ofReal_hyperpfaffianVec_realGramVector]
  refine unifiedPartitionFn_eq_hyperpfaffianVec_of_integrable μ (fun x ↦ (coordℝ x : ℂ)) hL hL0
    (isCompleteMonicFamily_map_real_complex hp) fun s ↦ ((hint s).ofReal (𝕜 := ℂ)).congr
    (Filter.Eventually.of_forall fun x ↦ by simp [wronskianEval_map_algebraMap_real_complex])

/-- **Real hyperpfaffian partition function formula (`eq:Z` left, moment form).** -/
theorem betaPartitionFn_eq_hyperpfaffianVec_real {W : Type*} [MeasurableSpace W]
    (μ : Measure W) [SigmaFinite μ] (coordℝ : W → ℝ) {L M : ℕ} (hL : Even L) (hL0 : 0 < L)
    {pℝ : Fin (L * M) → ℝ[X]} (hp : Polynomial.IsCompleteMonicFamily pℝ) {w : W → ℝ}
    (hmom : ∀ k ≤ L ^ 2 * (M - 1), Integrable (fun x : W ↦ coordℝ x ^ k * w x) μ) :
    betaPartitionFn μ (fun x ↦ (coordℝ x : ℂ)) M (L ^ 2) w =
      hyperpfaffianVec L M (realGramVector μ coordℝ L M pℝ w) :=
  betaPartitionFn_eq_hyperpfaffianVec_real_of_integrable μ coordℝ hL hL0 hp
    (integrable_weightedPolyBlade_real_of_moments
      (fun n ↦ ((Polynomial.isCompleteMonicFamily_iff pℝ).mp hp n).2.le) hmom)

/-- **Divided-power Gram `L`-vector correlation formula (`eq:Z` right, coordinatewise form).** -/
theorem unifiedCorrelationFn_eq_topIntegral_gramVector_of_integrable {W : Type*}
    [MeasurableSpace W] (μ : Measure W) [SigmaFinite μ] (coord : W → ℂ) {L M m : ℕ}
    (hm : m ≤ M) {p : Fin (L * M) → ℂ[X]} (hp : Polynomial.IsCompleteMonicFamily p) {u : W → ℂ}
    (hint : ∀ s, Integrable (fun x ↦
      ((Pi.basisFun ℂ (Fin (L * M))).exteriorPower L).repr (weightedPolyBlade coord L p u x) s) μ)
    (y : Fin m → W) :
    unifiedCorrelationFn μ coord hm (L ^ 2) u y =
      (unifiedPartitionFn μ coord M (L ^ 2) u)⁻¹ * (((M - m).factorial : ℂ)⁻¹) *
        (Pi.basisFun ℂ (Fin (L * M))).topIntegral
          ((List.ofFn fun j : Fin m ↦
              (weightedPolyBlade coord L p u (y j) : ExteriorAlgebra ℂ (Fin (L * M) → ℂ))).prod *
            ((gramVector μ coord L M p u : ExteriorAlgebra ℂ (Fin (L * M) → ℂ)) ^ (M - m))) := by
  rw [unifiedCorrelationFn_eq_integral_topIntegral_weightedPolyBlade μ coord hm hp u y,
    integral_pi_topIntegral_mul_prod μ (Pi.basisFun ℂ (Fin (L * M))) (M - m) _ hint,
    ← gramVector_def]

/-- **Divided-power Gram `L`-vector correlation formula (`eq:Z` right, polynomial-moment form).** -/
theorem unifiedCorrelationFn_eq_topIntegral_gramVector {W : Type*} [MeasurableSpace W]
    (μ : Measure W) [SigmaFinite μ] (coord : W → ℂ) {L M m : ℕ} (hm : m ≤ M)
    {p : Fin (L * M) → ℂ[X]} (hp : Polynomial.IsCompleteMonicFamily p) {u : W → ℂ}
    (hmom : ∀ k ≤ L ^ 2 * (M - 1), Integrable (fun x : W ↦ coord x ^ k * u x) μ)
    (y : Fin m → W) :
    unifiedCorrelationFn μ coord hm (L ^ 2) u y =
      (unifiedPartitionFn μ coord M (L ^ 2) u)⁻¹ * (((M - m).factorial : ℂ)⁻¹) *
        (Pi.basisFun ℂ (Fin (L * M))).topIntegral
          ((List.ofFn fun j : Fin m ↦
              (weightedPolyBlade coord L p u (y j) : ExteriorAlgebra ℂ (Fin (L * M) → ℂ))).prod *
            ((gramVector μ coord L M p u : ExteriorAlgebra ℂ (Fin (L * M) → ℂ)) ^ (M - m))) :=
  unifiedCorrelationFn_eq_topIntegral_gramVector_of_integrable μ coord hm hp
    (integrable_weightedPolyBlade_of_moments
      (fun n ↦ ((Polynomial.isCompleteMonicFamily_iff p).mp hp n).2.le) hmom) y

/-- **Invariance of the `eq:Z` correlation top-integral across complete monic families.** -/
theorem topIntegral_prod_weightedPolyBlade_mul_gramVector_pow_eq {W : Type*} [MeasurableSpace W]
    (μ : Measure W) [SigmaFinite μ] (coord : W → ℂ) {L M m : ℕ} (hm : m ≤ M)
    {p₁ p₂ : Fin (L * M) → ℂ[X]} (hp₁ : Polynomial.IsCompleteMonicFamily p₁)
    (hp₂ : Polynomial.IsCompleteMonicFamily p₂) {u : W → ℂ}
    (hint₁ : ∀ s, Integrable (fun x ↦
      ((Pi.basisFun ℂ (Fin (L * M))).exteriorPower L).repr
        (weightedPolyBlade coord L p₁ u x) s) μ) (y : Fin m → W) :
    (Pi.basisFun ℂ (Fin (L * M))).topIntegral
        ((List.ofFn fun j : Fin m ↦
            (weightedPolyBlade coord L p₁ u (y j) : ExteriorAlgebra ℂ (Fin (L * M) → ℂ))).prod *
          ((gramVector μ coord L M p₁ u : ExteriorAlgebra ℂ (Fin (L * M) → ℂ)) ^ (M - m))) =
      (Pi.basisFun ℂ (Fin (L * M))).topIntegral
        ((List.ofFn fun j : Fin m ↦
            (weightedPolyBlade coord L p₂ u (y j) : ExteriorAlgebra ℂ (Fin (L * M) → ℂ))).prod *
          ((gramVector μ coord L M p₂ u : ExteriorAlgebra ℂ (Fin (L * M) → ℂ)) ^ (M - m))) := by
  have heq (p : Fin (L * M) → ℂ[X]) (hp : Polynomial.IsCompleteMonicFamily p)
      (hint : ∀ s, Integrable (fun x ↦
        ((Pi.basisFun ℂ (Fin (L * M))).exteriorPower L).repr
          (weightedPolyBlade coord L p u x) s) μ) :
      (Pi.basisFun ℂ (Fin (L * M))).topIntegral ((List.ofFn fun j : Fin m ↦
          (weightedPolyBlade coord L p u (y j) : ExteriorAlgebra ℂ (Fin (L * M) → ℂ))).prod *
        ((gramVector μ coord L M p u : ExteriorAlgebra ℂ (Fin (L * M) → ℂ)) ^ (M - m))) =
      ∫ x : Fin (M - m) → W, (∏ j : Fin M, ∏ k ∈ Finset.Ioi j,
        (coord (concatConfig hm y x k) - coord (concatConfig hm y x j)) ^ (L ^ 2)) *
        ∏ l : Fin M, u (concatConfig hm y x l) ∂(Measure.pi fun _ : Fin (M - m) ↦ μ) := by
    rw [gramVector_def,
      ← integral_pi_topIntegral_mul_prod μ (Pi.basisFun ℂ (Fin (L * M))) (M - m) _ hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [← List.prod_append, ← list_ofFn_concatConfig hm
      (fun w ↦ (weightedPolyBlade coord L p u w : ExteriorAlgebra ℂ (Fin (L * M) → ℂ))) y x,
      topIntegral_prod_weightedPolyBlade coord hp u (concatConfig hm y x)]
  rw [heq p₁ hp₁ hint₁, heq p₂ hp₂
    (integrable_weightedPolyBlade_of_isCompleteMonicFamily hp₁ hp₂ hint₁)]

/-! ### 4. Adapted Polynomial Family, Prefix Vanishing, and Complementary Projection -/

/-- Shifted monomial tuple `\mathbf{q}_y(X) = (1, X - y, \ldots, (X - y)^{L - 1})`. -/
def nodeShiftPoly {R : Type*} [CommRing R] (L : ℕ) (y : R) (ℓ : Fin L) : R[X] :=
  (Polynomial.X - Polynomial.C y) ^ (ℓ : ℕ)

/-- Definitional unfolding of `nodeShiftPoly`. -/
theorem nodeShiftPoly_def {R : Type*} [CommRing R] (L : ℕ) (y : R) (ℓ : Fin L) :
    nodeShiftPoly L y ℓ = (Polynomial.X - Polynomial.C y) ^ (ℓ : ℕ) := by rfl

@[simp, grind =]
theorem eval_nodeShiftPoly {R : Type*} [CommRing R] (L : ℕ) (y x : R) (ℓ : Fin L) :
    (nodeShiftPoly L y ℓ).eval x = (x - y) ^ (ℓ : ℕ) := by simp [nodeShiftPoly_def]

/-- Single-node factor polynomial `s_y(X) = (X - y)^L`. -/
def nodeFactorPoly {R : Type*} [CommRing R] (L : ℕ) (y : R) : R[X] :=
  (Polynomial.X - Polynomial.C y) ^ L

/-- Definitional unfolding of `nodeFactorPoly`. -/
theorem nodeFactorPoly_def {R : Type*} [CommRing R] (L : ℕ) (y : R) :
    nodeFactorPoly L y = (Polynomial.X - Polynomial.C y) ^ L := by rfl

@[simp, grind =]
theorem eval_nodeFactorPoly {R : Type*} [CommRing R] (L : ℕ) (y x : R) :
    (nodeFactorPoly L y).eval x = (x - y) ^ L := by simp [nodeFactorPoly_def]

/-- Multi-node factor polynomial `s_{\mathbf{y}}(X) = \prod_{j < m} (X - y_j)^L`. -/
def nodesProdPoly {R : Type*} [CommRing R] {m : ℕ} (L : ℕ) (y : Fin m → R) : R[X] :=
  ∏ j : Fin m, nodeFactorPoly L (y j)

/-- Definitional unfolding of `nodesProdPoly`. -/
theorem nodesProdPoly_def {R : Type*} [CommRing R] {m : ℕ} (L : ℕ) (y : Fin m → R) :
    nodesProdPoly L y = ∏ j : Fin m, nodeFactorPoly L (y j) := by rfl

@[simp, grind =]
theorem eval_nodesProdPoly {R : Type*} [CommRing R] {m : ℕ} (L : ℕ) (y : Fin m → R) (x : R) :
    (nodesProdPoly L y).eval x = ∏ j : Fin m, (x - y j) ^ L := by
  simp [nodesProdPoly_def, Polynomial.eval_prod]

/-- Evaluating `s_{\mathbf{y}}(x)^L` produces `\prod_{j < m} (x - y_j)^{L^2}`. -/
theorem eval_nodesProdPoly_pow_eq {R : Type*} [CommRing R] {m : ℕ} (L : ℕ) (y : Fin m → R)
    (x : R) : ((nodesProdPoly L y).eval x) ^ L = ∏ j : Fin m, (x - y j) ^ (L ^ 2) := by
  rw [eval_nodesProdPoly, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [← pow_mul, sq]

/-- `nodesProdPoly L y` is monic over any commutative ring `R`. -/
theorem monic_nodesProdPoly {R : Type*} [CommRing R] {m : ℕ} (L : ℕ) (y : Fin m → R) :
    (nodesProdPoly L y).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun j _ ↦ (Polynomial.monic_X_sub_C (y j)).pow L

/-- Degree `natDegree (nodesProdPoly L y) = L * m` over any nontrivial commutative ring `R`. -/
theorem natDegree_nodesProdPoly {R : Type*} [CommRing R] [Nontrivial R] {m : ℕ} (L : ℕ)
    (y : Fin m → R) : (nodesProdPoly L y).natDegree = L * m := by
  simp_rw [nodesProdPoly_def, nodeFactorPoly_def]
  rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ (Polynomial.monic_X_sub_C (y j)).pow L]
  simp [(Polynomial.monic_X_sub_C _).natDegree_pow, mul_comm]

private lemma add_lt_mul_of_lt_mul_sub {L M m k : ℕ} (hm : m ≤ M) (hk : k < L * (M - m)) :
    L * m + k < L * M := by
  have hsum : L * m + L * (M - m) = L * M := by rw [← Nat.mul_add, Nat.add_sub_of_le hm]
  omega

/-- Adapted monic polynomial family `\mathbf{q}_{\mathbf{y}} : Fin (L * M) → R[X]`. -/
def adaptedMonicFamily {R : Type*} [CommRing R] (L : ℕ) {M m : ℕ} (hm : m ≤ M)
    (y : Fin m → R) (p : Fin (L * (M - m)) → R[X]) (i : Fin (L * M)) : R[X] :=
  if hi : (i : ℕ) < L * m then
    have hL0 : 0 < L := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi
    let j : Fin m := ⟨(i : ℕ) / L, (Nat.div_lt_iff_lt_mul hL0).mpr (Nat.mul_comm m L ▸ hi)⟩
    (∏ r ∈ Finset.Iio j, nodeFactorPoly L (y r)) *
      nodeShiftPoly L (y j) ⟨(i : ℕ) % L, Nat.mod_lt _ hL0⟩
  else
    p ⟨(i : ℕ) - L * m, by
      have := i.isLt; have := Nat.mul_add L m (M - m); rw [Nat.add_sub_of_le hm] at this; omega⟩ *
      nodesProdPoly L y

/-- Definitional unfolding of `adaptedMonicFamily`. -/
theorem adaptedMonicFamily_def {R : Type*} [CommRing R] (L : ℕ) {M m : ℕ} (hm : m ≤ M)
    (y : Fin m → R) (p : Fin (L * (M - m)) → R[X]) (i : Fin (L * M)) :
    adaptedMonicFamily L hm y p i = if hi : (i : ℕ) < L * m then
      have hL0 : 0 < L := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi
      let j : Fin m := ⟨(i : ℕ) / L, (Nat.div_lt_iff_lt_mul hL0).mpr (Nat.mul_comm m L ▸ hi)⟩
      (∏ r ∈ Finset.Iio j, nodeFactorPoly L (y r)) *
        nodeShiftPoly L (y j) ⟨(i : ℕ) % L, Nat.mod_lt _ hL0⟩
    else p ⟨(i : ℕ) - L * m, by
      have := i.isLt; have := Nat.mul_add L m (M - m); rw [Nat.add_sub_of_le hm] at this; omega⟩ *
      nodesProdPoly L y := by rfl

/-- Evaluation of `adaptedMonicFamily` on prefix indices `i < L * m`. -/
theorem adaptedMonicFamily_lt {R : Type*} [CommRing R] {L M m : ℕ} (hm : m ≤ M)
    (y : Fin m → R) (p : Fin (L * (M - m)) → R[X]) (i : Fin (L * M)) (hi : (i : ℕ) < L * m) :
    adaptedMonicFamily L hm y p i =
      have hL0 : 0 < L := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hi
      let j : Fin m := ⟨(i : ℕ) / L, (Nat.div_lt_iff_lt_mul hL0).mpr (Nat.mul_comm m L ▸ hi)⟩
      (∏ r ∈ Finset.Iio j, nodeFactorPoly L (y r)) *
        nodeShiftPoly L (y j) ⟨(i : ℕ) % L, Nat.mod_lt _ hL0⟩ := by
  rw [adaptedMonicFamily_def, dite_eq_left hi]

/-- Evaluation of `adaptedMonicFamily` on suffix indices `i ≥ L * m`. -/
theorem adaptedMonicFamily_ge {R : Type*} [CommRing R] {L M m : ℕ} (hm : m ≤ M)
    (y : Fin m → R) (p : Fin (L * (M - m)) → R[X]) (i : Fin (L * M)) (hi : L * m ≤ (i : ℕ)) :
    adaptedMonicFamily L hm y p i = p ⟨(i : ℕ) - L * m, by
      have := i.isLt; have := Nat.mul_add L m (M - m); rw [Nat.add_sub_of_le hm] at this; omega⟩ *
      nodesProdPoly L y := by rw [adaptedMonicFamily_def, dite_eq_right (not_lt.mpr hi)]

/-- **Completeness and monicity of `adaptedMonicFamily`.** -/
theorem isCompleteMonicFamily_adaptedMonicFamily {R : Type*} [CommRing R] [Nontrivial R]
    (L : ℕ) {M m : ℕ} (hm : m ≤ M) (y : Fin m → R) {p : Fin (L * (M - m)) → R[X]}
    (hp : Polynomial.IsCompleteMonicFamily p) :
    Polynomial.IsCompleteMonicFamily (adaptedMonicFamily L hm y p) := by
  have hp' := (Polynomial.isCompleteMonicFamily_iff p).mp hp
  refine (Polynomial.isCompleteMonicFamily_iff _).mpr fun i ↦ ?_
  by_cases hi : (i : ℕ) < L * m
  · have hprod_mon (s : Finset (Fin m)) : (∏ r ∈ s, nodeFactorPoly L (y r)).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun r _ ↦ (Polynomial.monic_X_sub_C (y r)).pow L
    have hshift_mon (y₀ : R) (ℓ : Fin L) : (nodeShiftPoly L y₀ ℓ).Monic :=
      (Polynomial.monic_X_sub_C _).pow _
    rw [adaptedMonicFamily_lt hm y p i hi]; refine ⟨(hprod_mon _).mul (hshift_mon _ _), ?_⟩
    rw [(hprod_mon _).natDegree_mul (hshift_mon _ _)]
    simp_rw [nodeFactorPoly_def, nodeShiftPoly_def]
    rw [Polynomial.natDegree_prod_of_monic _ _ fun r _ ↦ (Polynomial.monic_X_sub_C (y r)).pow L]
    simp only [(Polynomial.monic_X_sub_C _).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one,
      Finset.sum_const, Fin.card_Iio, smul_eq_mul, mul_comm ((i : ℕ) / L) L, Nat.div_add_mod]
  · have hge : L * m ≤ (i : ℕ) := not_lt.mp hi
    rw [adaptedMonicFamily_ge hm y p i hge]
    refine ⟨(hp' _).1.mul (monic_nodesProdPoly L y), ?_⟩
    rw [(hp' _).1.natDegree_mul (monic_nodesProdPoly L y), (hp' _).2, natDegree_nodesProdPoly]
    exact Nat.sub_add_cancel hge

/-- Prefix index subset `{i : Fin (L * M) | i < L * m}` of the first `L * m` coordinates. -/
def prefixIndices (L M m : ℕ) : Finset (Fin (L * M)) :=
  Finset.univ.filter fun i : Fin (L * M) ↦ (i : ℕ) < L * m

/-- Definitional unfolding of `prefixIndices`. -/
theorem prefixIndices_def (L M m : ℕ) :
    prefixIndices L M m = Finset.univ.filter fun i : Fin (L * M) ↦ (i : ℕ) < L * m := by rfl

@[simp, grind =]
theorem mem_prefixIndices_iff (L M m : ℕ) (i : Fin (L * M)) :
    i ∈ prefixIndices L M m ↔ (i : ℕ) < L * m := by simp [prefixIndices_def]

@[simp, grind =]
theorem prefixIndices_add (L m₁ m₂ : ℕ) :
    prefixIndices L (m₁ + m₂) m₁ = exteriorPower.prefixFinset L m₁ m₂ := by
  ext i; simp [mem_prefixIndices_iff, exteriorPower.mem_prefixFinset_iff]

/-- Suffix order embedding `Fin (L * (M - m)) ↪o Fin (L * M)` shifting indices by `L * m`. -/
def suffixIndicesEmb (L : ℕ) {M m : ℕ} (hm : m ≤ M) : Fin (L * (M - m)) ↪o Fin (L * M) :=
  OrderEmbedding.ofStrictMono (fun k ↦ ⟨L * m + k.val, add_lt_mul_of_lt_mul_sub hm k.isLt⟩)
    (fun _ _ h ↦ Fin.mk_lt_mk.mpr (Nat.add_lt_add_left h (L * m)))

@[simp, grind =]
theorem val_suffixIndicesEmb (L : ℕ) {M m : ℕ} (hm : m ≤ M) (k : Fin (L * (M - m))) :
    (suffixIndicesEmb L hm k : ℕ) = L * m + k.val := by rfl

private lemma eval_hasseDeriv_adaptedMonicFamily_ge_eq_zero {R : Type*} [CommRing R]
    {L M m : ℕ} (hm : m ≤ M) (y : Fin m → R) (p : Fin (L * (M - m)) → R[X])
    {i : Fin (L * M)} (hi : L * m ≤ (i : ℕ)) (ℓ : Fin L) (j : Fin m) :
    (Polynomial.hasseDeriv ℓ.val (adaptedMonicFamily L hm y p i)).eval (y j) = 0 := by
  rw [adaptedMonicFamily_ge hm y p i hi, nodesProdPoly_def,
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), nodeFactorPoly_def, ← mul_assoc,
    Polynomial.hasseDeriv_mul, Polynomial.eval_finsetSum]
  refine Finset.sum_eq_zero fun ab hab ↦ ?_
  have hne : ab.2 ≠ L := by have := Finset.mem_antidiagonal.mp hab; have := ℓ.isLt; omega
  rw [Polynomial.eval_mul, Polynomial.eval_hasseDeriv_X_sub_C_pow_self, ite_eq_right hne, mul_zero]

private def prefixOrderEmb (L : ℕ) {M m : ℕ} (hm : m ≤ M) : Fin (L * m) ↪o Fin (L * M) :=
  OrderEmbedding.ofStrictMono
    (fun k ↦ ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.mul_le_mul_left L hm)⟩) (fun _ _ h ↦ h)

private def prefixExtendLin (R : Type*) [CommRing R] (L M m : ℕ) :
    (Fin (L * m) → R) →ₗ[R] (Fin (L * M) → R) where
  toFun v i := if hi : (i : ℕ) < L * m then v ⟨(i : ℕ), hi⟩ else 0
  map_add' _ _ := funext fun i ↦ by dsimp; split_ifs <;> simp
  map_smul' _ _ := funext fun i ↦ by dsimp; split_ifs <;> simp

private lemma polyBlade_adaptedMonicFamily_eq_map {R : Type*} [CommRing R] (L : ℕ) {M m : ℕ}
    (hm : m ≤ M) (y : Fin m → R) (p : Fin (L * (M - m)) → R[X]) (j : Fin m) :
    polyBlade L (adaptedMonicFamily L hm y p) (y j) =
      exteriorPower.map L (prefixExtendLin R L M m)
        (polyBlade L (adaptedMonicFamily L le_rfl y (fun _ ↦ 0)) (y j)) := by
  rw [polyBlade_def, polyBlade_def, exteriorPower.map_apply_ιMulti]; congr 1; funext ℓ i
  simp only [Function.comp_apply, prefixExtendLin, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases hi : (i : ℕ) < L * m
  · rw [dite_eq_left hi, adaptedMonicFamily_lt hm y p i hi,
      adaptedMonicFamily_lt le_rfl y (fun _ ↦ 0) ⟨i.val, hi⟩ hi]
  · rw [dite_eq_right hi]
    exact eval_hasseDeriv_adaptedMonicFamily_ge_eq_zero hm y p (not_lt.mp hi) ℓ j

private lemma exists_exteriorPower_eq_list_prod {R V : Type*} [CommRing R] [AddCommGroup V]
    [Module R V] {L : ℕ} : ∀ {m : ℕ} (f : Fin m → ⋀[R]^L V),
      ∃ w : ⋀[R]^(L * m) V,
        (List.ofFn fun j : Fin m ↦ (f j : ExteriorAlgebra R V)).prod = (w : ExteriorAlgebra R V)
  | 0, _ => ⟨exteriorPower.ιMulti R 0 Fin.elim0, by
      simp [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_apply]⟩
  | m + 1, f => by
    obtain ⟨w, hw⟩ := exists_exteriorPower_eq_list_prod (Fin.init f)
    refine ⟨exteriorPower.wedge R V (L * m) L w (f (Fin.last m)), ?_⟩
    rw [List.ofFn_succ', List.prod_concat,
      show (fun i : Fin m ↦ (f i.castSucc : ExteriorAlgebra R V)) =
        fun i : Fin m ↦ (Fin.init f i : ExteriorAlgebra R V) from rfl, hw]
    simp [DirectSum.gMulLHom_apply_apply, SetLike.coe_gMul]

private lemma coe_top_degree_eq_topIntegral_smul {R : Type*} [CommRing R] {N : ℕ}
    (w : ⋀[R]^N (Fin N → R)) : (w : ExteriorAlgebra R (Fin N → R)) =
      (Pi.basisFun R (Fin N)).topIntegral (w : ExteriorAlgebra R (Fin N → R)) •
        (Pi.basisFun R (Fin N)).ExteriorAlgebra Finset.univ := by
  let b := Pi.basisFun R (Fin N); let u : Set.powersetCard (Fin N) N := ⟨Finset.univ, by simp⟩
  have huniq : ∀ s : Set.powersetCard (Fin N) N, s = u := fun s ↦
    Subtype.ext (Finset.eq_univ_of_card s.val (by rw [s.prop]; simp))
  have hw : (w : ExteriorAlgebra R (Fin N → R)) =
      (b.exteriorPower N).repr w u • b.ExteriorAlgebra Finset.univ := by
    conv_lhs => rw [← (b.exteriorPower N).sum_repr w]
    rw [Submodule.coe_sum, Finset.sum_eq_single u (fun s _ hs ↦ absurd (huniq s) hs) (by simp),
      SetLike.val_smul, ← ExteriorAlgebra.basis_eq_coe_basis b u]
  conv_rhs => rw [hw, map_smul, b.topIntegral_basis_univ, smul_eq_mul, mul_one]
  exact hw

/-- **Prefix subspace blade product identity (`\omega(y_1) \wedge \cdots \wedge \omega(y_m)`).** -/
theorem prod_polyBlade_adaptedMonicFamily {R : Type*} [CommRing R] (L : ℕ) {M m : ℕ}
    (hm : m ≤ M) (y : Fin m → R) (p : Fin (L * (M - m)) → R[X]) :
    (List.ofFn fun j : Fin m ↦ (polyBlade L (adaptedMonicFamily L hm y p) (y j) :
        ExteriorAlgebra R (Fin (L * M) → R))).prod =
      (∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (y k - y j) ^ (L ^ 2)) •
        (Pi.basisFun R (Fin (L * M))).ExteriorAlgebra (prefixIndices L M m) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have h10 : (1 : R) = 0 := Subsingleton.elim 1 0
    rw [← one_smul R (List.ofFn _).prod, h10, zero_smul,
      Subsingleton.elim (∏ j, ∏ k ∈ Finset.Ioi j, (y k - y j) ^ (L ^ 2)) (0 : R), zero_smul]
  let q₀ := adaptedMonicFamily L le_rfl y (fun _ ↦ 0)
  have hq₀ : Polynomial.IsCompleteMonicFamily q₀ := isCompleteMonicFamily_adaptedMonicFamily
    L le_rfl y ((Polynomial.isCompleteMonicFamily_iff _).mpr fun n ↦ absurd n.isLt (by simp))
  simp_rw [polyBlade_adaptedMonicFamily_eq_map L hm y p, exteriorPower.coe_map]
  have hmap : (List.ofFn fun j : Fin m ↦ (ExteriorAlgebra.map (prefixExtendLin R L M m))
        (polyBlade L q₀ (y j) : ExteriorAlgebra R (Fin (L * m) → R))) =
      (List.ofFn fun j : Fin m ↦ (polyBlade L q₀ (y j) :
        ExteriorAlgebra R (Fin (L * m) → R))).map (ExteriorAlgebra.map (prefixExtendLin R L M m)) :=
    by rw [List.map_ofFn]; rfl
  rw [hmap, ← map_list_prod]
  obtain ⟨w, hw⟩ := exists_exteriorPower_eq_list_prod (fun j : Fin m ↦ polyBlade L q₀ (y j))
  rw [hw, coe_top_degree_eq_topIntegral_smul w, ← hw, topIntegral_prod_polyBlade hq₀ y,
    AlgHom.map_smul_of_tower]; congr 1
  let b₀ := Pi.basisFun R (Fin (L * m)); let b := Pi.basisFun R (Fin (L * M))
  let u₀ : Set.powersetCard (Fin (L * m)) (L * m) := ⟨Finset.univ, by simp⟩
  let uPre := exteriorPower.mapOrderEmb (prefixOrderEmb L hm) u₀
  have huPre_val : uPre.val = prefixIndices L M m := by
    ext i; simp only [uPre, exteriorPower.coe_mapOrderEmb, u₀, Finset.mem_map, Finset.mem_univ,
      true_and, mem_prefixIndices_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ k.isLt, fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩⟩
  rw [← huPre_val, show (Finset.univ : Finset (Fin (L * m))) = u₀.val from rfl,
    ExteriorAlgebra.basis_eq_coe_basis b₀ u₀, ← exteriorPower.coe_map,
    ExteriorAlgebra.basis_eq_coe_basis b uPre]; congr 1
  have hcol (j : Fin (L * m)) : prefixExtendLin R L M m (b₀ j) = b (prefixOrderEmb L hm j) := by
    ext i
    simp only [prefixExtendLin, LinearMap.coe_mk, AddHom.coe_mk, b₀, b, Pi.basisFun_apply]
    by_cases hi : (i : ℕ) < L * m
    · rw [dite_eq_left hi]; by_cases hij : i = prefixOrderEmb L hm j
      · subst hij
        rw [show (⟨(prefixOrderEmb L hm j).val, hi⟩ : Fin (L * m)) = j from Fin.ext rfl,
          Pi.single_eq_same, Pi.single_eq_same]
      · have hne1 : (⟨(i : ℕ), hi⟩ : Fin (L * m)) ≠ j := fun h ↦ by
          have hv : (i : ℕ) = (j : ℕ) := congrArg Fin.val h
          exact hij (Fin.ext (hv.trans (rfl : (j : ℕ) = (prefixOrderEmb L hm j : ℕ))))
        rw [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hij]
    · rw [dite_eq_right hi]
      have hne2 : i ≠ prefixOrderEmb L hm j := fun h ↦ hi (h ▸ j.isLt)
      exact (Pi.single_eq_of_ne (M := fun _ ↦ R) hne2 (1 : R)).symm
  rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti,
    exteriorPower.ofFinEmbEquiv_symm_mapOrderEmb]
  congr 1; funext k; exact hcol _

/-- Additive-index specialization of `prod_polyBlade_adaptedMonicFamily`. -/
theorem prod_polyBlade_adaptedMonicFamily_add {R : Type*} [CommRing R] (L m m' : ℕ)
    (y : Fin m → R) (p : Fin (L * ((m + m') - m)) → R[X]) :
    (List.ofFn fun j : Fin m ↦ (polyBlade L (adaptedMonicFamily L (Nat.le_add_right m m') y p)
        (y j) : ExteriorAlgebra R (Fin (L * (m + m')) → R))).prod =
      (∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (y k - y j) ^ (L ^ 2)) •
        (Pi.basisFun R (Fin (L * (m + m')))).ExteriorAlgebra
          (exteriorPower.prefixFinset L m m') := by
  rw [prod_polyBlade_adaptedMonicFamily L (Nat.le_add_right m m') y p, prefixIndices_add]

/-- **Weighted prefix blade product identity.** -/
theorem prod_weightedPolyBlade_adaptedMonicFamily {W R : Type*} [CommRing R] (coord : W → R)
    (L : ℕ) {M m : ℕ} (hm : m ≤ M) (y : Fin m → W) (p : Fin (L * (M - m)) → R[X]) (u : W → R) :
    (List.ofFn fun j : Fin m ↦ (weightedPolyBlade coord L (adaptedMonicFamily L hm (coord ∘ y) p)
        u (y j) : ExteriorAlgebra R (Fin (L * M) → R))).prod =
      ((∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (coord (y k) - coord (y j)) ^ (L ^ 2)) *
          ∏ j : Fin m, u (y j)) •
        (Pi.basisFun R (Fin (L * M))).ExteriorAlgebra (prefixIndices L M m) := by
  rw [list_prod_weightedPolyBlade]
  have h := prod_polyBlade_adaptedMonicFamily L hm (coord ∘ y) p
  dsimp only [Function.comp_apply] at h; rw [h, smul_smul, mul_comm (∏ j : Fin m, u (y j))]

private lemma exteriorAlgebra_reindex_orderIso_pi {R : Type*} [CommRing R] {n₁ n₂ : ℕ}
    (e : Fin n₁ ≃o Fin n₂) (S : Finset (Fin n₁)) :
    ((Pi.basisFun R (Fin n₁)).reindex e.toEquiv).ExteriorAlgebra (S.map e.toEmbedding) =
      (Pi.basisFun R (Fin n₁)).ExteriorAlgebra S := by
  let b := Pi.basisFun R (Fin n₁); let s : Set.powersetCard (Fin n₁) S.card := ⟨S, rfl⟩
  have hs' : S.map e.toEmbedding = (exteriorPower.mapOrderEmb e.toOrderEmbedding s).val := by
    rw [exteriorPower.coe_mapOrderEmb]; rfl
  rw [hs', ExteriorAlgebra.basis_eq_coe_basis (b.reindex e.toEquiv) _,
    ExteriorAlgebra.basis_eq_coe_basis b s]; congr 1
  rw [exteriorPower.basis_apply, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.ιMulti_family, exteriorPower.ofFinEmbEquiv_symm_mapOrderEmb]
  congr 1; funext j; simp

/-- Complementary projection of `prefixIndices L M m` against `γ ^ (M - m)`. -/
theorem topIntegral_prefixIndices_mul_pow_pi {R : Type*} [CommRing R] {L M m : ℕ} (hm : m ≤ M)
    (hL : Even L) (hL0 : 0 < L) (c : R) (γ : ⋀[R]^L (Fin (L * M) → R)) :
    (Pi.basisFun R (Fin (L * M))).topIntegral ((c • (Pi.basisFun R (Fin (L * M))).ExteriorAlgebra
        (prefixIndices L M m)) * (γ : ExteriorAlgebra R (Fin (L * M) → R)) ^ (M - m)) =
      c * ((M - m).factorial : R) * hyperpfaffianVec L (M - m)
        (exteriorPower.map L (LinearMap.funLeft R R (suffixIndicesEmb L hm)) γ) := by
  let e : Fin (L * M) ≃o Fin (L * (m + (M - m))) :=
    Fin.castOrderIso (congrArg (L * ·) (Nat.add_sub_of_le hm)).symm
  let b := (Pi.basisFun R (Fin (L * M))).reindex e.toEquiv
  have hb_top : b.topIntegral = (Pi.basisFun R (Fin (L * M))).topIntegral := by
    refine (Pi.basisFun R (Fin (L * M))).ExteriorAlgebra.ext fun S ↦ ?_
    rw [← exteriorAlgebra_reindex_orderIso_pi e S, b.topIntegral_basis,
      exteriorAlgebra_reindex_orderIso_pi e S, (Pi.basisFun R (Fin (L * M))).topIntegral_basis]
    refine if_congr ⟨fun h ↦ Finset.eq_univ_of_forall fun x ↦ ?_,
      fun h ↦ by subst h; ext i; simp⟩ rfl rfl
    have hx : e x ∈ S.map e.toEmbedding := h ▸ Finset.mem_univ (e x)
    obtain ⟨a, ha, hax⟩ := Finset.mem_map.mp hx
    exact e.injective hax ▸ ha
  have hpref : b.ExteriorAlgebra (exteriorPower.prefixFinset L m (M - m)) =
      (Pi.basisFun R (Fin (L * M))).ExteriorAlgebra (prefixIndices L M m) := by
    have hset : exteriorPower.prefixFinset L m (M - m) =
        (prefixIndices L M m).map e.toEmbedding := by
      ext i; simp only [exteriorPower.mem_prefixFinset_iff, Finset.mem_map, mem_prefixIndices_iff]
      exact ⟨fun hi ↦ ⟨e.symm i, hi, e.apply_symm_apply i⟩, fun ⟨j, hj, hji⟩ ↦ hji ▸ hj⟩
    rw [hset]; exact exteriorAlgebra_reindex_orderIso_pi e _
  rw [← hb_top, ← hpref, hyperpfaffianVec_def]
  refine exteriorPower.topIntegral_prefix_mul_pow hL hL0 b (Pi.basisFun R (Fin (L * (M - m))))
    (LinearMap.funLeft R R (suffixIndicesEmb L hm)) ?_ ?_ c γ
  · intro i hi; ext k
    simp only [LinearMap.funLeft_apply, b, Module.Basis.reindex_apply, Pi.basisFun_apply,
      Pi.zero_apply]
    exact Pi.single_eq_of_ne (i := e.toEquiv.symm i) (i' := suffixIndicesEmb L hm k)
      (fun h ↦ by have hv : L * m + k.val = i.val := congrArg Fin.val h; omega) 1
  · intro k; ext j
    simp only [LinearMap.funLeft_apply, b, Module.Basis.reindex_apply, Pi.basisFun_apply,
      show e.toEquiv.symm (exteriorPower.suffixOrderEmb L m (M - m) k) = suffixIndicesEmb L hm k
        from Fin.ext (by simp [e, exteriorPower.val_suffixOrderEmb])]
    by_cases hjk : j = k
    · subst hjk; simp
    · rw [Pi.single_eq_of_ne hjk,
        Pi.single_eq_of_ne (fun h ↦ hjk ((suffixIndicesEmb L hm).injective h))]

/-- Suffix-projected `L`-blade curve `\eta_{\mathbf{y}}(x)` in `⋀[R]^L (Fin (L * M') → R)`. -/
def shiftedTailBlade {R : Type*} [CommRing R] {M' m : ℕ} (L : ℕ) (y : Fin m → R)
    (p : Fin (L * M') → R[X]) (x : R) : ⋀[R]^L (Fin (L * M') → R) :=
  polyBlade L (fun k ↦ nodesProdPoly L y * p k) x

/-- Definitional unfolding of `shiftedTailBlade`. -/
theorem shiftedTailBlade_def {R : Type*} [CommRing R] {M' m : ℕ} (L : ℕ) (y : Fin m → R)
    (p : Fin (L * M') → R[X]) (x : R) :
    shiftedTailBlade L y p x = polyBlade L (fun k ↦ nodesProdPoly L y * p k) x := by rfl

/-- Suffix projection of `polyBlade` of `adaptedMonicFamily` onto `shiftedTailBlade`. -/
theorem map_suffix_polyBlade_adaptedMonicFamily {R : Type*} [CommRing R] (L : ℕ) {M m : ℕ}
    (hm : m ≤ M) (y : Fin m → R) (p : Fin (L * (M - m)) → R[X]) (x : R) :
    exteriorPower.map L (LinearMap.funLeft R R (suffixIndicesEmb L hm))
        (polyBlade L (adaptedMonicFamily L hm y p) x) = shiftedTailBlade L y p x := by
  rw [polyBlade_def, shiftedTailBlade_def, polyBlade_def, exteriorPower.map_apply_ιMulti]
  congr 1; funext ℓ k; simp only [Function.comp_apply, LinearMap.funLeft_apply]
  rw [adaptedMonicFamily_ge hm y p _ (Nat.le_add_right _ _), mul_comm (p _)]
  refine congrArg (fun q ↦ (Polynomial.hasseDeriv ℓ.val (nodesProdPoly L y * q)).eval x)
    (congrArg p (Fin.ext (by dsimp only; rw [val_suffixIndicesEmb, Nat.add_sub_cancel_left])))

/-- **Wronskian simplification of `\eta_{\mathbf{y}}(x)`.** -/
theorem shiftedTailBlade_eq_prod_smul_polyBlade {R : Type*} [CommRing R] {M' m : ℕ} (L : ℕ)
    (y : Fin m → R) (p : Fin (L * M') → R[X]) (x : R) :
    shiftedTailBlade L y p x = (∏ j : Fin m, (x - y j) ^ (L ^ 2)) • polyBlade L p x := by
  apply ((Pi.basisFun R (Fin (L * M'))).exteriorPower L).repr.injective; ext u
  rw [shiftedTailBlade_def, repr_polyBlade, map_smul, Finsupp.smul_apply, repr_polyBlade,
    smul_eq_mul, wronskianEval_mul_scalar (nodesProdPoly L y), eval_nodesProdPoly_pow_eq]

private lemma unifiedCorrelationFn_eq_hyperpfaffian_shiftedTailBlade_aux {W : Type*}
    [MeasurableSpace W] (μ : Measure W) [SigmaFinite μ] (coord : W → ℂ) {L M m : ℕ}
    (hm : m ≤ M) (hL : Even L) (hL0 : 0 < L) {p : Fin (L * (M - m)) → ℂ[X]}
    (hp : Polynomial.IsCompleteMonicFamily p) {u : W → ℂ} (y : Fin m → W)
    (hint_q : ∀ s, Integrable (fun x ↦
      ((Pi.basisFun ℂ (Fin (L * M))).exteriorPower L).repr
        (weightedPolyBlade coord L (adaptedMonicFamily L hm (coord ∘ y) p) u x) s) μ) :
    unifiedCorrelationFn μ coord hm (L ^ 2) u y = (unifiedPartitionFn μ coord M (L ^ 2) u)⁻¹ *
      (∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (coord (y k) - coord (y j)) ^ (L ^ 2)) *
      (∏ j : Fin m, u (y j)) * hyperpfaffianVec L (M - m)
        (integralExteriorPower μ (Pi.basisFun ℂ (Fin (L * (M - m))))
          (fun x ↦ u x • shiftedTailBlade L (coord ∘ y) p (coord x))) := by
  have hq := isCompleteMonicFamily_adaptedMonicFamily L hm (coord ∘ y) hp
  rw [unifiedCorrelationFn_eq_topIntegral_gramVector_of_integrable μ coord hm hq hint_q y,
    prod_weightedPolyBlade_adaptedMonicFamily coord L hm y p u,
    topIntegral_prefixIndices_mul_pow_pi hm hL hL0, gramVector_def,
    map_integralExteriorPower μ (Pi.basisFun ℂ (Fin (L * M)))
      (Pi.basisFun ℂ (Fin (L * (M - m)))) (LinearMap.funLeft ℂ ℂ (suffixIndicesEmb L hm)) hint_q,
    show (fun x : W ↦ exteriorPower.map L (LinearMap.funLeft ℂ ℂ (suffixIndicesEmb L hm))
        (weightedPolyBlade coord L (adaptedMonicFamily L hm (coord ∘ y) p) u x)) = fun x : W ↦
        u x • shiftedTailBlade L (coord ∘ y) p (coord x) from funext fun x ↦ by
      rw [weightedPolyBlade_def, map_smul, map_suffix_polyBlade_adaptedMonicFamily]]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (M - m))]

/-- **Intermediate hyperpfaffian correlation identity in terms of `\eta_{\mathbf{y}}`.** -/
theorem unifiedCorrelationFn_eq_hyperpfaffian_shiftedTailBlade {W : Type*} [MeasurableSpace W]
    (μ : Measure W) [SigmaFinite μ] (coord : W → ℂ) {L M m : ℕ} (hm : m ≤ M)
    (hL : Even L) (hL0 : 0 < L) {p : Fin (L * (M - m)) → ℂ[X]}
    (hp : Polynomial.IsCompleteMonicFamily p) {u : W → ℂ}
    (hmom : ∀ k ≤ L ^ 2 * (M - 1), Integrable (fun x : W ↦ coord x ^ k * u x) μ)
    (y : Fin m → W) :
    unifiedCorrelationFn μ coord hm (L ^ 2) u y = (unifiedPartitionFn μ coord M (L ^ 2) u)⁻¹ *
      (∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (coord (y k) - coord (y j)) ^ (L ^ 2)) *
      (∏ j : Fin m, u (y j)) * hyperpfaffianVec L (M - m)
        (integralExteriorPower μ (Pi.basisFun ℂ (Fin (L * (M - m))))
          (fun x ↦ u x • shiftedTailBlade L (coord ∘ y) p (coord x))) :=
  unifiedCorrelationFn_eq_hyperpfaffian_shiftedTailBlade_aux μ coord hm hL hL0 hp y
    (integrable_weightedPolyBlade_of_moments (fun n ↦ ((Polynomial.isCompleteMonicFamily_iff _).mp
      (isCompleteMonicFamily_adaptedMonicFamily L hm (coord ∘ y) hp) n).2.le) hmom)

/-! ### 5. Main Hyperpfaffian Correlation Theorem and Concrete Non-Vacuity Witnesses -/

/-- Complex **correlation Gram `L`-vector** `\gamma_{\mathbf{y}} \in ⋀[ℂ]^L (Fin (L * M') → ℂ)`. -/
def correlationGramVector {W : Type*} [MeasurableSpace W] (μ : Measure W) (coord : W → ℂ)
    (L M' : ℕ) {m : ℕ} (p : Fin (L * M') → ℂ[X]) (u : W → ℂ) (y : Fin m → W) :
    ⋀[ℂ]^L (Fin (L * M') → ℂ) :=
  ∑ s : Set.powersetCard (Fin (L * M')) L, (∫ x : W,
    (∏ j : Fin m, (coord x - coord (y j)) ^ (L ^ 2)) *
      wronskianEval (fun k ↦ p (Set.powersetCard.ofFinEmbEquiv.symm s k)) (coord x) * u x ∂μ) •
    (Pi.basisFun ℂ (Fin (L * M'))).exteriorPower L s

/-- Definitional unfolding of `correlationGramVector`. -/
theorem correlationGramVector_def {W : Type*} [MeasurableSpace W] (μ : Measure W)
    (coord : W → ℂ) (L M' : ℕ) {m : ℕ} (p : Fin (L * M') → ℂ[X]) (u : W → ℂ) (y : Fin m → W) :
    correlationGramVector μ coord L M' p u y = ∑ s : Set.powersetCard (Fin (L * M')) L,
      (∫ x : W, (∏ j : Fin m, (coord x - coord (y j)) ^ (L ^ 2)) *
        wronskianEval (fun k ↦ p (Set.powersetCard.ofFinEmbEquiv.symm s k)) (coord x) * u x ∂μ) •
      (Pi.basisFun ℂ (Fin (L * M'))).exteriorPower L s := by rfl

/-- Real **correlation Gram `L`-vector** `\gamma_{\mathbf{y}} \in ⋀[ℝ]^L (Fin (L * M') → ℝ)`. -/
def realCorrelationGramVector {W : Type*} [MeasurableSpace W] (μ : Measure W) (coord : W → ℝ)
    (L M' : ℕ) {m : ℕ} (p : Fin (L * M') → ℝ[X]) (w : W → ℝ) (y : Fin m → W) :
    ⋀[ℝ]^L (Fin (L * M') → ℝ) :=
  ∑ s : Set.powersetCard (Fin (L * M')) L, (∫ x : W,
    (∏ j : Fin m, (coord x - coord (y j)) ^ (L ^ 2)) *
      wronskianEval (fun k ↦ p (Set.powersetCard.ofFinEmbEquiv.symm s k)) (coord x) * w x ∂μ) •
    (Pi.basisFun ℝ (Fin (L * M'))).exteriorPower L s

/-- Definitional unfolding of `realCorrelationGramVector`. -/
theorem realCorrelationGramVector_def {W : Type*} [MeasurableSpace W] (μ : Measure W)
    (coord : W → ℝ) (L M' : ℕ) {m : ℕ} (p : Fin (L * M') → ℝ[X]) (w : W → ℝ) (y : Fin m → W) :
    realCorrelationGramVector μ coord L M' p w y = ∑ s : Set.powersetCard (Fin (L * M')) L,
      (∫ x : W, (∏ j : Fin m, (coord x - coord (y j)) ^ (L ^ 2)) *
        wronskianEval (fun k ↦ p (Set.powersetCard.ofFinEmbEquiv.symm s k)) (coord x) * w x ∂μ) •
      (Pi.basisFun ℝ (Fin (L * M'))).exteriorPower L s := by rfl

@[simp, grind =]
theorem repr_correlationGramVector {W : Type*} [MeasurableSpace W] (μ : Measure W)
    (coord : W → ℂ) (L M' : ℕ) {m : ℕ} (p : Fin (L * M') → ℂ[X]) (u : W → ℂ)
    (y : Fin m → W) (s : Set.powersetCard (Fin (L * M')) L) :
    ((Pi.basisFun ℂ (Fin (L * M'))).exteriorPower L).repr
        (correlationGramVector μ coord L M' p u y) s =
      ∫ x : W, (∏ j : Fin m, (coord x - coord (y j)) ^ (L ^ 2)) *
        wronskianEval (fun k ↦ p (Set.powersetCard.ofFinEmbEquiv.symm s k)) (coord x) * u x ∂μ :=
  basis_repr_sum_smul _ _ s

@[simp, grind =]
theorem repr_realCorrelationGramVector {W : Type*} [MeasurableSpace W] (μ : Measure W)
    (coord : W → ℝ) (L M' : ℕ) {m : ℕ} (p : Fin (L * M') → ℝ[X]) (w : W → ℝ)
    (y : Fin m → W) (s : Set.powersetCard (Fin (L * M')) L) :
    ((Pi.basisFun ℝ (Fin (L * M'))).exteriorPower L).repr
        (realCorrelationGramVector μ coord L M' p w y) s =
      ∫ x : W, (∏ j : Fin m, (coord x - coord (y j)) ^ (L ^ 2)) *
        wronskianEval (fun k ↦ p (Set.powersetCard.ofFinEmbEquiv.symm s k)) (coord x) * w x ∂μ :=
  basis_repr_sum_smul _ _ s

/-- `correlationGramVector` coincides with `gramVector` for the deformed weight. -/
theorem correlationGramVector_eq_gramVector {W : Type*} [MeasurableSpace W] (μ : Measure W)
    (coord : W → ℂ) (L M' : ℕ) {m : ℕ} (p : Fin (L * M') → ℂ[X]) (u : W → ℂ) (y : Fin m → W) :
    correlationGramVector μ coord L M' p u y = gramVector μ coord L M' p
      (fun x ↦ (∏ j : Fin m, (coord x - coord (y j)) ^ (L ^ 2)) * u x) := by
  apply ((Pi.basisFun ℂ (Fin (L * M'))).exteriorPower L).repr.injective; ext s
  rw [repr_correlationGramVector, repr_gramVector]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)

/-- `realCorrelationGramVector` coincides with `realGramVector` for the deformed real weight. -/
theorem realCorrelationGramVector_eq_realGramVector {W : Type*} [MeasurableSpace W] (μ : Measure W)
    (coord : W → ℝ) (L M' : ℕ) {m : ℕ} (p : Fin (L * M') → ℝ[X]) (w : W → ℝ) (y : Fin m → W) :
    realCorrelationGramVector μ coord L M' p w y = realGramVector μ coord L M' p
      (fun x ↦ (∏ j : Fin m, (coord x - coord (y j)) ^ (L ^ 2)) * w x) := by
  apply ((Pi.basisFun ℝ (Fin (L * M'))).exteriorPower L).repr.injective; ext s
  rw [repr_realCorrelationGramVector, repr_realGramVector]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)

@[simp, grind =]
theorem correlationGramVector_zero_nodes {W : Type*} [MeasurableSpace W] (μ : Measure W)
    (coord : W → ℂ) (L M : ℕ) (p : Fin (L * M) → ℂ[X]) (u : W → ℂ) (y : Fin 0 → W) :
    correlationGramVector μ coord L M p u y = gramVector μ coord L M p u := by
  rw [correlationGramVector_eq_gramVector]; simp

@[simp, grind =]
theorem realCorrelationGramVector_zero_nodes {W : Type*} [MeasurableSpace W] (μ : Measure W)
    (coord : W → ℝ) (L M : ℕ) (p : Fin (L * M) → ℝ[X]) (w : W → ℝ) (y : Fin 0 → W) :
    realCorrelationGramVector μ coord L M p w y = realGramVector μ coord L M p w := by
  rw [realCorrelationGramVector_eq_realGramVector]; simp

/-- **Invariance of `hyperpfaffianVec` of `correlationGramVector` across polynomial bases.** -/
theorem hyperpfaffianVec_correlationGramVector_eq {W : Type*} [MeasurableSpace W] (μ : Measure W)
    (coord : W → ℂ) {L M' m : ℕ} (hL : Even L) {p₁ p₂ : Fin (L * M') → ℂ[X]}
    (hp₁ : Polynomial.IsCompleteMonicFamily p₁) (hp₂ : Polynomial.IsCompleteMonicFamily p₂)
    {u : W → ℂ} (y : Fin m → W)
    (hint : ∀ s, Integrable (fun x ↦
      ((Pi.basisFun ℂ (Fin (L * M'))).exteriorPower L).repr (weightedPolyBlade coord L p₁
        (fun z ↦ (∏ j : Fin m, (coord z - coord (y j)) ^ (L ^ 2)) * u z) x) s) μ) :
    hyperpfaffianVec L M' (correlationGramVector μ coord L M' p₁ u y) =
      hyperpfaffianVec L M' (correlationGramVector μ coord L M' p₂ u y) := by
  rw [correlationGramVector_eq_gramVector, correlationGramVector_eq_gramVector]
  exact hyperpfaffianVec_gramVector_eq μ coord hL hp₁ hp₂ hint

/-- Identification of `\int_W u\,\eta_{\mathbf{y}}\,d\mu` with `correlationGramVector`. -/
theorem correlationGramVector_eq_integralExteriorPower_shiftedTailBlade {W : Type*}
    [MeasurableSpace W] (μ : Measure W) (coord : W → ℂ) (L M' : ℕ) {m : ℕ}
    (p : Fin (L * M') → ℂ[X]) (u : W → ℂ) (y : Fin m → W) :
    correlationGramVector μ coord L M' p u y =
      integralExteriorPower μ (Pi.basisFun ℂ (Fin (L * M')))
        (fun x ↦ u x • shiftedTailBlade L (coord ∘ y) p (coord x)) := by
  apply ((Pi.basisFun ℂ (Fin (L * M'))).exteriorPower L).repr.injective; ext s
  rw [repr_correlationGramVector, repr_integralExteriorPower]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
  rw [shiftedTailBlade_eq_prod_smul_polyBlade, smul_smul, map_smul, Finsupp.smul_apply,
    repr_polyBlade, smul_eq_mul]; dsimp only [Function.comp_apply]; ring

/-- **Main Hyperpfaffian Correlation Theorem (unified complex form, coordinatewise-integrable).** -/
theorem unifiedCorrelationFn_eq_hyperpfaffian_of_integrable {W : Type*} [MeasurableSpace W]
    (μ : Measure W) [SigmaFinite μ] (coord : W → ℂ) {L M m : ℕ} (hm : m ≤ M) (hL : Even L)
    (hL0 : 0 < L) {p : Fin (L * (M - m)) → ℂ[X]} (hp : Polynomial.IsCompleteMonicFamily p)
    {u : W → ℂ} (hint : ∀ s, Integrable (fun x ↦
      ((Pi.basisFun ℂ (Fin (L * M))).exteriorPower L).repr
        (weightedPolyBlade coord L (monomialFamily ℂ (L * M)) u x) s) μ) (y : Fin m → W) :
    unifiedCorrelationFn μ coord hm (L ^ 2) u y = (unifiedPartitionFn μ coord M (L ^ 2) u)⁻¹ *
      (∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (coord (y k) - coord (y j)) ^ (L ^ 2)) *
      (∏ j : Fin m, u (y j)) *
      hyperpfaffianVec L (M - m) (correlationGramVector μ coord L (M - m) p u y) := by
  rw [unifiedCorrelationFn_eq_hyperpfaffian_shiftedTailBlade_aux μ coord hm hL hL0 hp y
      (integrable_weightedPolyBlade_of_isCompleteMonicFamily (isCompleteMonicFamily_monomialFamily
        ℂ (L * M)) (isCompleteMonicFamily_adaptedMonicFamily L hm (coord ∘ y) hp) hint),
    correlationGramVector_eq_integralExteriorPower_shiftedTailBlade]

/-- **Main Hyperpfaffian Correlation Theorem (unified complex form).** -/
theorem unifiedCorrelationFn_eq_hyperpfaffian {W : Type*} [MeasurableSpace W]
    (μ : Measure W) [SigmaFinite μ] (coord : W → ℂ) {L M m : ℕ} (hm : m ≤ M) (hL : Even L)
    (hL0 : 0 < L) {p : Fin (L * (M - m)) → ℂ[X]} (hp : Polynomial.IsCompleteMonicFamily p)
    {u : W → ℂ} (hmom : ∀ k ≤ L ^ 2 * (M - 1), Integrable (fun x : W ↦ coord x ^ k * u x) μ)
    (y : Fin m → W) :
    unifiedCorrelationFn μ coord hm (L ^ 2) u y = (unifiedPartitionFn μ coord M (L ^ 2) u)⁻¹ *
      (∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (coord (y k) - coord (y j)) ^ (L ^ 2)) *
      (∏ j : Fin m, u (y j)) *
      hyperpfaffianVec L (M - m) (correlationGramVector μ coord L (M - m) p u y) := by
  rw [unifiedCorrelationFn_eq_hyperpfaffian_shiftedTailBlade μ coord hm hL hL0 hp hmom y,
    correlationGramVector_eq_integralExteriorPower_shiftedTailBlade]

/-- **Hyperpfaffian correlation theorem for gauged `β = L ^ 2` ensembles.** -/
theorem betaCorrelationFn_eq_hyperpfaffian_of_isBetaGauge {W : Type*} [MeasurableSpace W]
    (μ : Measure W) [SigmaFinite μ] {coord c : W → ℂ} (hc : IsBetaGauge coord c) {L M m : ℕ}
    (hm : m ≤ M) (hL : Even L) (hL0 : 0 < L) {p : Fin (L * (M - m)) → ℂ[X]}
    (hp : Polynomial.IsCompleteMonicFamily p) {w : W → ℝ} (hmom : ∀ k ≤ L ^ 2 * (M - 1),
      Integrable (fun x : W ↦ coord x ^ k * complexEnsembleWeight c M (L ^ 2) w x) μ)
    (y : Fin m → W) :
    (betaCorrelationFn μ coord hm (L ^ 2) w y : ℂ) = ((betaPartitionFn μ coord M (L ^ 2) w : ℂ))⁻¹ *
      (∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (coord (y k) - coord (y j)) ^ (L ^ 2)) *
      (∏ j : Fin m, complexEnsembleWeight c M (L ^ 2) w (y j)) * hyperpfaffianVec L (M - m)
        (correlationGramVector μ coord L (M - m) p (complexEnsembleWeight c M (L ^ 2) w) y) := by
  have hL_sq : Even (L ^ 2) := by rw [sq]; exact hL.mul_left L
  rw [ofReal_betaCorrelationFn_eq_unifiedCorrelationFn μ hc hm hL_sq w y,
    ofReal_betaPartitionFn_eq_unifiedPartitionFn μ hc M hL_sq w]
  exact unifiedCorrelationFn_eq_hyperpfaffian μ coord hm hL hL0 hp hmom y

/-- **Norm-Vandermonde form of the gauged hyperpfaffian correlation theorem.** -/
theorem betaCorrelationFn_eq_norm_mul_hyperpfaffian_of_isBetaGauge {W : Type*}
    [MeasurableSpace W] (μ : Measure W) [SigmaFinite μ] {coord c : W → ℂ}
    (hc : IsBetaGauge coord c) {L M m : ℕ} (hm : m ≤ M) (hL : Even L) (hL0 : 0 < L)
    {p : Fin (L * (M - m)) → ℂ[X]} (hp : Polynomial.IsCompleteMonicFamily p) {w : W → ℝ}
    (hmom : ∀ k ≤ L ^ 2 * (M - 1),
      Integrable (fun x : W ↦ coord x ^ k * complexEnsembleWeight c M (L ^ 2) w x) μ)
    (y : Fin m → W) :
    (betaCorrelationFn μ coord hm (L ^ 2) w y : ℂ) =
      ((betaPartitionFn μ coord M (L ^ 2) w : ℂ))⁻¹ *
        ((∏ j : Fin m, ∏ k ∈ Finset.Ioi j, ‖coord (y k) - coord (y j)‖ ^ (L ^ 2) : ℝ) : ℂ) *
        (∏ j : Fin m, (c (y j) ^ ((M - m) * (L ^ 2 / 2)) * (w (y j) : ℂ))) *
        hyperpfaffianVec L (M - m)
          (correlationGramVector μ coord L (M - m) p (complexEnsembleWeight c M (L ^ 2) w) y) := by
  have hL_sq : Even (L ^ 2) := by rw [sq]; exact hL.mul_left L
  rw [betaCorrelationFn_eq_hyperpfaffian_of_isBetaGauge μ hc hm hL hL0 hp hmom y]
  rcases m with _ | m'
  · simp
  · rw [prod_norm_pow_eq_prod_sub_pow_mul_gauge hc hL_sq y]
    have hprod : (∏ j : Fin (m' + 1), complexEnsembleWeight c M (L ^ 2) w (y j)) =
        (∏ j : Fin (m' + 1), c (y j) ^ (m' * (L ^ 2 / 2))) *
          ∏ j : Fin (m' + 1), (c (y j) ^ ((M - (m' + 1)) * (L ^ 2 / 2)) * (w (y j) : ℂ)) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [complexEnsembleWeight_apply, ← mul_assoc, ← pow_add, ← Nat.add_mul,
        show m' + (M - (m' + 1)) = M - 1 by omega]
    rw [hprod, Nat.add_sub_cancel]; ring

/-- Compatibility between `realCorrelationGramVector` and `correlationGramVector`. -/
theorem ofReal_hyperpfaffianVec_realCorrelationGramVector {W : Type*} [MeasurableSpace W]
    (μ : Measure W) (coordℝ : W → ℝ) (L M' : ℕ) {m : ℕ} (pℝ : Fin (L * M') → ℝ[X])
    (w : W → ℝ) (y : Fin m → W) :
    ((hyperpfaffianVec L M' (realCorrelationGramVector μ coordℝ L M' pℝ w y) : ℝ) : ℂ) =
      hyperpfaffianVec L M' (correlationGramVector μ (fun x ↦ (coordℝ x : ℂ)) L M'
        (fun n ↦ (pℝ n).map (algebraMap ℝ ℂ)) (fun x ↦ (w x : ℂ)) y) := by
  change (algebraMap ℝ ℂ)
    (hyperpfaffianVec L M' (realCorrelationGramVector μ coordℝ L M' pℝ w y)) = _
  rw [hyperpfaffianVec_def, hyperpfaffianVec_def, exteriorPower.hyperpfaffian_def,
    exteriorPower.hyperpfaffian_def, RingHom.map_hyperpfaffianCoeff]
  congr 1; funext s; simp only [Function.comp_apply, repr_realCorrelationGramVector,
    repr_correlationGramVector]
  refine (integral_ofReal (𝕜 := ℂ)).symm.trans (integral_congr_ae (Filter.Eventually.of_forall
    fun x ↦ ?_))
  simp [wronskianEval_map_algebraMap_real_complex]

/-- **Main Hyperpfaffian Correlation Theorem over `ℝ` (`β = L ^ 2`).** -/
theorem betaCorrelationFn_eq_hyperpfaffian_real {W : Type*} [MeasurableSpace W]
    (μ : Measure W) [SigmaFinite μ] (coordℝ : W → ℝ) {L M m : ℕ} (hm : m ≤ M) (hL : Even L)
    (hL0 : 0 < L) {pℝ : Fin (L * (M - m)) → ℝ[X]} (hp : Polynomial.IsCompleteMonicFamily pℝ)
    {w : W → ℝ} (hmom : ∀ k ≤ L ^ 2 * (M - 1), Integrable (fun x : W ↦ coordℝ x ^ k * w x) μ)
    (y : Fin m → W) :
    betaCorrelationFn μ (fun x ↦ (coordℝ x : ℂ)) hm (L ^ 2) w y =
      (betaPartitionFn μ (fun x ↦ (coordℝ x : ℂ)) M (L ^ 2) w)⁻¹ *
        (∏ j : Fin m, ∏ k ∈ Finset.Ioi j, (coordℝ (y k) - coordℝ (y j)) ^ (L ^ 2)) *
        (∏ j : Fin m, w (y j)) *
        hyperpfaffianVec L (M - m) (realCorrelationGramVector μ coordℝ L (M - m) pℝ w y) := by
  apply Complex.ofReal_injective
  have hmomℂ : ∀ k ≤ L ^ 2 * (M - 1), Integrable (fun x : W ↦
      (coordℝ x : ℂ) ^ k * complexEnsembleWeight (fun _ : W ↦ (1 : ℂ)) M (L ^ 2) w x) μ :=
    fun k hk ↦ ((hmom k hk).ofReal (𝕜 := ℂ)).congr (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [complexEnsembleWeight_one]; simp)
  rw [betaCorrelationFn_eq_hyperpfaffian_of_isBetaGauge μ (isBetaGauge_ofReal_comp coordℝ)
      hm hL hL0 (isCompleteMonicFamily_map_real_complex hp) hmomℂ y,
    funext (complexEnsembleWeight_one M (L ^ 2) w), Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_inv, ofReal_hyperpfaffianVec_realCorrelationGramVector]
  simp [Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_sub]

/-- **Concrete algebraic non-vacuity witness (`L = 2, M = 3, m = 2` over `ℤ`).** -/
theorem prod_polyBlade_adaptedMonicFamily_two_three_two_witness :
    let p : Fin (2 * (3 - 2)) → ℤ[X] := ![1, Polynomial.X + 7]
    let y : Fin 2 → ℤ := ![1, 4]
    Polynomial.IsCompleteMonicFamily (adaptedMonicFamily 2 (by decide : 2 ≤ 3) y p) ∧
      (List.ofFn fun j : Fin 2 ↦ (polyBlade 2 (adaptedMonicFamily 2 (by decide : 2 ≤ 3) y p)
          (y j) : ExteriorAlgebra ℤ (Fin (2 * 3) → ℤ))).prod =
        (81 : ℤ) • (Pi.basisFun ℤ (Fin (2 * 3))).ExteriorAlgebra (prefixIndices 2 3 2) := by
  intro p y
  have hp : Polynomial.IsCompleteMonicFamily p :=
    (Polynomial.isCompleteMonicFamily_iff _).mpr fun n ↦ by
      fin_cases n
      · exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
      · have hp1 : p 1 = Polynomial.X + Polynomial.C (7 : ℤ) := by simp [p]
        exact ⟨hp1 ▸ Polynomial.monic_X_add_C 7, hp1 ▸ Polynomial.natDegree_X_add_C 7⟩
  exact ⟨isCompleteMonicFamily_adaptedMonicFamily 2 (by decide : 2 ≤ 3) y hp,
    by rw [prod_polyBlade_adaptedMonicFamily]; congr 1⟩

/-- **Concrete circular non-vacuity witness (`L = 2, M = 2, m = 1, β = 4` on `Circle`).** -/
theorem circular_hyperpfaffian_one_two_four_witness (y₀ : Circle) :
    let u := complexEnsembleWeight (fun z : Circle ↦ Complex.I / (z : ℂ)) 2 (2 ^ 2) (fun _ ↦ 1)
    hyperpfaffianVec 2 2
        (gramVector (TauCeti.haarProb Circle) Subtype.val 2 2 (monomialFamily ℂ 4) u) = 3 ∧
      hyperpfaffianVec 2 1 (correlationGramVector (TauCeti.haarProb Circle) Subtype.val 2 1
        (monomialFamily ℂ 2) u ![y₀]) = -6 * (y₀ : ℂ) ^ 2 ∧
      hyperpfaffianVec 2 1 (correlationGramVector (TauCeti.haarProb Circle) Subtype.val 2 1
        (monomialFamily ℂ 2) u ![y₀]) ≠ 0 := by
  intro u
  have hmom : ∀ k ≤ 2 ^ 2 * (2 - 1), Integrable (fun z : Circle ↦ (z : ℂ) ^ k * u z)
      (TauCeti.haarProb Circle) := fun k _ ↦ by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    simp_rw [u, complexEnsembleWeight_apply]
    exact (continuous_subtype_val.pow k).mul
      (((continuous_const.div continuous_subtype_val Circle.coe_ne_zero).pow 2).mul
        continuous_const)
  have hZ : hyperpfaffianVec 2 2
      (gramVector (TauCeti.haarProb Circle) Subtype.val 2 2 (monomialFamily ℂ 4) u) = 3 := by
    rw [← unifiedPartitionFn_eq_hyperpfaffianVec (TauCeti.haarProb Circle) Subtype.val
        (by decide : Even 2) (by decide : 0 < 2) (isCompleteMonicFamily_monomialFamily ℂ 4) hmom,
      ← ofReal_circularPartitionFn_eq_unifiedPartitionFn 2 (by decide : Even (2 ^ 2)),
      show (2 ^ 2 : ℕ) = 4 from rfl, circularPartitionFn_two_four]; norm_num
  have hR1 := betaCorrelationFn_eq_hyperpfaffian_of_isBetaGauge (TauCeti.haarProb Circle)
    circleBetaGauge (by decide : 1 ≤ 2) (by decide : Even 2) (by decide : 0 < 2)
    (isCompleteMonicFamily_monomialFamily ℂ 2) hmom ![y₀]
  have hy0_ne : (y₀ : ℂ) ≠ 0 := Circle.coe_ne_zero y₀
  have hvan : (∏ j : Fin 1, ∏ k ∈ Finset.Ioi j,
      ((![y₀] k : ℂ) - (![y₀] j : ℂ)) ^ (2 ^ 2)) = 1 := by simp
  have hPF : hyperpfaffianVec 2 1 (correlationGramVector (TauCeti.haarProb Circle) Subtype.val
      2 1 (monomialFamily ℂ 2) u ![y₀]) = -6 * (y₀ : ℂ) ^ 2 := by
    rw [hvan, show (2 ^ 2 : ℕ) = 4 from rfl, ← circularCorrelationFn_def,
      circularCorrelationFn_one_two_four, ← circularPartitionFn_def,
      circularPartitionFn_two_four, mul_one, Fin.prod_univ_one] at hR1
    simp only [Matrix.cons_val_zero, complexEnsembleWeight_apply] at hR1
    norm_num [div_pow, Complex.I_sq] at hR1
    have hne : ((y₀ : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 hy0_ne
    field_simp [hne] at hR1 ⊢; linear_combination hR1
  exact ⟨hZ, hPF, hPF ▸ mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0_ne)⟩

end Papers.arxiv_2509_05487

end
