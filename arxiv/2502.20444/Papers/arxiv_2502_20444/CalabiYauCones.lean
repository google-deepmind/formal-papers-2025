module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cassia, Kiril Hristov, "Constant maps
   in equivariant topological strings and geometric modeling of fluxes", arXiv:2502.20444 (v4),
   https://arxiv.org/abs/2502.20444v4, DOI: https://doi.org/10.1088/1751-8121/ae22ac. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20444.ConstantMaps
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-! # Calabi–Yau Cones and Resolutions: Local $\mathbb{P}^{n-1}$, Conifold, and $M^{1,1,1}$

Formalizes Sections 4.1–4.3 of Luca Cassia and Kiril Hristov, *Constant maps in equivariant
topological strings and geometric modeling of fluxes* (`arXiv:2502.20444v4`): local
$\mathbb{P}^{n-1}$ ($K_{\mathbb{P}^{n-1}}$, positive and negative chambers, fan cokernel, Lagrange
collapse to $\frac{1}{n}\mathbb{V}_{\mathbb{C}^n}$, chamber independence, mesonic constraint
$\epsilon_{n+1}=0$, and constant maps with exceptions at $(n=2,\mathfrak{g}=1)$ and
$(n=3,\mathfrak{g}\ge 2)$), the resolved conifold, and the cone over $M^{1,1,1}$.

## Main declarations

- `Papers.arxiv_2502_20444.localProjCharge`, `Papers.arxiv_2502_20444.localProjFanMatrix`,
  `Papers.arxiv_2502_20444.mesonicEquivVolume_localProj_pos_eq`,
  `Papers.arxiv_2502_20444.genFun_localProj_mesonicLambda_eq`,
  `Papers.arxiv_2502_20444.mesonicEquivVolume_localProj_pos_eq_neg`,
  `Papers.arxiv_2502_20444.isMesonicEquivConstraint_localProj_pos_iff`,
  `Papers.arxiv_2502_20444.equivConstMapZero_localProj_eq_complexSpace`,
  `Papers.arxiv_2502_20444.equivConstMapOne_localProj_pos_eq_complexSpace`,
  `Papers.arxiv_2502_20444.equivConstMapHigher_localProj_pos_eq_complexSpace`,
  `Papers.arxiv_2502_20444.hodgeIntegralCube_ne_zero`,
  `Papers.arxiv_2502_20444.equivConstMapHigher_localProj_three_ne`
- `Papers.arxiv_2502_20444.conifoldCharge`, `Papers.arxiv_2502_20444.conifoldFanMatrix`,
  `Papers.arxiv_2502_20444.isMesonicEquivConstraint_conifold_iff_mul_eq`,
  `Papers.arxiv_2502_20444.genFun_conifold_mesonicLambda`,
  `Papers.arxiv_2502_20444.effectiveEquivParam_conifoldMesonicEpsFromNu`
- `Papers.arxiv_2502_20444.m111Charge`, `Papers.arxiv_2502_20444.m111FanMatrix`,
  `Papers.arxiv_2502_20444.genFun_m111_mesonicLambda`

## Source correspondence

- `main.tex` (`arXiv:2502.20444v4`, Sections 4.1–4.3, lines
  1173–1419): `\label{eq:locPnreducedvars}`,
  `\label{eq:conifoldmesonic}`.

## Formalization Notes

None. -/

@[expose] public noncomputable section
namespace Papers.arxiv_2502_20444
open AlgebraicTopology Finset Matrix
open scoped Polynomial

/-! ### 1. Local $\mathbb{P}^{n-1}$ (`K_{\mathbb{P}^{n-1}}`, Section 4.1) -/

/-- Charge matrix $Q = (1, \dots, 1, -n)$ of $X = K_{\mathbb{P}^{n-1}}$ (`main.tex` line 1188). -/
def localProjCharge (n : ℕ) : Matrix (Fin 1) (Fin (n + 1)) ℝ :=
  Matrix.of fun _ ↦ Fin.lastCases (-(n : ℝ)) (fun _ ↦ 1)
@[simp, grind =] theorem localProjCharge_castSucc (n : ℕ) (a : Fin 1) (i : Fin n) :
    localProjCharge n a i.castSucc = 1 := by simp [localProjCharge]
@[simp, grind =] theorem localProjCharge_last (n : ℕ) (a : Fin 1) :
    localProjCharge n a (Fin.last n) = -(n : ℝ) := by simp [localProjCharge]
/-- Calabi–Yau charge condition for `localProjCharge n` (`main.tex` line 1188). -/
theorem isCalabiYauCharge_localProjCharge (n : ℕ) : IsCalabiYauCharge (localProjCharge n) :=
  fun _ ↦ by rw [Fin.sum_univ_castSucc]; simp
private lemma jkPoles_localProj_pos (n : ℕ) {η : Fin 1 → ℝ} (hη : 0 < η 0) :
    jkPoles (localProjCharge n) η = univ.image fun i : Fin n ↦ ({i.castSucc} : Finset _) := by
  ext I; rw [mem_jkPoles_rank_one_pos (localProjCharge n) hη, mem_image]
  refine ⟨fun ⟨k, hk, hI⟩ ↦ ?_, fun ⟨i, _, hI⟩ ↦ ⟨i.castSucc, by simp, hI.symm⟩⟩
  revert hk hI; refine Fin.lastCases (fun h _ ↦ ?_) (fun i _ hI ↦ ⟨i, mem_univ i, hI.symm⟩) k
  simp only [localProjCharge_last, Left.neg_pos_iff] at h
  exact absurd h (not_lt_of_ge n.cast_nonneg)
private lemma jkResidue_localProj_pos (n : ℕ) {η : Fin 1 → ℝ} (hη : 0 < η 0)
    (f : (Fin 1 → ℝ) → ℝ) (ε : Fin (n + 1) → ℝ) : jkResidue (localProjCharge n) η f ε =
      ∑ i : Fin n, f (fun _ ↦ -ε i.castSucc) / ((ε (Fin.last n) + (n : ℝ) * ε i.castSucc) *
        ∏ j ∈ univ.erase i, (ε j.castSucc - ε i.castSucc)) := by
  rw [jkResidue_def, jkPoles_localProj_pos n hη,
    sum_image fun _ _ _ _ h ↦ Fin.castSucc_inj.mp (singleton_injective h)]
  refine sum_congr rfl fun i _ ↦ ?_; rw [poleResidueTerm_rank_one (localProjCharge n) i.castSucc
    (by simp) f ε]; simp only [localProjCharge_castSucc, abs_one, one_mul, div_one]; congr 2
  rw [show (univ : Finset (Fin (n + 1))).erase i.castSucc =
      insert (Fin.last n) (((univ : Finset (Fin n)).erase i).image Fin.castSucc) from by
      ext k; exact Fin.lastCases (by simp [(Fin.castSucc_lt_last i).ne'])
        (fun j ↦ by simp [Fin.castSucc_inj, (Fin.castSucc_lt_last j).ne]) k,
    prod_insert (by simp [(Fin.castSucc_lt_last _).ne]),
    prod_image fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h]
  exact congrArg₂ _ (by simp [sub_neg_eq_add, mul_comm]) (prod_congr rfl fun _ _ ↦ by simp)
private lemma orbifoldEulerNumber_localProj_pos (n : ℕ) {η : Fin 1 → ℝ} (hη : 0 < η 0) :
    orbifoldEulerNumber (localProjCharge n) η = n := by
  rw [orbifoldEulerNumber_def, jkPoles_localProj_pos n hη,
    sum_image fun _ _ _ _ h ↦ Fin.castSucc_inj.mp (singleton_injective h)]
  refine (sum_congr rfl fun i _ ↦ (?_ : _ = (1 : ℝ))).trans (by simp)
  rw [dite_eq_left (card_singleton _), Matrix.det_fin_one, poleSubmatrix_apply, mem_singleton.mp
    (({i.castSucc} : Finset (Fin (n + 1))).orderIsoOfFin (card_singleton _) 0).2]; simp

/-- Positive-chamber equivariant volume of local $\mathbb{P}^{n-1}$ (`main.tex` line 1196). -/
theorem equivariantVolume_localProj_pos (n : ℕ) {η : Fin 1 → ℝ} (hη : 0 < η 0) (t : Fin 1 → ℝ)
    (ε : Fin (n + 1) → ℝ) : equivariantVolume (localProjCharge n) η t ε =
      ∑ i : Fin n, Real.exp (-t 0 * ε i.castSucc) / ((ε (Fin.last n) + (n : ℝ) * ε i.castSucc) *
        ∏ j ∈ univ.erase i, (ε j.castSucc - ε i.castSucc)) := by
  rw [equivariantVolume_def, jkResidue_localProj_pos n hη]
  exact sum_congr rfl fun _ _ ↦ by rw [Fin.sum_univ_one]; ring_nf
/-- Positive-chamber generating function of local $\mathbb{P}^{n-1}$ (`main.tex`:1201–1203). -/
theorem equivariantIntersectionGenFun_localProj_pos (n : ℕ) {η : Fin 1 → ℝ} (hη : 0 < η 0)
    (lam ε : Fin (n + 1) → ℝ) : equivariantIntersectionGenFun (localProjCharge n) η lam ε =
      ∑ i : Fin n, (Real.exp (lam (Fin.last n) * (ε (Fin.last n) + (n : ℝ) * ε i.castSucc)) /
        (ε (Fin.last n) + (n : ℝ) * ε i.castSucc)) * ∏ j ∈ univ.erase i,
          (Real.exp (lam j.castSucc * (ε j.castSucc - ε i.castSucc)) /
            (ε j.castSucc - ε i.castSucc)) := by
  rw [equivariantIntersectionGenFun_def, jkResidue_localProj_pos n hη]
  refine sum_congr rfl fun i _ ↦ ?_; rw [prod_div_distrib, div_mul_div_comm, ← Real.exp_sum,
    ← Real.exp_add]; congr 2; rw [Fin.sum_univ_castSucc, add_comm _ (_ * lam (Fin.last n)),
    ← add_sum_erase _ _ (mem_univ i), show equivChernRoot (localProjCharge n) ε
      (fun _ ↦ -ε i.castSucc) i.castSucc = 0 by simp [equivChernRoot_def], zero_mul, zero_add]
  exact congrArg₂ _ (by simp [equivChernRoot_def]; ring)
    (sum_congr rfl fun _ _ ↦ by simp [equivChernRoot_def]; ring)
/-- Positive-chamber mesonic generating function of local $\mathbb{P}^{n-1}$ (`main.tex`:1209). -/
theorem genFun_localProj_pos_of_isMesonicTwist (n : ℕ) {η : Fin 1 → ℝ} (hη : 0 < η 0)
    {lamMes : Fin (n + 1) → ℝ} (hlam : IsMesonicTwist (localProjCharge n) lamMes)
    (ε : Fin (n + 1) → ℝ) : equivariantIntersectionGenFun (localProjCharge n) η lamMes ε =
      Real.exp (∑ i : Fin (n + 1), lamMes i * ε i) * ∑ i : Fin n, ((ε (Fin.last n) +
        (n : ℝ) * ε i.castSucc) * ∏ j ∈ univ.erase i, (ε j.castSucc - ε i.castSucc))⁻¹ := by
  rw [genFun_of_isMesonicTwist η hlam ε, mesonicEquivVolume_def, equivariantVolume_localProj_pos n
    hη]; exact congrArg₂ _ (congrArg _ (sum_congr rfl fun _ _ ↦ mul_comm _ _))
    (sum_congr rfl fun _ _ ↦ by simp [one_div])

/-- Toric fan cokernel matrix $v_\alpha^i$ of local $\mathbb{P}^{n-1}$ (`main.tex` line 1225). -/
def localProjFanMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℝ :=
  Matrix.of fun i α ↦ Fin.lastCases ((n : ℝ)⁻¹) (fun j ↦ if j = α then 1 else 0) i
@[simp, grind =] theorem localProjFanMatrix_castSucc (n : ℕ) (j α : Fin n) :
    localProjFanMatrix n j.castSucc α = if j = α then 1 else 0 := by simp [localProjFanMatrix]
@[simp, grind =] theorem localProjFanMatrix_last (n : ℕ) (α : Fin n) :
    localProjFanMatrix n (Fin.last n) α = (n : ℝ)⁻¹ := by simp [localProjFanMatrix]
/-- `localProjFanMatrix n` lies in the kernel of `localProjCharge n` (`main.tex` line 1224). -/
theorem isFanCokernel_localProjFanMatrix (n : ℕ) :
    IsFanCokernel (localProjCharge n) (localProjFanMatrix n) :=
  fun _ α ↦ by rw [Fin.sum_univ_castSucc]; simp [Nat.cast_ne_zero.mpr α.pos.ne']
/-- Reduced parameters $\nu_\alpha = \epsilon_\alpha + \epsilon_{n+1}/n$ (`main.tex`:1217). -/
theorem effectiveEquivParam_localProjFanMatrix (n : ℕ) (ε : Fin (n + 1) → ℝ) (α : Fin n) :
    effectiveEquivParam (localProjFanMatrix n) ε α = ε α.castSucc + ε (Fin.last n) / (n : ℝ) := by
  rw [effectiveEquivParam_apply, Fin.sum_univ_castSucc]; simp [div_eq_inv_mul]
/-- Mesonic Kähler parameters $\lambda_{\mathrm{mes.}}^i$. -/
theorem mesonicLambda_localProjFanMatrix (n : ℕ) (μ : Fin n → ℝ) :
    mesonicLambda (localProjFanMatrix n) μ = Fin.lastCases ((n : ℝ)⁻¹ * ∑ α : Fin n, μ α) μ := by
  ext k; exact Fin.lastCases (by simp [mesonicLambda_apply, Finset.mul_sum])
    (fun i ↦ by simp [mesonicLambda_apply]) k
private lemma sum_inv_mul_prod_sub {n : ℕ} (hn : 0 < n) {ν : Fin n → ℝ}
    (hdist : Pairwise fun α β ↦ ν α ≠ ν β) (hν : ∀ α : Fin n, ν α ≠ 0) :
    ∑ α : Fin n, (ν α * ∏ β ∈ univ.erase α, (ν β - ν α))⁻¹ = (∏ α : Fin n, ν α)⁻¹ := by
  have heval := congrArg (Polynomial.eval (0 : ℝ)) (Lagrange.sum_basis
    (fun _ _ _ _ h ↦ by_contra fun hne ↦ hdist hne h) ⟨⟨0, hn⟩, mem_univ _⟩)
  rw [Polynomial.eval_finsetSum, Polynomial.eval_one] at heval
  rw [← mul_one (∏ α : Fin n, ν α)⁻¹, ← heval, Finset.mul_sum]; symm
  refine sum_congr rfl fun α _ ↦ ?_; rw [Lagrange.basis, Polynomial.eval_prod]
  simp_rw [show ∀ β, Polynomial.eval (0 : ℝ) (Lagrange.basisDivisor (ν α) (ν β)) =
      ν β * (ν β - ν α)⁻¹ from fun β ↦ by
    simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, zero_sub]
    rw [show ν α - ν β = -(ν β - ν α) by ring, inv_neg, neg_mul_neg, mul_comm],
    prod_mul_distrib, prod_inv_distrib, ← mul_prod_erase univ ν (mem_univ α), mul_inv,
    mul_assoc (ν α)⁻¹, inv_mul_cancel_left₀ (prod_ne_zero_iff.mpr fun β _ ↦ hν β)]
private lemma sum_div_prod_sub_of_degree_lt {n : ℕ} {x : Fin n → ℝ}
    (hx : Pairwise fun i j ↦ x i ≠ x j) {P : ℝ[X]} (hdeg : P.natDegree + 1 < n) :
    ∑ i : Fin n, P.eval (x i) / ∏ j ∈ univ.erase i, (x j - x i) = 0 := by
  have hcoeff := Lagrange.coeff_eq_sum (P := P) (fun _ _ _ _ h ↦ by_contra fun hne ↦ hx hne h)
    (by rw [card_univ, Fintype.card_fin]; exact Polynomial.degree_le_natDegree.trans_lt
          (WithBot.coe_lt_coe.mpr (Nat.lt_of_succ_lt hdeg)))
  rw [card_univ, Fintype.card_fin,
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_sub_of_add_lt hdeg)] at hcoeff
  simp_rw [show ∀ i : Fin n, ∏ j ∈ univ.erase i, (x j - x i) =
      (∏ j ∈ univ.erase i, (x i - x j)) * (-1 : ℝ) ^ (n - 1) from fun i ↦ by
    simp_rw [show ∀ j, x j - x i = (x i - x j) * (-1 : ℝ) from fun _ ↦ by ring]
    rw [prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin],
    div_mul_eq_div_div, div_eq_mul_inv _ ((-1 : ℝ) ^ (n - 1)), ← Finset.sum_mul, ← hcoeff, zero_mul]

/-- Positive-chamber collapse of the mesonic volume. -/
theorem mesonicEquivVolume_localProj_pos_eq {n : ℕ} (hn : 0 < n) {η : Fin 1 → ℝ} (hη : 0 < η 0)
    {ε : Fin (n + 1) → ℝ} (hdist : Pairwise fun α β ↦ effectiveEquivParam (localProjFanMatrix n)
      ε α ≠ effectiveEquivParam (localProjFanMatrix n) ε β)
    (hν : ∀ α : Fin n, effectiveEquivParam (localProjFanMatrix n) ε α ≠ 0) :
    mesonicEquivVolume (localProjCharge n) η ε =
      ((n : ℝ) * ∏ α : Fin n, effectiveEquivParam (localProjFanMatrix n) ε α)⁻¹ := by
  rw [mesonicEquivVolume_def, equivariantVolume_localProj_pos n hη, mul_inv (n : ℝ),
    ← sum_inv_mul_prod_sub hn hdist hν, Finset.mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.zero_apply, neg_zero, zero_mul, Real.exp_zero, one_div]
  rw [← mul_inv, ← mul_assoc, show (n : ℝ) * effectiveEquivParam (localProjFanMatrix n) ε i =
    ε (Fin.last n) + (n : ℝ) * ε i.castSucc by
      rw [effectiveEquivParam_localProjFanMatrix]; field_simp [Nat.cast_ne_zero.mpr hn.ne']; ring]
  congr 2; exact prod_congr rfl fun _ _ ↦ by
    rw [effectiveEquivParam_localProjFanMatrix, effectiveEquivParam_localProjFanMatrix]; ring

/-- Positive-chamber reduced generating function and $\frac{1}{n}\mathbb{V}_{\mathbb{C}^n}$
(`\label{eq:locPnmesonicequivolMZ}`, `main.tex` lines 1232–1241). -/
theorem genFun_localProj_mesonicLambda_eq {n : ℕ} (hn : 0 < n) {η : Fin 1 → ℝ} (hη : 0 < η 0)
    (μ : Fin n → ℝ) {ε : Fin (n + 1) → ℝ} (hdist : Pairwise fun α β ↦
      effectiveEquivParam (localProjFanMatrix n) ε α ≠
        effectiveEquivParam (localProjFanMatrix n) ε β)
    (hν : ∀ α : Fin n, effectiveEquivParam (localProjFanMatrix n) ε α ≠ 0) :
    let ν := effectiveEquivParam (localProjFanMatrix n) ε
    equivariantIntersectionGenFun (localProjCharge n) η (mesonicLambda (localProjFanMatrix n) μ) ε =
        Real.exp (∑ α : Fin n, μ α * ν α) / ((n : ℝ) * ∏ α : Fin n, ν α) ∧
      equivariantIntersectionGenFun (localProjCharge n) η
        (mesonicLambda (localProjFanMatrix n) μ) ε =
          (n : ℝ)⁻¹ * equivariantIntersectionGenFun (complexSpaceCharge n) ![] μ ν := by
  dsimp only; refine (and_iff_left_of_imp fun h1 ↦ ?_).mpr ?_
  · rw [h1, equivariantIntersectionGenFun_def, jkResidue_rank_zero]
    simp only [equivChernRoot_zero_phi, div_eq_mul_inv, mul_inv]; rw [show ∑ α : Fin n,
      μ α * effectiveEquivParam (localProjFanMatrix n) ε α = ∑ α : Fin n,
        effectiveEquivParam (localProjFanMatrix n) ε α * μ α from
      sum_congr rfl fun _ _ ↦ mul_comm _ _]; ring
  · rw [genFun_of_isMesonicTwist η (isMesonicTwist_mesonicLambda
      (isFanCokernel_localProjFanMatrix n) μ) ε, sum_eps_mul_mesonicLambda,
      mesonicEquivVolume_localProj_pos_eq hn hη hdist hν, div_eq_mul_inv]
    congr 2; exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Negative-chamber ($\eta_0 < 0$, $n \ge 1$) JK pole `{Fin.last n}` (`main.tex` line 1250). -/
theorem jkPoles_localProj_neg {n : ℕ} (hn : 0 < n) {η : Fin 1 → ℝ} (hη : η 0 < 0) :
    jkPoles (localProjCharge n) η = {{Fin.last n}} := by
  ext I; rw [mem_jkPoles_rank_one_neg (localProjCharge n) hη, mem_singleton]
  refine ⟨fun ⟨k, hk, hI⟩ ↦ ?_, fun hI ↦ ⟨Fin.last n, by simp [hn], hI⟩⟩
  revert hk hI; exact Fin.lastCases (fun _ hI ↦ hI)
    (fun _ h _ ↦ absurd (by simpa using h : (1 : ℝ) < 0) (by norm_num)) k
private lemma jkResidue_localProj_neg {n : ℕ} (hn : 0 < n) {η : Fin 1 → ℝ} (hη : η 0 < 0)
    (f : (Fin 1 → ℝ) → ℝ) (ε : Fin (n + 1) → ℝ) : jkResidue (localProjCharge n) η f ε =
      f (fun _ ↦ ε (Fin.last n) / (n : ℝ)) /
        ((n : ℝ) * ∏ i : Fin n, (ε i.castSucc + ε (Fin.last n) / (n : ℝ))) := by
  rw [jkResidue_def, jkPoles_localProj_neg hn hη, sum_singleton,
    poleResidueTerm_rank_one (localProjCharge n) (Fin.last n) (by simp [hn.ne']) f ε,
    show (univ : Finset (Fin (n + 1))).erase (Fin.last n) = univ.image Fin.castSucc from by
      ext k; exact Fin.lastCases (by simp) (fun i ↦ by simp [(Fin.castSucc_lt_last i).ne]) k,
    prod_image fun _ _ _ _ h ↦ Fin.castSucc_inj.mp h]
  simp only [localProjCharge_last, localProjCharge_castSucc, abs_neg, abs_of_pos
    (Nat.cast_pos.mpr hn : (0 : ℝ) < n), div_neg, sub_neg_eq_add, mul_one]; congr 2; ext _; ring
/-- Negative-chamber equivariant volume of local $\mathbb{P}^{n-1}$ (`main.tex` line 1248). -/
theorem equivariantVolume_localProj_neg {n : ℕ} (hn : 0 < n) {η : Fin 1 → ℝ} (hη : η 0 < 0)
    (t : Fin 1 → ℝ) (ε : Fin (n + 1) → ℝ) : equivariantVolume (localProjCharge n) η t ε =
      (n : ℝ) ^ (n - 1) * Real.exp (t 0 * ε (Fin.last n) / (n : ℝ)) /
        ∏ i : Fin n, ((n : ℝ) * ε i.castSucc + ε (Fin.last n)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [equivariantVolume_def, jkResidue_localProj_neg hn hη]; simp_rw [show ∀ i : Fin n,
    ε i.castSucc + ε (Fin.last n) / (n : ℝ) = (n : ℝ)⁻¹ * ((n : ℝ) * ε i.castSucc + ε (Fin.last n))
      from fun _ ↦ by field_simp [hn0]]; obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← mul_assoc, Nat.succ_sub_one,
    inv_pow, pow_succ' (m.succ : ℝ), mul_inv, mul_inv_cancel_left₀ hn0, Fin.sum_univ_one,
    div_mul_eq_div_div, div_inv_eq_mul]; ring_nf
/-- Negative-chamber generating function of local $\mathbb{P}^{n-1}$ (`main.tex`:1252–1253). -/
theorem equivariantIntersectionGenFun_localProj_neg {n : ℕ} (hn : 0 < n) {η : Fin 1 → ℝ}
    (hη : η 0 < 0) (lam ε : Fin (n + 1) → ℝ) : equivariantIntersectionGenFun (localProjCharge n)
      η lam ε = Real.exp (∑ i : Fin n, lam i.castSucc * (ε i.castSucc + ε (Fin.last n) / (n : ℝ))) /
        ((n : ℝ) * ∏ i : Fin n, (ε i.castSucc + ε (Fin.last n) / (n : ℝ))) := by
  rw [equivariantIntersectionGenFun_def, jkResidue_localProj_neg hn hη]; congr 2
  rw [Fin.sum_univ_castSucc, show equivChernRoot (localProjCharge n) ε
    (fun _ ↦ ε (Fin.last n) / (n : ℝ)) (Fin.last n) * lam (Fin.last n) = 0 by
      simp [equivChernRoot_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne' : (n : ℝ) ≠ 0)],
    add_zero]; exact sum_congr rfl fun _ _ ↦ by simp [equivChernRoot_def]; ring
private lemma localProj_nu_props {n : ℕ} (hn : 0 < n) {ε : Fin (n + 1) → ℝ}
    (hdist : Pairwise fun i j : Fin n ↦ ε i.castSucc ≠ ε j.castSucc)
    (hden : ∀ i : Fin n, ε (Fin.last n) + (n : ℝ) * ε i.castSucc ≠ 0) :
    (Pairwise fun α β ↦ effectiveEquivParam (localProjFanMatrix n) ε α ≠
      effectiveEquivParam (localProjFanMatrix n) ε β) ∧
      ∀ α : Fin n, effectiveEquivParam (localProjFanMatrix n) ε α ≠ 0 :=
  ⟨fun _ _ hne h ↦ hdist hne (by
    rw [effectiveEquivParam_localProjFanMatrix, effectiveEquivParam_localProjFanMatrix] at h
    linarith), fun α h ↦ hden α (by
    rw [effectiveEquivParam_localProjFanMatrix] at h; have hm := congrArg ((n : ℝ) * ·) h
    simp only [mul_zero] at hm; field_simp [Nat.cast_ne_zero.mpr hn.ne'] at hm; linarith)⟩
/-- Chamber independence of the mesonic volume of local $\mathbb{P}^{n-1}$ (`main.tex`:1244). -/
theorem mesonicEquivVolume_localProj_pos_eq_neg {n : ℕ} (hn : 0 < n) {ηPos ηNeg : Fin 1 → ℝ}
    (hηPos : 0 < ηPos 0) (hηNeg : ηNeg 0 < 0) {ε : Fin (n + 1) → ℝ}
    (hdist : Pairwise fun i j : Fin n ↦ ε i.castSucc ≠ ε j.castSucc)
    (hden : ∀ i : Fin n, ε (Fin.last n) + (n : ℝ) * ε i.castSucc ≠ 0) :
    mesonicEquivVolume (localProjCharge n) ηPos ε =
      mesonicEquivVolume (localProjCharge n) ηNeg ε := by
  obtain ⟨hdistν, hν⟩ := localProj_nu_props hn hdist hden
  rw [mesonicEquivVolume_localProj_pos_eq hn hηPos hdistν hν, mesonicEquivVolume_def,
    equivariantVolume_def, jkResidue_localProj_neg hn hηNeg]
  simp only [Fin.sum_univ_one, Pi.zero_apply, mul_zero, Real.exp_zero, one_div]
  simp_rw [effectiveEquivParam_localProjFanMatrix]
private lemma isMesonicEquivConstraint_localProj_of_last_deriv_zero {n : ℕ} {η : Fin 1 → ℝ}
    {lamMes ε : Fin (n + 1) → ℝ} (hlam : IsMesonicTwist (localProjCharge n) lamMes)
    (hvol : mesonicEquivVolume (localProjCharge n) η ε ≠ 0) (hlast_res : jkResidue
      (localProjCharge n) η (fun φ ↦ equivChernRoot (localProjCharge n) ε φ (Fin.last n)) ε = 0) :
    IsMesonicEquivConstraint (localProjCharge n) η lamMes ε ↔ ε (Fin.last n) = 0 := by
  have hne : equivariantIntersectionGenFun (localProjCharge n) η lamMes ε ≠ 0 :=
    (genFun_of_isMesonicTwist η hlam ε).symm ▸ mul_ne_zero (Real.exp_pos _).ne' hvol
  have hlast_der : partialDeriv (Fin.last n) (fun lam ↦
      Real.log (equivariantIntersectionGenFun (localProjCharge n) η lam ε)) lamMes = 0 := by
    rw [partialDeriv_log_genFun_of_isMesonicTwist η hlam hne (Fin.last n), hlast_res, zero_div]
  refine ⟨fun hcon ↦ by rw [hcon (Fin.last n), hlast_der], fun hlast0 ↦
    Fin.lastCases (by rw [hlast0, hlast_der]) fun m ↦ ?_⟩
  have hsum := sum_mul_partialDeriv_log_genFun (isFanCokernel_localProjFanMatrix n) η hlam hne m
  rw [Fin.sum_univ_castSucc, effectiveEquivParam_localProjFanMatrix, hlast0] at hsum
  simpa [hlast_der] using hsum.symm

/-- Negative-chamber ($\eta_0 < 0$, $n \ge 1$) mesonic constraint (`main.tex` line 1258). -/
theorem isMesonicEquivConstraint_localProj_neg_iff {n : ℕ} (hn : 0 < n) {η : Fin 1 → ℝ}
    (hη : η 0 < 0) {lamMes ε : Fin (n + 1) → ℝ} (hlam : IsMesonicTwist (localProjCharge n) lamMes)
    (hden : ∀ i : Fin n, ε (Fin.last n) + (n : ℝ) * ε i.castSucc ≠ 0) :
    IsMesonicEquivConstraint (localProjCharge n) η lamMes ε ↔ ε (Fin.last n) = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine isMesonicEquivConstraint_localProj_of_last_deriv_zero hlam ?_ ?_
  · rw [mesonicEquivVolume_def, equivariantVolume_def, jkResidue_localProj_neg hn hη]
    simp only [Fin.sum_univ_one, Pi.zero_apply, mul_zero, Real.exp_zero]
    refine div_ne_zero one_ne_zero (mul_ne_zero hn0 (prod_ne_zero_iff.mpr fun i _ h ↦ hden i ?_))
    have hm := congrArg ((n : ℝ) * ·) h
    simp only [mul_zero] at hm; field_simp [hn0] at hm; linarith
  · rw [jkResidue_localProj_neg hn hη]; simp [equivChernRoot_def, div_mul_cancel₀ _ hn0]

/-- Positive-chamber ($\eta_0 > 0$, $n \ge 2$) mesonic constraint (`main.tex` line 1258). -/
theorem isMesonicEquivConstraint_localProj_pos_iff {n : ℕ} (hn : 2 ≤ n) {η : Fin 1 → ℝ}
    (hη : 0 < η 0) {lamMes ε : Fin (n + 1) → ℝ} (hlam : IsMesonicTwist (localProjCharge n) lamMes)
    (hdist : Pairwise fun i j : Fin n ↦ ε i.castSucc ≠ ε j.castSucc)
    (hden : ∀ i : Fin n, ε (Fin.last n) + (n : ℝ) * ε i.castSucc ≠ 0) :
    IsMesonicEquivConstraint (localProjCharge n) η lamMes ε ↔ ε (Fin.last n) = 0 := by
  have hn_pos : 0 < n := by omega
  obtain ⟨hdistν, hν⟩ := localProj_nu_props hn_pos hdist hden
  refine isMesonicEquivConstraint_localProj_of_last_deriv_zero hlam ?_ ?_
  · rw [mesonicEquivVolume_localProj_pos_eq hn_pos hη hdistν hν]; exact inv_ne_zero
      (mul_ne_zero (Nat.cast_ne_zero.mpr hn_pos.ne') (prod_ne_zero_iff.mpr fun α _ ↦ hν α))
  · rw [jkResidue_localProj_pos n hη]; refine (sum_congr rfl fun i _ ↦ ?_).trans
      (sum_div_prod_sub_of_degree_lt (P := 1) hdist (by simp; omega))
    rw [show equivChernRoot (localProjCharge n) ε (fun _ ↦ -ε i.castSucc) (Fin.last n) =
      ε (Fin.last n) + (n : ℝ) * ε i.castSucc by simp [equivChernRoot_def]; ring,
      Polynomial.eval_one, div_mul_eq_div_div, div_self (hden i)]

/-- Under $\epsilon_{n+1} = 0$, $\nu_i = \epsilon_i$ (`main.tex` line 1257). -/
theorem effectiveEquivParam_localProj_of_last_eq_zero {n : ℕ} {ε : Fin (n + 1) → ℝ}
    (hlast : ε (Fin.last n) = 0) (i : Fin n) :
    effectiveEquivParam (localProjFanMatrix n) ε i = ε i.castSucc := by
  rw [effectiveEquivParam_localProjFanMatrix, hlast, zero_div, add_zero]

/-- Genus-zero constant-map relation in either chamber at $\epsilon_{n+1} = 0$ (`main.tex`:1262). -/
theorem equivConstMapZero_localProj_eq_complexSpace {n : ℕ} (hn : 0 < n) {η : Fin 1 → ℝ}
    (hη : η 0 ≠ 0) {lamMes ε : Fin (n + 1) → ℝ} (hlast : ε (Fin.last n) = 0)
    (hlam : IsMesonicTwist (localProjCharge n) lamMes)
    (hdist : Pairwise fun i j : Fin n ↦ ε i.castSucc ≠ ε j.castSucc)
    (hε : ∀ i : Fin n, ε i.castSucc ≠ 0) : equivConstMapZero (localProjCharge n) η lamMes ε =
      (n : ℝ)⁻¹ * equivConstMapZero (complexSpaceCharge n) ![] (fun i ↦ lamMes i.castSucc)
        (fun i ↦ ε i.castSucc) := by
  have hpos (ηP : Fin 1 → ℝ) (hP : 0 < ηP 0) :
      mesonicEquivVolume (localProjCharge n) ηP ε = ((n : ℝ) * ∏ i : Fin n, ε i.castSucc)⁻¹ := by
    have hν := funext (effectiveEquivParam_localProj_of_last_eq_zero hlast)
    rw [mesonicEquivVolume_localProj_pos_eq hn hP (by rwa [hν]) (by rwa [hν]), hν]
  rw [equivConstMapZero_of_isMesonicTwist η hlam ε, equivConstMapZero_of_isMesonicTwist ![]
      (fun a ↦ Fin.elim0 a), show mesonicEquivVolume (complexSpaceCharge n) ![]
        (fun i ↦ ε i.castSucc) = (∏ i : Fin n, ε i.castSucc)⁻¹ by
      rw [mesonicEquivVolume_def, equivariantVolume_def, jkResidue_rank_zero]; simp,
    Fin.sum_univ_castSucc, hlast, zero_mul, add_zero]; rcases lt_or_gt_of_ne hη with hneg | hp
  · rw [← mesonicEquivVolume_localProj_pos_eq_neg hn (ηPos := ![1]) (by simp) hneg hdist
      (fun i ↦ by rw [hlast, zero_add]; exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (hε i)),
      hpos ![1] (by simp), mul_inv]; ring
  · rw [hpos η hp, mul_inv]; ring
open Polynomial in
private lemma jkResidue_chernClass_localProj_pos_eq {n k : ℕ} (hk : 1 ≤ k) (hn : k + 1 ≤ n)
    {η : Fin 1 → ℝ} (hη : 0 < η 0) {ε : Fin (n + 1) → ℝ} (hlast : ε (Fin.last n) = 0)
    (hdist : Pairwise fun i j : Fin n ↦ ε i.castSucc ≠ ε j.castSucc)
    (hε : ∀ i : Fin n, ε i.castSucc ≠ 0) : jkResidue (localProjCharge n) η
      (fun φ ↦ chernClass (equivChernRoot (localProjCharge n) ε φ) k) ε =
        (n : ℝ)⁻¹ * (chernClass (fun i : Fin n ↦ ε i.castSucc) k / ∏ i : Fin n, ε i.castSucc) := by
  have hn_pos : 0 < n := (by omega); have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  let εC : Fin n → ℝ := fun i ↦ ε i.castSucc
  let R : Fin (n + 1) → ℝ[X] := Fin.lastCases (C (n : ℝ) * X) (fun j ↦ C (εC j) - X)
  have hP_deg : (chernClass R k).natDegree ≤ k := by
    rw [chernClass_eq_sum_powersetCard]; exact (natDegree_sum_le _ _).trans (Finset.sup_le_iff.mpr
      fun s hs ↦ (natDegree_prod_le _ _).trans ((sum_le_sum (g := fun _ ↦ 1) fun m _ ↦
        Fin.lastCases (by simp only [R, Fin.lastCases_last]; compute_degree!)
          (fun _ ↦ by simp only [R, Fin.lastCases_castSucc]; compute_degree!) m).trans
        (by simp [(mem_powersetCard.mp hs).2])))
  have hP_eval (z : ℝ) : (chernClass R k).eval z =
      chernClass (equivChernRoot (localProjCharge n) ε (fun _ ↦ -z)) k :=
    (AlgebraicTopology.map_chernClass (evalRingHom z) R k).trans (congrArg (chernClass · k)
      (funext fun m ↦ Fin.lastCases (by simp [R, equivChernRoot_def, hlast, mul_comm])
        (fun j ↦ by simp [R, εC, equivChernRoot_def, sub_eq_add_neg]) m))
  have hP0 : (chernClass R k).eval 0 = chernClass εC k := by
    rw [hP_eval 0, ← chernClass_comp_equiv finSumFinEquiv,
      ← chernClass_sumElim_zero_right (κ := Fin 1) εC k]; congr 1; ext (i | j)
    · change equivChernRoot _ _ _ i.castSucc = εC i; simp [equivChernRoot_def, εC]
    · rcases Fin.eq_zero j with rfl; rw [Function.comp_apply, show finSumFinEquiv
        (Sum.inr (0 : Fin 1)) = Fin.last n from Fin.ext (by simp)]; simp [equivChernRoot_def, hlast]
  let Q : ℝ[X] := chernClass R k /ₘ X
  have hPQ : C (chernClass εC k) + X * Q = chernClass R k := by
    simpa [modByMonic_X, hP0] using modByMonic_add_div (chernClass R k) X
  have hQ_deg : Q.natDegree + 1 < n := by
    have hd := natDegree_divByMonic (chernClass R k) monic_X
    rw [natDegree_X] at hd; change (chernClass R k /ₘ X).natDegree + 1 < n; omega
  rw [jkResidue_localProj_pos n hη]; refine (sum_congr rfl fun i _ ↦ (?_ : _ =
    ((n : ℝ)⁻¹ * chernClass εC k) * (εC i * ∏ j ∈ univ.erase i, (εC j - εC i))⁻¹ +
      (n : ℝ)⁻¹ * (Q.eval (εC i) / ∏ j ∈ univ.erase i, (εC j - εC i)))).trans ?_
  · have hev := congrArg (eval (εC i)) hPQ.symm
    rw [eval_add, eval_C, eval_mul, eval_X, hP_eval] at hev
    change chernClass (equivChernRoot (localProjCharge n) ε (fun _ ↦ -εC i)) k /
      ((ε (Fin.last n) + (n : ℝ) * εC i) * ∏ j ∈ univ.erase i, (εC j - εC i)) = _
    have hci : εC i ≠ 0 := hε i
    have hpr : ∏ j ∈ univ.erase i, (εC j - εC i) ≠ 0 :=
      prod_ne_zero_iff.mpr fun _ hj ↦ sub_ne_zero.mpr (hdist (ne_of_mem_erase hj))
    rw [hev, hlast, zero_add]; field_simp [hn0, hci, hpr]
  · rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_div_prod_sub_of_degree_lt hdist
      hQ_deg, mul_zero, add_zero, sum_inv_mul_prod_sub hn_pos hdist hε]; dsimp [εC]; ring
private lemma isRegularEquivParam_localProj_pos {n : ℕ} (hn : 0 < n) {η : Fin 1 → ℝ} (hη : 0 < η 0)
    {ε : Fin (n + 1) → ℝ} (hlast : ε (Fin.last n) = 0)
    (hdist : Pairwise fun i j : Fin n ↦ ε i.castSucc ≠ ε j.castSucc)
    (hε : ∀ i : Fin n, ε i.castSucc ≠ 0) : IsRegularEquivParam (localProjCharge n) η ε := by
  intro I hI hc k hk; rw [jkPoles_localProj_pos n hη, mem_image] at hI; obtain ⟨i, _, rfl⟩ := hI
  rw [show polePoint (localProjCharge n) {i.castSucc} hc ε = fun _ ↦ -ε i.castSucc from
      funext fun a ↦ Fin.eq_zero a ▸ by
        simpa using polePoint_rank_one (localProjCharge n) i.castSucc (by simp) ε,
    equivChernRoot_def, Fin.sum_univ_one]; refine Fin.lastCases (fun _ ↦ ?_) (fun j hj ↦ ?_) k hk
  · simp [hlast, mul_ne_zero (hε i) (Nat.cast_ne_zero.mpr hn.ne')]
  · simpa [sub_eq_add_neg] using sub_ne_zero.mpr
      (hdist fun h ↦ (mem_sdiff.mp hj).2 (mem_singleton.mpr (by rw [h])))
private lemma jkResidue_chernClass_succ_localProj_pos (m : ℕ) {η : Fin 1 → ℝ} (hη : 0 < η 0)
    (ε : Fin (m + 1) → ℝ) : jkResidue (localProjCharge m) η
      (fun φ ↦ chernClass (equivChernRoot (localProjCharge m) ε φ) (m + 1)) ε = 0 := by
  rw [jkResidue_localProj_pos m hη]; refine sum_eq_zero fun i _ ↦ ?_
  have hc0 : chernClass (equivChernRoot (localProjCharge m) ε (fun _ ↦ -ε i.castSucc))
      (Fintype.card (Fin (m + 1))) = 0 := (chernClass_card _).trans ((topChernClass_def _).trans
    (prod_eq_zero (mem_univ i.castSucc) (by simp [equivChernRoot_def])))
  rw [Fintype.card_fin] at hc0; rw [hc0, zero_div]

/-- Positive-chamber genus-one constant map ($n \ge 1, n \ne 2$, $\epsilon_{n+1} = 0$,
`main.tex` lines 1262–1266). -/
theorem equivConstMapOne_localProj_pos_eq_complexSpace {n : ℕ} (hn : 0 < n) (hn2 : n ≠ 2)
    {η : Fin 1 → ℝ} (hη : 0 < η 0) {lamMes ε : Fin (n + 1) → ℝ} (hlast : ε (Fin.last n) = 0)
    (hlam : IsMesonicTwist (localProjCharge n) lamMes)
    (hdist : Pairwise fun i j : Fin n ↦ ε i.castSucc ≠ ε j.castSucc)
    (hε : ∀ i : Fin n, ε i.castSucc ≠ 0) : equivConstMapOne (localProjCharge n) η lamMes ε =
      (n : ℝ)⁻¹ * equivConstMapOne (complexSpaceCharge n) ![] (fun i ↦ lamMes i.castSucc)
        (fun i ↦ ε i.castSucc) := by
  rw [equivConstMapOne_eq_jkResidue_chernClass,
    jkResidue_congr fun φ ↦ by rw [sum_equivChernRoot_mul_of_isMesonicTwist hlam, mul_comm],
    jkResidue_smul, Fin.sum_univ_castSucc, hlast, zero_mul, add_zero, ← mul_assoc,
    equivConstMapOne_eq_jkResidue_chernClass, jkResidue_rank_zero,
    show equivChernRoot (complexSpaceCharge n) (fun i ↦ ε i.castSucc) 0 =
      fun i ↦ ε i.castSucc from funext (equivChernRoot_zero_phi _ _)]; by_cases hn1 : n = 1
  · subst hn1; rw [chernClass_eq_zero_of_card_lt (fun i : Fin 1 ↦ ε i.castSucc) (by decide),
      jkResidue_chernClass_succ_localProj_pos 1 hη]; simp
  · rw [jkResidue_chernClass_localProj_pos_eq (by decide) (by omega) hη hlast hdist hε]; ring

/-- Explicit witness at the $(n = 2, \mathfrak{g} = 1)$ exception (`main.tex` line 1266). -/
theorem equivConstMapOne_localProj_two_witness {η : Fin 1 → ℝ} (hη : 0 < η 0) :
    orbifoldEulerNumber (localProjCharge 2) η = 2 ∧ equivConstMapOne (localProjCharge 2) η
      (universalLambda 1) ![1, 2, 0] ≠ (2 : ℝ)⁻¹ * equivConstMapOne (complexSpaceCharge 2) ![]
        ![1, 1] ![1, 2] := by
  have heul := orbifoldEulerNumber_localProj_pos 2 hη; refine ⟨by exact_mod_cast heul, ?_⟩
  have hLHS : equivConstMapOne (localProjCharge 2) η (universalLambda 1) ![1, 2, 0] = 1 / 4 := by
    rw [equivConstMapOne_of_isMesonicTwist η
        (isMesonicTwist_universalLambda (isCalabiYauCharge_localProjCharge 2) 1) ![1, 2, 0],
      sum_secondPartialDeriv_genFun_eq_orbifoldEulerNumber (localProjCharge 2) η rfl
        (isRegularEquivParam_localProj_pos (by decide) hη rfl
          (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
          (fun i ↦ by fin_cases i <;> norm_num)), heul, Fin.sum_univ_three]
    norm_num [universalLambda_apply]
  have hc2 : chernClass (![1, 2] : Fin 2 → ℝ) 2 = 2 := (chernClass_card (![1, 2] : Fin 2 → ℝ)).trans
    (by norm_num [topChernClass_def, Fin.prod_univ_two])
  rw [hLHS, equivConstMapOne_eq_jkResidue_chernClass, jkResidue_rank_zero,
    show equivChernRoot (complexSpaceCharge 2) (![1, 2] : Fin 2 → ℝ) 0 = ![1, 2] from
      funext (equivChernRoot_zero_phi _ _), hc2, Fin.prod_univ_two, Fin.sum_univ_two]; norm_num

/-- Positive-chamber higher-genus constant map ($n \ge 1, n \ne 3$, $\epsilon_{n+1} = 0$,
`main.tex` lines 1262–1266). -/
theorem equivConstMapHigher_localProj_pos_eq_complexSpace {n : ℕ} (hn : 0 < n) (hn3 : n ≠ 3)
    {η : Fin 1 → ℝ} (hη : 0 < η 0) (g : ℕ) {ε : Fin (n + 1) → ℝ} (hlast : ε (Fin.last n) = 0)
    (hdist : Pairwise fun i j : Fin n ↦ ε i.castSucc ≠ ε j.castSucc)
    (hε : ∀ i : Fin n, ε i.castSucc ≠ 0) : equivConstMapHigher (localProjCharge n) η g ε =
      (n : ℝ)⁻¹ * equivConstMapHigher (complexSpaceCharge n) ![] g (fun i ↦ ε i.castSucc) := by
  rw [equivConstMapHigher_eq_jkResidue_chernClass, equivConstMapHigher_eq_jkResidue_chernClass,
    jkResidue_rank_zero, show equivChernRoot (complexSpaceCharge n) (fun i ↦ ε i.castSucc) 0 =
      fun i ↦ ε i.castSucc from funext (equivChernRoot_zero_phi _ _)]; by_cases hle : n ≤ 2
  · interval_cases n
    · rw [chernClass_eq_zero_of_card_lt (fun i : Fin 1 ↦ ε i.castSucc) (by decide),
        jkResidue_localProj_pos 1 hη, Fin.sum_univ_one, chernClass_eq_zero_of_card_lt _
          (by decide), zero_div]; simp
    · rw [chernClass_eq_zero_of_card_lt (fun i : Fin 2 ↦ ε i.castSucc) (by decide),
        jkResidue_chernClass_succ_localProj_pos 2 hη]; simp
  · rw [jkResidue_chernClass_localProj_pos_eq (by decide) (by omega) hη hlast hdist hε]; ring

private lemma bernoulli_two_mul_ne_zero {k : ℕ} (hk : k ≠ 0) : bernoulli (2 * k) ≠ 0 := by
  intro h0
  have hz : riemannZeta (2 * (k : ℂ)) ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_lt_re
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat,
      Complex.natCast_im, mul_zero, sub_zero]
    linarith
  have hval := riemannZeta_two_mul_nat hk
  rw [h0, Rat.cast_zero, mul_zero, zero_div] at hval
  exact hz hval

/-- Nonvanishing of the Hodge-integral coefficient $\int_{\overline{\mathcal{M}}_{\mathfrak{g}}}
c_{\mathfrak{g}-1}^3$ for every genus $\mathfrak{g} \ge 2$. -/
theorem hodgeIntegralCube_ne_zero {g : ℕ} (hg : 2 ≤ g) : hodgeIntegralCube g ≠ 0 := by
  rw [hodgeIntegralCube_def]
  have hb1 : |(bernoulli (2 * g) : ℝ)| ≠ 0 :=
    abs_ne_zero.mpr (Rat.cast_ne_zero.mpr (bernoulli_two_mul_ne_zero (by omega)))
  have hb2 : |(bernoulli (2 * g - 2) : ℝ)| ≠ 0 := by
    have hsub : 2 * g - 2 = 2 * (g - 1) := by omega
    rw [hsub]
    exact abs_ne_zero.mpr (Rat.cast_ne_zero.mpr (bernoulli_two_mul_ne_zero (by omega)))
  have hd1 : (2 * (g : ℝ)) ≠ 0 := by positivity
  have hd2 : (2 * (g : ℝ) - 2) ≠ 0 := by
    have hg' : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    linarith
  have hd3 : ((2 * g - 2).factorial : ℝ) ≠ 0 := by positivity
  exact mul_ne_zero (mul_ne_zero (div_ne_zero hb1 hd1) (div_ne_zero hb2 hd2)) (inv_ne_zero hd3)

/-- All-genus exception for local $\mathbb{P}^2$ ($n = 3$, $\mathfrak{g} \ge 2$,
`main.tex` line 1266): $N_{\mathfrak{g},0}(K_{\mathbb{P}^2}) \ne \frac{1}{3}
N_{\mathfrak{g},0}(\mathbb{C}^3)$ for every $\mathfrak{g} \ge 2$. -/
theorem equivConstMapHigher_localProj_three_ne {η : Fin 1 → ℝ} (hη : 0 < η 0) {g : ℕ}
    (hg : 2 ≤ g) :
    orbifoldEulerNumber (localProjCharge 3) η = 3 ∧ equivConstMapHigher (localProjCharge 3) η g
      ![1, 2, 3, 0] ≠ (3 : ℝ)⁻¹ * equivConstMapHigher (complexSpaceCharge 3) ![] g ![1, 2, 3] := by
  have heul := orbifoldEulerNumber_localProj_pos 3 hη; refine ⟨by exact_mod_cast heul, ?_⟩
  have hhodge : hodgeIntegralCube g ≠ 0 := hodgeIntegralCube_ne_zero hg
  have hc3 : chernClass (![1, 2, 3] : Fin 3 → ℝ) 3 = 6 := (chernClass_card
    (![1, 2, 3] : Fin 3 → ℝ)).trans (by norm_num [topChernClass_def, Fin.prod_univ_three])
  rw [equivConstMapHigher_eq_classical_of_threefold (localProjCharge 3) η rfl g
      (isRegularEquivParam_localProj_pos (by decide) hη rfl
        (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
        (fun i ↦ by fin_cases i <;> norm_num)), heul, classicalConstMapHigher_def,
    equivConstMapHigher_eq_jkResidue_chernClass, jkResidue_rank_zero, show equivChernRoot
      (complexSpaceCharge 3) (![1, 2, 3] : Fin 3 → ℝ) 0 = ![1, 2, 3] from
      funext (equivChernRoot_zero_phi _ _), hc3, Fin.prod_univ_three]
  intro heq
  norm_num at heq
  have hpow : ((-1 : ℝ) ^ g) ≠ 0 := pow_ne_zero g (by norm_num)
  have hmul : ((-1 : ℝ) ^ g) * hodgeIntegralCube g * (4 / 3 : ℝ) = 0 := by linarith
  have h43 : (4 / 3 : ℝ) ≠ 0 := by norm_num
  exact mul_ne_zero (mul_ne_zero hpow hhodge) h43 hmul

/-- Explicit witness at the $(n = 3, \mathfrak{g} = 2)$ exception (`main.tex` line 1266). -/
theorem equivConstMapHigher_localProj_three_witness {η : Fin 1 → ℝ} (hη : 0 < η 0) :
    orbifoldEulerNumber (localProjCharge 3) η = 3 ∧ equivConstMapHigher (localProjCharge 3) η 2
      ![1, 2, 3, 0] ≠ (3 : ℝ)⁻¹ * equivConstMapHigher (complexSpaceCharge 3) ![] 2 ![1, 2, 3] :=
  equivConstMapHigher_localProj_three_ne hη le_rfl

/-! ### 2. Resolved Conifold (Section 4.2) -/

/-- Charge matrix $Q = (1, 1, -1, -1)$ of the resolved conifold (`main.tex` line 1273). -/
def conifoldCharge : Matrix (Fin 1) (Fin 4) ℝ := Matrix.of ![![1, 1, -1, -1]]
@[simp, grind =] theorem conifoldCharge_apply (a : Fin 1) (i : Fin 4) :
    conifoldCharge a i = (![1, 1, -1, -1] : Fin 4 → ℝ) i := Fin.eq_zero a ▸ rfl

/-- Calabi–Yau charge condition for `conifoldCharge` (`main.tex` line 1273). -/
theorem isCalabiYauCharge_conifoldCharge : IsCalabiYauCharge conifoldCharge :=
  fun a ↦ Fin.eq_zero a ▸ by simp [Fin.sum_univ_four]
private lemma jkResidue_conifold {η : Fin 1 → ℝ} (hη : 0 < η 0) (f : (Fin 1 → ℝ) → ℝ)
    (ε : Fin 4 → ℝ) : jkResidue conifoldCharge η f ε = (ε 1 - ε 0)⁻¹ *
      (f (fun _ ↦ -ε 0) / ((ε 2 + ε 0) * (ε 3 + ε 0)) -
        f (fun _ ↦ -ε 1) / ((ε 2 + ε 1) * (ε 3 + ε 1))) := by
  have hp : jkPoles conifoldCharge η = {{0}, {1}} := by
    ext I; rw [mem_jkPoles_rank_one_pos conifoldCharge hη]; simp only [mem_insert, mem_singleton]
    exact ⟨fun ⟨i, hi, hI⟩ ↦ by fin_cases i <;> norm_num [conifoldCharge] at hi <;> simp [hI],
      fun hI ↦ by rcases hI with rfl | rfl <;> [exact ⟨0, by simp, rfl⟩; exact ⟨1, by simp, rfl⟩]⟩
  rw [jkResidue_def, hp, sum_pair (by decide : ({0} : Finset (Fin 4)) ≠ {1}),
    poleResidueTerm_rank_one conifoldCharge 0 (by simp) f ε, poleResidueTerm_rank_one
      conifoldCharge 1 (by simp) f ε, show (univ : Finset (Fin 4)).erase 0 = {1, 2, 3} by decide,
    show (univ : Finset (Fin 4)).erase 1 = {0, 2, 3} by decide]
  simp only [conifoldCharge_apply, Matrix.cons_val_zero, Matrix.cons_val_one, abs_one, one_mul,
    div_one, mem_insert, mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, prod_insert,
    prod_singleton]; dsimp
  rw [show ε 0 - ε 1 * 1 = -(ε 1 - ε 0) by ring, show ε 1 - ε 0 * 1 = ε 1 - ε 0 by ring]
  simp only [div_eq_mul_inv, neg_mul, inv_neg, mul_inv]; ring

/-- Positive-chamber equivariant volume of the resolved conifold (`main.tex` lines 1286–1287). -/
theorem equivariantVolume_conifold {η : Fin 1 → ℝ} (hη : 0 < η 0) (t : Fin 1 → ℝ) (ε : Fin 4 → ℝ) :
    equivariantVolume conifoldCharge η t ε = (ε 1 - ε 0)⁻¹ *
      (Real.exp (-t 0 * ε 0) / ((ε 2 + ε 0) * (ε 3 + ε 0)) -
        Real.exp (-t 0 * ε 1) / ((ε 2 + ε 1) * (ε 3 + ε 1))) := by
  rw [equivariantVolume_def, jkResidue_conifold hη]; simp only [Fin.sum_univ_one]; ring_nf

/-- Positive-chamber generating function of the resolved conifold (`main.tex` lines 1292–1296). -/
theorem equivariantIntersectionGenFun_conifold {η : Fin 1 → ℝ} (hη : 0 < η 0) (lam ε : Fin 4 → ℝ) :
    equivariantIntersectionGenFun conifoldCharge η lam ε = (ε 1 - ε 0)⁻¹ *
      (Real.exp (lam 1 * (ε 1 - ε 0) + lam 2 * (ε 2 + ε 0) + lam 3 * (ε 3 + ε 0)) /
        ((ε 2 + ε 0) * (ε 3 + ε 0)) - Real.exp (lam 0 * (ε 0 - ε 1) + lam 2 * (ε 2 + ε 1) +
          lam 3 * (ε 3 + ε 1)) / ((ε 2 + ε 1) * (ε 3 + ε 1))) := by
  rw [equivariantIntersectionGenFun_def, jkResidue_conifold hη]
  congr 2 <;> (congr 2; simp [Fin.sum_univ_four, equivChernRoot_def]; ring)

/-- Mesonic twist $\lambda^1 + \lambda^2 = \lambda^3 + \lambda^4$ (`main.tex` line 1298). -/
theorem isMesonicTwist_conifoldCharge_iff (lam : Fin 4 → ℝ) :
    IsMesonicTwist conifoldCharge lam ↔ lam 0 + lam 1 = lam 2 + lam 3 := by
  rw [isMesonicTwist_iff, Fin.forall_fin_one, Fin.sum_univ_four]; dsimp [conifoldCharge]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Positive-chamber mesonic equivariant volume of the resolved conifold (`main.tex`:1300–1302). -/
theorem mesonicEquivVolume_conifold {η : Fin 1 → ℝ} (hη : 0 < η 0) {ε : Fin 4 → ℝ}
    (h01 : ε 0 ≠ ε 1) (h02 : ε 0 + ε 2 ≠ 0) (h12 : ε 1 + ε 2 ≠ 0) (h03 : ε 0 + ε 3 ≠ 0)
    (h13 : ε 1 + ε 3 ≠ 0) : mesonicEquivVolume conifoldCharge η ε =
      (∑ i : Fin 4, ε i) / ((ε 0 + ε 2) * (ε 1 + ε 2) * (ε 0 + ε 3) * (ε 1 + ε 3)) := by
  rw [mesonicEquivVolume_def, equivariantVolume_conifold hη, Fin.sum_univ_four]
  simp only [Pi.zero_apply, neg_zero, zero_mul, Real.exp_zero, add_comm (ε 2), add_comm (ε 3)]
  field_simp [sub_ne_zero.mpr h01.symm, h02, h12, h03, h13]; ring

/-- Positive-chamber mesonic generating function of the resolved conifold (`main.tex`:1300). -/
theorem genFun_conifold_of_isMesonicTwist {η : Fin 1 → ℝ} (hη : 0 < η 0) {lamMes ε : Fin 4 → ℝ}
    (hlam : IsMesonicTwist conifoldCharge lamMes) (h01 : ε 0 ≠ ε 1) (h02 : ε 0 + ε 2 ≠ 0)
    (h12 : ε 1 + ε 2 ≠ 0) (h03 : ε 0 + ε 3 ≠ 0) (h13 : ε 1 + ε 3 ≠ 0) :
    equivariantIntersectionGenFun conifoldCharge η lamMes ε = Real.exp (∑ i : Fin 4, ε i * lamMes i)
      * (∑ i : Fin 4, ε i) / ((ε 0 + ε 2) * (ε 1 + ε 2) * (ε 0 + ε 3) * (ε 1 + ε 3)) := by
  rw [genFun_of_isMesonicTwist η hlam ε, mesonicEquivVolume_conifold hη h01 h02 h12 h03 h13,
    mul_div_assoc]

/-- Positive-chamber rational constraint. -/
theorem isMesonicEquivConstraint_conifold_iff_rational {η : Fin 1 → ℝ} (hη : 0 < η 0)
    {lamMes ε : Fin 4 → ℝ} (hlam : IsMesonicTwist conifoldCharge lamMes) (h01 : ε 0 ≠ ε 1)
    (hsum : ∑ i : Fin 4, ε i ≠ 0) (h02 : ε 0 + ε 2 ≠ 0) (h12 : ε 1 + ε 2 ≠ 0)
    (h03 : ε 0 + ε 3 ≠ 0) (h13 : ε 1 + ε 3 ≠ 0) :
    IsMesonicEquivConstraint conifoldCharge η lamMes ε ↔
      ε 0 = (ε 0 + ε 2) * (ε 0 + ε 3) / ∑ i, ε i ∧ ε 1 = (ε 1 + ε 2) * (ε 1 + ε 3) / ∑ i, ε i ∧
      ε 2 = (ε 0 + ε 2) * (ε 1 + ε 2) / ∑ i, ε i ∧ ε 3 = (ε 0 + ε 3) * (ε 1 + ε 3) / ∑ i, ε i := by
  have hvol_eq := mesonicEquivVolume_conifold hη h01 h02 h12 h03 h13
  have hne : equivariantIntersectionGenFun conifoldCharge η lamMes ε ≠ 0 :=
    (genFun_of_isMesonicTwist η hlam ε).symm ▸ hvol_eq.symm ▸ mul_ne_zero (Real.exp_pos _).ne'
      (div_ne_zero hsum (mul_ne_zero (mul_ne_zero (mul_ne_zero h02 h12) h03) h13))
  have hratio (i : Fin 4) : jkResidue conifoldCharge η
      (fun φ ↦ equivChernRoot conifoldCharge ε φ i) ε / mesonicEquivVolume conifoldCharge η ε =
      ![(ε 0 + ε 2) * (ε 0 + ε 3), (ε 1 + ε 2) * (ε 1 + ε 3),
        (ε 0 + ε 2) * (ε 1 + ε 2), (ε 0 + ε 3) * (ε 1 + ε 3)] i / ∑ k : Fin 4, ε k := by
    rw [hvol_eq, jkResidue_conifold hη]; have h10 := sub_ne_zero.mpr h01.symm
    simp only [equivChernRoot_def, Fin.sum_univ_one, add_comm (ε 2), add_comm (ε 3)]
    fin_cases i <;> (dsimp [conifoldCharge]; field_simp [hsum, h10, h02, h12, h03, h13]; ring)
  rw [isMesonicEquivConstraint_iff_jkResidue η hlam hne]; simp_rw [hratio]
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]; rfl

/-- Positive-chamber constraint $\epsilon_1 \epsilon_2 = \epsilon_3 \epsilon_4$. -/
theorem isMesonicEquivConstraint_conifold_iff_mul_eq {η : Fin 1 → ℝ} (hη : 0 < η 0)
    {lamMes ε : Fin 4 → ℝ} (hlam : IsMesonicTwist conifoldCharge lamMes) (h01 : ε 0 ≠ ε 1)
    (hsum : ∑ i : Fin 4, ε i ≠ 0) (h02 : ε 0 + ε 2 ≠ 0) (h12 : ε 1 + ε 2 ≠ 0)
    (h03 : ε 0 + ε 3 ≠ 0) (h13 : ε 1 + ε 3 ≠ 0) :
    IsMesonicEquivConstraint conifoldCharge η lamMes ε ↔ ε 0 * ε 1 = ε 2 * ε 3 := by
  rw [isMesonicEquivConstraint_conifold_iff_rational hη hlam h01 hsum h02 h12 h03 h13]
  have hsum4 : ∑ i : Fin 4, ε i = ε 0 + ε 1 + ε 2 + ε 3 := Fin.sum_univ_four ε
  simp_rw [hsum4, eq_div_iff (hsum4 ▸ hsum)]; exact ⟨fun ⟨h0, _, _, _⟩ ↦ by linarith,
    fun _ ↦ ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Toric fan cokernel matrix of the resolved conifold (`main.tex` lines 1326–1332). -/
def conifoldFanMatrix : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of ![![1, 1, 0], ![1, 0, 1], ![1, 1, 1], ![1, 0, 0]]
@[simp, grind =] theorem conifoldFanMatrix_apply (i : Fin 4) (α : Fin 3) :
    conifoldFanMatrix i α = ![![1, 1, 0], ![1, 0, 1], ![1, 1, 1], ![1, 0, 0]] i α := rfl
/-- `conifoldFanMatrix` lies in the kernel of `conifoldCharge` (`main.tex` line 1325). -/
theorem isFanCokernel_conifoldFanMatrix : IsFanCokernel conifoldCharge conifoldFanMatrix := by
  intro a α; rcases Fin.eq_zero a with rfl; fin_cases α <;> simp [Fin.sum_univ_four]
/-- Reduced equivariant parameters of the resolved conifold (`main.tex` lines 1345–1349). -/
theorem effectiveEquivParam_conifoldFanMatrix (ε : Fin 4 → ℝ) :
    effectiveEquivParam conifoldFanMatrix ε = ![ε 0 + ε 1 + ε 2 + ε 3, ε 0 + ε 2, ε 1 + ε 2] := by
  ext α; fin_cases α <;> simp [effectiveEquivParam_apply, Fin.sum_univ_four]
/-- Mesonic redundant Kähler parameters of the resolved conifold (`main.tex`:1337–1343). -/
theorem mesonicLambda_conifoldFanMatrix (μ : Fin 3 → ℝ) :
    mesonicLambda conifoldFanMatrix μ = ![μ 0 + μ 1, μ 0 + μ 2, μ 0 + μ 1 + μ 2, μ 0] := by
  ext i; fin_cases i <;> simp [mesonicLambda_apply, Fin.sum_univ_three]

/-- Positive-chamber reduced generating function. -/
theorem genFun_conifold_mesonicLambda {η : Fin 1 → ℝ} (hη : 0 < η 0) (μ : Fin 3 → ℝ)
    {ε : Fin 4 → ℝ} (h01 : ε 0 ≠ ε 1) (hν1 : effectiveEquivParam conifoldFanMatrix ε 1 ≠ 0)
    (hν2 : effectiveEquivParam conifoldFanMatrix ε 2 ≠ 0)
    (hν01 : effectiveEquivParam conifoldFanMatrix ε 0 -
      effectiveEquivParam conifoldFanMatrix ε 1 ≠ 0)
    (hν02 : effectiveEquivParam conifoldFanMatrix ε 0 -
      effectiveEquivParam conifoldFanMatrix ε 2 ≠ 0) :
    let ν := effectiveEquivParam conifoldFanMatrix ε
    equivariantIntersectionGenFun conifoldCharge η (mesonicLambda conifoldFanMatrix μ) ε =
      Real.exp (∑ α : Fin 3, ν α * μ α) * ν 0 / (ν 1 * ν 2 * (ν 0 - ν 1) * (ν 0 - ν 2)) := by
  dsimp only; rw [effectiveEquivParam_conifoldFanMatrix] at hν1 hν2 hν01 hν02
  dsimp at hν1 hν2 hν01 hν02; rw [genFun_conifold_of_isMesonicTwist hη (isMesonicTwist_mesonicLambda
      isFanCokernel_conifoldFanMatrix μ) h01 hν1 hν2 (fun h ↦ hν02 (by linarith))
      (fun h ↦ hν01 (by linarith)), sum_eps_mul_mesonicLambda,
    effectiveEquivParam_conifoldFanMatrix, Fin.sum_univ_four]; dsimp; congr 1; ring

/-- Explicit mesonic section $\epsilon(\nu)$ on the resolved conifold (`main.tex`:1360–1363). -/
def conifoldMesonicEpsFromNu (ν : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![ν 1 * (ν 0 - ν 2) / ν 0, ν 2 * (ν 0 - ν 1) / ν 0, ν 1 * ν 2 / ν 0,
    (ν 0 - ν 1) * (ν 0 - ν 2) / ν 0]
theorem conifoldMesonicEpsFromNu_def (ν : Fin 3 → ℝ) : conifoldMesonicEpsFromNu ν =
    ![ν 1 * (ν 0 - ν 2) / ν 0, ν 2 * (ν 0 - ν 1) / ν 0, ν 1 * ν 2 / ν 0,
      (ν 0 - ν 1) * (ν 0 - ν 2) / ν 0] := rfl
/-- Right-inverse and $\epsilon_1 \epsilon_2 = \epsilon_3 \epsilon_4$ for `conifoldMesonicEpsFromNu`
when $\nu_1 \ne 0$ (`main.tex` lines 1359–1365). -/
theorem effectiveEquivParam_conifoldMesonicEpsFromNu {ν : Fin 3 → ℝ} (hν0 : ν 0 ≠ 0) :
    effectiveEquivParam conifoldFanMatrix (conifoldMesonicEpsFromNu ν) = ν ∧
      conifoldMesonicEpsFromNu ν 0 * conifoldMesonicEpsFromNu ν 1 =
        conifoldMesonicEpsFromNu ν 2 * conifoldMesonicEpsFromNu ν 3 :=
  ⟨by rw [effectiveEquivParam_conifoldFanMatrix]; ext α
      fin_cases α <;> (dsimp [conifoldMesonicEpsFromNu]; field_simp [hν0]; ring),
   by dsimp [conifoldMesonicEpsFromNu]; ring⟩

/-! ### 3. Cone over $M^{1,1,1}$ (Section 4.3) -/

/-- Charge matrix $Q = (3, 3, -2, -2, -2)$ of the cone over $M^{1,1,1}$ (`main.tex` line 1371). -/
def m111Charge : Matrix (Fin 1) (Fin 5) ℝ := Matrix.of ![![3, 3, -2, -2, -2]]
@[simp, grind =] theorem m111Charge_apply (a : Fin 1) (i : Fin 5) :
    m111Charge a i = (![3, 3, -2, -2, -2] : Fin 5 → ℝ) i := Fin.eq_zero a ▸ rfl
/-- Calabi–Yau charge condition for `m111Charge` (`main.tex` line 1371). -/
theorem isCalabiYauCharge_m111Charge : IsCalabiYauCharge m111Charge :=
  fun a ↦ Fin.eq_zero a ▸ by simp [Fin.sum_univ_five]; norm_num
private lemma jkResidue_m111 {η : Fin 1 → ℝ} (hη : 0 < η 0) (f : (Fin 1 → ℝ) → ℝ)
    (ε : Fin 5 → ℝ) : jkResidue m111Charge η f ε = (3 * (ε 1 - ε 0))⁻¹ *
      (f (fun _ ↦ -ε 0 / 3) / ((ε 2 + (2 / 3 : ℝ) * ε 0) * (ε 3 + (2 / 3 : ℝ) * ε 0) *
        (ε 4 + (2 / 3 : ℝ) * ε 0)) - f (fun _ ↦ -ε 1 / 3) / ((ε 2 + (2 / 3 : ℝ) * ε 1) *
          (ε 3 + (2 / 3 : ℝ) * ε 1) * (ε 4 + (2 / 3 : ℝ) * ε 1))) := by
  have hp : jkPoles m111Charge η = {{0}, {1}} := by
    ext I; rw [mem_jkPoles_rank_one_pos m111Charge hη]; simp only [mem_insert, mem_singleton]
    exact ⟨fun ⟨i, hi, hI⟩ ↦ by fin_cases i <;> norm_num [m111Charge] at hi <;> simp [hI],
      fun hI ↦ by rcases hI with rfl | rfl <;> [exact ⟨0, by simp, rfl⟩; exact ⟨1, by simp, rfl⟩]⟩
  rw [jkResidue_def, hp, sum_pair (by decide : ({0} : Finset (Fin 5)) ≠ {1}),
    poleResidueTerm_rank_one m111Charge 0 (by simp) f ε, poleResidueTerm_rank_one m111Charge 1
      (by simp) f ε, show (univ : Finset (Fin 5)).erase 0 = {1, 2, 3, 4} by decide,
    show (univ : Finset (Fin 5)).erase 1 = {0, 2, 3, 4} by decide]
  simp only [m111Charge_apply, Matrix.cons_val_zero, Matrix.cons_val_one, abs_of_pos
    (by norm_num : (0 : ℝ) < 3), mem_insert, mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, prod_insert, prod_singleton]; dsimp
  rw [show ε 0 - ε 1 * 3 / 3 = -(ε 1 - ε 0) by ring, show ε 1 - ε 0 * 3 / 3 = ε 1 - ε 0 by ring]
  simp_rw [show ∀ x y : ℝ, y - x * -2 / 3 = y + (2 / 3 : ℝ) * x from fun _ _ ↦ by ring]
  simp only [div_eq_mul_inv, mul_neg, neg_mul, inv_neg, mul_inv]; ring

/-- Positive-chamber equivariant volume of the cone over $M^{1,1,1}$ (`main.tex`:1378–1381). -/
theorem equivariantVolume_m111 {η : Fin 1 → ℝ} (hη : 0 < η 0) (t : Fin 1 → ℝ) (ε : Fin 5 → ℝ) :
    equivariantVolume m111Charge η t ε = (3 * (ε 1 - ε 0))⁻¹ *
      (Real.exp (-t 0 * ε 0 / 3) / ((ε 2 + (2 / 3 : ℝ) * ε 0) * (ε 3 + (2 / 3 : ℝ) * ε 0) *
        (ε 4 + (2 / 3 : ℝ) * ε 0)) - Real.exp (-t 0 * ε 1 / 3) / ((ε 2 + (2 / 3 : ℝ) * ε 1) *
          (ε 3 + (2 / 3 : ℝ) * ε 1) * (ε 4 + (2 / 3 : ℝ) * ε 1))) := by
  rw [equivariantVolume_def, jkResidue_m111 hη]; simp only [Fin.sum_univ_one]; ring_nf

/-- Positive-chamber generating function of the cone over $M^{1,1,1}$ (`main.tex`:1386–1392). -/
theorem equivariantIntersectionGenFun_m111 {η : Fin 1 → ℝ} (hη : 0 < η 0) (lam ε : Fin 5 → ℝ) :
    equivariantIntersectionGenFun m111Charge η lam ε = (3 * (ε 1 - ε 0))⁻¹ *
      (Real.exp (lam 1 * (ε 1 - ε 0) + lam 2 * (ε 2 + (2 / 3 : ℝ) * ε 0) +
            lam 3 * (ε 3 + (2 / 3 : ℝ) * ε 0) + lam 4 * (ε 4 + (2 / 3 : ℝ) * ε 0)) /
          ((ε 2 + (2 / 3 : ℝ) * ε 0) * (ε 3 + (2 / 3 : ℝ) * ε 0) * (ε 4 + (2 / 3 : ℝ) * ε 0)) -
        Real.exp (lam 0 * (ε 0 - ε 1) + lam 2 * (ε 2 + (2 / 3 : ℝ) * ε 1) +
            lam 3 * (ε 3 + (2 / 3 : ℝ) * ε 1) + lam 4 * (ε 4 + (2 / 3 : ℝ) * ε 1)) /
          ((ε 2 + (2 / 3 : ℝ) * ε 1) * (ε 3 + (2 / 3 : ℝ) * ε 1) * (ε 4 + (2 / 3 : ℝ) * ε 1))) := by
  rw [equivariantIntersectionGenFun_def, jkResidue_m111 hη]
  congr 2 <;> (congr 2; simp [Fin.sum_univ_five, equivChernRoot_def]; ring)
/-- Mesonic twist condition for the cone over $M^{1,1,1}$ (`main.tex` line 1394). -/
theorem isMesonicTwist_m111Charge_iff (lam : Fin 5 → ℝ) :
    IsMesonicTwist m111Charge lam ↔ lam 0 + lam 1 = (2 / 3 : ℝ) * (lam 2 + lam 3 + lam 4) := by
  rw [isMesonicTwist_iff, Fin.forall_fin_one, Fin.sum_univ_five]; dsimp [m111Charge]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Generating function of the cone over $M^{1,1,1}$ at a mesonic twist (`main.tex`:1396). -/
theorem genFun_m111_of_isMesonicTwist (η : Fin 1 → ℝ) {lamMes : Fin 5 → ℝ}
    (hlam : IsMesonicTwist m111Charge lamMes) (ε : Fin 5 → ℝ) :
    equivariantIntersectionGenFun m111Charge η lamMes ε =
      Real.exp (∑ i : Fin 5, lamMes i * ε i) * equivariantVolume m111Charge η 0 ε := by
  rw [genFun_of_isMesonicTwist η hlam ε, mesonicEquivVolume_def]
  congr 2; exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Toric fan cokernel matrix of the cone over $M^{1,1,1}$ (`main.tex` lines 1400–1407). -/
def m111FanMatrix : Matrix (Fin 5) (Fin 4) ℝ :=
  Matrix.of ![![1, 2, 0, 2], ![1, 0, 2, 0], ![1, 3, 3, 0], ![1, 0, 0, 3], ![1, 0, 0, 0]]
@[simp, grind =] theorem m111FanMatrix_apply (i : Fin 5) (α : Fin 4) : m111FanMatrix i α =
    ![![1, 2, 0, 2], ![1, 0, 2, 0], ![1, 3, 3, 0], ![1, 0, 0, 3], ![1, 0, 0, 0]] i α := rfl
/-- `m111FanMatrix` lies in the kernel of `m111Charge` (`main.tex` line 1400). -/
theorem isFanCokernel_m111FanMatrix : IsFanCokernel m111Charge m111FanMatrix := by
  intro a α; rcases Fin.eq_zero a with rfl; fin_cases α <;> simp [Fin.sum_univ_five] <;> norm_num
/-- Reduced equivariant parameters of the cone over $M^{1,1,1}$ (`main.tex` line 1409). -/
theorem effectiveEquivParam_m111FanMatrix (ε : Fin 5 → ℝ) : effectiveEquivParam m111FanMatrix ε =
    ![ε 0 + ε 1 + ε 2 + ε 3 + ε 4, 2 * ε 0 + 3 * ε 2, 2 * ε 1 + 3 * ε 2, 2 * ε 0 + 3 * ε 3] := by
  ext α; fin_cases α <;> simp [effectiveEquivParam_apply, Fin.sum_univ_five]

/-- Positive-chamber reduced generating function of $M^{1,1,1}$ (`main.tex`:1411–1415). -/
theorem genFun_m111_mesonicLambda {η : Fin 1 → ℝ} (hη : 0 < η 0) (μ : Fin 4 → ℝ) (ε : Fin 5 → ℝ) :
    let ν := effectiveEquivParam m111FanMatrix ε
    equivariantIntersectionGenFun m111Charge η (mesonicLambda m111FanMatrix μ) ε =
      (36 * Real.exp (∑ α : Fin 4, ν α * μ α) / (ν 2 - ν 1)) *
        ((ν 1 * ν 3 * (6 * ν 0 + ν 1 - 3 * ν 2 - 2 * ν 3))⁻¹ +
          (ν 2 * (ν 1 - ν 2 - ν 3) * (6 * ν 0 - ν 1 - ν 2 - 2 * ν 3))⁻¹) := by
  dsimp only; rw [genFun_of_isMesonicTwist η (isMesonicTwist_mesonicLambda
      isFanCokernel_m111FanMatrix μ) ε, sum_eps_mul_mesonicLambda, mesonicEquivVolume_def,
    equivariantVolume_m111 hη, effectiveEquivParam_m111FanMatrix]
  simp only [Pi.zero_apply, neg_zero, zero_mul, zero_div, Real.exp_zero]; dsimp
  rw [show 3 * (ε 1 - ε 0) = (3 / 2 : ℝ) * ((2 * ε 1 + 3 * ε 2) - (2 * ε 0 + 3 * ε 2)) by ring,
    show (ε 2 + (2 / 3 : ℝ) * ε 0) * (ε 3 + (2 / 3 : ℝ) * ε 0) * (ε 4 + (2 / 3 : ℝ) * ε 0) =
      (1 / 54 : ℝ) * ((2 * ε 0 + 3 * ε 2) * (2 * ε 0 + 3 * ε 3) * (6 * (ε 0 + ε 1 + ε 2 + ε 3 +
        ε 4) + (2 * ε 0 + 3 * ε 2) - 3 * (2 * ε 1 + 3 * ε 2) - 2 * (2 * ε 0 + 3 * ε 3))) by ring,
    show (ε 2 + (2 / 3 : ℝ) * ε 1) * (ε 3 + (2 / 3 : ℝ) * ε 1) * (ε 4 + (2 / 3 : ℝ) * ε 1) =
      (-1 / 54 : ℝ) * ((2 * ε 1 + 3 * ε 2) * ((2 * ε 0 + 3 * ε 2) - (2 * ε 1 + 3 * ε 2) -
        (2 * ε 0 + 3 * ε 3)) * (6 * (ε 0 + ε 1 + ε 2 + ε 3 + ε 4) - (2 * ε 0 + 3 * ε 2) -
        (2 * ε 1 + 3 * ε 2) - 2 * (2 * ε 0 + 3 * ε 3))) by ring]
  simp only [div_eq_mul_inv, mul_inv, neg_mul, inv_neg]; norm_num; ring

end Papers.arxiv_2502_20444
