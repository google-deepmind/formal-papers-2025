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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2502_20444.ConstantMaps

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Basic Toric Examples: Complex Space, Discrete Quotients, Spindle, and Projective Space

Formalizes Section 3 of Luca Cassia and Kiril Hristov, *Constant maps in equivariant topological
strings and geometric modeling of fluxes* (`arXiv:2502.20444v4`): $\mathbb{C}^n$ and finite
quotients $\mathbb{C}^n / \Gamma$ (Section 3.1), the spindle $\mathbb{WP}^1_{a,b}$ (Section 3.2),
and weighted/standard projective space $\mathbb{P}^k$ (Section 3.3).

## Main declarations

- `Papers.arxiv_2502_20444.polarGaussianVolume`,
  `Papers.arxiv_2502_20444.polarGaussianVolume_eq_equivariantVolume`,
  `Papers.arxiv_2502_20444.equivariantVolume_complexSpace`,
  `Papers.arxiv_2502_20444.equivariantIntersectionGenFun_complexSpace`
- `Papers.arxiv_2502_20444.equivConstMapZero_complexSpace`,
  `Papers.arxiv_2502_20444.equivConstMapOne_complexSpace`,
  `Papers.arxiv_2502_20444.equivConstMapHigher_complexSpace`,
  `Papers.arxiv_2502_20444.cyclicDiagAction_eq_self_iff`,
  `Papers.arxiv_2502_20444.orbifoldComplexSpaceGenFun_zmod`
- `Papers.arxiv_2502_20444.equivariantVolume_spindle`,
  `Papers.arxiv_2502_20444.tendsto_equivariantVolume_spindle`,
  `Papers.arxiv_2502_20444.tendsto_equivariantVolume_spindle_firstOrder`,
  `Papers.arxiv_2502_20444.spindleReducedGenFun_eq_genFun`,
  `Papers.arxiv_2502_20444.equivConstMapZero_spindle`,
  `Papers.arxiv_2502_20444.mesonicEquivVolume_spindle`
- `Papers.arxiv_2502_20444.equivariantVolume_weightedProj`,
  `Papers.arxiv_2502_20444.equivariantIntersectionGenFun_weightedProj`,
  `Papers.arxiv_2502_20444.equivariantVolume_projSpace`,
  `Papers.arxiv_2502_20444.tendsto_equivariantVolume_projSpace`,
  `Papers.arxiv_2502_20444.tendsto_equivariantVolume_projSpace_firstOrder`,
  `Papers.arxiv_2502_20444.projSpaceReducedGenFun_eq_genFun`,
  `Papers.arxiv_2502_20444.equivConstMapZero_projSpace`,
  `Papers.arxiv_2502_20444.equivConstMapOne_projSpace`,
  `Papers.arxiv_2502_20444.equivConstMapHigher_projSpace`

## Source correspondence

- `main.tex` (`arXiv:2502.20444v4`, Section 3, lines 932–1171):
  `\label{eq:Cequivol}`,
  `\label{eq:WPk}`.

## Formalization Notes

- In `main.tex` (`arXiv:2502.20444v4`, Section 3.3, line 1123), the
  first-order expansion of $\mathrm{vol}_{\mathbb{P}^k}(t, \epsilon)$ prints $\sum_{i=1}^{k+1}
  \epsilon_k$ rather than $\sum_{i=1}^{k+1} \epsilon_i$; see
  `tendsto_equivariantVolume_projSpace_firstOrder` and
  `projSpace_firstOrder_literal_index_typo_counterexample`.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2502_20444

open AlgebraicTopology Finset Filter Matrix MeasureTheory Polynomial

/-! ### 1. Complex Space $\mathbb{C}^n$ and Discrete Quotients $\mathbb{C}^n / \Gamma$ -/

/-- Polar/Gaussian integral for the equivariant volume of $\mathbb{C}^n$ (`main.tex` line 963). -/
def polarGaussianVolume {n : ℕ} (ε : Fin n → ℝ) : ℝ :=
  (Real.pi ^ n)⁻¹ * ∏ i : Fin n, ((∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ)) *
    ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-ε i * r ^ 2))
theorem polarGaussianVolume_def {n : ℕ} (ε : Fin n → ℝ) : polarGaussianVolume ε =
    (Real.pi ^ n)⁻¹ * ∏ i : Fin n, ((∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ)) *
      ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-ε i * r ^ 2)) := rfl

private lemma integral_Ioi_mul_exp_neg_sq {c : ℝ} (hc : 0 < c) :
    (∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-c * r ^ 2)) = (2 * c)⁻¹ := by
  let g : ℝ → ℝ := fun r ↦ -(2 * c)⁻¹ * Real.exp (-c * r ^ 2)
  have hd : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt g (r * Real.exp (-c * r ^ 2)) r := fun r _ ↦
    (((hasDerivAt_pow 2 r).const_mul (-c)).exp.const_mul (-(2 * c)⁻¹)).congr_deriv
      (by have hne := hc.ne'; field_simp [hne]; ring)
  have ht : Tendsto g atTop (nhds 0) := by
    simpa [g] using (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
      (neg_lt_zero.mpr hc) (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))).const_mul (-(2 * c)⁻¹)
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun r hr ↦ mul_nonneg hr.out.le
    (Real.exp_nonneg _)) ht]; simp [g]

/-- Polar/Gaussian evaluation on $\mathbb{C}^n$ for $\epsilon_i > 0$ (`main.tex` line 965). -/
theorem polarGaussianVolume_eq_inv_prod {n : ℕ} {ε : Fin n → ℝ} (hε : ∀ i : Fin n, 0 < ε i) :
    polarGaussianVolume ε = (∏ i : Fin n, ε i)⁻¹ := by
  have hfac (i : Fin n) : (∫ _ in (0 : ℝ)..(2 * Real.pi), (1 : ℝ)) *
      (∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-ε i * r ^ 2)) = Real.pi * (ε i)⁻¹ := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      integral_Ioi_mul_exp_neg_sq (hε i)]; have hne := (hε i).ne'; field_simp [hne]
  rw [polarGaussianVolume_def]; simp_rw [hfac, prod_mul_distrib, prod_const, card_univ,
    Fintype.card_fin, ← prod_inv_distrib, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero n Real.pi_ne_zero), one_mul]

/-- Jeffrey–Kirwan equivariant volume of $\mathbb{C}^n$. -/
theorem equivariantVolume_complexSpace {n : ℕ} (ε : Fin n → ℝ) :
    equivariantVolume (complexSpaceCharge n) ![] ![] ε = (∏ i : Fin n, ε i)⁻¹ := by
  rw [equivariantVolume_def, jkResidue_rank_zero]; simp

/-- Polar/Gaussian integral equals `equivariantVolume` on $\mathbb{C}^n$ (`main.tex` line 968). -/
theorem polarGaussianVolume_eq_equivariantVolume {n : ℕ} {ε : Fin n → ℝ} (hε : ∀ i, 0 < ε i) :
    polarGaussianVolume ε = equivariantVolume (complexSpaceCharge n) ![] ![] ε := by
  rw [polarGaussianVolume_eq_inv_prod hε, equivariantVolume_complexSpace]

/-- Equivariant intersection generating function of $\mathbb{C}^n$. -/
theorem equivariantIntersectionGenFun_complexSpace {n : ℕ} (lam ε : Fin n → ℝ) :
    equivariantIntersectionGenFun (complexSpaceCharge n) ![] lam ε =
      Real.exp (∑ i : Fin n, ε i * lam i) / ∏ i : Fin n, ε i := by
  rw [equivariantIntersectionGenFun_def, jkResidue_rank_zero]; simp [equivChernRoot_def]

/-- The empty charge matrix of $\mathbb{C}^n$ is Calabi–Yau (`main.tex` line 938). -/
theorem isCalabiYauCharge_complexSpaceCharge (n : ℕ) :
    IsCalabiYauCharge (complexSpaceCharge n) := fun a ↦ Fin.elim0 a

/-- The $n \times n$ identity matrix is a fan cokernel for $\mathbb{C}^n$ (`main.tex` line 985). -/
theorem isFanCokernel_complexSpace_one (n : ℕ) :
    IsFanCokernel (complexSpaceCharge n) (1 : Matrix (Fin n) (Fin n) ℝ) := fun a _ ↦ Fin.elim0 a

/-- Every $\lambda$ on $\mathbb{C}^n$ satisfies `IsMesonicTwist` (`main.tex` line 985). -/
theorem isMesonicTwist_complexSpace {n : ℕ} (lam : Fin n → ℝ) :
    IsMesonicTwist (complexSpaceCharge n) lam := fun a ↦ Fin.elim0 a

/-- Mesonic equivariant volume of $\mathbb{C}^n$ (`main.tex` line 987). -/
theorem mesonicEquivVolume_complexSpace {n : ℕ} (ε : Fin n → ℝ) :
    mesonicEquivVolume (complexSpaceCharge n) ![] ε = (∏ i : Fin n, ε i)⁻¹ := by
  rw [mesonicEquivVolume_def, show (0 : Fin 0 → ℝ) = ![] from Subsingleton.elim _ _,
    equivariantVolume_complexSpace]

/-- `IsMesonicEquivConstraint` holds on $\mathbb{C}^n$ when $\epsilon_i \neq 0$ (`main.tex` 985). -/
theorem isMesonicEquivConstraint_complexSpace {n : ℕ} (lam : Fin n → ℝ) {ε : Fin n → ℝ}
    (hε : ∀ i : Fin n, ε i ≠ 0) : IsMesonicEquivConstraint (complexSpaceCharge n) ![] lam ε := by
  have hprod : (∏ j : Fin n, ε j) ≠ 0 := prod_ne_zero_iff.mpr fun j _ ↦ hε j
  have hne : equivariantIntersectionGenFun (complexSpaceCharge n) ![] lam ε ≠ 0 := by
    rw [equivariantIntersectionGenFun_complexSpace]; exact div_ne_zero (Real.exp_pos _).ne' hprod
  rw [isMesonicEquivConstraint_iff_jkResidue ![] (isMesonicTwist_complexSpace lam) hne]; intro i
  rw [jkResidue_rank_zero, equivChernRoot_zero_phi, mesonicEquivVolume_complexSpace,
    div_inv_eq_mul, div_mul_cancel₀ _ hprod]

/-- Genus-zero constant maps on $\mathbb{C}^n$. -/
theorem equivConstMapZero_complexSpace {n : ℕ} (lam ε : Fin n → ℝ) :
    equivConstMapZero (complexSpaceCharge n) ![] lam ε =
      (∑ i : Fin n, ε i * lam i) ^ 3 / (6 * ∏ i : Fin n, ε i) := by
  rw [equivConstMapZero_of_isMesonicTwist ![] (isMesonicTwist_complexSpace lam) ε,
    mesonicEquivVolume_complexSpace]; ring

/-- Genus-one constant maps on $\mathbb{C}^n$. -/
theorem equivConstMapOne_complexSpace {n : ℕ} (lam ε : Fin n → ℝ) :
    equivConstMapOne (complexSpaceCharge n) ![] lam ε =
      ((∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), ε i * ε j) * ∑ k : Fin n, ε k * lam k) /
        (24 * ∏ i : Fin n, ε i) := by
  rw [equivConstMapOne_eq_jkResidue_chernClass, jkResidue_rank_zero, show
    equivChernRoot (complexSpaceCharge n) ε 0 = ε from funext (equivChernRoot_zero_phi _ ε),
    chernClass_two_eq_sum_filter]; ring

/-- Higher-genus constant maps on $\mathbb{C}^n$. -/
theorem equivConstMapHigher_complexSpace {n g : ℕ} (hg : 2 ≤ g) (ε : Fin n → ℝ) :
    equivConstMapHigher (complexSpaceCharge n) ![] g ε =
      ((-1 : ℝ) ^ g / ((2 * g - 2).factorial : ℝ)) * (|(bernoulli (2 * g) : ℝ)| / (2 * (g : ℝ))) *
        (|(bernoulli (2 * g - 2) : ℝ)| / ((2 * g - 2 : ℕ) : ℝ)) *
        ((∑ i : Fin n, ∑ j ∈ univ.filter (i < ·), ∑ k ∈ univ.filter (j < ·),
          ε i * ε j * ε k) / (2 * ∏ i : Fin n, ε i)) := by
  have hsub : ((2 * g - 2 : ℕ) : ℝ) = 2 * (g : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [equivConstMapHigher_eq_jkResidue_chernClass, jkResidue_rank_zero, show
    equivChernRoot (complexSpaceCharge n) ε 0 = ε from funext (equivChernRoot_zero_phi _ ε),
    chernClass_three_eq_sum_filter, hodgeIntegralCube_def, ← hsub]; ring

/-- On $\mathbb{C}^1$, the genus-one constant-map contribution vanishes (`main.tex` line 1005). -/
theorem equivConstMapOne_complexSpace_one (lam ε : Fin 1 → ℝ) :
    equivConstMapOne (complexSpaceCharge 1) ![] lam ε = 0 := by
  rw [equivConstMapOne_complexSpace, show (∑ i : Fin 1, ∑ j ∈ univ.filter (i < ·), ε i * ε j) = 0
    from sum_eq_zero fun i _ ↦ sum_eq_zero fun j hj ↦
      absurd (mem_filter.mp hj).2 (by simp [Fin.eq_zero i, Fin.eq_zero j]), zero_mul, zero_div]

/-- On $\mathbb{C}^1$, all higher-genus constant maps vanish (`main.tex` line 1005). -/
theorem equivConstMapHigher_complexSpace_one (g : ℕ) (ε : Fin 1 → ℝ) :
    equivConstMapHigher (complexSpaceCharge 1) ![] g ε = 0 := by
  suffices ∀ i : Fin 1, ∀ j ∈ univ.filter (i < ·), False by
    rw [equivConstMapHigher_def]; simp +contextual [sum_eq_zero]
  intro i j hj; exact absurd (mem_filter.mp hj).2 (by simp [Fin.eq_zero i, Fin.eq_zero j])

/-- On $\mathbb{C}^2$, all higher-genus constant maps vanish (`main.tex` line 1005). -/
theorem equivConstMapHigher_complexSpace_two (g : ℕ) (ε : Fin 2 → ℝ) :
    equivConstMapHigher (complexSpaceCharge 2) ![] g ε = 0 := by
  suffices ∀ i : Fin 2, ∀ j ∈ univ.filter (i < ·), ∀ k ∈ univ.filter (j < ·), False by
    rw [equivConstMapHigher_def]; simp +contextual [sum_eq_zero]
  intro i j hj k hk; have := Fin.lt_def.mp (mem_filter.mp hj).2
  have := Fin.lt_def.mp (mem_filter.mp hk).2; omega

/-- Orbifold equivariant volume on $\mathbb{C}^n / \Gamma$ (`main.tex` line 1011). -/
def orbifoldComplexSpaceVolume (Γ : Type*) [Fintype Γ] {n : ℕ} (ε : Fin n → ℝ) : ℝ :=
  equivariantVolume (complexSpaceCharge n) ![] ![] ε / (Fintype.card Γ : ℝ)
theorem orbifoldComplexSpaceVolume_def (Γ : Type*) [Fintype Γ] {n : ℕ} (ε : Fin n → ℝ) :
    orbifoldComplexSpaceVolume Γ ε =
      equivariantVolume (complexSpaceCharge n) ![] ![] ε / (Fintype.card Γ : ℝ) := rfl

/-- Orbifold generating function on $\mathbb{C}^n / \Gamma$ (`main.tex` line 1013). -/
def orbifoldComplexSpaceGenFun (Γ : Type*) [Fintype Γ] {n : ℕ} (lam ε : Fin n → ℝ) : ℝ :=
  equivariantIntersectionGenFun (complexSpaceCharge n) ![] lam ε / (Fintype.card Γ : ℝ)
theorem orbifoldComplexSpaceGenFun_def (Γ : Type*) [Fintype Γ] {n : ℕ} (lam ε : Fin n → ℝ) :
    orbifoldComplexSpaceGenFun Γ lam ε =
      equivariantIntersectionGenFun (complexSpaceCharge n) ![] lam ε / (Fintype.card Γ : ℝ) := rfl

/-- Diagonal cyclic action of $g \in \mathbb{Z}_k$ on $\mathbb{C}^n$ (`main.tex` line 1018). -/
def cyclicDiagAction (k : ℕ) {n : ℕ} (m : Fin n → ℤ) (g : ZMod k) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun i ↦ Complex.exp (2 * Real.pi * Complex.I * (m i : ℂ) * (g.val : ℂ) / (k : ℂ)) * z i
theorem cyclicDiagAction_def (k : ℕ) {n : ℕ} (m : Fin n → ℤ) (g : ZMod k) (z : Fin n → ℂ) :
    cyclicDiagAction k m g z = fun i ↦
      Complex.exp (2 * Real.pi * Complex.I * (m i : ℂ) * (g.val : ℂ) / (k : ℂ)) * z i := rfl
@[simp, grind =] theorem cyclicDiagAction_apply (k : ℕ) {n : ℕ} (m : Fin n → ℤ) (g : ZMod k)
    (z : Fin n → ℂ) (i : Fin n) : cyclicDiagAction k m g z i =
      Complex.exp (2 * Real.pi * Complex.I * (m i : ℂ) * (g.val : ℂ) / (k : ℂ)) * z i := rfl

/-- Coordinatewise norm preservation of `cyclicDiagAction` (`main.tex` line 1007). -/
theorem norm_cyclicDiagAction_apply (k : ℕ) {n : ℕ} (m : Fin n → ℤ) (g : ZMod k)
    (z : Fin n → ℂ) (i : Fin n) : ‖cyclicDiagAction k m g z i‖ = ‖z i‖ := by
  rw [cyclicDiagAction_apply, norm_mul, show 2 * Real.pi * Complex.I * (m i : ℂ) * (g.val : ℂ) /
    (k : ℂ) = ((2 * Real.pi * (m i : ℝ) * (g.val : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Coprime weights $m_i$ isolate $z = 0$ as the unique fixed point (`main.tex` line 1018). -/
theorem cyclicDiagAction_eq_self_iff (k : ℕ) [NeZero k] {n : ℕ} {m : Fin n → ℤ}
    (hcop : ∀ i : Fin n, Nat.Coprime (m i).natAbs k) (g : ZMod k) (z : Fin n → ℂ) :
    cyclicDiagAction k m g z = z ↔ g = 0 ∨ z = 0 := by
  refine ⟨fun hfix ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> (ext i; simp)⟩
  rw [or_iff_not_imp_right]; intro hz; obtain ⟨i, hzi⟩ := Function.ne_iff.mp hz
  have hi := congrFun hfix i; rw [cyclicDiagAction_apply] at hi
  obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp (mul_right_cancel₀ hzi (hi.trans (one_mul _).symm))
  have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
  have hmul : ((m i * (g.val : ℤ) : ℤ) : ℂ) = ((q * (k : ℤ) : ℤ) : ℂ) := by
    apply mul_left_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero] :
      (2 * Real.pi * Complex.I : ℂ) ≠ 0)
    have hq' := congrArg (· * (k : ℂ)) hq; simp only [div_mul_cancel₀ _ hk0] at hq'
    push_cast; linear_combination hq'
  have habs := Int.natAbs_dvd_natAbs.mpr (⟨q, by linarith [Int.cast_injective hmul]⟩ :
    (k : ℤ) ∣ m i * (g.val : ℤ))
  rw [Int.natAbs_natCast, Int.natAbs_mul, Int.natAbs_natCast] at habs
  exact (ZMod.val_eq_zero g).mp
    (Nat.eq_zero_of_dvd_of_lt ((hcop i).symm.dvd_of_dvd_mul_left habs) (ZMod.val_lt g))

/-- Generating function on $\mathbb{C}^n / \mathbb{Z}_k$ (`main.tex` line 1024). -/
theorem orbifoldComplexSpaceGenFun_zmod (k : ℕ) [NeZero k] {n : ℕ} (lam ε : Fin n → ℝ) :
    orbifoldComplexSpaceGenFun (ZMod k) lam ε =
      Real.exp (∑ i : Fin n, ε i * lam i) / ((k : ℝ) * ∏ i : Fin n, ε i) := by
  rw [orbifoldComplexSpaceGenFun_def, equivariantIntersectionGenFun_complexSpace, ZMod.card,
    div_div, mul_comm (∏ i : Fin n, ε i)]

/-! ### 2. Spindle $\mathbb{WP}^1_{a,b}$ (Section 3.2) -/

private lemma tendsto_exp_mul_sub_sum_div_pow (u : ℝ) (n : ℕ) :
    Tendsto (fun s : ℝ ↦ (Real.exp (s * u) -
      ∑ m ∈ range (n + 1), (s * u) ^ m / (m.factorial : ℝ)) / s ^ n) (nhds 0) (nhds 0) := by
  rcases eq_or_ne u 0 with rfl | hu
  · refine tendsto_const_nhds.congr fun s ↦ ?_; rw [mul_zero, Real.exp_zero, sum_range_succ']; simp
  · have hlin : Tendsto (fun s : ℝ ↦ s * u) (nhds 0) (nhds 0) := by
      simpa using (tendsto_id (x := nhds (0 : ℝ))).mul_const u
    have hmul := ((Real.exp_sub_sum_range_succ_isLittleO_pow n).comp_tendsto
      hlin).tendsto_div_nhds_zero.mul_const (u ^ n)
    rw [zero_mul] at hmul; refine hmul.congr fun s ↦ ?_; dsimp only [Function.comp_def]
    rw [mul_pow, div_mul_eq_div_div, div_mul_cancel₀ _ (pow_ne_zero n hu)]

private lemma tendsto_spindle_rem (u₀ u₁ ν L : ℝ) (n : ℕ) :
    Tendsto (fun s : ℝ ↦ ν⁻¹ * ((Real.exp (s * u₀) -
      ∑ m ∈ range (n + 1), (s * u₀) ^ m / (m.factorial : ℝ)) / s ^ n -
      (Real.exp (s * u₁) - ∑ m ∈ range (n + 1), (s * u₁) ^ m / (m.factorial : ℝ)) / s ^ n) + L)
      (nhdsWithin 0 {0}ᶜ) (nhds L) := by
  simpa using ((((tendsto_exp_mul_sub_sum_div_pow u₀ n).sub
    (tendsto_exp_mul_sub_sum_div_pow u₁ n)).const_mul _).add_const L).mono_left nhdsWithin_le_nhds

/-- Positive-chamber JK poles of the spindle $\mathbb{WP}^1_{a,b}$ (`main.tex` line 1053). -/
theorem jkPoles_spindleCharge {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {η : Fin 1 → ℝ}
    (hη : 0 < η 0) : jkPoles (spindleCharge a b) η = {{0}, {1}} := by
  ext I; rw [mem_jkPoles_rank_one_pos (spindleCharge a b) hη, Fin.exists_fin_two]; simp [ha, hb]

private lemma jkResidue_spindle_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {η : Fin 1 → ℝ}
    (hη : 0 < η 0) (f : (Fin 1 → ℝ) → ℝ) (ε : Fin 2 → ℝ) :
    jkResidue (spindleCharge a b) η f ε = f (fun _ ↦ -ε 0 / a) / (a * ε 1 - b * ε 0) +
      f (fun _ ↦ -ε 1 / b) / (b * ε 0 - a * ε 1) := by
  have her0 : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have her1 : (univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [jkResidue_def, jkPoles_spindleCharge ha hb hη,
    sum_pair (by decide : ({0} : Finset (Fin 2)) ≠ {1}),
    poleResidueTerm_rank_one (spindleCharge a b) 0 (by simpa using ha.ne'),
    poleResidueTerm_rank_one (spindleCharge a b) 1 (by simpa using hb.ne')]
  simp only [spindleCharge_apply, Matrix.cons_val_zero, Matrix.cons_val_one, abs_of_pos ha,
    abs_of_pos hb, her0, her1, prod_singleton]
  exact congrArg₂ (· + ·) (congrArg₂ (· / ·) rfl (by field_simp [ha.ne']))
    (congrArg₂ (· / ·) rfl (by field_simp [hb.ne']))

/-- Equivariant volume of the spindle $\mathbb{WP}^1_{a,b}$. -/
theorem equivariantVolume_spindle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {η : Fin 1 → ℝ}
    (hη : 0 < η 0) (t : Fin 1 → ℝ) (ε : Fin 2 → ℝ) :
    equivariantVolume (spindleCharge a b) η t ε = Real.exp (-ε 0 * t 0 / a) / (a * ε 1 - b * ε 0) +
      Real.exp (-ε 1 * t 0 / b) / (b * ε 0 - a * ε 1) := by
  rw [equivariantVolume_def, jkResidue_spindle_eq ha hb hη]; simp [div_mul_eq_mul_div]

private lemma equivariantVolume_spindle_smul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {η : Fin 1 → ℝ}
    (hη : 0 < η 0) (t : Fin 1 → ℝ) (ε : Fin 2 → ℝ) (s : ℝ) :
    equivariantVolume (spindleCharge a b) η t (s • ε) =
      (Real.exp (s * (-ε 0 * t 0 / a)) - Real.exp (s * (-ε 1 * t 0 / b))) /
        (s * (a * ε 1 - b * ε 0)) := by
  rw [equivariantVolume_spindle ha hb hη]; simp only [Pi.smul_apply, smul_eq_mul]
  rw [show a * (s * ε 1) - b * (s * ε 0) = s * (a * ε 1 - b * ε 0) by ring,
    show b * (s * ε 0) - a * (s * ε 1) = -(s * (a * ε 1 - b * ε 0)) by ring, div_neg,
    show -(s * ε 0) * t 0 / a = s * (-ε 0 * t 0 / a) by ring,
    show -(s * ε 1) * t 0 / b = s * (-ε 1 * t 0 / b) by ring, ← sub_eq_add_neg, sub_div]

/-- Non-equivariant limit $t_0 / (a b)$ of the spindle volume. -/
theorem tendsto_equivariantVolume_spindle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {η : Fin 1 → ℝ}
    (hη : 0 < η 0) (t : Fin 1 → ℝ) {ε : Fin 2 → ℝ} (hε : a * ε 1 - b * ε 0 ≠ 0) :
    Tendsto (fun s : ℝ ↦ equivariantVolume (spindleCharge a b) η t (s • ε))
      (nhdsWithin 0 {0}ᶜ) (nhds (t 0 / (a * b))) := by
  refine (tendsto_spindle_rem (-ε 0 * t 0 / a) (-ε 1 * t 0 / b) (a * ε 1 - b * ε 0)
    (t 0 / (a * b)) 1).congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ ?_))
  have hs0 : s ≠ 0 := Set.mem_compl_singleton_iff.mp hs
  dsimp only; rw [equivariantVolume_spindle_smul ha hb hη]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one]
  set E₀ := Real.exp (s * (-ε 0 * t 0 / a)); set E₁ := Real.exp (s * (-ε 1 * t 0 / b))
  field_simp [ha.ne', hb.ne', hε, hs0]; ring

/-- First-order equivariant expansion of the spindle volume. -/
theorem tendsto_equivariantVolume_spindle_firstOrder {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {η : Fin 1 → ℝ} (hη : 0 < η 0) (t : Fin 1 → ℝ) {ε : Fin 2 → ℝ} (hε : a * ε 1 - b * ε 0 ≠ 0) :
    Tendsto (fun s : ℝ ↦ (equivariantVolume (spindleCharge a b) η t (s • ε) - t 0 / (a * b)) / s)
      (nhdsWithin 0 {0}ᶜ) (nhds (-((t 0) ^ 2 / (2 * a ^ 2 * b ^ 2)) * (b * ε 0 + a * ε 1))) := by
  refine (tendsto_spindle_rem (-ε 0 * t 0 / a) (-ε 1 * t 0 / b) (a * ε 1 - b * ε 0)
    (-((t 0) ^ 2 / (2 * a ^ 2 * b ^ 2)) * (b * ε 0 + a * ε 1)) 2).congr'
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ ?_))
  have hs0 : s ≠ 0 := Set.mem_compl_singleton_iff.mp hs
  dsimp only; rw [equivariantVolume_spindle_smul ha hb hη]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, div_one]
  set E₀ := Real.exp (s * (-ε 0 * t 0 / a)); set E₁ := Real.exp (s * (-ε 1 * t 0 / b))
  field_simp [ha.ne', hb.ne', hε, hs0]; ring

/-- Equivariant intersection generating function of the spindle. -/
theorem equivariantIntersectionGenFun_spindle {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {η : Fin 1 → ℝ} (hη : 0 < η 0) (lam ε : Fin 2 → ℝ) :
    equivariantIntersectionGenFun (spindleCharge a b) η lam ε =
      (Real.exp (lam 0 * ε 0 + lam 1 * ε 1) / (a * ε 1 - b * ε 0)) *
        (Real.exp (-(a * lam 0 + b * lam 1) * ε 0 / a) -
          Real.exp (-(a * lam 0 + b * lam 1) * ε 1 / b)) := by
  rw [← exp_dot_equivariantVolume_eq_genFun, equivariantVolume_spindle ha hb hη]
  simp only [Fin.sum_univ_two, spindleCharge_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show b * ε 0 - a * ε 1 = -(a * ε 1 - b * ε 0) by ring, div_neg,
    show -ε 0 * (a * lam 0 + b * lam 1) / a = -(a * lam 0 + b * lam 1) * ε 0 / a by ring,
    show -ε 1 * (a * lam 0 + b * lam 1) / b = -(a * lam 0 + b * lam 1) * ε 1 / b by ring,
    show ε 0 * lam 0 + ε 1 * lam 1 = lam 0 * ε 0 + lam 1 * ε 1 by ring]; ring

/-- Reduced parameter $\bar{\nu} = a \epsilon_- - b \epsilon_+$ on the spindle. -/
def spindleEquivParam (a b : ℝ) (ε : Fin 2 → ℝ) : ℝ := a * ε 1 - b * ε 0
theorem spindleEquivParam_def (a b : ℝ) (ε : Fin 2 → ℝ) :
    spindleEquivParam a b ε = a * ε 1 - b * ε 0 := rfl

/-- Toric fan cokernel matrix $v = (-b, a)^{\mathsf{T}}$ of the spindle (`main.tex` line 1085). -/
def spindleFanMatrix (a b : ℝ) : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![-b], ![a]]
theorem spindleFanMatrix_def (a b : ℝ) : spindleFanMatrix a b = Matrix.of ![![-b], ![a]] := rfl

/-- `spindleFanMatrix a b` lies in the kernel of `spindleCharge a b` (`main.tex` line 1083). -/
theorem isFanCokernel_spindleFanMatrix (a b : ℝ) :
    IsFanCokernel (spindleCharge a b) (spindleFanMatrix a b) := by
  intro c α; rcases Fin.eq_zero c with rfl; rcases Fin.eq_zero α with rfl
  simp [spindleFanMatrix_def, Fin.sum_univ_two]; ring

/-- `effectiveEquivParam (spindleFanMatrix a b)` equals `spindleEquivParam` (`main.tex` 1090). -/
theorem effectiveEquivParam_spindleFanMatrix (a b : ℝ) (ε : Fin 2 → ℝ) :
    effectiveEquivParam (spindleFanMatrix a b) ε 0 = spindleEquivParam a b ε := by
  rw [effectiveEquivParam_def, spindleEquivParam_def, spindleFanMatrix_def, Fin.sum_univ_two]
  simp; ring

/-- Reduced generating function $\tilde{\mathbb{V}}(\lambda, \bar{\nu})$ (`main.tex` line 1078). -/
def spindleReducedGenFun (a b : ℝ) (lam : Fin 2 → ℝ) (νbar : ℝ) : ℝ :=
  (Real.exp (νbar / a * lam 1) - Real.exp (-νbar / b * lam 0)) / νbar
theorem spindleReducedGenFun_def (a b : ℝ) (lam : Fin 2 → ℝ) (νbar : ℝ) :
    spindleReducedGenFun a b lam νbar =
      (Real.exp (νbar / a * lam 1) - Real.exp (-νbar / b * lam 0)) / νbar := rfl

/-- `spindleReducedGenFun` at `spindleEquivParam` recovers $\mathbb{V}$ (`main.tex` line 1080). -/
theorem spindleReducedGenFun_eq_genFun {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {η : Fin 1 → ℝ}
    (hη : 0 < η 0) (lam : Fin 2 → ℝ) {ε : Fin 2 → ℝ} (hν : spindleEquivParam a b ε ≠ 0) :
    spindleReducedGenFun a b lam (spindleEquivParam a b ε) =
      equivariantIntersectionGenFun (spindleCharge a b) η lam ε := by
  rw [spindleReducedGenFun_def, div_eq_iff hν, equivariantIntersectionGenFun_spindle ha hb hη,
    ← spindleEquivParam_def, mul_right_comm, div_mul_cancel₀ _ hν, mul_sub,
    ← Real.exp_add, ← Real.exp_add]
  refine congrArg₂ Sub.sub (congrArg Real.exp ?_) (congrArg Real.exp ?_) <;>
    rw [spindleEquivParam_def]
  · field_simp [ha.ne']; ring
  · field_simp [hb.ne']; ring

/-- Genus-zero constant-map contribution on the spindle. -/
theorem equivConstMapZero_spindle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {η : Fin 1 → ℝ}
    (hη : 0 < η 0) (lam : Fin 2 → ℝ) {ε : Fin 2 → ℝ} (hν : spindleEquivParam a b ε ≠ 0) :
    equivConstMapZero (spindleCharge a b) η lam ε =
      spindleEquivParam a b ε ^ 2 / (6 * a ^ 3 * b ^ 3) * ((a * lam 0) ^ 3 + (b * lam 1) ^ 3) := by
  rw [equivConstMapZero_eq_jkResidue, jkResidue_spindle_eq ha hb hη, ← spindleEquivParam_def,
    show b * ε 0 - a * ε 1 = -spindleEquivParam a b ε by rw [spindleEquivParam_def]; ring, div_neg]
  simp only [Fin.sum_univ_two, equivChernRoot_def, Fin.sum_univ_one, spindleCharge_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [ha.ne', hb.ne', hν]; rw [spindleEquivParam_def]; ring

/-- Genus-one constant-map contribution vanishes on the spindle (`main.tex` line 1099). -/
theorem equivConstMapOne_spindle (a b : ℝ) (η : Fin 1 → ℝ) (lam ε : Fin 2 → ℝ) :
    equivConstMapOne (spindleCharge a b) η lam ε = 0 := by
  rw [equivConstMapOne_eq_jkResidue_chernClass, jkResidue_def, sum_eq_zero fun I hI ↦ ?_, mul_zero]
  obtain ⟨hcard, hdet, _⟩ := mem_jkPoles_iff.mp hI; rw [poleResidueTerm_of_card_eq _ hcard]
  obtain ⟨i, rfl⟩ := card_eq_one.mp hcard
  have hroot := equivChernRoot_polePoint_eq_zero (spindleCharge a b) {i} (card_singleton i) hdet ε
    (mem_singleton_self i)
  have hchern : chernClass
      (equivChernRoot (spindleCharge a b) ε (polePoint (spindleCharge a b) {i} hcard ε)) 2 = 0 := by
    rw [chernClass_two_eq_sum_filter]; refine sum_eq_zero fun u _ ↦ sum_eq_zero fun v hv ↦ ?_
    have huv := (mem_filter.mp hv).2; fin_cases i <;> fin_cases u <;> fin_cases v <;> simp_all
  rw [hchern, zero_mul, zero_div]

/-- Higher-genus constant-map contributions vanish on the spindle (`main.tex` line 1099). -/
theorem equivConstMapHigher_spindle (a b : ℝ) (η : Fin 1 → ℝ) (g : ℕ) (ε : Fin 2 → ℝ) :
    equivConstMapHigher (spindleCharge a b) η g ε = 0 := by
  suffices ∀ i : Fin 2, ∀ j ∈ univ.filter (i < ·), ∀ k ∈ univ.filter (j < ·), False by
    rw [equivConstMapHigher_def]; simp +contextual [sum_eq_zero]
  intro i j hj k hk; have := Fin.lt_def.mp (mem_filter.mp hj).2
  have := Fin.lt_def.mp (mem_filter.mp hk).2; omega

/-- Mesonic volume and generating function vanish on the spindle (`main.tex` line 1103). -/
theorem mesonicEquivVolume_spindle {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {η : Fin 1 → ℝ}
    (hη : 0 < η 0) (ε : Fin 2 → ℝ) : mesonicEquivVolume (spindleCharge a b) η ε = 0 ∧
      ∀ lam : Fin 2 → ℝ, IsMesonicTwist (spindleCharge a b) lam →
        equivariantIntersectionGenFun (spindleCharge a b) η lam ε = 0 := by
  have hmes : mesonicEquivVolume (spindleCharge a b) η ε = 0 := by
    rw [mesonicEquivVolume_def, equivariantVolume_spindle ha hb hη]
    simp only [Pi.zero_apply, mul_zero, zero_div, Real.exp_zero]
    rw [show b * ε 0 - a * ε 1 = -(a * ε 1 - b * ε 0) by ring, div_neg, add_neg_cancel]
  exact ⟨hmes, fun lam hlam ↦ by rw [genFun_of_isMesonicTwist η hlam ε, hmes, mul_zero]⟩

/-! ### 3. Weighted and Standard Projective Space $\mathbb{P}^k$ (Section 3.3) -/

/-- Charge matrix $Q = (a_1, \dots, a_{k+1})$ of $\mathbb{WP}^k$. -/
def weightedProjCharge {k : ℕ} (a : Fin (k + 1) → ℝ) : Matrix (Fin 1) (Fin (k + 1)) ℝ :=
  Matrix.of fun _ i ↦ a i
theorem weightedProjCharge_def {k : ℕ} (a : Fin (k + 1) → ℝ) :
    weightedProjCharge a = Matrix.of fun _ i ↦ a i := rfl
@[simp, grind =] theorem weightedProjCharge_apply {k : ℕ} (a : Fin (k + 1) → ℝ) (c : Fin 1)
    (i : Fin (k + 1)) : weightedProjCharge a c i = a i := rfl

/-- Rank-1 charge matrix $Q = (1, \dots, 1)$ of $\mathbb{P}^k$ (`main.tex` line 1112). -/
def projSpaceCharge (k : ℕ) : Matrix (Fin 1) (Fin (k + 1)) ℝ := Matrix.of fun _ _ ↦ 1
theorem projSpaceCharge_def (k : ℕ) : projSpaceCharge k = Matrix.of fun _ _ ↦ 1 := rfl
@[simp, grind =] theorem projSpaceCharge_apply (k : ℕ) (c : Fin 1) (i : Fin (k + 1)) :
    projSpaceCharge k c i = 1 := rfl

/-- Specializing all weights of $\mathbb{WP}^k_{a_1, \dots, a_{k+1}}$ to $1$ recovers
$\mathbb{P}^k$ (`main.tex` line 1112). -/
@[simp, grind =] theorem weightedProjCharge_ones (k : ℕ) :
    weightedProjCharge (fun _ : Fin (k + 1) ↦ (1 : ℝ)) = projSpaceCharge k := rfl

/-- Specializing $\mathbb{WP}^k_{a_1, \dots, a_{k+1}}$ to $k = 1$ with weights $(a, b)$ recovers
the spindle $\mathbb{WP}^1_{a,b}$. -/
theorem weightedProjCharge_two (a b : ℝ) : weightedProjCharge ![a, b] = spindleCharge a b := by
  ext c i; fin_cases c; fin_cases i <;> rfl

/-- Equivariant symplectic volume of weighted projective space $\mathbb{WP}^k_{a_1, \dots, a_{k+1}}$
for positive weights $a_i > 0$ and positive chamber $\eta_0 > 0$. -/
theorem equivariantVolume_weightedProj {k : ℕ} {a : Fin (k + 1) → ℝ} (ha : ∀ i, 0 < a i)
    {η : Fin 1 → ℝ} (hη : 0 < η 0) (t : Fin 1 → ℝ) (ε : Fin (k + 1) → ℝ) :
    equivariantVolume (weightedProjCharge a) η t ε =
      ∑ i : Fin (k + 1), Real.exp (-ε i / a i * t 0) /
        (a i * ∏ j ∈ univ.erase i, (ε j - (a j / a i) * ε i)) := by
  have hpoles : jkPoles (weightedProjCharge a) η = univ.image singleton := by
    ext I; rw [mem_jkPoles_rank_one_pos (weightedProjCharge a) hη, mem_image]
    exact ⟨fun ⟨i, _, hI⟩ ↦ ⟨i, mem_univ i, hI.symm⟩,
      fun ⟨i, _, hI⟩ ↦ ⟨i, by simpa using ha i, hI.symm⟩⟩
  rw [equivariantVolume_def, jkResidue_def, hpoles,
    sum_image fun _ _ _ _ h ↦ singleton_injective h]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [poleResidueTerm_rank_one (weightedProjCharge a) i (by simpa using (ha i).ne')]
  simp only [weightedProjCharge_apply, Fin.sum_univ_one, abs_of_pos (ha i), div_eq_mul_inv]
  congr 1; congr 1; congr 1
  refine prod_congr rfl fun j _ ↦ ?_; ring

/-- Equivariant intersection generating function of weighted projective space
$\mathbb{WP}^k_{a_1, \dots, a_{k+1}}$ for $a_i > 0$ and $\eta_0 > 0$. -/
theorem equivariantIntersectionGenFun_weightedProj {k : ℕ} {a : Fin (k + 1) → ℝ}
    (ha : ∀ i, 0 < a i) {η : Fin 1 → ℝ} (hη : 0 < η 0) (lam ε : Fin (k + 1) → ℝ) :
    equivariantIntersectionGenFun (weightedProjCharge a) η lam ε =
      ∑ i : Fin (k + 1), (a i)⁻¹ *
        ∏ j ∈ univ.erase i,
          (Real.exp (lam j * (ε j - (a j / a i) * ε i)) / (ε j - (a j / a i) * ε i)) := by
  have hpoles : jkPoles (weightedProjCharge a) η = univ.image singleton := by
    ext I; rw [mem_jkPoles_rank_one_pos (weightedProjCharge a) hη, mem_image]
    exact ⟨fun ⟨i, _, hI⟩ ↦ ⟨i, mem_univ i, hI.symm⟩,
      fun ⟨i, _, hI⟩ ↦ ⟨i, by simpa using ha i, hI.symm⟩⟩
  rw [equivariantIntersectionGenFun_def, jkResidue_def, hpoles,
    sum_image fun _ _ _ _ h ↦ singleton_injective h]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [poleResidueTerm_rank_one (weightedProjCharge a) i (by simpa using (ha i).ne')]
  simp only [weightedProjCharge_apply, abs_of_pos (ha i)]
  have hroot (j : Fin (k + 1)) :
      equivChernRoot (weightedProjCharge a) ε (fun _ ↦ -ε i / a i) j =
        ε j - (a j / a i) * ε i := by
    simp only [equivChernRoot_def, Fin.sum_univ_one, weightedProjCharge_apply]; ring
  have hsum : (∑ j : Fin (k + 1),
      equivChernRoot (weightedProjCharge a) ε (fun _ ↦ -ε i / a i) j * lam j) =
      ∑ j ∈ univ.erase i, lam j * (ε j - (a j / a i) * ε i) := by
    rw [← add_sum_erase _ _ (mem_univ i), hroot i,
      show ε i - a i / a i * ε i = 0 by field_simp [(ha i).ne']; ring, zero_mul, zero_add]
    exact sum_congr rfl fun j _ ↦ by rw [hroot j, mul_comm]
  have hprod : (∏ j ∈ univ.erase i, (ε j - ε i * a j / a i)) =
      ∏ j ∈ univ.erase i, (ε j - a j / a i * ε i) := prod_congr rfl fun _ _ ↦ by ring
  rw [hsum, Real.exp_sum, prod_div_distrib, mul_div_assoc', hprod]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Specializing `equivariantVolume_weightedProj` to unit weights recovers $\mathbb{P}^k$
(`main.tex` lines 1112, 1118). -/
theorem equivariantVolume_weightedProj_ones (k : ℕ) {η : Fin 1 → ℝ} (hη : 0 < η 0) (t : Fin 1 → ℝ)
    (ε : Fin (k + 1) → ℝ) :
    equivariantVolume (weightedProjCharge (fun _ : Fin (k + 1) ↦ (1 : ℝ))) η t ε =
      ∑ i : Fin (k + 1), Real.exp (-ε i * t 0) / ∏ j ∈ univ.erase i, (ε j - ε i) := by
  simpa [equivariantVolume_weightedProj (fun _ ↦ zero_lt_one) hη] using
    equivariantVolume_weightedProj (fun _ : Fin (k + 1) ↦ zero_lt_one) hη t ε

/-- Specializing `equivariantVolume_weightedProj` to $k = 1$ with weights $(a, b)$ recovers the
spindle volume. -/
theorem equivariantVolume_weightedProj_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {η : Fin 1 → ℝ}
    (hη : 0 < η 0) (t : Fin 1 → ℝ) (ε : Fin 2 → ℝ) :
    equivariantVolume (weightedProjCharge ![a, b]) η t ε =
      Real.exp (-ε 0 * t 0 / a) / (a * ε 1 - b * ε 0) +
        Real.exp (-ε 1 * t 0 / b) / (b * ε 0 - a * ε 1) := by
  rw [weightedProjCharge_two, equivariantVolume_spindle ha hb hη]

private lemma jkResidue_projSpace_eq_sum (k : ℕ) {η : Fin 1 → ℝ} (hη : 0 < η 0)
    (f : (Fin 1 → ℝ) → ℝ) (ε : Fin (k + 1) → ℝ) : jkResidue (projSpaceCharge k) η f ε =
      ∑ i : Fin (k + 1), f (fun _ ↦ -ε i) / ∏ j ∈ univ.erase i, (ε j - ε i) := by
  have hpoles : jkPoles (projSpaceCharge k) η = univ.image singleton := by
    ext I; rw [mem_jkPoles_rank_one_pos (projSpaceCharge k) hη, mem_image]; simp [eq_comm]
  rw [jkResidue_def, hpoles, sum_image fun _ _ _ _ h ↦ singleton_injective h]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [poleResidueTerm_rank_one (projSpaceCharge k) i (by simp)]; simp

private lemma equivChernRoot_projSpace_pole {k : ℕ} (ε : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    equivChernRoot (projSpaceCharge k) ε (fun _ ↦ -ε i) = fun j ↦ ε j - ε i := funext fun _ ↦ by
  simp only [equivChernRoot_def, Fin.sum_univ_one, projSpaceCharge_apply, mul_one]; ring

private lemma sum_equivChernRoot_projSpace_pole {k : ℕ} (lam ε : Fin (k + 1) → ℝ)
    (i : Fin (k + 1)) : (∑ j, equivChernRoot (projSpaceCharge k) ε (fun _ ↦ -ε i) j * lam j) =
      ∑ j ∈ univ.erase i, lam j * (ε j - ε i) := by
  rw [equivChernRoot_projSpace_pole, ← add_sum_erase _ _ (mem_univ i)]
  simp only [sub_self, zero_mul, zero_add]; exact sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Equivariant symplectic volume of $\mathbb{P}^k$ (`main.tex` line 1118). -/
theorem equivariantVolume_projSpace (k : ℕ) {η : Fin 1 → ℝ} (hη : 0 < η 0) (t : Fin 1 → ℝ)
    (ε : Fin (k + 1) → ℝ) : equivariantVolume (projSpaceCharge k) η t ε =
      ∑ i : Fin (k + 1), Real.exp (-ε i * t 0) / ∏ j ∈ univ.erase i, (ε j - ε i) := by
  rw [equivariantVolume_def, jkResidue_projSpace_eq_sum k hη]; simp

/-- Equivariant intersection generating function of $\mathbb{P}^k$ (`main.tex` line 1128). -/
theorem equivariantIntersectionGenFun_projSpace (k : ℕ) {η : Fin 1 → ℝ} (hη : 0 < η 0)
    (lam ε : Fin (k + 1) → ℝ) : equivariantIntersectionGenFun (projSpaceCharge k) η lam ε =
      ∑ i : Fin (k + 1), ∏ j ∈ univ.erase i, (Real.exp (lam j * (ε j - ε i)) / (ε j - ε i)) := by
  rw [equivariantIntersectionGenFun_def, jkResidue_projSpace_eq_sum k hη]
  exact sum_congr rfl fun _ _ ↦ by
    rw [prod_div_distrib, ← Real.exp_sum, sum_equivChernRoot_projSpace_pole]

private lemma tendsto_sum_zero {ι : Type*} (s : Finset ι) {l : Filter ℝ} {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (nhds 0)) : Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds 0) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a t ha ih =>
    simpa [sum_insert ha] using (hf a (mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma neg_injOn_univ {k : ℕ} {ε : Fin (k + 1) → ℝ}
    (hdist : Pairwise fun i j : Fin (k + 1) ↦ ε i ≠ ε j) :
    Set.InjOn (fun i : Fin (k + 1) ↦ -ε i) (univ : Finset (Fin (k + 1))) :=
  fun _ _ _ _ hij ↦ by by_contra hne; exact hdist hne (neg_inj.mp hij)

private lemma lagrange_sum_pow_le {k m : ℕ} (hm : m ≤ k) {ε : Fin (k + 1) → ℝ}
    (hdist : Pairwise fun i j : Fin (k + 1) ↦ ε i ≠ ε j) :
    (∑ i : Fin (k + 1), (-ε i) ^ m / ∏ j ∈ univ.erase i, (ε j - ε i)) =
      if m = k then 1 else 0 := by
  have hdeg : ((X : ℝ[X]) ^ m).degree < #(univ : Finset (Fin (k + 1))) := by
    rw [degree_X_pow, card_univ, Fintype.card_fin, Nat.cast_withBot]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hm)
  have h := Lagrange.coeff_eq_sum (neg_injOn_univ hdist) hdeg
  simp only [card_univ, Fintype.card_fin, Nat.add_sub_cancel, coeff_X_pow, eval_pow, eval_X,
    neg_sub_neg] at h; rw [← h]; simp only [@eq_comm _ k m]

private lemma lagrange_sum_pow_succ {k : ℕ} {ε : Fin (k + 1) → ℝ}
    (hdist : Pairwise fun i j : Fin (k + 1) ↦ ε i ≠ ε j) :
    (∑ i : Fin (k + 1), (-ε i) ^ (k + 1) / ∏ j ∈ univ.erase i, (ε j - ε i)) =
      -∑ i : Fin (k + 1), ε i := by
  let v : Fin (k + 1) → ℝ := fun i ↦ -ε i; let N : ℝ[X] := Lagrange.nodal univ v
  have hdeg : ((X : ℝ[X]) ^ (k + 1) - N).degree < #(univ : Finset (Fin (k + 1))) := by
    have hd : ((X : ℝ[X]) ^ (k + 1)).degree = N.degree := by rw [degree_X_pow]; simp [N]
    have hlc : ((X : ℝ[X]) ^ (k + 1)).leadingCoeff = N.leadingCoeff := by
      rw [(monic_X_pow (R := ℝ) (k + 1)).leadingCoeff, Lagrange.nodal_monic.leadingCoeff]
    simpa [degree_X_pow, card_univ, Fintype.card_fin] using
      degree_sub_lt_left hd (pow_ne_zero (k + 1) (X_ne_zero (R := ℝ))) hlc
  have h := Lagrange.coeff_eq_sum (neg_injOn_univ hdist) hdeg
  have hPc : ((X : ℝ[X]) ^ (k + 1) - N).coeff k = -∑ i : Fin (k + 1), ε i := by
    have hNc : N.coeff k = ∑ i : Fin (k + 1), ε i := by
      rw [← show N.nextCoeff = N.coeff k by
        rw [nextCoeff_of_natDegree_pos (by simp [N, Lagrange.natDegree_nodal]),
          Lagrange.natDegree_nodal, card_univ, Fintype.card_fin, Nat.add_sub_cancel],
        show N = ∏ i : Fin (k + 1), (X - C (v i)) from rfl,
        Monic.nextCoeff_prod univ _ fun i _ ↦ monic_X_sub_C (v i)]
      exact sum_congr rfl fun i _ ↦ by rw [nextCoeff_X_sub_C]; simp [v]
    simp [hNc]
  have heval (i : Fin (k + 1)) : ((X : ℝ[X]) ^ (k + 1) - N).eval (-ε i) = (-ε i) ^ (k + 1) := by
    change ((X : ℝ[X]) ^ (k + 1) - Lagrange.nodal univ v).eval (v i) = (-ε i) ^ (k + 1)
    rw [eval_sub, eval_pow, eval_X, Lagrange.eval_nodal_at_node (mem_univ i), sub_zero]
  simp only [card_univ, Fintype.card_fin, Nat.add_sub_cancel, heval, neg_sub_neg, hPc] at h
  exact h.symm

private lemma sum_taylor_term_projSpace {k : ℕ} (t0 s : ℝ) (ε : Fin (k + 1) → ℝ) (m : ℕ) :
    (∑ x : Fin (k + 1), (s * (-ε x * t0)) ^ m / (m.factorial : ℝ) /
      ∏ j ∈ univ.erase x, (ε j - ε x)) = (s ^ m * t0 ^ m / (m.factorial : ℝ)) *
        ∑ x : Fin (k + 1), (-ε x) ^ m / ∏ j ∈ univ.erase x, (ε j - ε x) := by
  rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring

private lemma sum_projSpace_taylor_range {k : ℕ} (t0 s : ℝ) {ε : Fin (k + 1) → ℝ}
    (hdist : Pairwise fun i j : Fin (k + 1) ↦ ε i ≠ ε j) :
    (∑ i : Fin (k + 1), (∑ m ∈ range (k + 1), (s * (-ε i * t0)) ^ m / (m.factorial : ℝ)) /
      ∏ j ∈ univ.erase i, (ε j - ε i)) = s ^ k * (t0 ^ k / (k.factorial : ℝ)) := by
  simp_rw [sum_div]; rw [Finset.sum_comm, sum_range_succ, sum_eq_zero fun m hm ↦ by
    have hlt := mem_range.mp hm
    rw [sum_taylor_term_projSpace, lagrange_sum_pow_le hlt.le hdist]; simp [hlt.ne], zero_add,
    sum_taylor_term_projSpace, lagrange_sum_pow_le le_rfl hdist]; simp [mul_div_assoc]

private lemma equivariantVolume_projSpace_smul {k : ℕ} {η : Fin 1 → ℝ} (hη : 0 < η 0)
    (t : Fin 1 → ℝ) (ε : Fin (k + 1) → ℝ) (s : ℝ) :
    equivariantVolume (projSpaceCharge k) η t (s • ε) = (∑ i : Fin (k + 1),
      Real.exp (s * (-ε i * t 0)) / ∏ j ∈ univ.erase i, (ε j - ε i)) / s ^ k := by
  rw [equivariantVolume_projSpace k hη, sum_div]; refine sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show (∏ j ∈ univ.erase i, (s * ε j - s * ε i)) = s ^ k * ∏ j ∈ univ.erase i, (ε j - ε i) by
    simp_rw [← mul_sub]; rw [prod_mul_distrib, prod_const, card_erase_of_mem (mem_univ i),
      card_univ, Fintype.card_fin, Nat.add_sub_cancel],
    show -(s * ε i) * t 0 = s * (-ε i * t 0) by ring, div_div, mul_comm (s ^ k)]

private lemma tendsto_projSpace_rem {k : ℕ} (t0 L : ℝ) (ε : Fin (k + 1) → ℝ) (n : ℕ) :
    Tendsto (fun s : ℝ ↦ ((∑ i : Fin (k + 1), Real.exp (s * (-ε i * t0)) /
      ∏ j ∈ univ.erase i, (ε j - ε i)) - ∑ i : Fin (k + 1),
        (∑ m ∈ range (n + 1), (s * (-ε i * t0)) ^ m / (m.factorial : ℝ)) /
          ∏ j ∈ univ.erase i, (ε j - ε i)) / s ^ n + L) (nhdsWithin 0 {0}ᶜ) (nhds L) := by
  have h0 : Tendsto (fun s : ℝ ↦ ∑ i : Fin (k + 1), (∏ j ∈ univ.erase i, (ε j - ε i))⁻¹ *
      ((Real.exp (s * (-ε i * t0)) - ∑ m ∈ range (n + 1),
        (s * (-ε i * t0)) ^ m / (m.factorial : ℝ)) / s ^ n) + L) (nhdsWithin 0 {0}ᶜ) (nhds L) := by
    simpa using ((tendsto_sum_zero univ fun i _ ↦ by
      simpa using (tendsto_exp_mul_sub_sum_div_pow (-ε i * t0) n).const_mul
        (∏ j ∈ univ.erase i, (ε j - ε i))⁻¹).add_const L).mono_left nhdsWithin_le_nhds
  refine h0.congr fun s ↦ ?_; congr 1
  rw [← sum_sub_distrib, sum_div]; exact sum_congr rfl fun _ _ ↦ by ring

/-- Non-equivariant limit $t_0^k / k!$ of $\mathrm{vol}_{\mathbb{P}^k}$ (`main.tex` line 1123). -/
theorem tendsto_equivariantVolume_projSpace {k : ℕ} {η : Fin 1 → ℝ} (hη : 0 < η 0) (t : Fin 1 → ℝ)
    {ε : Fin (k + 1) → ℝ} (hdist : Pairwise fun i j : Fin (k + 1) ↦ ε i ≠ ε j) :
    Tendsto (fun s : ℝ ↦ equivariantVolume (projSpaceCharge k) η t (s • ε))
      (nhdsWithin 0 {0}ᶜ) (nhds ((t 0) ^ k / (k.factorial : ℝ))) := by
  refine (tendsto_projSpace_rem (t 0) ((t 0) ^ k / (k.factorial : ℝ)) ε k).congr'
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ ?_))
  have hpow : s ^ k ≠ 0 := pow_ne_zero k (Set.mem_compl_singleton_iff.mp hs)
  dsimp only; rw [equivariantVolume_projSpace_smul hη t ε s,
    sum_projSpace_taylor_range (t 0) s hdist, sub_div, mul_div_cancel_left₀ _ hpow, sub_add_cancel]

/-- First-order equivariant expansion of $\mathrm{vol}_{\mathbb{P}^k}$ (`main.tex` line 1123). -/
theorem tendsto_equivariantVolume_projSpace_firstOrder {k : ℕ} {η : Fin 1 → ℝ} (hη : 0 < η 0)
    (t : Fin 1 → ℝ) {ε : Fin (k + 1) → ℝ} (hdist : Pairwise fun i j : Fin (k + 1) ↦ ε i ≠ ε j) :
    Tendsto (fun s : ℝ ↦ (equivariantVolume (projSpaceCharge k) η t (s • ε) -
      (t 0) ^ k / (k.factorial : ℝ)) / s) (nhdsWithin 0 {0}ᶜ)
      (nhds (-((t 0) ^ (k + 1) / ((k + 1).factorial : ℝ)) * ∑ i : Fin (k + 1), ε i)) := by
  let L : ℝ := -((t 0) ^ (k + 1) / ((k + 1).factorial : ℝ)) * ∑ i : Fin (k + 1), ε i
  refine (tendsto_projSpace_rem (t 0) L ε (k + 1)).congr'
    (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ ?_))
  have hs0 : s ≠ 0 := Set.mem_compl_singleton_iff.mp hs
  have hpow := pow_ne_zero k hs0; have hpow1 := pow_ne_zero (k + 1) hs0
  dsimp only; rw [equivariantVolume_projSpace_smul hη t ε s, show (∑ i : Fin (k + 1),
      (∑ m ∈ range (k + 2), (s * (-ε i * t 0)) ^ m / (m.factorial : ℝ)) /
        ∏ j ∈ univ.erase i, (ε j - ε i)) =
      s ^ k * ((t 0) ^ k / (k.factorial : ℝ)) + s ^ (k + 1) * L by
    simp_rw [sum_range_succ _ (k + 1), add_div]
    rw [sum_add_distrib, sum_projSpace_taylor_range (t 0) s hdist, sum_taylor_term_projSpace,
      lagrange_sum_pow_succ hdist]; simp only [L]; ring]
  set E : ℝ := ∑ i : Fin (k + 1), Real.exp (s * (-ε i * t 0)) / ∏ j ∈ univ.erase i, (ε j - ε i)
  set A : ℝ := (t 0) ^ k / (k.factorial : ℝ); field_simp [hs0, hpow, hpow1]; ring

/-- Counterexample on $k = 1$, $t = (1)$, $\epsilon = (1, 2)$ contrasting the literal fixed-index
sum $-\frac{t^2}{2}\sum_{i=1}^2 \epsilon_1$ (`main.tex` line 1123) with $\sum_i \epsilon_i$. -/
theorem projSpace_firstOrder_literal_index_typo_counterexample :
    -((1 : ℝ) ^ 2 / 2) * (∑ _ : Fin 2, (![1, 2] : Fin 2 → ℝ) 0) ≠
        -((1 : ℝ) ^ 2 / 2) * (∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i) ∧
      ¬ Tendsto (fun s : ℝ ↦ (equivariantVolume (projSpaceCharge 1) ![1] ![1] (s • ![1, 2]) -
          1) / s) (nhdsWithin 0 {0}ᶜ)
        (nhds (-((1 : ℝ) ^ 2 / 2) * ∑ _ : Fin 2, (![1, 2] : Fin 2 → ℝ) 0)) := by
  have hneq : -((1 : ℝ) ^ 2 / 2) * (∑ _ : Fin 2, (![1, 2] : Fin 2 → ℝ) 0) ≠
      -((1 : ℝ) ^ 2 / 2) * (∑ i : Fin 2, (![1, 2] : Fin 2 → ℝ) i) := by norm_num [Fin.sum_univ_two]
  refine ⟨hneq, fun hbad ↦ hneq (tendsto_nhds_unique hbad ?_)⟩
  have htrue := tendsto_equivariantVolume_projSpace_firstOrder (k := 1) (ε := ![1, 2])
    (by norm_num : 0 < (![1] : Fin 1 → ℝ) 0) ![1]
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
  simpa [Nat.factorial] using htrue

/-- Toric fan cokernel matrix $v \in \mathbb{R}^{(k+1) \times k}$ of $\mathbb{P}^k$ (`main.tex`
line 1133). -/
def projSpaceFanMatrix (k : ℕ) : Matrix (Fin (k + 1)) (Fin k) ℝ :=
  Matrix.of fun i α ↦ Fin.lastCases (-1 : ℝ) (fun j ↦ if j = α then 1 else 0) i
theorem projSpaceFanMatrix_def (k : ℕ) : projSpaceFanMatrix k =
    Matrix.of fun i α ↦ Fin.lastCases (-1 : ℝ) (fun j ↦ if j = α then 1 else 0) i := rfl
@[simp, grind =] theorem projSpaceFanMatrix_castSucc (k : ℕ) (j α : Fin k) :
    projSpaceFanMatrix k j.castSucc α = if j = α then 1 else 0 := by simp [projSpaceFanMatrix_def]
@[simp, grind =] theorem projSpaceFanMatrix_last (k : ℕ) (α : Fin k) :
    projSpaceFanMatrix k (Fin.last k) α = -1 := by simp [projSpaceFanMatrix_def]

/-- `projSpaceFanMatrix k` lies in the kernel of `projSpaceCharge k` (`main.tex` line 1132). -/
theorem isFanCokernel_projSpaceFanMatrix (k : ℕ) :
    IsFanCokernel (projSpaceCharge k) (projSpaceFanMatrix k) := by
  intro _ _; rw [Fin.sum_univ_castSucc]; simp

/-- Effective parameters $\nu_\alpha = \epsilon_\alpha - \epsilon_{k+1}$ (`main.tex` line 1144). -/
theorem effectiveEquivParam_projSpaceFanMatrix (k : ℕ) (ε : Fin (k + 1) → ℝ) (α : Fin k) :
    effectiveEquivParam (projSpaceFanMatrix k) ε α = ε α.castSucc - ε (Fin.last k) := by
  rw [effectiveEquivParam_def, Fin.sum_univ_castSucc]; simp [sub_eq_add_neg]

/-- Reduced generating function $\tilde{\mathbb{V}}$ of $\mathbb{P}^k$ (`main.tex` line 1148). -/
def projSpaceReducedGenFun {k : ℕ} (lam : Fin (k + 1) → ℝ) (ν : Fin k → ℝ) : ℝ :=
  (∏ α : Fin k, Real.exp (lam α.castSucc * ν α) / ν α) -
    ∑ α : Fin k, (Real.exp (-lam (Fin.last k) * ν α) / ν α) *
      ∏ β ∈ univ.erase α, (Real.exp (lam β.castSucc * (ν β - ν α)) / (ν β - ν α))
theorem projSpaceReducedGenFun_def {k : ℕ} (lam : Fin (k + 1) → ℝ) (ν : Fin k → ℝ) :
    projSpaceReducedGenFun lam ν = (∏ α : Fin k, Real.exp (lam α.castSucc * ν α) / ν α) -
      ∑ α : Fin k, (Real.exp (-lam (Fin.last k) * ν α) / ν α) *
        ∏ β ∈ univ.erase α, (Real.exp (lam β.castSucc * (ν β - ν α)) / (ν β - ν α)) := rfl

private lemma prod_erase_eq_ite {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι) (g : ι → ℝ) :
    ∏ j ∈ univ.erase x, g j = ∏ j : ι, if j = x then 1 else g j := by
  rw [← mul_prod_erase univ (fun j ↦ if j = x then 1 else g j) (mem_univ x)]
  simp only [↓reduceIte, one_mul]; exact prod_congr rfl fun j hj ↦ by simp [(mem_erase.mp hj).1]

/-- Lifting `projSpaceReducedGenFun` along `effectiveEquivParam` recovers $\mathbb{V}$
(`main.tex` lines 1146–1152). -/
theorem projSpaceReducedGenFun_eq_genFun {k : ℕ} {η : Fin 1 → ℝ} (hη : 0 < η 0)
    (lam ε : Fin (k + 1) → ℝ) :
    projSpaceReducedGenFun lam (effectiveEquivParam (projSpaceFanMatrix k) ε) =
      equivariantIntersectionGenFun (projSpaceCharge k) η lam ε := by
  rw [projSpaceReducedGenFun_def, equivariantIntersectionGenFun_projSpace k hη,
    Fin.sum_univ_castSucc]; simp_rw [effectiveEquivParam_projSpaceFanMatrix]
  have hlast : ∏ j ∈ univ.erase (Fin.last k),
        Real.exp (lam j * (ε j - ε (Fin.last k))) / (ε j - ε (Fin.last k)) =
      ∏ β : Fin k, Real.exp (lam β.castSucc * (ε β.castSucc - ε (Fin.last k))) /
        (ε β.castSucc - ε (Fin.last k)) := by
    rw [prod_erase_eq_ite, Fin.prod_univ_castSucc]; simp [(Fin.castSucc_lt_last _).ne]
  have hcast (α : Fin k) : ∏ j ∈ univ.erase α.castSucc,
        (Real.exp (lam j * (ε j - ε α.castSucc)) / (ε j - ε α.castSucc)) =
      -((Real.exp (-lam (Fin.last k) * (ε α.castSucc - ε (Fin.last k))) /
          (ε α.castSucc - ε (Fin.last k))) *
        ∏ β ∈ univ.erase α, (Real.exp (lam β.castSucc *
          ((ε β.castSucc - ε (Fin.last k)) - (ε α.castSucc - ε (Fin.last k)))) /
          ((ε β.castSucc - ε (Fin.last k)) - (ε α.castSucc - ε (Fin.last k))))) := by
    rw [prod_erase_eq_ite, Fin.prod_univ_castSucc]
    simp only [Fin.castSucc_inj, (Fin.castSucc_lt_last α).ne', ↓reduceIte]
    rw [← prod_erase_eq_ite, mul_comm, show lam (Fin.last k) * (ε (Fin.last k) - ε α.castSucc) =
        -lam (Fin.last k) * (ε α.castSucc - ε (Fin.last k)) by ring,
      show ε (Fin.last k) - ε α.castSucc = -(ε α.castSucc - ε (Fin.last k)) by ring,
      div_neg, neg_mul]; congr 2; exact prod_congr rfl fun _ _ ↦ by ring_nf
  simp_rw [hlast, hcast, sum_neg_distrib]; ring

/-- Genus-zero constant-map contribution on $\mathbb{P}^k$ (`main.tex` line 1158). -/
theorem equivConstMapZero_projSpace (k : ℕ) {η : Fin 1 → ℝ} (hη : 0 < η 0)
    (lam ε : Fin (k + 1) → ℝ) : equivConstMapZero (projSpaceCharge k) η lam ε =
      ∑ i : Fin (k + 1), (∑ j ∈ univ.erase i, lam j * (ε j - ε i)) ^ 3 /
        (6 * ∏ j ∈ univ.erase i, (ε j - ε i)) := by
  rw [equivConstMapZero_eq_jkResidue, jkResidue_projSpace_eq_sum k hη, Finset.mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [sum_equivChernRoot_projSpace_pole]; ring

private lemma chernClass_two_projSpace_pole {k : ℕ} (ε : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    chernClass (equivChernRoot (projSpaceCharge k) ε (fun _ ↦ -ε i)) 2 =
      ∑ m ∈ univ.erase i, ∑ n ∈ (univ.erase i).filter (m < ·), (ε m - ε i) * (ε n - ε i) := by
  rw [equivChernRoot_projSpace_pole, chernClass_two_eq_sum_filter]; symm; simp_rw [filter_erase]
  rw [sum_erase univ (by simp)]; exact sum_congr rfl fun _ _ ↦ sum_erase _ (by simp)

/-- Genus-one constant-map contribution on $\mathbb{P}^k$ (`main.tex` line 1159). -/
theorem equivConstMapOne_projSpace (k : ℕ) {η : Fin 1 → ℝ} (hη : 0 < η 0)
    (lam ε : Fin (k + 1) → ℝ) : equivConstMapOne (projSpaceCharge k) η lam ε = ∑ i : Fin (k + 1),
      ((∑ m ∈ univ.erase i, ∑ n ∈ (univ.erase i).filter (m < ·), (ε m - ε i) * (ε n - ε i)) *
        ∑ l ∈ univ.erase i, lam l * (ε l - ε i)) / (24 * ∏ j ∈ univ.erase i, (ε j - ε i)) := by
  rw [equivConstMapOne_eq_jkResidue_chernClass, jkResidue_projSpace_eq_sum k hη, Finset.mul_sum]
  exact sum_congr rfl fun i _ ↦ by
    rw [chernClass_two_projSpace_pole, sum_equivChernRoot_projSpace_pole]; ring

private lemma chernClass_three_projSpace_pole {k : ℕ} (ε : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    chernClass (equivChernRoot (projSpaceCharge k) ε (fun _ ↦ -ε i)) 3 =
      ∑ l ∈ univ.erase i, ∑ m ∈ (univ.erase i).filter (l < ·),
        ∑ n ∈ (univ.erase i).filter (m < ·), (ε l - ε i) * (ε m - ε i) * (ε n - ε i) := by
  rw [equivChernRoot_projSpace_pole, chernClass_three_eq_sum_filter]; symm; simp_rw [filter_erase]
  rw [sum_erase univ (by simp)]; refine sum_congr rfl fun l _ ↦ ?_
  rw [sum_erase _ (by simp)]; exact sum_congr rfl fun _ _ ↦ sum_erase _ (by simp)

/-- Higher-genus constant maps on $\mathbb{P}^k$ for $\mathfrak{g} \ge 2$ (`main.tex` 1164). -/
theorem equivConstMapHigher_projSpace (k : ℕ) {η : Fin 1 → ℝ} (hη : 0 < η 0) {g : ℕ} (hg : 2 ≤ g)
    (ε : Fin (k + 1) → ℝ) : equivConstMapHigher (projSpaceCharge k) η g ε =
      ((-1 : ℝ) ^ g / ((2 * g - 2).factorial : ℝ)) * (|(bernoulli (2 * g) : ℝ)| / (2 * (g : ℝ))) *
        (|(bernoulli (2 * g - 2) : ℝ)| / ((2 * g - 2 : ℕ) : ℝ)) *
        ∑ i : Fin (k + 1), (∑ l ∈ univ.erase i, ∑ m ∈ (univ.erase i).filter (l < ·),
          ∑ n ∈ (univ.erase i).filter (m < ·), (ε l - ε i) * (ε m - ε i) * (ε n - ε i)) /
          (2 * ∏ j ∈ univ.erase i, (ε j - ε i)) := by
  have hsub : ((2 * g - 2 : ℕ) : ℝ) = 2 * (g : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  rw [equivConstMapHigher_eq_jkResidue_chernClass, jkResidue_projSpace_eq_sum k hη,
    hodgeIntegralCube_def, ← hsub]; simp_rw [chernClass_three_projSpace_pole]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring

end Papers.arxiv_2502_20444
