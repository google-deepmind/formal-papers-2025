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

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Papers.arxiv_2502_20444.ConstantMaps

/-!
# Rank-Two Calabi–Yau Toric Resolutions

Formalizes Sections 4.4–4.6 of Luca Cassia and Kiril Hristov, *Constant maps in equivariant
topological strings and geometric modeling of fluxes* (`arXiv:2502.20444v4`):

- **$A_2$ geometry** (Section 4.4): minimal resolution of $\mathbb{C}^2 / \mathbb{Z}_3$, its
  Jeffrey–Kirwan poles, equivariant volume, generating function, mesonic collapse, fan matrix, and
  blow-down identity $\mathbb{V}_{A_2}^{\mathrm{mes.}} = \frac{1}{3}\mathbb{V}_{\mathbb{C}^2}$.
- **Local $\mathbb{P}^1 \times \mathbb{P}^1$** ($K_{F_0}$, Section 4.5): four-pole equivariant
  volume, generating function, mesonic collapse, fan cokernel, and $(\mu, \nu)$ formula.
- **Cone over $Q^{1,1,1}$** (Section 4.6): four-pole equivariant volume, generating function,
  mesonic factorization, and four-column fan basis of $\ker Q$.

## Main declarations

- **Section 4.4 ($A_2$)**: `a2Charge`, `jkPoles_a2Charge`, `equivariantVolume_a2`,
  `equivariantIntersectionGenFun_a2`, `mesonicEquivVolume_a2`, `genFun_a2_of_isMesonicTwist`,
  `a2FanMatrix`, `genFun_a2_mesonicLambda`, `genFun_a2_mesonicLambda_eq_one_third_complexSpace`
- **Section 4.5 ($K_{F_0}$)**: `localP1xP1Charge`, `jkPoles_localP1xP1Charge`,
  `equivariantVolume_localP1xP1`, `equivariantIntersectionGenFun_localP1xP1`,
  `mesonicEquivVolume_localP1xP1`, `genFun_localP1xP1_of_isMesonicTwist`,
  `localP1xP1_mesonic_literal_index_typo_counterexample`, `localP1xP1FanMatrix`,
  `genFun_localP1xP1_mesonicLambda`
- **Section 4.6 ($Q^{1,1,1}$)**: `q111Charge`, `jkPoles_q111Charge`, `equivariantVolume_q111`,
  `equivariantIntersectionGenFun_q111`, `genFun_q111_of_isMesonicTwist`, `q111FanMatrix`,
  `linearIndependent_q111FanMatrix_col`, `isMesonicTwist_q111Charge_iff_exists_mesonicLambda`

## Source correspondence

- `main.tex` (`arXiv:2502.20444v4`, Sections 4.4–4.6): Section 4.4
  (`(4.31)`–`(4.38)`), Section 4.5 (`(4.39)`–`(4.45)`), and Section 4.6
  (`(4.46)`–`(4.50)`).

## Formalization Notes

- In `main.tex` line 1523 (`arXiv:2502.20444v4`, Section 4.5,
  equation `(4.42)`), the numerator of $\mathbb{V}(\lambda_{\mathrm{mes.}}, \epsilon)$ for local
  $\mathbb{P}^1 \times \mathbb{P}^1$ is printed with a subscript typo as
  $8\,\mathrm{e}^{\epsilon_i \lambda^i} \sum_{i=1}^5 \epsilon_5$ instead of
  $8\,\mathrm{e}^{\epsilon_i \lambda_{\mathrm{mes.}}^i} \sum_{i=1}^5 \epsilon_i$ (line 1539 sets
  $\nu_1 = \sum_{i=1}^5 \epsilon_i$ and `(4.45)` uses $\nu_1$ in the numerator). The theorem
  `localP1xP1_mesonic_literal_index_typo_counterexample` exhibits $\epsilon = (1, 2, 1, 2, 0)$ in
  chamber $\eta = (1, 1)$ at $\lambda_{\mathrm{mes.}} = 0$ with
  $\mathrm{vol}_X(0, \epsilon) = \frac{1}{24} \ne 0$ while $\sum_{i=1}^5 \epsilon_5 = 0$, and
  `genFun_localP1xP1_of_isMesonicTwist` proves the sharp identity with $\sum_{i=1}^5 \epsilon_i$.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2502_20444

open Finset Matrix

/-! ### 0. Private Rank-Two Jeffrey–Kirwan Helpers -/

private lemma orderIsoOfFin_pair {n : ℕ} {i j : Fin n} (hij : i < j)
    (hI : ({i, j} : Finset (Fin n)).card = 2) :
    (({i, j} : Finset (Fin n)).orderIsoOfFin hI 0).1 = i ∧
      (({i, j} : Finset (Fin n)).orderIsoOfFin hI 1).1 = j := by
  let e := ({i, j} : Finset (Fin n)).orderIsoOfFin hI
  have hlt : (e 0).1 < (e 1).1 := e.strictMono (by decide : (0 : Fin 2) < 1)
  have h0 := (mem_insert.mp (e 0).2).imp id mem_singleton.mp
  have h1 := (mem_insert.mp (e 1).2).imp id mem_singleton.mp
  change (e 0).1 = i ∧ (e 1).1 = j; rw [Fin.lt_def] at hij hlt
  simp only [Fin.ext_iff] at h0 h1 ⊢; omega

private lemma poleSubmatrix_pair_apply {n : ℕ} (Q : Matrix (Fin 2) (Fin n) ℝ) {i j : Fin n}
    (hij : i < j) (hI : ({i, j} : Finset (Fin n)).card = 2) (a : Fin 2) :
    poleSubmatrix Q {i, j} hI a 0 = Q a i ∧ poleSubmatrix Q {i, j} hI a 1 = Q a j := by
  obtain ⟨h0, h1⟩ := orderIsoOfFin_pair hij hI
  exact ⟨by rw [poleSubmatrix_apply, h0], by rw [poleSubmatrix_apply, h1]⟩

private lemma det_poleSubmatrix_pair {n : ℕ} (Q : Matrix (Fin 2) (Fin n) ℝ) {i j : Fin n}
    (hij : i < j) (hI : ({i, j} : Finset (Fin n)).card = 2) :
    (poleSubmatrix Q {i, j} hI).det = Q 0 i * Q 1 j - Q 0 j * Q 1 i := by
  obtain ⟨h00, h01⟩ := poleSubmatrix_pair_apply Q hij hI 0
  obtain ⟨h10, h11⟩ := poleSubmatrix_pair_apply Q hij hI 1
  rw [Matrix.det_fin_two, h00, h01, h10, h11]

private lemma inv_mulVec_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ} (hdet : A.det ≠ 0)
    (u : Fin 2 → ℝ) : A⁻¹.mulVec u =
      ![(A 1 1 * u 0 - A 0 1 * u 1) / A.det, (-A 1 0 * u 0 + A 0 0 * u 1) / A.det] := by
  let w : Fin 2 → ℝ := ![(A 1 1 * u 0 - A 0 1 * u 1) / A.det, (-A 1 0 * u 0 + A 0 0 * u 1) / A.det]
  have hw : u = A.mulVec w := by
    refine funext_iff.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
      (simp only [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]; field_simp [hdet]; rw [Matrix.det_fin_two]; ring)
  calc A⁻¹.mulVec u = (A⁻¹ * A).mulVec w := by rw [hw, Matrix.mulVec_mulVec]
    _ = w := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

private lemma isJKPole_pair_iff {n : ℕ} (Q : Matrix (Fin 2) (Fin n) ℝ) (η : Fin 2 → ℝ)
    {i j : Fin n} (hij : i < j) : IsJKPole Q η {i, j} ↔ (Q 0 i * Q 1 j - Q 0 j * Q 1 i) ≠ 0 ∧
      0 < (Q 1 j * η 0 - Q 0 j * η 1) / (Q 0 i * Q 1 j - Q 0 j * Q 1 i) ∧
      0 < (-Q 1 i * η 0 + Q 0 i * η 1) / (Q 0 i * Q 1 j - Q 0 j * Q 1 i) := by
  have hI : ({i, j} : Finset (Fin n)).card = 2 := card_pair hij.ne
  obtain ⟨h00, h01⟩ := poleSubmatrix_pair_apply Q hij hI 0
  obtain ⟨h10, h11⟩ := poleSubmatrix_pair_apply Q hij hI 1
  have hdet_eq := det_poleSubmatrix_pair Q hij hI
  rw [isJKPole_iff]; refine ⟨fun ⟨hI', hdet, hpos⟩ ↦ ?_, fun ⟨hd, hp0, hp1⟩ ↦ ?_⟩
  · obtain rfl : hI' = hI := Subsingleton.elim _ _; have hmv := inv_mulVec_fin_two hdet η
    have p0 := hpos 0; have p1 := hpos 1
    rw [hmv, Matrix.cons_val_zero, h11, h01, hdet_eq] at p0
    rw [hmv, Matrix.cons_val_one, h10, h00, hdet_eq] at p1; exact ⟨hdet_eq ▸ hdet, p0, p1⟩
  · have hdet : (poleSubmatrix Q {i, j} hI).det ≠ 0 := hdet_eq.symm ▸ hd
    refine ⟨hI, hdet, ?_⟩; rw [inv_mulVec_fin_two hdet η, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, h00, h01, h10, h11, hdet_eq]; exact ⟨hp0, hp1⟩

private lemma mem_jkPoles_rank_two_iff {n : ℕ} (Q : Matrix (Fin 2) (Fin n) ℝ) (η : Fin 2 → ℝ)
    (I : Finset (Fin n)) :
    I ∈ jkPoles Q η ↔ ∃ i j : Fin n, i < j ∧ I = {i, j} ∧ IsJKPole Q η {i, j} := by
  rw [mem_jkPoles_iff]; refine ⟨fun h ↦ ?_, fun ⟨_, _, _, hI, h⟩ ↦ hI ▸ h⟩
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h.1
  exact (lt_or_gt_of_ne hab).elim (fun hlt ↦ ⟨a, b, hlt, rfl, h⟩)
    (fun hgt ↦ ⟨b, a, hgt, pair_comm a b, pair_comm a b ▸ h⟩)

private lemma polePoint_pair {n : ℕ} (Q : Matrix (Fin 2) (Fin n) ℝ) {i j : Fin n} (hij : i < j)
    (hI : ({i, j} : Finset (Fin n)).card = 2) (hd : Q 0 i * Q 1 j - Q 0 j * Q 1 i ≠ 0)
    (ε : Fin n → ℝ) : polePoint Q {i, j} hI ε =
      ![(-Q 1 j * ε i + Q 1 i * ε j) / (Q 0 i * Q 1 j - Q 0 j * Q 1 i),
        (Q 0 j * ε i - Q 0 i * ε j) / (Q 0 i * Q 1 j - Q 0 j * Q 1 i)] := by
  obtain ⟨hi, hj⟩ := orderIsoOfFin_pair hij hI
  obtain ⟨h00, h01⟩ := poleSubmatrix_pair_apply Q hij hI 0
  obtain ⟨h10, h11⟩ := poleSubmatrix_pair_apply Q hij hI 1
  have hdetT : (poleSubmatrix Q {i, j} hI)ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, det_poleSubmatrix_pair Q hij hI]; exact hd
  have hvec : (fun b : Fin 2 ↦ ε (({i, j} : Finset (Fin n)).orderIsoOfFin hI b).1) = ![ε i, ε j] :=
    funext_iff.mpr <| Fin.forall_fin_two.mpr ⟨by simp [hi], by simp [hj]⟩
  rw [polePoint_def, hvec, inv_mulVec_fin_two hdetT]
  refine funext_iff.mpr <| Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
    simp only [Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.transpose_apply,
      Matrix.det_transpose, det_poleSubmatrix_pair Q hij hI, h00, h01, h10, h11] <;> ring

private lemma poleResidueTerm_pair_det_one {n : ℕ} (Q : Matrix (Fin 2) (Fin n) ℝ) {i j : Fin n}
    (hij : i < j) (hd : Q 0 i * Q 1 j - Q 0 j * Q 1 i = 1) (f : (Fin 2 → ℝ) → ℝ) (ε : Fin n → ℝ) :
    poleResidueTerm Q {i, j} f ε = f ![-Q 1 j * ε i + Q 1 i * ε j, Q 0 j * ε i - Q 0 i * ε j] /
      ∏ k ∈ univ \ {i, j},
        equivChernRoot Q ε ![-Q 1 j * ε i + Q 1 i * ε j, Q 0 j * ε i - Q 0 i * ε j] k := by
  have hI : ({i, j} : Finset (Fin n)).card = 2 := card_pair hij.ne
  have hpt : polePoint Q {i, j} hI ε =
      ![-Q 1 j * ε i + Q 1 i * ε j, Q 0 j * ε i - Q 0 i * ε j] := by
    rw [polePoint_pair Q hij hI (by linarith) ε]
    exact funext_iff.mpr <| Fin.forall_fin_two.mpr ⟨by simp [hd], by simp [hd]⟩
  rw [poleResidueTerm_of_card_eq Q hI f ε, det_poleSubmatrix_pair Q hij hI, hd, abs_one, one_mul,
    hpt]

private lemma poleResidueTerm_id_pair {n : ℕ} (Q : Matrix (Fin 2) (Fin n) ℝ) {i j : Fin n}
    (hij : i < j) (h0i : Q 0 i = 1) (h1i : Q 1 i = 0) (h0j : Q 0 j = 0) (h1j : Q 1 j = 1)
    (f : (Fin 2 → ℝ) → ℝ) (ε : Fin n → ℝ) : poleResidueTerm Q {i, j} f ε =
      f ![-ε i, -ε j] / ∏ k ∈ univ \ {i, j}, (ε k - ε i * Q 0 k - ε j * Q 1 k) := by
  have hpt : (![-Q 1 j * ε i + Q 1 i * ε j, Q 0 j * ε i - Q 0 i * ε j] : Fin 2 → ℝ) =
      ![-ε i, -ε j] := funext_iff.mpr <| Fin.forall_fin_two.mpr
    ⟨by simp only [Matrix.cons_val_zero]; rw [h1j, h1i]; ring,
     by simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; rw [h0j, h0i]; ring⟩
  rw [poleResidueTerm_pair_det_one Q hij (by rw [h0i, h1j, h0j, h1i]; norm_num), hpt]
  exact congrArg _ (prod_congr rfl fun k _ ↦ by
    simp only [equivChernRoot_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring)

/-! ### 1. Section 4.4: The $A_2$ Geometry -/

/-- Charge matrix $Q = \begin{pmatrix} 1 & -2 & 1 & 0 \\ 0 & 1 & -2 & 1 \end{pmatrix}$ of $A_2$. -/
def a2Charge : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, -2, 1, 0], ![0, 1, -2, 1]]
theorem a2Charge_def : a2Charge = Matrix.of ![![1, -2, 1, 0], ![0, 1, -2, 1]] := rfl

/-- The $A_2$ charge matrix satisfies `IsCalabiYauCharge`. -/
theorem isCalabiYauCharge_a2Charge : IsCalabiYauCharge a2Charge := by
  rw [isCalabiYauCharge_iff, Fin.forall_fin_two]; norm_num [a2Charge, Fin.sum_univ_four]

/-- Positive-chamber Jeffrey–Kirwan poles `{0, 1}`, `{0, 3}`, `{2, 3}` of `a2Charge`. -/
theorem jkPoles_a2Charge {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1) :
    jkPoles a2Charge η = {{0, 1}, {0, 3}, {2, 3}} := by
  ext I; refine ⟨fun hI ↦ ?_, fun hI ↦ ?_⟩
  · obtain ⟨i, j, hij, rfl, hJK⟩ := (mem_jkPoles_rank_two_iff a2Charge η I).mp hI
    simp only [mem_insert, mem_singleton]; fin_cases i <;> fin_cases j <;> try (simp at hij; done)
    all_goals
      rw [isJKPole_pair_iff a2Charge η (by decide)] at hJK; dsimp [a2Charge] at hJK
      first | (simp; done) | (exfalso; rcases hJK with ⟨_, hp0, hp1⟩; ring_nf at hp0 hp1; linarith)
  · simp only [mem_insert, mem_singleton] at hI; rcases hI with rfl | rfl | rfl <;>
      exact mem_jkPoles_iff.mpr ((isJKPole_pair_iff a2Charge η (by decide)).mpr
        (by dsimp [a2Charge]; exact ⟨by norm_num, by linarith, by linarith⟩))

/-- Explicit three-pole formula for $\mathrm{vol}_{A_2}(t, \epsilon)$ when $\eta_0, \eta_1 > 0$. -/
theorem equivariantVolume_a2 {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1)
    (t : Fin 2 → ℝ) (ε : Fin 4 → ℝ) : equivariantVolume a2Charge η t ε =
      -Real.exp (-t 0 * ε 0 - t 1 * (2 * ε 0 + ε 1)) /
          ((3 * ε 0 + 2 * ε 1 + ε 2) * (2 * ε 0 + ε 1 - ε 3)) -
        Real.exp (-t 0 * ε 0 - t 1 * ε 3) / ((ε 0 - ε 2 - 2 * ε 3) * (2 * ε 0 + ε 1 - ε 3)) +
        Real.exp (-t 1 * ε 3 - t 0 * (ε 2 + 2 * ε 3)) /
          ((ε 0 - ε 2 - 2 * ε 3) * (ε 1 + 2 * ε 2 + 3 * ε 3)) := by
  rw [equivariantVolume_def, jkResidue_def, jkPoles_a2Charge hη₀ hη₁, sum_insert (by decide),
    sum_pair (by decide)]
  iterate 3 rw [poleResidueTerm_pair_det_one a2Charge (by decide) (by norm_num [a2Charge])]
  rw [show (univ : Finset (Fin 4)) \ {0, 1} = {2, 3} by decide,
    show (univ : Finset (Fin 4)) \ {0, 3} = {1, 2} by decide,
    show (univ : Finset (Fin 4)) \ {2, 3} = {0, 1} by decide]
  iterate 3 rw [prod_pair (by decide)]
  simp only [equivChernRoot_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, a2Charge, Matrix.of_apply]
  rw [show (-1 * ε 0 + 0 * ε 1) * t 0 + (-2 * ε 0 - 1 * ε 1) * t 1 =
        -t 0 * ε 0 - t 1 * (2 * ε 0 + ε 1) by ring,
    show (-1 * ε 0 + 0 * ε 3) * t 0 + (0 * ε 0 - 1 * ε 3) * t 1 = -t 0 * ε 0 - t 1 * ε 3 by ring,
    show (-1 * ε 2 + -2 * ε 3) * t 0 + (0 * ε 2 - 1 * ε 3) * t 1 =
        -t 1 * ε 3 - t 0 * (ε 2 + 2 * ε 3) by ring,
    show (ε 2 + ((-1 * ε 0 + 0 * ε 1) * 1 + (-2 * ε 0 - 1 * ε 1) * -2)) *
        (ε 3 + ((-1 * ε 0 + 0 * ε 1) * 0 + (-2 * ε 0 - 1 * ε 1) * 1)) =
        -((3 * ε 0 + 2 * ε 1 + ε 2) * (2 * ε 0 + ε 1 - ε 3)) by ring,
    show (ε 1 + ((-1 * ε 0 + 0 * ε 3) * -2 + (0 * ε 0 - 1 * ε 3) * 1)) *
        (ε 2 + ((-1 * ε 0 + 0 * ε 3) * 1 + (0 * ε 0 - 1 * ε 3) * -2)) =
        -((ε 0 - ε 2 - 2 * ε 3) * (2 * ε 0 + ε 1 - ε 3)) by ring,
    show (ε 0 + ((-1 * ε 2 + -2 * ε 3) * 1 + (0 * ε 2 - 1 * ε 3) * 0)) *
        (ε 1 + ((-1 * ε 2 + -2 * ε 3) * -2 + (0 * ε 2 - 1 * ε 3) * 1)) =
        (ε 0 - ε 2 - 2 * ε 3) * (ε 1 + 2 * ε 2 + 3 * ε 3) by ring, div_neg, div_neg]; ring

/-- Explicit $\lambda$-parametrization of $\mathbb{V}_{A_2}(\lambda, \epsilon)$ when
$\eta_0, \eta_1 > 0$. -/
theorem equivariantIntersectionGenFun_a2 {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1)
    (lam ε : Fin 4 → ℝ) : equivariantIntersectionGenFun a2Charge η lam ε =
      -Real.exp (lam 2 * (3 * ε 0 + 2 * ε 1 + ε 2) - lam 3 * (2 * ε 0 + ε 1 - ε 3)) /
          ((3 * ε 0 + 2 * ε 1 + ε 2) * (2 * ε 0 + ε 1 - ε 3)) -
        Real.exp (lam 1 * (2 * ε 0 + ε 1 - ε 3) - lam 2 * (ε 0 - ε 2 - 2 * ε 3)) /
          ((ε 0 - ε 2 - 2 * ε 3) * (2 * ε 0 + ε 1 - ε 3)) +
        Real.exp (lam 0 * (ε 0 - ε 2 - 2 * ε 3) + lam 1 * (ε 1 + 2 * ε 2 + 3 * ε 3)) /
          ((ε 0 - ε 2 - 2 * ε 3) * (ε 1 + 2 * ε 2 + 3 * ε 3)) := by
  have hmnd (a b c : ℝ) : a * (-b / c) = -(a * b) / c := by ring
  rw [← exp_dot_equivariantVolume_eq_genFun, equivariantVolume_a2 hη₀ hη₁]
  simp only [Fin.sum_univ_four, a2Charge, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  rw [mul_add, mul_sub, hmnd, mul_div_assoc', mul_div_assoc']; simp only [← Real.exp_add]
  exact congrArg₂ _ (congrArg₂ _ (by congr 2; congr 1; ring) (by congr 2; ring)) (by congr 2; ring)

/-- Linear equations characterizing `IsMesonicTwist a2Charge lam`. -/
theorem isMesonicTwist_a2Charge_iff (lam : Fin 4 → ℝ) :
    IsMesonicTwist a2Charge lam ↔ lam 0 + lam 2 = 2 * lam 1 ∧ lam 1 + lam 3 = 2 * lam 2 := by
  rw [isMesonicTwist_iff, Fin.forall_fin_two]; simp only [a2Charge, Fin.sum_univ_four,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Collapse of $\mathrm{vol}_{A_2}(0, \epsilon)$ when all pole denominators are nonzero. -/
theorem mesonicEquivVolume_a2 {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1) {ε : Fin 4 → ℝ}
    (h₁ : 3 * ε 0 + 2 * ε 1 + ε 2 ≠ 0) (h₂ : 2 * ε 0 + ε 1 - ε 3 ≠ 0)
    (h₃ : ε 0 - ε 2 - 2 * ε 3 ≠ 0) (h₄ : ε 1 + 2 * ε 2 + 3 * ε 3 ≠ 0) :
    mesonicEquivVolume a2Charge η ε =
      3 / ((3 * ε 0 + 2 * ε 1 + ε 2) * (ε 1 + 2 * ε 2 + 3 * ε 3)) := by
  rw [mesonicEquivVolume_def, equivariantVolume_a2 hη₀ hη₁]
  simp only [Pi.zero_apply, neg_zero, zero_mul, sub_zero, Real.exp_zero]
  generalize hA : 3 * ε 0 + 2 * ε 1 + ε 2 = A at h₁ ⊢
  generalize hB : 2 * ε 0 + ε 1 - ε 3 = B at h₂ ⊢
  generalize hC : ε 0 - ε 2 - 2 * ε 3 = C at h₃ ⊢
  generalize hD : ε 1 + 2 * ε 2 + 3 * ε 3 = D at h₄ ⊢
  field_simp [h₁, h₂, h₃, h₄]; subst hA hB hC hD; ring

/-- Mesonic collapse of $\mathbb{V}_{A_2}(\lambda_{\mathrm{mes.}}, \epsilon)$ when all pole
denominators are nonzero. -/
theorem genFun_a2_of_isMesonicTwist {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1)
    {lamMes ε : Fin 4 → ℝ} (hlam : IsMesonicTwist a2Charge lamMes)
    (h₁ : 3 * ε 0 + 2 * ε 1 + ε 2 ≠ 0) (h₂ : 2 * ε 0 + ε 1 - ε 3 ≠ 0)
    (h₃ : ε 0 - ε 2 - 2 * ε 3 ≠ 0) (h₄ : ε 1 + 2 * ε 2 + 3 * ε 3 ≠ 0) :
    equivariantIntersectionGenFun a2Charge η lamMes ε = 3 * Real.exp (∑ i : Fin 4, ε i * lamMes i) /
      ((3 * ε 0 + 2 * ε 1 + ε 2) * (ε 1 + 2 * ε 2 + 3 * ε 3)) := by
  rw [genFun_of_isMesonicTwist η hlam ε, mesonicEquivVolume_a2 hη₀ hη₁ h₁ h₂ h₃ h₄]; ring

/-- Toric fan matrix $v$ of the $A_2$ resolution. -/
def a2FanMatrix : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![2 / 3, 1 / 3], ![1 / 3, 2 / 3], ![0, 1]]
theorem a2FanMatrix_def :
    a2FanMatrix = Matrix.of ![![1, 0], ![2 / 3, 1 / 3], ![1 / 3, 2 / 3], ![0, 1]] := rfl

/-- The columns of `a2FanMatrix` lie in the kernel of `a2Charge`. -/
theorem isFanCokernel_a2FanMatrix : IsFanCokernel a2Charge a2FanMatrix := by
  rw [isFanCokernel_iff]; intro a α
  fin_cases a <;> fin_cases α <;> simp [a2Charge, a2FanMatrix, Fin.sum_univ_four] <;> norm_num

/-- Explicit entries of `mesonicLambda a2FanMatrix μ` and `effectiveEquivParam a2FanMatrix ε`. -/
theorem a2FanMatrix_parametrization (μ : Fin 2 → ℝ) (ε : Fin 4 → ℝ) :
    mesonicLambda a2FanMatrix μ 0 = μ 0 ∧
      mesonicLambda a2FanMatrix μ 1 = (2 / 3 : ℝ) * μ 0 + (1 / 3 : ℝ) * μ 1 ∧
      mesonicLambda a2FanMatrix μ 2 = (1 / 3 : ℝ) * μ 0 + (2 / 3 : ℝ) * μ 1 ∧
      mesonicLambda a2FanMatrix μ 3 = μ 1 ∧
      effectiveEquivParam a2FanMatrix ε 0 = (1 / 3 : ℝ) * (3 * ε 0 + 2 * ε 1 + ε 2) ∧
      effectiveEquivParam a2FanMatrix ε 1 = (1 / 3 : ℝ) * (ε 1 + 2 * ε 2 + 3 * ε 3) := by
  simp only [mesonicLambda_apply, effectiveEquivParam_apply, Fin.sum_univ_two, Fin.sum_univ_four,
    a2FanMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨by ring, trivial, trivial, by ring, by ring, by ring⟩

/-- Reduced $(\mu, \nu)$ formula $\mathbb{V}_{A_2}^{\mathrm{mes.}}(\mu, \nu)
  = \frac{\exp(\nu_1 \mu^1 + \nu_2 \mu^2)}{3 \nu_1 \nu_2}$. -/
theorem genFun_a2_mesonicLambda {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1) (μ : Fin 2 → ℝ)
    {ε : Fin 4 → ℝ} (h₁ : 3 * ε 0 + 2 * ε 1 + ε 2 ≠ 0) (h₂ : 2 * ε 0 + ε 1 - ε 3 ≠ 0)
    (h₃ : ε 0 - ε 2 - 2 * ε 3 ≠ 0) (h₄ : ε 1 + 2 * ε 2 + 3 * ε 3 ≠ 0) :
    equivariantIntersectionGenFun a2Charge η (mesonicLambda a2FanMatrix μ) ε =
      let ν := effectiveEquivParam a2FanMatrix ε
      Real.exp (ν 0 * μ 0 + ν 1 * μ 1) / (3 * ν 0 * ν 1) := by
  let ν := effectiveEquivParam a2FanMatrix ε
  change _ = Real.exp (ν 0 * μ 0 + ν 1 * μ 1) / (3 * ν 0 * ν 1)
  rw [genFun_a2_of_isMesonicTwist hη₀ hη₁
      (isMesonicTwist_mesonicLambda isFanCokernel_a2FanMatrix μ) h₁ h₂ h₃ h₄,
    sum_eps_mul_mesonicLambda, Fin.sum_univ_two]
  obtain ⟨_, _, _, _, hν₀, hν₁⟩ := a2FanMatrix_parametrization μ ε
  rw [show 3 * ε 0 + 2 * ε 1 + ε 2 = 3 * ν 0 by dsimp only [ν]; rw [hν₀]; ring,
    show ε 1 + 2 * ε 2 + 3 * ε 3 = 3 * ν 1 by dsimp only [ν]; rw [hν₁]; ring,
    show 3 * ν 0 * (3 * ν 1) = 3 * (3 * ν 0 * ν 1) by ring,
    mul_div_mul_left _ _ (by norm_num : (3 : ℝ) ≠ 0)]

/-- Blow-down identity $\mathbb{V}_{A_2}^{\mathrm{mes.}}(\mu, \nu)
  = \frac{1}{3} \mathbb{V}_{\mathbb{C}^2}(\mu, \nu)$ on `complexSpaceCharge 2`. -/
theorem genFun_a2_mesonicLambda_eq_one_third_complexSpace {η : Fin 2 → ℝ} (hη₀ : 0 < η 0)
    (hη₁ : 0 < η 1) (μ : Fin 2 → ℝ) {ε : Fin 4 → ℝ} (h₁ : 3 * ε 0 + 2 * ε 1 + ε 2 ≠ 0)
    (h₂ : 2 * ε 0 + ε 1 - ε 3 ≠ 0) (h₃ : ε 0 - ε 2 - 2 * ε 3 ≠ 0)
    (h₄ : ε 1 + 2 * ε 2 + 3 * ε 3 ≠ 0) :
    equivariantIntersectionGenFun a2Charge η (mesonicLambda a2FanMatrix μ) ε =
      (1 / 3 : ℝ) * equivariantIntersectionGenFun (complexSpaceCharge 2) ![] μ
        (effectiveEquivParam a2FanMatrix ε) := by
  rw [genFun_a2_mesonicLambda hη₀ hη₁ μ h₁ h₂ h₃ h₄, equivariantIntersectionGenFun_def,
    jkResidue_rank_zero]
  simp only [equivChernRoot_zero_phi, Fin.sum_univ_two, Fin.prod_univ_two]; ring

/-! ### 2. Section 4.5: Local $\mathbb{P}^1 \times \mathbb{P}^1$ ($K_{F_0}$) -/

/-- Charge matrix $Q = \begin{pmatrix} 1 & 1 & 0 & 0 & -2 \\ 0 & 0 & 1 & 1 & -2 \end{pmatrix}$ of
$X = K_{F_0}$, the canonical bundle over $\mathbb{P}^1 \times \mathbb{P}^1$. -/
def localP1xP1Charge : Matrix (Fin 2) (Fin 5) ℝ := Matrix.of ![![1, 1, 0, 0, -2], ![0, 0, 1, 1, -2]]
theorem localP1xP1Charge_def :
    localP1xP1Charge = Matrix.of ![![1, 1, 0, 0, -2], ![0, 0, 1, 1, -2]] := rfl

/-- The charge matrix of local $\mathbb{P}^1 \times \mathbb{P}^1$ satisfies `IsCalabiYauCharge`. -/
theorem isCalabiYauCharge_localP1xP1Charge : IsCalabiYauCharge localP1xP1Charge := by
  rw [isCalabiYauCharge_iff, Fin.forall_fin_two]; norm_num [localP1xP1Charge, Fin.sum_univ_five]

/-- Positive-chamber Jeffrey–Kirwan poles `{0, 2}`, `{0, 3}`, `{1, 2}`, `{1, 3}` of
`localP1xP1Charge`. -/
theorem jkPoles_localP1xP1Charge {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1) :
    jkPoles localP1xP1Charge η = {{0, 2}, {0, 3}, {1, 2}, {1, 3}} := by
  ext I; refine ⟨fun hI ↦ ?_, fun hI ↦ ?_⟩
  · obtain ⟨i, j, hij, rfl, hJK⟩ := (mem_jkPoles_rank_two_iff localP1xP1Charge η I).mp hI
    simp only [mem_insert, mem_singleton]; fin_cases i <;> fin_cases j <;> try (simp at hij; done)
    all_goals
      rw [isJKPole_pair_iff localP1xP1Charge η (by decide)] at hJK; dsimp [localP1xP1Charge] at hJK
      first
      | (simp; done)
      | (exfalso; norm_num at hJK; done)
      | (exfalso; rcases hJK with ⟨_, hp0, hp1⟩; ring_nf at hp0 hp1; linarith)
  · simp only [mem_insert, mem_singleton] at hI; rcases hI with rfl | rfl | rfl | rfl <;>
      exact mem_jkPoles_iff.mpr ((isJKPole_pair_iff localP1xP1Charge η (by decide)).mpr
        (by dsimp [localP1xP1Charge]; exact ⟨by norm_num, by linarith, by linarith⟩))

/-- Four-pole equivariant volume of local $\mathbb{P}^1 \times \mathbb{P}^1$ when
$\eta_0, \eta_1 > 0$. -/
theorem equivariantVolume_localP1xP1 {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1)
    (t : Fin 2 → ℝ) (ε : Fin 5 → ℝ) : equivariantVolume localP1xP1Charge η t ε =
      Real.exp (-t 0 * ε 0 - t 1 * ε 2) / ((ε 1 - ε 0) * (ε 3 - ε 2) * (ε 4 + 2 * ε 0 + 2 * ε 2)) +
        Real.exp (-t 0 * ε 0 - t 1 * ε 3) /
          ((ε 1 - ε 0) * (ε 2 - ε 3) * (ε 4 + 2 * ε 0 + 2 * ε 3)) +
        Real.exp (-t 0 * ε 1 - t 1 * ε 2) /
          ((ε 0 - ε 1) * (ε 3 - ε 2) * (ε 4 + 2 * ε 1 + 2 * ε 2)) +
        Real.exp (-t 0 * ε 1 - t 1 * ε 3) /
          ((ε 0 - ε 1) * (ε 2 - ε 3) * (ε 4 + 2 * ε 1 + 2 * ε 3)) := by
  rw [equivariantVolume_def, jkResidue_def, jkPoles_localP1xP1Charge hη₀ hη₁,
    sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  iterate 4 rw [poleResidueTerm_id_pair localP1xP1Charge (by decide) rfl rfl rfl rfl]
  rw [show (univ : Finset (Fin 5)) \ {0, 2} = {1, 3, 4} by decide,
    show (univ : Finset (Fin 5)) \ {0, 3} = {1, 2, 4} by decide,
    show (univ : Finset (Fin 5)) \ {1, 2} = {0, 3, 4} by decide,
    show (univ : Finset (Fin 5)) \ {1, 3} = {0, 2, 4} by decide]
  iterate 4 rw [prod_insert (by decide), prod_pair (by decide)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    localP1xP1Charge, Matrix.of_apply]
  simp_rw [show ∀ a b : ℝ, -a * t 0 + -b * t 1 = -t 0 * a - t 1 * b from fun _ _ ↦ by ring]; ring

/-- Explicit $\lambda$-parametrization of $\mathbb{V}_{K_{F_0}}(\lambda, \epsilon)$ when
$\eta_0, \eta_1 > 0$. -/
theorem equivariantIntersectionGenFun_localP1xP1 {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1)
    (lam ε : Fin 5 → ℝ) : equivariantIntersectionGenFun localP1xP1Charge η lam ε =
      Real.exp (lam 1 * (ε 1 - ε 0) + lam 3 * (ε 3 - ε 2) + lam 4 * (ε 4 + 2 * ε 0 + 2 * ε 2)) /
          ((ε 1 - ε 0) * (ε 3 - ε 2) * (ε 4 + 2 * ε 0 + 2 * ε 2)) +
        Real.exp (lam 1 * (ε 1 - ε 0) + lam 2 * (ε 2 - ε 3) + lam 4 * (ε 4 + 2 * ε 0 + 2 * ε 3)) /
          ((ε 1 - ε 0) * (ε 2 - ε 3) * (ε 4 + 2 * ε 0 + 2 * ε 3)) +
        Real.exp (lam 0 * (ε 0 - ε 1) + lam 3 * (ε 3 - ε 2) + lam 4 * (ε 4 + 2 * ε 1 + 2 * ε 2)) /
          ((ε 0 - ε 1) * (ε 3 - ε 2) * (ε 4 + 2 * ε 1 + 2 * ε 2)) +
        Real.exp (lam 0 * (ε 0 - ε 1) + lam 2 * (ε 2 - ε 3) + lam 4 * (ε 4 + 2 * ε 1 + 2 * ε 3)) /
          ((ε 0 - ε 1) * (ε 2 - ε 3) * (ε 4 + 2 * ε 1 + 2 * ε 3)) := by
  rw [← exp_dot_equivariantVolume_eq_genFun, equivariantVolume_localP1xP1 hη₀ hη₁]
  simp only [Fin.sum_univ_five, localP1xP1Charge, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, mul_add, mul_div_assoc', ← Real.exp_add]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_) ?_ <;> (congr 2; ring)

/-- Linear equations characterizing `IsMesonicTwist localP1xP1Charge lam`. -/
theorem isMesonicTwist_localP1xP1Charge_iff (lam : Fin 5 → ℝ) :
    IsMesonicTwist localP1xP1Charge lam ↔
      lam 0 + lam 1 = 2 * lam 4 ∧ lam 2 + lam 3 = 2 * lam 4 := by
  rw [isMesonicTwist_iff, Fin.forall_fin_two]; simp only [localP1xP1Charge, Fin.sum_univ_five,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Collapse of the four-pole mesonic equivariant volume of local $\mathbb{P}^1 \times \mathbb{P}^1$
to a single rational fraction with numerator $8 \sum_{i=1}^5 \epsilon_i$. -/
theorem mesonicEquivVolume_localP1xP1 {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1)
    {ε : Fin 5 → ℝ} (h₁₀ : ε 1 - ε 0 ≠ 0) (h₃₂ : ε 3 - ε 2 ≠ 0)
    (h₀₂ : 2 * (ε 0 + ε 2) + ε 4 ≠ 0) (h₀₃ : 2 * (ε 0 + ε 3) + ε 4 ≠ 0)
    (h₁₂ : 2 * (ε 1 + ε 2) + ε 4 ≠ 0) (h₁₃ : 2 * (ε 1 + ε 3) + ε 4 ≠ 0) :
    mesonicEquivVolume localP1xP1Charge η ε =
      8 * (∑ i : Fin 5, ε i) / ((2 * (ε 0 + ε 2) + ε 4) * (2 * (ε 0 + ε 3) + ε 4) *
        (2 * (ε 1 + ε 2) + ε 4) * (2 * (ε 1 + ε 3) + ε 4)) := by
  rw [mesonicEquivVolume_def, equivariantVolume_localP1xP1 hη₀ hη₁]
  simp only [Pi.zero_apply, neg_zero, zero_mul, sub_zero, Real.exp_zero, Fin.sum_univ_five]
  rw [show ε 0 - ε 1 = -(ε 1 - ε 0) by ring, show ε 2 - ε 3 = -(ε 3 - ε 2) by ring]
  simp_rw [show ∀ x y : ℝ, ε 4 + 2 * x + 2 * y = 2 * (x + y) + ε 4 from fun _ _ ↦ by ring]
  generalize hX : ε 1 - ε 0 = X at h₁₀ ⊢; generalize hY : ε 3 - ε 2 = Y at h₃₂ ⊢
  generalize hA : 2 * (ε 0 + ε 2) + ε 4 = A at h₀₂ ⊢
  generalize hB : 2 * (ε 0 + ε 3) + ε 4 = B at h₀₃ ⊢
  generalize hC : 2 * (ε 1 + ε 2) + ε 4 = C at h₁₂ ⊢
  generalize hD : 2 * (ε 1 + ε 3) + ε 4 = D at h₁₃ ⊢
  field_simp [h₁₀, h₃₂, h₀₂, h₀₃, h₁₂, h₁₃]; subst hX hY hA hB hC hD; ring

/-- Mesonic collapse of $\mathbb{V}_{K_{F_0}}(\lambda_{\mathrm{mes.}}, \epsilon)$ with true
numerator $8 \exp(\sum_i \epsilon_i \lambda_{\mathrm{mes.}}^i) \sum_{i=1}^5 \epsilon_i$. -/
theorem genFun_localP1xP1_of_isMesonicTwist {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1)
    {lamMes ε : Fin 5 → ℝ} (hlam : IsMesonicTwist localP1xP1Charge lamMes)
    (h₁₀ : ε 1 - ε 0 ≠ 0) (h₃₂ : ε 3 - ε 2 ≠ 0) (h₀₂ : 2 * (ε 0 + ε 2) + ε 4 ≠ 0)
    (h₀₃ : 2 * (ε 0 + ε 3) + ε 4 ≠ 0) (h₁₂ : 2 * (ε 1 + ε 2) + ε 4 ≠ 0)
    (h₁₃ : 2 * (ε 1 + ε 3) + ε 4 ≠ 0) :
    equivariantIntersectionGenFun localP1xP1Charge η lamMes ε =
      8 * Real.exp (∑ i : Fin 5, ε i * lamMes i) * (∑ i : Fin 5, ε i) /
        ((2 * (ε 0 + ε 2) + ε 4) * (2 * (ε 0 + ε 3) + ε 4) *
          (2 * (ε 1 + ε 2) + ε 4) * (2 * (ε 1 + ε 3) + ε 4)) := by
  rw [genFun_of_isMesonicTwist η hlam ε,
    mesonicEquivVolume_localP1xP1 hη₀ hη₁ h₁₀ h₃₂ h₀₂ h₀₃ h₁₂ h₁₃]; ring

/-- Regular counterexample witness $\eta = (1, 1)$, $\lambda_{\mathrm{mes.}} = 0$,
$\epsilon = (1, 2, 1, 2, 0)$ showing `mesonicEquivVolume` equals $\frac{1}{24} \ne 0$ whereas the
literal numerator $\sum_{i=1}^5 \epsilon_5$ vanishes. -/
theorem localP1xP1_mesonic_literal_index_typo_counterexample :
    let η : Fin 2 → ℝ := ![1, 1]
    let ε : Fin 5 → ℝ := ![1, 2, 1, 2, 0]
    IsRegularEquivParam localP1xP1Charge η ε ∧ IsMesonicTwist localP1xP1Charge 0 ∧
      mesonicEquivVolume localP1xP1Charge η ε = 1 / 24 ∧
      equivariantIntersectionGenFun localP1xP1Charge η 0 ε = 1 / 24 ∧ (∑ _i : Fin 5, ε 4) = 0 ∧
      mesonicEquivVolume localP1xP1Charge η ε ≠ 8 * (∑ _i : Fin 5, ε 4) /
        ((2 * (ε 0 + ε 2) + ε 4) * (2 * (ε 0 + ε 3) + ε 4) *
          (2 * (ε 1 + ε 2) + ε 4) * (2 * (ε 1 + ε 3) + ε 4)) := by
  dsimp only
  have hreg : IsRegularEquivParam localP1xP1Charge ![1, 1] ![1, 2, 1, 2, 0] := by
    rw [isRegularEquivParam_iff, jkPoles_localP1xP1Charge (by norm_num) (by norm_num)]
    intro I hI hcard j hj; simp only [mem_insert, mem_singleton] at hI
    rcases hI with rfl | rfl | rfl | rfl
    all_goals
      obtain rfl : hcard = card_pair (by decide) := Subsingleton.elim _ _
      rw [polePoint_pair localP1xP1Charge (by decide) _ (by norm_num [localP1xP1Charge])]
      fin_cases j <;> simp at hj ⊢ <;>
        norm_num [equivChernRoot_def, Fin.sum_univ_two, localP1xP1Charge]
  have hmes : IsMesonicTwist localP1xP1Charge 0 :=
    (isMesonicTwist_localP1xP1Charge_iff 0).mpr ⟨by norm_num, by norm_num⟩
  have hvol : mesonicEquivVolume localP1xP1Charge ![1, 1] ![1, 2, 1, 2, 0] = 1 / 24 := by
    rw [mesonicEquivVolume_localP1xP1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num [Fin.sum_univ_five]
  refine ⟨hreg, hmes, hvol, by rw [genFun_of_isMesonicTwist _ hmes, hvol]; norm_num,
    by norm_num, ?_⟩; rw [hvol]; norm_num

/-- Toric fan matrix $v$ of local $\mathbb{P}^1 \times \mathbb{P}^1$. -/
def localP1xP1FanMatrix : Matrix (Fin 5) (Fin 3) ℝ :=
  Matrix.of ![![1, 1, 1], ![1, 0, 0], ![1, 1, 0], ![1, 0, 1], ![1, 1 / 2, 1 / 2]]
theorem localP1xP1FanMatrix_def : localP1xP1FanMatrix =
    Matrix.of ![![1, 1, 1], ![1, 0, 0], ![1, 1, 0], ![1, 0, 1], ![1, 1 / 2, 1 / 2]] := rfl

/-- The columns of `localP1xP1FanMatrix` lie in the kernel of `localP1xP1Charge`. -/
theorem isFanCokernel_localP1xP1FanMatrix : IsFanCokernel localP1xP1Charge localP1xP1FanMatrix := by
  rw [isFanCokernel_iff]; intro a α; fin_cases a <;> fin_cases α <;>
    norm_num [localP1xP1Charge, localP1xP1FanMatrix, Fin.sum_univ_five]

/-- Coordinate formulas for `effectiveEquivParam localP1xP1FanMatrix ε`. -/
theorem effectiveEquivParam_localP1xP1FanMatrix (ε : Fin 5 → ℝ) :
    effectiveEquivParam localP1xP1FanMatrix ε 0 = ∑ i : Fin 5, ε i ∧
      effectiveEquivParam localP1xP1FanMatrix ε 1 = ε 0 + ε 2 + (1 / 2 : ℝ) * ε 4 ∧
      effectiveEquivParam localP1xP1FanMatrix ε 2 = ε 0 + ε 3 + (1 / 2 : ℝ) * ε 4 := by
  simp only [effectiveEquivParam_apply, Fin.sum_univ_five, localP1xP1FanMatrix, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; exact ⟨by ring, by ring, by ring⟩

/-- Reduced $(\mu, \nu)$ formula for $\mathbb{V}_{K_{F_0}}^{\mathrm{mes.}}(\mu, \nu)$. -/
theorem genFun_localP1xP1_mesonicLambda {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1)
    (μ : Fin 3 → ℝ) {ε : Fin 5 → ℝ} (h₁₀ : ε 1 - ε 0 ≠ 0) (h₃₂ : ε 3 - ε 2 ≠ 0)
    (h₀₂ : 2 * (ε 0 + ε 2) + ε 4 ≠ 0) (h₀₃ : 2 * (ε 0 + ε 3) + ε 4 ≠ 0)
    (h₁₂ : 2 * (ε 1 + ε 2) + ε 4 ≠ 0) (h₁₃ : 2 * (ε 1 + ε 3) + ε 4 ≠ 0) :
    equivariantIntersectionGenFun localP1xP1Charge η (mesonicLambda localP1xP1FanMatrix μ) ε =
      let ν := effectiveEquivParam localP1xP1FanMatrix ε
      Real.exp (∑ α : Fin 3, ν α * μ α) * ν 0 / (2 * ν 1 * ν 2 * (ν 0 - ν 1) * (ν 0 - ν 2)) := by
  let ν := effectiveEquivParam localP1xP1FanMatrix ε
  change _ = Real.exp (∑ α : Fin 3, ν α * μ α) * ν 0 / (2 * ν 1 * ν 2 * (ν 0 - ν 1) * (ν 0 - ν 2))
  rw [genFun_localP1xP1_of_isMesonicTwist hη₀ hη₁
      (isMesonicTwist_mesonicLambda isFanCokernel_localP1xP1FanMatrix μ)
      h₁₀ h₃₂ h₀₂ h₀₃ h₁₂ h₁₃, sum_eps_mul_mesonicLambda]
  obtain ⟨hν₀, hν₁, hν₂⟩ := effectiveEquivParam_localP1xP1FanMatrix ε
  rw [show (∑ i : Fin 5, ε i) = ν 0 from hν₀.symm,
    show 2 * (ε 0 + ε 2) + ε 4 = 2 * ν 1 by dsimp only [ν]; rw [hν₁]; ring,
    show 2 * (ε 0 + ε 3) + ε 4 = 2 * ν 2 by dsimp only [ν]; rw [hν₂]; ring,
    show 2 * (ε 1 + ε 2) + ε 4 = 2 * (ν 0 - ν 2) by
      dsimp only [ν]; rw [hν₀, hν₂, Fin.sum_univ_five]; ring,
    show 2 * (ε 1 + ε 3) + ε 4 = 2 * (ν 0 - ν 1) by
      dsimp only [ν]; rw [hν₀, hν₁, Fin.sum_univ_five]; ring,
    show 8 * Real.exp (∑ α, ν α * μ α) * ν 0 = 8 * (Real.exp (∑ α, ν α * μ α) * ν 0) by ring,
    show 2 * ν 1 * (2 * ν 2) * (2 * (ν 0 - ν 2)) * (2 * (ν 0 - ν 1)) =
      8 * (2 * ν 1 * ν 2 * (ν 0 - ν 1) * (ν 0 - ν 2)) by ring,
    mul_div_mul_left _ _ (by norm_num : (8 : ℝ) ≠ 0)]

/-! ### 3. Section 4.6: Cone over $Q^{1,1,1}$ -/

/-- Charge matrix $Q$ defining $\mathcal{O}(-1,-1)^{\oplus 2} \to \mathbb{P}^1 \times \mathbb{P}^1$,
the resolution of the cone over $Q^{1,1,1}$. -/
def q111Charge : Matrix (Fin 2) (Fin 6) ℝ :=
  Matrix.of ![![1, 1, 0, 0, -1, -1], ![0, 0, 1, 1, -1, -1]]
theorem q111Charge_def :
    q111Charge = Matrix.of ![![1, 1, 0, 0, -1, -1], ![0, 0, 1, 1, -1, -1]] := rfl

/-- The $Q^{1,1,1}$ resolution charge matrix satisfies `IsCalabiYauCharge`. -/
theorem isCalabiYauCharge_q111Charge : IsCalabiYauCharge q111Charge := by
  rw [isCalabiYauCharge_iff]; intro a; fin_cases a <;> simp [q111Charge, Fin.sum_univ_six]

/-- Positive-chamber Jeffrey–Kirwan poles `{0, 2}`, `{0, 3}`, `{1, 2}`, `{1, 3}` of `q111Charge`. -/
theorem jkPoles_q111Charge {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1) :
    jkPoles q111Charge η = {{0, 2}, {0, 3}, {1, 2}, {1, 3}} := by
  ext I; refine ⟨fun hI ↦ ?_, fun hI ↦ ?_⟩
  · obtain ⟨i, j, hij, rfl, hJK⟩ := (mem_jkPoles_rank_two_iff q111Charge η I).mp hI
    simp only [mem_insert, mem_singleton]; fin_cases i <;> fin_cases j <;> try (simp at hij; done)
    all_goals
      rw [isJKPole_pair_iff q111Charge η (by decide)] at hJK; dsimp [q111Charge] at hJK
      first
      | (simp; done)
      | (exfalso; norm_num at hJK; done)
      | (exfalso; rcases hJK with ⟨_, hp0, hp1⟩; ring_nf at hp0 hp1; linarith)
  · simp only [mem_insert, mem_singleton] at hI; rcases hI with rfl | rfl | rfl | rfl <;>
      exact mem_jkPoles_iff.mpr ((isJKPole_pair_iff q111Charge η (by decide)).mpr
        (by dsimp [q111Charge]; exact ⟨by norm_num, by linarith, by linarith⟩))

/-- Four-pole equivariant volume of the $Q^{1,1,1}$ resolution when $\eta_0, \eta_1 > 0$. -/
theorem equivariantVolume_q111 {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1)
    (t : Fin 2 → ℝ) (ε : Fin 6 → ℝ) : equivariantVolume q111Charge η t ε =
      Real.exp (-t 0 * ε 0 - t 1 * ε 2) /
          ((ε 1 - ε 0) * (ε 3 - ε 2) * (ε 4 + ε 0 + ε 2) * (ε 5 + ε 0 + ε 2)) +
        Real.exp (-t 0 * ε 0 - t 1 * ε 3) /
          ((ε 1 - ε 0) * (ε 2 - ε 3) * (ε 4 + ε 0 + ε 3) * (ε 5 + ε 0 + ε 3)) +
        Real.exp (-t 0 * ε 1 - t 1 * ε 2) /
          ((ε 0 - ε 1) * (ε 3 - ε 2) * (ε 4 + ε 1 + ε 2) * (ε 5 + ε 1 + ε 2)) +
        Real.exp (-t 0 * ε 1 - t 1 * ε 3) /
          ((ε 0 - ε 1) * (ε 2 - ε 3) * (ε 4 + ε 1 + ε 3) * (ε 5 + ε 1 + ε 3)) := by
  rw [equivariantVolume_def, jkResidue_def, jkPoles_q111Charge hη₀ hη₁,
    sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  iterate 4 rw [poleResidueTerm_id_pair q111Charge (by decide) rfl rfl rfl rfl]
  rw [show (univ : Finset (Fin 6)) \ {0, 2} = {1, 3, 4, 5} by decide,
    show (univ : Finset (Fin 6)) \ {0, 3} = {1, 2, 4, 5} by decide,
    show (univ : Finset (Fin 6)) \ {1, 2} = {0, 3, 4, 5} by decide,
    show (univ : Finset (Fin 6)) \ {1, 3} = {0, 2, 4, 5} by decide]
  iterate 4 rw [prod_insert (by decide), prod_insert (by decide), prod_pair (by decide)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    q111Charge, Matrix.of_apply]
  simp_rw [show ∀ a b : ℝ, -a * t 0 + -b * t 1 = -t 0 * a - t 1 * b from fun _ _ ↦ by ring]; ring

/-- Explicit $\lambda$-parametrization of the generating function of the $Q^{1,1,1}$ resolution
when $\eta_0, \eta_1 > 0$. -/
theorem equivariantIntersectionGenFun_q111 {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1)
    (lam ε : Fin 6 → ℝ) : equivariantIntersectionGenFun q111Charge η lam ε =
      Real.exp (lam 1 * (ε 1 - ε 0) + lam 3 * (ε 3 - ε 2) + lam 4 * (ε 4 + ε 0 + ε 2) +
          lam 5 * (ε 5 + ε 0 + ε 2)) /
          ((ε 1 - ε 0) * (ε 3 - ε 2) * (ε 4 + ε 0 + ε 2) * (ε 5 + ε 0 + ε 2)) +
        Real.exp (lam 1 * (ε 1 - ε 0) + lam 2 * (ε 2 - ε 3) + lam 4 * (ε 4 + ε 0 + ε 3) +
          lam 5 * (ε 5 + ε 0 + ε 3)) /
          ((ε 1 - ε 0) * (ε 2 - ε 3) * (ε 4 + ε 0 + ε 3) * (ε 5 + ε 0 + ε 3)) +
        Real.exp (lam 0 * (ε 0 - ε 1) + lam 3 * (ε 3 - ε 2) + lam 4 * (ε 4 + ε 1 + ε 2) +
          lam 5 * (ε 5 + ε 1 + ε 2)) /
          ((ε 0 - ε 1) * (ε 3 - ε 2) * (ε 4 + ε 1 + ε 2) * (ε 5 + ε 1 + ε 2)) +
        Real.exp (lam 0 * (ε 0 - ε 1) + lam 2 * (ε 2 - ε 3) + lam 4 * (ε 4 + ε 1 + ε 3) +
          lam 5 * (ε 5 + ε 1 + ε 3)) /
          ((ε 0 - ε 1) * (ε 2 - ε 3) * (ε 4 + ε 1 + ε 3) * (ε 5 + ε 1 + ε 3)) := by
  rw [← exp_dot_equivariantVolume_eq_genFun, equivariantVolume_q111 hη₀ hη₁]
  simp only [Fin.sum_univ_six, q111Charge, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, mul_add, mul_div_assoc', ← Real.exp_add]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_) ?_ <;> (congr 2; ring)

/-- Linear equations characterizing `IsMesonicTwist q111Charge lam`. -/
theorem isMesonicTwist_q111Charge_iff (lam : Fin 6 → ℝ) : IsMesonicTwist q111Charge lam ↔
    lam 0 + lam 1 = lam 4 + lam 5 ∧ lam 2 + lam 3 = lam 4 + lam 5 := by
  rw [isMesonicTwist_iff, Fin.forall_fin_two]; simp only [q111Charge, Fin.sum_univ_six,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Under `IsMesonicTwist q111Charge lamMes`, the generating function of the $Q^{1,1,1}$ resolution
factors as $\exp(\sum_i \epsilon_i \lambda_{\mathrm{mes.}}^i) \mathrm{vol}(0, \epsilon)$. -/
theorem genFun_q111_of_isMesonicTwist (η : Fin 2 → ℝ) {lamMes : Fin 6 → ℝ}
    (hlam : IsMesonicTwist q111Charge lamMes) (ε : Fin 6 → ℝ) :
    equivariantIntersectionGenFun q111Charge η lamMes ε =
      Real.exp (∑ i : Fin 6, ε i * lamMes i) * equivariantVolume q111Charge η 0 ε := by
  rw [genFun_of_isMesonicTwist η hlam ε, mesonicEquivVolume_def]

/-- Six-by-four toric fan matrix $v$ for the resolution of the cone over $Q^{1,1,1}$. -/
def q111FanMatrix : Matrix (Fin 6) (Fin 4) ℝ :=
  Matrix.of ![![1, 1, 1, 1], ![1, 0, 0, 0], ![1, 1, 0, 1], ![1, 0, 1, 0], ![1, 1, 1, 0],
    ![1, 0, 0, 1]]
theorem q111FanMatrix_def : q111FanMatrix =
    Matrix.of ![![1, 1, 1, 1], ![1, 0, 0, 0], ![1, 1, 0, 1], ![1, 0, 1, 0], ![1, 1, 1, 0],
      ![1, 0, 0, 1]] := rfl

/-- The four columns of `q111FanMatrix` lie in the kernel of `q111Charge`. -/
theorem isFanCokernel_q111FanMatrix : IsFanCokernel q111Charge q111FanMatrix := by
  rw [isFanCokernel_iff]
  intro a α; fin_cases a <;> fin_cases α <;> simp [q111Charge, q111FanMatrix, Fin.sum_univ_six]

/-- The four columns of `q111FanMatrix` are linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_q111FanMatrix_col : LinearIndependent ℝ q111FanMatrix.col := by
  rw [Fintype.linearIndependent_iff]; intro c hc α; have h1 := congrFun hc 1
  have h3 := congrFun hc 3; have h4 := congrFun hc 4; have h5 := congrFun hc 5
  simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Matrix.col_apply,
    q111FanMatrix, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h1 h3 h4 h5
  fin_cases α <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> linarith

/-- The four columns of `q111FanMatrix` form a basis of the mesonic kernel of `q111Charge`:
`IsMesonicTwist q111Charge lam` holds iff `lam = mesonicLambda q111FanMatrix μ` for a unique `μ`. -/
theorem isMesonicTwist_q111Charge_iff_exists_mesonicLambda (lam : Fin 6 → ℝ) :
    IsMesonicTwist q111Charge lam ↔ ∃! μ : Fin 4 → ℝ, lam = mesonicLambda q111FanMatrix μ := by
  refine ⟨fun hlam ↦ ?_, fun ⟨μ, hμ, _⟩ ↦ hμ ▸ isMesonicTwist_mesonicLambda
    isFanCokernel_q111FanMatrix μ⟩
  obtain ⟨h01, h23⟩ := (isMesonicTwist_q111Charge_iff lam).mp hlam
  let μ₀ : Fin 4 → ℝ := ![lam 1, lam 4 - lam 3, lam 3 - lam 1, lam 5 - lam 1]
  have hμ₀ : lam = mesonicLambda q111FanMatrix μ₀ := by
    ext i; fin_cases i <;> simp only [μ₀, mesonicLambda_apply, q111FanMatrix, Fin.sum_univ_four,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk] <;> linarith
  refine ⟨μ₀, hμ₀, fun μ' hμ' ↦ funext (Fintype.linearIndependent_iffₛ.mp
    linearIndependent_q111FanMatrix_col μ' μ₀ ?_)⟩
  ext i; simpa [mesonicLambda_apply, Fin.sum_univ_four, mul_comm] using
    congrFun (hμ'.symm.trans hμ₀) i

end Papers.arxiv_2502_20444
