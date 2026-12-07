module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijie Lin, "On the 1-leg Donaldson-Thomas
   $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex", arXiv:2512.24196, https://arxiv.org/abs/2512.24196.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24196.AntidiagInfiniteOps
public import Papers.arxiv_2512_24196.AntidiagExchange

/-!
# Antidiagonal $E_-$-Move Laws (Lemmas 4.20–4.22)

Formalization of the $E_-$-commutation lemmas of Section 4.2 (lines 2373–2435) of Yijie Lin,
*"On the 1-leg Donaldson-Thomas $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex"*
(`arXiv:2512.24196v2`), proved under standard Lean axioms:

1. **Lemma 4.20**: converting $\Gamma_-(1)$ to $\Gamma'_-(1)$
   across an even-length middle chain (`lemma4_20_antidiag_E_move_4`).
2. **Lemma 4.21**: commuting $\prod_{i=0}^\infty E_-(x\sqrt{q^i})$
   across even- and odd-length middle chains (`lemma4_21_antidiag_E_move_5_part1`,
   `lemma4_21_antidiag_E_move_5_part2`).
3. **Lemma 4.22**: eigenvalue action of
   $\prod_{i=0}^\infty E_-(x\sqrt{q^i})$ on the infinite left tail
   (`lemma4_22_antidiag_E_move_6_part1`, `lemma4_22_antidiag_E_move_6_part2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_24196

open MvPowerSeries AlgebraicGeometry
open scoped BigOperators

section AntidiagEMinusMoves

private lemma isWeightGradedKet_opEMinus {x : PSHalf} (hx : constantCoeff x = 0)
    {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    IsWeightGradedKet (opEMinus x Ψ) :=
  (isWeightGradedKet_raising_ops hx hΨ).2.2

private lemma coeff_mul_both {a₁ a₂ b₁ b₂ : PSHalf} {N : ℕ} {d : HalfIdx →₀ ℕ}
    (ha : ∀ r : HalfIdx →₀ ℕ, r.degree < N → coeff r a₁ = coeff r a₂)
    (hb : ∀ r : HalfIdx →₀ ℕ, r.degree < N → coeff r b₁ = coeff r b₂) (hd : d.degree < N) :
    coeff d (a₁ * b₁) = coeff d (a₂ * b₂) :=
  (coeff_mul_eq_of_eq_below' (a := 0) (fun _ h ↦ by omega) hb (by omega)).trans <| by
    rw [mul_comm a₁, mul_comm a₂]
    exact coeff_mul_eq_of_eq_below' (a := 0) (fun _ h ↦ by omega) ha (by omega)

theorem midStep2_opEMinus {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) (p₁ : Bool) {x : PSHalf}
    (hx : constantCoeff x = 0) {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    midStep2 qHalf z₁ z₂ z₃ z₄ p₁ false (opEMinus x Ψ) =
      (1 - x ^ 2)⁻¹ • opEMinus (x * sqrtQProd) (midStep2 qHalf z₁ z₂ z₃ z₄ p₁ false Ψ) := by
  have hx34 : constantCoeff (x * (sHalf z₃ * sHalf z₄)) = 0 := by simp [hx]
  have hs : x * (sHalf z₃ * sHalf z₄) * (sHalf z₁ * sHalf z₂) = x * sqrtQProd := by
    rw [← sHalf_perm_prod hperm]; ring
  simp only [midStep2_def, Function.comp_apply, checkerStep_pos_false_opEMinus hx z₃ z₄ hΨ,
    checkerStep_qHalf_smul z₁ z₂ p₁ (-1) _
      (isWeightGradedKet_opEMinus hx34 (isWeightGradedKet_checkerStep_qHalf _ _ _ _ _)),
    checkerStep_neg_opEMinus, hs]

theorem midStep2_false_true_opEMinus {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) {x : PSHalf}
    (hx : constantCoeff x = 0) {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    midStep2 qHalf z₁ z₂ z₃ z₄ false true (opEMinus x Ψ) =
      (1 - x ^ 2) • opEMinus (x * sqrtQProd) (midStep2 qHalf z₁ z₂ z₃ z₄ false true Ψ) := by
  have hx34 : constantCoeff (x * (sHalf z₃ * sHalf z₄)) = 0 := by simp [hx]
  have hs : x * (sHalf z₃ * sHalf z₄) * (sHalf z₁ * sHalf z₂) = x * sqrtQProd := by
    rw [← sHalf_perm_prod hperm]; ring
  simp only [midStep2_def, Function.comp_apply, checkerStep_pos_true_opEMinus hx z₃ z₄ hΨ,
    checkerStep_qHalf_smul z₁ z₂ false (-1) _
      (isWeightGradedKet_opEMinus hx34 (isWeightGradedKet_checkerStep_qHalf _ _ _ _ _)),
    checkerStep_neg_opEMinus, hs]

/-- **Lemma 4.20 (`\label{antidiag-E-move-4}`, lines 2373–2389)**: for $l \ge 1$, converting all
$\Gamma_-(1)$ blocks in an even-length middle chain to $\Gamma'_-(1)$ blocks, producing
$\mathbf{M}_2(q_{z_1} q_{z_2}, q; 2l - 1)$ and $\prod_{i=0}^{2l-1} E_-(\sqrt{q_{z_1}q_{z_2}q^i})$.
-/
theorem lemma4_20_antidiag_E_move_4 {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) {l : ℕ} (hl : 1 ≤ l)
    {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    midChain qHalf z₁ z₂ z₃ z₄ false false l 0 Ψ =
        aux2FinProd (qHalf z₁ * qHalf z₂) qProdHalf (2 * l - 1) •
          opEMinusTailPartial (sHalf z₁ * sHalf z₂) sqrtQProd (2 * l)
            (midChain qHalf z₁ z₂ z₃ z₄ true false l 0 Ψ) ∧
      algebraMap PSHalf FSHalf (aux2FinProd (qHalf z₁ * qHalf z₂) qProdHalf (2 * l - 1)) =
        macMahonAux2 (qF z₁ * qF z₂) qProdF (2 * l - 1 : ℕ) := by
  have hperm' : ({z₂, z₁, z₄, z₃} : Finset Z2Z2) = Finset.univ := by
    rw [← hperm]; ext g; simp [or_comm, or_left_comm]
  have hpush_part : ∀ (a b c d : Z2Z2), ({a, b, c, d} : Finset Z2Z2) = Finset.univ →
      ∀ M x Φ, constantCoeff x = 0 → IsWeightGradedKet Φ →
      midStep2 qHalf a b c d false false (opEMinusTailPartial x sqrtQProd M Φ) =
        (∏ i ∈ Finset.range M, (1 - x ^ 2 * qProdHalf ^ i)⁻¹) •
          opEMinusTailPartial (x * sqrtQProd) sqrtQProd M
            (midStep2 qHalf a b c d false false Φ) := fun a b c d hp M ↦ by
    induction M with
    | zero => intro x Φ _ _; simp [opEMinusTailPartial_zero]
    | succ M ih =>
      intro x Φ hx hΦ
      rw [opEMinusTailPartial_succ,
        midStep2_opEMinus hp false hx
          (isWeightGradedKet_opEMinusTailPartial _ (by simp [hx]) M hΦ),
        ih (x * sqrtQProd) Φ (by simp [hx]) hΦ, map_smul, smul_smul, opEMinusTailPartial_succ,
        Finset.prod_range_succ', pow_zero, mul_one]
      have hprod : (∏ i ∈ Finset.range M, (1 - (x * sqrtQProd) ^ 2 * qProdHalf ^ i)⁻¹) =
          ∏ i ∈ Finset.range M, (1 - x ^ 2 * qProdHalf ^ (i + 1))⁻¹ := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have harg : (x * sqrtQProd) ^ 2 * qProdHalf ^ i = x ^ 2 * qProdHalf ^ (i + 1) := by
          rw [mul_pow, sqrtQProd_sq, pow_succ']; ring
        rw [harg]
      rw [hprod, mul_comm (1 - x ^ 2)⁻¹]
  have hstep_pull (a b c d : Z2Z2) (hp : ({a, b, c, d} : Finset Z2Z2) = Finset.univ)
      (hpair : sHalf a * sHalf b = sHalf z₁ * sHalf z₂) (M : ℕ) (Φ) (hΦ : IsWeightGradedKet Φ) :
      midStep2 qHalf a b c d false false
          (opEMinusTailPartial (sHalf z₁ * sHalf z₂) sqrtQProd M Φ) =
        (∏ i ∈ Finset.range M, (1 - (qHalf z₁ * qHalf z₂) * qProdHalf ^ i)⁻¹) •
          opEMinusTailPartial (sHalf z₁ * sHalf z₂) sqrtQProd (M + 1)
            (midStep2 qHalf a b c d true false Φ) := by
    rw [hpush_part a b c d hp M (sHalf z₁ * sHalf z₂) Φ (by simp) hΦ]
    have hconv : midStep2 qHalf a b c d false false Φ =
        opEMinus (sHalf z₁ * sHalf z₂) (midStep2 qHalf a b c d true false Φ) := by
      simp only [midStep2_def, Function.comp_apply, checkerStep_neg_false_eq_opEMinus_true a b,
        hpair]
    rw [hconv, opEMinusTailPartial_comm_opEMinus, ← opEMinusTailPartial_succ]
    refine congrArg (· • _) (Finset.prod_congr rfl fun i _ ↦ ?_)
    rw [mul_pow, ← qHalf_eq_sHalf_sq, ← qHalf_eq_sHalf_sq]
  refine ⟨?_, ?_⟩
  · obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
    induction n with
    | zero =>
      rw [midChain_succ, midBlock4_def, Function.comp_apply]
      simp only [midChain_def, Function.iterate_zero_apply, ↓reduceIte]
      have h0 := hstep_pull z₂ z₁ z₄ z₃ hperm' (mul_comm _ _) 0 Ψ hΨ
      simp only [opEMinusTailPartial_zero, Finset.range_zero, Finset.prod_empty, one_smul] at h0
      rw [h0, hstep_pull z₁ z₂ z₃ z₄ hperm rfl 1 _ (isWeightGradedKet_midStep2 _ _ _ _ _ _ _)]
      simp [aux2FinProd_def, midBlock4_def]
    | succ n ih =>
      have hwgC := isWeightGradedKet_midChain z₁ z₂ z₃ z₄ true false (n + 1) 0 hΨ
      rw [midChain_succ, midBlock4_def, Function.comp_apply, ih (by omega),
        midStep2_smul z₂ z₁ z₄ z₃ false false _
          (isWeightGradedKet_opEMinusTailPartial _ (by simp) _ hwgC),
        midStep2_smul z₁ z₂ z₃ z₄ false false _ (isWeightGradedKet_midStep2 _ _ _ _ _ _ _),
        hstep_pull z₂ z₁ z₄ z₃ hperm' (mul_comm _ _) (2 * (n + 1)) _ hwgC,
        midStep2_smul z₁ z₂ z₃ z₄ false false _
          (isWeightGradedKet_opEMinusTailPartial _ (by simp) _
            (isWeightGradedKet_midStep2 _ _ _ _ _ _ _)),
        hstep_pull z₁ z₂ z₃ z₄ hperm rfl (2 * (n + 1) + 1) _
          (isWeightGradedKet_midStep2 _ _ _ _ _ _ _),
        smul_smul, smul_smul]
      refine congrArg₂ HSMul.hSMul ?_ ?_
      · rw [show 2 * (n + 1 + 1) - 1 = (2 * (n + 1) - 1) + 1 + 1 by omega,
          aux2FinProd_succ, aux2FinProd_succ,
          show 2 * (n + 1) - 1 + 1 = 2 * (n + 1) by omega, mul_assoc]
      · have hmc : midChain qHalf z₁ z₂ z₃ z₄ true false (n + 1 + 1) 0 Ψ =
            midStep2 qHalf z₁ z₂ z₃ z₄ true false (midStep2 qHalf z₂ z₁ z₄ z₃ true false
              (midChain qHalf z₁ z₂ z₃ z₄ true false (n + 1) 0 Ψ)) := by
          rw [midChain_succ, midBlock4_def, Function.comp_apply]
        rw [hmc, show 2 * (n + 1) + 1 + 1 = 2 * (n + 1 + 1) by omega]
  · have hqne : algebraMap PSHalf FSHalf qProdHalf ≠ 0 := by rw [← qProdF_def]; exact qProdF_ne_zero
    simpa only [map_mul, ← qF_def, ← qProdF_def] using
      algebraMap_aux2FinProd (w := qHalf z₁ * qHalf z₂) (q₀ := qProdHalf)
        (by simp) constantCoeff_qProdHalf hqne (2 * l - 1)

theorem midStep2_true_false_infOpEMinus {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) {x : PSHalf}
    (hx : constantCoeff x = 0) {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    midStep2 qHalf z₁ z₂ z₃ z₄ true false (infOpEMinus x sqrtQProd Ψ) =
      (qPoch0 (x ^ 2) qProdHalf)⁻¹ •
        infOpEMinus (x * sqrtQProd) sqrtQProd (midStep2 qHalf z₁ z₂ z₃ z₄ true false Ψ) := by
  have hpart : ∀ N y, constantCoeff y = 0 →
      midStep2 qHalf z₁ z₂ z₃ z₄ true false (opEMinusTailPartial y sqrtQProd N Ψ) =
        (∏ m ∈ Finset.range N, (1 - y ^ 2 * qProdHalf ^ m)⁻¹) •
          opEMinusTailPartial (y * sqrtQProd) sqrtQProd N
            (midStep2 qHalf z₁ z₂ z₃ z₄ true false Ψ) := fun N ↦ by
    induction N with
    | zero => intro y _; simp [opEMinusTailPartial_zero]
    | succ N ih =>
      intro y hy
      rw [opEMinusTailPartial_succ,
        midStep2_opEMinus hperm true hy
          (isWeightGradedKet_opEMinusTailPartial _ (by simp [hy]) N hΨ),
        ih (y * sqrtQProd) (by simp [hy]), map_smul, smul_smul, opEMinusTailPartial_succ,
        Finset.prod_range_succ', pow_zero, mul_one]
      have hprod : (∏ m ∈ Finset.range N, (1 - (y * sqrtQProd) ^ 2 * qProdHalf ^ m)⁻¹) =
          ∏ m ∈ Finset.range N, (1 - y ^ 2 * qProdHalf ^ (m + 1))⁻¹ := by
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        have harg : (y * sqrtQProd) ^ 2 * qProdHalf ^ m = y ^ 2 * qProdHalf ^ (m + 1) := by
          rw [mul_pow, sqrtQProd_sq, pow_succ']; ring
        rw [harg]
      rw [hprod, mul_comm (1 - y ^ 2)⁻¹]
  funext μ; ext d; set N := d.degree + 2
  have h1 := ketEqBelow_midStep2 z₁ z₂ z₃ z₄ true false
    (isWeightGradedKet_infOpEMinus hx constantCoeff_sqrtQProd hΨ)
    (isWeightGradedKet_opEMinusTailPartial _ hx N hΨ)
    (fun ξ s hs ↦ coeff_infOpEMinus_eq_of_lt constantCoeff_sqrtQProd Ψ ξ s (by omega))
    μ d (Nat.lt_succ_self d.degree)
  rw [h1, hpart N x hx]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact coeff_mul_both (N := d.degree + 1)
    (fun s hs ↦ (coeff_qPoch0_inv_eq_prod (by simp [hx]) constantCoeff_qProdHalf (M := N)
      (by omega)).symm)
    (fun s hs ↦ (coeff_infOpEMinus_eq_of_lt constantCoeff_sqrtQProd _ μ s (by omega)).symm)
    (Nat.lt_succ_self d.degree)

theorem midStep2_false_true_infOpEMinus {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) {x : PSHalf}
    (hx : constantCoeff x = 0) {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    midStep2 qHalf z₁ z₂ z₃ z₄ false true (infOpEMinus x sqrtQProd Ψ) =
      qPoch0 (x ^ 2) qProdHalf •
        infOpEMinus (x * sqrtQProd) sqrtQProd (midStep2 qHalf z₁ z₂ z₃ z₄ false true Ψ) := by
  have hpart : ∀ N y, constantCoeff y = 0 →
      midStep2 qHalf z₁ z₂ z₃ z₄ false true (opEMinusTailPartial y sqrtQProd N Ψ) =
        (∏ m ∈ Finset.range N, (1 - y ^ 2 * qProdHalf ^ m)) •
          opEMinusTailPartial (y * sqrtQProd) sqrtQProd N
            (midStep2 qHalf z₁ z₂ z₃ z₄ false true Ψ) := fun N ↦ by
    induction N with
    | zero => intro y _; simp [opEMinusTailPartial_zero]
    | succ N ih =>
      intro y hy
      rw [opEMinusTailPartial_succ, midStep2_false_true_opEMinus hperm hy
          (isWeightGradedKet_opEMinusTailPartial _ (by simp [hy]) N hΨ),
        ih (y * sqrtQProd) (by simp [hy]), map_smul, smul_smul, opEMinusTailPartial_succ,
        Finset.prod_range_succ', pow_zero, mul_one]
      have hprod : (∏ m ∈ Finset.range N, (1 - (y * sqrtQProd) ^ 2 * qProdHalf ^ m)) =
          ∏ m ∈ Finset.range N, (1 - y ^ 2 * qProdHalf ^ (m + 1)) := by
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        have harg : (y * sqrtQProd) ^ 2 * qProdHalf ^ m = y ^ 2 * qProdHalf ^ (m + 1) := by
          rw [mul_pow, sqrtQProd_sq, pow_succ']; ring
        rw [harg]
      rw [hprod, mul_comm (1 - y ^ 2)]
  funext μ; ext d; set N := d.degree + 2
  have h1 := ketEqBelow_midStep2 z₁ z₂ z₃ z₄ false true
    (isWeightGradedKet_infOpEMinus hx constantCoeff_sqrtQProd hΨ)
    (isWeightGradedKet_opEMinusTailPartial _ hx N hΨ)
    (fun ξ s hs ↦ coeff_infOpEMinus_eq_of_lt constantCoeff_sqrtQProd Ψ ξ s (by omega))
    μ d (Nat.lt_succ_self d.degree)
  rw [h1, hpart N x hx]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact coeff_mul_both (N := d.degree + 1)
    (fun s hs ↦ (coeff_qPoch0_eq_prod constantCoeff_qProdHalf (M := N) (by omega)).symm)
    (fun s hs ↦ (coeff_infOpEMinus_eq_of_lt constantCoeff_sqrtQProd _ μ s (by omega)).symm)
    (Nat.lt_succ_self d.degree)

/-- **Lemma 4.21, Part 1 (`\label{antidiag-E-move-5}`, lines 2391–2396)**: commuting
$\prod_{i=0}^\infty E_-(x\sqrt{q^i})$ leftward past $l$ four-step $\Gamma'_-(1)/\Gamma_+(1)$
blocks, producing $\mathbf{M}_1(x^2 q^{-1}, q^{2l}, q)$. -/
theorem lemma4_21_antidiag_E_move_5_part1 {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) (l : ℕ) {x : PSHalf}
    (hx : constantCoeff x = 0) {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    let c : PSHalf := ∏ j ∈ Finset.range (2 * l), (qPoch0 (x ^ 2 * qProdHalf ^ j) qProdHalf)⁻¹
    let xF : FSHalf := algebraMap PSHalf FSHalf x
    midChain qHalf z₁ z₂ z₃ z₄ true false l 0 (infOpEMinus x sqrtQProd Ψ) =
        c • infOpEMinus (x * sqrtQProd ^ (2 * l)) sqrtQProd
          (midChain qHalf z₁ z₂ z₃ z₄ true false l 0 Ψ) ∧
      algebraMap PSHalf FSHalf c =
        macMahonAux1 (xF ^ 2 * qProdF⁻¹) (qProdF ^ (2 * l)) qProdF := by
  intro c xF
  have hperm' : ({z₂, z₁, z₄, z₃} : Finset Z2Z2) = Finset.univ := by
    rw [← hperm]; ext g; simp [or_comm, or_left_comm]
  have hblk (y : PSHalf) (hy : constantCoeff y = 0) (Φ) (hΦ : IsWeightGradedKet Φ) :
      midBlock4 qHalf z₁ z₂ z₃ z₄ true false (infOpEMinus y sqrtQProd Φ) =
        ((qPoch0 (y ^ 2) qProdHalf)⁻¹ * (qPoch0 (y ^ 2 * qProdHalf) qProdHalf)⁻¹) •
        infOpEMinus (y * sqrtQProd ^ 2) sqrtQProd
          (midBlock4 qHalf z₁ z₂ z₃ z₄ true false Φ) := by
    simp only [midBlock4_def, Function.comp_apply]
    rw [midStep2_true_false_infOpEMinus hperm' hy hΦ,
      midStep2_smul z₁ z₂ z₃ z₄ true false _
        (isWeightGradedKet_infOpEMinus (by simp [hy]) constantCoeff_sqrtQProd
          (isWeightGradedKet_midStep2 _ _ _ _ _ _ _)),
      midStep2_true_false_infOpEMinus hperm (by simp [hy])
        (isWeightGradedKet_midStep2 _ _ _ _ _ _ _),
      smul_smul]
    have h1 : (y * sqrtQProd) ^ 2 = y ^ 2 * qProdHalf := by rw [mul_pow, sqrtQProd_sq]
    have h2 : y * sqrtQProd * sqrtQProd = y * sqrtQProd ^ 2 := by rw [mul_assoc, sq]
    rw [h1, h2]
  refine ⟨?_, ?_⟩
  · induction l generalizing x with
    | zero => simp [c, midChain_def]
    | succ l ih =>
      rw [midChain_succ, ih hx, midBlock4_smul z₁ z₂ z₃ z₄ true false _
          (isWeightGradedKet_infOpEMinus (by simp [hx]) constantCoeff_sqrtQProd
            (isWeightGradedKet_midChain _ _ _ _ _ _ _ _ hΨ)),
        hblk _ (by simp [hx]) _ (isWeightGradedKet_midChain _ _ _ _ _ _ _ _ hΨ), smul_smul]
      dsimp only [c]
      rw [show 2 * (l + 1) = 2 * l + 1 + 1 by omega, Finset.prod_range_succ, Finset.prod_range_succ]
      refine congrArg₂ HSMul.hSMul ?_ ?_
      · have harg : (x * sqrtQProd ^ (2 * l)) ^ 2 = x ^ 2 * qProdHalf ^ (2 * l) := by
          rw [mul_pow, pow_right_comm, sqrtQProd_sq]
        have harg2 : (x * sqrtQProd ^ (2 * l)) ^ 2 * qProdHalf =
            x ^ 2 * qProdHalf ^ (2 * l + 1) := by
          rw [harg, mul_assoc, ← pow_succ]
        rw [harg2, harg]; ring
      · rw [mul_assoc, ← pow_add, midChain_succ]
  · have hqne : algebraMap PSHalf FSHalf qProdHalf ≠ 0 := by rw [← qProdF_def]; exact qProdF_ne_zero
    simpa only [← qProdF_def] using
      algebraMap_prod_qPoch0_inv_eq_macMahonAux1 (by simp [hx]) constantCoeff_qProdHalf hqne
        (by rw [map_pow, ← qProdF_def, mul_assoc, inv_mul_cancel₀ qProdF_ne_zero, mul_one]) (2 * l)

/-- **Lemma 4.21, Part 2 (`\label{antidiag-E-move-5}`, lines 2398–2402)**: commuting
$\prod_{i=0}^\infty E_-(x\sqrt{q^i})$ leftward past an odd-length $\Gamma_-(1)/\Gamma'_+(1)$
middle chain, producing $\mathbf{M}_1(x^2 q^{-1}, q^{2l+1}, q)^{-1}$. -/
theorem lemma4_21_antidiag_E_move_5_part2 {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) (l : ℕ) {x : PSHalf}
    (hx : constantCoeff x = 0) {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    let c : PSHalf := ∏ j ∈ Finset.range (2 * l + 1), qPoch0 (x ^ 2 * qProdHalf ^ j) qProdHalf
    let xF : FSHalf := algebraMap PSHalf FSHalf x
    midChain qHalf z₁ z₂ z₃ z₄ false true l 1 (infOpEMinus x sqrtQProd Ψ) =
        c • infOpEMinus (x * sqrtQProd ^ (2 * l + 1)) sqrtQProd
          (midChain qHalf z₁ z₂ z₃ z₄ false true l 1 Ψ) ∧
      algebraMap PSHalf FSHalf c =
        (macMahonAux1 (xF ^ 2 * qProdF⁻¹) (qProdF ^ (2 * l + 1)) qProdF)⁻¹ := by
  intro c xF
  have hperm' : ({z₂, z₁, z₄, z₃} : Finset Z2Z2) = Finset.univ := by
    rw [← hperm]; ext g; simp [or_comm, or_left_comm]
  have hblk (y : PSHalf) (hy : constantCoeff y = 0) (Φ) (hΦ : IsWeightGradedKet Φ) :
      midBlock4 qHalf z₁ z₂ z₃ z₄ false true (infOpEMinus y sqrtQProd Φ) =
        (qPoch0 (y ^ 2) qProdHalf * qPoch0 (y ^ 2 * qProdHalf) qProdHalf) •
        infOpEMinus (y * sqrtQProd ^ 2) sqrtQProd
          (midBlock4 qHalf z₁ z₂ z₃ z₄ false true Φ) := by
    simp only [midBlock4_def, Function.comp_apply]
    rw [midStep2_false_true_infOpEMinus hperm' hy hΦ,
      midStep2_smul z₁ z₂ z₃ z₄ false true _
        (isWeightGradedKet_infOpEMinus (by simp [hy]) constantCoeff_sqrtQProd
          (isWeightGradedKet_midStep2 _ _ _ _ _ _ _)),
      midStep2_false_true_infOpEMinus hperm (by simp [hy])
        (isWeightGradedKet_midStep2 _ _ _ _ _ _ _),
      smul_smul]
    have h1 : (y * sqrtQProd) ^ 2 = y ^ 2 * qProdHalf := by rw [mul_pow, sqrtQProd_sq]
    have h2 : y * sqrtQProd * sqrtQProd = y * sqrtQProd ^ 2 := by rw [mul_assoc, sq]
    rw [h1, h2]
  refine ⟨?_, ?_⟩
  · induction l generalizing x with
    | zero =>
      simpa [c, midChain_def] using midStep2_false_true_infOpEMinus hperm hx hΨ
    | succ l ih =>
      rw [midChain_succ, ih hx, midBlock4_smul z₁ z₂ z₃ z₄ false true _
          (isWeightGradedKet_infOpEMinus (by simp [hx]) constantCoeff_sqrtQProd
            (isWeightGradedKet_midChain _ _ _ _ _ _ _ _ hΨ)),
        hblk _ (by simp [hx]) _ (isWeightGradedKet_midChain _ _ _ _ _ _ _ _ hΨ), smul_smul]
      dsimp only [c]
      rw [show 2 * (l + 1) + 1 = (2 * l + 1) + 1 + 1 by omega,
        Finset.prod_range_succ _ (2 * l + 1 + 1), Finset.prod_range_succ _ (2 * l + 1)]
      refine congrArg₂ HSMul.hSMul ?_ ?_
      · have harg : (x * sqrtQProd ^ (2 * l + 1)) ^ 2 = x ^ 2 * qProdHalf ^ (2 * l + 1) := by
          rw [mul_pow, pow_right_comm, sqrtQProd_sq]
        have harg2 : (x * sqrtQProd ^ (2 * l + 1)) ^ 2 * qProdHalf =
            x ^ 2 * qProdHalf ^ (2 * l + 1 + 1) := by
          rw [harg, mul_assoc, ← pow_succ]
        rw [harg2, harg]; ring
      · rw [mul_assoc, ← pow_add, midChain_succ]
  · have hqne : algebraMap PSHalf FSHalf qProdHalf ≠ 0 := by rw [← qProdF_def]; exact qProdF_ne_zero
    simpa only [← qProdF_def] using
      algebraMap_prod_qPoch0_eq_macMahonAux1_inv (by simp [hx]) constantCoeff_qProdHalf hqne
        (by rw [map_pow, ← qProdF_def, mul_assoc, inv_mul_cancel₀ qProdF_ne_zero, mul_one])
        (2 * l + 1)

private lemma infLeftTailBra_pull_infOpEMinus_core
    {L : CompPartFock PSHalf → CompPartFock PSHalf} (hL : IsLoweringBlock L)
    (hLsmul : ∀ (c : PSHalf) Φ, IsWeightGradedKet Φ → L (c • Φ) = c • L Φ)
    (f g : PSHalf → PSHalf) (F G : PSHalf → PSHalf)
    (hstep : ∀ y Φ, constantCoeff y = 0 → IsWeightGradedKet Φ →
      L (infOpEMinus y sqrtQProd Φ) = (f y * g y) • infOpEMinus (y * sqrtQProd) sqrtQProd (L Φ))
    (hF : ∀ x d N, constantCoeff x = 0 → d.degree < N →
      coeff d (∏ j ∈ Finset.range N, f (x * sqrtQProd ^ j)) = coeff d (F x))
    (hG : ∀ x d N, constantCoeff x = 0 → d.degree < N →
      coeff d (∏ j ∈ Finset.range N, g (x * sqrtQProd ^ j)) = coeff d (G x))
    {x : PSHalf} (hx : constantCoeff x = 0) {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    infLeftTailBra (fun _ ↦ L) (infOpEMinus x sqrtQProd Ψ) =
      (F x * G x) * infLeftTailBra (fun _ ↦ L) Ψ := by
  have hwgL : ∀ N, IsWeightGradedKet (leftTailPartialKet (fun _ ↦ L) Ψ N) := fun N ↦ by
    induction N with
    | zero => rw [leftTailPartialKet_zero]; exact hΨ
    | succ N ih => rw [leftTailPartialKet_succ]; exact hL.preserves_weightGraded ih
  have hpart : ∀ N, leftTailPartialKet (fun _ ↦ L) (infOpEMinus x sqrtQProd Ψ) N =
      ((∏ j ∈ Finset.range N, f (x * sqrtQProd ^ j)) *
        (∏ j ∈ Finset.range N, g (x * sqrtQProd ^ j))) •
        infOpEMinus (x * sqrtQProd ^ N) sqrtQProd (leftTailPartialKet (fun _ ↦ L) Ψ N) :=
    fun N ↦ by
      induction N with
      | zero => simp [leftTailPartialKet_zero]
      | succ N ih =>
        have hxN : constantCoeff (x * sqrtQProd ^ N) = 0 := by simp [hx]
        rw [leftTailPartialKet_succ, ih, hLsmul _ _
            (isWeightGradedKet_infOpEMinus hxN constantCoeff_sqrtQProd (hwgL N)),
          hstep _ _ hxN (hwgL N), smul_smul, Finset.prod_range_succ, Finset.prod_range_succ,
          mul_assoc x, ← pow_succ, leftTailPartialKet_succ]
        refine congrArg (· • _) ?_; ring
  ext d; set N := d.degree + 1
  rw [coeff_infLeftTailBra_eq_of_le (fun _ ↦ hL)
      (isWeightGradedKet_infOpEMinus hx constantCoeff_sqrtQProd hΨ) d (N := N) (by omega),
    hpart N]
  simp only [Pi.smul_apply, smul_eq_mul, infOpEMinus_bot constantCoeff_sqrtQProd]
  refine coeff_mul_both (N := N) (fun s hs ↦ ?_)
    (fun s hs ↦ (coeff_infLeftTailBra_eq_of_le (fun _ ↦ hL) hΨ s (N := N) (by omega)).symm)
    (Nat.lt_succ_self d.degree)
  exact coeff_mul_both (N := N) (fun r hr ↦ hF x r N hx hr) (fun r hr ↦ hG x r N hx hr) hs

theorem checkerLeft2_infOpEMinus {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) (p : Bool) {x : PSHalf}
    (hx : constantCoeff x = 0) {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    (checkerStep qHalf z₁ z₂ p 1 ∘ checkerStep qHalf z₃ z₄ (!p) 1) (infOpEMinus x sqrtQProd Ψ) =
      (if p then (qPoch0 (x ^ 2) qProdHalf)⁻¹ * qPoch0 (x ^ 2 * (qHalf z₃ * qHalf z₄)) qProdHalf
        else qPoch0 (x ^ 2) qProdHalf * (qPoch0 (x ^ 2 * (qHalf z₃ * qHalf z₄)) qProdHalf)⁻¹) •
      infOpEMinus (x * sqrtQProd) sqrtQProd
        ((checkerStep qHalf z₁ z₂ p 1 ∘ checkerStep qHalf z₃ z₄ (!p) 1) Ψ) := by
  let L := checkerStep qHalf z₁ z₂ p 1 ∘ checkerStep qHalf z₃ z₄ (!p) 1
  have hL : IsLoweringBlock L := isLoweringBlock_checker2 ..
  have h1 (y : PSHalf) (hy : constantCoeff y = 0) (Φ) (hΦ : IsWeightGradedKet Φ) :
      L (opEMinus y Φ) = (if p then (1 - y ^ 2)⁻¹ * (1 - y ^ 2 * (qHalf z₃ * qHalf z₄))
          else (1 - y ^ 2) * (1 - y ^ 2 * (qHalf z₃ * qHalf z₄))⁻¹) •
        opEMinus (y * sqrtQProd) (L Φ) := by
    have hy34 : constantCoeff (y * (sHalf z₃ * sHalf z₄)) = 0 := by simp [hy]
    have hsq : (y * (sHalf z₃ * sHalf z₄)) ^ 2 = y ^ 2 * (qHalf z₃ * qHalf z₄) := by
      simp only [mul_pow, ← qHalf_eq_sHalf_sq]
    have hs : y * (sHalf z₃ * sHalf z₄) * (sHalf z₁ * sHalf z₂) = y * sqrtQProd := by
      rw [← sHalf_perm_prod hperm]; ring
    cases p
    · simp only [L, Function.comp_apply, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        checkerStep_pos_true_opEMinus hy z₃ z₄ hΦ,
        checkerStep_qHalf_smul z₁ z₂ false 1 _
          (isWeightGradedKet_opEMinus hy34 (isWeightGradedKet_checkerStep_qHalf _ _ _ _ _)),
        checkerStep_pos_false_opEMinus hy34 z₁ z₂
          (isWeightGradedKet_checkerStep_qHalf _ _ _ _ _),
        smul_smul, hsq, hs]
    · simp only [L, Function.comp_apply, Bool.not_true, ↓reduceIte,
        checkerStep_pos_false_opEMinus hy z₃ z₄ hΦ,
        checkerStep_qHalf_smul z₁ z₂ true 1 _
          (isWeightGradedKet_opEMinus hy34 (isWeightGradedKet_checkerStep_qHalf _ _ _ _ _)),
        checkerStep_pos_true_opEMinus hy34 z₁ z₂
          (isWeightGradedKet_checkerStep_qHalf _ _ _ _ _),
        smul_smul, hsq, hs]
  have hpart : ∀ N y, constantCoeff y = 0 → L (opEMinusTailPartial y sqrtQProd N Ψ) =
      ((∏ m ∈ Finset.range N,
          if p then (1 - y ^ 2 * qProdHalf ^ m)⁻¹ else 1 - y ^ 2 * qProdHalf ^ m) *
        (∏ m ∈ Finset.range N, if p then 1 - y ^ 2 * (qHalf z₃ * qHalf z₄) * qProdHalf ^ m
          else (1 - y ^ 2 * (qHalf z₃ * qHalf z₄) * qProdHalf ^ m)⁻¹)) •
        opEMinusTailPartial (y * sqrtQProd) sqrtQProd N (L Ψ) := fun N ↦ by
    induction N with
    | zero => intro y _; simp [opEMinusTailPartial_zero]
    | succ N ih =>
      intro y hy
      rw [opEMinusTailPartial_succ,
        h1 y hy _ (isWeightGradedKet_opEMinusTailPartial _ (by simp [hy]) N hΨ),
        ih (y * sqrtQProd) (by simp [hy]), map_smul, smul_smul, opEMinusTailPartial_succ,
        Finset.prod_range_succ', Finset.prod_range_succ', pow_zero, mul_one]
      refine congrArg (· • _) ?_
      simp only [mul_pow, sqrtQProd_sq]
      have ha : ∀ m, (y ^ 2 * qProdHalf * qProdHalf ^ m) = y ^ 2 * qProdHalf ^ (m + 1) :=
        fun m ↦ by rw [pow_succ']; ring
      have hb : ∀ m, (y ^ 2 * qProdHalf * (qHalf z₃ * qHalf z₄) * qProdHalf ^ m) =
          y ^ 2 * (qHalf z₃ * qHalf z₄) * qProdHalf ^ (m + 1) := fun m ↦ by rw [pow_succ']; ring
      simp_rw [ha, hb]; cases p <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  funext μ; ext d; set N := d.degree + 2
  have hEq := hL.preserves_eq_below (isWeightGradedKet_infOpEMinus hx constantCoeff_sqrtQProd hΨ)
    (isWeightGradedKet_opEMinusTailPartial _ hx N hΨ)
    (fun ξ s hs ↦ coeff_infOpEMinus_eq_of_lt constantCoeff_sqrtQProd Ψ ξ s (by omega))
    μ d (Nat.lt_succ_self d.degree)
  change coeff d (L (infOpEMinus x sqrtQProd Ψ) μ) = _
  rw [hEq, hpart N x hx]
  simp only [Pi.smul_apply, smul_eq_mul]
  refine coeff_mul_both (N := d.degree + 1) (fun s hs ↦ ?_)
    (fun s hs ↦ (coeff_infOpEMinus_eq_of_lt constantCoeff_sqrtQProd _ μ s (by omega)).symm)
    (Nat.lt_succ_self d.degree)
  cases p
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact coeff_mul_both (N := d.degree + 1)
      (fun r hr ↦ (coeff_qPoch0_eq_prod constantCoeff_qProdHalf (M := N) (by omega)).symm)
      (fun r hr ↦ (coeff_qPoch0_inv_eq_prod (w := x ^ 2 * (qHalf z₃ * qHalf z₄)) (by simp [hx])
        constantCoeff_qProdHalf (M := N) (by omega)).symm) hs
  · simp only [↓reduceIte]
    exact coeff_mul_both (N := d.degree + 1)
      (fun r hr ↦ (coeff_qPoch0_inv_eq_prod (by simp [hx]) constantCoeff_qProdHalf (M := N)
        (by omega)).symm)
      (fun r hr ↦ (coeff_qPoch0_eq_prod constantCoeff_qProdHalf (M := N) (by omega)).symm) hs

/-- **Lemma 4.22, Part 1 (`\label{antidiag-E-move-6}`, lines 2417–2421)**: eigenvalue action of
$\prod_{i=0}^\infty E_-(x\sqrt{q^i})$ on the left tail $\Gamma'_+(1)\Gamma_+(1)$, producing
$\mathbf{M}_1(x^2 q^{-1}, q_{z_3} q_{z_4}, q)$. -/
theorem lemma4_22_antidiag_E_move_6_part1 {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) {x : PSHalf}
    (hx : constantCoeff x = 0) {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    let L := checkerStep qHalf z₁ z₂ true 1 ∘ checkerStep qHalf z₃ z₄ false 1
    let c : PSHalf := (macMahonDenom0 (x ^ 2) qProdHalf)⁻¹ *
      macMahonDenom0 (x ^ 2 * (qHalf z₃ * qHalf z₄)) qProdHalf
    let xF : FSHalf := algebraMap PSHalf FSHalf x
    infLeftTailBra (fun _ ↦ L) (infOpEMinus x sqrtQProd Ψ) = c * infLeftTailBra (fun _ ↦ L) Ψ ∧
      algebraMap PSHalf FSHalf c = macMahonAux1 (xF ^ 2 * qProdF⁻¹) (qF z₃ * qF z₄) qProdF := by
  intro L c xF
  refine ⟨infLeftTailBra_pull_infOpEMinus_core (isLoweringBlock_checker2 ..)
    (fun a Φ hΦ ↦ by simp only [Function.comp_apply, checkerStep_qHalf_smul z₃ z₄ false 1 a hΦ,
      checkerStep_qHalf_smul z₁ z₂ true 1 a (isWeightGradedKet_checkerStep_qHalf _ _ _ _ _)])
    (fun y ↦ (qPoch0 (y ^ 2) qProdHalf)⁻¹)
    (fun y ↦ qPoch0 (y ^ 2 * (qHalf z₃ * qHalf z₄)) qProdHalf)
    (fun y ↦ (macMahonDenom0 (y ^ 2) qProdHalf)⁻¹)
    (fun y ↦ macMahonDenom0 (y ^ 2 * (qHalf z₃ * qHalf z₄)) qProdHalf)
    (fun y Φ hy hΦ ↦ by simpa only [Bool.not_true, ↓reduceIte] using
      checkerLeft2_infOpEMinus hperm true hy hΦ)
    (fun y d N hy hd ↦ by
      rw [coeff_macMahonDenom0_inv_eq_prod (by simp [hy]) constantCoeff_qProdHalf hd]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [mul_pow, pow_right_comm, sqrtQProd_sq])
    (fun y d N _ hd ↦ by
      rw [coeff_macMahonDenom0_eq_prod constantCoeff_qProdHalf hd]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [mul_pow, pow_right_comm, sqrtQProd_sq]
      exact congrArg (qPoch0 · qProdHalf) (by ring)) hx hΨ, ?_⟩
  dsimp only [c]; rw [map_mul]
  simpa only [map_mul, ← qF_def, ← qProdF_def] using
    algebraMap_macMahonDenom0_ratio_eq_macMahonAux1 (a := xF ^ 2 * qProdF⁻¹)
      (w := x ^ 2) (y₀ := qHalf z₃ * qHalf z₄) (q₀ := qProdHalf) (by simp [hx])
      constantCoeff_qProdHalf
      (by rw [map_pow, ← qProdF_def, mul_assoc, inv_mul_cancel₀ qProdF_ne_zero, mul_one])

/-- **Lemma 4.22, Part 2 (`\label{antidiag-E-move-6}`, lines 2422–2424)**: eigenvalue action of
$\prod_{i=0}^\infty E_-(x\sqrt{q^i})$ on the left tail $\Gamma_+(1)\Gamma'_+(1)$, producing
$\mathbf{M}_1(x^2 q^{-1}, q_{z_3} q_{z_4}, q)^{-1}$. -/
theorem lemma4_22_antidiag_E_move_6_part2 {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) {x : PSHalf}
    (hx : constantCoeff x = 0) {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    let L := checkerStep qHalf z₁ z₂ false 1 ∘ checkerStep qHalf z₃ z₄ true 1
    let c : PSHalf := macMahonDenom0 (x ^ 2) qProdHalf *
      (macMahonDenom0 (x ^ 2 * (qHalf z₃ * qHalf z₄)) qProdHalf)⁻¹
    let xF : FSHalf := algebraMap PSHalf FSHalf x
    infLeftTailBra (fun _ ↦ L) (infOpEMinus x sqrtQProd Ψ) = c * infLeftTailBra (fun _ ↦ L) Ψ ∧
      algebraMap PSHalf FSHalf c =
        (macMahonAux1 (xF ^ 2 * qProdF⁻¹) (qF z₃ * qF z₄) qProdF)⁻¹ := by
  intro L c xF
  refine ⟨infLeftTailBra_pull_infOpEMinus_core (isLoweringBlock_checker2 ..)
    (fun a Φ hΦ ↦ by simp only [Function.comp_apply, checkerStep_qHalf_smul z₃ z₄ true 1 a hΦ,
      checkerStep_qHalf_smul z₁ z₂ false 1 a (isWeightGradedKet_checkerStep_qHalf _ _ _ _ _)])
    (fun y ↦ qPoch0 (y ^ 2) qProdHalf)
    (fun y ↦ (qPoch0 (y ^ 2 * (qHalf z₃ * qHalf z₄)) qProdHalf)⁻¹)
    (fun y ↦ macMahonDenom0 (y ^ 2) qProdHalf)
    (fun y ↦ (macMahonDenom0 (y ^ 2 * (qHalf z₃ * qHalf z₄)) qProdHalf)⁻¹)
    (fun y Φ hy hΦ ↦ by simpa only [Bool.not_false, Bool.false_eq_true, ↓reduceIte] using
      checkerLeft2_infOpEMinus hperm false hy hΦ)
    (fun y d N _ hd ↦ by
      rw [coeff_macMahonDenom0_eq_prod constantCoeff_qProdHalf hd]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [mul_pow, pow_right_comm, sqrtQProd_sq])
    (fun y d N hy hd ↦ by
      rw [coeff_macMahonDenom0_inv_eq_prod (by simp [hy]) constantCoeff_qProdHalf hd]
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [mul_pow, pow_right_comm, sqrtQProd_sq]
      exact congrArg (fun a ↦ (qPoch0 a qProdHalf)⁻¹) (by ring)) hx hΨ, ?_⟩
  have h1 := algebraMap_macMahonDenom0_ratio_eq_macMahonAux1 (a := xF ^ 2 * qProdF⁻¹)
    (w := x ^ 2) (y₀ := qHalf z₃ * qHalf z₄) (q₀ := qProdHalf) (by simp [hx])
    constantCoeff_qProdHalf
    (by rw [map_pow, ← qProdF_def, mul_assoc, inv_mul_cancel₀ qProdF_ne_zero, mul_one])
  simp only [map_mul, ← qF_def, ← qProdF_def] at h1
  rw [← h1]
  have hu1 : constantCoeff (macMahonDenom0 (x ^ 2) qProdHalf) ≠ 0 := by
    rw [constantCoeff_macMahonDenom0 (by simp [hx]) constantCoeff_qProdHalf]; exact one_ne_zero
  have hu2 : constantCoeff (macMahonDenom0 (x ^ 2 * (qHalf z₃ * qHalf z₄)) qProdHalf) ≠ 0 := by
    rw [constantCoeff_macMahonDenom0 (by simp [hx]) constantCoeff_qProdHalf]; exact one_ne_zero
  dsimp only [c]; rw [map_mul, algebraMap_inv_of_unit hu1, algebraMap_inv_of_unit hu2,
    mul_inv_rev, inv_inv, mul_comm]

end AntidiagEMinusMoves

end Papers.arxiv_2512_24196
