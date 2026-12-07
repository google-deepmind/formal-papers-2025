module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Asheesh Kumar Yadav, Himanshu Kumar,
Saurabh Verma, and Bilel Selmi, "Barnsley-Navascués fractal operators on Banach spaces on the
Sierpiński gasket", arXiv:2508.14436 (v2), https://arxiv.org/abs/2508.14436.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2508_14436.EnergySpace
public import Papers.arxiv_2508_14436.Perturbation

/-!
# Energy-Space Fractal Operators and Perturbation Analysis on the Sierpiński Gasket

This module formalizes Barnsley–Navascués $\alpha$-fractal functions $f^\alpha_{N,b}$ and bounded
linear fractal operators $\mathcal{F}^\alpha_{N,T} : \mathrm{dom}(\mathcal{E}) \to
\mathrm{dom}(\mathcal{E})$ on the Kigami energy space of the Sierpiński gasket, together with
their perturbation bounds, invertibility, fixed-point correspondence, non-compactness, Fredholm
index zero, and constant-scaling specialization from Section 3.3 of Asheesh Kumar Yadav, Himanshu
Kumar, Saurabh Verma, and Bilel Selmi, *Barnsley-Navascués fractal operators on Banach spaces on
the Sierpiński gasket* (`arXiv:2508.14436v2`).

## Main declarations

- **Scaling norms and perturbation constants**:
  `Papers.arxiv_2508_14436.sgEnergyMaxNorm`, `Papers.arxiv_2508_14436.sgEnergyMax`,
  `Papers.arxiv_2508_14436.energyPerturbConstA`,
  `Papers.arxiv_2508_14436.energyPerturbConstB`.
- **Energy-space $\alpha$-fractal functions and bounded linear fractal operator**:
  `Papers.arxiv_2508_14436.bddAbove_sgGraphEnergy_sgAlphaFractal`,
  `Papers.arxiv_2508_14436.energyAlphaFractal`,
  `Papers.arxiv_2508_14436.energyFractalOp`,
  `Papers.arxiv_2508_14436.energyFractalOp_perturbation_error`,
  `Papers.arxiv_2508_14436.energyFractalOp_opNorm_le`,
  `Papers.arxiv_2508_14436.energyFractalOp_antilipschitz_and_injective`,
  `Papers.arxiv_2508_14436.energyFractalEquiv`,
  `Papers.arxiv_2508_14436.energyFractalOp_is_topological_automorphism`,
  `Papers.arxiv_2508_14436.energyFractalOp_fixed_points`,
  `Papers.arxiv_2508_14436.one_le_opNorm_energyFractalOp_of_eigenvalue_one`,
  `Papers.arxiv_2508_14436.not_isCompactOperator_energyFractalOp`,
  `Papers.arxiv_2508_14436.isFredholm_and_index_eq_zero_energyFractalOp`,
  `Papers.arxiv_2508_14436.theorem_3_3`,
  `Papers.arxiv_2508_14436.energy_cond_iff_of_const_scaling`.

## Source correspondence

- Energy-space $\alpha$-fractal function $f^\alpha_{N,b} \in \mathrm{dom}(\mathcal{E})$ and
  bounded linear fractal operator $\mathcal{F}^\alpha_{N,T} : \mathrm{dom}(\mathcal{E}) \to
  \mathrm{dom}(\mathcal{E})$ (`main2.tex`, Section 3.3,
  lines 479–498, `arXiv:2508.14436v2`): `energyAlphaFractal`, `energyFractalOp`.
- Perturbation error, operator norm bound, boundedness below, topological automorphism with
  two-sided inverse norm bounds, fixed points, eigenvalue-$1$ norm lower bound, non-compactness,
  and Fredholm index zero (`main2.tex`, Section 3.3,
  lines 502–630, `arXiv:2508.14436v2`): `sgEnergyMaxNorm`, `sgEnergyMax`,
  `energyPerturbConstA`, `energyPerturbConstB`, `energyFractalOp_perturbation_error`,
  `energyFractalOp_opNorm_le`, `energyFractalOp_antilipschitz_and_injective`,
  `energyFractalEquiv`, `energyFractalOp_is_topological_automorphism`,
  `energyFractalOp_fixed_points`, `one_le_opNorm_energyFractalOp_of_eigenvalue_one`,
  `not_isCompactOperator_energyFractalOp`, `isFredholm_and_index_eq_zero_energyFractalOp`,
  `theorem_3_3`.
- Constant scaling specialization (`main2.tex`, Section 3.3,
  lines 634–644, Remark 3.4, `arXiv:2508.14436v2`): `sgEnergyMax_eq_zero_of_const`,
  `energy_cond_iff_of_const_scaling`, `energyFractalOp_const_scaling_perturbation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_14436

open ContinuousLinearMap

section ScalingNormsAndConstants

/-- Maximum energy-space norm $\|\alpha\|_{\mathcal{E}} := \max_{w \in (\mathrm{Fin}\,3)^N}
\|\alpha_w\|_{\mathcal{E}}$ of a family $\alpha : (\mathrm{Fin}\,3)^N \to
\mathrm{dom}(\mathcal{E})$. -/
noncomputable def sgEnergyMaxNorm {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun w ↦ ‖α w‖)

lemma sgEnergyMaxNorm_def {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace) :
    sgEnergyMaxNorm α = Finset.univ.sup' Finset.univ_nonempty (fun w ↦ ‖α w‖) := rfl

lemma norm_le_sgEnergyMaxNorm {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace)
    (w : Fin N → Fin 3) : ‖α w‖ ≤ sgEnergyMaxNorm α :=
  Finset.le_sup' (fun u ↦ ‖α u‖) (Finset.mem_univ w)

lemma sgEnergyMaxNorm_nonneg {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace) :
    0 ≤ sgEnergyMaxNorm α :=
  (norm_nonneg (α (fun _ ↦ 0))).trans (norm_le_sgEnergyMaxNorm α (fun _ ↦ 0))

/-- Maximum Kigami energy $\mathcal{E}(\alpha) := \max_{w \in (\mathrm{Fin}\,3)^N}
\mathcal{E}(\alpha_w)$ of a scaling family $\alpha : (\mathrm{Fin}\,3)^N \to
\mathrm{dom}(\mathcal{E})$. -/
noncomputable def sgEnergyMax {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun w ↦ sgEnergy (α w).val)

lemma sgEnergyMax_def {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace) :
    sgEnergyMax α = Finset.univ.sup' Finset.univ_nonempty (fun w ↦ sgEnergy (α w).val) := rfl

lemma sgEnergy_le_sgEnergyMax {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace)
    (w : Fin N → Fin 3) : sgEnergy (α w).val ≤ sgEnergyMax α :=
  Finset.le_sup' (fun u ↦ sgEnergy (α u).val) (Finset.mem_univ w)

lemma sgEnergyMax_nonneg {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace) :
    0 ≤ sgEnergyMax α :=
  (sgEnergy_nonneg (α (fun _ ↦ 0)).val).trans (sgEnergy_le_sgEnergyMax α (fun _ ↦ 0))

lemma sgSupNorm_le_sgEnergyMaxNorm {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace) :
    sgSupNorm (fun w ↦ (α w).val) ≤ sgEnergyMaxNorm α :=
  (Finset.sup'_le_iff _ _).mpr fun w _ ↦
    (norm_val_le_norm (α w)).trans (norm_le_sgEnergyMaxNorm α w)

lemma sqrt_sgEnergyMax_le_sgEnergyMaxNorm {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace) :
    Real.sqrt (sgEnergyMax α) ≤ sgEnergyMaxNorm α :=
  Real.sqrt_le_iff.mpr ⟨sgEnergyMaxNorm_nonneg α,
    (Finset.sup'_le_iff _ _).mpr fun w _ ↦ by
      have h1 : Real.sqrt (sgEnergy (α w).val) ≤ sgEnergyMaxNorm α :=
        (sqrt_sgEnergy_le_norm (α w)).trans (norm_le_sgEnergyMaxNorm α w)
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (sgEnergy_nonneg _)] at hsq⟩

lemma four_mul_five_pow_mul_sq_lt_one_of_energy_cond {N : ℕ}
    {α : (Fin N → Fin 3) → EnergySpace}
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4)) :
    5 ^ N * 4 * sgSupNorm (fun w ↦ (α w).val) ^ 2 < 1 := by
  have h5 : (0 : ℝ) < 5 ^ N * 4 := by positivity
  have hE : 0 ≤ 2 * sgEnergyMax α := mul_nonneg (by norm_num) (sgEnergyMax_nonneg α)
  rw [lt_div_iff₀ h5] at hcond
  nlinarith

lemma sgSupNorm_lt_half_of_energy_cond {N : ℕ} {α : (Fin N → Fin 3) → EnergySpace}
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4)) :
    sgSupNorm (fun w ↦ (α w).val) < 1 / 2 := by
  have h1 := four_mul_five_pow_mul_sq_lt_one_of_energy_cond hcond
  have h5 : (1 : ℝ) ≤ 5 ^ N := one_le_pow₀ (by norm_num)
  have hs0 : 0 ≤ sgSupNorm (fun w ↦ (α w).val) := sgSupNorm_nonneg _
  nlinarith [sq_nonneg (sgSupNorm (fun w ↦ (α w).val))]

lemma sgSupNorm_lt_one_of_energy_cond {N : ℕ} {α : (Fin N → Fin 3) → EnergySpace}
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4)) :
    sgSupNorm (fun w ↦ (α w).val) < 1 :=
  (sgSupNorm_lt_half_of_energy_cond hcond).trans (by norm_num)

lemma denom_pos_of_energy_cond {N : ℕ} {α : (Fin N → Fin 3) → EnergySpace}
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4)) :
    0 < Real.sqrt (1 - 5 ^ N * 4 * sgSupNorm (fun w ↦ (α w).val) ^ 2) -
      2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * sgEnergyMax α) := by
  set s := sgSupNorm (fun w ↦ (α w).val)
  set E := sgEnergyMax α
  have h5 : (0 : ℝ) < 5 ^ N := by positivity
  have h1 : 0 ≤ 1 - 5 ^ N * 4 * s ^ 2 :=
    sub_nonneg.mpr (four_mul_five_pow_mul_sq_lt_one_of_energy_cond hcond).le
  have h2 : 0 ≤ 2 * E := mul_nonneg (by norm_num) (sgEnergyMax_nonneg α)
  have hcond' : 5 ^ N * 4 * s ^ 2 + 8 * 5 ^ N * E < 1 := by
    have hmul : (s ^ 2 + 2 * E) * (5 ^ N * 4) < 1 := (lt_div_iff₀ (by positivity)).mp hcond
    linarith
  have hsq : (2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E)) ^ 2 <
      (Real.sqrt (1 - 5 ^ N * 4 * s ^ 2)) ^ 2 := by
    calc (2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E)) ^ 2
        = 4 * (Real.sqrt (5 ^ N)) ^ 2 * (Real.sqrt (2 * E)) ^ 2 := by ring
      _ = 8 * 5 ^ N * E := by rw [Real.sq_sqrt h5.le, Real.sq_sqrt h2]; ring
      _ < 1 - 5 ^ N * 4 * s ^ 2 := by linarith
      _ = (Real.sqrt (1 - 5 ^ N * 4 * s ^ 2)) ^ 2 := (Real.sq_sqrt h1).symm
  have hnonneg : 0 ≤ 2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E) := by positivity
  nlinarith [Real.sqrt_nonneg (1 - 5 ^ N * 4 * s ^ 2)]

/-- First perturbation constant $A$ in the energy-space error estimate
$\|f^\alpha_{N,T} - f\|_{\mathcal{E}} \le \max\{A, B\} \|f - T f\|_{\mathcal{E}}$. -/
noncomputable def energyPerturbConstA {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace) : ℝ :=
  let s := sgSupNorm (fun w ↦ (α w).val)
  let E := sgEnergyMax α
  s / (1 - s) +
    ((1 - s)⁻¹ * (2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E))) /
      (Real.sqrt (1 - 5 ^ N * 4 * s ^ 2) - 2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E))

/-- Second perturbation constant $B$ in the energy-space error estimate
$\|f^\alpha_{N,T} - f\|_{\mathcal{E}} \le \max\{A, B\} \|f - T f\|_{\mathcal{E}}$. -/
noncomputable def energyPerturbConstB {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace) : ℝ :=
  let s := sgSupNorm (fun w ↦ (α w).val)
  let E := sgEnergyMax α
  (Real.sqrt (5 ^ N) * 4 * s) /
    (Real.sqrt (1 - 5 ^ N * 4 * s ^ 2) - 2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E))

lemma energyPerturbConstA_nonneg {N : ℕ} {α : (Fin N → Fin 3) → EnergySpace}
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4)) :
    0 ≤ energyPerturbConstA α := by
  dsimp [energyPerturbConstA]
  have hs0 : 0 ≤ sgSupNorm (fun w ↦ (α w).val) := sgSupNorm_nonneg _
  have h1s : 0 < 1 - sgSupNorm (fun w ↦ (α w).val) :=
    sub_pos.mpr (sgSupNorm_lt_one_of_energy_cond hcond)
  have hden : 0 < Real.sqrt (1 - 5 ^ N * 4 * sgSupNorm (fun w ↦ (α w).val) ^ 2) -
      2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * sgEnergyMax α) := denom_pos_of_energy_cond hcond
  have hE : 0 ≤ sgEnergyMax α := sgEnergyMax_nonneg α
  positivity

lemma energyPerturbConstB_nonneg {N : ℕ} {α : (Fin N → Fin 3) → EnergySpace}
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4)) :
    0 ≤ energyPerturbConstB α := by
  dsimp [energyPerturbConstB]
  have hs0 : 0 ≤ sgSupNorm (fun w ↦ (α w).val) := sgSupNorm_nonneg _
  have hden : 0 < Real.sqrt (1 - 5 ^ N * 4 * sgSupNorm (fun w ↦ (α w).val) ^ 2) -
      2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * sgEnergyMax α) := denom_pos_of_energy_cond hcond
  positivity

end ScalingNormsAndConstants

section EnergyAlphaFractalAndOperator

private lemma sqrt_add_le_add_sqrt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y]

private lemma sq_mul_sub_mul_le (a₁ a₂ b₁ b₂ s M : ℝ)
    (ha₁ : |a₁| ≤ s) (hb₂ : |b₂| ≤ M) :
    (a₁ * b₁ - a₂ * b₂) ^ 2 ≤ 2 * s ^ 2 * (b₁ - b₂) ^ 2 + 2 * M ^ 2 * (a₁ - a₂) ^ 2 := by
  have ha1_sq : a₁ ^ 2 ≤ s ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg ((abs_nonneg a₁).trans ha₁)])
  have hb2_sq : b₂ ^ 2 ≤ M ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg ((abs_nonneg b₂).trans hb₂)])
  have h1 : (a₁ * b₁ - a₂ * b₂) ^ 2 ≤ 2 * (a₁ * (b₁ - b₂)) ^ 2 + 2 * (b₂ * (a₁ - a₂)) ^ 2 := by
    nlinarith [sq_nonneg (a₁ * (b₁ - b₂) - b₂ * (a₁ - a₂))]
  have h2 : (a₁ * (b₁ - b₂)) ^ 2 ≤ s ^ 2 * (b₁ - b₂) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right ha1_sq (sq_nonneg _)
  have h3 : (b₂ * (a₁ - a₂)) ^ 2 ≤ M ^ 2 * (a₁ - a₂) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right hb2_sq (sq_nonneg _)
  linarith

private lemma sgGraphEnergy_mul_le (a d : C(sierpinskiGasket, ℝ)) (s : ℝ)
    (hs : ∀ x : sierpinskiGasket, |a x| ≤ s) (k : ℕ) :
    sgGraphEnergy k (a * d) ≤
      2 * s ^ 2 * sgGraphEnergy k d + 2 * ‖d‖ ^ 2 * sgGraphEnergy k a := by
  simp only [sgGraphEnergy_def, sgCellEnergy_def, ContinuousMap.mul_apply]
  have hsum : ∑ v : Fin k → Fin 3,
      ((a (sgSubMap v (sgVertexPt 0)) * d (sgSubMap v (sgVertexPt 0)) -
        a (sgSubMap v (sgVertexPt 1)) * d (sgSubMap v (sgVertexPt 1))) ^ 2 +
       (a (sgSubMap v (sgVertexPt 1)) * d (sgSubMap v (sgVertexPt 1)) -
        a (sgSubMap v (sgVertexPt 2)) * d (sgSubMap v (sgVertexPt 2))) ^ 2 +
       (a (sgSubMap v (sgVertexPt 2)) * d (sgSubMap v (sgVertexPt 2)) -
        a (sgSubMap v (sgVertexPt 0)) * d (sgSubMap v (sgVertexPt 0))) ^ 2) ≤
      2 * s ^ 2 * ∑ v : Fin k → Fin 3,
        ((d (sgSubMap v (sgVertexPt 0)) - d (sgSubMap v (sgVertexPt 1))) ^ 2 +
         (d (sgSubMap v (sgVertexPt 1)) - d (sgSubMap v (sgVertexPt 2))) ^ 2 +
         (d (sgSubMap v (sgVertexPt 2)) - d (sgSubMap v (sgVertexPt 0))) ^ 2) +
      2 * ‖d‖ ^ 2 * ∑ v : Fin k → Fin 3,
        ((a (sgSubMap v (sgVertexPt 0)) - a (sgSubMap v (sgVertexPt 1))) ^ 2 +
         (a (sgSubMap v (sgVertexPt 1)) - a (sgSubMap v (sgVertexPt 2))) ^ 2 +
         (a (sgSubMap v (sgVertexPt 2)) - a (sgSubMap v (sgVertexPt 0))) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hd : ∀ x : sierpinskiGasket, |d x| ≤ ‖d‖ := fun x ↦
      Real.norm_eq_abs (d x) ▸ d.norm_coe_le_norm x
    have e0 := sq_mul_sub_mul_le (a (sgSubMap v (sgVertexPt 0))) (a (sgSubMap v (sgVertexPt 1)))
      (d (sgSubMap v (sgVertexPt 0))) (d (sgSubMap v (sgVertexPt 1))) s ‖d‖ (hs _) (hd _)
    have e1 := sq_mul_sub_mul_le (a (sgSubMap v (sgVertexPt 1))) (a (sgSubMap v (sgVertexPt 2)))
      (d (sgSubMap v (sgVertexPt 1))) (d (sgSubMap v (sgVertexPt 2))) s ‖d‖ (hs _) (hd _)
    have e2 := sq_mul_sub_mul_le (a (sgSubMap v (sgVertexPt 2))) (a (sgSubMap v (sgVertexPt 0)))
      (d (sgSubMap v (sgVertexPt 2))) (d (sgSubMap v (sgVertexPt 0))) s ‖d‖ (hs _) (hd _)
    linarith
  have hpow : (0 : ℝ) ≤ (5 / 3 : ℝ) ^ k := by positivity
  nlinarith

private lemma sgGraphEnergy_add_sgAlphaFractal_sub_le {N : ℕ}
    (α : (Fin N → Fin 3) → EnergySpace)
    (hα : sgSupNorm (fun w ↦ (α w).val) < 1) (f b : EnergySpace)
    (hfb : ∀ i : Fin 3, b.val (sgVertexPt i) = f.val (sgVertexPt i)) (k : ℕ) :
    sgGraphEnergy (N + k) (sgAlphaFractal (fun w ↦ (α w).val) hα f.val b.val hfb - f.val) ≤
      2 * 5 ^ N * sgSupNorm (fun w ↦ (α w).val) ^ 2 *
        sgGraphEnergy k (sgAlphaFractal (fun w ↦ (α w).val) hα f.val b.val hfb - b.val) +
      2 * 5 ^ N * ‖sgAlphaFractal (fun w ↦ (α w).val) hα f.val b.val hfb - b.val‖ ^ 2 *
        sgEnergyMax α := by
  let g := sgAlphaFractal (fun w ↦ (α w).val) hα f.val b.val hfb
  let s := sgSupNorm (fun w ↦ (α w).val)
  rw [sgGraphEnergy_add_eq_sum N k (g - f.val)]
  have hcell : ∀ w : Fin N → Fin 3,
      sgGraphEnergy k ((g - f.val).comp (sgSubMap w)) ≤
        2 * s ^ 2 * sgGraphEnergy k (g - b.val) +
        2 * ‖g - b.val‖ ^ 2 * sgEnergyMax α := by
    intro w
    have hcomp : (g - f.val).comp (sgSubMap w) = (α w).val * (g - b.val) := by
      ext u; simp only [ContinuousMap.comp_apply, ContinuousMap.sub_apply, ContinuousMap.mul_apply,
        g, sgAlphaFractal_sgSubMap]
      ring
    rw [hcomp]
    have h1 := sgGraphEnergy_mul_le (α w).val (g - b.val) s
      (fun x ↦ abs_apply_le_sgSupNorm (fun w' ↦ (α w').val) w x) k
    have h2 : sgGraphEnergy k (α w).val ≤ sgEnergyMax α :=
      (sgGraphEnergy_le_sgEnergy (α w) k).trans (sgEnergy_le_sgEnergyMax α w)
    have h3 : 0 ≤ 2 * ‖g - b.val‖ ^ 2 := by positivity
    nlinarith
  have hsum : ∑ w : Fin N → Fin 3, sgGraphEnergy k ((g - f.val).comp (sgSubMap w)) ≤
      (3 : ℝ) ^ N * (2 * s ^ 2 * sgGraphEnergy k (g - b.val) +
        2 * ‖g - b.val‖ ^ 2 * sgEnergyMax α) := by
    calc ∑ w : Fin N → Fin 3, sgGraphEnergy k ((g - f.val).comp (sgSubMap w))
        ≤ ∑ _w : Fin N → Fin 3, (2 * s ^ 2 * sgGraphEnergy k (g - b.val) +
            2 * ‖g - b.val‖ ^ 2 * sgEnergyMax α) :=
          Finset.sum_le_sum fun w _ ↦ hcell w
      _ = (3 : ℝ) ^ N * (2 * s ^ 2 * sgGraphEnergy k (g - b.val) +
            2 * ‖g - b.val‖ ^ 2 * sgEnergyMax α) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have h53 : ((5 / 3 : ℝ) ^ N) * (3 : ℝ) ^ N = (5 : ℝ) ^ N := by
    rw [← mul_pow]; norm_num
  have hpow : (0 : ℝ) ≤ (5 / 3 : ℝ) ^ N := by positivity
  calc ((5 / 3 : ℝ) ^ N) * ∑ w : Fin N → Fin 3, sgGraphEnergy k ((g - f.val).comp (sgSubMap w))
      ≤ ((5 / 3 : ℝ) ^ N) * ((3 : ℝ) ^ N * (2 * s ^ 2 * sgGraphEnergy k (g - b.val) +
          2 * ‖g - b.val‖ ^ 2 * sgEnergyMax α)) := mul_le_mul_of_nonneg_left hsum hpow
    _ = (5 : ℝ) ^ N * (2 * s ^ 2 * sgGraphEnergy k (g - b.val) +
          2 * ‖g - b.val‖ ^ 2 * sgEnergyMax α) := by rw [← mul_assoc, h53]
    _ = 2 * 5 ^ N * s ^ 2 * sgGraphEnergy k (g - b.val) +
          2 * 5 ^ N * ‖g - b.val‖ ^ 2 * sgEnergyMax α := by ring

/-- Boundedness of the level-$n$ graph energies of $f^\alpha_{N,b} - f$ when
$\|\alpha\|_\infty^2 + 2\mathcal{E}(\alpha) < \frac{1}{5^N \cdot 4}$. -/
theorem bddAbove_sgGraphEnergy_sgAlphaFractal_sub {N : ℕ}
    (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (f b : EnergySpace) (hfb : ∀ i : Fin 3, b.val (sgVertexPt i) = f.val (sgVertexPt i)) :
    BddAbove (Set.range fun n : ℕ ↦
      sgGraphEnergy n (sgAlphaFractal (fun w ↦ (α w).val)
        (sgSupNorm_lt_one_of_energy_cond hcond) f.val b.val hfb - f.val)) := by
  let hα := sgSupNorm_lt_one_of_energy_cond hcond
  let g := sgAlphaFractal (fun w ↦ (α w).val) hα f.val b.val hfb
  let s := sgSupNorm (fun w ↦ (α w).val)
  let denom := 1 - 5 ^ N * 4 * s ^ 2
  have hdenom : 0 < denom := sub_pos.mpr (four_mul_five_pow_mul_sq_lt_one_of_energy_cond hcond)
  let M : ℝ := (5 ^ N * 4 * s ^ 2 * sgEnergy (f.val - b.val) +
    5 ^ N * 2 * ‖g - b.val‖ ^ 2 * sgEnergyMax α) / denom
  have hk_bound : ∀ k : ℕ, sgGraphEnergy (N + k) (g - f.val) ≤ M := by
    intro k
    have h1 := sgGraphEnergy_add_sgAlphaFractal_sub_le α hα f b hfb k
    have hsplit : g - b.val = (g - f.val) + (f.val - b.val) := by abel
    have h2 : sgGraphEnergy k (g - b.val) ≤
        2 * sgGraphEnergy k (g - f.val) + 2 * sgGraphEnergy k (f.val - b.val) := by
      rw [hsplit]; exact sgGraphEnergy_add_le k _ _
    have h3 : sgGraphEnergy k (g - f.val) ≤ sgGraphEnergy (N + k) (g - f.val) :=
      monotone_sgGraphEnergy (g - f.val) (Nat.le_add_left k N)
    have h4 : sgGraphEnergy k (f.val - b.val) ≤ sgEnergy (f.val - b.val) :=
      sgGraphEnergy_le_sgEnergy (f - b) k
    have hs2 : 0 ≤ 2 * 5 ^ N * s ^ 2 := by positivity
    have hstep : sgGraphEnergy (N + k) (g - f.val) ≤
        5 ^ N * 4 * s ^ 2 * sgGraphEnergy (N + k) (g - f.val) +
        5 ^ N * 4 * s ^ 2 * sgEnergy (f.val - b.val) +
        5 ^ N * 2 * ‖g - b.val‖ ^ 2 * sgEnergyMax α := by nlinarith
    rw [le_div_iff₀ hdenom]; dsimp [denom]; linarith
  refine ⟨M, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n ≤ N
  · exact (monotone_sgGraphEnergy (g - f.val) hn).trans (by simpa using hk_bound 0)
  · push Not at hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn.le
    exact hk_bound k

/-- Boundedness of the level-$n$ graph energies of $f^\alpha_{N,b}$ when
$f, b \in \mathrm{dom}(\mathcal{E})$ and
$\|\alpha\|_\infty^2 + 2\mathcal{E}(\alpha) < \frac{1}{5^N \cdot 4}$. -/
theorem bddAbove_sgGraphEnergy_sgAlphaFractal {N : ℕ}
    (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (f b : EnergySpace) (hfb : ∀ i : Fin 3, b.val (sgVertexPt i) = f.val (sgVertexPt i)) :
    BddAbove (Set.range fun n : ℕ ↦
      sgGraphEnergy n (sgAlphaFractal (fun w ↦ (α w).val)
        (sgSupNorm_lt_one_of_energy_cond hcond) f.val b.val hfb)) := by
  let hα := sgSupNorm_lt_one_of_energy_cond hcond
  let diff : EnergySpace := ⟨sgAlphaFractal (fun w ↦ (α w).val) hα f.val b.val hfb - f.val,
    bddAbove_sgGraphEnergy_sgAlphaFractal_sub α hcond f b hfb⟩
  have heq : sgAlphaFractal (fun w ↦ (α w).val) hα f.val b.val hfb = diff.val + f.val := by
    dsimp [diff]; abel
  simpa only [heq] using bddAbove_sgGraphEnergy_add diff f

/-- The $\alpha$-fractal function $f^\alpha_{N,b} \in \mathrm{dom}(\mathcal{E})$ on the Kigami
energy space. -/
noncomputable def energyAlphaFractal {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (f b : EnergySpace) (hfb : ∀ i : Fin 3, b.val (sgVertexPt i) = f.val (sgVertexPt i)) :
    EnergySpace :=
  ⟨sgAlphaFractal (fun w ↦ (α w).val) (sgSupNorm_lt_one_of_energy_cond hcond) f.val b.val hfb,
    bddAbove_sgGraphEnergy_sgAlphaFractal α hcond f b hfb⟩

@[simp] lemma energyAlphaFractal_val {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (f b : EnergySpace) (hfb : ∀ i : Fin 3, b.val (sgVertexPt i) = f.val (sgVertexPt i)) :
    (energyAlphaFractal α hcond f b hfb).val =
      sgAlphaFractal (fun w ↦ (α w).val) (sgSupNorm_lt_one_of_energy_cond hcond) f.val b.val hfb :=
  rfl

/-- Energy-space perturbation bound $\|f^\alpha_{N,b} - f\|_{\mathcal{E}} \le \max\{A, B\}
\|f - b\|_{\mathcal{E}}$ for $f, b \in \mathrm{dom}(\mathcal{E})$ agreeing on $V_0$. -/
theorem norm_energyAlphaFractal_sub_le {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (f b : EnergySpace) (hfb : ∀ i : Fin 3, b.val (sgVertexPt i) = f.val (sgVertexPt i)) :
    ‖energyAlphaFractal α hcond f b hfb - f‖ ≤
      max (energyPerturbConstA α) (energyPerturbConstB α) * ‖f - b‖ := by
  let hα := sgSupNorm_lt_one_of_energy_cond hcond
  let g := energyAlphaFractal α hcond f b hfb
  let s := sgSupNorm (fun w ↦ (α w).val)
  let E := sgEnergyMax α
  let denom := 1 - 5 ^ N * 4 * s ^ 2
  have hdenom : 0 < denom := sub_pos.mpr (four_mul_five_pow_mul_sq_lt_one_of_energy_cond hcond)
  have hs0 : 0 ≤ s := sgSupNorm_nonneg _
  have h1s : 0 < 1 - s := sub_pos.mpr (sgSupNorm_lt_one_of_energy_cond hcond)
  have hE : 0 ≤ E := sgEnergyMax_nonneg α
  have hsup : ‖(g - f).val‖ ≤ (s / (1 - s)) * ‖(f - b).val‖ := by
    dsimp only [s, g]
    rw [sub_val, sub_val, energyAlphaFractal_val]
    exact norm_sgAlphaFractal_sub_le (fun w ↦ (α w).val) hα f.val b.val hfb
  have hgb_sup : ‖(g - b).val‖ ≤ (1 - s)⁻¹ * ‖(f - b).val‖ := by
    have htri : ‖(g - b).val‖ ≤ ‖(g - f).val‖ + ‖(f - b).val‖ := by
      have : (g - b).val = (g - f).val + (f - b).val := by simp
      rw [this]; exact norm_add_le _ _
    have hcoeff : s / (1 - s) + 1 = (1 - s)⁻¹ := by field_simp [h1s.ne']; ring
    linarith [show (s / (1 - s) + 1) * ‖(f - b).val‖ = (1 - s)⁻¹ * ‖(f - b).val‖ by rw [hcoeff]]
  have henergy : sgEnergy (g - f).val ≤
      (5 ^ N * 4 * s ^ 2 * sgEnergy (f - b).val + 5 ^ N * 2 * ‖(g - b).val‖ ^ 2 * E) / denom := by
    refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨n, rfl⟩
    have hk_bound : ∀ k : ℕ, sgGraphEnergy (N + k) (g - f).val ≤
        (5 ^ N * 4 * s ^ 2 * sgEnergy (f - b).val + 5 ^ N * 2 * ‖(g - b).val‖ ^ 2 * E) / denom := by
      intro k
      have h1 : sgGraphEnergy (N + k) (g.val - f.val) ≤
          2 * 5 ^ N * s ^ 2 * sgGraphEnergy k (g.val - b.val) +
            2 * 5 ^ N * ‖g.val - b.val‖ ^ 2 * E :=
        sgGraphEnergy_add_sgAlphaFractal_sub_le α hα f b hfb k
      have hsplit : g.val - b.val = (g.val - f.val) + (f.val - b.val) := by abel
      have h2 : sgGraphEnergy k (g.val - b.val) ≤
          2 * sgGraphEnergy k (g.val - f.val) + 2 * sgGraphEnergy k (f.val - b.val) := by
        rw [hsplit]; exact sgGraphEnergy_add_le k _ _
      have h3 : sgGraphEnergy k (g.val - f.val) ≤ sgGraphEnergy (N + k) (g.val - f.val) :=
        monotone_sgGraphEnergy (g.val - f.val) (Nat.le_add_left k N)
      have h4 : sgGraphEnergy k (f.val - b.val) ≤ sgEnergy (f - b).val :=
        sgGraphEnergy_le_sgEnergy (f - b) k
      have hs2 : 0 ≤ 2 * 5 ^ N * s ^ 2 := by positivity
      have hstep : sgGraphEnergy (N + k) (g.val - f.val) ≤
          5 ^ N * 4 * s ^ 2 * sgGraphEnergy (N + k) (g.val - f.val) +
          5 ^ N * 4 * s ^ 2 * sgEnergy (f - b).val +
          5 ^ N * 2 * ‖g.val - b.val‖ ^ 2 * E := by nlinarith
      change sgGraphEnergy (N + k) (g.val - f.val) ≤
        (5 ^ N * 4 * s ^ 2 * sgEnergy (f - b).val + 5 ^ N * 2 * ‖(g - b).val‖ ^ 2 * E) / denom
      rw [le_div_iff₀ hdenom]; dsimp [denom]; rw [sub_val] at hstep; linarith
    by_cases hn : n ≤ N
    · exact (monotone_sgGraphEnergy (g - f).val hn).trans (by simpa using hk_bound 0)
    · push Not at hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn.le; exact hk_bound k
  have hsqrt1 : Real.sqrt (sgEnergy (g - f).val) ≤
      (Real.sqrt (5 ^ N) * 4 * s) / Real.sqrt denom * Real.sqrt (sgEnergy (f - b).val) +
      (2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E)) / Real.sqrt denom * ‖(g - b).val‖ := by
    have hnum1_nn : 0 ≤ 5 ^ N * 4 * s ^ 2 * sgEnergy (f - b).val :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by norm_num)) (sq_nonneg s))
        (sgEnergy_nonneg _)
    have hnum2_nn : 0 ≤ 5 ^ N * 2 * ‖(g - b).val‖ ^ 2 * E :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by norm_num)) (sq_nonneg _)) hE
    have h_add : Real.sqrt (sgEnergy (g - f).val) ≤
        Real.sqrt ((5 ^ N * 4 * s ^ 2 * sgEnergy (f - b).val) / denom) +
        Real.sqrt ((5 ^ N * 2 * ‖(g - b).val‖ ^ 2 * E) / denom) := by
      have heq : (5 ^ N * 4 * s ^ 2 * sgEnergy (f - b).val + 5 ^ N * 2 * ‖(g - b).val‖ ^ 2 * E) /
          denom = (5 ^ N * 4 * s ^ 2 * sgEnergy (f - b).val) / denom +
          (5 ^ N * 2 * ‖(g - b).val‖ ^ 2 * E) / denom := add_div _ _ _
      rw [heq] at henergy
      exact (Real.sqrt_le_sqrt henergy).trans
        (sqrt_add_le_add_sqrt (div_nonneg hnum1_nn hdenom.le) (div_nonneg hnum2_nn hdenom.le))
    have ht1 : Real.sqrt ((5 ^ N * 4 * s ^ 2 * sgEnergy (f - b).val) / denom) ≤
        (Real.sqrt (5 ^ N) * 4 * s) / Real.sqrt denom * Real.sqrt (sgEnergy (f - b).val) := by
      have h5N_nonneg : (0 : ℝ) ≤ 5 ^ N := by positivity
      have hsq_nonneg : (0 : ℝ) ≤ (2 * s) ^ 2 := sq_nonneg _
      rw [Real.sqrt_div hnum1_nn,
        show 5 ^ N * 4 * s ^ 2 * sgEnergy (f - b).val =
          5 ^ N * ((2 * s) ^ 2 * sgEnergy (f - b).val) by ring,
        Real.sqrt_mul h5N_nonneg, Real.sqrt_mul hsq_nonneg,
        Real.sqrt_sq (by positivity), div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have h24 : 2 * s ≤ 4 * s := by linarith
      have hmul_nonneg : 0 ≤ Real.sqrt (5 ^ N) * Real.sqrt (sgEnergy (f - b).val) := by positivity
      calc Real.sqrt (5 ^ N) * (2 * s * Real.sqrt (sgEnergy (f - b).val))
          = (2 * s) * (Real.sqrt (5 ^ N) * Real.sqrt (sgEnergy (f - b).val)) := by ring
        _ ≤ (4 * s) * (Real.sqrt (5 ^ N) * Real.sqrt (sgEnergy (f - b).val)) :=
            mul_le_mul_of_nonneg_right h24 hmul_nonneg
        _ = Real.sqrt (5 ^ N) * 4 * s * Real.sqrt (sgEnergy (f - b).val) := by ring
    have ht2 : Real.sqrt ((5 ^ N * 2 * ‖(g - b).val‖ ^ 2 * E) / denom) ≤
        (2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E)) / Real.sqrt denom * ‖(g - b).val‖ := by
      have h5N_nonneg : (0 : ℝ) ≤ 5 ^ N := by positivity
      have h2E_nonneg : (0 : ℝ) ≤ 2 * E := by positivity
      rw [Real.sqrt_div (by positivity),
        show 5 ^ N * 2 * ‖(g - b).val‖ ^ 2 * E =
          5 ^ N * ((2 * E) * ‖(g - b).val‖ ^ 2) by ring,
        Real.sqrt_mul h5N_nonneg, Real.sqrt_mul h2E_nonneg,
        Real.sqrt_sq (norm_nonneg _), div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      have hprod_nonneg : 0 ≤ Real.sqrt (5 ^ N) * (Real.sqrt (2 * E) * ‖(g - b).val‖) := by
        positivity
      calc Real.sqrt (5 ^ N) * (Real.sqrt (2 * E) * ‖(g - b).val‖)
          ≤ 2 * (Real.sqrt (5 ^ N) * (Real.sqrt (2 * E) * ‖(g - b).val‖)) := by linarith
        _ = 2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E) * ‖(g - b).val‖ := by ring
    linarith
  have hden_pos : 0 < Real.sqrt denom - 2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E) :=
    denom_pos_of_energy_cond hcond
  have hden_le : Real.sqrt denom - 2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E) ≤ Real.sqrt denom := by
    have : 0 ≤ 2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E) := by positivity
    linarith
  have hfrac_le1 : (Real.sqrt (5 ^ N) * 4 * s) / Real.sqrt denom ≤ energyPerturbConstB α := by
    dsimp [energyPerturbConstB, denom, s, E]
    exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hfrac_le2 : (2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E)) / Real.sqrt denom ≤
      (2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E)) /
        (Real.sqrt denom - 2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E)) :=
    div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
  have hA_term : (2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E)) / Real.sqrt denom * ‖(g - b).val‖ ≤
      (((1 - s)⁻¹ * (2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E))) /
        (Real.sqrt denom - 2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E))) * ‖(f - b).val‖ := by
    have hmul1 : (2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E)) / Real.sqrt denom * ‖(g - b).val‖ ≤
        ((2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E)) /
          (Real.sqrt denom - 2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E))) *
          ((1 - s)⁻¹ * ‖(f - b).val‖) :=
      mul_le_mul hfrac_le2 hgb_sup (norm_nonneg _) (div_nonneg (by positivity) hden_pos.le)
    have hrw : ((2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E)) /
          (Real.sqrt denom - 2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E))) *
          ((1 - s)⁻¹ * ‖(f - b).val‖) =
        (((1 - s)⁻¹ * (2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E))) /
          (Real.sqrt denom - 2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E))) * ‖(f - b).val‖ := by ring
    linarith
  have hnorm_gf : ‖g - f‖ ≤
      energyPerturbConstA α * ‖(f - b).val‖ +
        energyPerturbConstB α * Real.sqrt (sgEnergy (f - b).val) := by
    rw [norm_energySpace_def]
    have hb_mul : (Real.sqrt (5 ^ N) * 4 * s) / Real.sqrt denom *
        Real.sqrt (sgEnergy (f - b).val) ≤
        energyPerturbConstB α * Real.sqrt (sgEnergy (f - b).val) :=
      mul_le_mul_of_nonneg_right hfrac_le1 (Real.sqrt_nonneg _)
    have hA_eq : energyPerturbConstA α = s / (1 - s) +
        ((1 - s)⁻¹ * (2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E))) /
          (Real.sqrt denom - 2 * Real.sqrt (5 ^ N) * Real.sqrt (2 * E)) := rfl
    rw [hA_eq]
    linarith
  have hA_le : energyPerturbConstA α ≤ max (energyPerturbConstA α) (energyPerturbConstB α) :=
    le_max_left _ _
  have hB_le : energyPerturbConstB α ≤ max (energyPerturbConstA α) (energyPerturbConstB α) :=
    le_max_right _ _
  calc ‖g - f‖
      ≤ energyPerturbConstA α * ‖(f - b).val‖ +
          energyPerturbConstB α * Real.sqrt (sgEnergy (f - b).val) := hnorm_gf
    _ ≤ max (energyPerturbConstA α) (energyPerturbConstB α) * ‖(f - b).val‖ +
          max (energyPerturbConstA α) (energyPerturbConstB α) *
            Real.sqrt (sgEnergy (f - b).val) := by
        gcongr
    _ = max (energyPerturbConstA α) (energyPerturbConstB α) * ‖f - b‖ := by
        rw [norm_energySpace_def]; ring

/-- Energy-space $\alpha$-fractal operator $\mathcal{F}^\alpha_{N,T} : \mathrm{dom}(\mathcal{E})
\to \mathrm{dom}(\mathcal{E})$ associated with a scaling family $\alpha$ satisfying
$\|\alpha\|_\infty^2 + 2\mathcal{E}(\alpha) < \frac{1}{5^N \cdot 4}$ and a bounded linear
base operator $T : \mathrm{dom}(\mathcal{E}) \to \mathrm{dom}(\mathcal{E})$ fixing $V_0$. -/
noncomputable def energyFractalOp {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (T : EnergySpace →L[ℝ] EnergySpace)
    (hT : ∀ (g : EnergySpace) (i : Fin 3), (T g).val (sgVertexPt i) = g.val (sgVertexPt i)) :
    EnergySpace →L[ℝ] EnergySpace := by
  let hα := sgSupNorm_lt_one_of_energy_cond hcond
  let lin : EnergySpace →ₗ[ℝ] EnergySpace := {
    toFun := fun f ↦ energyAlphaFractal α hcond f (T f) (hT f)
    map_add' := fun f₁ f₂ ↦ by
      ext1; simp only [energyAlphaFractal_val, add_val, map_add]
      exact sgAlphaFractal_add (fun w ↦ (α w).val) hα f₁.val (T f₁).val f₂.val (T f₂).val
        (hT f₁) (hT f₂)
    map_smul' := fun c f ↦ by
      ext1; simp only [energyAlphaFractal_val, RingHom.id_apply, smul_val, map_smul]
      exact sgAlphaFractal_smul (fun w ↦ (α w).val) hα c f.val (T f).val (hT f)
  }
  refine lin.mkContinuous
    (1 + max (energyPerturbConstA α) (energyPerturbConstB α) *
      ‖ContinuousLinearMap.id ℝ EnergySpace - T‖) fun f ↦ ?_
  have hpert : ‖lin f - f‖ ≤
      max (energyPerturbConstA α) (energyPerturbConstB α) * ‖f - T f‖ :=
    norm_energyAlphaFractal_sub_le α hcond f (T f) (hT f)
  have hmax_nonneg : 0 ≤ max (energyPerturbConstA α) (energyPerturbConstB α) :=
    (energyPerturbConstA_nonneg hcond).trans (le_max_left _ _)
  have hdiff : ‖f - T f‖ ≤ ‖ContinuousLinearMap.id ℝ EnergySpace - T‖ * ‖f‖ := by
    simpa only [sub_apply, id_apply] using (ContinuousLinearMap.id ℝ EnergySpace - T).le_opNorm f
  have htri : ‖lin f‖ - ‖f‖ ≤ ‖lin f - f‖ := norm_sub_norm_le (lin f) f
  have hmul : max (energyPerturbConstA α) (energyPerturbConstB α) * ‖f - T f‖ ≤
      max (energyPerturbConstA α) (energyPerturbConstB α) *
        (‖ContinuousLinearMap.id ℝ EnergySpace - T‖ * ‖f‖) :=
    mul_le_mul_of_nonneg_left hdiff hmax_nonneg
  linarith

@[simp] lemma energyFractalOp_apply {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (T : EnergySpace →L[ℝ] EnergySpace)
    (hT : ∀ (g : EnergySpace) (i : Fin 3), (T g).val (sgVertexPt i) = g.val (sgVertexPt i))
    (f : EnergySpace) :
    energyFractalOp α hcond T hT f = energyAlphaFractal α hcond f (T f) (hT f) := rfl

end EnergyAlphaFractalAndOperator

section Theorem33AndRemark34

/-- Direct perturbation bound $\|\mathcal{F}^\alpha_{N,T}(f) - f\|_{\mathcal{E}} \le
\bigl(\|\alpha\|_\infty + 2\sqrt{2\cdot 5^N}\|\alpha\|_{\mathcal{E}}\bigr)
\|\mathcal{F}^\alpha_{N,T}(f) - T f\|_{\mathcal{E}}$. -/
theorem norm_energyFractalOp_sub_self_le {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (T : EnergySpace →L[ℝ] EnergySpace)
    (hT : ∀ (g : EnergySpace) (i : Fin 3), (T g).val (sgVertexPt i) = g.val (sgVertexPt i))
    (f : EnergySpace) :
    ‖energyFractalOp α hcond T hT f - f‖ ≤
      (sgSupNorm (fun w ↦ (α w).val) + 2 * Real.sqrt (2 * 5 ^ N) * sgEnergyMaxNorm α) *
        ‖energyFractalOp α hcond T hT f - T f‖ := by
  let hα := sgSupNorm_lt_one_of_energy_cond hcond
  let Ff := energyFractalOp α hcond T hT f
  let s := sgSupNorm (fun w ↦ (α w).val)
  let E := sgEnergyMax α
  have hs0 : 0 ≤ s := sgSupNorm_nonneg _
  have hE0 : 0 ≤ E := sgEnergyMax_nonneg α
  have hsup : ‖(Ff - f).val‖ ≤ s * ‖(Ff - T f).val‖ := by
    simpa only [Ff, energyFractalOp_apply, sub_val, energyAlphaFractal_val] using
      norm_sgAlphaFractal_sub_le_mul (fun w ↦ (α w).val) hα f.val (T f).val (hT f)
  have henergy : sgEnergy (Ff - f).val ≤
      2 * 5 ^ N * s ^ 2 * sgEnergy (Ff - T f).val + 2 * 5 ^ N * ‖(Ff - T f).val‖ ^ 2 * E := by
    refine csSup_le ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro _ ⟨n, rfl⟩
    have hk : ∀ k : ℕ, sgGraphEnergy (N + k) (Ff - f).val ≤
        2 * 5 ^ N * s ^ 2 * sgEnergy (Ff - T f).val +
          2 * 5 ^ N * ‖(Ff - T f).val‖ ^ 2 * E := by
      intro k
      have h1 : sgGraphEnergy (N + k) ((Ff - f).val) ≤
          2 * 5 ^ N * s ^ 2 * sgGraphEnergy k ((Ff - T f).val) +
            2 * 5 ^ N * ‖(Ff - T f).val‖ ^ 2 * E :=
        sgGraphEnergy_add_sgAlphaFractal_sub_le α hα f (T f) (hT f) k
      have h2 := sgGraphEnergy_le_sgEnergy (Ff - T f) k
      have h3 : 0 ≤ 2 * 5 ^ N * s ^ 2 := by positivity
      nlinarith
    by_cases hn : n ≤ N
    · exact (monotone_sgGraphEnergy (Ff - f).val hn).trans (by simpa using hk 0)
    · push Not at hn; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn.le; exact hk k
  have hsqrt : Real.sqrt (sgEnergy (Ff - f).val) ≤
      2 * Real.sqrt (2 * 5 ^ N) * s * Real.sqrt (sgEnergy (Ff - T f).val) +
        2 * Real.sqrt (2 * 5 ^ N) * Real.sqrt E * ‖(Ff - T f).val‖ := by
    have ht1_nn : 0 ≤ 2 * 5 ^ N * s ^ 2 * sgEnergy (Ff - T f).val :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by norm_num)) (sq_nonneg s))
        (sgEnergy_nonneg _)
    have ht2_nn : 0 ≤ 2 * 5 ^ N * ‖(Ff - T f).val‖ ^ 2 * E :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by norm_num)) (sq_nonneg _)) hE0
    have h_add : Real.sqrt (sgEnergy (Ff - f).val) ≤
        Real.sqrt (2 * 5 ^ N * s ^ 2 * sgEnergy (Ff - T f).val) +
          Real.sqrt (2 * 5 ^ N * ‖(Ff - T f).val‖ ^ 2 * E) :=
      (Real.sqrt_le_sqrt henergy).trans (sqrt_add_le_add_sqrt ht1_nn ht2_nn)
    have ht1 : Real.sqrt (2 * 5 ^ N * s ^ 2 * sgEnergy (Ff - T f).val) ≤
        2 * Real.sqrt (2 * 5 ^ N) * s * Real.sqrt (sgEnergy (Ff - T f).val) := by
      have h25_nonneg : (0 : ℝ) ≤ 2 * 5 ^ N := by positivity
      rw [Real.sqrt_mul (mul_nonneg h25_nonneg (sq_nonneg s)),
        Real.sqrt_mul h25_nonneg, Real.sqrt_sq hs0]
      have hprod_nonneg : 0 ≤ Real.sqrt (2 * 5 ^ N) * s * Real.sqrt (sgEnergy (Ff - T f).val) :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hs0) (Real.sqrt_nonneg _)
      calc Real.sqrt (2 * 5 ^ N) * s * Real.sqrt (sgEnergy (Ff - T f).val)
          ≤ 2 * (Real.sqrt (2 * 5 ^ N) * s * Real.sqrt (sgEnergy (Ff - T f).val)) := by linarith
        _ = 2 * Real.sqrt (2 * 5 ^ N) * s * Real.sqrt (sgEnergy (Ff - T f).val) := by ring
    have ht2 : Real.sqrt (2 * 5 ^ N * ‖(Ff - T f).val‖ ^ 2 * E) ≤
        2 * Real.sqrt (2 * 5 ^ N) * Real.sqrt E * ‖(Ff - T f).val‖ := by
      have h25_nonneg : (0 : ℝ) ≤ 2 * 5 ^ N := by positivity
      rw [Real.sqrt_mul (mul_nonneg h25_nonneg (sq_nonneg _)),
        Real.sqrt_mul h25_nonneg, Real.sqrt_sq (norm_nonneg _)]
      have hprod_nonneg : 0 ≤ Real.sqrt (2 * 5 ^ N) * ‖(Ff - T f).val‖ * Real.sqrt E :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _)
      calc Real.sqrt (2 * 5 ^ N) * ‖(Ff - T f).val‖ * Real.sqrt E
          ≤ 2 * (Real.sqrt (2 * 5 ^ N) * ‖(Ff - T f).val‖ * Real.sqrt E) := by linarith
        _ = 2 * Real.sqrt (2 * 5 ^ N) * Real.sqrt E * ‖(Ff - T f).val‖ := by ring
    linarith
  have hs_le : s ≤ sgEnergyMaxNorm α := sgSupNorm_le_sgEnergyMaxNorm α
  have hE_le : Real.sqrt E ≤ sgEnergyMaxNorm α := sqrt_sgEnergyMax_le_sgEnergyMaxNorm α
  have h25 : 0 ≤ 2 * Real.sqrt (2 * 5 ^ N) := by positivity
  have hc1 : s + 2 * Real.sqrt (2 * 5 ^ N) * Real.sqrt E ≤
      s + 2 * Real.sqrt (2 * 5 ^ N) * sgEnergyMaxNorm α := by gcongr
  have hc2 : 2 * Real.sqrt (2 * 5 ^ N) * s ≤
      s + 2 * Real.sqrt (2 * 5 ^ N) * sgEnergyMaxNorm α := by
    nlinarith [sgSupNorm_nonneg (fun w ↦ (α w).val)]
  calc ‖Ff - f‖
      = ‖(Ff - f).val‖ + Real.sqrt (sgEnergy (Ff - f).val) := norm_energySpace_def _
    _ ≤ (s + 2 * Real.sqrt (2 * 5 ^ N) * Real.sqrt E) * ‖(Ff - T f).val‖ +
          (2 * Real.sqrt (2 * 5 ^ N) * s) * Real.sqrt (sgEnergy (Ff - T f).val) := by linarith
    _ ≤ (s + 2 * Real.sqrt (2 * 5 ^ N) * sgEnergyMaxNorm α) * ‖(Ff - T f).val‖ +
          (s + 2 * Real.sqrt (2 * 5 ^ N) * sgEnergyMaxNorm α) *
            Real.sqrt (sgEnergy (Ff - T f).val) := by gcongr
    _ = (s + 2 * Real.sqrt (2 * 5 ^ N) * sgEnergyMaxNorm α) * ‖Ff - T f‖ := by
        rw [norm_energySpace_def]; ring

/-- **Theorem 3.3 (1)** (`\label{thm33}`, item 1): perturbation error bound
$\|\mathcal{F}^\alpha_{N,T}(f) - f\|_{\mathcal{E}} \le \max\{A, B\}\|f - T f\|_{\mathcal{E}}$
for every $f \in \mathrm{dom}(\mathcal{E})$. -/
theorem energyFractalOp_perturbation_error {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (T : EnergySpace →L[ℝ] EnergySpace)
    (hT : ∀ (g : EnergySpace) (i : Fin 3), (T g).val (sgVertexPt i) = g.val (sgVertexPt i))
    (f : EnergySpace) :
    ‖energyFractalOp α hcond T hT f - f‖ ≤
      max (energyPerturbConstA α) (energyPerturbConstB α) * ‖f - T f‖ :=
  norm_energyAlphaFractal_sub_le α hcond f (T f) (hT f)

/-- **Theorem 3.3 (1), vanishing scaling** (`\label{thm33}`, item 1): when
$\|\alpha\|_{\mathcal{E}} = 0$, $\mathcal{F}^\alpha_{N,T} = \mathrm{Id}$. -/
theorem energyFractalOp_eq_id_of_sgEnergyMaxNorm_eq_zero {N : ℕ}
    (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (T : EnergySpace →L[ℝ] EnergySpace)
    (hT : ∀ (g : EnergySpace) (i : Fin 3), (T g).val (sgVertexPt i) = g.val (sgVertexPt i))
    (hα₀ : sgEnergyMaxNorm α = 0) :
    energyFractalOp α hcond T hT = ContinuousLinearMap.id ℝ EnergySpace := by
  have hval0 : (fun w : Fin N → Fin 3 ↦ (α w).val) = 0 := by
    funext w
    have hw : ‖α w‖ = 0 := le_antisymm (hα₀ ▸ norm_le_sgEnergyMaxNorm α w) (norm_nonneg _)
    exact congr_arg EnergySpace.val (norm_eq_zero.mp hw)
  ext f : 2
  simpa only [energyFractalOp_apply, energyAlphaFractal_val, id_apply] using
    sgAlphaFractal_zero_scale (sgSupNorm_lt_one_of_energy_cond hcond) f.val (T f).val (hT f) hval0

/-- **Theorem 3.3 (1), identity base operator** (`\label{thm33}`, item 1): when $T = \mathrm{Id}$,
$\mathcal{F}^\alpha_{N,T} = \mathrm{Id}$. -/
theorem energyFractalOp_eq_id_of_eq_id {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (T : EnergySpace →L[ℝ] EnergySpace)
    (hT : ∀ (g : EnergySpace) (i : Fin 3), (T g).val (sgVertexPt i) = g.val (sgVertexPt i))
    (hTid : T = ContinuousLinearMap.id ℝ EnergySpace) :
    energyFractalOp α hcond T hT = ContinuousLinearMap.id ℝ EnergySpace := by
  ext f : 2
  have hTf : (T f).val = f.val := by rw [hTid]; rfl
  simpa only [energyFractalOp_apply, energyAlphaFractal_val, id_apply] using
    sgAlphaFractal_eq_self_of_eq (fun w ↦ (α w).val) (sgSupNorm_lt_one_of_energy_cond hcond)
      f.val (T f).val (hT f) hTf

/-- **Theorem 3.3 (2)** (`\label{thm33}`, item 2): operator-norm upper bound
$\|\mathcal{F}^\alpha_{N,T}\| \le 1 + \max\{A, B\}\|\mathrm{Id} - T\|$. -/
theorem energyFractalOp_opNorm_le {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (T : EnergySpace →L[ℝ] EnergySpace)
    (hT : ∀ (g : EnergySpace) (i : Fin 3), (T g).val (sgVertexPt i) = g.val (sgVertexPt i)) :
    ‖energyFractalOp α hcond T hT‖ ≤
      1 + max (energyPerturbConstA α) (energyPerturbConstB α) *
        ‖ContinuousLinearMap.id ℝ EnergySpace - T‖ :=
  opNorm_le_one_add_mul_opNorm_id_sub (energyFractalOp α hcond T hT) T
    ((energyPerturbConstA_nonneg hcond).trans (le_max_left _ _))
    (energyFractalOp_perturbation_error α hcond T hT)

/-- **Theorem 3.3 (3)** (`\label{thm33}`, item 3): if $(\|\alpha\|_\infty +
2\sqrt{2\cdot 5^N}\|\alpha\|_{\mathcal{E}})\|T\| < 1$, then $\mathcal{F}^\alpha_{N,T}$ is
bounded from below, antilipschitz, and injective. -/
theorem energyFractalOp_antilipschitz_and_injective {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (T : EnergySpace →L[ℝ] EnergySpace)
    (hT : ∀ (g : EnergySpace) (i : Fin 3), (T g).val (sgVertexPt i) = g.val (sgVertexPt i))
    (hsmall : (sgSupNorm (fun w ↦ (α w).val) +
      2 * Real.sqrt (2 * 5 ^ N) * sgEnergyMaxNorm α) * ‖T‖ < 1) :
    let c := sgSupNorm (fun w ↦ (α w).val) + 2 * Real.sqrt (2 * 5 ^ N) * sgEnergyMaxNorm α
    (∀ f : EnergySpace, ((1 - c * ‖T‖) / (1 + c)) * ‖f‖ ≤ ‖energyFractalOp α hcond T hT f‖) ∧
      AntilipschitzWith (Real.toNNReal ((1 + c) / (1 - c * ‖T‖)))
        (energyFractalOp α hcond T hT) ∧
      Function.Injective (energyFractalOp α hcond T hT) := by
  have hc₀ : 0 ≤ sgSupNorm (fun w ↦ (α w).val) +
      2 * Real.sqrt (2 * 5 ^ N) * sgEnergyMaxNorm α := by
    have := sgSupNorm_nonneg (fun w ↦ (α w).val)
    have := sgEnergyMaxNorm_nonneg α
    positivity
  exact antilipschitz_and_injective_of_perturbation (energyFractalOp α hcond T hT) T hc₀ hsmall
    (norm_energyFractalOp_sub_self_le α hcond T hT)

/-- **Theorem 3.3 (3), inverse-norm form** (`\label{thm33}`, item 3): when $T \ne 0$ and
$\|\alpha\|_\infty + 2\sqrt{2\cdot 5^N}\|\alpha\|_{\mathcal{E}} < \|T\|^{-1}$,
$\mathcal{F}^\alpha_{N,T}$ is bounded from below and injective. -/
theorem energyFractalOp_antilipschitz_and_injective_of_lt_inv {N : ℕ}
    (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (T : EnergySpace →L[ℝ] EnergySpace)
    (hT : ∀ (g : EnergySpace) (i : Fin 3), (T g).val (sgVertexPt i) = g.val (sgVertexPt i))
    (hT0 : T ≠ 0)
    (hsmall : sgSupNorm (fun w ↦ (α w).val) + 2 * Real.sqrt (2 * 5 ^ N) * sgEnergyMaxNorm α <
      ‖T‖⁻¹) :
    Function.Injective (energyFractalOp α hcond T hT) := by
  rw [inv_eq_one_div, lt_div_iff₀ (norm_pos_iff.mpr hT0)] at hsmall
  exact (energyFractalOp_antilipschitz_and_injective α hcond T hT hsmall).2.2

/-- Bundled continuous linear automorphism $\mathcal{F}^\alpha_{N,T} : \mathrm{dom}(\mathcal{E})
\simeqL[\mathbb{R}] \mathrm{dom}(\mathcal{E})$ when $c := \|\alpha\|_\infty +
2\sqrt{2\cdot 5^N}\|\alpha\|_{\mathcal{E}}$ satisfies $c < 1$ and $c\|T\| < 1$. -/
noncomputable def energyFractalEquiv {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (T : EnergySpace →L[ℝ] EnergySpace)
    (hT : ∀ (g : EnergySpace) (i : Fin 3), (T g).val (sgVertexPt i) = g.val (sgVertexPt i))
    (hc1 : sgSupNorm (fun w ↦ (α w).val) + 2 * Real.sqrt (2 * 5 ^ N) * sgEnergyMaxNorm α < 1)
    (hcT : (sgSupNorm (fun w ↦ (α w).val) +
      2 * Real.sqrt (2 * 5 ^ N) * sgEnergyMaxNorm α) * ‖T‖ < 1) :
    EnergySpace ≃L[ℝ] EnergySpace :=
  casazzaChristensenEquivOfPerturbation (energyFractalOp α hcond T hT) T
    (by
      have := sgSupNorm_nonneg (fun w ↦ (α w).val)
      have := sgEnergyMaxNorm_nonneg α
      positivity)
    hc1 hcT (norm_energyFractalOp_sub_self_le α hcond T hT)

@[simp] lemma coe_energyFractalEquiv {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (T : EnergySpace →L[ℝ] EnergySpace)
    (hT : ∀ (g : EnergySpace) (i : Fin 3), (T g).val (sgVertexPt i) = g.val (sgVertexPt i))
    (hc1 : sgSupNorm (fun w ↦ (α w).val) + 2 * Real.sqrt (2 * 5 ^ N) * sgEnergyMaxNorm α < 1)
    (hcT : (sgSupNorm (fun w ↦ (α w).val) +
      2 * Real.sqrt (2 * 5 ^ N) * sgEnergyMaxNorm α) * ‖T‖ < 1) :
    (energyFractalEquiv α hcond T hT hc1 hcT : EnergySpace →L[ℝ] EnergySpace) =
      energyFractalOp α hcond T hT :=
  coe_casazzaChristensenEquivOfPerturbation _ _ _ _ _ _

/-- **Theorem 3.3 (4)** (`\label{thm33}`, item 4): under $c < 1$ and $c\|T\| < 1$ where
$c = \|\alpha\|_\infty + 2\sqrt{2\cdot 5^N}\|\alpha\|_{\mathcal{E}}$, $\mathcal{F}^\alpha_{N,T}$
is a topological automorphism of $\mathrm{dom}(\mathcal{E})$ whose inverse satisfies
$\frac{1 - c}{1 + c\|T\|} \le \|(\mathcal{F}^\alpha_{N,T})^{-1}\| \le
\frac{1 + c}{1 - c\|T\|}$. -/
theorem energyFractalOp_is_topological_automorphism {N : ℕ}
    (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (T : EnergySpace →L[ℝ] EnergySpace)
    (hT : ∀ (g : EnergySpace) (i : Fin 3), (T g).val (sgVertexPt i) = g.val (sgVertexPt i))
    (hc1 : sgSupNorm (fun w ↦ (α w).val) + 2 * Real.sqrt (2 * 5 ^ N) * sgEnergyMaxNorm α < 1)
    (hcT : (sgSupNorm (fun w ↦ (α w).val) +
      2 * Real.sqrt (2 * 5 ^ N) * sgEnergyMaxNorm α) * ‖T‖ < 1) :
    let c := sgSupNorm (fun w ↦ (α w).val) + 2 * Real.sqrt (2 * 5 ^ N) * sgEnergyMaxNorm α
    ∃ e : EnergySpace ≃L[ℝ] EnergySpace,
      (e : EnergySpace →L[ℝ] EnergySpace) = energyFractalOp α hcond T hT ∧
      (1 - c) / (1 + c * ‖T‖) ≤ ‖(e.symm : EnergySpace →L[ℝ] EnergySpace)‖ ∧
      ‖(e.symm : EnergySpace →L[ℝ] EnergySpace)‖ ≤ (1 + c) / (1 - c * ‖T‖) := by
  let c := sgSupNorm (fun w ↦ (α w).val) + 2 * Real.sqrt (2 * 5 ^ N) * sgEnergyMaxNorm α
  have hc₀ : 0 ≤ c := by
    have := sgSupNorm_nonneg (fun w ↦ (α w).val)
    have := sgEnergyMaxNorm_nonneg α
    positivity
  obtain ⟨e, he, hup, hlow⟩ := casazzaChristensenEquiv_of_perturbation
    (energyFractalOp α hcond T hT) T hc₀ hc1 hcT
    (norm_energyFractalOp_sub_self_le α hcond T hT)
  exact ⟨e, he, hlow inferInstance, hup⟩

/-- **Theorem 3.3 (4), $\min\{1, \|T\|^{-1}\}$ form** (`\label{thm33}`, item 4): when $T \ne 0$
and $c < \min\{1, \|T\|^{-1}\}$, $\mathcal{F}^\alpha_{N,T}$ is a topological automorphism with the
two-sided inverse operator-norm bounds. -/
theorem energyFractalOp_is_topological_automorphism_of_lt_min_inv {N : ℕ}
    (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (T : EnergySpace →L[ℝ] EnergySpace)
    (hT : ∀ (g : EnergySpace) (i : Fin 3), (T g).val (sgVertexPt i) = g.val (sgVertexPt i))
    (hT0 : T ≠ 0)
    (hmin : sgSupNorm (fun w ↦ (α w).val) + 2 * Real.sqrt (2 * 5 ^ N) * sgEnergyMaxNorm α <
      min 1 ‖T‖⁻¹) :
    let c := sgSupNorm (fun w ↦ (α w).val) + 2 * Real.sqrt (2 * 5 ^ N) * sgEnergyMaxNorm α
    ∃ e : EnergySpace ≃L[ℝ] EnergySpace,
      (e : EnergySpace →L[ℝ] EnergySpace) = energyFractalOp α hcond T hT ∧
      (1 - c) / (1 + c * ‖T‖) ≤ ‖(e.symm : EnergySpace →L[ℝ] EnergySpace)‖ ∧
      ‖(e.symm : EnergySpace →L[ℝ] EnergySpace)‖ ≤ (1 + c) / (1 - c * ‖T‖) := by
  have h2 := (lt_min_iff.mp hmin).2
  rw [inv_eq_one_div, lt_div_iff₀ (norm_pos_iff.mpr hT0)] at h2
  exact energyFractalOp_is_topological_automorphism α hcond T hT (lt_min_iff.mp hmin).1 h2

/-- Every fixed point of $T$ is a fixed point of $\mathcal{F}^\alpha_{N,T}$. -/
theorem energyFractalOp_fixed_of_fixed {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (T : EnergySpace →L[ℝ] EnergySpace)
    (hT : ∀ (g : EnergySpace) (i : Fin 3), (T g).val (sgVertexPt i) = g.val (sgVertexPt i))
    (g : EnergySpace) (hg : T g = g) :
    energyFractalOp α hcond T hT g = g := by
  ext1
  have hval : (T g).val = g.val := congr_arg EnergySpace.val hg
  simpa only [energyFractalOp_apply, energyAlphaFractal_val] using
    sgAlphaFractal_eq_self_of_eq (fun w ↦ (α w).val) (sgSupNorm_lt_one_of_energy_cond hcond)
      g.val (T g).val (hT g) hval

/-- **Theorem 3.3 (5), forward part** (`\label{thm33}`, item 5): when $\|\alpha\|_\infty \ne 0$,
every fixed point of $T$ is a fixed point of $\mathcal{F}^\alpha_{N,T}$. -/
theorem energyFractalOp_fixed_of_fixed_of_supNorm_ne_zero {N : ℕ}
    (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (T : EnergySpace →L[ℝ] EnergySpace)
    (hT : ∀ (g : EnergySpace) (i : Fin 3), (T g).val (sgVertexPt i) = g.val (sgVertexPt i))
    (_hα_ne : sgSupNorm (fun w ↦ (α w).val) ≠ 0)
    (g : EnergySpace) (hg : T g = g) :
    energyFractalOp α hcond T hT g = g :=
  energyFractalOp_fixed_of_fixed α hcond T hT g hg

/-- **Theorem 3.3 (5), converse part** (`\label{thm33}`, item 5): if at least one $\alpha_w$ is
nowhere vanishing on $SG$, then every fixed point of $\mathcal{F}^\alpha_{N,T}$ is a fixed point
of $T$. -/
theorem fixed_of_energyFractalOp_fixed {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (T : EnergySpace →L[ℝ] EnergySpace)
    (hT : ∀ (g : EnergySpace) (i : Fin 3), (T g).val (sgVertexPt i) = g.val (sgVertexPt i))
    (hnz : ∃ w : Fin N → Fin 3, ∀ x : sierpinskiGasket, (α w).val x ≠ 0)
    (g : EnergySpace) (hg : energyFractalOp α hcond T hT g = g) :
    T g = g := by
  obtain ⟨w, hw⟩ := hnz
  ext u : 2
  have hsub := congr_arg (fun f : EnergySpace ↦ f.val (sgSubMap w u)) hg
  simp only [energyFractalOp_apply, energyAlphaFractal_val, sgAlphaFractal_sgSubMap] at hsub
  have hval_eq : ((energyFractalOp α hcond T hT) g).val u = g.val u :=
    congr_arg (fun f : EnergySpace ↦ f.val u) hg
  rw [energyFractalOp_apply, energyAlphaFractal_val] at hval_eq
  rw [hval_eq] at hsub
  have hmul : (α w).val u * (g.val u - (T g).val u) = 0 := by linarith
  have hdiff : g.val u - (T g).val u = 0 := (mul_eq_zero.mp hmul).resolve_left (hw u)
  linarith

/-- **Theorem 3.3 (5)** (`\label{thm33}`, item 5): combined fixed-point correspondence for
$\mathcal{F}^\alpha_{N,T}$ and $T$. -/
theorem energyFractalOp_fixed_points {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (T : EnergySpace →L[ℝ] EnergySpace)
    (hT : ∀ (g : EnergySpace) (i : Fin 3), (T g).val (sgVertexPt i) = g.val (sgVertexPt i)) :
    (sgSupNorm (fun w ↦ (α w).val) ≠ 0 →
      ∀ g : EnergySpace, T g = g → energyFractalOp α hcond T hT g = g) ∧
    ((∃ w : Fin N → Fin 3, ∀ x : sierpinskiGasket, (α w).val x ≠ 0) →
      ∀ g : EnergySpace, energyFractalOp α hcond T hT g = g → T g = g) :=
  ⟨energyFractalOp_fixed_of_fixed_of_supNorm_ne_zero α hcond T hT,
    fixed_of_energyFractalOp_fixed α hcond T hT⟩

/-- **Theorem 3.3 (6)** (`\label{thm33}`, item 6): if $1$ belongs to the point spectrum of $T$,
then $\|\mathcal{F}^\alpha_{N,T}\| \ge 1$. -/
theorem one_le_opNorm_energyFractalOp_of_eigenvalue_one {N : ℕ}
    (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (T : EnergySpace →L[ℝ] EnergySpace)
    (hT : ∀ (g : EnergySpace) (i : Fin 3), (T g).val (sgVertexPt i) = g.val (sgVertexPt i))
    (heig : ∃ f : EnergySpace, f ≠ 0 ∧ T f = f) :
    1 ≤ ‖energyFractalOp α hcond T hT‖ :=
  one_le_norm_of_eigenvalue_one (energyFractalOp α hcond T hT) T heig
    (energyFractalOp_fixed_of_fixed α hcond T hT)

/-- **Theorem 3.3 (7)** (`\label{thm33}`, item 7): under $c < 1$ and $c\|T\| < 1$,
$\mathcal{F}^\alpha_{N,T}$ is not a compact operator on $\mathrm{dom}(\mathcal{E})$. -/
theorem not_isCompactOperator_energyFractalOp {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (T : EnergySpace →L[ℝ] EnergySpace)
    (hT : ∀ (g : EnergySpace) (i : Fin 3), (T g).val (sgVertexPt i) = g.val (sgVertexPt i))
    (hc1 : sgSupNorm (fun w ↦ (α w).val) + 2 * Real.sqrt (2 * 5 ^ N) * sgEnergyMaxNorm α < 1)
    (hcT : (sgSupNorm (fun w ↦ (α w).val) +
      2 * Real.sqrt (2 * 5 ^ N) * sgEnergyMaxNorm α) * ‖T‖ < 1) :
    ¬ IsCompactOperator (energyFractalOp α hcond T hT) := by
  rw [← coe_energyFractalEquiv α hcond T hT hc1 hcT]
  exact not_isCompactOperator_of_equiv (energyFractalEquiv α hcond T hT hc1 hcT)
    not_finiteDimensional_energySpace

/-- **Theorem 3.3 (8)** (`\label{thm33}`, item 8): under $c < 1$ and $c\|T\| < 1$,
$\mathcal{F}^\alpha_{N,T}$ is a Fredholm operator of index $0$ on $\mathrm{dom}(\mathcal{E})$. -/
theorem isFredholm_and_index_eq_zero_energyFractalOp {N : ℕ}
    (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (T : EnergySpace →L[ℝ] EnergySpace)
    (hT : ∀ (g : EnergySpace) (i : Fin 3), (T g).val (sgVertexPt i) = g.val (sgVertexPt i))
    (hc1 : sgSupNorm (fun w ↦ (α w).val) + 2 * Real.sqrt (2 * 5 ^ N) * sgEnergyMaxNorm α < 1)
    (hcT : (sgSupNorm (fun w ↦ (α w).val) +
      2 * Real.sqrt (2 * 5 ^ N) * sgEnergyMaxNorm α) * ‖T‖ < 1) :
    (energyFractalOp α hcond T hT).IsFredholm ∧
      (energyFractalOp α hcond T hT).index = 0 := by
  rw [← coe_energyFractalEquiv α hcond T hT hc1 hcT]
  exact isFredholm_and_index_eq_zero_of_equiv (energyFractalEquiv α hcond T hT hc1 hcT)

/-- **Theorem 3.3** (`\label{thm33}`, `main2.tex`, lines 502–630):
combined summary of all eight properties of the energy-space fractal operator
$\mathcal{F}^\alpha_{N,T}$ on $\mathrm{dom}(\mathcal{E})$. -/
theorem theorem_3_3 {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace)
    (hcond : sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4))
    (T : EnergySpace →L[ℝ] EnergySpace)
    (hT : ∀ (g : EnergySpace) (i : Fin 3), (T g).val (sgVertexPt i) = g.val (sgVertexPt i)) :
    let F := energyFractalOp α hcond T hT
    let c := sgSupNorm (fun w ↦ (α w).val) + 2 * Real.sqrt (2 * 5 ^ N) * sgEnergyMaxNorm α
    (∀ f : EnergySpace, ‖F f - f‖ ≤
      max (energyPerturbConstA α) (energyPerturbConstB α) * ‖f - T f‖) ∧
    ((sgEnergyMaxNorm α = 0 ∨ T = ContinuousLinearMap.id ℝ EnergySpace) →
      F = ContinuousLinearMap.id ℝ EnergySpace) ∧
    (‖F‖ ≤ 1 + max (energyPerturbConstA α) (energyPerturbConstB α) *
      ‖ContinuousLinearMap.id ℝ EnergySpace - T‖) ∧
    (c * ‖T‖ < 1 →
      (∀ f : EnergySpace, ((1 - c * ‖T‖) / (1 + c)) * ‖f‖ ≤ ‖F f‖) ∧
      Function.Injective F) ∧
    (c < 1 ∧ c * ‖T‖ < 1 →
      ∃ e : EnergySpace ≃L[ℝ] EnergySpace,
        (e : EnergySpace →L[ℝ] EnergySpace) = F ∧
        (1 - c) / (1 + c * ‖T‖) ≤ ‖(e.symm : EnergySpace →L[ℝ] EnergySpace)‖ ∧
        ‖(e.symm : EnergySpace →L[ℝ] EnergySpace)‖ ≤ (1 + c) / (1 - c * ‖T‖)) ∧
    ((sgSupNorm (fun w ↦ (α w).val) ≠ 0 → ∀ g : EnergySpace, T g = g → F g = g) ∧
     ((∃ w : Fin N → Fin 3, ∀ x : sierpinskiGasket, (α w).val x ≠ 0) →
       ∀ g : EnergySpace, F g = g → T g = g)) ∧
    ((∃ f : EnergySpace, f ≠ 0 ∧ T f = f) → 1 ≤ ‖F‖) ∧
    (c < 1 ∧ c * ‖T‖ < 1 → ¬ IsCompactOperator F) ∧
    (c < 1 ∧ c * ‖T‖ < 1 → F.IsFredholm ∧ F.index = 0) :=
  ⟨energyFractalOp_perturbation_error α hcond T hT,
   fun h ↦ h.elim (energyFractalOp_eq_id_of_sgEnergyMaxNorm_eq_zero α hcond T hT)
     (energyFractalOp_eq_id_of_eq_id α hcond T hT),
   energyFractalOp_opNorm_le α hcond T hT,
   fun h ↦ ⟨(energyFractalOp_antilipschitz_and_injective α hcond T hT h).1,
     (energyFractalOp_antilipschitz_and_injective α hcond T hT h).2.2⟩,
   fun ⟨hc1, hcT⟩ ↦ energyFractalOp_is_topological_automorphism α hcond T hT hc1 hcT,
   energyFractalOp_fixed_points α hcond T hT,
   one_le_opNorm_energyFractalOp_of_eigenvalue_one α hcond T hT,
   fun ⟨hc1, hcT⟩ ↦ not_isCompactOperator_energyFractalOp α hcond T hT hc1 hcT,
   fun ⟨hc1, hcT⟩ ↦ isFredholm_and_index_eq_zero_energyFractalOp α hcond T hT hc1 hcT⟩

/-- **Remark 3.4** (`main2.tex`, lines 634–644): when every scaling
function $\alpha_w$ is constant on $SG$, $\mathcal{E}(\alpha) = 0$. -/
lemma sgEnergyMax_eq_zero_of_const {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace)
    (hconst : ∀ w : Fin N → Fin 3, ∃ c : ℝ, (α w).val = ContinuousMap.const sierpinskiGasket c) :
    sgEnergyMax α = 0 := by
  rw [sgEnergyMax_def]
  refine le_antisymm ((Finset.sup'_le_iff _ _).mpr fun w _ ↦ ?_) (sgEnergyMax_nonneg α)
  obtain ⟨c, hc⟩ := hconst w
  rw [hc, sgEnergy_const]

/-- **Remark 3.4** (`main2.tex`, lines 634–644): for constant
scaling functions $\alpha_w$, the energy-space existence condition $\|\alpha\|_\infty^2 +
2\mathcal{E}(\alpha) < \frac{1}{5^N \cdot 4}$ reduces to
$\|\alpha\|_\infty < \frac{1}{2\sqrt{5^N}}$. -/
theorem energy_cond_iff_of_const_scaling {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace)
    (hconst : ∀ w : Fin N → Fin 3, ∃ c : ℝ, (α w).val = ContinuousMap.const sierpinskiGasket c) :
    sgSupNorm (fun w ↦ (α w).val) ^ 2 + 2 * sgEnergyMax α < 1 / (5 ^ N * 4) ↔
      sgSupNorm (fun w ↦ (α w).val) < 1 / (2 * Real.sqrt (5 ^ N)) := by
  rw [sgEnergyMax_eq_zero_of_const α hconst, mul_zero, add_zero]
  set s := sgSupNorm (fun w ↦ (α w).val)
  have hs0 : 0 ≤ s := sgSupNorm_nonneg _
  have h5 : (0 : ℝ) < 5 ^ N := by positivity
  have hr : (0 : ℝ) < 2 * Real.sqrt (5 ^ N) := by positivity
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 5 ^ N * 4), lt_div_iff₀ hr]
  have hsq_id : (2 * Real.sqrt (5 ^ N)) ^ 2 = 5 ^ N * 4 := by
    calc (2 * Real.sqrt (5 ^ N)) ^ 2 = 4 * (Real.sqrt (5 ^ N)) ^ 2 := by ring
      _ = 4 * 5 ^ N := by rw [Real.sq_sqrt h5.le]
      _ = 5 ^ N * 4 := by ring
  constructor
  · intro h
    have hlt : (s * (2 * Real.sqrt (5 ^ N))) ^ 2 < 1 ^ 2 := by
      calc (s * (2 * Real.sqrt (5 ^ N))) ^ 2
          = s ^ 2 * (2 * Real.sqrt (5 ^ N)) ^ 2 := by ring
        _ = s ^ 2 * (5 ^ N * 4) := by rw [hsq_id]
        _ < 1 ^ 2 := by linarith
    nlinarith [mul_nonneg hs0 hr.le]
  · intro h
    have hlt : (s * (2 * Real.sqrt (5 ^ N))) ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ h (mul_nonneg hs0 hr.le) (by norm_num)
    calc s ^ 2 * (5 ^ N * 4)
        = s ^ 2 * (2 * Real.sqrt (5 ^ N)) ^ 2 := by rw [hsq_id]
      _ = (s * (2 * Real.sqrt (5 ^ N))) ^ 2 := by ring
      _ < 1 := by linarith

/-- **Remark 3.4**, constant-scaling fractal operator (`main2.tex`,
lines 634–644): when each $\alpha_w$ is constant and $\|\alpha\|_\infty < \frac{1}{2\sqrt{5^N}}$,
$\mathcal{F}^\alpha_{N,T}$ is well-defined on $\mathrm{dom}(\mathcal{E})$ and satisfies the
perturbation error bound. -/
theorem energyFractalOp_const_scaling_perturbation {N : ℕ} (α : (Fin N → Fin 3) → EnergySpace)
    (hconst : ∀ w : Fin N → Fin 3, ∃ c : ℝ, (α w).val = ContinuousMap.const sierpinskiGasket c)
    (hα : sgSupNorm (fun w ↦ (α w).val) < 1 / (2 * Real.sqrt (5 ^ N)))
    (T : EnergySpace →L[ℝ] EnergySpace)
    (hT : ∀ (g : EnergySpace) (i : Fin 3), (T g).val (sgVertexPt i) = g.val (sgVertexPt i))
    (f : EnergySpace) :
    ‖energyFractalOp α ((energy_cond_iff_of_const_scaling α hconst).mpr hα) T hT f - f‖ ≤
      max (energyPerturbConstA α) (energyPerturbConstB α) * ‖f - T f‖ :=
  energyFractalOp_perturbation_error α ((energy_cond_iff_of_const_scaling α hconst).mpr hα) T hT f

end Theorem33AndRemark34

end Papers.arxiv_2508_14436
