module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niels Krausch, Martin Doff-Sotta, Mark
   Cannon, Peter Neubauer, Mariano Nicolas Cruz Bournazou, "Deep learning adaptive Model
   Predictive Control of Fed-Batch Cultivations", arXiv:2502.01488,
   https://arxiv.org/abs/2502.01488v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_01488.AdaptiveMPCRecursion

/-!
# Joint Non-Vacuity Witnesses for Closed-Loop Nominal and Adaptive DC-TMPC

Constructs explicit non-degenerate fed-batch bioreactor witnesses proving that all standing,
initial-feasibility, terminal-invariance, disturbance-box, and online set-membership LP update
hypotheses of `nominal_mpc_feasible_all_steps_of_feasible_init`,
`adaptive_mpc_feasible_all_steps_of_feasible_init`, and `adaptive_mpc_feasible_of_setMembershipLP`
are jointly inhabitable on the concrete bioreactor domain
`(stateConstraintSet, controlConstraintSet, terminalStateBound, terminalRefControl,
simDisturbanceSet)`.

## Main declarations

- `exists_nominal_mpc_all_steps_standing_hypotheses`: joint non-vacuity witness for
  `nominal_mpc_feasible_all_steps_of_feasible_init`.
- `exists_adaptive_mpc_all_steps_standing_hypotheses`: joint non-vacuity witness for
  `adaptive_mpc_feasible_all_steps_of_feasible_init`.
- `exists_adaptive_mpc_setMembershipLP_standing_hypotheses`: joint non-vacuity witness for
  `adaptive_mpc_feasible_of_setMembershipLP`.

## Source correspondence

- Terminal shutdown regime & infinite-horizon recursive feasibility
  (`batch_bioreactor_tmpc.tex:531, 566, 585-591, 643-660, 710-712, 726-731`) ->
  `exists_nominal_mpc_all_steps_standing_hypotheses`,
  `exists_adaptive_mpc_all_steps_standing_hypotheses`,
  `exists_adaptive_mpc_setMembershipLP_standing_hypotheses`

## Formalization Notes

None in this module.
-/

public section

open Matrix Set BigOperators

namespace Papers.arxiv_2502_01488

/-! ### 1. Private Non-Degenerate Bioreactor Witness Dynamics and Bounds -/

private def witnessF₁ (x : Fin 4 → ℝ) (u : ℝ) : Fin 4 → ℝ :=
  fun i ↦ (1e-5 : ℝ) * x i ^ 2 + (1e-5 : ℝ) * u ^ 2

private def witnessF₂ (x : Fin 4 → ℝ) (_ : ℝ) : Fin 4 → ℝ :=
  fun i ↦ x i + (1e-5 : ℝ) * x i ^ 2

private def witnessPhi (x : Fin 4 → ℝ) (_ : ℝ) : Fin 4 → ℝ :=
  (0.01 : ℝ) • x + ![1, 0.02, 0.5, 1]

private def witnessKfn (_ : Fin 4 → ℝ) (_ : ℝ) : Fin 4 → ℝ :=
  ![0, 0.005, 0, 0]

private def witnessF₁fn (x : Fin 4 → ℝ) (u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r col ↦
    (if r = col then (2e-5 : ℝ) * x r else 0) + (2e-5 : ℝ) * u * witnessKfn x u col

private def witnessB₁fn (_ : Fin 4 → ℝ) (u : ℝ) : Fin 4 → ℝ :=
  fun _ ↦ (2e-5 : ℝ) * u

private def witnessF₂fn (x : Fin 4 → ℝ) (_ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r col ↦ if r = col then 1 + (2e-5 : ℝ) * x r else 0

private def witnessB₂fn (_ : Fin 4 → ℝ) (_ : ℝ) : Fin 4 → ℝ :=
  0

private def witnessG₁ (x : Fin 4 → ℝ) (u : ℝ) : Fin 2 → ℝ :=
  ![(1e-7 : ℝ) * x 1 ^ 2, (1e-7 : ℝ) * u ^ 2]

private def witnessG₂ (x : Fin 4 → ℝ) (_ : ℝ) : Fin 2 → ℝ :=
  ![(1e-7 : ℝ) * x 0 ^ 2, (1e-7 : ℝ) * x 3 ^ 2]

private def witnessG₁fn (x : Fin 4 → ℝ) (u : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun m col ↦
    match m with
    | 0 => if col = 1 then (2e-7 : ℝ) * x 1 else 0
    | 1 => (2e-7 : ℝ) * u * witnessKfn x u col

private def witnessBg₁fn (_ : Fin 4 → ℝ) (u : ℝ) : Fin 2 → ℝ :=
  ![0, (2e-7 : ℝ) * u]

private def witnessG₂fn (x : Fin 4 → ℝ) (_ : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun m col ↦
    match m with
    | 0 => if col = 0 then (2e-7 : ℝ) * x 0 else 0
    | 1 => if col = 3 then (2e-7 : ℝ) * x 3 else 0

private def witnessBg₂fn (_ : Fin 4 → ℝ) (_ : ℝ) : Fin 2 → ℝ :=
  0

private def witnessX0 : Fin 4 → ℝ :=
  ![1, 0.025, 0.5, 1]

private def witnessAlpha0 : Fin 4 → ℝ :=
  ![0.012, 0.002, 0.002, 0.012]

private def witnessBeta0 : ℝ :=
  0.025

private def witnessDisturbance : Fin 4 → ℝ :=
  ![1e-2, 1e-3, 1e-3, 1e-2]

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  match i with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr (Or.inl rfl))
  | 3 => exact Or.inr (Or.inr (Or.inr rfl))

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr rfl

private lemma vec4_0 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 0 = a := rfl
private lemma vec4_1 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 1 = b := rfl
private lemma vec4_2 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 2 = c := rfl
private lemma vec4_3 (a b c d : ℝ) : (![a, b, c, d] : Fin 4 → ℝ) 3 = d := rfl
private lemma vec2_0 (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 0 = a := rfl
private lemma vec2_1 (a b : ℝ) : (![a, b] : Fin 2 → ℝ) 1 = b := rfl

private lemma dotProduct_fin2 (u v : Fin 2 → ℝ) : u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 :=
  Fin.sum_univ_two _

private lemma convexOn_sq_affine {nx : ℕ} (L : (Fin nx → ℝ) → ℝ)
    (hL : ∀ (a b : ℝ) (s₁ s₂ : Fin nx → ℝ), L (a • s₁ + b • s₂) = a * L s₁ + b * L s₂)
    (d : ℝ) :
    ConvexOn ℝ univ (fun s : Fin nx → ℝ ↦ (d + L s) ^ 2) := by
  refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ ?_⟩
  have hval : d + L (a • s₁ + b • s₂) = a * (d + L s₁) + b * (d + L s₂) := by
    rw [hL a b s₁ s₂]
    have hd : d = a * d + b * d := by rw [← add_mul, hab, one_mul]
    linarith
  dsimp only
  rw [hval]
  have ha1 : a = 1 - b := by linarith
  have hgap :
      a * (d + L s₁) ^ 2 + b * (d + L s₂) ^ 2 - (a * (d + L s₁) + b * (d + L s₂)) ^ 2 =
        a * b * ((d + L s₁) - (d + L s₂)) ^ 2 := by
    rw [ha1]
    ring
  have hnonneg : 0 ≤ a * b * ((d + L s₁) - (d + L s₂)) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  simp only [smul_eq_mul]
  linarith

private lemma convexOn_coord_affine (xNom : Fin 4 → ℝ) (i : Fin 4) :
    ConvexOn ℝ univ (fun s : Fin 4 → ℝ ↦ xNom i + s i) := by
  refine ⟨convex_univ, fun s₁ _ s₂ _ a b _ _ hab ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hx : xNom i = a * xNom i + b * xNom i := by rw [← add_mul, hab, one_mul]
  linarith

private lemma convexOn_coord_sq_shifted (xNom : Fin 4 → ℝ) (i : Fin 4) :
    ConvexOn ℝ univ (fun s : Fin 4 → ℝ ↦ (xNom i + s i) ^ 2) :=
  convexOn_sq_affine (fun s ↦ s i)
    (fun a b s₁ s₂ ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]) (xNom i)

private lemma convexOn_ctrl_sq_shifted (uNom : ℝ) (K : Fin 4 → ℝ) (c : ℝ) :
    ConvexOn ℝ univ (fun s : Fin 4 → ℝ ↦ (uNom + twoDofControl K c s) ^ 2) := by
  have hbase := convexOn_sq_affine (fun s : Fin 4 → ℝ ↦ K ⬝ᵥ s)
    (fun a b s₁ s₂ ↦ by simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]) (uNom + c)
  have heq : (fun s : Fin 4 → ℝ ↦ (uNom + twoDofControl K c s) ^ 2) =
      (fun s : Fin 4 → ℝ ↦ (uNom + c + K ⬝ᵥ s) ^ 2) := by
    ext s
    rw [twoDofControl_apply]
    ring_nf
  rwa [heq]

private lemma witnessF₁_conv (xNom : Fin 4 → ℝ) (uNom : ℝ) (K : Fin 4 → ℝ) (c : ℝ)
    (i : Fin 4) :
    ConvexOn ℝ univ (fun s ↦ witnessF₁ (xNom + s) (uNom + twoDofControl K c s) i) := by
  have h1 : ConvexOn ℝ univ (fun s : Fin 4 → ℝ ↦ (1e-5 : ℝ) * (xNom i + s i) ^ 2) :=
    (convexOn_coord_sq_shifted xNom i).smul (by norm_num)
  have h2 : ConvexOn ℝ univ (fun s : Fin 4 → ℝ ↦ (1e-5 : ℝ) * (uNom + twoDofControl K c s) ^ 2) :=
    (convexOn_ctrl_sq_shifted uNom K c).smul (by norm_num)
  exact h1.add h2

private lemma witnessF₂_conv (xNom : Fin 4 → ℝ) (uNom : ℝ) (K : Fin 4 → ℝ) (c : ℝ)
    (i : Fin 4) :
    ConvexOn ℝ univ (fun s ↦ witnessF₂ (xNom + s) (uNom + twoDofControl K c s) i) :=
  (convexOn_coord_affine xNom i).add ((convexOn_coord_sq_shifted xNom i).smul (by norm_num))

private lemma witnessG₁_conv (xNom : Fin 4 → ℝ) (uNom : ℝ) (K : Fin 4 → ℝ) (c : ℝ)
    (m : Fin 2) :
    ConvexOn ℝ univ (fun s ↦ witnessG₁ (xNom + s) (uNom + twoDofControl K c s) m) := by
  fin_cases m
  · exact (convexOn_coord_sq_shifted xNom 1).smul (by norm_num)
  · exact (convexOn_ctrl_sq_shifted uNom K c).smul (by norm_num)

private lemma witnessG₂_conv (xNom : Fin 4 → ℝ) (uNom : ℝ) (K : Fin 4 → ℝ) (c : ℝ)
    (m : Fin 2) :
    ConvexOn ℝ univ (fun s ↦ witnessG₂ (xNom + s) (uNom + twoDofControl K c s) m) := by
  fin_cases m
  · exact (convexOn_coord_sq_shifted xNom 0).smul (by norm_num)
  · exact (convexOn_coord_sq_shifted xNom 3).smul (by norm_num)

private lemma witnessF₁fn_mulVec (x : Fin 4 → ℝ) (u : ℝ) (s : Fin 4 → ℝ) (i : Fin 4) :
    (witnessF₁fn x u *ᵥ s) i =
      (2e-5 : ℝ) * x i * s i + (2e-5 : ℝ) * u * (witnessKfn x u ⬝ᵥ s) := by
  simp only [mulVec, dotProduct, witnessF₁fn, Matrix.of_apply, add_mul, Finset.sum_add_distrib]
  have hdiag : (∑ col : Fin 4, (if i = col then (2e-5 : ℝ) * x i else 0) * s col) =
      (2e-5 : ℝ) * x i * s i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro col _ hcol; simp [Ne.symm hcol]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have hctrl :
      (∑ col : Fin 4, (2e-5 : ℝ) * u * witnessKfn x u col * s col) =
        (2e-5 : ℝ) * u * ∑ col : Fin 4, witnessKfn x u col * s col := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun col _ ↦ by ring
  rw [hdiag, hctrl]

private lemma witnessF₂fn_mulVec (x : Fin 4 → ℝ) (u : ℝ) (s : Fin 4 → ℝ) (i : Fin 4) :
    (witnessF₂fn x u *ᵥ s) i = s i + (2e-5 : ℝ) * x i * s i := by
  simp only [mulVec, dotProduct, witnessF₂fn, Matrix.of_apply]
  rw [Finset.sum_eq_single i]
  · simp; ring
  · intro col _ hcol; simp [Ne.symm hcol]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma witnessG₁fn_mulVec_zero (x : Fin 4 → ℝ) (u : ℝ) (s : Fin 4 → ℝ) :
    (witnessG₁fn x u *ᵥ s) 0 = (2e-7 : ℝ) * x 1 * s 1 := by
  simp only [mulVec, dotProduct, witnessG₁fn, Matrix.of_apply]
  rw [Finset.sum_eq_single (1 : Fin 4)]
  · simp
  · intro col _ hcol; simp [hcol]
  · intro hmem; exact (hmem (Finset.mem_univ 1)).elim

private lemma witnessG₁fn_mulVec_one (x : Fin 4 → ℝ) (u : ℝ) (s : Fin 4 → ℝ) :
    (witnessG₁fn x u *ᵥ s) 1 = (2e-7 : ℝ) * u * (witnessKfn x u ⬝ᵥ s) := by
  simp only [mulVec, dotProduct, witnessG₁fn, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun col _ ↦ by ring

private lemma witnessG₂fn_mulVec_zero (x : Fin 4 → ℝ) (u : ℝ) (s : Fin 4 → ℝ) :
    (witnessG₂fn x u *ᵥ s) 0 = (2e-7 : ℝ) * x 0 * s 0 := by
  simp only [mulVec, dotProduct, witnessG₂fn, Matrix.of_apply]
  rw [Finset.sum_eq_single (0 : Fin 4)]
  · simp
  · intro col _ hcol; simp [hcol]
  · intro hmem; exact (hmem (Finset.mem_univ 0)).elim

private lemma witnessG₂fn_mulVec_one (x : Fin 4 → ℝ) (u : ℝ) (s : Fin 4 → ℝ) :
    (witnessG₂fn x u *ᵥ s) 1 = (2e-7 : ℝ) * x 3 * s 3 := by
  simp only [mulVec, dotProduct, witnessG₂fn, Matrix.of_apply]
  rw [Finset.sum_eq_single (3 : Fin 4)]
  · simp
  · intro col _ hcol; simp [hcol]
  · intro hmem; exact (hmem (Finset.mem_univ 3)).elim

private lemma witnessF₁_lb (xNom : Fin 4 → ℝ) (uNom : ℝ) :
    IsFirstOrderLowerBound 1 witnessF₁ xNom uNom
      (witnessKfn xNom uNom) (witnessF₁fn xNom uNom) (witnessB₁fn xNom uNom) := by
  rw [isFirstOrderLowerBound_iff]
  intro s c i
  rw [witnessF₁fn_mulVec]
  simp only [witnessF₁, witnessB₁fn, Pi.add_apply, twoDofControl_apply, one_mul]
  nlinarith [sq_nonneg (s i), sq_nonneg (witnessKfn xNom uNom ⬝ᵥ s + c)]

private lemma witnessF₂_lb (xNom : Fin 4 → ℝ) (uNom : ℝ) :
    IsFirstOrderLowerBound 1 witnessF₂ xNom uNom
      (witnessKfn xNom uNom) (witnessF₂fn xNom uNom) (witnessB₂fn xNom uNom) := by
  rw [isFirstOrderLowerBound_iff]
  intro s c i
  rw [witnessF₂fn_mulVec]
  simp only [witnessF₂, witnessB₂fn, Pi.add_apply, Pi.zero_apply, zero_mul, add_zero, one_mul]
  nlinarith [sq_nonneg (s i)]

private lemma witnessG₁_lb (xNom : Fin 4 → ℝ) (uNom : ℝ) :
    IsRegressorFirstOrderLowerBound 1 witnessG₁ xNom uNom
      (witnessKfn xNom uNom) (witnessG₁fn xNom uNom) (witnessBg₁fn xNom uNom) := by
  rw [isRegressorFirstOrderLowerBound_iff]
  intro s c m
  rcases fin2_cases m with rfl | rfl
  · rw [witnessG₁fn_mulVec_zero]
    have hg0 : ∀ y v, witnessG₁ y v 0 = (1e-7 : ℝ) * y 1 ^ 2 := fun _ _ ↦ rfl
    have hbg0 : witnessBg₁fn xNom uNom 0 = 0 := rfl
    rw [hg0, hg0, hbg0, Pi.add_apply, zero_mul, add_zero, one_mul]
    nlinarith [sq_nonneg (s 1)]
  · rw [witnessG₁fn_mulVec_one]
    have hg1 : ∀ y v, witnessG₁ y v 1 = (1e-7 : ℝ) * v ^ 2 := fun _ _ ↦ rfl
    have hbg1 : witnessBg₁fn xNom uNom 1 = (2e-7 : ℝ) * uNom := rfl
    rw [hg1, hg1, hbg1, twoDofControl_apply, one_mul]
    nlinarith [sq_nonneg (witnessKfn xNom uNom ⬝ᵥ s + c)]

private lemma witnessG₂_lb (xNom : Fin 4 → ℝ) (uNom : ℝ) :
    IsRegressorFirstOrderLowerBound 1 witnessG₂ xNom uNom
      (witnessKfn xNom uNom) (witnessG₂fn xNom uNom) (witnessBg₂fn xNom uNom) := by
  rw [isRegressorFirstOrderLowerBound_iff]
  intro s c m
  have hbg : witnessBg₂fn xNom uNom m = 0 := rfl
  rcases fin2_cases m with rfl | rfl
  · rw [witnessG₂fn_mulVec_zero]
    have hg0 : ∀ y v, witnessG₂ y v 0 = (1e-7 : ℝ) * y 0 ^ 2 := fun _ _ ↦ rfl
    rw [hg0, hg0, hbg, Pi.add_apply, zero_mul, add_zero, one_mul]
    nlinarith [sq_nonneg (s 0)]
  · rw [witnessG₂fn_mulVec_one]
    have hg1 : ∀ y v, witnessG₂ y v 1 = (1e-7 : ℝ) * y 3 ^ 2 := fun _ _ ↦ rfl
    rw [hg1, hg1, hbg, Pi.add_apply, zero_mul, add_zero, one_mul]
    nlinarith [sq_nonneg (s 3)]

private lemma witnessKfn_dot (x : Fin 4 → ℝ) (u : ℝ) (s : Fin 4 → ℝ) :
    witnessKfn x u ⬝ᵥ s = (0.005 : ℝ) * s 1 := by
  simp only [dotProduct, Fin.sum_univ_four]
  have h0 : witnessKfn x u 0 = 0 := rfl
  have h1 : witnessKfn x u 1 = 0.005 := rfl
  have h2 : witnessKfn x u 2 = 0 := rfl
  have h3 : witnessKfn x u 3 = 0 := rfl
  rw [h0, h1, h2, h3]
  ring

private lemma s_coord_bounds_of_mem_stateConstraintSet {x s : Fin 4 → ℝ}
    (hx : x ∈ stateConstraintSet) (hsx : x + s ∈ stateConstraintSet) (i : Fin 4) :
    -stateUpperBound i ≤ s i ∧ s i ≤ stateUpperBound i ∧ s i ^ 2 ≤ stateUpperBound i ^ 2 := by
  rw [mem_stateConstraintSet_iff] at hx hsx
  have hx0 := hx.1 i
  have hxU := hx.2 i
  have hsx0 := hsx.1 i
  have hsxU := hsx.2 i
  simp only [Pi.add_apply] at hsx0 hsxU
  have h1 : -stateUpperBound i ≤ s i := by linarith
  have h2 : s i ≤ stateUpperBound i := by linarith
  have hsq : s i ^ 2 ≤ stateUpperBound i ^ 2 := by nlinarith
  exact ⟨h1, h2, hsq⟩

private lemma witness_tubeAlphaRHS_eq (x : Fin 4 → ℝ) (uVal : ℝ) (s : Fin 4 → ℝ) (i : Fin 4) :
    tubeAlphaRHS 1 witnessF₂ x uVal (witnessKfn x uVal) (witnessF₁fn x uVal)
      (witnessB₁fn x uVal) simWMinVec 0 s i =
      (1e-5 : ℝ) * s i ^ 2 - (2e-5 : ℝ) * uVal * (witnessKfn x uVal ⬝ᵥ s) - simWMinVec i := by
  rw [tubeAlphaRHS_apply, witnessF₁fn_mulVec]
  simp only [witnessF₂, Pi.add_apply, mul_zero, sub_zero, one_mul]
  ring

private lemma witness_tubeBetaRHS_eq (x : Fin 4 → ℝ) (uVal : ℝ) (s : Fin 4 → ℝ) :
    tubeBetaRHS 1 witnessF₁ x uVal (witnessKfn x uVal) (witnessF₂fn x uVal)
      (witnessB₂fn x uVal) simWMax 0 s =
      (∑ i : Fin 4, ((1e-5 : ℝ) * s i ^ 2 +
        (2e-5 : ℝ) * uVal * (witnessKfn x uVal ⬝ᵥ s) +
        (1e-5 : ℝ) * (witnessKfn x uVal ⬝ᵥ s) ^ 2)) + simWMax := by
  rw [tubeBetaRHS_def, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [witnessF₂fn_mulVec]
  simp only [witnessF₁, witnessB₂fn, Pi.add_apply, Pi.zero_apply, twoDofControl_apply, add_zero,
    zero_mul, sub_zero, one_mul]
  ring

private lemma witness_tubeAlphaRHS_bounds {x s : Fin 4 → ℝ}
    (hx : x ∈ stateConstraintSet) (hsx : x + s ∈ stateConstraintSet) (i : Fin 4) :
    (0.0005 : ℝ) ≤ tubeAlphaRHS 1 witnessF₂ x terminalRefControl
      (witnessKfn x terminalRefControl) (witnessF₁fn x terminalRefControl)
      (witnessB₁fn x terminalRefControl) simWMinVec 0 s i ∧
    tubeAlphaRHS 1 witnessF₂ x terminalRefControl
      (witnessKfn x terminalRefControl) (witnessF₁fn x terminalRefControl)
      (witnessB₁fn x terminalRefControl) simWMinVec 0 s i ≤
        ![0.011, 0.0011, 0.0011, 0.011] i := by
  rw [witness_tubeAlphaRHS_eq x terminalRefControl s i, witnessKfn_dot, terminalRefControl_def,
    simWMinVec_def, Pi.neg_apply, simDisturbanceBound_def]
  have hs1 := s_coord_bounds_of_mem_stateConstraintSet hx hsx 1
  have hsi := s_coord_bounds_of_mem_stateConstraintSet hx hsx i
  rw [stateUpperBound_one] at hs1
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · rw [stateUpperBound_zero] at hsi
    rw [vec4_0, vec4_0]
    constructor <;> nlinarith [sq_nonneg (s 0)]
  · rw [stateUpperBound_one] at hsi
    rw [vec4_1, vec4_1]
    constructor <;> nlinarith [sq_nonneg (s 1)]
  · rw [stateUpperBound_two] at hsi
    rw [vec4_2, vec4_2]
    constructor <;> nlinarith [sq_nonneg (s 2)]
  · rw [stateUpperBound_three] at hsi
    rw [vec4_3, vec4_3]
    constructor <;> nlinarith [sq_nonneg (s 3)]

private lemma witness_tubeBetaRHS_bounds {x s : Fin 4 → ℝ}
    (hx : x ∈ stateConstraintSet) (hsx : x + s ∈ stateConstraintSet) :
    (0.02 : ℝ) ≤ tubeBetaRHS 1 witnessF₁ x terminalRefControl
      (witnessKfn x terminalRefControl) (witnessF₂fn x terminalRefControl)
      (witnessB₂fn x terminalRefControl) simWMax 0 s ∧
    tubeBetaRHS 1 witnessF₁ x terminalRefControl
      (witnessKfn x terminalRefControl) (witnessF₂fn x terminalRefControl)
      (witnessB₂fn x terminalRefControl) simWMax 0 s ≤ (0.023 : ℝ) := by
  rw [witness_tubeBetaRHS_eq, witnessKfn_dot, terminalRefControl_def, simWMax_eq,
    Fin.sum_univ_four]
  have hs0 := s_coord_bounds_of_mem_stateConstraintSet hx hsx 0
  have hs1 := s_coord_bounds_of_mem_stateConstraintSet hx hsx 1
  have hs2 := s_coord_bounds_of_mem_stateConstraintSet hx hsx 2
  have hs3 := s_coord_bounds_of_mem_stateConstraintSet hx hsx 3
  rw [stateUpperBound_zero] at hs0
  rw [stateUpperBound_one] at hs1
  rw [stateUpperBound_two] at hs2
  rw [stateUpperBound_three] at hs3
  constructor <;> nlinarith [sq_nonneg (s 0), sq_nonneg (s 1), sq_nonneg (s 2), sq_nonneg (s 3)]

private lemma initialThetaBox_coord_abs_le_one {θm : Fin 2 → ℝ}
    (hθ : θm ∈ initialThetaBox) (m : Fin 2) :
    0 ≤ thetaPos θm m ∧ thetaPos θm m ≤ 1 ∧
      0 ≤ -thetaNeg θm m ∧ -thetaNeg θm m ≤ 1 := by
  rw [initialThetaBox_def, mem_Icc] at hθ
  have hlo := hθ.1 m
  have hhi := hθ.2 m
  have hpos_nonneg := thetaPos_nonneg θm m
  have hneg_nonneg := neg_thetaNeg_nonneg θm m
  have hm_bounds : -1 ≤ θm m ∧ θm m ≤ 1 := by
    rcases fin2_cases m with rfl | rfl
    · rw [vec2_0] at hlo hhi; constructor <;> linarith
    · rw [vec2_1] at hlo hhi; constructor <;> linarith
  refine ⟨hpos_nonneg, ?_, hneg_nonneg, ?_⟩
  · rw [thetaPos_def]
    exact max_le hm_bounds.2 (by norm_num)
  · rw [thetaNeg_def]
    linarith [le_min hm_bounds.1 (by norm_num : (-1 : ℝ) ≤ 0)]

private lemma adaptive_regressor_terms_abs_le {x s : Fin 4 → ℝ}
    (hx : x ∈ stateConstraintSet) (hsx : x + s ∈ stateConstraintSet) :
    |witnessG₁ (x + s) (terminalRefControl + witnessKfn x terminalRefControl ⬝ᵥ s) 0 -
      witnessG₁ x terminalRefControl 0| ≤ (2e-7 : ℝ) ∧
    |witnessG₁ (x + s) (terminalRefControl + witnessKfn x terminalRefControl ⬝ᵥ s) 1 -
      witnessG₁ x terminalRefControl 1| ≤ (2e-7 : ℝ) ∧
    |witnessG₂ (x + s) (terminalRefControl + witnessKfn x terminalRefControl ⬝ᵥ s) 0 -
      witnessG₂ x terminalRefControl 0| ≤ (2e-6 : ℝ) ∧
    |witnessG₂ (x + s) (terminalRefControl + witnessKfn x terminalRefControl ⬝ᵥ s) 1 -
      witnessG₂ x terminalRefControl 1| ≤ (3e-6 : ℝ) ∧
    |(witnessG₁fn x terminalRefControl *ᵥ s) 0| ≤ (2e-7 : ℝ) ∧
    |(witnessG₁fn x terminalRefControl *ᵥ s) 1| ≤ (2e-7 : ℝ) ∧
    |(witnessG₂fn x terminalRefControl *ᵥ s) 0| ≤ (3e-6 : ℝ) ∧
    |(witnessG₂fn x terminalRefControl *ᵥ s) 1| ≤ (5e-6 : ℝ) := by
  have hx_mem := hx
  have hsx_mem := hsx
  rw [mem_stateConstraintSet_iff] at hx hsx
  have hx0 : 0 ≤ x 0 ∧ x 0 ≤ 3.7 := ⟨hx.1 0, by simpa [stateUpperBound_zero] using hx.2 0⟩
  have hx1 : 0 ≤ x 1 ∧ x 1 ≤ 1 := ⟨hx.1 1, by simpa [stateUpperBound_one] using hx.2 1⟩
  have hx3 : 0 ≤ x 3 ∧ x 3 ≤ 5 := ⟨hx.1 3, by simpa [stateUpperBound_three] using hx.2 3⟩
  have hsx0 : 0 ≤ x 0 + s 0 ∧ x 0 + s 0 ≤ 3.7 :=
    ⟨hsx.1 0, by simpa [stateUpperBound_zero] using hsx.2 0⟩
  have hsx1 : 0 ≤ x 1 + s 1 ∧ x 1 + s 1 ≤ 1 :=
    ⟨hsx.1 1, by simpa [stateUpperBound_one] using hsx.2 1⟩
  have hsx3 : 0 ≤ x 3 + s 3 ∧ x 3 + s 3 ≤ 5 :=
    ⟨hsx.1 3, by simpa [stateUpperBound_three] using hsx.2 3⟩
  have hs0 := s_coord_bounds_of_mem_stateConstraintSet hx_mem hsx_mem 0
  have hs1 := s_coord_bounds_of_mem_stateConstraintSet hx_mem hsx_mem 1
  have hs3 := s_coord_bounds_of_mem_stateConstraintSet hx_mem hsx_mem 3
  rw [stateUpperBound_zero] at hs0
  rw [stateUpperBound_one] at hs1
  rw [stateUpperBound_three] at hs3
  have hg₁0 : ∀ y v, witnessG₁ y v 0 = (1e-7 : ℝ) * y 1 ^ 2 := fun _ _ ↦ rfl
  have hg₁1 : ∀ y v, witnessG₁ y v 1 = (1e-7 : ℝ) * v ^ 2 := fun _ _ ↦ rfl
  have hg₂0 : ∀ y v, witnessG₂ y v 0 = (1e-7 : ℝ) * y 0 ^ 2 := fun _ _ ↦ rfl
  have hg₂1 : ∀ y v, witnessG₂ y v 1 = (1e-7 : ℝ) * y 3 ^ 2 := fun _ _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hg₁0, hg₁0, Pi.add_apply]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · rw [hg₁1, hg₁1, witnessKfn_dot, terminalRefControl_def]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · rw [hg₂0, hg₂0, Pi.add_apply]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · rw [hg₂1, hg₂1, Pi.add_apply]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · rw [witnessG₁fn_mulVec_zero]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · rw [witnessG₁fn_mulVec_one, witnessKfn_dot, terminalRefControl_def]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · rw [witnessG₂fn_mulVec_zero]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · rw [witnessG₂fn_mulVec_one]
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private lemma abs_mul_le_of_abs_le_one {c z b : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hz : |z| ≤ b) :
    |c * z| ≤ b := by
  rw [abs_mul, abs_of_nonneg hc0]
  have hb : 0 ≤ b := (abs_nonneg z).trans hz
  nlinarith

private lemma adaptive_tubeShift_abs_le {x s : Fin 4 → ℝ} {θm : Fin 2 → ℝ}
    (hx : x ∈ stateConstraintSet) (hsx : x + s ∈ stateConstraintSet)
    (hθ : θm ∈ initialThetaBox) :
    |adaptiveTubeAlphaRHS 1 1 witnessF₂ witnessG₁ witnessG₂ x terminalRefControl
        (witnessKfn x terminalRefControl) (witnessF₁fn x terminalRefControl)
        (witnessB₁fn x terminalRefControl) simWMinVec (witnessG₁fn x terminalRefControl)
        (witnessG₂fn x terminalRefControl) (witnessBg₁fn x terminalRefControl)
        (witnessBg₂fn x terminalRefControl) θm 0 s 1 -
      tubeAlphaRHS 1 witnessF₂ x terminalRefControl (witnessKfn x terminalRefControl)
        (witnessF₁fn x terminalRefControl) (witnessB₁fn x terminalRefControl)
        simWMinVec 0 s 1| ≤ (2e-5 : ℝ) ∧
    |adaptiveTubeBetaRHS 1 witnessF₁ witnessG₁ witnessG₂ x terminalRefControl
        (witnessKfn x terminalRefControl) (witnessF₂fn x terminalRefControl)
        (witnessB₂fn x terminalRefControl) simWMax (witnessG₁fn x terminalRefControl)
        (witnessG₂fn x terminalRefControl) (witnessBg₁fn x terminalRefControl)
        (witnessBg₂fn x terminalRefControl) θm 0 s -
      tubeBetaRHS 1 witnessF₁ x terminalRefControl (witnessKfn x terminalRefControl)
        (witnessF₂fn x terminalRefControl) (witnessB₂fn x terminalRefControl)
        simWMax 0 s| ≤ (2e-5 : ℝ) := by
  have hθ0 := initialThetaBox_coord_abs_le_one hθ 0
  have hθ1 := initialThetaBox_coord_abs_le_one hθ 1
  obtain ⟨hg₁0, hg₁1, hg₂0, hg₂1, hG₁0, hG₁1, hG₂0, hG₂1⟩ :=
    adaptive_regressor_terms_abs_le hx hsx
  have ha0 := abs_mul_le_of_abs_le_one hθ0.1 hθ0.2.1 hg₂0
  have ha1 := abs_mul_le_of_abs_le_one hθ1.1 hθ1.2.1 hg₂1
  have hb0 := abs_mul_le_of_abs_le_one hθ0.1 hθ0.2.1 hG₁0
  have hb1 := abs_mul_le_of_abs_le_one hθ1.1 hθ1.2.1 hG₁1
  have hc0 := abs_mul_le_of_abs_le_one hθ0.2.2.1 hθ0.2.2.2 hg₁0
  have hc1 := abs_mul_le_of_abs_le_one hθ1.2.2.1 hθ1.2.2.2 hg₁1
  have hd0 := abs_mul_le_of_abs_le_one hθ0.2.2.1 hθ0.2.2.2 hG₂0
  have hd1 := abs_mul_le_of_abs_le_one hθ1.2.2.1 hθ1.2.2.2 hG₂1
  have ha0' := abs_mul_le_of_abs_le_one hθ0.1 hθ0.2.1 hg₁0
  have ha1' := abs_mul_le_of_abs_le_one hθ1.1 hθ1.2.1 hg₁1
  have hb0' := abs_mul_le_of_abs_le_one hθ0.1 hθ0.2.1 hG₂0
  have hb1' := abs_mul_le_of_abs_le_one hθ1.1 hθ1.2.1 hG₂1
  have hc0' := abs_mul_le_of_abs_le_one hθ0.2.2.1 hθ0.2.2.2 hg₂0
  have hc1' := abs_mul_le_of_abs_le_one hθ1.2.2.1 hθ1.2.2.2 hg₂1
  have hd0' := abs_mul_le_of_abs_le_one hθ0.2.2.1 hθ0.2.2.2 hG₁0
  have hd1' := abs_mul_le_of_abs_le_one hθ1.2.2.1 hθ1.2.2.2 hG₁1
  have hsingle1 : (Pi.single (1 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) 1 = 1 := rfl
  constructor
  · rw [adaptiveTubeAlphaRHS_apply, hsingle1, mul_one, add_sub_cancel_left]
    simp only [dotProduct_fin2, twoDofControl_apply, one_smul, zero_smul, add_zero, Pi.sub_apply]
    rw [abs_le]
    rcases abs_le.mp ha0 with ⟨_, _⟩
    rcases abs_le.mp ha1 with ⟨_, _⟩
    rcases abs_le.mp hb0 with ⟨_, _⟩
    rcases abs_le.mp hb1 with ⟨_, _⟩
    rcases abs_le.mp hc0 with ⟨_, _⟩
    rcases abs_le.mp hc1 with ⟨_, _⟩
    rcases abs_le.mp hd0 with ⟨_, _⟩
    rcases abs_le.mp hd1 with ⟨_, _⟩
    constructor <;> linarith
  · rw [adaptiveTubeBetaRHS_def]
    simp only [dotProduct_fin2, twoDofControl_apply, one_smul, zero_smul, add_zero, Pi.sub_apply]
    rw [abs_le]
    rcases abs_le.mp ha0' with ⟨_, _⟩
    rcases abs_le.mp ha1' with ⟨_, _⟩
    rcases abs_le.mp hb0' with ⟨_, _⟩
    rcases abs_le.mp hb1' with ⟨_, _⟩
    rcases abs_le.mp hc0' with ⟨_, _⟩
    rcases abs_le.mp hc1' with ⟨_, _⟩
    rcases abs_le.mp hd0' with ⟨_, _⟩
    rcases abs_le.mp hd1' with ⟨_, _⟩
    constructor <;> linarith

private lemma witness_adaptiveTubeAlphaRHS_bounds {x s : Fin 4 → ℝ} {θm : Fin 2 → ℝ}
    (hx : x ∈ stateConstraintSet) (hsx : x + s ∈ stateConstraintSet)
    (hθ : θm ∈ initialThetaBox) (i : Fin 4) :
    (0 : ℝ) ≤ adaptiveTubeAlphaRHS 1 1 witnessF₂ witnessG₁ witnessG₂ x terminalRefControl
      (witnessKfn x terminalRefControl) (witnessF₁fn x terminalRefControl)
      (witnessB₁fn x terminalRefControl) simWMinVec (witnessG₁fn x terminalRefControl)
      (witnessG₂fn x terminalRefControl) (witnessBg₁fn x terminalRefControl)
      (witnessBg₂fn x terminalRefControl) θm 0 s i ∧
    adaptiveTubeAlphaRHS 1 1 witnessF₂ witnessG₁ witnessG₂ x terminalRefControl
      (witnessKfn x terminalRefControl) (witnessF₁fn x terminalRefControl)
      (witnessB₁fn x terminalRefControl) simWMinVec (witnessG₁fn x terminalRefControl)
      (witnessG₂fn x terminalRefControl) (witnessBg₁fn x terminalRefControl)
      (witnessBg₂fn x terminalRefControl) θm 0 s i ≤
        ![0.011, 0.0012, 0.0011, 0.011] i := by
  have hbase := witness_tubeAlphaRHS_bounds hx hsx i
  by_cases hi : i = 1
  · subst hi
    have hshift := (abs_le.mp (adaptive_tubeShift_abs_le hx hsx hθ).1)
    rw [vec4_1] at hbase
    rw [vec4_1]
    constructor <;> linarith
  · have hsingle : (Pi.single (1 : Fin 4) (1 : ℝ) : Fin 4 → ℝ) i = 0 := by simp [hi]
    rw [adaptiveTubeAlphaRHS_apply, hsingle, mul_zero, add_zero]
    have hle :
        (![0.011, 0.0011, 0.0011, 0.011] : Fin 4 → ℝ) i ≤
          (![0.011, 0.0012, 0.0011, 0.011] : Fin 4 → ℝ) i := by
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;> norm_num
    exact ⟨by linarith [hbase.1], hbase.2.trans hle⟩

private lemma witness_adaptiveTubeBetaRHS_bounds {x s : Fin 4 → ℝ} {θm : Fin 2 → ℝ}
    (hx : x ∈ stateConstraintSet) (hsx : x + s ∈ stateConstraintSet)
    (hθ : θm ∈ initialThetaBox) :
    (0 : ℝ) ≤ adaptiveTubeBetaRHS 1 witnessF₁ witnessG₁ witnessG₂ x terminalRefControl
      (witnessKfn x terminalRefControl) (witnessF₂fn x terminalRefControl)
      (witnessB₂fn x terminalRefControl) simWMax (witnessG₁fn x terminalRefControl)
      (witnessG₂fn x terminalRefControl) (witnessBg₁fn x terminalRefControl)
      (witnessBg₂fn x terminalRefControl) θm 0 s ∧
    adaptiveTubeBetaRHS 1 witnessF₁ witnessG₁ witnessG₂ x terminalRefControl
      (witnessKfn x terminalRefControl) (witnessF₂fn x terminalRefControl)
      (witnessB₂fn x terminalRefControl) simWMax (witnessG₁fn x terminalRefControl)
      (witnessG₂fn x terminalRefControl) (witnessBg₁fn x terminalRefControl)
      (witnessBg₂fn x terminalRefControl) θm 0 s ≤ (0.0231 : ℝ) := by
  have hbase := witness_tubeBetaRHS_bounds hx hsx
  have hshift := abs_le.mp (adaptive_tubeShift_abs_le hx hsx hθ).2
  constructor <;> linarith

private lemma witness_terminal_simplex_bounds {xNomN : Fin 4 → ℝ} {αTail : Fin 4 → ℝ}
    {βTail : ℝ} (hxNomN : xNomN ∈ stateConstraintSet)
    (hα0 : ∀ i, 0 ≤ αTail i) (hαU : ∀ i, αTail i ≤ ![0.011, 0.0012, 0.0011, 0.011] i)
    (hβ0 : 0 ≤ βTail) (hβU : βTail ≤ 0.0231) :
    witnessPhi xNomN terminalRefControl ∈ stateConstraintSet ∧
      (∀ j : Option (Fin 4),
        witnessPhi xNomN terminalRefControl + simplexVertex αTail βTail j ∈ stateConstraintSet) ∧
      ∀ j : Option (Fin 4), ∀ i : Fin 4,
        (witnessPhi xNomN terminalRefControl + simplexVertex αTail βTail j) i ≤
          terminalStateBound i := by
  rw [mem_stateConstraintSet_iff] at hxNomN
  have hphi_bounds : ∀ i : Fin 4,
      ![1, 0.02, 0.5, 1] i ≤ witnessPhi xNomN terminalRefControl i ∧
      witnessPhi xNomN terminalRefControl i ≤ ![1.037, 0.03, 0.53, 1.05] i := by
    intro i
    simp only [witnessPhi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h0 := hxNomN.1 i
    have h1 := hxNomN.2 i
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · rw [stateUpperBound_zero] at h1; rw [vec4_0, vec4_0]; constructor <;> linarith
    · rw [stateUpperBound_one] at h1; rw [vec4_1, vec4_1]; constructor <;> linarith
    · rw [stateUpperBound_two] at h1; rw [vec4_2, vec4_2]; constructor <;> linarith
    · rw [stateUpperBound_three] at h1; rw [vec4_3, vec4_3]; constructor <;> linarith
  have hsum_le : βTail + ∑ i : Fin 4, αTail i ≤ 0.0474 := by
    have h0 := hαU 0; have h1 := hαU 1; have h2 := hαU 2; have h3 := hαU 3
    rw [vec4_0] at h0; rw [vec4_1] at h1; rw [vec4_2] at h2; rw [vec4_3] at h3
    rw [Fin.sum_univ_four]
    linarith
  have hsum_nonneg : 0 ≤ βTail + ∑ i : Fin 4, αTail i :=
    add_nonneg hβ0 (Finset.sum_nonneg fun i _ ↦ hα0 i)
  have hsv_bounds : ∀ (j : Option (Fin 4)) (i : Fin 4),
      -![0.011, 0.0012, 0.0011, 0.011] i ≤ simplexVertex αTail βTail j i ∧
      simplexVertex αTail βTail j i ≤ 0.0474 := by
    intro j i
    cases j with
    | none =>
      rw [simplexVertex_none_apply]
      exact ⟨by linarith [hαU i], by linarith [hα0 i]⟩
    | some r =>
      rw [simplexVertex_some_apply]
      by_cases hir : i = r
      · subst hir
        rw [Pi.single_eq_same, mul_one]
        exact ⟨by linarith [hαU i, hsum_nonneg], by linarith [hα0 i, hsum_le]⟩
      · rw [Pi.single_eq_of_ne hir, mul_zero, add_zero]
        exact ⟨by linarith [hαU i], by linarith [hα0 i]⟩
  have hterm_all : ∀ j i,
      0 ≤ (witnessPhi xNomN terminalRefControl + simplexVertex αTail βTail j) i ∧
      (witnessPhi xNomN terminalRefControl + simplexVertex αTail βTail j) i ≤
        terminalStateBound i := by
    intro j i
    have hp := hphi_bounds i
    have hs := hsv_bounds j i
    simp only [Pi.add_apply]
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · rw [vec4_0, vec4_0] at hp; rw [vec4_0] at hs
      rw [terminalStateBound_zero]; constructor <;> linarith
    · rw [vec4_1, vec4_1] at hp; rw [vec4_1] at hs
      rw [terminalStateBound_one]; constructor <;> linarith
    · rw [vec4_2, vec4_2] at hp; rw [vec4_2] at hs
      rw [terminalStateBound_two]; constructor <;> linarith
    · rw [vec4_3, vec4_3] at hp; rw [vec4_3] at hs
      rw [terminalStateBound_three]; constructor <;> linarith
  simp only [mem_stateConstraintSet_iff]
  refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, fun j ↦ ⟨fun i ↦ (hterm_all j i).1, fun i ↦ ?_⟩,
    fun j i ↦ (hterm_all j i).2⟩
  · have hp := (hphi_bounds i).1
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · rw [vec4_0] at hp; linarith
    · rw [vec4_1] at hp; linarith
    · rw [vec4_2] at hp; linarith
    · rw [vec4_3] at hp; linarith
  · have hp := (hphi_bounds i).2
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · rw [stateUpperBound_zero]; rw [vec4_0] at hp; linarith
    · rw [stateUpperBound_one]; rw [vec4_1] at hp; linarith
    · rw [stateUpperBound_two]; rw [vec4_2] at hp; linarith
    · rw [stateUpperBound_three]; rw [vec4_3] at hp; linarith
  · have ht := (hterm_all j i).2
    rcases fin4_cases i with rfl | rfl | rfl | rfl
    · rw [terminalStateBound_zero] at ht; rw [stateUpperBound_zero]; linarith
    · rw [terminalStateBound_one] at ht; rw [stateUpperBound_one]; linarith
    · rw [terminalStateBound_two] at ht; rw [stateUpperBound_two]; linarith
    · rw [terminalStateBound_three] at ht; rw [stateUpperBound_three]; linarith

private lemma witness_isVertexStateInputFeasible {xNom : Fin 4 → ℝ} {α : Fin 4 → ℝ} {β : ℝ}
    (hXTerm : ∀ j : Option (Fin 4), xNom + simplexVertex α β j ∈ stateConstraintSet)
    (hxNom : xNom ∈ stateConstraintSet) :
    IsVertexStateInputFeasible stateConstraintSet controlConstraintSet
      xNom terminalRefControl (witnessKfn xNom terminalRefControl) 0 α β := by
  rw [isVertexStateInputFeasible_iff]
  intro j
  refine ⟨hXTerm j, ?_⟩
  have hs1 := s_coord_bounds_of_mem_stateConstraintSet hxNom (hXTerm j) 1
  rw [stateUpperBound_one] at hs1
  rw [mem_controlConstraintSet_iff, twoDofControl_apply, witnessKfn_dot, terminalRefControl_def]
  constructor <;> linarith

private lemma witness_nominal_inv (xNomN : Fin 4 → ℝ) (αN : Fin 4 → ℝ) (βN : ℝ) :
    IsTerminalInvariantRegime stateConstraintSet controlConstraintSet 1 witnessF₁ witnessF₂
      witnessPhi terminalRefControl terminalStateBound xNomN terminalRefControl
      (witnessKfn xNomN terminalRefControl) (witnessF₁fn xNomN terminalRefControl)
      (witnessF₂fn xNomN terminalRefControl) (witnessB₁fn xNomN terminalRefControl)
      (witnessB₂fn xNomN terminalRefControl) simWMinVec simWMax αN βN := by
  rw [isTerminalInvariantRegime_iff]
  intro hxNomN _ hXTerm _
  have hstep := terminalShift_isVertexTubeStepFeasible 1 witnessF₁ witnessF₂ xNomN
    terminalRefControl (witnessKfn xNomN terminalRefControl)
    (witnessF₁fn xNomN terminalRefControl) (witnessF₂fn xNomN terminalRefControl)
    (witnessB₁fn xNomN terminalRefControl) (witnessB₂fn xNomN terminalRefControl)
    simWMinVec simWMax αN βN
  rw [isVertexTubeStepFeasible_iff] at hstep
  have hα0 : ∀ i, 0 ≤ terminalShiftAlpha 1 witnessF₂ xNomN terminalRefControl
      (witnessKfn xNomN terminalRefControl) (witnessF₁fn xNomN terminalRefControl)
      (witnessB₁fn xNomN terminalRefControl) simWMinVec αN βN i := by
    intro i
    have hnone := (witness_tubeAlphaRHS_bounds hxNomN (hXTerm none) i).1
    have hle := hstep.1 none i
    linarith
  have hαU : ∀ i, terminalShiftAlpha 1 witnessF₂ xNomN terminalRefControl
      (witnessKfn xNomN terminalRefControl) (witnessF₁fn xNomN terminalRefControl)
      (witnessB₁fn xNomN terminalRefControl) simWMinVec αN βN i ≤
        ![0.011, 0.0012, 0.0011, 0.011] i := by
    intro i
    rw [terminalShiftAlpha_def]
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    have hle := (witness_tubeAlphaRHS_bounds hxNomN (hXTerm j) i).2
    have hmono :
        (![0.011, 0.0011, 0.0011, 0.011] : Fin 4 → ℝ) i ≤
          (![0.011, 0.0012, 0.0011, 0.011] : Fin 4 → ℝ) i := by
      rcases fin4_cases i with rfl | rfl | rfl | rfl <;> norm_num
    exact hle.trans hmono
  have hβ0 : 0 ≤ terminalShiftBeta 1 witnessF₁ xNomN terminalRefControl
      (witnessKfn xNomN terminalRefControl) (witnessF₂fn xNomN terminalRefControl)
      (witnessB₂fn xNomN terminalRefControl) simWMax αN βN := by
    have hnone := (witness_tubeBetaRHS_bounds hxNomN (hXTerm none)).1
    have hle := hstep.2 none
    linarith
  have hβU : terminalShiftBeta 1 witnessF₁ xNomN terminalRefControl
      (witnessKfn xNomN terminalRefControl) (witnessF₂fn xNomN terminalRefControl)
      (witnessB₂fn xNomN terminalRefControl) simWMax αN βN ≤ 0.0231 := by
    rw [terminalShiftBeta_def]
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    exact (witness_tubeBetaRHS_bounds hxNomN (hXTerm j)).2.trans (by norm_num)
  have hphi := witness_terminal_simplex_bounds hxNomN hα0 hαU hβ0 hβU
  exact ⟨witness_isVertexStateInputFeasible hXTerm hxNomN, hphi.1, hphi.2.1, hphi.2.2⟩

private lemma witness_adaptive_inv (Θ : Finset (Fin 2 → ℝ)) (hΘ : Θ.Nonempty)
    (hsub : ∀ θm ∈ Θ, θm ∈ initialThetaBox)
    (xNomN : Fin 4 → ℝ) (αN : Fin 4 → ℝ) (βN : ℝ) :
    IsAdaptiveTerminalInvariantRegime stateConstraintSet controlConstraintSet 1 1 witnessF₁
      witnessF₂ witnessG₁ witnessG₂ witnessPhi terminalRefControl terminalStateBound xNomN
      terminalRefControl (witnessKfn xNomN terminalRefControl)
      (witnessF₁fn xNomN terminalRefControl) (witnessF₂fn xNomN terminalRefControl)
      (witnessB₁fn xNomN terminalRefControl) (witnessB₂fn xNomN terminalRefControl)
      simWMinVec simWMax (witnessG₁fn xNomN terminalRefControl)
      (witnessG₂fn xNomN terminalRefControl) (witnessBg₁fn xNomN terminalRefControl)
      (witnessBg₂fn xNomN terminalRefControl) Θ hΘ αN βN := by
  rw [isAdaptiveTerminalInvariantRegime_iff]
  intro hxNomN _ hXTerm _
  have ⟨θ₀, hθ₀⟩ := hΘ
  have hstep := adaptiveTerminalShift_isAdaptiveVertexTubeStepFeasible 1 1 witnessF₁ witnessF₂
    witnessG₁ witnessG₂ xNomN terminalRefControl (witnessKfn xNomN terminalRefControl)
    (witnessF₁fn xNomN terminalRefControl) (witnessF₂fn xNomN terminalRefControl)
    (witnessB₁fn xNomN terminalRefControl) (witnessB₂fn xNomN terminalRefControl)
    simWMinVec simWMax (witnessG₁fn xNomN terminalRefControl)
    (witnessG₂fn xNomN terminalRefControl) (witnessBg₁fn xNomN terminalRefControl)
    (witnessBg₂fn xNomN terminalRefControl) Θ hΘ αN βN
  rw [isAdaptiveVertexTubeStepFeasible_iff] at hstep
  have hα0 : ∀ i, 0 ≤ adaptiveTerminalShiftAlpha 1 1 witnessF₂ witnessG₁ witnessG₂ xNomN
      terminalRefControl (witnessKfn xNomN terminalRefControl)
      (witnessF₁fn xNomN terminalRefControl) (witnessB₁fn xNomN terminalRefControl)
      simWMinVec (witnessG₁fn xNomN terminalRefControl) (witnessG₂fn xNomN terminalRefControl)
      (witnessBg₁fn xNomN terminalRefControl) (witnessBg₂fn xNomN terminalRefControl)
      Θ hΘ αN βN i := by
    intro i
    have hnone := (witness_adaptiveTubeAlphaRHS_bounds hxNomN (hXTerm none) (hsub θ₀ hθ₀) i).1
    have hle := hstep.1 θ₀ hθ₀ none i
    linarith
  have hαU : ∀ i, adaptiveTerminalShiftAlpha 1 1 witnessF₂ witnessG₁ witnessG₂ xNomN
      terminalRefControl (witnessKfn xNomN terminalRefControl)
      (witnessF₁fn xNomN terminalRefControl) (witnessB₁fn xNomN terminalRefControl)
      simWMinVec (witnessG₁fn xNomN terminalRefControl) (witnessG₂fn xNomN terminalRefControl)
      (witnessBg₁fn xNomN terminalRefControl) (witnessBg₂fn xNomN terminalRefControl)
      Θ hΘ αN βN i ≤ ![0.011, 0.0012, 0.0011, 0.011] i := by
    intro i
    rw [adaptiveTerminalShiftAlpha_def]
    refine Finset.sup'_le _ _ fun p hp ↦ ?_
    rcases Finset.mem_product.mp hp with ⟨hpθ, _⟩
    exact (witness_adaptiveTubeAlphaRHS_bounds hxNomN (hXTerm p.2) (hsub p.1 hpθ) i).2
  have hβ0 : 0 ≤ adaptiveTerminalShiftBeta 1 witnessF₁ witnessG₁ witnessG₂ xNomN
      terminalRefControl (witnessKfn xNomN terminalRefControl)
      (witnessF₂fn xNomN terminalRefControl) (witnessB₂fn xNomN terminalRefControl)
      simWMax (witnessG₁fn xNomN terminalRefControl) (witnessG₂fn xNomN terminalRefControl)
      (witnessBg₁fn xNomN terminalRefControl) (witnessBg₂fn xNomN terminalRefControl)
      Θ hΘ αN βN := by
    have hnone := (witness_adaptiveTubeBetaRHS_bounds hxNomN (hXTerm none) (hsub θ₀ hθ₀)).1
    have hle := hstep.2 θ₀ hθ₀ none
    linarith
  have hβU : adaptiveTerminalShiftBeta 1 witnessF₁ witnessG₁ witnessG₂ xNomN
      terminalRefControl (witnessKfn xNomN terminalRefControl)
      (witnessF₂fn xNomN terminalRefControl) (witnessB₂fn xNomN terminalRefControl)
      simWMax (witnessG₁fn xNomN terminalRefControl) (witnessG₂fn xNomN terminalRefControl)
      (witnessBg₁fn xNomN terminalRefControl) (witnessBg₂fn xNomN terminalRefControl)
      Θ hΘ αN βN ≤ 0.0231 := by
    rw [adaptiveTerminalShiftBeta_def]
    refine Finset.sup'_le _ _ fun p hp ↦ ?_
    rcases Finset.mem_product.mp hp with ⟨hpθ, _⟩
    exact (witness_adaptiveTubeBetaRHS_bounds hxNomN (hXTerm p.2) (hsub p.1 hpθ)).2
  have hphi := witness_terminal_simplex_bounds hxNomN hα0 hαU hβ0 hβU
  exact ⟨witness_isVertexStateInputFeasible hXTerm hxNomN, hphi.1, hphi.2.1, hphi.2.2⟩

private lemma witnessX0_mem_stateConstraintSet : witnessX0 ∈ stateConstraintSet := by
  rw [mem_stateConstraintSet_iff]
  constructor
  · intro i; fin_cases i <;> norm_num [witnessX0]
  · intro i; fin_cases i <;> norm_num [witnessX0, stateUpperBound_zero, stateUpperBound_one,
      stateUpperBound_two, stateUpperBound_three]

private lemma witnessX0_vertices_mem_and_le :
    (∀ j : Option (Fin 4),
      witnessX0 + simplexVertex witnessAlpha0 witnessBeta0 j ∈ stateConstraintSet) ∧
    (∀ j : Option (Fin 4), ∀ i : Fin 4,
      (witnessX0 + simplexVertex witnessAlpha0 witnessBeta0 j) i ≤ terminalStateBound i) := by
  have hsum : witnessBeta0 + ∑ i : Fin 4, witnessAlpha0 i = 0.053 := by
    simp only [witnessBeta0, witnessAlpha0, Fin.sum_univ_four, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
    norm_num
  have hle_term : ∀ j : Option (Fin 4), ∀ i : Fin 4,
      0 ≤ (witnessX0 + simplexVertex witnessAlpha0 witnessBeta0 j) i ∧
      (witnessX0 + simplexVertex witnessAlpha0 witnessBeta0 j) i ≤ terminalStateBound i := by
    intro j i
    cases j with
    | none =>
      simp only [Pi.add_apply, simplexVertex_none_apply]
      fin_cases i <;>
        norm_num [witnessX0, witnessAlpha0, terminalStateBound_zero, terminalStateBound_one,
          terminalStateBound_two, terminalStateBound_three]
    | some r =>
      simp only [Pi.add_apply, simplexVertex_some_apply, hsum]
      fin_cases r <;> fin_cases i <;>
        norm_num [witnessX0, witnessAlpha0, terminalStateBound_zero, terminalStateBound_one,
          terminalStateBound_two, terminalStateBound_three]
  refine ⟨fun j ↦ (mem_stateConstraintSet_iff _).mpr ⟨fun i ↦ (hle_term j i).1, fun i ↦ ?_⟩,
    fun j i ↦ (hle_term j i).2⟩
  have ht := (hle_term j i).2
  rcases fin4_cases i with rfl | rfl | rfl | rfl
  · rw [terminalStateBound_zero] at ht; rw [stateUpperBound_zero]; linarith
  · rw [terminalStateBound_one] at ht; rw [stateUpperBound_one]; linarith
  · rw [terminalStateBound_two] at ht; rw [stateUpperBound_two]; linarith
  · rw [terminalStateBound_three] at ht; rw [stateUpperBound_three]; linarith

private lemma witnessDisturbance_mem_simDisturbanceSet :
    witnessDisturbance ∈ simDisturbanceSet := by
  rw [mem_simDisturbanceSet_iff]
  intro i
  rw [simDisturbanceBound_def]
  fin_cases i <;> norm_num [witnessDisturbance]

private noncomputable def witnessThetaLo (n : ℕ) : Fin 2 → ℝ :=
  trueThetaVec - ((1 / 2 : ℝ) ^ n) • ![0.5, 0.2]

private noncomputable def witnessThetaHi (n : ℕ) : Fin 2 → ℝ :=
  trueThetaVec + ((1 / 2 : ℝ) ^ n) • ![0.5, 0.2]

private lemma witnessThetaLo_le_hi (n : ℕ) (i : Fin 2) :
    witnessThetaLo n i ≤ witnessThetaHi n i := by
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ n := pow_nonneg (by norm_num) n
  simp only [witnessThetaLo, witnessThetaHi, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  rcases fin2_cases i with rfl | rfl
  · rw [vec2_0]; nlinarith
  · rw [vec2_1]; nlinarith

private lemma witnessTheta_monotone (n : ℕ) :
    Icc (witnessThetaLo (n + 1)) (witnessThetaHi (n + 1)) ⊆
      Icc (witnessThetaLo n) (witnessThetaHi n) := by
  have hpow : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
  intro θ hθ
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · have hlo := hθ.1 i
    simp only [witnessThetaLo, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hlo ⊢
    rcases fin2_cases i with rfl | rfl
    · rw [vec2_0] at hlo ⊢; linarith
    · rw [vec2_1] at hlo ⊢; linarith
  · have hhi := hθ.2 i
    simp only [witnessThetaHi, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hhi ⊢
    rcases fin2_cases i with rfl | rfl
    · rw [vec2_0] at hhi ⊢; linarith
    · rw [vec2_1] at hhi ⊢; linarith

private lemma witnessTheta_zero_eq_initialThetaBox :
    Icc (witnessThetaLo 0) (witnessThetaHi 0) = initialThetaBox := by
  have hlo : witnessThetaLo 0 = ![-2 / 9, -0.15] := by
    ext i
    fin_cases i <;> norm_num [witnessThetaLo, trueThetaVec_def]
  have hhi : witnessThetaHi 0 = ![7 / 9, 0.25] := by
    ext i
    fin_cases i <;> norm_num [witnessThetaHi, trueThetaVec_def]
  rw [initialThetaBox_def, hlo, hhi]

private lemma witnessTheta_subset_initialThetaBox (n : ℕ) :
    Icc (witnessThetaLo n) (witnessThetaHi n) ⊆ initialThetaBox := by
  rw [← witnessTheta_zero_eq_initialThetaBox]
  induction n with
  | zero => exact Subset.rfl
  | succ k ih => exact (witnessTheta_monotone k).trans ih

private lemma trueThetaVec_mem_witnessThetaBox (n : ℕ) :
    trueThetaVec ∈ Icc (witnessThetaLo n) (witnessThetaHi n) := by
  have hpow : 0 ≤ (1 / 2 : ℝ) ^ n := pow_nonneg (by norm_num) n
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [witnessThetaLo, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rcases fin2_cases i with rfl | rfl
    · rw [vec2_0]; linarith
    · rw [vec2_1]; linarith
  · simp only [witnessThetaHi, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases fin2_cases i with rfl | rfl
    · rw [vec2_0]; linarith
    · rw [vec2_1]; linarith

/-! ### 2. Public Joint Non-Vacuity Witness Theorems -/

/-- **Joint Non-Vacuity Witness for `nominal_mpc_feasible_all_steps_of_feasible_init`**:
all standing, convexity, first-order lower bound, terminal positive invariance, initial
`IsNominalMPCFeasible`, terminal boundary, and disturbance-box hypotheses of
`nominal_mpc_feasible_all_steps_of_feasible_init` are jointly inhabited on the concrete fed-batch
bioreactor domain `(stateConstraintSet, controlConstraintSet, terminalStateBound,
terminalRefControl, simDisturbanceSet)`. -/
theorem exists_nominal_mpc_all_steps_standing_hypotheses :
    ∃ (f₁ f₂ : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ) (Φ : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ)
      (Kfn : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ)
      (F₁fn F₂fn : (Fin 4 → ℝ) → ℝ → Matrix (Fin 4) (Fin 4) ℝ)
      (B₁fn B₂fn : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ)
      (x0 : Fin 4 → ℝ) (xNom0 : ℕ → Fin 4 → ℝ) (uNom0 : ℕ → ℝ) (uInitPrev : ℝ)
      (c0 : ℕ → ℝ) (α0 : ℕ → Fin 4 → ℝ) (β0 lx0 lu0 : ℕ → ℝ) (w : ℕ → Fin 4 → ℝ),
      Convex ℝ stateConstraintSet ∧
      Convex ℝ controlConstraintSet ∧
      terminalRefControl ∈ controlConstraintSet ∧
      (∀ xNom uNom K c i,
        ConvexOn ℝ univ (fun s ↦ f₁ (xNom + s) (uNom + twoDofControl K c s) i)) ∧
      (∀ xNom uNom K c i,
        ConvexOn ℝ univ (fun s ↦ f₂ (xNom + s) (uNom + twoDofControl K c s) i)) ∧
      (∀ xNom uNom, IsFirstOrderLowerBound 1 f₁ xNom uNom
        (Kfn xNom uNom) (F₁fn xNom uNom) (B₁fn xNom uNom)) ∧
      (∀ xNom uNom, IsFirstOrderLowerBound 1 f₂ xNom uNom
        (Kfn xNom uNom) (F₂fn xNom uNom) (B₂fn xNom uNom)) ∧
      (∀ xNomN αN βN, IsTerminalInvariantRegime stateConstraintSet controlConstraintSet 1 f₁ f₂
        Φ terminalRefControl terminalStateBound xNomN terminalRefControl
        (Kfn xNomN terminalRefControl) (F₁fn xNomN terminalRefControl)
        (F₂fn xNomN terminalRefControl) (B₁fn xNomN terminalRefControl)
        (B₂fn xNomN terminalRefControl) simWMinVec simWMax αN βN) ∧
      IsNominalMPCFeasible simHorizon terminalHorizon 2 stateConstraintSet controlConstraintSet
        1 f₁ f₂ xNom0 uNom0 (fun k ↦ Kfn (xNom0 k) (uNom0 k))
        (fun k ↦ F₁fn (xNom0 k) (uNom0 k)) (fun k ↦ F₂fn (xNom0 k) (uNom0 k))
        (fun k ↦ B₁fn (xNom0 k) (uNom0 k)) (fun k ↦ B₂fn (xNom0 k) (uNom0 k))
        simWMinVec simWMax x0 uInitPrev terminalStateBound c0 α0 β0 lx0 lu0 ∧
      xNom0 simHorizon ∈ stateConstraintSet ∧
      uNom0 simHorizon = terminalRefControl ∧
      (∀ j : Option (Fin 4),
        xNom0 simHorizon + simplexVertex (α0 simHorizon) (β0 simHorizon) j ∈
          stateConstraintSet) ∧
      (∀ n, w n ∈ simDisturbanceSet) ∧
      (∀ n i, simWMinVec i ≤ w n i) ∧
      (∀ n, ∑ i, w n i ≤ simWMax) := by
  have hinit0 : IsInitialTubeFeasible witnessX0 witnessX0 witnessAlpha0 witnessBeta0 := by
    rw [isInitialTubeFeasible_iff]
    constructor
    · intro i; fin_cases i <;> norm_num [witnessAlpha0]
    · norm_num [witnessBeta0]
  have hxu0 : ∀ k < simHorizon, IsVertexStateInputFeasible stateConstraintSet controlConstraintSet
      witnessX0 terminalRefControl (witnessKfn witnessX0 terminalRefControl) 0
      witnessAlpha0 witnessBeta0 :=
    fun _ _ ↦ witness_isVertexStateInputFeasible witnessX0_vertices_mem_and_le.1
      witnessX0_mem_stateConstraintSet
  have htube0 : ∀ k < simHorizon, IsVertexTubeStepFeasible 1 witnessF₁ witnessF₂ witnessX0
      terminalRefControl (witnessKfn witnessX0 terminalRefControl)
      (witnessF₁fn witnessX0 terminalRefControl) (witnessF₂fn witnessX0 terminalRefControl)
      (witnessB₁fn witnessX0 terminalRefControl) (witnessB₂fn witnessX0 terminalRefControl)
      simWMinVec simWMax 0 witnessAlpha0 witnessBeta0 witnessAlpha0 witnessBeta0 := by
    intro _ _
    rw [isVertexTubeStepFeasible_iff]
    refine ⟨fun j i ↦ ?_, fun j ↦ ?_⟩
    · have hbd := (witness_tubeAlphaRHS_bounds witnessX0_mem_stateConstraintSet
        (witnessX0_vertices_mem_and_le.1 j) i).2
      have hle : ![0.011, 0.0011, 0.0011, 0.011] i ≤ witnessAlpha0 i := by
        fin_cases i <;> norm_num [witnessAlpha0]
      exact hbd.trans hle
    · have hbd := (witness_tubeBetaRHS_bounds witnessX0_mem_stateConstraintSet
        (witnessX0_vertices_mem_and_le.1 j)).2
      exact hbd.trans (by norm_num [witnessBeta0])
  have hterm0 : IsTerminalWindowFeasible simHorizon terminalHorizon terminalStateBound
      (fun _ ↦ witnessX0) (fun _ ↦ 0) (fun _ ↦ witnessAlpha0) (fun _ ↦ witnessBeta0) := by
    rw [isTerminalWindowFeasible_iff]
    intro _ _
    exact ⟨rfl, witnessX0_vertices_mem_and_le.2⟩
  obtain ⟨lx0, lu0, hfeas0⟩ := isNominalMPCFeasible_of_core simHorizon terminalHorizon 2
    stateConstraintSet controlConstraintSet 1 witnessF₁ witnessF₂ (fun _ ↦ witnessX0)
    (fun _ ↦ terminalRefControl) (fun _ ↦ witnessKfn witnessX0 terminalRefControl)
    (fun _ ↦ witnessF₁fn witnessX0 terminalRefControl)
    (fun _ ↦ witnessF₂fn witnessX0 terminalRefControl)
    (fun _ ↦ witnessB₁fn witnessX0 terminalRefControl)
    (fun _ ↦ witnessB₂fn witnessX0 terminalRefControl)
    simWMinVec simWMax witnessX0 terminalRefControl terminalStateBound
    (fun _ ↦ 0) (fun _ ↦ witnessAlpha0) (fun _ ↦ witnessBeta0) hinit0 hxu0 htube0 hterm0
  refine ⟨witnessF₁, witnessF₂, witnessPhi, witnessKfn, witnessF₁fn, witnessF₂fn, witnessB₁fn,
    witnessB₂fn, witnessX0, fun _ ↦ witnessX0, fun _ ↦ terminalRefControl, terminalRefControl,
    fun _ ↦ 0, fun _ ↦ witnessAlpha0, fun _ ↦ witnessBeta0, lx0, lu0,
    fun _ ↦ witnessDisturbance, convex_stateConstraintSet, convex_controlConstraintSet,
    terminalRefControl_mem_controlConstraintSet, witnessF₁_conv, witnessF₂_conv,
    witnessF₁_lb, witnessF₂_lb, witness_nominal_inv, hfeas0, witnessX0_mem_stateConstraintSet,
    rfl, witnessX0_vertices_mem_and_le.1, fun _ ↦ witnessDisturbance_mem_simDisturbanceSet,
    fun _ ↦ (mem_simDisturbanceSet_bounds witnessDisturbance_mem_simDisturbanceSet).1,
    fun _ ↦ (mem_simDisturbanceSet_bounds witnessDisturbance_mem_simDisturbanceSet).2⟩

private lemma witness_adaptive_hfeas0 :
    ∃ lx0 lu0 : ℕ → ℝ,
      IsAdaptiveMPCFeasible simHorizon terminalHorizon 2 1 stateConstraintSet controlConstraintSet
        1 witnessF₁ witnessF₂ witnessG₁ witnessG₂ (fun _ ↦ witnessX0)
        (fun _ ↦ terminalRefControl) (fun _ ↦ witnessKfn witnessX0 terminalRefControl)
        (fun _ ↦ witnessF₁fn witnessX0 terminalRefControl)
        (fun _ ↦ witnessF₂fn witnessX0 terminalRefControl)
        (fun _ ↦ witnessB₁fn witnessX0 terminalRefControl)
        (fun _ ↦ witnessB₂fn witnessX0 terminalRefControl) simWMinVec simWMax
        (fun _ ↦ witnessG₁fn witnessX0 terminalRefControl)
        (fun _ ↦ witnessG₂fn witnessX0 terminalRefControl)
        (fun _ ↦ witnessBg₁fn witnessX0 terminalRefControl)
        (fun _ ↦ witnessBg₂fn witnessX0 terminalRefControl)
        (thetaBoxVerticesFinset (witnessThetaLo 0) (witnessThetaHi 0) : Set (Fin 2 → ℝ))
        witnessX0 terminalRefControl terminalStateBound
        (fun _ ↦ 0) (fun _ ↦ witnessAlpha0) (fun _ ↦ witnessBeta0) lx0 lu0 := by
  have hΘ_in_init : ∀ θm ∈ thetaBoxVerticesFinset (witnessThetaLo 0) (witnessThetaHi 0),
      θm ∈ initialThetaBox := fun θm hθm ↦
    witnessTheta_subset_initialThetaBox 0
      (mem_Icc_of_mem_thetaBoxVerticesFinset (witnessThetaLo_le_hi 0) hθm)
  have hinit0 : IsInitialTubeFeasible witnessX0 witnessX0 witnessAlpha0 witnessBeta0 := by
    rw [isInitialTubeFeasible_iff]
    constructor
    · intro i; fin_cases i <;> norm_num [witnessAlpha0]
    · norm_num [witnessBeta0]
  have hxu0 : ∀ k < simHorizon, IsVertexStateInputFeasible stateConstraintSet controlConstraintSet
      witnessX0 terminalRefControl (witnessKfn witnessX0 terminalRefControl) 0
      witnessAlpha0 witnessBeta0 :=
    fun _ _ ↦ witness_isVertexStateInputFeasible witnessX0_vertices_mem_and_le.1
      witnessX0_mem_stateConstraintSet
  have htube0 : ∀ k < simHorizon, IsAdaptiveVertexTubeStepFeasible 1 1 witnessF₁ witnessF₂
      witnessG₁ witnessG₂ witnessX0 terminalRefControl (witnessKfn witnessX0 terminalRefControl)
      (witnessF₁fn witnessX0 terminalRefControl) (witnessF₂fn witnessX0 terminalRefControl)
      (witnessB₁fn witnessX0 terminalRefControl) (witnessB₂fn witnessX0 terminalRefControl)
      simWMinVec simWMax (witnessG₁fn witnessX0 terminalRefControl)
      (witnessG₂fn witnessX0 terminalRefControl) (witnessBg₁fn witnessX0 terminalRefControl)
      (witnessBg₂fn witnessX0 terminalRefControl)
      (thetaBoxVerticesFinset (witnessThetaLo 0) (witnessThetaHi 0) : Set (Fin 2 → ℝ)) 0
      witnessAlpha0 witnessBeta0 witnessAlpha0 witnessBeta0 := by
    intro _ _
    rw [isAdaptiveVertexTubeStepFeasible_iff]
    refine ⟨fun θm hθm j i ↦ ?_, fun θm hθm j ↦ ?_⟩
    · have hbd := (witness_adaptiveTubeAlphaRHS_bounds witnessX0_mem_stateConstraintSet
        (witnessX0_vertices_mem_and_le.1 j) (hΘ_in_init θm hθm) i).2
      have hle : ![0.011, 0.0012, 0.0011, 0.011] i ≤ witnessAlpha0 i := by
        fin_cases i <;> norm_num [witnessAlpha0]
      exact hbd.trans hle
    · have hbd := (witness_adaptiveTubeBetaRHS_bounds witnessX0_mem_stateConstraintSet
        (witnessX0_vertices_mem_and_le.1 j) (hΘ_in_init θm hθm)).2
      exact hbd.trans (by norm_num [witnessBeta0])
  have hterm0 : IsTerminalWindowFeasible simHorizon terminalHorizon terminalStateBound
      (fun _ ↦ witnessX0) (fun _ ↦ 0) (fun _ ↦ witnessAlpha0) (fun _ ↦ witnessBeta0) := by
    rw [isTerminalWindowFeasible_iff]
    intro _ _
    exact ⟨rfl, witnessX0_vertices_mem_and_le.2⟩
  exact isAdaptiveMPCFeasible_of_core simHorizon terminalHorizon 2 1
    stateConstraintSet controlConstraintSet 1 witnessF₁ witnessF₂ witnessG₁ witnessG₂
    (fun _ ↦ witnessX0) (fun _ ↦ terminalRefControl)
    (fun _ ↦ witnessKfn witnessX0 terminalRefControl)
    (fun _ ↦ witnessF₁fn witnessX0 terminalRefControl)
    (fun _ ↦ witnessF₂fn witnessX0 terminalRefControl)
    (fun _ ↦ witnessB₁fn witnessX0 terminalRefControl)
    (fun _ ↦ witnessB₂fn witnessX0 terminalRefControl)
    simWMinVec simWMax
    (fun _ ↦ witnessG₁fn witnessX0 terminalRefControl)
    (fun _ ↦ witnessG₂fn witnessX0 terminalRefControl)
    (fun _ ↦ witnessBg₁fn witnessX0 terminalRefControl)
    (fun _ ↦ witnessBg₂fn witnessX0 terminalRefControl)
    (thetaBoxVerticesFinset (witnessThetaLo 0) (witnessThetaHi 0) : Set (Fin 2 → ℝ))
    witnessX0 terminalRefControl terminalStateBound
    (fun _ ↦ 0) (fun _ ↦ witnessAlpha0) (fun _ ↦ witnessBeta0) hinit0 hxu0 htube0 hterm0

/-- **Joint Non-Vacuity Witness for `adaptive_mpc_feasible_all_steps_of_feasible_init`**:
all standing, convexity, regressor first-order lower bound, nested shrinking vertex-box
`Θvert`, true-parameter containment, adaptive terminal positive invariance, initial
`IsAdaptiveMPCFeasible`, terminal boundary, and disturbance-box hypotheses of
`adaptive_mpc_feasible_all_steps_of_feasible_init` are jointly inhabited on the concrete
fed-batch bioreactor domain `(stateConstraintSet, controlConstraintSet, terminalStateBound,
terminalRefControl, simDisturbanceSet)` with shrinking 4-vertex boxes around `trueThetaVec`. -/
theorem exists_adaptive_mpc_all_steps_standing_hypotheses :
    ∃ (f₁ f₂ : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ) (g₁ g₂ : (Fin 4 → ℝ) → ℝ → Fin 2 → ℝ)
      (Φ : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ) (Kfn : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ)
      (F₁fn F₂fn : (Fin 4 → ℝ) → ℝ → Matrix (Fin 4) (Fin 4) ℝ)
      (B₁fn B₂fn : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ)
      (G₁fn G₂fn : (Fin 4 → ℝ) → ℝ → Matrix (Fin 2) (Fin 4) ℝ)
      (Bg₁fn Bg₂fn : (Fin 4 → ℝ) → ℝ → Fin 2 → ℝ)
      (Θvert : ℕ → Finset (Fin 2 → ℝ)) (hΘ : ∀ n, (Θvert n).Nonempty)
      (x0 : Fin 4 → ℝ) (xNom0 : ℕ → Fin 4 → ℝ) (uNom0 : ℕ → ℝ) (uInitPrev : ℝ)
      (c0 : ℕ → ℝ) (α0 : ℕ → Fin 4 → ℝ) (β0 lx0 lu0 : ℕ → ℝ)
      (θTrue : Fin 2 → ℝ) (w : ℕ → Fin 4 → ℝ),
      Convex ℝ stateConstraintSet ∧
      Convex ℝ controlConstraintSet ∧
      terminalRefControl ∈ controlConstraintSet ∧
      (∀ xNom uNom K c i,
        ConvexOn ℝ univ (fun s ↦ f₁ (xNom + s) (uNom + twoDofControl K c s) i)) ∧
      (∀ xNom uNom K c i,
        ConvexOn ℝ univ (fun s ↦ f₂ (xNom + s) (uNom + twoDofControl K c s) i)) ∧
      (∀ xNom uNom K c m,
        ConvexOn ℝ univ (fun s ↦ g₁ (xNom + s) (uNom + twoDofControl K c s) m)) ∧
      (∀ xNom uNom K c m,
        ConvexOn ℝ univ (fun s ↦ g₂ (xNom + s) (uNom + twoDofControl K c s) m)) ∧
      (∀ xNom uNom, IsFirstOrderLowerBound 1 f₁ xNom uNom
        (Kfn xNom uNom) (F₁fn xNom uNom) (B₁fn xNom uNom)) ∧
      (∀ xNom uNom, IsFirstOrderLowerBound 1 f₂ xNom uNom
        (Kfn xNom uNom) (F₂fn xNom uNom) (B₂fn xNom uNom)) ∧
      (∀ xNom uNom, IsRegressorFirstOrderLowerBound 1 g₁ xNom uNom
        (Kfn xNom uNom) (G₁fn xNom uNom) (Bg₁fn xNom uNom)) ∧
      (∀ xNom uNom, IsRegressorFirstOrderLowerBound 1 g₂ xNom uNom
        (Kfn xNom uNom) (G₂fn xNom uNom) (Bg₂fn xNom uNom)) ∧
      (∀ n, (Θvert (n + 1) : Set (Fin 2 → ℝ)) ⊆ convexHull ℝ (Θvert n : Set (Fin 2 → ℝ))) ∧
      (∀ n xNomN αN βN,
        IsAdaptiveTerminalInvariantRegime stateConstraintSet controlConstraintSet 1 1 f₁ f₂
          g₁ g₂ Φ terminalRefControl terminalStateBound xNomN terminalRefControl
          (Kfn xNomN terminalRefControl) (F₁fn xNomN terminalRefControl)
          (F₂fn xNomN terminalRefControl) (B₁fn xNomN terminalRefControl)
          (B₂fn xNomN terminalRefControl) simWMinVec simWMax
          (G₁fn xNomN terminalRefControl) (G₂fn xNomN terminalRefControl)
          (Bg₁fn xNomN terminalRefControl) (Bg₂fn xNomN terminalRefControl)
          (Θvert n) (hΘ n) αN βN) ∧
      IsAdaptiveMPCFeasible simHorizon terminalHorizon 2 1 stateConstraintSet controlConstraintSet
        1 f₁ f₂ g₁ g₂ xNom0 uNom0 (fun k ↦ Kfn (xNom0 k) (uNom0 k))
        (fun k ↦ F₁fn (xNom0 k) (uNom0 k)) (fun k ↦ F₂fn (xNom0 k) (uNom0 k))
        (fun k ↦ B₁fn (xNom0 k) (uNom0 k)) (fun k ↦ B₂fn (xNom0 k) (uNom0 k))
        simWMinVec simWMax (fun k ↦ G₁fn (xNom0 k) (uNom0 k)) (fun k ↦ G₂fn (xNom0 k) (uNom0 k))
        (fun k ↦ Bg₁fn (xNom0 k) (uNom0 k)) (fun k ↦ Bg₂fn (xNom0 k) (uNom0 k))
        (Θvert 0 : Set (Fin 2 → ℝ)) x0 uInitPrev terminalStateBound c0 α0 β0 lx0 lu0 ∧
      xNom0 simHorizon ∈ stateConstraintSet ∧
      uNom0 simHorizon = terminalRefControl ∧
      (∀ j : Option (Fin 4),
        xNom0 simHorizon + simplexVertex (α0 simHorizon) (β0 simHorizon) j ∈
          stateConstraintSet) ∧
      (∀ n, θTrue ∈ convexHull ℝ (Θvert n : Set (Fin 2 → ℝ))) ∧
      (∀ n, w n ∈ simDisturbanceSet) ∧
      (∀ n i, simWMinVec i ≤ w n i) ∧
      (∀ n, ∑ i, w n i ≤ simWMax) := by
  let Θvert : ℕ → Finset (Fin 2 → ℝ) :=
    fun n ↦ thetaBoxVerticesFinset (witnessThetaLo n) (witnessThetaHi n)
  let hΘ : ∀ n, (Θvert n).Nonempty := fun n ↦ thetaBoxVerticesFinset_nonempty _ _
  have hΘ_in_init : ∀ n, ∀ θm ∈ Θvert n, θm ∈ initialThetaBox := fun n θm hθm ↦
    witnessTheta_subset_initialThetaBox n
      (mem_Icc_of_mem_thetaBoxVerticesFinset (witnessThetaLo_le_hi n) hθm)
  have hconv_eq : ∀ n, Icc (witnessThetaLo n) (witnessThetaHi n) =
      convexHull ℝ (Θvert n : Set (Fin 2 → ℝ)) := by
    intro n
    have hpoly := @polytopicThetaSet_eq_convexHull_thetaBoxVerticesFinset
      (boxHalfspaceRHS (witnessThetaLo n) (witnessThetaHi n))
      ⟨trueThetaVec, by
        rw [polytopicThetaSet_boxHalfspaceMatrix_eq_Icc]
        exact trueThetaVec_mem_witnessThetaBox n⟩
    simpa only [polytopicThetaSet_boxHalfspaceMatrix_eq_Icc,
      boxLowerBound_boxHalfspaceRHS, boxUpperBound_boxHalfspaceRHS] using hpoly
  have hsub : ∀ n,
      (Θvert (n + 1) : Set (Fin 2 → ℝ)) ⊆ convexHull ℝ (Θvert n : Set (Fin 2 → ℝ)) := by
    intro n θm hθm
    rw [← hconv_eq n]
    exact witnessTheta_monotone n
      (mem_Icc_of_mem_thetaBoxVerticesFinset (witnessThetaLo_le_hi (n + 1)) hθm)
  obtain ⟨lx0, lu0, hfeas0⟩ := witness_adaptive_hfeas0
  refine ⟨witnessF₁, witnessF₂, witnessG₁, witnessG₂, witnessPhi, witnessKfn, witnessF₁fn,
    witnessF₂fn, witnessB₁fn, witnessB₂fn, witnessG₁fn, witnessG₂fn, witnessBg₁fn, witnessBg₂fn,
    Θvert, hΘ, witnessX0, fun _ ↦ witnessX0, fun _ ↦ terminalRefControl, terminalRefControl,
    fun _ ↦ 0, fun _ ↦ witnessAlpha0, fun _ ↦ witnessBeta0, lx0, lu0, trueThetaVec,
    fun _ ↦ witnessDisturbance, convex_stateConstraintSet, convex_controlConstraintSet,
    terminalRefControl_mem_controlConstraintSet, witnessF₁_conv, witnessF₂_conv,
    witnessG₁_conv, witnessG₂_conv, witnessF₁_lb, witnessF₂_lb, witnessG₁_lb, witnessG₂_lb,
    hsub, fun n ↦ witness_adaptive_inv (Θvert n) (hΘ n) (hΘ_in_init n), hfeas0,
    witnessX0_mem_stateConstraintSet, rfl, witnessX0_vertices_mem_and_le.1,
    fun n ↦ (hconv_eq n) ▸ trueThetaVec_mem_witnessThetaBox n,
    fun _ ↦ witnessDisturbance_mem_simDisturbanceSet,
    fun _ ↦ (mem_simDisturbanceSet_bounds witnessDisturbance_mem_simDisturbanceSet).1,
    fun _ ↦ (mem_simDisturbanceSet_bounds witnessDisturbance_mem_simDisturbanceSet).2⟩

/-- **Joint Non-Vacuity Witness for `adaptive_mpc_feasible_of_setMembershipLP`**:
all standing, convexity, regressor first-order lower bound, set-membership LP update sequence
`(hSeq, USeq)` starting at `initialThetaBox` and containing `trueThetaVec`, adaptive terminal
positive invariance, initial `IsAdaptiveMPCFeasible`, terminal boundary, and disturbance-box
hypotheses of `adaptive_mpc_feasible_of_setMembershipLP` are jointly inhabited on
`(stateConstraintSet, controlConstraintSet, terminalStateBound, terminalRefControl,
simDisturbanceSet)`. -/
theorem exists_adaptive_mpc_setMembershipLP_standing_hypotheses :
    ∃ (f₁ f₂ : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ) (g₁ g₂ : (Fin 4 → ℝ) → ℝ → Fin 2 → ℝ)
      (Φ : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ) (Kfn : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ)
      (F₁fn F₂fn : (Fin 4 → ℝ) → ℝ → Matrix (Fin 4) (Fin 4) ℝ)
      (B₁fn B₂fn : (Fin 4 → ℝ) → ℝ → Fin 4 → ℝ)
      (G₁fn G₂fn : (Fin 4 → ℝ) → ℝ → Matrix (Fin 2) (Fin 4) ℝ)
      (Bg₁fn Bg₂fn : (Fin 4 → ℝ) → ℝ → Fin 2 → ℝ)
      (hSeq : ℕ → Fin (2 + 2) → ℝ) (USeq : ℕ → Set (Fin 2 → ℝ))
      (θTrue : Fin 2 → ℝ)
      (x0 : Fin 4 → ℝ) (xNom0 : ℕ → Fin 4 → ℝ) (uNom0 : ℕ → ℝ) (uInitPrev : ℝ)
      (c0 : ℕ → ℝ) (α0 : ℕ → Fin 4 → ℝ) (β0 lx0 lu0 : ℕ → ℝ) (w : ℕ → Fin 4 → ℝ),
      Convex ℝ stateConstraintSet ∧
      Convex ℝ controlConstraintSet ∧
      terminalRefControl ∈ controlConstraintSet ∧
      (∀ xNom uNom K c i,
        ConvexOn ℝ univ (fun s ↦ f₁ (xNom + s) (uNom + twoDofControl K c s) i)) ∧
      (∀ xNom uNom K c i,
        ConvexOn ℝ univ (fun s ↦ f₂ (xNom + s) (uNom + twoDofControl K c s) i)) ∧
      (∀ xNom uNom K c m,
        ConvexOn ℝ univ (fun s ↦ g₁ (xNom + s) (uNom + twoDofControl K c s) m)) ∧
      (∀ xNom uNom K c m,
        ConvexOn ℝ univ (fun s ↦ g₂ (xNom + s) (uNom + twoDofControl K c s) m)) ∧
      (∀ xNom uNom, IsFirstOrderLowerBound 1 f₁ xNom uNom
        (Kfn xNom uNom) (F₁fn xNom uNom) (B₁fn xNom uNom)) ∧
      (∀ xNom uNom, IsFirstOrderLowerBound 1 f₂ xNom uNom
        (Kfn xNom uNom) (F₂fn xNom uNom) (B₂fn xNom uNom)) ∧
      (∀ xNom uNom, IsRegressorFirstOrderLowerBound 1 g₁ xNom uNom
        (Kfn xNom uNom) (G₁fn xNom uNom) (Bg₁fn xNom uNom)) ∧
      (∀ xNom uNom, IsRegressorFirstOrderLowerBound 1 g₂ xNom uNom
        (Kfn xNom uNom) (G₂fn xNom uNom) (Bg₂fn xNom uNom)) ∧
      polytopicThetaSet (boxHalfspaceMatrix 2) (hSeq 0) = initialThetaBox ∧
      (∀ n : ℕ, IsSetMembershipLPUpdate (boxHalfspaceMatrix 2) (hSeq n) (USeq n) (hSeq (n + 1))) ∧
      θTrue ∈ polytopicThetaSet (boxHalfspaceMatrix 2) (hSeq 0) ∧
      (∀ n : ℕ, θTrue ∈ USeq n) ∧
      (∀ n xNomN αN βN,
        IsAdaptiveTerminalInvariantRegime stateConstraintSet controlConstraintSet 1 1 f₁ f₂
          g₁ g₂ Φ terminalRefControl terminalStateBound xNomN terminalRefControl
          (Kfn xNomN terminalRefControl) (F₁fn xNomN terminalRefControl)
          (F₂fn xNomN terminalRefControl) (B₁fn xNomN terminalRefControl)
          (B₂fn xNomN terminalRefControl) simWMinVec simWMax
          (G₁fn xNomN terminalRefControl) (G₂fn xNomN terminalRefControl)
          (Bg₁fn xNomN terminalRefControl) (Bg₂fn xNomN terminalRefControl)
          (thetaBoxVerticesFinset (boxLowerBound (hSeq n)) (boxUpperBound (hSeq n)))
          (thetaBoxVerticesFinset_nonempty _ _) αN βN) ∧
      IsAdaptiveMPCFeasible simHorizon terminalHorizon 2 1 stateConstraintSet controlConstraintSet
        1 f₁ f₂ g₁ g₂ xNom0 uNom0 (fun k ↦ Kfn (xNom0 k) (uNom0 k))
        (fun k ↦ F₁fn (xNom0 k) (uNom0 k)) (fun k ↦ F₂fn (xNom0 k) (uNom0 k))
        (fun k ↦ B₁fn (xNom0 k) (uNom0 k)) (fun k ↦ B₂fn (xNom0 k) (uNom0 k))
        simWMinVec simWMax (fun k ↦ G₁fn (xNom0 k) (uNom0 k)) (fun k ↦ G₂fn (xNom0 k) (uNom0 k))
        (fun k ↦ Bg₁fn (xNom0 k) (uNom0 k)) (fun k ↦ Bg₂fn (xNom0 k) (uNom0 k))
        (thetaBoxVerticesFinset (boxLowerBound (hSeq 0)) (boxUpperBound (hSeq 0)) :
          Set (Fin 2 → ℝ))
        x0 uInitPrev terminalStateBound c0 α0 β0 lx0 lu0 ∧
      xNom0 simHorizon ∈ stateConstraintSet ∧
      uNom0 simHorizon = terminalRefControl ∧
      (∀ j : Option (Fin 4),
        xNom0 simHorizon + simplexVertex (α0 simHorizon) (β0 simHorizon) j ∈
          stateConstraintSet) ∧
      (∀ n, w n ∈ simDisturbanceSet) ∧
      (∀ n i, simWMinVec i ≤ w n i) ∧
      (∀ n, ∑ i, w n i ≤ simWMax) := by
  let hSeq : ℕ → Fin (2 + 2) → ℝ := fun n ↦ boxHalfspaceRHS (witnessThetaLo n) (witnessThetaHi n)
  let USeq : ℕ → Set (Fin 2 → ℝ) := fun n ↦ Icc (witnessThetaLo (n + 1)) (witnessThetaHi (n + 1))
  have hpoly_eq : ∀ n, polytopicThetaSet (boxHalfspaceMatrix 2) (hSeq n) =
      Icc (witnessThetaLo n) (witnessThetaHi n) := fun n ↦
    polytopicThetaSet_boxHalfspaceMatrix_eq_Icc (witnessThetaLo n) (witnessThetaHi n)
  have hup : ∀ n : ℕ,
      IsSetMembershipLPUpdate (boxHalfspaceMatrix 2) (hSeq n) (USeq n) (hSeq (n + 1)) := by
    intro n
    rw [isSetMembershipLPUpdate_def, hpoly_eq n]
    constructor
    · intro θ hθ i
      have hmem : θ ∈ polytopicThetaSet (boxHalfspaceMatrix 2) (hSeq (n + 1)) := by
        rw [hpoly_eq (n + 1)]
        exact hθ.2
      exact (mem_polytopicThetaSet_iff _ _ _).mp hmem i
    · intro i
      refine Fin.addCases (fun r ↦ ?_) (fun r ↦ ?_) i
      · simp only [hSeq, boxHalfspaceRHS_castAdd]
        have hhi_mem : witnessThetaHi (n + 1) ∈
            Icc (witnessThetaLo (n + 1)) (witnessThetaHi (n + 1)) :=
          ⟨witnessThetaLo_le_hi (n + 1), fun _ ↦ le_rfl⟩
        exact (witnessTheta_monotone n hhi_mem).2 r
      · simp only [hSeq, boxHalfspaceRHS_natAdd]
        have hlo_mem : witnessThetaLo (n + 1) ∈
            Icc (witnessThetaLo (n + 1)) (witnessThetaHi (n + 1)) :=
          ⟨fun _ ↦ le_rfl, witnessThetaLo_le_hi (n + 1)⟩
        linarith [(witnessTheta_monotone n hlo_mem).1 r]
  have hinv_lp : ∀ n xNomN αN βN,
      IsAdaptiveTerminalInvariantRegime stateConstraintSet controlConstraintSet 1 1 witnessF₁
        witnessF₂ witnessG₁ witnessG₂ witnessPhi terminalRefControl terminalStateBound xNomN
        terminalRefControl (witnessKfn xNomN terminalRefControl)
        (witnessF₁fn xNomN terminalRefControl) (witnessF₂fn xNomN terminalRefControl)
        (witnessB₁fn xNomN terminalRefControl) (witnessB₂fn xNomN terminalRefControl)
        simWMinVec simWMax (witnessG₁fn xNomN terminalRefControl)
        (witnessG₂fn xNomN terminalRefControl) (witnessBg₁fn xNomN terminalRefControl)
        (witnessBg₂fn xNomN terminalRefControl)
        (thetaBoxVerticesFinset (boxLowerBound (hSeq n)) (boxUpperBound (hSeq n)))
        (thetaBoxVerticesFinset_nonempty _ _) αN βN := by
    intro n xNomN αN βN
    simp only [hSeq, boxLowerBound_boxHalfspaceRHS, boxUpperBound_boxHalfspaceRHS]
    exact witness_adaptive_inv
      (thetaBoxVerticesFinset (witnessThetaLo n) (witnessThetaHi n))
      (thetaBoxVerticesFinset_nonempty _ _)
      (fun θm hθm ↦ witnessTheta_subset_initialThetaBox n
        (mem_Icc_of_mem_thetaBoxVerticesFinset (witnessThetaLo_le_hi n) hθm))
      xNomN αN βN
  obtain ⟨lx0, lu0, hfeas0⟩ := witness_adaptive_hfeas0
  have hfeas_lp : IsAdaptiveMPCFeasible simHorizon terminalHorizon 2 1 stateConstraintSet
      controlConstraintSet 1 witnessF₁ witnessF₂ witnessG₁ witnessG₂ (fun _ ↦ witnessX0)
      (fun _ ↦ terminalRefControl) (fun _ ↦ witnessKfn witnessX0 terminalRefControl)
      (fun _ ↦ witnessF₁fn witnessX0 terminalRefControl)
      (fun _ ↦ witnessF₂fn witnessX0 terminalRefControl)
      (fun _ ↦ witnessB₁fn witnessX0 terminalRefControl)
      (fun _ ↦ witnessB₂fn witnessX0 terminalRefControl) simWMinVec simWMax
      (fun _ ↦ witnessG₁fn witnessX0 terminalRefControl)
      (fun _ ↦ witnessG₂fn witnessX0 terminalRefControl)
      (fun _ ↦ witnessBg₁fn witnessX0 terminalRefControl)
      (fun _ ↦ witnessBg₂fn witnessX0 terminalRefControl)
      (thetaBoxVerticesFinset (boxLowerBound (hSeq 0)) (boxUpperBound (hSeq 0)) : Set (Fin 2 → ℝ))
      witnessX0 terminalRefControl terminalStateBound
      (fun _ ↦ 0) (fun _ ↦ witnessAlpha0) (fun _ ↦ witnessBeta0) lx0 lu0 := by
    simpa only [hSeq, boxLowerBound_boxHalfspaceRHS, boxUpperBound_boxHalfspaceRHS] using hfeas0
  refine ⟨witnessF₁, witnessF₂, witnessG₁, witnessG₂, witnessPhi, witnessKfn, witnessF₁fn,
    witnessF₂fn, witnessB₁fn, witnessB₂fn, witnessG₁fn, witnessG₂fn, witnessBg₁fn, witnessBg₂fn,
    hSeq, USeq, trueThetaVec, witnessX0, fun _ ↦ witnessX0, fun _ ↦ terminalRefControl,
    terminalRefControl, fun _ ↦ 0, fun _ ↦ witnessAlpha0, fun _ ↦ witnessBeta0, lx0, lu0,
    fun _ ↦ witnessDisturbance, convex_stateConstraintSet, convex_controlConstraintSet,
    terminalRefControl_mem_controlConstraintSet, witnessF₁_conv, witnessF₂_conv,
    witnessG₁_conv, witnessG₂_conv, witnessF₁_lb, witnessF₂_lb, witnessG₁_lb, witnessG₂_lb,
    (hpoly_eq 0).trans witnessTheta_zero_eq_initialThetaBox, hup,
    (hpoly_eq 0).symm ▸ trueThetaVec_mem_witnessThetaBox 0,
    fun n ↦ trueThetaVec_mem_witnessThetaBox (n + 1), hinv_lp, hfeas_lp,
    witnessX0_mem_stateConstraintSet, rfl, witnessX0_vertices_mem_and_le.1,
    fun _ ↦ witnessDisturbance_mem_simDisturbanceSet,
    fun _ ↦ (mem_simDisturbanceSet_bounds witnessDisturbance_mem_simDisturbanceSet).1,
    fun _ ↦ (mem_simDisturbanceSet_bounds witnessDisturbance_mem_simDisturbanceSet).2⟩

end Papers.arxiv_2502_01488
