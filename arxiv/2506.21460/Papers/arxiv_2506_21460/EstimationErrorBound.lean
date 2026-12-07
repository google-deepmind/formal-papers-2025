module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin J. Wainwright, "Wild refitting for
   black box prediction", arXiv:2506.21460 (v1), https://arxiv.org/abs/2506.21460. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21460.WildComplexity
public import Papers.arxiv_2506_21460.RademacherConcentration

/-!
# Statistical Estimation Error Bounds via Wild Complexity

This module formalizes, under standard Lean axioms, the statistical estimation error guarantees via
wild complexity and convex wild refitting, as well as uniform-in-radius peeling concentration for
projected noise complexity (both on the Rademacher sign space and under general independent
symmetric observation noise) from Martin J. Wainwright, *"Wild refitting for black box prediction"*
(`arXiv:2506.21460v2`).

## Main declarations

- Basic estimation error inequality and localized Rademacher monotonicity:
  `Papers.arxiv_2506_21460.estError_sq_le_projNoiseComplexity`,
  `Papers.arxiv_2506_21460.projRademacherComplexity_mono`,
  `Papers.arxiv_2506_21460.integral_projRademacherComplexity_mono`.
- Uniform random-radius peeling concentration for projected noise complexity:
  `Papers.arxiv_2506_21460.measureReal_forall_projNoiseComplexity_le_ge`,
  `Papers.arxiv_2506_21460.measureReal_joint_forall_projNoiseComplexity_le_ge`,
  `Papers.arxiv_2506_21460.measureReal_forall_projNoiseComplexity_le_ge_of_isIndepSymmetricNoise`.
- High-probability estimation error bounds via wild complexity and convex wild refitting:
  `Papers.arxiv_2506_21460.measureReal_estError_sq_le_max_wildComplexity`,
  `Papers.arxiv_2506_21460.estError_sq_le_max_wildRefit_of_le_max_wildComplexity`,
  `Papers.arxiv_2506_21460.measureReal_estError_sq_le_max_wildRefit`.

## Source correspondence

- `final_wild_refitting.tex` (`arXiv:2506.21460v2`):
  - Section 3.3,
    Section 5.2, and Section 5.2.2:
    Theorem 2 high-probability estimation error bounds via wild complexity and convex wild
    refitting.
  - Section 5.2.1 and Section 5.3.1: Lemma 5 basic estimation error inequality under firm
    non-expansiveness.
  - Section 5.2.1 and Section 5.3.2: Lemma 6 uniform-in-radius peeling bound for projected noise
    complexity.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2506_21460

/-! ### 1. Basic estimation error inequality and Rademacher representation -/

/-- Basic estimation error bound via projected noise complexity: given an estimation procedure
$\mathcal{M}$ that is firmly non-expansive around $f^*$, with noiseless projection
$f^\dagger = \mathcal{M}(f^*(x_1^n))$ and noisy estimate
$\widehat{f} = \mathcal{M}(f^*(x_1^n) + w) \in \mathcal{F}$, the estimation error
$\widehat{r}_n = \|\widehat{f} - f^\dagger\|_n$ satisfies
$\widehat{r}_n^2 \le Z_n(\widehat{r}_n)$. -/
theorem estError_sq_le_projNoiseComplexity {X : Type*} {n : ℕ} {x : Fin n → X}
    {F : Set (X → ℝ)} {M : (Fin n → ℝ) → (X → ℝ)} {fstar : X → ℝ} {w : Fin n → ℝ}
    (hM : IsFirmlyNonExpansiveAround x M fstar)
    (hfhat : M (fun i ↦ fstar (x i) + w i) ∈ F) :
    let fproj := M (fun i ↦ fstar (x i))
    let fhat := M (fun i ↦ fstar (x i) + w i)
    (empNorm x (fhat - fproj)) ^ 2 ≤
      projNoiseComplexity x F w fproj (empNorm x (fhat - fproj)) := by
  intro fproj fhat
  calc
    (empNorm x (fhat - fproj)) ^ 2
        = empNormSq x (fhat - fproj) := empNorm_sq x (fhat - fproj)
    _ ≤ empInnerVec x w (fhat - fproj) := hM w
    _ = projOptimism x w fproj fhat := rfl
    _ ≤ projNoiseComplexity x F w fproj (empNorm x (fhat - fproj)) :=
        projOptimism_le_projNoiseComplexity hfhat

private noncomputable def projBallVecSet {X : Type*} {n : ℕ} (x : Fin n → X) (F : Set (X → ℝ))
    (wMag : Fin n → ℝ) (fproj : X → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  (fun (f : X → ℝ) (i : Fin n) ↦ (n : ℝ)⁻¹ * wMag i * (f (x i) - fproj (x i))) ''
    empBall x F fproj r

private lemma projBallVecSet_nonempty {X : Type*} {n : ℕ} {x : Fin n → X} {F : Set (X → ℝ)}
    (wMag : Fin n → ℝ) {fproj : X → ℝ} (hfproj : fproj ∈ F) {r : ℝ} (hr : 0 ≤ r) :
    (projBallVecSet x F wMag fproj r).Nonempty :=
  ⟨_, fproj, self_mem_empBall hfproj hr, rfl⟩

private lemma projBallVecSet_sum_sq_le {X : Type*} {n : ℕ} {x : Fin n → X} {F : Set (X → ℝ)}
    (wMag : Fin n → ℝ) (fproj : X → ℝ) (r : ℝ) :
    ∀ v ∈ projBallVecSet x F wMag fproj r,
      ∑ i : Fin n, (v i) ^ 2 ≤ (vecInfNorm wMag * r / Real.sqrt (n : ℝ)) ^ 2 := by
  rintro v ⟨f, hf, rfl⟩
  have hle := sum_sq_mul_le_of_empNorm_le wMag hf
  refine hle.trans_eq ?_
  rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

private lemma projNoiseComplexity_signedNoise_eq_rademacherSup {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (fproj : X → ℝ)
    (εw : RademacherVec n) (r : ℝ) :
    projNoiseComplexity x F (signedNoise wMag εw) fproj r =
      rademacherSup (projBallVecSet x F wMag fproj r) εw := by
  rw [rademacherSup_def]
  dsimp [projBallVecSet]
  rw [← Set.image_comp]
  change sSup ((fun f : X → ℝ ↦ empInnerVec x (signedNoise wMag εw) (f - fproj)) ''
      empBall x F fproj r) = _
  congr 2
  funext f
  change (n : ℝ)⁻¹ * ∑ i : Fin n,
      (ProbabilityTheory.rademacherSign (εw i) * wMag i) * (f (x i) - fproj (x i)) =
    ∑ i : Fin n,
      ProbabilityTheory.rademacherSign (εw i) * ((n : ℝ)⁻¹ * wMag i * (f (x i) - fproj (x i)))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma projRademacherComplexity_eq_projNoiseComplexity {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (w : Fin n → ℝ) (fproj : X → ℝ)
    (ε : Fin n → Bool) (r : ℝ) :
    projRademacherComplexity x F w fproj ε r =
      projNoiseComplexity x F
        (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * w i) fproj r :=
  rfl

/-- Monotonicity of $r \mapsto Z_n^\varepsilon(r)$ for $0 \le r_1 \le r_2$ when
$f^\dagger \in \mathcal{F}$. -/
theorem projRademacherComplexity_mono {X : Type*} {n : ℕ} {x : Fin n → X} {F : Set (X → ℝ)}
    {w : Fin n → ℝ} {fproj : X → ℝ} {ε : Fin n → Bool} (hfproj : fproj ∈ F)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    projRademacherComplexity x F w fproj ε r₁ ≤
      projRademacherComplexity x F w fproj ε r₂ :=
  projNoiseComplexity_mono hfproj hr₁ h

/-- Monotonicity of the expected Rademacher complexity $\mathbb{E}_\varepsilon[Z_n^\varepsilon(r)]$
in the radius $r \ge 0$ when $f^\dagger \in \mathcal{F}$. -/
theorem integral_projRademacherComplexity_mono {X : Type*} {n : ℕ} {x : Fin n → X}
    {F : Set (X → ℝ)} {w : Fin n → ℝ} {fproj : X → ℝ} (hfproj : fproj ∈ F)
    {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (h : r₁ ≤ r₂) :
    (∫ ε, projRademacherComplexity x F w fproj ε r₁ ∂(rademacherMeasure n)) ≤
      ∫ ε, projRademacherComplexity x F w fproj ε r₂ ∂(rademacherMeasure n) :=
  integral_mono Integrable.of_finite Integrable.of_finite fun _ ↦
    projRademacherComplexity_mono hfproj hr₁ h

private lemma projRademacherComplexity_signedNoise_eq_rademacherSup {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (fproj : X → ℝ)
    (εw ε : RademacherVec n) (r : ℝ) :
    projRademacherComplexity x F (signedNoise wMag εw) fproj ε r =
      rademacherSup (projBallVecSet x F wMag fproj r) (rademacherMul εw ε) := by
  rw [projRademacherComplexity_eq_projNoiseComplexity,
    ← projNoiseComplexity_signedNoise_eq_rademacherSup]
  congr 2
  funext i
  change ProbabilityTheory.rademacherSign (ε i) *
      (ProbabilityTheory.rademacherSign (εw i) * wMag i) =
    ProbabilityTheory.rademacherSign (rademacherMul εw ε i) * wMag i
  rw [rademacherSign_rademacherMul]
  ring

private lemma integral_projRademacherComplexity_signedNoise_eq {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (fproj : X → ℝ)
    (εw : RademacherVec n) (r : ℝ) :
    (∫ ε, projRademacherComplexity x F (signedNoise wMag εw) fproj ε r ∂(rademacherMeasure n)) =
      ∫ ε', rademacherSup (projBallVecSet x F wMag fproj r) ε' ∂(rademacherMeasure n) := by
  simp_rw [projRademacherComplexity_signedNoise_eq_rademacherSup]
  exact integral_rademacherMul_left εw (rademacherSup (projBallVecSet x F wMag fproj r))

/-! ### 2. Geometric peeling infrastructure and uniform-in-radius concentration -/

private lemma measurableSet_rademacher {n : ℕ} (s : Set (RademacherVec n)) :
    MeasurableSet s :=
  (Set.toFinite s).measurableSet

private lemma measurableSet_jointRademacher {n : ℕ}
    (s : Set (RademacherVec n × RademacherVec n)) :
    MeasurableSet s :=
  (Set.toFinite s).measurableSet

private lemma sum_geom_lt_one_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (M : ℕ) :
    ∑ m ∈ Finset.range M, q ^ m ≤ 1 / (1 - q) := by
  have hsub : 0 < 1 - q := sub_pos.mpr hq1
  rw [le_div_iff₀ hsub]
  have hid : (∑ m ∈ Finset.range M, q ^ m) * (1 - q) = 1 - q ^ M := by
    induction M with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      ring
  rw [hid]
  linarith [pow_nonneg hq0 M]

private lemma measureReal_iUnion_lt_le {n : ℕ} (E : ℕ → Set (RademacherVec n)) :
    ∀ M : ℕ, (rademacherMeasure n).real {εw : RademacherVec n | ∃ m < M, εw ∈ E m} ≤
      ∑ m ∈ Finset.range M, (rademacherMeasure n).real (E m)
  | 0 => by simp
  | M + 1 => by
    have hsub : {εw : RademacherVec n | ∃ m < M + 1, εw ∈ E m} ⊆
        {εw : RademacherVec n | ∃ m < M, εw ∈ E m} ∪ E M := by
      rintro εw ⟨m, hm, hEm⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
      · exact Or.inl ⟨m, hlt, hEm⟩
      · exact Or.inr hEm
    rw [Finset.sum_range_succ]
    exact (measureReal_mono hsub).trans
      ((measureReal_union_le _ _).trans
        (add_le_add (measureReal_iUnion_lt_le E M) le_rfl))

private lemma measureReal_exists_nat_le_of_geom {n : ℕ} (E : ℕ → Set (RademacherVec n))
    {a q : ℝ} (ha : 0 ≤ a) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hE : ∀ m : ℕ, (rademacherMeasure n).real (E m) ≤ a * q ^ m) :
    (rademacherMeasure n).real {εw : RademacherVec n | ∃ m : ℕ, εw ∈ E m} ≤
      a / (1 - q) := by
  classical
  let idx : RademacherVec n → ℕ := fun εw ↦
    if h : ∃ m : ℕ, εw ∈ E m then Nat.find h + 1 else 0
  let M : ℕ := Finset.sup Finset.univ idx
  have hsub :
      {εw : RademacherVec n | ∃ m : ℕ, εw ∈ E m} ⊆
        {εw : RademacherVec n | ∃ m < M, εw ∈ E m} := by
    intro εw hεw
    simp only [Set.mem_ofPred_eq] at hεw ⊢
    refine ⟨Nat.find hεw, ?_, Nat.find_spec hεw⟩
    have hlt : Nat.find hεw < idx εw := by
      simp [idx, hεw]
    exact hlt.trans_le (Finset.le_sup (f := idx) (Finset.mem_univ εw))
  calc
    (rademacherMeasure n).real {εw : RademacherVec n | ∃ m : ℕ, εw ∈ E m}
        ≤ (rademacherMeasure n).real {εw : RademacherVec n | ∃ m < M, εw ∈ E m} :=
          measureReal_mono hsub
    _ ≤ ∑ m ∈ Finset.range M, (rademacherMeasure n).real (E m) :=
          measureReal_iUnion_lt_le E M
    _ ≤ ∑ m ∈ Finset.range M, a * q ^ m :=
          Finset.sum_le_sum fun m _ ↦ hE m
    _ = a * ∑ m ∈ Finset.range M, q ^ m := by rw [← Finset.mul_sum]
    _ ≤ a * (1 / (1 - q)) :=
          mul_le_mul_of_nonneg_left (sum_geom_lt_one_le hq0 hq1 M) ha
    _ = a / (1 - q) := mul_one_div a (1 - q)

private lemma one_add_mul_sub_le_pow {α : ℝ} (hα : 1 ≤ α) (m : ℕ) :
    1 + (m : ℝ) * (α - 1) ≤ α ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    push_cast
    have h1 : 0 ≤ α - 1 := sub_nonneg.mpr hα
    have h2 : 0 ≤ (k : ℝ) * (α - 1) := mul_nonneg (Nat.cast_nonneg k) h1
    calc
      1 + ((k : ℝ) + 1) * (α - 1)
          ≤ (1 + (k : ℝ) * (α - 1)) * α := by nlinarith
      _ ≤ α ^ k * α := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = α ^ (k + 1) := by ring

private lemma exists_geom_grid_interval {α r₀ r : ℝ} (hα : 1 < α) (hr₀ : 0 < r₀)
    (hr : r₀ ≤ r) :
    ∃ m : ℕ, α ^ m * r₀ ≤ r ∧ r ≤ α * (α ^ m * r₀) := by
  classical
  have hex : ∃ k : ℕ, r < α ^ (k + 1) * r₀ := by
    have hα_sub : 0 < α - 1 := sub_pos.mpr hα
    obtain ⟨k, hk⟩ := exists_nat_gt ((r / r₀) / (α - 1))
    refine ⟨k, ?_⟩
    have h1 : r / r₀ < (k : ℝ) * (α - 1) := (div_lt_iff₀ hα_sub).mp hk
    have h2 : (k : ℝ) * (α - 1) < 1 + ((k + 1 : ℕ) : ℝ) * (α - 1) := by
      push_cast
      linarith
    have h3 : 1 + ((k + 1 : ℕ) : ℝ) * (α - 1) ≤ α ^ (k + 1) :=
      one_add_mul_sub_le_pow hα.le (k + 1)
    exact (div_lt_iff₀ hr₀).mp (h1.trans (h2.trans_le h3))
  refine ⟨Nat.find hex, ?_, ?_⟩
  · generalize hm : Nat.find hex = m
    rcases m with _ | k
    · simpa using hr
    · have hmin : ¬ (r < α ^ (k + 1) * r₀) :=
        Nat.find_min hex (hm ▸ Nat.lt_succ_self k)
      exact not_lt.mp hmin
  · calc
      r ≤ α ^ (Nat.find hex + 1) * r₀ := (Nat.find_spec hex).le
      _ = α * (α ^ Nat.find hex * r₀) := by rw [pow_succ']; ring

private lemma exists_grid_shell_of_exists_projNoiseComplexity_gt {X : Type*} {n : ℕ}
    (hn : 0 < n) (x : Fin n → X) (F : Set (X → ℝ)) (u : Fin n → ℝ) (fproj : X → ℝ)
    (hfproj : fproj ∈ F) {s α c₀ C : ℝ} (hs : 0 < s) (hα : 1 < α) (hc₀ : 0 < c₀)
    (hC : 2 * α * c₀ ≤ C)
    (hviol : ∃ r ≥ s ^ 2 / Real.sqrt (n : ℝ),
      (∫ ε, projRademacherComplexity x F u fproj ε (α * r) ∂(rademacherMeasure n)) +
        (C * vecInfNorm u / s) * r ^ 2 <
        projNoiseComplexity x F u fproj r) :
    ∃ m : ℕ,
      let rm := α ^ m * (s ^ 2 / Real.sqrt (n : ℝ))
      (∫ ε, projRademacherComplexity x F u fproj ε (α * rm) ∂(rademacherMeasure n)) +
        (2 * α * c₀ * vecInfNorm u / s) * rm ^ 2 <
        projNoiseComplexity x F u fproj (α * rm) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hC_pos : 0 < C := (by positivity : 0 < 2 * α * c₀).trans_le hC
  let r₀ : ℝ := s ^ 2 / Real.sqrt (n : ℝ)
  have hr₀_pos : 0 < r₀ := div_pos (sq_pos_of_pos hs) hsqrt_pos
  rcases hviol with ⟨r, hr, hlt⟩
  obtain ⟨m, hrm_le, hr_le⟩ := exists_geom_grid_interval hα hr₀_pos hr
  refine ⟨m, ?_⟩
  let rm : ℝ := α ^ m * r₀
  change (∫ ε, projRademacherComplexity x F u fproj ε (α * rm) ∂(rademacherMeasure n)) +
      (2 * α * c₀ * vecInfNorm u / s) * rm ^ 2 <
      projNoiseComplexity x F u fproj (α * rm)
  have hrm_pos : 0 < rm := mul_pos (pow_pos hα_pos m) hr₀_pos
  have hr_nonneg : 0 ≤ r := hr₀_pos.le.trans hr
  have hZ_mono :
      projNoiseComplexity x F u fproj r ≤ projNoiseComplexity x F u fproj (α * rm) :=
    projNoiseComplexity_mono hfproj hr_nonneg hr_le
  have hE_mono :
      (∫ ε, projRademacherComplexity x F u fproj ε (α * rm) ∂(rademacherMeasure n)) ≤
        ∫ ε, projRademacherComplexity x F u fproj ε (α * r) ∂(rademacherMeasure n) :=
    integral_projRademacherComplexity_mono hfproj (mul_pos hα_pos hrm_pos).le
      (mul_le_mul_of_nonneg_left hrm_le hα_pos.le)
  have hdev_mono :
      (2 * α * c₀ * vecInfNorm u / s) * rm ^ 2 ≤ (C * vecInfNorm u / s) * r ^ 2 := by
    have h1 : 2 * α * c₀ * vecInfNorm u / s ≤ C * vecInfNorm u / s :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC (vecInfNorm_nonneg u)) hs.le
    have h2 : rm ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hrm_pos.le hrm_le 2
    exact mul_le_mul h1 h2 (sq_nonneg _)
      (div_nonneg (mul_nonneg hC_pos.le (vecInfNorm_nonneg u)) hs.le)
  linarith

private lemma measureReal_projNoiseComplexity_grid_shell_gt_le {X : Type*} {n : ℕ}
    (hn : 0 < n) (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (fproj : X → ℝ)
    (hfproj : fproj ∈ F) {s α c₀ : ℝ} (hs : 0 < s) (hα : 1 < α) (hc₀ : 0 < c₀) (m : ℕ) :
    let r₀ := s ^ 2 / Real.sqrt (n : ℝ)
    let rm := α ^ m * r₀
    (rademacherMeasure n).real
      {εw : RademacherVec n |
        (∫ ε, projRademacherComplexity x F (signedNoise wMag εw) fproj ε (α * rm)
            ∂(rademacherMeasure n)) +
          (2 * α * c₀ * vecInfNorm wMag / s) * rm ^ 2 <
          projNoiseComplexity x F (signedNoise wMag εw) fproj (α * rm)} ≤
      Real.exp (-(c₀ ^ 2 * s ^ 2)) *
        (Real.exp (-(2 * c₀ ^ 2 * s ^ 2 * (α - 1)))) ^ m := by
  intro r₀ rm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hr₀_pos : 0 < r₀ := div_pos (sq_pos_of_pos hs) hsqrt_pos
  have hrm_pos : 0 < rm := mul_pos (pow_pos hα_pos m) hr₀_pos
  have hR_nonneg : 0 ≤ α * rm := (mul_pos hα_pos hrm_pos).le
  let V := projBallVecSet x F wMag fproj (α * rm)
  let L : ℝ := vecInfNorm wMag * (α * rm) / Real.sqrt (n : ℝ)
  let tm : ℝ := c₀ * α ^ m * s
  have hL_nonneg : 0 ≤ L :=
    div_nonneg (mul_nonneg (vecInfNorm_nonneg wMag) hR_nonneg) hsqrt_pos.le
  have htm_nonneg : 0 ≤ tm :=
    mul_nonneg (mul_nonneg hc₀.le (pow_nonneg hα_pos.le m)) hs.le
  have htm_eq : tm = c₀ * rm * Real.sqrt (n : ℝ) / s := by
    dsimp [tm, rm, r₀]
    field_simp [hs.ne', hsqrt_pos.ne']
  have h2Ltm : 2 * L * tm = (2 * α * c₀ * vecInfNorm wMag / s) * rm ^ 2 := by
    rw [htm_eq]
    dsimp [L]
    field_simp [hs.ne', hsqrt_pos.ne']
  have hset :
      {εw : RademacherVec n |
        (∫ ε, projRademacherComplexity x F (signedNoise wMag εw) fproj ε (α * rm)
            ∂(rademacherMeasure n)) +
          (2 * α * c₀ * vecInfNorm wMag / s) * rm ^ 2 <
          projNoiseComplexity x F (signedNoise wMag εw) fproj (α * rm)} =
      {εw : RademacherVec n |
        (∫ ε', rademacherSup V ε' ∂(rademacherMeasure n)) + 2 * L * tm <
          rademacherSup V εw} := by
    ext εw
    simp only [Set.mem_ofPred_eq, projNoiseComplexity_signedNoise_eq_rademacherSup,
      integral_projRademacherComplexity_signedNoise_eq, h2Ltm, V]
  rw [hset]
  refine (measureReal_rademacherSup_sub_mean_gt_le
    (projBallVecSet_nonempty wMag hfproj hR_nonneg) hL_nonneg
    (projBallVecSet_sum_sq_le wMag fproj (α * rm)) htm_nonneg).trans ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hα2 : 1 ≤ α ^ 2 := by nlinarith
  have hpow := one_add_mul_sub_le_pow hα2 m
  have hα2_sub : 2 * (α - 1) ≤ α ^ 2 - 1 := by nlinarith
  have hpow' : 1 + (m : ℝ) * (2 * (α - 1)) ≤ (α ^ m) ^ 2 := by
    have h1 : (m : ℝ) * (2 * (α - 1)) ≤ (m : ℝ) * (α ^ 2 - 1) :=
      mul_le_mul_of_nonneg_left hα2_sub (Nat.cast_nonneg m)
    have h2 : (α ^ 2) ^ m = (α ^ m) ^ 2 := by ring
    linarith
  have htm_sq : tm ^ 2 = c₀ ^ 2 * s ^ 2 * (α ^ m) ^ 2 := by
    dsimp [tm]
    ring
  have hmul := mul_le_mul_of_nonneg_left hpow' (mul_nonneg (sq_nonneg c₀) (sq_nonneg s))
  linarith

private lemma measureReal_exists_grid_shell_gt_le {X : Type*} {n : ℕ}
    (hn : 0 < n) (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (fproj : X → ℝ)
    (hfproj : fproj ∈ F) {s α c₀ : ℝ} (hs : 0 < s) (hα : 1 < α) (hc₀ : 0 < c₀) :
    let r₀ := s ^ 2 / Real.sqrt (n : ℝ)
    (rademacherMeasure n).real
      {εw : RademacherVec n |
        ∃ m : ℕ,
          let rm := α ^ m * r₀
          (∫ ε, projRademacherComplexity x F (signedNoise wMag εw) fproj ε (α * rm)
              ∂(rademacherMeasure n)) +
            (2 * α * c₀ * vecInfNorm wMag / s) * rm ^ 2 <
            projNoiseComplexity x F (signedNoise wMag εw) fproj (α * rm)} ≤
      Real.exp (-(c₀ ^ 2 * s ^ 2)) /
        (1 - Real.exp (-(2 * c₀ ^ 2 * s ^ 2 * (α - 1)))) := by
  intro r₀
  have hq1 : Real.exp (-(2 * c₀ ^ 2 * s ^ 2 * (α - 1))) < 1 := by
    rw [Real.exp_lt_one_iff, neg_lt_zero]
    have hα_sub : 0 < α - 1 := sub_pos.mpr hα
    positivity
  exact measureReal_exists_nat_le_of_geom _ (Real.exp_nonneg _) (Real.exp_nonneg _) hq1
    (fun m ↦ measureReal_projNoiseComplexity_grid_shell_gt_le hn x F wMag fproj
      hfproj hs hα hc₀ m)

private lemma measureReal_exists_projNoiseComplexity_gt_peeling_le {X : Type*} {n : ℕ}
    (hn : 0 < n) (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (fproj : X → ℝ)
    (hfproj : fproj ∈ F) {s α c₀ C : ℝ} (hs : 0 < s) (hα : 1 < α) (hc₀ : 0 < c₀)
    (hC : 2 * α * c₀ ≤ C) :
    let r₀ := s ^ 2 / Real.sqrt (n : ℝ)
    (rademacherMeasure n).real
      {εw : RademacherVec n |
        ∃ r ≥ r₀,
          (∫ ε, projRademacherComplexity x F (signedNoise wMag εw) fproj ε (α * r)
              ∂(rademacherMeasure n)) +
            (C * vecInfNorm wMag / s) * r ^ 2 <
            projNoiseComplexity x F (signedNoise wMag εw) fproj r} ≤
      Real.exp (-(c₀ ^ 2 * s ^ 2)) /
        (1 - Real.exp (-(2 * c₀ ^ 2 * s ^ 2 * (α - 1)))) := by
  intro r₀
  have hsub :
      {εw : RademacherVec n |
        ∃ r ≥ r₀,
          (∫ ε, projRademacherComplexity x F (signedNoise wMag εw) fproj ε (α * r)
              ∂(rademacherMeasure n)) +
            (C * vecInfNorm wMag / s) * r ^ 2 <
            projNoiseComplexity x F (signedNoise wMag εw) fproj r} ⊆
      {εw : RademacherVec n |
        ∃ m : ℕ,
          let rm := α ^ m * r₀
          (∫ ε, projRademacherComplexity x F (signedNoise wMag εw) fproj ε (α * rm)
              ∂(rademacherMeasure n)) +
            (2 * α * c₀ * vecInfNorm wMag / s) * rm ^ 2 <
            projNoiseComplexity x F (signedNoise wMag εw) fproj (α * rm)} := by
    rintro εw ⟨r, hr, hlt⟩
    rw [← vecInfNorm_signedNoise wMag εw] at hlt
    obtain ⟨m, hm⟩ := exists_grid_shell_of_exists_projNoiseComplexity_gt hn x F
      (signedNoise wMag εw) fproj hfproj hs hα hc₀ hC ⟨r, hr, hlt⟩
    dsimp only at hm
    rw [vecInfNorm_signedNoise] at hm
    exact ⟨m, hm⟩
  exact (measureReal_mono hsub).trans
    (measureReal_exists_grid_shell_gt_le hn x F wMag fproj hfproj hs hα hc₀)

private lemma one_add_half_sq_le_exp {x : ℝ} (hx : 0 ≤ x) :
    (1 + x / 2) ^ 2 ≤ Real.exp x := by
  have h1 : 1 + x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
  calc
    (1 + x / 2) ^ 2 = (1 + x / 2) * (1 + x / 2) := sq _
    _ ≤ Real.exp (x / 2) * Real.exp (x / 2) :=
        mul_le_mul h1 h1 (by positivity) (Real.exp_nonneg _)
    _ = Real.exp x := by rw [← Real.exp_add, add_halves]

private lemma exp_neg_le_inv_of_one_add_half_sq_ge {x b : ℝ} (hx : 0 ≤ x) (hb : 0 < b)
    (h : b ≤ (1 + x / 2) ^ 2) :
    Real.exp (-x) ≤ 1 / b := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le hb (h.trans (one_add_half_sq_le_exp hx))

private lemma peeling_geom_ratio_three_halves_le {s : ℝ} (hs : 3 ≤ s) :
    Real.exp (-((3 / 2 : ℝ) ^ 2 * s ^ 2)) /
      (1 - Real.exp (-(2 * (3 / 2 : ℝ) ^ 2 * s ^ 2 * (1 + 1 / s - 1)))) ≤
      Real.exp (-(s ^ 2)) := by
  have hs_pos : 0 < s := by linarith
  have hexp1 : Real.exp (-((3 / 2 : ℝ) ^ 2 * s ^ 2)) ≤ (1 / 2) * Real.exp (-(s ^ 2)) := by
    have hsplit : -((3 / 2 : ℝ) ^ 2 * s ^ 2) = -((5 / 4 : ℝ) * s ^ 2) + -(s ^ 2) := by ring
    rw [hsplit, Real.exp_add]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
    have hx : 0 ≤ (5 / 4 : ℝ) * s ^ 2 := by positivity
    exact exp_neg_le_inv_of_one_add_half_sq_ge hx (by norm_num) (by nlinarith)
  have hexp2 : Real.exp (-(2 * (3 / 2 : ℝ) ^ 2 * s ^ 2 * (1 + 1 / s - 1))) ≤ 1 / 2 := by
    have hsimp : 2 * (3 / 2 : ℝ) ^ 2 * s ^ 2 * (1 + 1 / s - 1) = (9 / 2 : ℝ) * s := by
      field_simp [hs_pos.ne']; ring
    rw [hsimp]
    exact exp_neg_le_inv_of_one_add_half_sq_ge (by positivity) (by norm_num) (by nlinarith)
  have hdenom : 1 / 2 ≤ 1 - Real.exp (-(2 * (3 / 2 : ℝ) ^ 2 * s ^ 2 * (1 + 1 / s - 1))) := by
    linarith
  calc
    Real.exp (-((3 / 2 : ℝ) ^ 2 * s ^ 2)) /
        (1 - Real.exp (-(2 * (3 / 2 : ℝ) ^ 2 * s ^ 2 * (1 + 1 / s - 1))))
        ≤ ((1 / 2) * Real.exp (-(s ^ 2))) / (1 / 2) :=
          div_le_div₀ (by positivity) hexp1 (by norm_num) hdenom
    _ = Real.exp (-(s ^ 2)) := by ring

/-- Uniform random-radius concentration for projected noise complexity under Rademacher signs: for
any $n > 0$, $f^\dagger \in \mathcal{F}$, and $s \ge 3$, with probability at least $1 - e^{-s^2}$
under `rademacherMeasure n`,
$Z_n(r) \le \mathbb{E}_\varepsilon[Z_n^\varepsilon((1 + 1/s) r)] + \frac{4 \|w\|_\infty}{s} r^2$
holds uniformly for all radii $r \ge \frac{s^2}{\sqrt{n}}$. -/
theorem measureReal_forall_projNoiseComplexity_le_ge {X : Type*} {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (fproj : X → ℝ)
    (hfproj : fproj ∈ F) {s : ℝ} (hs : 3 ≤ s) :
    1 - Real.exp (-(s ^ 2)) ≤
      (rademacherMeasure n).real
        {εw : RademacherVec n |
          ∀ r ≥ s ^ 2 / Real.sqrt (n : ℝ),
            projNoiseComplexity x F (signedNoise wMag εw) fproj r ≤
              (∫ ε, projRademacherComplexity x F (signedNoise wMag εw) fproj ε
                  ((1 + 1 / s) * r) ∂(rademacherMeasure n)) +
                (4 * vecInfNorm wMag / s) * r ^ 2} := by
  refine (measureReal_compl_le_iff (μ := rademacherMeasure n) (measurableSet_rademacher _)).mp ?_
  have hcompl :
      {εw : RademacherVec n |
        ∀ r ≥ s ^ 2 / Real.sqrt (n : ℝ),
          projNoiseComplexity x F (signedNoise wMag εw) fproj r ≤
            (∫ ε, projRademacherComplexity x F (signedNoise wMag εw) fproj ε
                ((1 + 1 / s) * r) ∂(rademacherMeasure n)) +
              (4 * vecInfNorm wMag / s) * r ^ 2}ᶜ =
      {εw : RademacherVec n |
        ∃ r ≥ s ^ 2 / Real.sqrt (n : ℝ),
          (∫ ε, projRademacherComplexity x F (signedNoise wMag εw) fproj ε
              ((1 + 1 / s) * r) ∂(rademacherMeasure n)) +
            (4 * vecInfNorm wMag / s) * r ^ 2 <
            projNoiseComplexity x F (signedNoise wMag εw) fproj r} := by
    ext εw
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le]
    constructor <;> rintro ⟨r, hr, h⟩ <;> exact ⟨r, hr, h⟩
  rw [hcompl]
  have hs_pos : 0 < s := by linarith
  have hα : 1 < 1 + 1 / s := by
    have : 0 < 1 / s := one_div_pos.mpr hs_pos
    linarith
  have hC : 2 * (1 + 1 / s) * (3 / 2 : ℝ) ≤ 4 := by
    have h1 : 1 / s ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hs
    linarith
  exact (measureReal_exists_projNoiseComplexity_gt_peeling_le hn x F wMag fproj hfproj
    hs_pos hα (by norm_num : (0 : ℝ) < 3 / 2) hC).trans (peeling_geom_ratio_three_halves_le hs)

/-- Joint-measure lift of the uniform random-radius projected noise complexity bound to
`jointRademacherMeasure n`. -/
theorem measureReal_joint_forall_projNoiseComplexity_le_ge {X : Type*} {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (fproj : X → ℝ)
    (hfproj : fproj ∈ F) {s : ℝ} (hs : 3 ≤ s) :
    1 - Real.exp (-(s ^ 2)) ≤
      (jointRademacherMeasure n).real
        {ω : RademacherVec n × RademacherVec n |
          ∀ r ≥ s ^ 2 / Real.sqrt (n : ℝ),
            projNoiseComplexity x F (signedNoise wMag ω.1) fproj r ≤
              (∫ ε, projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε
                  ((1 + 1 / s) * r) ∂(rademacherMeasure n)) +
                (4 * vecInfNorm wMag / s) * r ^ 2} := by
  let S : Set (RademacherVec n) :=
    {εw : RademacherVec n | ∀ r ≥ s ^ 2 / Real.sqrt (n : ℝ),
      projNoiseComplexity x F (signedNoise wMag εw) fproj r ≤
        (∫ ε, projRademacherComplexity x F (signedNoise wMag εw) fproj ε
            ((1 + 1 / s) * r) ∂(rademacherMeasure n)) + (4 * vecInfNorm wMag / s) * r ^ 2}
  change 1 - Real.exp (-(s ^ 2)) ≤ (jointRademacherMeasure n).real {ω | ω.1 ∈ S}
  rw [measureReal_jointRademacherMeasure_fst]
  exact measureReal_forall_projNoiseComplexity_le_ge hn x F wMag fproj hfproj hs

private lemma continuous_integral_projRademacherComplexity {X : Type*} {n : ℕ}
    (x : Fin n → X) (F : Set (X → ℝ)) {fproj : X → ℝ} (hfproj : fproj ∈ F)
    {r : ℝ} (hr : 0 ≤ r) :
    Continuous (fun u : Fin n → ℝ ↦
      ∫ ε, projRademacherComplexity x F u fproj ε r ∂(rademacherMeasure n)) := by
  have heq : (fun u : Fin n → ℝ ↦
      ∫ ε, projRademacherComplexity x F u fproj ε r ∂(rademacherMeasure n)) =
    fun u : Fin n → ℝ ↦
      ∑ ε : RademacherVec n,
        (rademacherMeasure n).real {ε} * projRademacherComplexity x F u fproj ε r := by
    ext u
    simp_rw [← smul_eq_mul]
    exact integral_fintype Integrable.of_finite
  rw [heq]
  have hcont_term : ∀ ε : RademacherVec n,
      Continuous (fun u : Fin n → ℝ ↦
        (rademacherMeasure n).real {ε} * projRademacherComplexity x F u fproj ε r) :=
    fun ε ↦ continuous_const.mul (continuous_projRademacherComplexity x F hfproj ε hr)
  fun_prop

/-- Uniform random-radius concentration for projected noise complexity under general independent
symmetric observation noise: if $w : \Omega \to \mathbb{R}^n$ satisfies `IsIndepSymmetricNoise μ w`
on a probability space, $n > 0$, $f^\dagger \in \mathcal{F}$, and $s \ge 3$, then with probability
at least $1 - e^{-s^2}$ under $\mu$,
$Z_n(r) \le \mathbb{E}_\varepsilon[Z_n^\varepsilon((1 + 1/s) r)] + \frac{4 \|w\|_\infty}{s} r^2$
holds uniformly for all radii $r \ge \frac{s^2}{\sqrt{n}}$. -/
theorem measureReal_forall_projNoiseComplexity_le_ge_of_isIndepSymmetricNoise
    {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) (F : Set (X → ℝ))
    {w : Ω → Fin n → ℝ} (hw : IsIndepSymmetricNoise μ w)
    (fproj : X → ℝ) (hfproj : fproj ∈ F) {s : ℝ} (hs : 3 ≤ s) :
    1 - Real.exp (-(s ^ 2)) ≤
      μ.real
        {ω : Ω |
          ∀ r ≥ s ^ 2 / Real.sqrt (n : ℝ),
            projNoiseComplexity x F (w ω) fproj r ≤
              (∫ ε, projRademacherComplexity x F (w ω) fproj ε
                  ((1 + 1 / s) * r) ∂(rademacherMeasure n)) +
                (4 * vecInfNorm (w ω) / s) * r ^ 2} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hs_pos : 0 < s := by linarith
  let r₀ : ℝ := s ^ 2 / Real.sqrt (n : ℝ)
  let α : ℝ := 1 + 1 / s
  have hα : 1 < α := by
    dsimp [α]
    have : 0 < 1 / s := one_div_pos.mpr hs_pos
    linarith
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hr₀_pos : 0 < r₀ := div_pos (sq_pos_of_pos hs_pos) hsqrt_pos
  let rm : ℕ → ℝ := fun m ↦ α ^ m * r₀
  let shell : ℕ → Set (Fin n → ℝ) := fun m ↦
    {u : Fin n → ℝ |
      (∫ ε, projRademacherComplexity x F u fproj ε (α * rm m) ∂(rademacherMeasure n)) +
        (2 * α * (3 / 2 : ℝ) * vecInfNorm u / s) * (rm m) ^ 2 <
        projNoiseComplexity x F u fproj (α * rm m)}
  have hshell_meas : ∀ m : ℕ, MeasurableSet (shell m) := fun m ↦ by
    have hrm_pos : 0 < rm m := mul_pos (pow_pos hα_pos m) hr₀_pos
    have hR_nonneg : 0 ≤ α * rm m := (mul_pos hα_pos hrm_pos).le
    have hcont_lhs : Continuous (fun u : Fin n → ℝ ↦
        (∫ ε, projRademacherComplexity x F u fproj ε (α * rm m) ∂(rademacherMeasure n)) +
          (2 * α * (3 / 2 : ℝ) * vecInfNorm u / s) * (rm m) ^ 2) :=
      (continuous_integral_projRademacherComplexity x F hfproj hR_nonneg).add
        (((continuous_const.mul continuous_vecInfNorm).div_const s).mul continuous_const)
    have hcont_rhs : Continuous (fun u : Fin n → ℝ ↦
        projNoiseComplexity x F u fproj (α * rm m)) :=
      continuous_projNoiseComplexity x F hfproj hR_nonneg
    exact (isOpen_lt hcont_lhs hcont_rhs).measurableSet
  let B : Set (Fin n → ℝ) := ⋃ m : ℕ, shell m
  have hB_meas : MeasurableSet B := MeasurableSet.iUnion hshell_meas
  have hC : 2 * α * (3 / 2 : ℝ) ≤ 4 := by
    dsimp [α]
    have h1 : 1 / s ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hs
    linarith
  have hcompl_sub :
      {ω : Ω |
        ∀ r ≥ r₀,
          projNoiseComplexity x F (w ω) fproj r ≤
            (∫ ε, projRademacherComplexity x F (w ω) fproj ε (α * r)
                ∂(rademacherMeasure n)) +
              (4 * vecInfNorm (w ω) / s) * r ^ 2}ᶜ ⊆
      {ω : Ω | w ω ∈ B} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
    rcases hω with ⟨r, hr, hlt⟩
    obtain ⟨m, hm⟩ := exists_grid_shell_of_exists_projNoiseComplexity_gt hn x F (w ω) fproj
      hfproj hs_pos hα (by norm_num : (0 : ℝ) < 3 / 2) hC ⟨r, hr, hlt⟩
    exact Set.mem_iUnion.mpr ⟨m, hm⟩
  have hB_prob : μ.real {ω : Ω | w ω ∈ B} ≤ Real.exp (-(s ^ 2)) := by
    refine measureReal_le_of_isIndepSymmetricNoise hw hB_meas fun wMag ↦ ?_
    have hset :
        {εw : RademacherVec n |
          (fun i ↦ ProbabilityTheory.rademacherSign (εw i) * wMag i) ∈ B} =
        {εw : RademacherVec n |
          ∃ m : ℕ,
            (∫ ε, projRademacherComplexity x F (signedNoise wMag εw) fproj ε (α * rm m)
                ∂(rademacherMeasure n)) +
              (2 * α * (3 / 2 : ℝ) * vecInfNorm wMag / s) * (rm m) ^ 2 <
              projNoiseComplexity x F (signedNoise wMag εw) fproj (α * rm m)} := by
      ext εw
      change signedNoise wMag εw ∈ B ↔ _
      simp only [B, Set.mem_iUnion, shell, Set.mem_ofPred_eq, vecInfNorm_signedNoise]
    rw [hset]
    exact (measureReal_exists_grid_shell_gt_le hn x F wMag fproj hfproj hs_pos hα
      (by norm_num : (0 : ℝ) < 3 / 2)).trans (peeling_geom_ratio_three_halves_le hs)
  exact one_sub_le_measureReal_of_compl_subset hcompl_sub hB_prob

/-! ### 3. High-probability estimation error bounds via wild complexity and wild refitting -/

private lemma sqrt_two_le_seventeen_twelfths : Real.sqrt 2 ≤ 17 / 12 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 12)]
  exact Real.sqrt_le_sqrt (by norm_num)

private lemma exp_neg_twentyseven_twentyfifths_sq_le {t : ℝ} (ht : 3 ≤ t) :
    Real.exp (-((27 / 25 : ℝ) ^ 2 * t ^ 2)) ≤ (1 / 3) * Real.exp (-(t ^ 2)) := by
  have hsplit : -((27 / 25 : ℝ) ^ 2 * t ^ 2) = -((104 / 625 : ℝ) * t ^ 2) + -(t ^ 2) := by ring
  rw [hsplit, Real.exp_add]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
  have ht2 : (9 : ℝ) ≤ t ^ 2 := by nlinarith
  exact exp_neg_le_inv_of_one_add_half_sq_ge (by positivity) (by norm_num) (by nlinarith)

/-- Peeling tail step in Theorem 2 on `jointRademacherMeasure n`: with failure probability at most
$\frac{5}{9} e^{-t^2}$ for $t \ge 3$, $Z_n(\widehat{r}_n)$ is bounded above on $\{\widehat{r}_n \ge
r_0\}$ by $\mathbb{E}_\varepsilon[Z_n^\varepsilon(\alpha \widehat{r}_n)] + \frac{57 \|w\|_\infty}{25
t} \widehat{r}_n^2$. -/
theorem measureReal_peeling_step_thm2_le {X : Type*} {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (fproj : X → ℝ)
    (fhat : RademacherVec n → (X → ℝ)) (hfproj : fproj ∈ F) {t : ℝ} (ht : 3 ≤ t) :
    let rhat := fun εw ↦ empNorm x (fhat εw - fproj)
    let r₀ := t ^ 2 / Real.sqrt (n : ℝ)
    let α := 1 + 1 / (6 * t)
    (jointRademacherMeasure n).real
      {ω : RademacherVec n × RademacherVec n | r₀ ≤ rhat ω.1 ∧
        (∫ ε, projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε (α * rhat ω.1)
            ∂(rademacherMeasure n)) +
          ((57 / 25 : ℝ) * vecInfNorm wMag / t) * (rhat ω.1) ^ 2 <
          projNoiseComplexity x F (signedNoise wMag ω.1) fproj (rhat ω.1)} ≤
      (5 / 9 : ℝ) * Real.exp (-(t ^ 2)) := by
  intro rhat r₀ α
  let S : Set (RademacherVec n) :=
    {εw : RademacherVec n | r₀ ≤ rhat εw ∧
      (∫ ε, projRademacherComplexity x F (signedNoise wMag εw) fproj ε (α * rhat εw)
          ∂(rademacherMeasure n)) +
        ((57 / 25 : ℝ) * vecInfNorm wMag / t) * (rhat εw) ^ 2 <
        projNoiseComplexity x F (signedNoise wMag εw) fproj (rhat εw)}
  change (jointRademacherMeasure n).real {ω | ω.1 ∈ S} ≤ (5 / 9 : ℝ) * Real.exp (-(t ^ 2))
  rw [measureReal_jointRademacherMeasure_fst]
  have ht_pos : 0 < t := by linarith
  have hα : 1 < α := by
    dsimp [α]; have : 0 < 1 / (6 * t) := one_div_pos.mpr (by positivity); linarith
  have hC : 2 * α * (27 / 25 : ℝ) ≤ 57 / 25 := by
    dsimp [α]
    have h1 : 1 / (6 * t) ≤ 1 / 18 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hsub : S ⊆
      {εw : RademacherVec n | ∃ r ≥ r₀,
        (∫ ε, projRademacherComplexity x F (signedNoise wMag εw) fproj ε (α * r)
            ∂(rademacherMeasure n)) + ((57 / 25 : ℝ) * vecInfNorm wMag / t) * r ^ 2 <
          projNoiseComplexity x F (signedNoise wMag εw) fproj r} :=
    fun εw ⟨hr₀, hlt⟩ ↦ ⟨rhat εw, hr₀, hlt⟩
  refine ((measureReal_mono hsub).trans
    (measureReal_exists_projNoiseComplexity_gt_peeling_le hn x F wMag fproj hfproj
      ht_pos hα (by norm_num : (0 : ℝ) < 27 / 25) hC)).trans ?_
  have hexp1 : Real.exp (-((27 / 25 : ℝ) ^ 2 * t ^ 2)) ≤ (1 / 3) * Real.exp (-(t ^ 2)) :=
    exp_neg_twentyseven_twentyfifths_sq_le ht
  have hexp2 : Real.exp (-(2 * (27 / 25 : ℝ) ^ 2 * t ^ 2 * (α - 1))) ≤ 2 / 5 := by
    have hsimp : 2 * (27 / 25 : ℝ) ^ 2 * t ^ 2 * (α - 1) = (243 / 625 : ℝ) * t := by
      dsimp [α]; field_simp [ht_pos.ne']; ring
    rw [hsimp]
    have hle := exp_neg_le_inv_of_one_add_half_sq_ge (x := (243 / 625 : ℝ) * t) (b := 5 / 2)
      (by positivity) (by norm_num) (by nlinarith)
    linarith
  have hdenom : 3 / 5 ≤ 1 - Real.exp (-(2 * (27 / 25 : ℝ) ^ 2 * t ^ 2 * (α - 1))) := by linarith
  calc
    Real.exp (-((27 / 25 : ℝ) ^ 2 * t ^ 2)) /
        (1 - Real.exp (-(2 * (27 / 25 : ℝ) ^ 2 * t ^ 2 * (α - 1))))
        ≤ ((1 / 3) * Real.exp (-(t ^ 2))) / (3 / 5) :=
          div_le_div₀ (by positivity) hexp1 (by norm_num) hdenom
    _ = (5 / 9 : ℝ) * Real.exp (-(t ^ 2)) := by ring

/-- Conditional Rademacher lower-tail step in Theorem 2 on `jointRademacherMeasure n` with failure
probability at most $e^{-t^2}$. -/
theorem measureReal_rademacher_conc_step_thm2_le {X : Type*} {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) (F : Set (X → ℝ)) (wMag : Fin n → ℝ) (fproj : X → ℝ)
    (fhat : RademacherVec n → (X → ℝ)) (hfproj : fproj ∈ F) {t : ℝ} (ht : 3 ≤ t) :
    let rhat := fun εw ↦ empNorm x (fhat εw - fproj)
    let r₀ := t ^ 2 / Real.sqrt (n : ℝ)
    let α := 1 + 1 / (6 * t)
    (jointRademacherMeasure n).real
      {ω : RademacherVec n × RademacherVec n | r₀ ≤ rhat ω.1 ∧
        projRademacherComplexity x F (signedNoise wMag ω.1) fproj ω.2 (α * rhat ω.1) +
          ((19 / 9 : ℝ) * vecInfNorm wMag / t) * (rhat ω.1) ^ 2 <
          ∫ ε', projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε' (α * rhat ω.1)
            ∂(rademacherMeasure n)} ≤
      Real.exp (-(t ^ 2)) := by
  intro rhat r₀ α
  refine measureReal_jointRademacherMeasure_le_of_forall_fst
    (P := fun εw ε ↦ r₀ ≤ rhat εw ∧
      projRademacherComplexity x F (signedNoise wMag εw) fproj ε (α * rhat εw) +
        ((19 / 9 : ℝ) * vecInfNorm wMag / t) * (rhat εw) ^ 2 <
        ∫ ε', projRademacherComplexity x F (signedNoise wMag εw) fproj ε' (α * rhat εw)
          ∂(rademacherMeasure n))
    fun εw ↦ ?_
  by_cases hr₀ : r₀ ≤ rhat εw
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have ht_pos : 0 < t := by linarith
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have hα_le : α ≤ 19 / 18 := by
      dsimp [α]
      have : 1 / (6 * t) ≤ 1 / 18 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hrhat_nonneg : 0 ≤ rhat εw := empNorm_nonneg x _
    have hR_nonneg : 0 ≤ α * rhat εw := mul_nonneg hα_pos.le hrhat_nonneg
    let V := projBallVecSet x F wMag fproj (α * rhat εw)
    let L : ℝ := vecInfNorm wMag * (α * rhat εw) / Real.sqrt (n : ℝ)
    have hL_nonneg : 0 ≤ L :=
      div_nonneg (mul_nonneg (vecInfNorm_nonneg wMag) hR_nonneg) hsqrt_pos.le
    have h2Lt : 2 * L * t ≤ ((19 / 9 : ℝ) * vecInfNorm wMag / t) * (rhat εw) ^ 2 := by
      have htsqrt : t / Real.sqrt (n : ℝ) ≤ rhat εw / t := by
        rw [div_le_div_iff₀ hsqrt_pos ht_pos]
        have hmul := (div_le_iff₀ hsqrt_pos).mp hr₀
        linarith
      calc
        2 * L * t = (2 * α * vecInfNorm wMag * rhat εw) * (t / Real.sqrt (n : ℝ)) := by
              dsimp [L]; ring
        _ ≤ (2 * α * vecInfNorm wMag * rhat εw) * (rhat εw / t) :=
              mul_le_mul_of_nonneg_left htsqrt
                (mul_nonneg (mul_nonneg (by positivity) (vecInfNorm_nonneg wMag)) hrhat_nonneg)
        _ = (2 * α * vecInfNorm wMag / t) * (rhat εw) ^ 2 := by ring
        _ ≤ ((19 / 9 : ℝ) * vecInfNorm wMag / t) * (rhat εw) ^ 2 := by
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              refine div_le_div_of_nonneg_right ?_ ht_pos.le
              exact mul_le_mul_of_nonneg_right (by linarith) (vecInfNorm_nonneg wMag)
    have hsub :
        {ε : RademacherVec n | r₀ ≤ rhat εw ∧
          projRademacherComplexity x F (signedNoise wMag εw) fproj ε (α * rhat εw) +
            ((19 / 9 : ℝ) * vecInfNorm wMag / t) * (rhat εw) ^ 2 <
            ∫ ε', projRademacherComplexity x F (signedNoise wMag εw) fproj ε' (α * rhat εw)
              ∂(rademacherMeasure n)} ⊆
        rademacherMul εw ⁻¹'
          {ε : RademacherVec n | rademacherSup V ε <
            (∫ ε', rademacherSup V ε' ∂(rademacherMeasure n)) - 2 * L * t} := by
      intro ε ⟨_, hlt⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      rw [projRademacherComplexity_signedNoise_eq_rademacherSup,
        integral_projRademacherComplexity_signedNoise_eq] at hlt
      dsimp only [V] at hlt ⊢; linarith
    calc
      (rademacherMeasure n).real
          {ε : RademacherVec n | r₀ ≤ rhat εw ∧
            projRademacherComplexity x F (signedNoise wMag εw) fproj ε (α * rhat εw) +
              ((19 / 9 : ℝ) * vecInfNorm wMag / t) * (rhat εw) ^ 2 <
              ∫ ε', projRademacherComplexity x F (signedNoise wMag εw) fproj ε' (α * rhat εw)
                ∂(rademacherMeasure n)}
          ≤ (rademacherMeasure n).real
              (rademacherMul εw ⁻¹'
                {ε : RademacherVec n | rademacherSup V ε <
                  (∫ ε', rademacherSup V ε' ∂(rademacherMeasure n)) - 2 * L * t}) :=
            measureReal_mono hsub
      _ = (rademacherMeasure n).real
            {ε : RademacherVec n | rademacherSup V ε <
              (∫ ε', rademacherSup V ε' ∂(rademacherMeasure n)) - 2 * L * t} :=
            measureReal_rademacherMul_preimage_left εw _
      _ ≤ Real.exp (-(t ^ 2)) :=
            measureReal_mean_sub_rademacherSup_gt_le
              (projBallVecSet_nonempty wMag hfproj hR_nonneg) hL_nonneg
              (projBallVecSet_sum_sq_le wMag fproj (α * rhat εw)) ht_pos.le
  · have hempty :
        {ε : RademacherVec n | r₀ ≤ rhat εw ∧
          projRademacherComplexity x F (signedNoise wMag εw) fproj ε (α * rhat εw) +
            ((19 / 9 : ℝ) * vecInfNorm wMag / t) * (rhat εw) ^ 2 <
            ∫ ε', projRademacherComplexity x F (signedNoise wMag εw) fproj ε' (α * rhat εw)
              ∂(rademacherMeasure n)} = ∅ := by ext ε; simp [hr₀]
    rw [hempty, measureReal_empty]
    exact Real.exp_nonneg _

/-- Conditional linear center-shift tail step in Theorem 2 on `jointRademacherMeasure n` with
failure probability at most $\frac{1}{3} e^{-t^2}$. -/
theorem measureReal_centerShift_linear_step_thm2_le {X : Type*} {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) (wMag : Fin n → ℝ) (fproj : X → ℝ)
    (fhat : RademacherVec n → (X → ℝ)) {t : ℝ} (ht : 3 ≤ t) :
    let rhat := fun εw ↦ empNorm x (fhat εw - fproj)
    let r₀ := t ^ 2 / Real.sqrt (n : ℝ)
    (jointRademacherMeasure n).real
      {ω : RademacherVec n × RademacherVec n | r₀ ≤ rhat ω.1 ∧
        ((153 / 100 : ℝ) * vecInfNorm wMag / t) * (rhat ω.1) ^ 2 <
          empInnerVec x
            (fun i ↦ ProbabilityTheory.rademacherSign (ω.2 i) * signedNoise wMag ω.1 i)
            (fhat ω.1 - fproj)} ≤
      (1 / 3 : ℝ) * Real.exp (-(t ^ 2)) := by
  intro rhat r₀
  refine measureReal_jointRademacherMeasure_le_of_forall_fst
    (P := fun εw ε ↦ r₀ ≤ rhat εw ∧
      ((153 / 100 : ℝ) * vecInfNorm wMag / t) * (rhat εw) ^ 2 <
        empInnerVec x
          (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * signedNoise wMag εw i)
          (fhat εw - fproj))
    fun εw ↦ ?_
  by_cases hr₀ : r₀ ≤ rhat εw
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have ht_pos : 0 < t := by linarith
    have hrhat_nonneg : 0 ≤ rhat εw := empNorm_nonneg x _
    let v : Fin n → ℝ := fun i ↦
      (n : ℝ)⁻¹ * signedNoise wMag εw i * (fhat εw (x i) - fproj (x i))
    let L : ℝ := vecInfNorm wMag * rhat εw / Real.sqrt (n : ℝ)
    let t₃ : ℝ := (27 / 25 : ℝ) * t
    have hL_nonneg : 0 ≤ L :=
      div_nonneg (mul_nonneg (vecInfNorm_nonneg wMag) hrhat_nonneg) hsqrt_pos.le
    have ht₃_nonneg : 0 ≤ t₃ := by dsimp [t₃]; positivity
    have hv_sq : ∑ i : Fin n, (v i) ^ 2 ≤ L ^ 2 := by
      have h1 := sum_sq_mul_le_of_empNorm_sub_le (signedNoise wMag εw)
        (le_rfl : empNorm x (fhat εw - fproj) ≤ rhat εw)
      rw [vecInfNorm_signedNoise] at h1
      refine h1.trans_eq ?_
      dsimp [L]; rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le]; ring
    have hlin_eq : ∀ ε : RademacherVec n,
        empInnerVec x
          (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * signedNoise wMag εw i)
          (fhat εw - fproj) =
        rademacherLinear v ε := fun ε ↦ by
      rw [rademacherLinear_def]
      change (n : ℝ)⁻¹ * ∑ i : Fin n,
          (ProbabilityTheory.rademacherSign (ε i) * signedNoise wMag εw i) *
            (fhat εw (x i) - fproj (x i)) =
        ∑ i : Fin n, ProbabilityTheory.rademacherSign (ε i) * v i
      dsimp [v]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hthresh :
        Real.sqrt 2 * L * t₃ ≤ ((153 / 100 : ℝ) * vecInfNorm wMag / t) * (rhat εw) ^ 2 := by
      have htsqrt : t / Real.sqrt (n : ℝ) ≤ rhat εw / t := by
        rw [div_le_div_iff₀ hsqrt_pos ht_pos]
        have hmul := (div_le_iff₀ hsqrt_pos).mp hr₀
        linarith
      calc
        Real.sqrt 2 * L * t₃
            = (Real.sqrt 2 * (27 / 25 : ℝ) * vecInfNorm wMag * rhat εw) *
                (t / Real.sqrt (n : ℝ)) := by dsimp [L, t₃]; ring
        _ ≤ ((17 / 12 : ℝ) * (27 / 25 : ℝ) * vecInfNorm wMag * rhat εw) *
              (rhat εw / t) := by
              refine mul_le_mul ?_ htsqrt (div_nonneg ht_pos.le hsqrt_pos.le)
                (mul_nonneg (mul_nonneg (by norm_num) (vecInfNorm_nonneg wMag)) hrhat_nonneg)
              refine mul_le_mul_of_nonneg_right ?_ hrhat_nonneg
              refine mul_le_mul_of_nonneg_right ?_ (vecInfNorm_nonneg wMag)
              linarith [sqrt_two_le_seventeen_twelfths]
        _ = ((153 / 100 : ℝ) * vecInfNorm wMag / t) * (rhat εw) ^ 2 := by ring
    have hsub :
        {ε : RademacherVec n | r₀ ≤ rhat εw ∧
          ((153 / 100 : ℝ) * vecInfNorm wMag / t) * (rhat εw) ^ 2 <
            empInnerVec x
              (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * signedNoise wMag εw i)
              (fhat εw - fproj)} ⊆
        {ε : RademacherVec n | Real.sqrt 2 * L * t₃ < rademacherLinear v ε} := by
      intro ε ⟨_, hlt⟩
      simp only [Set.mem_ofPred_eq]; rw [hlin_eq] at hlt; linarith
    refine ((measureReal_mono hsub).trans
      (measureReal_rademacherLinear_gt_sqrt_two_le hL_nonneg hv_sq ht₃_nonneg)).trans ?_
    have ht₃_sq : -(t₃ ^ 2) = -((27 / 25 : ℝ) ^ 2 * t ^ 2) := by dsimp [t₃]; ring
    rw [ht₃_sq]
    exact exp_neg_twentyseven_twentyfifths_sq_le ht
  · have hempty :
        {ε : RademacherVec n | r₀ ≤ rhat εw ∧
          ((153 / 100 : ℝ) * vecInfNorm wMag / t) * (rhat εw) ^ 2 <
            empInnerVec x
              (fun i ↦ ProbabilityTheory.rademacherSign (ε i) * signedNoise wMag εw i)
              (fhat εw - fproj)} = ∅ := by ext ε; simp [hr₀]
    rw [hempty, measureReal_empty]
    positivity

/-- High-probability estimation error bound via wild complexity: under firm non-expansiveness
around $f^*$ and Rademacher sign-symmetric noise, for any $n > 0$ and $t \ge 3$, with probability
at least $1 - 2 e^{-t^2}$ under `jointRademacherMeasure n`,
$\widehat{r}_n^2 \le \max\left\{W_n\left((2 + 1/t) \widehat{r}_n\right), \frac{t^4}{n}\right\} +
\frac{6 \|w\|_\infty}{t} \widehat{r}_n^2 +
A_n\left(\widetilde{f}; (2 + 1/t) \widehat{r}_n\right)$. -/
theorem measureReal_estError_sq_le_max_wildComplexity {X : Type*} {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) (F : Set (X → ℝ)) (M : (Fin n → ℝ) → (X → ℝ))
    (fstar fproj : X → ℝ) (fhat ftil : RademacherVec n → (X → ℝ)) (wMag : Fin n → ℝ)
    (hM : IsFirmlyNonExpansiveAround x M fstar)
    (hfproj_eq : fproj = M (fun i ↦ fstar (x i)))
    (hfhat_eq : ∀ εw, fhat εw = M (fun i ↦ fstar (x i) + signedNoise wMag εw i))
    (hfproj : fproj ∈ F) (hfhat : ∀ εw, fhat εw ∈ F)
    {t : ℝ} (ht : 3 ≤ t) :
    1 - 2 * Real.exp (-(t ^ 2)) ≤
      (jointRademacherMeasure n).real
        {ω : RademacherVec n × RademacherVec n |
          (empNorm x (fhat ω.1 - fproj)) ^ 2 ≤
            max (wildComplexity x F (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
                  (fhat ω.1) (ftil ω.1) ω.2 ((2 + 1 / t) * empNorm x (fhat ω.1 - fproj)))
                (t ^ 4 / (n : ℝ)) +
              (6 * vecInfNorm wMag / t) * (empNorm x (fhat ω.1 - fproj)) ^ 2 +
              pilotError x F fstar (fhat ω.1) (ftil ω.1) ω.2
                ((2 + 1 / t) * empNorm x (fhat ω.1 - fproj))} := by
  let rhat : RademacherVec n → ℝ := fun εw ↦ empNorm x (fhat εw - fproj)
  let r₀ : ℝ := t ^ 2 / Real.sqrt (n : ℝ)
  let α : ℝ := 1 + 1 / (6 * t)
  let Bad₁ : Set (RademacherVec n × RademacherVec n) :=
    {ω | r₀ ≤ rhat ω.1 ∧
      (∫ ε, projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε (α * rhat ω.1)
          ∂(rademacherMeasure n)) +
        ((57 / 25 : ℝ) * vecInfNorm wMag / t) * (rhat ω.1) ^ 2 <
        projNoiseComplexity x F (signedNoise wMag ω.1) fproj (rhat ω.1)}
  let Bad₂ : Set (RademacherVec n × RademacherVec n) :=
    {ω | r₀ ≤ rhat ω.1 ∧
      projRademacherComplexity x F (signedNoise wMag ω.1) fproj ω.2 (α * rhat ω.1) +
        ((19 / 9 : ℝ) * vecInfNorm wMag / t) * (rhat ω.1) ^ 2 <
        ∫ ε', projRademacherComplexity x F (signedNoise wMag ω.1) fproj ε' (α * rhat ω.1)
          ∂(rademacherMeasure n)}
  let Bad₃ : Set (RademacherVec n × RademacherVec n) :=
    {ω | r₀ ≤ rhat ω.1 ∧
      ((153 / 100 : ℝ) * vecInfNorm wMag / t) * (rhat ω.1) ^ 2 <
        empInnerVec x
          (fun i ↦ ProbabilityTheory.rademacherSign (ω.2 i) * signedNoise wMag ω.1 i)
          (fhat ω.1 - fproj)}
  refine (measureReal_compl_le_iff (μ := jointRademacherMeasure n)
    (measurableSet_jointRademacher _)).mp ?_
  have hsub :
      {ω : RademacherVec n × RademacherVec n |
        (empNorm x (fhat ω.1 - fproj)) ^ 2 ≤
          max (wildComplexity x F (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
                (fhat ω.1) (ftil ω.1) ω.2 ((2 + 1 / t) * empNorm x (fhat ω.1 - fproj)))
              (t ^ 4 / (n : ℝ)) +
            (6 * vecInfNorm wMag / t) * (empNorm x (fhat ω.1 - fproj)) ^ 2 +
            pilotError x F fstar (fhat ω.1) (ftil ω.1) ω.2
              ((2 + 1 / t) * empNorm x (fhat ω.1 - fproj))}ᶜ ⊆
      (Bad₁ ∪ Bad₂) ∪ Bad₃ := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨h1, h2⟩, h3⟩
    apply hω
    simp only [Set.mem_ofPred_eq]
    have ht_pos : 0 < t := by linarith
    have hrhat_nonneg : 0 ≤ rhat ω.1 := empNorm_nonneg x _
    have h2t_pos : 0 < 2 + 1 / t := by positivity
    have hR_nonneg : 0 ≤ (2 + 1 / t) * rhat ω.1 := mul_nonneg h2t_pos.le hrhat_nonneg
    have hpilot_nonneg :
        0 ≤ pilotError x F fstar (fhat ω.1) (ftil ω.1) ω.2 ((2 + 1 / t) * rhat ω.1) :=
      pilotError_nonneg (hfhat ω.1) hR_nonneg
    have hdev_nonneg : 0 ≤ (6 * vecInfNorm wMag / t) * (rhat ω.1) ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (vecInfNorm_nonneg wMag)) ht_pos.le)
        (sq_nonneg _)
    rcases lt_or_ge (rhat ω.1) r₀ with hsmall | hlarge
    · have hsq : (rhat ω.1) ^ 2 ≤ t ^ 4 / (n : ℝ) := by
        have hle : (rhat ω.1) ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hrhat_nonneg hsmall.le 2
        refine hle.trans_eq ?_
        dsimp [r₀]; rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
      have hmax : t ^ 4 / (n : ℝ) ≤
          max (wildComplexity x F (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
                (fhat ω.1) (ftil ω.1) ω.2 ((2 + 1 / t) * rhat ω.1))
              (t ^ 4 / (n : ℝ)) := le_max_right _ _
      change (rhat ω.1) ^ 2 ≤ _; linarith
    · simp only [Bad₁, Bad₂, Bad₃, Set.mem_ofPred_eq, not_and, not_lt] at h1 h2 h3
      have h1' := h1 hlarge; have h2' := h2 hlarge; have h3' := h3 hlarge
      have hbasic : (rhat ω.1) ^ 2 ≤
          projNoiseComplexity x F (signedNoise wMag ω.1) fproj (rhat ω.1) := by
        have h5 := estError_sq_le_projNoiseComplexity (F := F) (w := signedNoise wMag ω.1) hM
          (by rw [← hfhat_eq ω.1]; exact hfhat ω.1)
        simpa only [rhat, hfproj_eq, hfhat_eq ω.1] using h5
      have hα_pos : 0 < α := by dsimp [α]; positivity
      have hshift := projRademacherComplexity_le_idealWildComplexity_add
        (w := signedNoise wMag ω.1) (ε := ω.2) hfproj
        (mul_nonneg hα_pos.le hrhat_nonneg)
        (le_rfl : empNorm x (fhat ω.1 - fproj) ≤ rhat ω.1)
      have hrad_le : α * rhat ω.1 + rhat ω.1 ≤ (2 + 1 / t) * rhat ω.1 := by
        have hcoeff : α + 1 ≤ 2 + 1 / t := by
          dsimp [α]
          have : 1 / (6 * t) ≤ 1 / t := one_div_le_one_div_of_le ht_pos (by linarith)
          linarith
        calc
          α * rhat ω.1 + rhat ω.1 = (α + 1) * rhat ω.1 := by ring
          _ ≤ (2 + 1 / t) * rhat ω.1 := mul_le_mul_of_nonneg_right hcoeff hrhat_nonneg
      have hideal_mono :
          idealWildComplexity x F (signedNoise wMag ω.1) (fhat ω.1) ω.2
            (α * rhat ω.1 + rhat ω.1) ≤
          idealWildComplexity x F (signedNoise wMag ω.1) (fhat ω.1) ω.2
            ((2 + 1 / t) * rhat ω.1) :=
        idealWildComplexity_mono (hfhat ω.1)
          (add_nonneg (mul_nonneg hα_pos.le hrhat_nonneg) hrhat_nonneg) hrad_le
      have hlem4 := idealWildComplexity_le_wildComplexity_add_pilotError
        x F fstar (fhat ω.1) (ftil ω.1) (signedNoise wMag ω.1) ω.2 (hfhat ω.1) hR_nonneg
      have hcoeff_sum :
          ((57 / 25 : ℝ) * vecInfNorm wMag / t) * (rhat ω.1) ^ 2 +
            ((19 / 9 : ℝ) * vecInfNorm wMag / t) * (rhat ω.1) ^ 2 +
            ((153 / 100 : ℝ) * vecInfNorm wMag / t) * (rhat ω.1) ^ 2 ≤
          (6 * vecInfNorm wMag / t) * (rhat ω.1) ^ 2 := by
        have h1 : (57 / 25 : ℝ) + 19 / 9 + 153 / 100 ≤ 6 := by norm_num
        have h2 :
            ((57 / 25 : ℝ) * vecInfNorm wMag / t) * (rhat ω.1) ^ 2 +
              ((19 / 9 : ℝ) * vecInfNorm wMag / t) * (rhat ω.1) ^ 2 +
              ((153 / 100 : ℝ) * vecInfNorm wMag / t) * (rhat ω.1) ^ 2 =
            (((57 / 25 : ℝ) + 19 / 9 + 153 / 100) * vecInfNorm wMag / t) * (rhat ω.1) ^ 2 := by
          ring
        rw [h2]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        refine div_le_div_of_nonneg_right ?_ ht_pos.le
        exact mul_le_mul_of_nonneg_right h1 (vecInfNorm_nonneg wMag)
      have hmax :
          wildComplexity x F (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
            (fhat ω.1) (ftil ω.1) ω.2 ((2 + 1 / t) * rhat ω.1) ≤
          max (wildComplexity x F (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
                (fhat ω.1) (ftil ω.1) ω.2 ((2 + 1 / t) * rhat ω.1))
              (t ^ 4 / (n : ℝ)) := le_max_left _ _
      change (rhat ω.1) ^ 2 ≤ _; linarith
  have hB1 := measureReal_peeling_step_thm2_le hn x F wMag fproj fhat hfproj ht
  have hB2 := measureReal_rademacher_conc_step_thm2_le hn x F wMag fproj fhat hfproj ht
  have hB3 := measureReal_centerShift_linear_step_thm2_le hn x wMag fproj fhat ht
  calc
    (jointRademacherMeasure n).real
        {ω : RademacherVec n × RademacherVec n |
          (empNorm x (fhat ω.1 - fproj)) ^ 2 ≤
            max (wildComplexity x F (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
                  (fhat ω.1) (ftil ω.1) ω.2 ((2 + 1 / t) * empNorm x (fhat ω.1 - fproj)))
                (t ^ 4 / (n : ℝ)) +
              (6 * vecInfNorm wMag / t) * (empNorm x (fhat ω.1 - fproj)) ^ 2 +
              pilotError x F fstar (fhat ω.1) (ftil ω.1) ω.2
                ((2 + 1 / t) * empNorm x (fhat ω.1 - fproj))}ᶜ
        ≤ (jointRademacherMeasure n).real ((Bad₁ ∪ Bad₂) ∪ Bad₃) :=
          measureReal_mono hsub
    _ ≤ (jointRademacherMeasure n).real (Bad₁ ∪ Bad₂) +
          (jointRademacherMeasure n).real Bad₃ :=
          measureReal_union_le (Bad₁ ∪ Bad₂) Bad₃
    _ ≤ (jointRademacherMeasure n).real Bad₁ +
          (jointRademacherMeasure n).real Bad₂ +
          (jointRademacherMeasure n).real Bad₃ :=
          add_le_add (measureReal_union_le Bad₁ Bad₂) le_rfl
    _ ≤ (5 / 9 : ℝ) * Real.exp (-(t ^ 2)) + Real.exp (-(t ^ 2)) +
          (1 / 3 : ℝ) * Real.exp (-(t ^ 2)) :=
          add_le_add (add_le_add hB1 hB2) hB3
    _ ≤ 2 * Real.exp (-(t ^ 2)) := by
          have hexp_nonneg : 0 ≤ Real.exp (-(t ^ 2)) := Real.exp_nonneg _
          linarith

/-- Deterministic reduction from the wild-complexity estimation error bound to the wild-refit
radius bound over convex function classes: if $n > 0$, $\mathcal{F}$ is convex,
$\widehat{f} \in \mathcal{F}$, and $\widehat{f}^{\mathrm{wild}}$ is a constrained least-squares
wild refit at positive wild noise scale $\rho > 0$, then the wild-complexity bound implies the
wild-refit bound via zero-radius collapse when
$r_{\mathrm{wild}} = \|\widehat{f}^{\mathrm{wild}} - \widehat{f}\|_n = 0$ and non-increasing
secant slope of $u \mapsto W_n(u)$ when $r_{\mathrm{wild}} > 0$. -/
theorem estError_sq_le_max_wildRefit_of_le_max_wildComplexity {X : Type*} {n : ℕ}
    (hn : 0 < n) (x : Fin n → X) (F : Set (X → ℝ)) (fstar fproj fhat ftil fwild : X → ℝ)
    (w : Fin n → ℝ) (ε : Fin n → Bool) (hF : Convex ℝ F) (hfhat : fhat ∈ F)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hwild : IsConstrainedLeastSquaresEst x F
      (wildResponse x (fun i ↦ fstar (x i) + w i) fhat ftil ρ ε) fwild)
    {t : ℝ} (ht : 0 < t)
    (h15a : (empNorm x (fhat - fproj)) ^ 2 ≤
      max (wildComplexity x F (fun i ↦ fstar (x i) + w i) fhat ftil ε
            ((2 + 1 / t) * empNorm x (fhat - fproj)))
          (t ^ 4 / (n : ℝ)) +
        (6 * vecInfNorm w / t) * (empNorm x (fhat - fproj)) ^ 2 +
        pilotError x F fstar fhat ftil ε ((2 + 1 / t) * empNorm x (fhat - fproj))) :
    let rwild := empNorm x (fwild - fhat)
    (empNorm x (fhat - fproj)) ^ 2 ≤
      max (max (rwild ^ 2)
            (if rwild = 0 then 0 else
              (empNorm x (fhat - fproj) / rwild) *
                wildComplexity x F (fun i ↦ fstar (x i) + w i) fhat ftil ε
                  ((2 + 1 / t) * rwild)))
          (t ^ 4 / (n : ℝ)) +
        (6 * vecInfNorm w / t) * (empNorm x (fhat - fproj)) ^ 2 +
        pilotError x F fstar fhat ftil ε ((2 + 1 / t) * empNorm x (fhat - fproj)) := by
  intro rwild
  set y : Fin n → ℝ := fun i ↦ fstar (x i) + w i
  set rhat : ℝ := empNorm x (fhat - fproj)
  have h2t_pos : 0 < 2 + 1 / t := by positivity
  have h2t_rhat_nonneg : 0 ≤ (2 + 1 / t) * rhat :=
    mul_nonneg h2t_pos.le (empNorm_nonneg x (fhat - fproj))
  have hH_nonneg : 0 ≤ (6 * vecInfNorm w / t) * rhat ^ 2 :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (vecInfNorm_nonneg w)) ht.le) (sq_nonneg _)
  have hA_nonneg : 0 ≤ pilotError x F fstar fhat ftil ε ((2 + 1 / t) * rhat) :=
    pilotError_nonneg hfhat h2t_rhat_nonneg
  rcases (empNorm_nonneg x (fwild - fhat)).eq_or_lt with hrwild_zero | hrwild_pos
  · have hr0 : rwild = 0 := hrwild_zero.symm
    simp only [hr0, ↓reduceIte]
    have hW_zero : wildComplexity x F y fhat ftil ε ((2 + 1 / t) * rhat) = 0 :=
      wildComplexity_eq_zero_of_empNorm_wildRefit_eq_zero hn hF hfhat hρ hwild
        hr0 h2t_rhat_nonneg
    have h0_le : (0 : ℝ) ≤ max (rwild ^ 2) 0 := (sq_nonneg rwild).trans (le_max_left _ _)
    have hmax_le :
        max (wildComplexity x F y fhat ftil ε ((2 + 1 / t) * rhat)) (t ^ 4 / (n : ℝ)) ≤
          max (max (rwild ^ 2) 0) (t ^ 4 / (n : ℝ)) := by
      rw [hW_zero]
      exact max_le_max_right _ h0_le
    rw [hr0] at hmax_le
    linarith
  · have hr_ne : rwild ≠ 0 := hrwild_pos.ne'
    simp only [hr_ne, ↓reduceIte]
    rcases le_or_gt rhat rwild with hle | hgt
    · have hsq : rhat ^ 2 ≤ rwild ^ 2 :=
        pow_le_pow_left₀ (empNorm_nonneg x (fhat - fproj)) hle 2
      have hmax1 : rwild ^ 2 ≤
          max (rwild ^ 2)
            ((rhat / rwild) * wildComplexity x F y fhat ftil ε ((2 + 1 / t) * rwild)) :=
        le_max_left _ _
      have hmax2 :
          max (rwild ^ 2)
            ((rhat / rwild) * wildComplexity x F y fhat ftil ε ((2 + 1 / t) * rwild)) ≤
          max (max (rwild ^ 2)
                ((rhat / rwild) * wildComplexity x F y fhat ftil ε ((2 + 1 / t) * rwild)))
              (t ^ 4 / (n : ℝ)) :=
        le_max_left _ _
      linarith
    · have htrwild_pos : 0 < (2 + 1 / t) * rwild := mul_pos h2t_pos hrwild_pos
      have htrhat_pos : 0 < (2 + 1 / t) * rhat := mul_pos h2t_pos (hrwild_pos.trans hgt)
      have htle : (2 + 1 / t) * rwild ≤ (2 + 1 / t) * rhat :=
        mul_le_mul_of_nonneg_left hgt.le h2t_pos.le
      have hdiv := wildComplexity_div_antitone x F y fhat ftil ε hF hfhat htrwild_pos htle
      have hW_le :
          wildComplexity x F y fhat ftil ε ((2 + 1 / t) * rhat) ≤
            (rhat / rwild) * wildComplexity x F y fhat ftil ε ((2 + 1 / t) * rwild) := by
        have hmul := (div_le_iff₀ htrhat_pos).mp hdiv
        refine hmul.trans_eq ?_
        field_simp [h2t_pos.ne', hrwild_pos.ne']
      have hmax_le :
          max (wildComplexity x F y fhat ftil ε ((2 + 1 / t) * rhat)) (t ^ 4 / (n : ℝ)) ≤
            max (max (rwild ^ 2)
                  ((rhat / rwild) * wildComplexity x F y fhat ftil ε ((2 + 1 / t) * rwild)))
                (t ^ 4 / (n : ℝ)) :=
        max_le_max_right _ (hW_le.trans (le_max_right _ _))
      linarith

/-- High-probability estimation error bound via convex wild refitting: if $\mathcal{F}$ is convex,
$\mathcal{M}$ is firmly non-expansive around $f^*$, and for each realization $(\varepsilon_w,
\varepsilon)$ the wild refit $\widehat{f}^{\mathrm{wild}}$ minimizes the constrained least-squares
wild objective at positive wild noise scale $\rho(\varepsilon_w, \varepsilon) > 0$, then for any
$n > 0$ and $t \ge 3$, with probability at least $1 - 2 e^{-t^2}$ under `jointRademacherMeasure n`,
$\widehat{r}_n^2 \le \max\left\{r_{\mathrm{wild}}^2, \frac{\widehat{r}_n}{r_{\mathrm{wild}}}
W_n\left((2 + 1/t) r_{\mathrm{wild}}\right), \frac{t^4}{n}\right\} +
\frac{6 \|w\|_\infty}{t} \widehat{r}_n^2 +
A_n\left(\widetilde{f}; (2 + 1/t) \widehat{r}_n\right)$ (guarded by $0$ when $r_{\mathrm{wild}} =
0$). -/
theorem measureReal_estError_sq_le_max_wildRefit {X : Type*} {n : ℕ} (hn : 0 < n)
    (x : Fin n → X) (F : Set (X → ℝ)) (M : (Fin n → ℝ) → (X → ℝ))
    (fstar fproj : X → ℝ) (fhat ftil : RademacherVec n → (X → ℝ))
    (fwild : RademacherVec n → RademacherVec n → (X → ℝ)) (wMag : Fin n → ℝ)
    (ρ : RademacherVec n → RademacherVec n → ℝ)
    (hF : Convex ℝ F) (hM : IsFirmlyNonExpansiveAround x M fstar)
    (hfproj_eq : fproj = M (fun i ↦ fstar (x i)))
    (hfhat_eq : ∀ εw, fhat εw = M (fun i ↦ fstar (x i) + signedNoise wMag εw i))
    (hfproj : fproj ∈ F) (hfhat : ∀ εw, fhat εw ∈ F)
    (hρ : ∀ εw ε, 0 < ρ εw ε)
    (hwild : ∀ εw ε, IsConstrainedLeastSquaresEst x F
      (wildResponse x (fun i ↦ fstar (x i) + signedNoise wMag εw i)
        (fhat εw) (ftil εw) (ρ εw ε) ε)
      (fwild εw ε))
    {t : ℝ} (ht : 3 ≤ t) :
    1 - 2 * Real.exp (-(t ^ 2)) ≤
      (jointRademacherMeasure n).real
        {ω : RademacherVec n × RademacherVec n |
          let rhat := empNorm x (fhat ω.1 - fproj)
          let rwild := empNorm x (fwild ω.1 ω.2 - fhat ω.1)
          rhat ^ 2 ≤
            max (max (rwild ^ 2)
                  (if rwild = 0 then 0 else
                    (rhat / rwild) *
                      wildComplexity x F (fun i ↦ fstar (x i) + signedNoise wMag ω.1 i)
                        (fhat ω.1) (ftil ω.1) ω.2 ((2 + 1 / t) * rwild)))
                (t ^ 4 / (n : ℝ)) +
              (6 * vecInfNorm wMag / t) * rhat ^ 2 +
              pilotError x F fstar (fhat ω.1) (ftil ω.1) ω.2 ((2 + 1 / t) * rhat)} := by
  have ht_pos : 0 < t := by linarith
  refine (measureReal_estError_sq_le_max_wildComplexity hn x F M fstar fproj fhat ftil wMag
    hM hfproj_eq hfhat_eq hfproj hfhat ht).trans (measureReal_mono ?_)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  rw [← vecInfNorm_signedNoise wMag ω.1] at hω ⊢
  exact estError_sq_le_max_wildRefit_of_le_max_wildComplexity hn x F fstar fproj
    (fhat ω.1) (ftil ω.1) (fwild ω.1 ω.2) (signedNoise wMag ω.1) ω.2
    hF (hfhat ω.1) (hρ ω.1 ω.2) (hwild ω.1 ω.2) ht_pos hω

end Papers.arxiv_2506_21460
