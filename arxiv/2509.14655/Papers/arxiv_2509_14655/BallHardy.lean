module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Preeti Kumari, P. Muthukumar, Jaydeb
   Sarkar, "New norm estimate for composition operators", arXiv:2509.14655 (v2),
   https://arxiv.org/abs/2509.14655. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnitBallSpace.DruryArveson
public import PaperLib.Analysis.UnitBallSpace.Multiplier
public import PaperLib.Analysis.UnitBallSpace.Parseval
public import Papers.arxiv_2509_14655.RKHSComposition

/-!
# Composition Operators from $H^2(\mathbb{D})$ to the Multivariable Hardy Space $H^2(\mathbb{B}^n)$

Formalizes Section 4, Corollary 4.2 (`bddCO.tex:656-685`) of `arXiv:2509.14655v2`:
1. **Multivariable Hardy space $H^2(\mathbb{B}^n)$ (`BallHardySpace n`) and Szegő kernel
   (`ballSzegoKernel`)**:
   - Combinatorial Taylor monomial norm weights
     `ballHardyWeight n α = (n - 1)! (∏_j α_j!) / (n - 1 + |α|)!` ($n \ge 1$, and $1$ for $n = 0$);
   - Unconditional negative-binomial / multinomial series identity for the Szegő kernel
     $k_2(\boldsymbol{z}, \boldsymbol{w}) =
       (1 - \langle \boldsymbol{z}, \boldsymbol{w} \rangle)^{-n}$
     on `Complex.unitBall n`;
   - Hilbert space carrier `BallHardySpace n`, holomorphic evaluation `ballHardyEvalFun`,
     reproducing kernel vector `ballHardyKerVector`, and canonical scalar `RKHS` instance
     `instRKHSBallHardySpace` satisfying
     `RKHS.kernel (BallHardySpace n) z w 1 = ballSzegoKernel n z w`.
2. **Bounded holomorphic functions on $\mathbb{B}^n$ are multipliers of `BallHardySpace n`**:
   - Rational product comparison and limit $\lim_{s \to -1^+}
     \frac{\text{monomialWeight } n\, s\, \alpha}{\text{monomialWeight } n\, s\, 0} =
     \text{ballHardyWeight } n\, \alpha$ from weighted Bergman spaces on `Complex.unitBall n`;
   - Contractive multiplier theorem `isMultiplier_ballHardySpace_of_bounded_holomorphic` proving
     that every bounded holomorphic function $\psi \in H^\infty(\mathbb{B}^n)$ with
     $\|\psi(z)\| \le C$ on $\mathbb{B}^n$ defines a multiplier of `BallHardySpace n` with
     operator norm $\|M_\psi\| \le C$.
3. **Corollary 4.2 (`bddCO.tex:660-681`)**:
   - Analytic ball-to-disc maps `IsBallToDiscMap n φ` ($\varphi : \mathbb{B}^n \to \mathbb{D}$) and
     norm estimate functional `ballNewNormEstimateFun` / `ballNewNormEstimate`;
   - Positive semi-definiteness of the quotient kernel
     $k(\boldsymbol{z}, \boldsymbol{w}) =
       \frac{1 - \varphi(\boldsymbol{z})\overline{\varphi(\boldsymbol{w})}}
            {(1 - \langle \boldsymbol{z}, \boldsymbol{w} \rangle)^n}$
     (`isPosSemidefKernel_ballQuotientKernel`);
   - Boundedness and explicit norm estimate of the composition operator
     $C_\varphi : H^2(\mathbb{D}) \to H^2(\mathbb{B}^n)$
     (`ballHardy_compositionOp_bounded_and_norm_le_mul_multiplierOp` and
     `ballHardy_compositionOp_bounded_and_norm_le`).

## Source correspondence

- `bddCO.tex:660-671` (Corollary 4.2 setup): `ballHardyWeight`, `ballSzegoKernel`,
  `BallHardySpace`, `ballHardyEvalFun`, `ballHardyKerVector`, `instRKHSBallHardySpace`,
  `ballHardySpace_kernel_apply_one`, `IsBallToDiscMap`.
- `bddCO.tex:672-680` (quotient kernel positivity and $H^\infty(\mathbb{B}^n)$ multiplier step):
  `isMultiplier_ballHardySpace_of_bounded_holomorphic`, `isPosSemidefKernel_ballQuotientKernel`,
  `rkhsQuotientKernel_ballHardySpace_eq`, `isMultiplier_ballHardySpace_inv_one_sub_conj_mul`.
- `bddCO.tex:660-662, 680-681` (Corollary 4.2 conclusion):
  `ballNewNormEstimateFun`, `ballNewNormEstimate`,
  `ballHardy_compositionOp_bounded_and_norm_le_mul_multiplierOp`,
  `ballHardy_compositionOp_bounded_and_norm_le`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Real lp

namespace Papers.arxiv_2509_14655

/-! ### Section 1: Monomial Weights and Szegő Kernel Series on $\mathbb{B}^n$ -/

/-- Monomial norm weight `w_α = (n - 1)! ∏_j (α_j)! / (n - 1 + |α|)!` for the Hardy space
`H^2(𝔹^n)` (`n ≥ 1`, and `1` when `n = 0`), reciprocal to the binomial-multinomial coefficient of
`z^α w̄^α` in the Szegő kernel `(1 - ⟪w, z⟫_ℂ)⁻¹ ^ n`. -/
noncomputable def ballHardyWeight (n : ℕ) (α : Fin n → ℕ) : ℝ :=
  if n = 0 then 1
  else ((n - 1).factorial * ∏ i : Fin n, (α i).factorial : ℝ) /
    (n - 1 + ∑ i : Fin n, α i).factorial

/-- Definitional equation for `ballHardyWeight`. -/
theorem ballHardyWeight_def (n : ℕ) (α : Fin n → ℕ) :
    ballHardyWeight n α =
      if n = 0 then 1
      else ((n - 1).factorial * ∏ i : Fin n, (α i).factorial : ℝ) /
        (n - 1 + ∑ i : Fin n, α i).factorial := by
  rfl

/-- For every `n : ℕ` (including `n = 0`), `ballHardyWeight n α` equals
`((n - 1)! * ∏_i (α_i)!) / (n - 1 + ∑_i α_i)!`. -/
theorem ballHardyWeight_eq_div (n : ℕ) (α : Fin n → ℕ) :
    ballHardyWeight n α =
      (((n - 1).factorial : ℝ) * ∏ i : Fin n, ((α i).factorial : ℝ)) /
        ((n - 1 + ∑ i : Fin n, α i).factorial : ℝ) := by
  rw [ballHardyWeight_def]
  split_ifs with hn
  · subst hn
    simp
  · push_cast
    rfl

/-- Every Hardy-space monomial norm weight `ballHardyWeight n α` is strictly positive. -/
theorem ballHardyWeight_pos (n : ℕ) (α : Fin n → ℕ) : 0 < ballHardyWeight n α := by
  rw [ballHardyWeight_eq_div]
  have h1 : 0 < ((n - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h2 : 0 < ∏ i : Fin n, ((α i).factorial : ℝ) :=
    Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (α i))
  have h3 : 0 < ((n - 1 + ∑ i : Fin n, α i).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

/-- At the zero multi-index `0`, `ballHardyWeight n 0 = 1`. -/
@[simp, grind =]
theorem ballHardyWeight_zero (n : ℕ) : ballHardyWeight n 0 = 1 := by
  rw [ballHardyWeight_eq_div]
  have hne : (((n - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  simp [div_self hne]

private lemma inv_ballHardyWeight_eq_choose_mul_div {n d : ℕ} {α : Fin n → ℕ}
    (hα : ∑ i : Fin n, α i = d) :
    (ballHardyWeight n α)⁻¹ =
      (((d + (n - 1)).choose (n - 1) : ℕ) : ℝ) *
        ((d.factorial : ℝ) / ((∏ i : Fin n, (α i).factorial : ℕ) : ℝ)) := by
  rw [ballHardyWeight_eq_div, hα, inv_div]
  have hchoose :
      (((d + (n - 1)).choose (n - 1) : ℕ) : ℝ) *
        (d.factorial : ℝ) * (((n - 1).factorial : ℕ) : ℝ) =
      (((n - 1 + d).factorial : ℕ) : ℝ) := by
    rw [add_comm (n - 1) d]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial d (n - 1)
  have h1 : (((n - 1).factorial : ℕ) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  have h2 : (∏ i : Fin n, ((α i).factorial : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos (α i))).ne'
  push_cast at hchoose ⊢
  rw [← hchoose]
  field_simp [h1, h2]

private lemma multinomial_cast_eq_div {n d : ℕ} {α : Fin n → ℕ} (hα : ∑ i : Fin n, α i = d) :
    (Nat.multinomial Finset.univ α : ℝ) =
      (d.factorial : ℝ) / ((∏ i : Fin n, (α i).factorial : ℕ) : ℝ) := by
  have hspec : (∏ i : Fin n, (α i).factorial) * Nat.multinomial Finset.univ α = d.factorial := by
    rw [← hα]
    exact Nat.multinomial_spec Finset.univ α
  have hden : ((∏ i : Fin n, (α i).factorial : ℕ) : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (α i))).ne'
  rw [eq_div_iff hden, mul_comm, ← Nat.cast_mul, hspec]

/-- The Szegő reproducing kernel
$k_2(\boldsymbol{z}, \boldsymbol{w}) = (1 - \langle \boldsymbol{z}, \boldsymbol{w} \rangle)^{-n}$
on the open unit ball `Complex.unitBall n` (`bddCO.tex:666`). -/
noncomputable def ballSzegoKernel (n : ℕ) (z w : Complex.unitBall n) : ℂ :=
  ((1 - ⟪(w : EuclideanSpace ℂ (Fin n)), (z : EuclideanSpace ℂ (Fin n))⟫_ℂ) ^ n)⁻¹

/-- Definitional equation for `ballSzegoKernel`. -/
theorem ballSzegoKernel_def (n : ℕ) (z w : Complex.unitBall n) :
    ballSzegoKernel n z w =
      ((1 - ⟪(w : EuclideanSpace ℂ (Fin n)), (z : EuclideanSpace ℂ (Fin n))⟫_ℂ) ^ n)⁻¹ := by
  rfl

/-- Evaluation of `ballSzegoKernel`. -/
@[simp, grind =]
theorem ballSzegoKernel_apply (n : ℕ) (z w : Complex.unitBall n) :
    ballSzegoKernel n z w =
      ((1 - ⟪(w : EuclideanSpace ℂ (Fin n)), (z : EuclideanSpace ℂ (Fin n))⟫_ℂ) ^ n)⁻¹ := by
  rfl

/-- At the origin `0 ∈ 𝔹^n` in the second argument, `ballSzegoKernel n z 0 = 1`. -/
@[grind =]
theorem ballSzegoKernel_zero_right (n : ℕ) (z : Complex.unitBall n) :
    ballSzegoKernel n z ⟨0, Complex.zero_mem_unitBall n⟩ = 1 := by
  simp [ballSzegoKernel_apply]

/-- At the origin `0 ∈ 𝔹^n` in the first argument, `ballSzegoKernel n 0 w = 1`. -/
@[grind =]
theorem ballSzegoKernel_zero_left (n : ℕ) (w : Complex.unitBall n) :
    ballSzegoKernel n ⟨0, Complex.zero_mem_unitBall n⟩ w = 1 := by
  simp [ballSzegoKernel_apply]

/-- Unconditional monomial series expansion of the Szegő kernel on `Complex.unitBall n`:
`∑' α, (ballHardyWeight n α)⁻¹ * z^α * conj(w^α) = ((1 - ⟪w, z⟫_ℂ) ^ n)⁻¹`. -/
theorem hasSum_monomial_div_ballHardyWeight {n : ℕ} {z w : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ Complex.unitBall n) (hw : w ∈ Complex.unitBall n) :
    HasSum
      (fun α : Fin n → ℕ ↦ ((ballHardyWeight n α)⁻¹ : ℂ) *
        (∏ i, z i ^ α i) * starRingEnd ℂ (∏ i, w i ^ α i))
      (((1 - ⟪w, z⟫_ℂ) ^ n)⁻¹) := by
  by_cases hn : n = 0
  · subst hn
    have huniq : Unique (Fin 0 → ℕ) := inferInstance
    have h0 :
        (((ballHardyWeight 0 (0 : Fin 0 → ℕ))⁻¹ : ℂ) *
          (∏ i : Fin 0, z i ^ (0 : Fin 0 → ℕ) i) *
          starRingEnd ℂ (∏ i : Fin 0, w i ^ (0 : Fin 0 → ℕ) i)) =
        (((1 - ⟪w, z⟫_ℂ) ^ 0)⁻¹) := by
      simp [ballHardyWeight_def]
    rw [← h0]
    exact hasSum_unique _
  · have hn1 : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)
    let f : (Fin n → ℕ) → ℂ := fun α ↦
      ((ballHardyWeight n α)⁻¹ : ℂ) * (∏ i, z i ^ α i) * starRingEnd ℂ (∏ i, w i ^ α i)
    let r : ℝ := ∑ j : Fin n, ‖z j‖ * ‖w j‖
    have hr_nonneg : 0 ≤ r :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hr_lt_one : r < 1 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖z j‖) (fun j ↦ ‖w j‖)
      rw [← EuclideanSpace.norm_sq_eq z, ← EuclideanSpace.norm_sq_eq w] at hcs
      have hz2 : ‖z‖ ^ 2 < 1 := by
        have := Complex.mem_unitBall_iff.mp hz
        nlinarith [norm_nonneg z]
      have hw2 : ‖w‖ ^ 2 < 1 := by
        have := Complex.mem_unitBall_iff.mp hw
        nlinarith [norm_nonneg w]
      have hsq_lt : r ^ 2 < 1 := hcs.trans_lt (by nlinarith [sq_nonneg ‖z‖, sq_nonneg ‖w‖])
      nlinarith
    have hr_norm : ‖r‖ < 1 := by
      rwa [Real.norm_of_nonneg hr_nonneg]
    have hnorm_sum : ∀ d : ℕ,
        ∑ α ∈ Finset.finAntidiagonal n d, ‖f α‖ =
          ((d + (n - 1)).choose (n - 1) : ℝ) * r ^ d := fun d ↦ by
      rw [Finset.sum_pow_eq_sum_piAntidiag,
        show Finset.piAntidiag Finset.univ d = Finset.finAntidiagonal n d by ext α; simp,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      have hsum : ∑ i, α i = d := Finset.mem_finAntidiagonal.mp hα
      simp only [f, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (ballHardyWeight_pos n α).le, Complex.norm_conj, norm_prod,
        norm_pow, inv_ballHardyWeight_eq_choose_mul_div hsum, ← multinomial_cast_eq_div hsum,
        ← Finset.prod_mul_distrib, mul_pow, mul_assoc]
    have hgeom : Summable (fun d : ℕ ↦ ((d + (n - 1)).choose (n - 1) : ℝ) * r ^ d) :=
      (hasSum_choose_mul_geometric_of_norm_lt_one (n - 1) hr_norm).summable
    have hf_summable : Summable f := by
      refine Summable.of_norm <|
        summable_of_sum_le (c := ∑' d : ℕ, ((d + (n - 1)).choose (n - 1) : ℝ) * r ^ d)
          (fun _ ↦ norm_nonneg _) fun F ↦ ?_
      let M : ℕ := (F.sup fun α ↦ ∑ i, α i) + 1
      have hsub : F ⊆ (Finset.range M).biUnion (Finset.finAntidiagonal n) := fun α hα ↦
        Finset.mem_biUnion.mpr ⟨∑ i, α i,
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun α ↦ ∑ i, α i) hα)),
          Finset.mem_finAntidiagonal.mpr rfl⟩
      have hdisj : Set.PairwiseDisjoint (Finset.range M : Set ℕ) (Finset.finAntidiagonal n) := by
        intro d₁ _ d₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro α h1 h2
        exact hne ((Finset.mem_finAntidiagonal.mp h1).symm.trans
          (Finset.mem_finAntidiagonal.mp h2))
      calc ∑ α ∈ F, ‖f α‖
          ≤ ∑ α ∈ (Finset.range M).biUnion (Finset.finAntidiagonal n), ‖f α‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _
        _ = ∑ d ∈ Finset.range M, ((d + (n - 1)).choose (n - 1) : ℝ) * r ^ d := by
            rw [Finset.sum_biUnion hdisj]
            exact Finset.sum_congr rfl fun d _ ↦ hnorm_sum d
        _ ≤ ∑' d : ℕ, ((d + (n - 1)).choose (n - 1) : ℝ) * r ^ d :=
            hgeom.sum_le_tsum (Finset.range M) fun d _ ↦ by positivity
    let e : (Σ d : ℕ, {α : Fin n → ℕ // α ∈ Finset.finAntidiagonal n d}) ≃ (Fin n → ℕ) :=
      { toFun := fun p ↦ p.2.1
        invFun := fun α ↦ ⟨∑ i, α i, ⟨α, Finset.mem_finAntidiagonal.mpr rfl⟩⟩
        left_inv := fun ⟨d, ⟨α, hα⟩⟩ ↦ by
          have hd := Finset.mem_finAntidiagonal.mp hα
          subst hd
          rfl
        right_inv := fun _ ↦ rfl }
    have hinner_lt : ‖⟪w, z⟫_ℂ‖ < 1 := (norm_inner_le_norm w z).trans_lt <|
      (mul_le_of_le_one_left (norm_nonneg z) (Complex.mem_unitBall_iff.mp hw).le).trans_lt
        (Complex.mem_unitBall_iff.mp hz)
    have htsum_eq : ∑' α : Fin n → ℕ, f α = ((1 - ⟪w, z⟫_ℂ) ^ n)⁻¹ := by
      calc ∑' α : Fin n → ℕ, f α
          = ∑' p : Σ d : ℕ, {α : Fin n → ℕ // α ∈ Finset.finAntidiagonal n d}, f p.2.1 :=
            (e.tsum_eq f).symm
        _ = ∑' d : ℕ, ∑' α : {α : Fin n → ℕ // α ∈ Finset.finAntidiagonal n d}, f α.1 :=
            (e.summable_iff.mpr hf_summable).tsum_sigma' fun _ ↦ (hasSum_fintype _).summable
        _ = ∑' d : ℕ, ((d + (n - 1)).choose (n - 1) : ℂ) * ⟪w, z⟫_ℂ ^ d := by
            refine tsum_congr fun d ↦ ?_
            rw [tsum_fintype, Finset.univ_eq_attach,
              Finset.sum_attach (Finset.finAntidiagonal n d),
              ← Complex.sum_multinomial_monomial_mul_conj n d z w, Finset.mul_sum]
            refine Finset.sum_congr rfl fun α hα ↦ ?_
            dsimp only [f]
            rw [← Complex.ofReal_inv,
              inv_ballHardyWeight_eq_choose_mul_div (Finset.mem_finAntidiagonal.mp hα),
              Complex.ofReal_mul, Complex.ofReal_natCast]
            ring
        _ = ((1 - ⟪w, z⟫_ℂ) ^ n)⁻¹ := by
            have h1 := (hasSum_choose_mul_geometric_of_norm_lt_one (n - 1) hinner_lt).tsum_eq
            rw [hn1, one_div] at h1
            exact h1
    exact htsum_eq ▸ hf_summable.hasSum

/-- Summability of the Szegő kernel monomial series on `Complex.unitBall n`. -/
theorem summable_monomial_div_ballHardyWeight (n : ℕ) (z w : Complex.unitBall n) :
    Summable
      (fun α : Fin n → ℕ ↦ ((ballHardyWeight n α)⁻¹ : ℂ) *
        (∏ i, (z : EuclideanSpace ℂ (Fin n)) i ^ α i) *
        starRingEnd ℂ (∏ i, (w : EuclideanSpace ℂ (Fin n)) i ^ α i)) :=
  (hasSum_monomial_div_ballHardyWeight z.2 w.2).summable

/-- Power-series identity for `ballSzegoKernel n z w`. -/
theorem tsum_monomial_div_ballHardyWeight_eq_ballSzegoKernel (n : ℕ) (z w : Complex.unitBall n) :
    (∑' α : Fin n → ℕ, ((ballHardyWeight n α)⁻¹ : ℂ) *
      (∏ i, (z : EuclideanSpace ℂ (Fin n)) i ^ α i) *
      starRingEnd ℂ (∏ i, (w : EuclideanSpace ℂ (Fin n)) i ^ α i)) =
      ballSzegoKernel n z w :=
  (hasSum_monomial_div_ballHardyWeight z.2 w.2).tsum_eq

/-- Diagonal Szegő kernel series identity on `Complex.unitBall n`:
`∑_α ‖z^α‖^2 / ballHardyWeight n α = ((1 - ‖z‖^2) ^ n)⁻¹`. -/
theorem hasSum_norm_monomial_sq_div_ballHardyWeight {n : ℕ} {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ Complex.unitBall n) :
    HasSum (fun α : Fin n → ℕ ↦ ‖∏ i, z i ^ α i‖ ^ 2 / ballHardyWeight n α)
      (((1 - ‖z‖ ^ 2) ^ n)⁻¹) := by
  have hC := Complex.reCLM.hasSum (hasSum_monomial_div_ballHardyWeight hz hz)
  refine (hC.congr_fun fun α ↦ ?_).trans_eq ?_
  · have hmul : (∏ i, z i ^ α i) * starRingEnd ℂ (∏ i, z i ^ α i) =
        ((‖∏ i, z i ^ α i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj', Complex.ofReal_pow]
    rw [Complex.reCLM_apply, mul_assoc, hmul, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re, div_eq_mul_inv, mul_comm]
  · have hin : ⟪z, z⟫_ℂ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) z]
      norm_cast
    rw [hin, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
      ← Complex.ofReal_inv, Complex.reCLM_apply, Complex.ofReal_re]

/-! ### Section 2: Weighted Bergman Ratio Comparison and Limit $s \to -1^+$ -/

private lemma gamma_add_nat_eq_mul_prod {x : ℝ} (hx : 0 < x) (m : ℕ) :
    Real.Gamma (x + (m : ℝ)) = Real.Gamma x * ∏ k ∈ Finset.range m, (x + (k : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : 0 < x + (m : ℝ) := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hpos.ne', ih, Finset.prod_range_succ]
    ring

private lemma factorial_add_eq_mul_prod (d m : ℕ) :
    (((d + m).factorial : ℕ) : ℝ) =
      (d.factorial : ℝ) * ∏ k ∈ Finset.range m, ((d + 1 : ℝ) + (k : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← add_assoc, Nat.factorial_succ, Nat.cast_mul, ih, Finset.prod_range_succ]
    push_cast
    ring

/-- Rational product formula for `Complex.monomialWeight n s α / Complex.monomialWeight n s 0`
when `-1 < s`. -/
theorem monomialWeight_div_zero_eq (n : ℕ) {s : ℝ} (hs : -1 < s) (α : Fin n → ℕ) :
    Complex.monomialWeight n s α / Complex.monomialWeight n s 0 =
      (∏ i : Fin n, ((α i).factorial : ℝ)) /
        ∏ k ∈ Finset.range (∑ i : Fin n, α i), ((n : ℝ) + s + 1 + (k : ℝ)) := by
  rw [Complex.monomialWeight_def, Complex.monomialWeight_zero_alpha]
  have hx : 0 < (n : ℝ) + s + 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hG_add : Real.Gamma ((n : ℝ) + (∑ i : Fin n, α i : ℕ) + s + 1) =
      Real.Gamma ((n : ℝ) + s + 1) *
        ∏ k ∈ Finset.range (∑ i : Fin n, α i), ((n : ℝ) + s + 1 + (k : ℝ)) := by
    rw [show (n : ℝ) + (∑ i : Fin n, α i : ℕ) + s + 1 =
        ((n : ℝ) + s + 1) + ((∑ i : Fin n, α i : ℕ) : ℝ) by ring]
    exact gamma_add_nat_eq_mul_prod hx (∑ i : Fin n, α i)
  have hfn : ((n.factorial : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'
  have hGs : Real.Gamma (s + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGn : Real.Gamma ((n : ℝ) + s + 1) ≠ 0 := (Real.Gamma_pos_of_pos hx).ne'
  have hprod : (∏ k ∈ Finset.range (∑ i : Fin n, α i), ((n : ℝ) + s + 1 + (k : ℝ))) ≠ 0 :=
    (Finset.prod_pos fun k _ ↦ by positivity).ne'
  rw [hG_add]
  field_simp [hfn, hGs, hGn, hprod]

/-- Rational product formula for `ballHardyWeight n α`. -/
theorem ballHardyWeight_eq_prod (n : ℕ) (α : Fin n → ℕ) :
    ballHardyWeight n α =
      (∏ i : Fin n, ((α i).factorial : ℝ)) /
        ∏ k ∈ Finset.range (∑ i : Fin n, α i), ((n : ℝ) + (k : ℝ)) := by
  by_cases hn : n = 0
  · subst hn
    simp [ballHardyWeight_def]
  · rw [ballHardyWeight_eq_div, factorial_add_eq_mul_prod (n - 1) (∑ i : Fin n, α i)]
    have hn1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)
    simp_rw [hn1]
    have hfac : (((n - 1).factorial : ℕ) : ℝ) ≠ 0 :=
      (Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
    exact mul_div_mul_left _ _ hfac

/-- For every `-1 < s`, the normalized weighted Bergman monomial moment is bounded above by the
Hardy-space monomial weight:
`Complex.monomialWeight n s α / Complex.monomialWeight n s 0 ≤ ballHardyWeight n α`. -/
theorem monomialWeight_div_zero_le_ballHardyWeight (n : ℕ) {s : ℝ} (hs : -1 < s)
    (α : Fin n → ℕ) :
    Complex.monomialWeight n s α / Complex.monomialWeight n s 0 ≤ ballHardyWeight n α := by
  rw [monomialWeight_div_zero_eq n hs α, ballHardyWeight_eq_prod n α]
  have hnum : 0 ≤ ∏ i : Fin n, ((α i).factorial : ℝ) :=
    Finset.prod_nonneg fun i _ ↦ Nat.cast_nonneg _
  have hpos_factor : ∀ k ∈ Finset.range (∑ i : Fin n, α i), 0 < (n : ℝ) + (k : ℝ) := by
    intro k hk
    have hn : 0 < n := by
      by_contra hn0
      have h0 : n = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hn0)
      subst h0
      simp at hk
    positivity
  have hden_pos : 0 < ∏ k ∈ Finset.range (∑ i : Fin n, α i), ((n : ℝ) + (k : ℝ)) :=
    Finset.prod_pos hpos_factor
  refine div_le_div_of_nonneg_left hnum hden_pos ?_
  gcongr with k hk
  linarith

private lemma tendsto_finset_prod_aux {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k : ℕ ↦ ∏ i ∈ S, f i k) atTop (𝓝 (∏ i ∈ S, a i)) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma tendsto_finset_sum_aux {ι : Type*} (S : Finset ι) (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (h : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k : ℕ ↦ ∑ i ∈ S, f i k) atTop (𝓝 (∑ i ∈ S, a i)) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Limit of normalized weighted Bergman monomial moments as $s \to -1^+$: along
$s_k = -1 + \frac{1}{k + 2}$,
$\lim_{k \to \infty} \frac{\text{monomialWeight } n\, s_k\, \alpha}
  {\text{monomialWeight } n\, s_k\, 0} = \text{ballHardyWeight } n\, \alpha$. -/
theorem tendsto_monomialWeight_div_zero_ballHardyWeight (n : ℕ) (α : Fin n → ℕ) :
    Tendsto
      (fun k : ℕ ↦
        Complex.monomialWeight n (-1 + 1 / ((k : ℝ) + 2)) α /
          Complex.monomialWeight n (-1 + 1 / ((k : ℝ) + 2)) 0)
      atTop (𝓝 (ballHardyWeight n α)) := by
  have hs : ∀ k : ℕ, -1 < -1 + 1 / ((k : ℝ) + 2) := fun k ↦ by
    have : 0 < 1 / ((k : ℝ) + 2) := by positivity
    linarith
  simp_rw [fun k ↦ monomialWeight_div_zero_eq n (hs k) α]
  rw [ballHardyWeight_eq_prod n α]
  have h0 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
  have hden_ne : (∏ m ∈ Finset.range (∑ i : Fin n, α i), ((n : ℝ) + (m : ℝ))) ≠ 0 := by
    refine (Finset.prod_pos fun m hm ↦ ?_).ne'
    have hn : 0 < n := by
      by_contra hn0
      have h0' : n = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hn0)
      subst h0'
      simp at hm
    positivity
  refine tendsto_const_nhds.div
    (tendsto_finset_prod_aux (Finset.range (∑ i : Fin n, α i)) _ _ fun m _ ↦ ?_) hden_ne
  have hlin : (fun k : ℕ ↦ (n : ℝ) + (-1 + 1 / ((k : ℝ) + 2)) + 1 + (m : ℝ)) =
      fun k : ℕ ↦ ((n : ℝ) + (m : ℝ)) + 1 / ((k : ℝ) + 2) := by
    ext k
    ring
  rw [hlin]
  simpa only [add_zero] using tendsto_const_nhds.add h0

/-! ### Section 3: The Multivariable Hardy Space `BallHardySpace n` and its `RKHS` Instance -/

/-- The multivariable Hardy space $H^2(\mathbb{B}^n)$ on the open complex unit ball
`Complex.unitBall n`, realized via its $\ell^2(\mathbb{N}^n, \mathbb{C})$ sequence of weighted
Taylor coefficients `α ↦ √(ballHardyWeight n α) * ballTaylorCoeff F α` (`bddCO.tex:657, 666`). -/
@[expose] def BallHardySpace (n : ℕ) : Type :=
  lp (fun _ : Fin n → ℕ ↦ ℂ) 2

noncomputable instance instNormedAddCommGroupBallHardySpace (n : ℕ) :
    NormedAddCommGroup (BallHardySpace n) :=
  inferInstanceAs (NormedAddCommGroup (lp (fun _ : Fin n → ℕ ↦ ℂ) 2))

noncomputable instance instInnerProductSpaceBallHardySpace (n : ℕ) :
    InnerProductSpace ℂ (BallHardySpace n) :=
  inferInstanceAs (InnerProductSpace ℂ (lp (fun _ : Fin n → ℕ ↦ ℂ) 2))

noncomputable instance instCompleteSpaceBallHardySpace (n : ℕ) :
    CompleteSpace (BallHardySpace n) :=
  inferInstanceAs (CompleteSpace (lp (fun _ : Fin n → ℕ ↦ ℂ) 2))

private lemma ballHardy_memℓp_two_iff {n : ℕ} (c : (Fin n → ℕ) → ℂ) :
    Memℓp c 2 ↔ Summable (fun α ↦ ‖c α‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num)]
  simp [ENNReal.toReal_ofNat]

/-- Underlying `ℓ²(ℕⁿ, ℂ)` sequence of weighted Taylor coefficients of `f : BallHardySpace n`. -/
abbrev ballHardySeq {n : ℕ} (f : BallHardySpace n) : (Fin n → ℕ) → ℂ :=
  Subtype.val (f : lp (fun _ : Fin n → ℕ ↦ ℂ) 2)

private lemma ballHardy_norm_sq_eq_tsum {n : ℕ} (f : BallHardySpace n) :
    ‖f‖ ^ 2 = ∑' α : Fin n → ℕ, ‖ballHardySeq f α‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
    (f : lp (fun _ : Fin n → ℕ ↦ ℂ) 2)
  simp_rw [ENNReal.toReal_ofNat, Real.rpow_two] at h
  exact h

private lemma sqrt_ballHardyWeight_ne_zero {n : ℕ} (α : Fin n → ℕ) :
    (√(ballHardyWeight n α) : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]
  exact (Real.sqrt_pos.mpr (ballHardyWeight_pos n α)).ne'

private lemma sqrt_ballHardyWeight_sq {n : ℕ} (α : Fin n → ℕ) :
    (√(ballHardyWeight n α) : ℂ) ^ 2 = (ballHardyWeight n α : ℂ) := by
  rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (ballHardyWeight_pos n α).le]

/-- The reproducing kernel vector `k_z ∈ BallHardySpace n` at `z : Complex.unitBall n`, with
`α`-th `ℓ²` coordinate `conj (∏ i, z.1 i ^ α i) / √(ballHardyWeight n α)`. -/
noncomputable def ballHardyKerVector {n : ℕ} (z : Complex.unitBall n) : BallHardySpace n :=
  ⟨fun α ↦ starRingEnd ℂ (∏ i, z.1 i ^ α i) / (√(ballHardyWeight n α) : ℂ), by
    change Memℓp _ 2
    rw [ballHardy_memℓp_two_iff]
    have heq : (fun α : Fin n → ℕ ↦
        ‖starRingEnd ℂ (∏ i, z.1 i ^ α i) / (√(ballHardyWeight n α) : ℂ)‖ ^ 2) =
        fun α : Fin n → ℕ ↦ ‖∏ i, z.1 i ^ α i‖ ^ 2 / ballHardyWeight n α := by
      funext α
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Complex.norm_conj, div_pow, Real.sq_sqrt (ballHardyWeight_pos n α).le]
    rw [heq]
    exact (hasSum_norm_monomial_sq_div_ballHardyWeight z.2).summable⟩

/-- Holomorphic representative function of `f : BallHardySpace n` on `EuclideanSpace ℂ (Fin n)`,
defined on `Complex.unitBall n` by `⟪ballHardyKerVector ⟨z, hz⟩, f⟫_ℂ` and `0` outside
`Complex.unitBall n`. -/
noncomputable def ballHardyEvalFun {n : ℕ} (f : BallHardySpace n)
    (z : EuclideanSpace ℂ (Fin n)) : ℂ := by
  classical
  exact if hz : z ∈ Complex.unitBall n then ⟪ballHardyKerVector ⟨z, hz⟩, f⟫_ℂ else 0

/-- Definitional equation for `ballHardyEvalFun`. -/
theorem ballHardyEvalFun_def {n : ℕ} (f : BallHardySpace n) (z : EuclideanSpace ℂ (Fin n)) :
    ballHardyEvalFun f z = by
      classical
      exact if hz : z ∈ Complex.unitBall n then ⟪ballHardyKerVector ⟨z, hz⟩, f⟫_ℂ else 0 := by
  rfl

/-- On `Complex.unitBall n`, `ballHardyEvalFun f z = ⟪ballHardyKerVector ⟨z, hz⟩, f⟫_ℂ`. -/
theorem ballHardyEvalFun_of_mem_unitBall {n : ℕ} (f : BallHardySpace n)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Complex.unitBall n) :
    ballHardyEvalFun f z = ⟪ballHardyKerVector ⟨z, hz⟩, f⟫_ℂ := by
  classical
  rw [ballHardyEvalFun_def]
  split_ifs
  rfl

/-- On `Complex.unitBall n`, `ballHardyEvalFun f z` equals the weighted Taylor series of `f`. -/
theorem ballHardyEvalFun_eq_tsum {n : ℕ} (f : BallHardySpace n)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Complex.unitBall n) :
    ballHardyEvalFun f z =
      ∑' α : Fin n → ℕ,
        (ballHardySeq f α / (√(ballHardyWeight n α) : ℂ)) * ∏ i, z i ^ α i := by
  rw [ballHardyEvalFun_of_mem_unitBall f hz]
  let kLp : lp (fun _ : Fin n → ℕ ↦ ℂ) 2 := ballHardyKerVector ⟨z, hz⟩
  let fLp : lp (fun _ : Fin n → ℕ ↦ ℂ) 2 := f
  have hinner : ⟪ballHardyKerVector ⟨z, hz⟩, f⟫_ℂ = ⟪kLp, fLp⟫_ℂ := rfl
  rw [hinner, lp.inner_eq_tsum]
  refine tsum_congr fun α ↦ ?_
  rw [RCLike.inner_apply]
  change ballHardySeq f α *
      starRingEnd ℂ (starRingEnd ℂ (∏ i, z i ^ α i) / (√(ballHardyWeight n α) : ℂ)) = _
  rw [map_div₀, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
  ring

private lemma summable_norm_sq_mul_monomialWeight_zero_of_ballHardyWeight {n : ℕ}
    {c : (Fin n → ℕ) → ℂ}
    (hc : Summable (fun α : Fin n → ℕ ↦ ‖c α‖ ^ 2 * ballHardyWeight n α)) :
    Summable (fun α : Fin n → ℕ ↦ ‖c α‖ ^ 2 * Complex.monomialWeight n 0 α) := by
  have h0 : Complex.monomialWeight n 0 0 = 1 := by
    rw [Complex.monomialWeight_zero_alpha, add_zero, zero_add, Real.Gamma_one, mul_one,
      Real.Gamma_nat_eq_factorial, div_self (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne']
  refine Summable.of_nonneg_of_le
    (fun α ↦ mul_nonneg (sq_nonneg _) (Complex.monomialWeight_pos neg_one_lt_zero α).le)
    (fun α ↦ ?_) hc
  have hle := monomialWeight_div_zero_le_ballHardyWeight n neg_one_lt_zero α
  rw [h0, div_one] at hle
  exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)

private lemma summable_ballHardyCoeff_sq {n : ℕ} (f : BallHardySpace n) :
    Summable (fun α : Fin n → ℕ ↦
      ‖ballHardySeq f α / (√(ballHardyWeight n α) : ℂ)‖ ^ 2 * ballHardyWeight n α) := by
  have heq : (fun α : Fin n → ℕ ↦
      ‖ballHardySeq f α / (√(ballHardyWeight n α) : ℂ)‖ ^ 2 * ballHardyWeight n α) =
      fun α : Fin n → ℕ ↦ ‖ballHardySeq f α‖ ^ 2 := by
    funext α
    have hw := ballHardyWeight_pos n α
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
      Real.sq_sqrt hw.le, div_mul_cancel₀ _ hw.ne']
  rw [heq]
  exact (ballHardy_memℓp_two_iff _).mp (lp.memℓp (f : lp (fun _ : Fin n → ℕ ↦ ℂ) 2))

/-- Every `f : BallHardySpace n` defines a complex differentiable function `ballHardyEvalFun f`
on `Complex.unitBall n`. -/
theorem differentiableOn_ballHardyEvalFun {n : ℕ} (f : BallHardySpace n) :
    DifferentiableOn ℂ (ballHardyEvalFun f) (Complex.unitBall n) := by
  have hc := summable_norm_sq_mul_monomialWeight_zero_of_ballHardyWeight
    (summable_ballHardyCoeff_sq f)
  have hrec := (Complex.differentiableOn_tsum_of_summable_mul_monomialWeight neg_one_lt_zero hc).1
  rw [Complex.unitBall_def]
  exact hrec.congr fun z hz ↦ ballHardyEvalFun_eq_tsum f (by simpa [Complex.unitBall_def] using hz)

/-- The `α`-th Taylor coefficient of `ballHardyEvalFun f` at `0` equals
`ballHardySeq f α / √(ballHardyWeight n α)`. -/
theorem ballTaylorCoeff_ballHardyEvalFun {n : ℕ} (f : BallHardySpace n) (α : Fin n → ℕ) :
    Complex.ballTaylorCoeff (ballHardyEvalFun f) α =
      ballHardySeq f α / (√(ballHardyWeight n α) : ℂ) := by
  have hc := summable_norm_sq_mul_monomialWeight_zero_of_ballHardyWeight
    (summable_ballHardyCoeff_sq f)
  rw [← (Complex.differentiableOn_tsum_of_summable_mul_monomialWeight neg_one_lt_zero hc).2.2.1 α]
  exact Complex.ballTaylorCoeff_congr
    (fun z hz ↦ ballHardyEvalFun_eq_tsum f (by simpa [Complex.unitBall_def] using hz)) α

/-- Canonical scalar `RKHS` instance on `BallHardySpace n` over `Complex.unitBall n`. -/
noncomputable instance instRKHSBallHardySpace (n : ℕ) :
    RKHS ℂ (BallHardySpace n) (Complex.unitBall n) ℂ where
  coeCLM := ContinuousLinearMap.pi fun z : Complex.unitBall n ↦
    innerSL ℂ (ballHardyKerVector z)
  coeCLM_injective := fun f₁ f₂ heq ↦ by
    apply lp.ext
    ext α
    have heval : EqOn (ballHardyEvalFun f₁) (ballHardyEvalFun f₂)
        (ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
      intro z hz
      have hz' : z ∈ Complex.unitBall n := by simpa [Complex.unitBall_def] using hz
      rw [ballHardyEvalFun_of_mem_unitBall f₁ hz', ballHardyEvalFun_of_mem_unitBall f₂ hz']
      exact congrFun heq ⟨z, hz'⟩
    have htc := Complex.ballTaylorCoeff_congr heval α
    rw [ballTaylorCoeff_ballHardyEvalFun, ballTaylorCoeff_ballHardyEvalFun] at htc
    exact (div_left_inj₀ (sqrt_ballHardyWeight_ne_zero α)).mp htc

/-- Pointwise evaluation of `f : BallHardySpace n` at `z : Complex.unitBall n` equals
`ballHardyEvalFun f z.1`. -/
@[simp, grind =]
theorem ballHardySpace_coe_apply {n : ℕ} (f : BallHardySpace n) (z : Complex.unitBall n) :
    (f : Complex.unitBall n → ℂ) z = ballHardyEvalFun f z.1 := by
  change ⟪ballHardyKerVector z, f⟫_ℂ = ballHardyEvalFun f z.1
  rw [ballHardyEvalFun_of_mem_unitBall f z.2]

/-- The abstract reproducing kernel vector `RKHS.kerFun (BallHardySpace n) z 1` coincides with
`ballHardyKerVector z`. -/
@[simp, grind =]
theorem ballHardySpace_kerFun_one {n : ℕ} (z : Complex.unitBall n) :
    RKHS.kerFun (BallHardySpace n) z 1 = ballHardyKerVector z := by
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one]
  rfl

/-- Exact reproducing kernel identity for `BallHardySpace n`:
`RKHS.kernel (BallHardySpace n) z w 1 = ballSzegoKernel n z w` (`bddCO.tex:666`). -/
@[simp, grind =]
theorem ballHardySpace_kernel_apply_one (n : ℕ) (z w : Complex.unitBall n) :
    RKHS.kernel (BallHardySpace n) z w 1 = ballSzegoKernel n z w := by
  rw [← RKHS.kerFun_apply, ballHardySpace_kerFun_one, ballHardySpace_coe_apply,
    ballHardyEvalFun_eq_tsum _ z.2, ← tsum_monomial_div_ballHardyWeight_eq_ballSzegoKernel n z w]
  refine tsum_congr fun α ↦ ?_
  change (starRingEnd ℂ (∏ i, w.1 i ^ α i) / (√(ballHardyWeight n α) : ℂ) /
      (√(ballHardyWeight n α) : ℂ)) * ∏ i, z.1 i ^ α i = _
  rw [div_div, ← sq, sqrt_ballHardyWeight_sq α, div_eq_mul_inv, ← Complex.ofReal_inv]
  ring

/-- Evaluation of `f : BallHardySpace n` at the origin `⟨0, Complex.zero_mem_unitBall n⟩` recovers
the `0`-th `ℓ²` coefficient `ballHardySeq f 0`. -/
@[grind =]
theorem ballHardySpace_eval_zero (n : ℕ) (f : BallHardySpace n) :
    RKHS.eval (BallHardySpace n) ⟨0, Complex.zero_mem_unitBall n⟩ f = ballHardySeq f 0 := by
  rw [RKHS.eval_apply, ballHardySpace_coe_apply]
  have htc := ballTaylorCoeff_ballHardyEvalFun f 0
  rw [Complex.ballTaylorCoeff_zero_index, ballHardyWeight_zero, Real.sqrt_one, Complex.ofReal_one,
    div_one] at htc
  exact htc

/-! ### Section 4: Bounded Holomorphic Functions on `Complex.unitBall n` are Multipliers -/

/-- Construct an element of `BallHardySpace n` from a square-summable weighted Taylor sequence. -/
private noncomputable def ballHardyOfTaylor {n : ℕ} (c : (Fin n → ℕ) → ℂ)
    (hc : Summable (fun α : Fin n → ℕ ↦ ‖c α‖ ^ 2 * ballHardyWeight n α)) :
    BallHardySpace n :=
  ⟨fun α ↦ (√(ballHardyWeight n α) : ℂ) * c α, by
    change Memℓp _ 2
    rw [ballHardy_memℓp_two_iff]
    have heq : (fun α : Fin n → ℕ ↦ ‖(√(ballHardyWeight n α) : ℂ) * c α‖ ^ 2) =
        fun α : Fin n → ℕ ↦ ‖c α‖ ^ 2 * ballHardyWeight n α := by
      funext α
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (ballHardyWeight_pos n α).le, mul_comm]
    rw [heq]
    exact hc⟩

private lemma norm_sq_ballHardyOfTaylor {n : ℕ} (c : (Fin n → ℕ) → ℂ)
    (hc : Summable (fun α : Fin n → ℕ ↦ ‖c α‖ ^ 2 * ballHardyWeight n α)) :
    ‖ballHardyOfTaylor c hc‖ ^ 2 =
      ∑' α : Fin n → ℕ, ‖c α‖ ^ 2 * ballHardyWeight n α := by
  rw [ballHardy_norm_sq_eq_tsum]
  refine tsum_congr fun α ↦ ?_
  change ‖(√(ballHardyWeight n α) : ℂ) * c α‖ ^ 2 = _
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (ballHardyWeight_pos n α).le, mul_comm]

private lemma ballHardyOfTaylor_apply {n : ℕ} (c : (Fin n → ℕ) → ℂ)
    (hc : Summable (fun α : Fin n → ℕ ↦ ‖c α‖ ^ 2 * ballHardyWeight n α))
    (z : Complex.unitBall n) :
    (ballHardyOfTaylor c hc : Complex.unitBall n → ℂ) z =
      ∑' α : Fin n → ℕ, c α * ∏ i, z.1 i ^ α i := by
  rw [ballHardySpace_coe_apply, ballHardyEvalFun_eq_tsum _ z.2]
  refine tsum_congr fun α ↦ ?_
  change ((√(ballHardyWeight n α) : ℂ) * c α /
      (√(ballHardyWeight n α) : ℂ)) * ∏ i, z.1 i ^ α i = _
  rw [mul_div_cancel_left₀ _ (sqrt_ballHardyWeight_ne_zero α)]

/-- Every bounded holomorphic function `ψ` on `Complex.unitBall n` satisfying `‖ψ z‖ ≤ C`
(with `0 ≤ C`) is a pointwise multiplier of `BallHardySpace n` with operator norm
`‖RKHS.multiplierOp (BallHardySpace n) hmult‖ ≤ C` (`bddCO.tex:676-680`). -/
theorem isMultiplier_ballHardySpace_of_bounded_holomorphic
    {n : ℕ} {ψ : EuclideanSpace ℂ (Fin n) → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hψ_diff : DifferentiableOn ℂ ψ (Complex.unitBall n))
    (hψ_bdd : ∀ z ∈ Complex.unitBall n, ‖ψ z‖ ≤ C) :
    ∃ hmult : RKHS.IsMultiplier (BallHardySpace n) (fun z : Complex.unitBall n ↦ ψ z),
      ‖RKHS.multiplierOp (BallHardySpace n) hmult‖ ≤ C := by
  have hψ_ball : DifferentiableOn ℂ ψ (ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
    simpa only [← Complex.unitBall_def] using hψ_diff
  have hpoint : ∀ f : BallHardySpace n,
      ∃ g : BallHardySpace n,
        (∀ z : Complex.unitBall n, (g : Complex.unitBall n → ℂ) z = ψ z.1 * f z) ∧
          ‖g‖ ≤ C * ‖f‖ := by
    intro f
    let F : EuclideanSpace ℂ (Fin n) → ℂ := ballHardyEvalFun f
    let G : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦ ψ z * F z
    have hF_ball : DifferentiableOn ℂ F (ball (0 : EuclideanSpace ℂ (Fin n)) 1) := by
      simpa only [← Complex.unitBall_def] using differentiableOn_ballHardyEvalFun f
    have hG_ball : DifferentiableOn ℂ G (ball (0 : EuclideanSpace ℂ (Fin n)) 1) :=
      hψ_ball.mul hF_ball
    have hF_sum : Summable (fun α : Fin n → ℕ ↦
        ‖Complex.ballTaylorCoeff F α‖ ^ 2 * ballHardyWeight n α) := by
      have heq : (fun α : Fin n → ℕ ↦ ‖Complex.ballTaylorCoeff F α‖ ^ 2 * ballHardyWeight n α) =
          fun α : Fin n → ℕ ↦
            ‖ballHardySeq f α / (√(ballHardyWeight n α) : ℂ)‖ ^ 2 * ballHardyWeight n α := by
        funext α
        rw [ballTaylorCoeff_ballHardyEvalFun]
      rw [heq]
      exact summable_ballHardyCoeff_sq f
    have hF_tsum : (∑' α : Fin n → ℕ,
        ‖Complex.ballTaylorCoeff F α‖ ^ 2 * ballHardyWeight n α) = ‖f‖ ^ 2 := by
      rw [ballHardy_norm_sq_eq_tsum f]
      refine tsum_congr fun α ↦ ?_
      have hw := ballHardyWeight_pos n α
      rw [ballTaylorCoeff_ballHardyEvalFun, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow, Real.sq_sqrt hw.le,
        div_mul_cancel₀ _ hw.ne']
    have hS_bound_s : ∀ (S : Finset (Fin n → ℕ)) {s : ℝ} (hs : -1 < s),
        ∑ α ∈ S, ‖Complex.ballTaylorCoeff G α‖ ^ 2 *
          (Complex.monomialWeight n s α / Complex.monomialWeight n s 0) ≤ C ^ 2 * ‖f‖ ^ 2 := by
      intro S s hs
      have hw0_pos : 0 < Complex.monomialWeight n s 0 := Complex.monomialWeight_pos hs 0
      have hlintegral_le :
          ∫⁻ z, ‖G z‖ₑ ^ 2 ∂Complex.weightedBallMeasure n s ≤
            ENNReal.ofReal (C ^ 2) * ∫⁻ z, ‖F z‖ₑ ^ 2 ∂Complex.weightedBallMeasure n s := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae
          ((Complex.ae_mem_ball_weightedBallMeasure n s).mono fun z hz ↦ ?_)
        have hz' : z ∈ Complex.unitBall n := by simpa [Complex.unitBall_def] using hz
        have hle : ‖G z‖ ^ 2 ≤ C ^ 2 * ‖F z‖ ^ 2 := by
          dsimp only [G]
          rw [norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (hψ_bdd z hz') 2) (sq_nonneg _)
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ofReal_norm,
          ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg C)]
        exact ENNReal.ofReal_le_ofReal hle
      rw [Complex.lintegral_norm_sq_weightedBallMeasure_eq_tsum hs hG_ball,
        Complex.lintegral_norm_sq_weightedBallMeasure_eq_tsum hs hF_ball] at hlintegral_le
      have hterm_eq : ∀ (H : EuclideanSpace ℂ (Fin n) → ℂ) (α : Fin n → ℕ),
          ‖Complex.ballTaylorCoeff H α‖ₑ ^ 2 * ENNReal.ofReal (Complex.monomialWeight n s α) =
            ENNReal.ofReal (‖Complex.ballTaylorCoeff H α‖ ^ 2 * Complex.monomialWeight n s α) := by
        intro H α
        rw [ENNReal.ofReal_mul (sq_nonneg _), ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
      simp_rw [hterm_eq] at hlintegral_le
      have hF_le : (∑' α : Fin n → ℕ,
            ENNReal.ofReal (‖Complex.ballTaylorCoeff F α‖ ^ 2 * Complex.monomialWeight n s α)) ≤
          ENNReal.ofReal (Complex.monomialWeight n s 0 * ‖f‖ ^ 2) := by
        have hF_s_sum : Summable (fun α : Fin n → ℕ ↦
            Complex.monomialWeight n s 0 *
              (‖Complex.ballTaylorCoeff F α‖ ^ 2 * ballHardyWeight n α)) :=
          hF_sum.mul_left (Complex.monomialWeight n s 0)
        calc (∑' α : Fin n → ℕ,
              ENNReal.ofReal (‖Complex.ballTaylorCoeff F α‖ ^ 2 * Complex.monomialWeight n s α))
            ≤ ∑' α : Fin n → ℕ, ENNReal.ofReal (Complex.monomialWeight n s 0 *
                (‖Complex.ballTaylorCoeff F α‖ ^ 2 * ballHardyWeight n α)) := by
              refine tsum_le_tsum fun α ↦ ENNReal.ofReal_le_ofReal ?_
              have hle := (div_le_iff₀ hw0_pos).mp
                (monomialWeight_div_zero_le_ballHardyWeight n hs α)
              nlinarith [sq_nonneg ‖Complex.ballTaylorCoeff F α‖]
          _ = ENNReal.ofReal (Complex.monomialWeight n s 0 * ‖f‖ ^ 2) := by
              rw [← ENNReal.ofReal_tsum_of_nonneg
                (fun α ↦ mul_nonneg hw0_pos.le
                  (mul_nonneg (sq_nonneg _) (ballHardyWeight_pos n α).le))
                hF_s_sum, tsum_mul_left, hF_tsum]
      have hS_ennreal :
          ENNReal.ofReal (∑ α ∈ S,
              ‖Complex.ballTaylorCoeff G α‖ ^ 2 * Complex.monomialWeight n s α) ≤
            ENNReal.ofReal (C ^ 2 * (Complex.monomialWeight n s 0 * ‖f‖ ^ 2)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun α _ ↦
            mul_nonneg (sq_nonneg _) (Complex.monomialWeight_pos hs α).le,
          ENNReal.ofReal_mul (sq_nonneg C)]
        exact (sum_le_tsum S).trans
          (hlintegral_le.trans (by gcongr))
      have hS_real :
          ∑ α ∈ S, ‖Complex.ballTaylorCoeff G α‖ ^ 2 * Complex.monomialWeight n s α ≤
            C ^ 2 * (Complex.monomialWeight n s 0 * ‖f‖ ^ 2) :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hS_ennreal
      have hdiv :
          ∑ α ∈ S, ‖Complex.ballTaylorCoeff G α‖ ^ 2 *
              (Complex.monomialWeight n s α / Complex.monomialWeight n s 0) =
            (∑ α ∈ S, ‖Complex.ballTaylorCoeff G α‖ ^ 2 * Complex.monomialWeight n s α) /
              Complex.monomialWeight n s 0 := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun α _ ↦ (mul_div_assoc _ _ _).symm
      rw [hdiv, div_le_iff₀ hw0_pos]
      linarith
    have hS_bound : ∀ S : Finset (Fin n → ℕ),
        ∑ α ∈ S, ‖Complex.ballTaylorCoeff G α‖ ^ 2 * ballHardyWeight n α ≤ C ^ 2 * ‖f‖ ^ 2 := by
      intro S
      have htend : Tendsto
          (fun k : ℕ ↦ ∑ α ∈ S, ‖Complex.ballTaylorCoeff G α‖ ^ 2 *
            (Complex.monomialWeight n (-1 + 1 / ((k : ℝ) + 2)) α /
              Complex.monomialWeight n (-1 + 1 / ((k : ℝ) + 2)) 0))
          atTop
          (𝓝 (∑ α ∈ S, ‖Complex.ballTaylorCoeff G α‖ ^ 2 * ballHardyWeight n α)) :=
        tendsto_finset_sum_aux S _ _ fun α _ ↦
          (tendsto_monomialWeight_div_zero_ballHardyWeight n α).const_mul _
      refine le_of_tendsto_of_tendsto htend tendsto_const_nhds
        (Filter.Eventually.of_forall fun k ↦ hS_bound_s S ?_)
      have : 0 < 1 / ((k : ℝ) + 2) := by positivity
      linarith
    have hG_sum : Summable (fun α : Fin n → ℕ ↦
        ‖Complex.ballTaylorCoeff G α‖ ^ 2 * ballHardyWeight n α) :=
      summable_of_sum_le
        (fun α ↦ mul_nonneg (sq_nonneg _) (ballHardyWeight_pos n α).le) hS_bound
    let g : BallHardySpace n := ballHardyOfTaylor (Complex.ballTaylorCoeff G) hG_sum
    refine ⟨g, fun z ↦ ?_, ?_⟩
    · rw [ballHardyOfTaylor_apply]
      have hz_ball : z.1 ∈ ball (0 : EuclideanSpace ℂ (Fin n)) 1 := by
        simpa [Complex.unitBall_def] using z.2
      rw [(Complex.hasSum_ballTaylorCoeff hG_ball hz_ball).tsum_eq]
      dsimp only [G, F]
      rw [ballHardySpace_coe_apply]
    · have hsq : ‖g‖ ^ 2 ≤ (C * ‖f‖) ^ 2 := by
        rw [norm_sq_ballHardyOfTaylor, mul_pow]
        exact hG_sum.tsum_le_of_sum_le hS_bound
      exact (sq_le_sq₀ (norm_nonneg g) (mul_nonneg hC (norm_nonneg f))).mp hsq
  have hmult : RKHS.IsMultiplier (BallHardySpace n) (fun z : Complex.unitBall n ↦ ψ z) :=
    (RKHS.isMultiplier_def (BallHardySpace n) _).mpr fun f ↦
      ⟨(hpoint f).choose, (hpoint f).choose_spec.1⟩
  refine ⟨hmult, ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦ ?_⟩
  obtain ⟨g, hg_eval, hg_norm⟩ := hpoint f
  have heq : RKHS.multiplierOp (BallHardySpace n) hmult f = g := by
    refine RKHS.ext fun z ↦ ?_
    rw [RKHS.multiplierOp_apply_eval, hg_eval z]
  rwa [heq]

/-! ### Section 5: Corollary 4.2 on Analytic Maps $\varphi : \mathbb{B}^n \to \mathbb{D}$ -/

/-- An analytic map `φ : 𝔹^n → 𝔻` from the open unit ball `Complex.unitBall n` in `ℂ^n` to the
open unit disc `Metric.ball (0 : ℂ) 1` (`bddCO.tex:660-661`). -/
structure IsBallToDiscMap (n : ℕ) (φ : EuclideanSpace ℂ (Fin n) → ℂ) : Prop where
  /-- `φ` is complex differentiable on `Complex.unitBall n`. -/
  differentiableOn : DifferentiableOn ℂ φ (Complex.unitBall n)
  /-- `φ` maps `Complex.unitBall n` into `Metric.ball (0 : ℂ) 1`. -/
  mapsTo : Set.MapsTo φ (Complex.unitBall n) (Metric.ball (0 : ℂ) 1)

/-- For an analytic map `φ : 𝔹^n → 𝔻` and `z ∈ 𝔹^n`, `‖φ z‖ < 1`. -/
theorem IsBallToDiscMap.norm_apply_lt_one {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℂ}
    (hφ : IsBallToDiscMap n φ) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Complex.unitBall n) :
    ‖φ z‖ < 1 :=
  mem_ball_zero_iff.mp (hφ.mapsTo hz)

/-- For an analytic map `φ : 𝔹^n → 𝔻` and `z ∈ 𝔹^n`, `‖φ z‖ ≤ 1`. -/
theorem IsBallToDiscMap.norm_apply_le_one {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℂ}
    (hφ : IsBallToDiscMap n φ) {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Complex.unitBall n) :
    ‖φ z‖ ≤ 1 :=
  (hφ.norm_apply_lt_one hz).le

/-- For an analytic map `φ : 𝔹^n → 𝔻`, `‖φ 0‖ < 1`. -/
theorem IsBallToDiscMap.norm_zero_lt_one {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℂ}
    (hφ : IsBallToDiscMap n φ) : ‖φ 0‖ < 1 :=
  hφ.norm_apply_lt_one (Complex.zero_mem_unitBall n)

/-- For an analytic map `φ : 𝔹^n → 𝔻`, `0 < 1 - ‖φ 0‖`. -/
theorem IsBallToDiscMap.one_sub_norm_zero_pos {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℂ}
    (hφ : IsBallToDiscMap n φ) : 0 < 1 - ‖φ 0‖ :=
  sub_pos.mpr hφ.norm_zero_lt_one

/-- For an analytic map `φ : 𝔹^n → 𝔻`, `0 < 1 - ‖φ 0‖ ^ 2`. -/
theorem IsBallToDiscMap.one_sub_norm_zero_sq_pos {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℂ}
    (hφ : IsBallToDiscMap n φ) : 0 < 1 - ‖φ 0‖ ^ 2 := by
  have hlt := hφ.norm_zero_lt_one
  have hnn := norm_nonneg (φ 0)
  nlinarith

/-- Lower bound `1 - ‖φ 0‖ ≤ ‖1 - conj (φ 0) * φ z‖` on `Complex.unitBall n`. -/
theorem IsBallToDiscMap.one_sub_norm_zero_le_norm_one_sub_conj_mul
    {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : IsBallToDiscMap n φ)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Complex.unitBall n) :
    1 - ‖φ 0‖ ≤ ‖1 - starRingEnd ℂ (φ 0) * φ z‖ := by
  have h1 : 1 - ‖φ 0‖ ≤ 1 - ‖starRingEnd ℂ (φ 0) * φ z‖ := by
    rw [norm_mul, Complex.norm_conj]
    have hle := mul_le_of_le_one_right (norm_nonneg (φ 0)) (hφ.norm_apply_le_one hz)
    linarith
  have h2 : 1 - ‖starRingEnd ℂ (φ 0) * φ z‖ ≤ ‖(1 : ℂ) - starRingEnd ℂ (φ 0) * φ z‖ := by
    simpa only [norm_one] using norm_sub_norm_le (1 : ℂ) (starRingEnd ℂ (φ 0) * φ z)
  exact h1.trans h2

/-- For an analytic map `φ : 𝔹^n → 𝔻` and `z ∈ 𝔹^n`, `1 - conj (φ 0) * φ z ≠ 0`. -/
theorem IsBallToDiscMap.one_sub_conj_mul_ne_zero
    {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : IsBallToDiscMap n φ)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Complex.unitBall n) :
    1 - starRingEnd ℂ (φ 0) * φ z ≠ 0 := by
  intro h0
  have hle := hφ.one_sub_norm_zero_le_norm_one_sub_conj_mul hz
  rw [h0, norm_zero] at hle
  linarith [hφ.one_sub_norm_zero_pos]

/-- Pointwise norm estimate function
`z ↦ √(1 - ‖φ 0‖^2) / ‖1 - conj (φ 0) * φ z‖` on `𝔹^n` (`bddCO.tex:651, 678`). -/
noncomputable def ballNewNormEstimateFun (n : ℕ) (φ : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) : ℝ :=
  Real.sqrt (1 - ‖φ 0‖ ^ 2) / ‖1 - starRingEnd ℂ (φ 0) * φ z‖

/-- Definitional equation for `ballNewNormEstimateFun`. -/
theorem ballNewNormEstimateFun_def (n : ℕ) (φ : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    ballNewNormEstimateFun n φ z =
      Real.sqrt (1 - ‖φ 0‖ ^ 2) / ‖1 - starRingEnd ℂ (φ 0) * φ z‖ := by
  rfl

/-- Evaluation of `ballNewNormEstimateFun`. -/
@[simp, grind =]
theorem ballNewNormEstimateFun_apply (n : ℕ) (φ : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) :
    ballNewNormEstimateFun n φ z =
      Real.sqrt (1 - ‖φ 0‖ ^ 2) / ‖1 - starRingEnd ℂ (φ 0) * φ z‖ := by
  rfl

/-- Supremum norm estimate
`sup_{z ∈ 𝔹^n} √(1 - ‖φ 0‖^2) / ‖1 - conj (φ 0) * φ z‖`
for the composition operator `C_φ : H^2(𝔻) → H^2(𝔹^n)` (`bddCO.tex:651, 678-680`). -/
noncomputable def ballNewNormEstimate (n : ℕ) (φ : EuclideanSpace ℂ (Fin n) → ℂ) : ℝ :=
  sSup (ballNewNormEstimateFun n φ '' Complex.unitBall n)

/-- Definitional equation for `ballNewNormEstimate`. -/
theorem ballNewNormEstimate_def (n : ℕ) (φ : EuclideanSpace ℂ (Fin n) → ℂ) :
    ballNewNormEstimate n φ = sSup (ballNewNormEstimateFun n φ '' Complex.unitBall n) := by
  rfl

/-- For an analytic map `φ : 𝔹^n → 𝔻`, the image `ballNewNormEstimateFun n φ '' Complex.unitBall n`
is bounded above. -/
theorem IsBallToDiscMap.bddAbove_ballNewNormEstimateFun
    {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : IsBallToDiscMap n φ) :
    BddAbove (ballNewNormEstimateFun n φ '' Complex.unitBall n) := by
  refine ⟨Real.sqrt (1 - ‖φ 0‖ ^ 2) / (1 - ‖φ 0‖), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [ballNewNormEstimateFun_apply]
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hφ.one_sub_norm_zero_pos
    (hφ.one_sub_norm_zero_le_norm_one_sub_conj_mul hz)

/-- For an analytic map `φ : 𝔹^n → 𝔻` and `z ∈ 𝔹^n`,
`ballNewNormEstimateFun n φ z ≤ ballNewNormEstimate n φ`. -/
theorem IsBallToDiscMap.ballNewNormEstimateFun_le_ballNewNormEstimate
    {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : IsBallToDiscMap n φ)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Complex.unitBall n) :
    ballNewNormEstimateFun n φ z ≤ ballNewNormEstimate n φ :=
  le_csSup hφ.bddAbove_ballNewNormEstimateFun ⟨z, hz, rfl⟩

/-- For an analytic map `φ : 𝔹^n → 𝔻`, `0 ≤ ballNewNormEstimate n φ`. -/
theorem IsBallToDiscMap.ballNewNormEstimate_nonneg
    {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : IsBallToDiscMap n φ) :
    0 ≤ ballNewNormEstimate n φ := by
  have h0 : 0 ≤ ballNewNormEstimateFun n φ 0 := by
    rw [ballNewNormEstimateFun_apply]
    positivity
  exact h0.trans (hφ.ballNewNormEstimateFun_le_ballNewNormEstimate (Complex.zero_mem_unitBall n))

/-- Explicit formula for the quotient kernel `rkhsQuotientKernel` of `TauCeti.HardySpace` and
`BallHardySpace n` along an analytic map `φ : 𝔹^n → 𝔻` (`bddCO.tex:673-674`):
`k(z, w) = (1 - φ(z) * conj (φ(w))) * ballSzegoKernel n z w`. -/
theorem rkhsQuotientKernel_ballHardySpace_eq
    {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : IsBallToDiscMap n φ)
    (z w : Complex.unitBall n) :
    rkhsQuotientKernel TauCeti.HardySpace (BallHardySpace n)
      (hφ.mapsTo.restrict φ (Complex.unitBall n) (Metric.ball (0 : ℂ) 1)) z w =
      (1 - φ z.1 * starRingEnd ℂ (φ w.1)) * ballSzegoKernel n z w := by
  rw [rkhsQuotientKernel_apply, ballHardySpace_kernel_apply_one,
    TauCeti.HardySpace.kernel_apply_one, div_inv_eq_mul, mul_comm (ballSzegoKernel n z w),
    mul_comm (starRingEnd ℂ _)]
  rfl

/-- Evaluation of the quotient kernel `k(z, 0)` at the origin `0 ∈ 𝔹^n` (`bddCO.tex:678`):
`k(z, 0) = 1 - conj (φ 0) * φ z`. -/
@[grind =]
theorem rkhsQuotientKernel_ballHardySpace_zero_right
    {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : IsBallToDiscMap n φ)
    (z : Complex.unitBall n) :
    rkhsQuotientKernel TauCeti.HardySpace (BallHardySpace n)
      (hφ.mapsTo.restrict φ (Complex.unitBall n) (Metric.ball (0 : ℂ) 1))
      z ⟨0, Complex.zero_mem_unitBall n⟩ =
      1 - starRingEnd ℂ (φ 0) * φ z.1 := by
  rw [rkhsQuotientKernel_ballHardySpace_eq hφ, ballSzegoKernel_zero_right, mul_one, mul_comm]

/-- Diagonal evaluation `k(0, 0) = 1 - ‖φ 0‖^2` at the origin `0 ∈ 𝔹^n` (`bddCO.tex:651, 674`). -/
@[grind =]
theorem rkhsQuotientKernel_ballHardySpace_zero_zero
    {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : IsBallToDiscMap n φ) :
    rkhsQuotientKernel TauCeti.HardySpace (BallHardySpace n)
      (hφ.mapsTo.restrict φ (Complex.unitBall n) (Metric.ball (0 : ℂ) 1))
      ⟨0, Complex.zero_mem_unitBall n⟩ ⟨0, Complex.zero_mem_unitBall n⟩ =
      ((1 - ‖φ 0‖ ^ 2 : ℝ) : ℂ) := by
  rw [rkhsQuotientKernel_ballHardySpace_zero_right hφ]
  have hmul : starRingEnd ℂ (φ 0) * φ 0 = ((‖φ 0‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj']
    norm_cast
  rw [hmul, Complex.ofReal_sub, Complex.ofReal_one]

/-- **Quotient Kernel Positivity in Corollary 4.2** (`bddCO.tex:674-676`):
For any analytic map `φ : 𝔹^n → 𝔻`, the quotient kernel
`k(z, w) = (1 - φ(z)\overline{φ(w)}) / (1 - ⟪w, z⟫_ℂ)^n` is positive semi-definite on `𝔹^n`. -/
theorem isPosSemidefKernel_ballQuotientKernel {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℂ}
    (hφ : IsBallToDiscMap n φ) :
    IsPosSemidefKernel
      (rkhsQuotientKernel TauCeti.HardySpace (BallHardySpace n)
        (hφ.mapsTo.restrict φ (Complex.unitBall n) (Metric.ball (0 : ℂ) 1))) := by
  obtain ⟨hmult, hnorm⟩ := isMultiplier_ballHardySpace_of_bounded_holomorphic zero_le_one
    hφ.differentiableOn (fun z hz ↦ hφ.norm_apply_le_one hz)
  have hpos := (isMultiplier_and_norm_le_iff_isPosSemidefKernel
    (H := BallHardySpace n) (fun z : Complex.unitBall n ↦ φ z.1) zero_le_one).mp ⟨hmult, hnorm⟩
  refine hpos.congr fun z w ↦ ?_
  rw [rkhsQuotientKernel_ballHardySpace_eq hφ, ballHardySpace_kernel_apply_one]
  norm_num

/-- For any analytic map `φ : 𝔹^n → 𝔻`, the reciprocal quotient kernel slice
`z ↦ (k(z, 0))⁻¹ = (1 - conj (φ 0) * φ z)⁻¹` is a multiplier of `BallHardySpace n` with operator
norm `≤ ballNewNormEstimate n φ / √(1 - ‖φ 0‖^2)` (`bddCO.tex:676-680`). -/
theorem isMultiplier_ballHardySpace_inv_one_sub_conj_mul
    {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : IsBallToDiscMap n φ) :
    ∃ hmult : RKHS.IsMultiplier (BallHardySpace n)
        (fun z : Complex.unitBall n ↦
          (rkhsQuotientKernel TauCeti.HardySpace (BallHardySpace n)
            (hφ.mapsTo.restrict φ (Complex.unitBall n) (Metric.ball (0 : ℂ) 1))
            z ⟨0, Complex.zero_mem_unitBall n⟩)⁻¹),
      ‖RKHS.multiplierOp (BallHardySpace n) hmult‖ ≤
        ballNewNormEstimate n φ / Real.sqrt (1 - ‖φ 0‖ ^ 2) := by
  let ψ : EuclideanSpace ℂ (Fin n) → ℂ := fun z ↦ (1 - starRingEnd ℂ (φ 0) * φ z)⁻¹
  have hsqrt_pos : 0 < Real.sqrt (1 - ‖φ 0‖ ^ 2) :=
    Real.sqrt_pos.mpr hφ.one_sub_norm_zero_sq_pos
  have hC : 0 ≤ ballNewNormEstimate n φ / Real.sqrt (1 - ‖φ 0‖ ^ 2) :=
    div_nonneg hφ.ballNewNormEstimate_nonneg hsqrt_pos.le
  have hψ_diff : DifferentiableOn ℂ ψ (Complex.unitBall n) := by
    refine DifferentiableOn.inv ?_ fun z hz ↦ hφ.one_sub_conj_mul_ne_zero hz
    exact (differentiableOn_const (1 : ℂ)).sub (hφ.differentiableOn.const_mul _)
  have hψ_bdd : ∀ z ∈ Complex.unitBall n,
      ‖ψ z‖ ≤ ballNewNormEstimate n φ / Real.sqrt (1 - ‖φ 0‖ ^ 2) := by
    intro z hz
    dsimp only [ψ]
    rw [norm_inv, le_div_iff₀ hsqrt_pos, mul_comm, ← div_eq_mul_inv,
      ← ballNewNormEstimateFun_apply]
    exact hφ.ballNewNormEstimateFun_le_ballNewNormEstimate hz
  obtain ⟨hmult₀, hnorm₀⟩ :=
    isMultiplier_ballHardySpace_of_bounded_holomorphic hC hψ_diff hψ_bdd
  have hmult : RKHS.IsMultiplier (BallHardySpace n)
      (fun z : Complex.unitBall n ↦
        (rkhsQuotientKernel TauCeti.HardySpace (BallHardySpace n)
          (hφ.mapsTo.restrict φ (Complex.unitBall n) (Metric.ball (0 : ℂ) 1))
          z ⟨0, Complex.zero_mem_unitBall n⟩)⁻¹) := by
    rw [RKHS.isMultiplier_def] at hmult₀ ⊢
    intro f
    obtain ⟨g, hg⟩ := hmult₀ f
    refine ⟨g, fun z ↦ ?_⟩
    rw [hg z, rkhsQuotientKernel_ballHardySpace_zero_right hφ]
  have heq : RKHS.multiplierOp (BallHardySpace n) hmult =
      RKHS.multiplierOp (BallHardySpace n) hmult₀ := by
    refine RKHS.multiplierOp_congr hmult hmult₀ fun z ↦ ?_
    rw [rkhsQuotientKernel_ballHardySpace_zero_right hφ]
  refine ⟨hmult, ?_⟩
  rwa [heq]

/-- **Corollary 4.2 (Multiplier Norm Formulation)** (`bddCO.tex:660-681`):
For any analytic map `φ : 𝔹^n → 𝔻`, the composition operator
`C_φ : H^2(𝔻) →L[ℂ] H^2(𝔹^n)` is bounded and satisfies
`‖C_φ‖ ≤ √(1 - ‖φ 0‖^2) * ‖M_{(1 - conj (φ 0) * φ)⁻¹}‖`. -/
theorem ballHardy_compositionOp_bounded_and_norm_le_mul_multiplierOp
    {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : IsBallToDiscMap n φ) :
    let φ_ball := hφ.mapsTo.restrict φ (Complex.unitBall n) (Metric.ball (0 : ℂ) 1)
    ∃ (hcomp : IsRKHSCompositionBounded TauCeti.HardySpace (BallHardySpace n) φ_ball)
      (hmult : RKHS.IsMultiplier (BallHardySpace n)
        (fun z : Complex.unitBall n ↦
          (rkhsQuotientKernel TauCeti.HardySpace (BallHardySpace n) φ_ball
            z ⟨0, Complex.zero_mem_unitBall n⟩)⁻¹)),
      ‖rkhsCompositionOp TauCeti.HardySpace (BallHardySpace n) hcomp‖ ≤
        Real.sqrt (1 - ‖φ 0‖ ^ 2) * ‖RKHS.multiplierOp (BallHardySpace n) hmult‖ ∧
      ‖RKHS.multiplierOp (BallHardySpace n) hmult‖ ≤
        ballNewNormEstimate n φ / Real.sqrt (1 - ‖φ 0‖ ^ 2) := by
  intro φ_ball
  obtain ⟨hmult, hmult_le⟩ := isMultiplier_ballHardySpace_inv_one_sub_conj_mul hφ
  have hk₁_ne : ∀ z w : Complex.unitBall n,
      RKHS.kernel TauCeti.HardySpace (φ_ball z) (φ_ball w) 1 ≠ 0 := by
    intro z w
    rw [← szegoKernel_eq_hardy_kernel]
    exact szegoKernel_ne_zero (φ_ball z) (φ_ball w)
  have hk0_ne : ∀ z : Complex.unitBall n,
      rkhsQuotientKernel TauCeti.HardySpace (BallHardySpace n) φ_ball
        z ⟨0, Complex.zero_mem_unitBall n⟩ ≠ 0 := by
    intro z
    rw [rkhsQuotientKernel_ballHardySpace_zero_right hφ]
    exact hφ.one_sub_conj_mul_ne_zero z.2
  obtain ⟨hcomp, hcomp_le⟩ := rkhsCompositionOp_bounded_and_norm_le_of_quotientKernel
    φ_ball ⟨0, Complex.zero_mem_unitBall n⟩ (isPosSemidefKernel_ballQuotientKernel hφ)
    hk₁_ne hk0_ne hmult
  rw [rkhsQuotientKernel_ballHardySpace_zero_zero hφ, Complex.ofReal_re] at hcomp_le
  exact ⟨hcomp, hmult, hcomp_le, hmult_le⟩

/-- **Corollary 4.2** (`bddCO.tex:660-681`):
For any analytic map `φ : 𝔹^n → 𝔻`, the composition operator
`C_φ : H^2(𝔻) →L[ℂ] H^2(𝔹^n)` is bounded and its operator norm is bounded above by
`ballNewNormEstimate n φ = sup_{z ∈ 𝔹^n} √(1 - ‖φ 0‖^2) / ‖1 - conj (φ 0) * φ z‖`. -/
theorem ballHardy_compositionOp_bounded_and_norm_le
    {n : ℕ} {φ : EuclideanSpace ℂ (Fin n) → ℂ} (hφ : IsBallToDiscMap n φ) :
    ∃ hcomp : IsRKHSCompositionBounded TauCeti.HardySpace (BallHardySpace n)
        (hφ.mapsTo.restrict φ (Complex.unitBall n) (Metric.ball (0 : ℂ) 1)),
      ‖rkhsCompositionOp TauCeti.HardySpace (BallHardySpace n) hcomp‖ ≤
        ballNewNormEstimate n φ := by
  obtain ⟨hcomp, hmult, hcomp_le, hmult_le⟩ :=
    ballHardy_compositionOp_bounded_and_norm_le_mul_multiplierOp hφ
  have hsqrt_pos : 0 < Real.sqrt (1 - ‖φ 0‖ ^ 2) :=
    Real.sqrt_pos.mpr hφ.one_sub_norm_zero_sq_pos
  refine ⟨hcomp, hcomp_le.trans ?_⟩
  calc Real.sqrt (1 - ‖φ 0‖ ^ 2) * ‖RKHS.multiplierOp (BallHardySpace n) hmult‖
      ≤ Real.sqrt (1 - ‖φ 0‖ ^ 2) *
          (ballNewNormEstimate n φ / Real.sqrt (1 - ‖φ 0‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hmult_le hsqrt_pos.le
    _ = ballNewNormEstimate n φ := mul_div_cancel₀ _ hsqrt_pos.ne'

/-- Explicit non-constant map `z ↦ (1 + z 0) / 3` from `ℂ^2` to `ℂ` witnessing `IsBallToDiscMap 2`
and Corollary 4.2 on a higher-dimensional ball (`n = 2`). -/
noncomputable def ballCoordAddOneDivThree (z : EuclideanSpace ℂ (Fin 2)) : ℂ :=
  (1 + z 0) / 3

/-- Definitional equation for `ballCoordAddOneDivThree`. -/
theorem ballCoordAddOneDivThree_def (z : EuclideanSpace ℂ (Fin 2)) :
    ballCoordAddOneDivThree z = (1 + z 0) / 3 := by
  rfl

/-- Evaluation of `ballCoordAddOneDivThree`. -/
@[simp, grind =]
theorem ballCoordAddOneDivThree_apply (z : EuclideanSpace ℂ (Fin 2)) :
    ballCoordAddOneDivThree z = (1 + z 0) / 3 := by
  rfl

/-- Value of `ballCoordAddOneDivThree` at `0 : EuclideanSpace ℂ (Fin 2)`. -/
@[grind =]
theorem ballCoordAddOneDivThree_zero :
    ballCoordAddOneDivThree 0 = 1 / 3 := by
  simp [ballCoordAddOneDivThree_apply]

/-- The map `ballCoordAddOneDivThree` is an analytic map `𝔹^2 → 𝔻`. -/
theorem isBallToDiscMap_ballCoordAddOneDivThree :
    IsBallToDiscMap 2 ballCoordAddOneDivThree := by
  refine ⟨?_, fun z hz ↦ ?_⟩
  · have hlin : Differentiable ℂ (fun z : EuclideanSpace ℂ (Fin 2) ↦ z 0) :=
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).differentiable
    have hfun : ballCoordAddOneDivThree =
        fun z : EuclideanSpace ℂ (Fin 2) ↦ (1 + z 0) * (3 : ℂ)⁻¹ := by
      ext z
      rw [ballCoordAddOneDivThree_apply, div_eq_mul_inv]
    rw [hfun]
    exact ((hlin.const_add (1 : ℂ)).mul_const ((3 : ℂ)⁻¹)).differentiableOn
  · have hz1 : ‖z‖ < 1 := by
      rw [Complex.unitBall_def, mem_ball_zero_iff] at hz
      exact hz
    have hz0 : ‖z 0‖ < 1 := (PiLp.norm_apply_le z 0).trans_lt hz1
    rw [mem_ball_zero_iff, ballCoordAddOneDivThree_apply, norm_div, Complex.norm_ofNat]
    have hnum : ‖(1 : ℂ) + z 0‖ < 2 :=
      (norm_add_le (1 : ℂ) (z 0)).trans_lt (by rw [norm_one]; linarith)
    linarith

/-- Exact nonzero evaluation `ballNewNormEstimate 2 ballCoordAddOneDivThree = 6 * √2 / 7`. -/
theorem ballNewNormEstimate_ballCoordAddOneDivThree :
    ballNewNormEstimate 2 ballCoordAddOneDivThree = 6 * Real.sqrt 2 / 7 := by
  have hsqrt : Real.sqrt (1 - ‖ballCoordAddOneDivThree 0‖ ^ 2) = 2 * Real.sqrt 2 / 3 := by
    rw [ballCoordAddOneDivThree_zero]
    have hnorm3 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
    rw [hnorm3]
    have hnum : (1 : ℝ) - (1 / 3) ^ 2 = (2 / 3) ^ 2 * 2 := by ring
    rw [hnum, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    ring
  have hden : ∀ z : EuclideanSpace ℂ (Fin 2),
      1 - starRingEnd ℂ (ballCoordAddOneDivThree 0) * ballCoordAddOneDivThree z =
        (8 / 9 : ℂ) - (1 / 9 : ℂ) * z 0 := by
    intro z
    rw [ballCoordAddOneDivThree_zero, ballCoordAddOneDivThree_apply]
    have hconj : starRingEnd ℂ (1 / 3 : ℂ) = 1 / 3 := by
      rw [show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    rw [hconj]
    ring
  have hle : ballNewNormEstimate 2 ballCoordAddOneDivThree ≤ 6 * Real.sqrt 2 / 7 := by
    rw [ballNewNormEstimate_def]
    refine csSup_le ⟨ballNewNormEstimateFun 2 ballCoordAddOneDivThree 0,
      ⟨0, Complex.zero_mem_unitBall 2, rfl⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [ballNewNormEstimateFun_apply, hsqrt, hden z]
    have hz1 : ‖z‖ < 1 := by
      rw [Complex.unitBall_def, mem_ball_zero_iff] at hz
      exact hz
    have hz0 : ‖z 0‖ < 1 := (PiLp.norm_apply_le z 0).trans_lt hz1
    have hlow : (7 / 9 : ℝ) ≤ ‖(8 / 9 : ℂ) - (1 / 9 : ℂ) * z 0‖ := by
      have htri := norm_sub_norm_le (8 / 9 : ℂ) ((1 / 9 : ℂ) * z 0)
      have h89 : ‖(8 / 9 : ℂ)‖ = 8 / 9 := by norm_num
      have h19 : ‖(1 / 9 : ℂ)‖ = 1 / 9 := by norm_num
      rw [h89, norm_mul, h19] at htri
      linarith
    have hdiv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * Real.sqrt 2 / 3)
      (by norm_num : (0 : ℝ) < 7 / 9) hlow
    have heq : (2 * Real.sqrt 2 / 3) / (7 / 9) = 6 * Real.sqrt 2 / 7 := by ring
    exact hdiv.trans_eq heq
  have hge : 6 * Real.sqrt 2 / 7 ≤ ballNewNormEstimate 2 ballCoordAddOneDivThree := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min (ε / (Real.sqrt 2 + 1)) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (div_pos hε (by positivity)) (by norm_num)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
    have hδ_le_eps : δ ≤ ε / (Real.sqrt 2 + 1) := min_le_left _ _
    let r : ℝ := 1 - δ
    have hr0 : 0 < r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    let z : EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm ![(r : ℂ), 0]
    have hz_mem : z ∈ Complex.unitBall 2 := by
      rw [Complex.unitBall_def, mem_ball_zero_iff]
      have hsq : ‖z‖ ^ 2 = r ^ 2 := by
        dsimp only [z]
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [Complex.norm_real, Real.norm_of_nonneg hr0.le]
      have hlt : ‖z‖ ^ 2 < 1 ^ 2 := by rw [hsq]; nlinarith
      nlinarith [norm_nonneg z]
    have hz0 : z 0 = (r : ℂ) := rfl
    have hmem_sup :=
      isBallToDiscMap_ballCoordAddOneDivThree.ballNewNormEstimateFun_le_ballNewNormEstimate
        hz_mem
    rw [ballNewNormEstimateFun_apply, hsqrt, hden z, hz0] at hmem_sup
    have hnorm_den : ‖(8 / 9 : ℂ) - (1 / 9 : ℂ) * (r : ℂ)‖ = (7 + δ) / 9 := by
      have hc : (8 / 9 : ℂ) - (1 / 9 : ℂ) * (r : ℂ) = (((7 + δ) / 9 : ℝ) : ℂ) := by
        dsimp only [r]
        push_cast
        ring
      rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hnorm_den] at hmem_sup
    have hsqrt2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hgap : 6 * Real.sqrt 2 / 7 ≤
        (2 * Real.sqrt 2 / 3) / ((7 + δ) / 9) + ε := by
      have hdiff : 6 * Real.sqrt 2 / 7 - (2 * Real.sqrt 2 / 3) / ((7 + δ) / 9) =
          6 * Real.sqrt 2 * δ / (7 * (7 + δ)) := by
        have h7δ : (7 + δ) ≠ 0 := by linarith
        field_simp [h7δ]
        ring
      have hbound : 6 * Real.sqrt 2 * δ / (7 * (7 + δ)) ≤ ε := by
        have h7δ : 0 < 7 * (7 + δ) := by positivity
        have h649 : 6 * Real.sqrt 2 * δ / (7 * (7 + δ)) ≤ Real.sqrt 2 * δ := by
          rw [div_le_iff₀ h7δ]
          have hcoef : (6 : ℝ) ≤ 7 * (7 + δ) := by linarith
          have hsd : 0 ≤ Real.sqrt 2 * δ := mul_nonneg hsqrt2 hδ_pos.le
          calc 6 * Real.sqrt 2 * δ = 6 * (Real.sqrt 2 * δ) := by ring
            _ ≤ 7 * (7 + δ) * (Real.sqrt 2 * δ) := mul_le_mul_of_nonneg_right hcoef hsd
            _ = Real.sqrt 2 * δ * (7 * (7 + δ)) := by ring
        have hmul : Real.sqrt 2 * δ ≤ Real.sqrt 2 * (ε / (Real.sqrt 2 + 1)) :=
          mul_le_mul_of_nonneg_left hδ_le_eps hsqrt2
        have hfrac : Real.sqrt 2 * (ε / (Real.sqrt 2 + 1)) ≤ ε := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
        exact h649.trans (hmul.trans hfrac)
      linarith
    linarith
  exact le_antisymm hle hge

/-- Unconditional concrete non-vacuity and non-collapse witness for Corollary 4.2 on `𝔹^2`:
`ballCoordAddOneDivThree` induces a bounded composition operator `H^2(𝔻) →L[ℂ] H^2(𝔹^2)`
with exact nonzero norm estimate `6 * √2 / 7`. -/
theorem ballHardy_compositionOp_bounded_and_norm_le_witness :
    ∃ hcomp : IsRKHSCompositionBounded TauCeti.HardySpace (BallHardySpace 2)
        (isBallToDiscMap_ballCoordAddOneDivThree.mapsTo.restrict
          ballCoordAddOneDivThree (Complex.unitBall 2) (Metric.ball (0 : ℂ) 1)),
      ‖rkhsCompositionOp TauCeti.HardySpace (BallHardySpace 2) hcomp‖ ≤
        6 * Real.sqrt 2 / 7 ∧
      ballNewNormEstimate 2 ballCoordAddOneDivThree = 6 * Real.sqrt 2 / 7 := by
  obtain ⟨hcomp, hle⟩ :=
    ballHardy_compositionOp_bounded_and_norm_le isBallToDiscMap_ballCoordAddOneDivThree
  rw [ballNewNormEstimate_ballCoordAddOneDivThree] at hle
  exact ⟨hcomp, hle, ballNewNormEstimate_ballCoordAddOneDivThree⟩

/-- Concrete non-vacuity witness for two-RKHS multipliers (`IsRKHSMultiplierBetween`) between two
distinct scalar RKHSs on `𝔹^2`: the constant function `1` maps `Complex.DruryArvesonSpace 2`
contractively into `BallHardySpace 2` with operator norm `1`. -/
theorem isRKHSMultiplierBetween_druryArveson_ballHardy :
    ∃ hψ : IsRKHSMultiplierBetween (Complex.DruryArvesonSpace 2) (BallHardySpace 2)
        (fun _ : Complex.unitBall 2 ↦ (1 : ℂ)),
      ‖rkhsMultiplierOp (Complex.DruryArvesonSpace 2) (BallHardySpace 2) hψ‖ = 1 := by
  have hweight_le : ∀ α : Fin 2 → ℕ, ballHardyWeight 2 α ≤ Complex.druryArvesonWeight 2 α := by
    intro α
    rw [ballHardyWeight_eq_div, Complex.druryArvesonWeight_def]
    simp only [Nat.reduceSub, Nat.factorial_one, Nat.cast_one, one_mul, Nat.add_comm 1]
    have hfac : ((∑ i : Fin 2, α i) + 1).factorial =
        ((∑ i : Fin 2, α i) + 1) * (∑ i : Fin 2, α i).factorial :=
      Nat.factorial_succ (∑ i : Fin 2, α i)
    rw [hfac, Nat.cast_mul]
    have hprod_nn : (0 : ℝ) ≤ ∏ i : Fin 2, ((α i).factorial : ℝ) := by positivity
    have hsum_pos : (0 : ℝ) < ((∑ i : Fin 2, α i).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hge1 : (1 : ℝ) ≤ (((∑ i : Fin 2, α i) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have hden_le : ((∑ i : Fin 2, α i).factorial : ℝ) ≤
        (((∑ i : Fin 2, α i) + 1 : ℕ) : ℝ) * ((∑ i : Fin 2, α i).factorial : ℝ) :=
      le_mul_of_one_le_left hsum_pos.le hge1
    simpa only [Nat.cast_prod] using div_le_div_of_nonneg_left hprod_nn hsum_pos hden_le
  have hmap : ∀ f : Complex.DruryArvesonSpace 2,
      ∃ g : BallHardySpace 2,
        (∀ z : Complex.unitBall 2, (g : Complex.unitBall 2 → ℂ) z = (1 : ℂ) * f z) ∧
          ‖g‖ ≤ ‖f‖ := by
    intro f
    let c : (Fin 2 → ℕ) → ℂ := Complex.ballTaylorCoeff (Complex.DruryArvesonSpace.evalFun f)
    have hfc_sum : Summable (fun α : Fin 2 → ℕ ↦
        ‖c α‖ ^ 2 * Complex.druryArvesonWeight 2 α) := by
      have heq : (fun α : Fin 2 → ℕ ↦ ‖c α‖ ^ 2 * Complex.druryArvesonWeight 2 α) =
          fun α : Fin 2 → ℕ ↦ ‖f.toLp α‖ ^ 2 := by
        funext α
        dsimp only [c]
        rw [Complex.DruryArvesonSpace.ballTaylorCoeff_evalFun]
        have hw := Complex.druryArvesonWeight_pos 2 α
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
          Real.sq_sqrt hw.le, div_mul_cancel₀ _ hw.ne']
      rw [heq]
      exact (ballHardy_memℓp_two_iff _).mp (lp.memℓp f.toLp)
    have hgc_sum : Summable (fun α : Fin 2 → ℕ ↦ ‖c α‖ ^ 2 * ballHardyWeight 2 α) :=
      Summable.of_nonneg_of_le
        (fun α ↦ mul_nonneg (sq_nonneg _) (ballHardyWeight_pos 2 α).le)
        (fun α ↦ mul_le_mul_of_nonneg_left (hweight_le α) (sq_nonneg _))
        hfc_sum
    let g : BallHardySpace 2 := ballHardyOfTaylor c hgc_sum
    refine ⟨g, fun z ↦ ?_, ?_⟩
    · rw [one_mul, Complex.DruryArvesonSpace.coe_apply, ballHardyOfTaylor_apply,
        (Complex.DruryArvesonSpace.hasSum_evalFun f z.2).tsum_eq]
    · have hsq : ‖g‖ ^ 2 ≤ ‖f‖ ^ 2 := by
        rw [norm_sq_ballHardyOfTaylor, Complex.DruryArvesonSpace.norm_sq_eq_tsum]
        refine hgc_sum.tsum_le_tsum (fun α ↦ ?_) ?_
        · rw [mul_comm (Complex.druryArvesonWeight 2 α)]
          exact mul_le_mul_of_nonneg_left (hweight_le α) (sq_nonneg _)
        · simpa only [mul_comm] using hfc_sum
      exact (sq_le_sq₀ (norm_nonneg g) (norm_nonneg f)).mp hsq
  have hψ : IsRKHSMultiplierBetween (Complex.DruryArvesonSpace 2) (BallHardySpace 2)
      (fun _ : Complex.unitBall 2 ↦ (1 : ℂ)) :=
    isRKHSMultiplierBetween_iff.mpr fun f ↦ ⟨(hmap f).choose, (hmap f).choose_spec.1⟩
  refine ⟨hψ, le_antisymm ?_ ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ ?_
    obtain ⟨g, hg_eval, hg_norm⟩ := hmap f
    have heq : rkhsMultiplierOp (Complex.DruryArvesonSpace 2) (BallHardySpace 2) hψ f = g := by
      refine RKHS.ext fun z ↦ ?_
      rw [rkhsMultiplierOp_apply_eval, hg_eval z]
    simpa [heq] using hg_norm
  · let z0 : Complex.unitBall 2 := ⟨0, Complex.zero_mem_unitBall 2⟩
    let k0 : Complex.DruryArvesonSpace 2 := RKHS.scalarKerFun (Complex.DruryArvesonSpace 2) z0
    let k0' : BallHardySpace 2 := RKHS.scalarKerFun (BallHardySpace 2) z0
    have hk0_norm : ‖k0‖ = 1 := by
      have hsq : ‖k0‖ ^ 2 = 1 := by
        rw [RKHS.norm_scalarKerFun_sq, Complex.DruryArvesonSpace.kernel_apply_one]
        simp [z0]
      nlinarith [norm_nonneg k0]
    have hk0'_norm : ‖k0'‖ = 1 := by
      have hsq : ‖k0'‖ ^ 2 = 1 := by
        rw [RKHS.norm_scalarKerFun_sq, ballHardySpace_kernel_apply_one, ballSzegoKernel_zero_right]
        norm_num
      nlinarith [norm_nonneg k0']
    have heval : ‖⟪k0',
        rkhsMultiplierOp (Complex.DruryArvesonSpace 2) (BallHardySpace 2) hψ k0⟫_ℂ‖ = 1 := by
      rw [RKHS.inner_scalarKerFun_left, rkhsMultiplierOp_apply_eval, one_mul,
        RKHS.scalarKerFun_apply, Complex.DruryArvesonSpace.kernel_apply_one]
      simp [z0]
    have hcs : ‖⟪k0', rkhsMultiplierOp (Complex.DruryArvesonSpace 2)
          (BallHardySpace 2) hψ k0⟫_ℂ‖ ≤
        ‖k0'‖ * ‖rkhsMultiplierOp (Complex.DruryArvesonSpace 2) (BallHardySpace 2) hψ k0‖ :=
      norm_inner_le_norm _ _
    have hop :=
      (rkhsMultiplierOp (Complex.DruryArvesonSpace 2) (BallHardySpace 2) hψ).le_opNorm k0
    rw [heval, hk0'_norm, one_mul] at hcs
    rw [hk0_norm, mul_one] at hop
    exact hcs.trans hop

end Papers.arxiv_2509_14655
