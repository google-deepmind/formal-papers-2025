module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Global
   hypoellipticity of systems of Fourier multipliers on compact Lie groups", arXiv:2505.16958,
   https://arxiv.org/abs/2505.16958. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16958.TorusSystems

/-!
# Torus Examples and Sobolev Loss-of-Derivatives Systems on $\mathbb{T}^r$ (Example 3.2)

This module establishes the distributional Sobolev loss-of-derivatives global hypoellipticity
formalism of Kowacs–Kirilov (`arXiv:2503.17466`, `\cite{kkfinite}`), proves Example 3.2 of
`arXiv:2505.16958v3` (`main.tex:923–925`), and constructs non-diagonal $2 \times 2$ globally
hypoelliptic witnesses on $\mathbb{T}^2$:

1. **Essential order and Sobolev loss-of-derivatives**: defines `HasTorusEssentialOrder`
   (greatest lower bound of symbol orders) and `IsTorusGloballyHypoellipticWithLoss`
   ($D_0 u \in H^s(\mathbb{T}^r) \implies u \in H^{s + \tau' - r_{\mathrm{loss}}}(\mathbb{T}^r)$),
   proves the symbol lower bound `isTorusGloballyHypoellipticWithLoss_symbol_lower_bound`, and
   deduces **Example 3.2** (`example_torus_loss_of_derivatives`).
2. **Concrete non-diagonal $\mathbb{T}^2$ witnesses**: constructs `torusTwoExampleSystem` (zero
   derivative loss) and `torusLossExampleSystem` (positive sharp derivative loss
   $r_{\mathrm{loss}} = 2 < 4 - 0$ via `torusLossDiagOp`), verifying non-vacuity of Corollary 3.9
   and Example 3.2.

## Main declarations

* `Papers.«arxiv-2505.16958».HasTorusEssentialOrder`,
  `Papers.«arxiv-2505.16958».IsTorusGloballyHypoellipticWithLoss`,
  `Papers.«arxiv-2505.16958».isTorusGloballyHypoellipticWithLoss_symbol_lower_bound`,
  `Papers.«arxiv-2505.16958».example_torus_loss_of_derivatives`.
* `Papers.«arxiv-2505.16958».torusTwoExampleSystem`,
  `Papers.«arxiv-2505.16958».torusTwoExampleSystem_offDiag_ne_zero`,
  `Papers.«arxiv-2505.16958».isTorusDiagDominant_torusTwoExampleSystem`,
  `Papers.«arxiv-2505.16958».isSystemGloballyHypoelliptic_torusTwoExampleSystem`.
* `Papers.«arxiv-2505.16958».torusCoordLaplacian`,
  `Papers.«arxiv-2505.16958».torusLossDiagOp`,
  `Papers.«arxiv-2505.16958».not_isTorusGloballyHypoellipticWithLoss_torusLossDiagOp_of_lt`,
  `Papers.«arxiv-2505.16958».torusLossExampleSystem`,
  `Papers.«arxiv-2505.16958».torusLossExampleSystem_offDiag_ne_zero`,
  `Papers.«arxiv-2505.16958».isSystemGloballyHypoelliptic_torusLossExampleSystem`.

## Source correspondence

* `main.tex`, Section 3 (Example 3.2, lines 923–925, and Corollary
  3.9, lines 879–891).
-/

public section

namespace Papers.arxiv_2505_16958

open Filter Finset Function Manifold MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Matrix NNReal Matrix.Norms.Frobenius
  TauCeti.ManifoldWeakWhitney

/-! ### 1. Essential Order, Sobolev Loss of Derivatives, and Example 3.2 -/

section TorusLossOfDerivatives

/-- Essential order $\tau' \in \mathbb{R}$ of a scalar operator $D_0$ on $\mathbb{T}^r$
(`main.tex:924`, following Kowacs–Kirilov, `arXiv:2503.17466`, `\cite{kkfinite}`): $\tau'$ is the
greatest lower bound of all symbol orders $\tau$ satisfying `HasTorusSymbolOrder D₀ τ`. -/
def HasTorusEssentialOrder {r : ℕ}
    (D₀ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))
    (τ' : ℝ) : Prop :=
  IsGLB {τ : ℝ | HasTorusSymbolOrder D₀ τ} τ'

theorem hasTorusEssentialOrder_def {r : ℕ}
    (D₀ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))
    (τ' : ℝ) :
    HasTorusEssentialOrder D₀ τ' ↔ IsGLB {τ : ℝ | HasTorusSymbolOrder D₀ τ} τ' := by
  exact Iff.rfl

theorem HasTorusEssentialOrder.unique {r : ℕ}
    {D₀ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r)}
    {τ₁ τ₂ : ℝ} (h₁ : HasTorusEssentialOrder D₀ τ₁) (h₂ : HasTorusEssentialOrder D₀ τ₂) :
    τ₁ = τ₂ :=
  IsGLB.unique h₁ h₂

/-- Distributional Sobolev global hypoellipticity with loss of $r_{\mathrm{loss}} \ge 0$
derivatives relative to essential order $\tau'$ on $\mathbb{T}^r$ (`main.tex:924`, following
Kowacs–Kirilov, `arXiv:2503.17466`, `\cite{kkfinite}`): $D_0$ has essential order $\tau'$,
$0 \le r_{\mathrm{loss}}$, and admits a formal transpose whose distributional extension satisfies
$D_0 u \in H^s(\mathbb{T}^r) \implies u \in H^{s + \tau' - r_{\mathrm{loss}}}(\mathbb{T}^r)$
for all $s \in \mathbb{R}$. -/
def IsTorusGloballyHypoellipticWithLoss {r : ℕ}
    (D₀ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))
    (τ' r_loss : ℝ) : Prop :=
  HasTorusEssentialOrder D₀ τ' ∧ 0 ≤ r_loss ∧
    ∃ hDt₀ : HasScalarFormalTranspose D₀,
      ∀ (s : ℝ) (u : StrongDual ℂ (SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))),
        MemSobolevSpace
            (ofDistribCoords fun _ : Fin 1 ↦ scalarDistribExtension D₀ hDt₀ u) s →
          MemSobolevSpace (ofDistribCoords fun _ : Fin 1 ↦ u) (s + τ' - r_loss)

theorem isTorusGloballyHypoellipticWithLoss_def {r : ℕ}
    (D₀ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))
    (τ' r_loss : ℝ) :
    IsTorusGloballyHypoellipticWithLoss D₀ τ' r_loss ↔
      HasTorusEssentialOrder D₀ τ' ∧ 0 ≤ r_loss ∧
        ∃ hDt₀ : HasScalarFormalTranspose D₀,
          ∀ (s : ℝ) (u : StrongDual ℂ (SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))),
            MemSobolevSpace
                (ofDistribCoords fun _ : Fin 1 ↦ scalarDistribExtension D₀ hDt₀ u) s →
              MemSobolevSpace (ofDistribCoords fun _ : Fin 1 ↦ u) (s + τ' - r_loss) := by
  exact Iff.rfl

private lemma memSobolevSpace_torusScalar_iff {r : ℕ}
    (u : StrongDual ℂ (SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))) (s : ℝ) :
    MemSobolevSpace (ofDistribCoords fun _ : Fin 1 ↦ u) s ↔
      Summable fun ξ : Fin r → ℤ ↦ torusBracket ξ ^ (2 * s) *
        ‖distribFourierMatrix u (torusDualEquiv r ξ) ⟨0, by simp⟩ ⟨0, by simp⟩‖ ^ 2 := by
  rw [memSobolevSpace_def, ← (torusDualEquiv r).summable_iff]
  obtain ⟨a₁, a₂, ha₁_pos, _, ha⟩ := exists_rpow_japaneseBracket_torusDualEquiv_equiv r (2 * s)
  have hterm : ∀ ξ : Fin r → ℤ,
      ((fun c : TauCeti.IrrepClass ℂ (Torus r) ↦
        (c.model.dim : ℝ) * japaneseBracket (E := EuclideanSpace ℝ (Fin r)) c ^ (2 * s) *
          ‖blockColMatrix (vecDistribFourierMatrix (ofDistribCoords fun _ : Fin 1 ↦ u) c)‖ ^
            2) ∘ torusDualEquiv r) ξ =
        japaneseBracket (E := EuclideanSpace ℝ (Fin r)) (torusDualEquiv r ξ) ^ (2 * s) *
          ‖distribFourierMatrix u (torusDualEquiv r ξ) ⟨0, by simp⟩ ⟨0, by simp⟩‖ ^ 2 :=
    fun ξ ↦ by
      have hdim : ((torusDualEquiv r ξ).model.dim : ℝ) = 1 := by simp
      have hnorm : ‖blockColMatrix (vecDistribFourierMatrix
            (ofDistribCoords fun _ : Fin 1 ↦ u) (torusDualEquiv r ξ))‖ ^ 2 =
          ‖distribFourierMatrix u (torusDualEquiv r ξ) ⟨0, by simp⟩ ⟨0, by simp⟩‖ ^ 2 := by
        rw [frobenius_norm_sq_blockColMatrix, Fin.sum_univ_one,
          vecDistribFourierMatrix_eq_distribFourierMatrix_distribCoord,
          distribCoord_ofDistribCoords, frobenius_norm_sq_eq_sum]
        let i₀ : Fin (torusDualEquiv r ξ).model.dim := ⟨0, by simp⟩
        rw [Finset.sum_eq_single i₀]
        · rw [Finset.sum_eq_single i₀]
          · intro β _ hβ; exfalso; apply hβ; ext
            have := β.isLt; simp at this; simp [i₀]; omega
          · intro h; exact absurd (Finset.mem_univ i₀) h
        · intro α _ hα; exfalso; apply hα; ext
          have := α.isLt; simp at this; simp [i₀]; omega
        · intro h; exact absurd (Finset.mem_univ i₀) h
      dsimp only [Function.comp_apply]; rw [hdim, one_mul, hnorm]
  rw [show ((fun c : TauCeti.IrrepClass ℂ (Torus r) ↦
        (c.model.dim : ℝ) * japaneseBracket (E := EuclideanSpace ℝ (Fin r)) c ^ (2 * s) *
          ‖blockColMatrix (vecDistribFourierMatrix (ofDistribCoords fun _ : Fin 1 ↦ u) c)‖ ^
            2) ∘ torusDualEquiv r) =
      fun ξ : Fin r → ℤ ↦
        japaneseBracket (E := EuclideanSpace ℝ (Fin r)) (torusDualEquiv r ξ) ^ (2 * s) *
          ‖distribFourierMatrix u (torusDualEquiv r ξ) ⟨0, by simp⟩ ⟨0, by simp⟩‖ ^ 2
      from funext hterm]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← summable_mul_left_iff ha₁_pos.ne']
    exact Summable.of_nonneg_of_le
      (fun ξ ↦ mul_nonneg ha₁_pos.le
        (mul_nonneg (Real.rpow_nonneg (torusBracket_nonneg ξ) _) (sq_nonneg _)))
      (fun ξ ↦ by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (ha ξ).1 (sq_nonneg _)) h
  · exact Summable.of_nonneg_of_le
      (fun ξ ↦ mul_nonneg (Real.rpow_nonneg (japaneseBracket_pos _).le _) (sq_nonneg _))
      (fun ξ ↦ by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (ha ξ).2 (sq_nonneg _))
      (h.mul_left a₂)

/-- Every left-invariant scalar operator on $\mathbb{T}^r$ satisfying
`IsTorusGloballyHypoellipticWithLoss D₀ τ' r_loss` obeys the cofinal symbol lower bound
`|D₀(ξ)| ≥ C ⟨ξ⟩^{τ' - r_loss}`. -/
theorem isTorusGloballyHypoellipticWithLoss_symbol_lower_bound {r : ℕ}
    {D₀ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r)}
    (hD₀ : IsScalarLeftInvariant D₀) {τ' r_loss : ℝ}
    (hloss : IsTorusGloballyHypoellipticWithLoss D₀ τ' r_loss) :
    ∃ (C : ℝ) (V : Finset (Fin r → ℤ)),
      0 < C ∧ ∀ ξ : Fin r → ℤ, ξ ∉ V →
        C * torusBracket ξ ^ (τ' - r_loss) ≤ ‖torusSymbol D₀ ξ‖ := by
  classical
  rcases hloss with ⟨_, _, hDt₀, hsob⟩
  by_contra! hfail
  let S : ℕ → Set (Fin r → ℤ) := fun n ↦
    {ξ : Fin r → ℤ | ‖torusSymbol D₀ ξ‖ < (2⁻¹ : ℝ) ^ (n + 1) * torusBracket ξ ^ (τ' - r_loss)}
  have hinf : ∀ n : ℕ, (S n).Infinite := fun n hfin ↦ by
    obtain ⟨ξ, hξV, hξlt⟩ := hfail ((2⁻¹ : ℝ) ^ (n + 1)) hfin.toFinset (by positivity)
    rw [Set.Finite.mem_toFinset] at hξV
    exact absurd hξlt (not_lt.mpr (le_of_not_gt hξV))
  let step : ℕ → List (Fin r → ℤ) := Nat.rec
    [Classical.choose (hinf 0).nonempty]
    fun n prev ↦
      Classical.choose (((hinf (n + 1)).sdiff prev.toFinset.finite_toSet).nonempty) :: prev
  have hne : ∀ n, step n ≠ [] := fun n ↦ by cases n <;> simp [step]
  let ξSeq : ℕ → Fin r → ℤ := fun n ↦ (step n).head (hne n)
  have hsub : ∀ {a b}, a ≤ b → ∀ x ∈ step a, x ∈ step b := by
    intro a b hab x hx
    induction b with
    | zero => obtain rfl := Nat.le_zero.mp hab; exact hx
    | succ b ih =>
      rcases Nat.of_le_succ hab with hle | rfl
      · exact List.mem_cons_of_mem _ (ih hle)
      · exact hx
  have hξSeq_inj : Function.Injective ξSeq := by
    have hnot : ∀ a b, a < b → ξSeq a ≠ ξSeq b := fun a b hab hEq ↦ by
      cases b with
      | zero => omega
      | succ b =>
        have hin : ξSeq a ∈ step b :=
          hsub (Nat.lt_succ_iff.mp hab) (ξSeq a) (List.head_mem (hne a))
        have hspec := Classical.choose_spec
          (((hinf (b + 1)).sdiff (step b).toFinset.finite_toSet).nonempty)
        rw [hEq] at hin
        exact hspec.2 (List.mem_toFinset.mpr hin)
    intro a b hab
    rcases lt_trichotomy a b with h | rfl | h
    · exact absurd hab (hnot a b h)
    · rfl
    · exact absurd hab.symm (hnot b a h)
  have hξSeq_lt : ∀ n : ℕ, ‖torusSymbol D₀ (ξSeq n)‖ <
      (2⁻¹ : ℝ) ^ (n + 1) * torusBracket (ξSeq n) ^ (τ' - r_loss) := fun n ↦ by
    cases n with
    | zero => exact Classical.choose_spec (hinf 0).nonempty
    | succ n => exact (Classical.choose_spec
        (((hinf (n + 1)).sdiff (step n).toFinset.finite_toSet).nonempty)).1
  let v : ∀ c : TauCeti.IrrepClass ℂ (Torus r),
      Matrix (Fin c.model.dim) (Fin c.model.dim) ℂ := fun c _ _ ↦
    if (torusDualEquiv r).symm c ∈ Set.range ξSeq then
      ((torusBracket ((torusDualEquiv r).symm c) ^ (-(τ' - r_loss)) : ℝ) : ℂ)
    else 0
  let N : ℝ := max (-(τ' - r_loss)) 1
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨a₁, _, ha₁_pos, _, ha_eq⟩ := exists_rpow_japaneseBracket_torusDualEquiv_equiv r N
  have hv_bd : ∀ c : TauCeti.IrrepClass ℂ (Torus r),
      ‖v c‖ ≤ a₁⁻¹ * japaneseBracket (E := EuclideanSpace ℝ (Fin r)) c ^ N := fun c ↦ by
    let ξ := (torusDualEquiv r).symm c
    have hc_eq : torusDualEquiv r ξ = c := (torusDualEquiv r).apply_symm_apply c
    have hdim : c.model.dim = 1 := by rw [← hc_eq, dim_torusDualEquiv]
    have hnorm_v : ‖v c‖ = ‖if ξ ∈ Set.range ξSeq then
        ((torusBracket ξ ^ (-(τ' - r_loss)) : ℝ) : ℂ) else 0‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [frobenius_norm_sq_eq_sum]; simp [v, ξ, hdim]
    rw [hnorm_v]
    have hbr_le : ‖if ξ ∈ Set.range ξSeq then
          ((torusBracket ξ ^ (-(τ' - r_loss)) : ℝ) : ℂ) else 0‖ ≤
        torusBracket ξ ^ N := by
      split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (torusBracket_nonneg ξ) _)]
        exact Real.rpow_le_rpow_of_exponent_le (one_le_torusBracket ξ) (le_max_left _ _)
      · rw [norm_zero]; exact Real.rpow_nonneg (torusBracket_nonneg ξ) _
    refine hbr_le.trans ?_
    rw [← hc_eq]
    exact (le_inv_mul_iff₀ ha₁_pos).mpr (ha_eq ξ).1
  obtain ⟨u, hu⟩ := (scalar_fourier_distrib_iff v).mpr ⟨a₁⁻¹, inv_pos.mpr ha₁_pos, N, hN_pos, hv_bd⟩
  have hExt_entry : ∀ ξ : Fin r → ℤ,
      distribFourierMatrix (scalarDistribExtension D₀ hDt₀ u)
          (torusDualEquiv r ξ) ⟨0, by simp⟩ ⟨0, by simp⟩ =
        torusSymbol D₀ ξ * distribFourierMatrix u (torusDualEquiv r ξ) ⟨0, by simp⟩ ⟨0, by simp⟩ :=
    fun ξ ↦ by
      rw [distribFourierMatrix_scalarDistribExtension hD₀ hDt₀, Matrix.mul_apply]
      let i₀ : Fin (torusDualEquiv r ξ).model.dim := ⟨0, by simp⟩
      rw [Finset.sum_eq_single i₀]
      · simp only [i₀, scalarOpMatrixSymbol_torus_apply]
      · intro γ _ hγ; exfalso; apply hγ; ext; have := γ.isLt; simp at this; simp [i₀]; omega
      · intro h; exact absurd (Finset.mem_univ i₀) h
  have hu_entry : ∀ ξ : Fin r → ℤ,
      distribFourierMatrix u (torusDualEquiv r ξ) ⟨0, by simp⟩ ⟨0, by simp⟩ =
        if ξ ∈ Set.range ξSeq then ((torusBracket ξ ^ (-(τ' - r_loss)) : ℝ) : ℂ) else 0 :=
    fun ξ ↦ by rw [hu (torusDualEquiv r ξ)]; simp [v]
  have hDu_sob : MemSobolevSpace
      (ofDistribCoords fun _ : Fin 1 ↦ scalarDistribExtension D₀ hDt₀ u) 0 := by
    rw [memSobolevSpace_torusScalar_iff]
    refine (hξSeq_inj.summable_iff fun ξ hξ ↦ by
      rw [hExt_entry, hu_entry]; simp [hξ]).mp ?_
    refine Summable.of_nonneg_of_le
      (fun ξ ↦ mul_nonneg (Real.rpow_nonneg (torusBracket_nonneg _) _) (sq_nonneg _))
      (fun n ↦ ?_)
      ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 4⁻¹) (by norm_num)).mul_left 4⁻¹)
    simp only [Function.comp_apply, mul_zero, Real.rpow_zero, one_mul, hExt_entry, hu_entry,
      Set.mem_range_self, ↓reduceIte, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (torusBracket_nonneg _) _)]
    have hprod_le : ‖torusSymbol D₀ (ξSeq n)‖ * torusBracket (ξSeq n) ^ (-(τ' - r_loss)) ≤
        (2⁻¹ : ℝ) ^ (n + 1) := by
      have hpos := torusBracket_pos (ξSeq n)
      calc ‖torusSymbol D₀ (ξSeq n)‖ * torusBracket (ξSeq n) ^ (-(τ' - r_loss))
          ≤ ((2⁻¹ : ℝ) ^ (n + 1) * torusBracket (ξSeq n) ^ (τ' - r_loss)) *
              torusBracket (ξSeq n) ^ (-(τ' - r_loss)) :=
            mul_le_mul_of_nonneg_right (hξSeq_lt n).le (Real.rpow_nonneg hpos.le _)
        _ = (2⁻¹ : ℝ) ^ (n + 1) *
              (torusBracket (ξSeq n) ^ (τ' - r_loss) * torusBracket (ξSeq n) ^ (-(τ' - r_loss))) :=
            by ring
        _ = (2⁻¹ : ℝ) ^ (n + 1) := by
            rw [← Real.rpow_add hpos, add_neg_cancel, Real.rpow_zero, mul_one]
    calc (‖torusSymbol D₀ (ξSeq n)‖ * torusBracket (ξSeq n) ^ (-(τ' - r_loss))) ^ 2
        ≤ ((2⁻¹ : ℝ) ^ (n + 1)) ^ 2 :=
          pow_le_pow_left₀
            (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (torusBracket_nonneg _) _)) hprod_le 2
      _ = ((2⁻¹ : ℝ) ^ 2) ^ (n + 1) := by
          rw [← pow_mul, mul_comm (n + 1) 2, pow_mul]
      _ = (4⁻¹ : ℝ) * (4⁻¹ : ℝ) ^ n := by norm_num; rw [pow_succ']
  have hu_sob := hsob 0 u hDu_sob
  rw [zero_add, memSobolevSpace_torusScalar_iff] at hu_sob
  have hsum_one : Summable fun _ : ℕ ↦ (1 : ℝ) := by
    have hcomp := (hξSeq_inj.summable_iff fun ξ hξ ↦ by rw [hu_entry]; simp [hξ]).mpr hu_sob
    refine hcomp.congr fun n ↦ ?_
    have hpos := torusBracket_pos (ξSeq n)
    simp only [Function.comp_apply, hu_entry, Set.mem_range_self, ↓reduceIte, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _)]
    rw [← Real.rpow_natCast (torusBracket (ξSeq n) ^ (-(τ' - r_loss))) 2, ← Real.rpow_mul hpos.le,
      ← Real.rpow_add hpos]
    push_cast
    rw [show 2 * (τ' - r_loss) + -(τ' - r_loss) * 2 = 0 by ring, Real.rpow_zero]
  have ht0 := hsum_one.tendsto_atTop_zero
  rw [tendsto_const_nhds_iff] at ht0
  exact one_ne_zero ht0

/-- **Example 3.2** (`main.tex:923–925`): if $(P_{ji})$ on $\mathbb{T}^r$ has off-diagonal
entries $P_{\ell i}, P_{j\ell}$ of order at most $\tau_\ell$ and each diagonal entry $P_{\ell\ell}$
is globally hypoelliptic with loss of $r_\ell < \tau'_\ell - \tau_\ell$ derivatives relative to its
essential order $\tau'_\ell$ (which forces $r_\ell \ge 0$, $\tau'_\ell > \tau_\ell$, and cofinal
diagonal dominance by `exists_isTorusDiagDominant_of_order_gap`), then $(P_{ji})$ is globally
hypoelliptic. -/
theorem example_torus_loss_of_derivatives {r m : ℕ} (hm : 1 ≤ m)
    {P : Fin m → Fin m →
      (SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
        SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))}
    (hP : ∀ (j : Fin m) (i : Fin m), IsScalarLeftInvariant (P j i))
    (hloss : ∀ ℓ : Fin m, ∃ (τ_ℓ τ_ℓ' r_ℓ : ℝ),
      (∀ i : Fin m, i ≠ ℓ → HasTorusSymbolOrder (P ℓ i) τ_ℓ) ∧
      (∀ j : Fin m, j ≠ ℓ → HasTorusSymbolOrder (P j ℓ) τ_ℓ) ∧
      r_ℓ < τ_ℓ' - τ_ℓ ∧ IsTorusGloballyHypoellipticWithLoss (P ℓ ℓ) τ_ℓ' r_ℓ) :
    IsSystemGloballyHypoelliptic P := by
  refine coro_toro_diag hm hP fun ℓ ↦ ?_
  obtain ⟨τ_ℓ, τ_ℓ', r_ℓ, hrow, hcol, hr_lt, hwith⟩ := hloss ℓ
  obtain ⟨C_ℓ, V_ℓ, hC_ℓ, hbound⟩ :=
    isTorusGloballyHypoellipticWithLoss_symbol_lower_bound (hP ℓ ℓ) hwith
  exact ⟨τ_ℓ, hrow, hcol, C_ℓ, τ_ℓ' - r_ℓ, V_ℓ, hC_ℓ, by linarith, hbound⟩

end TorusLossOfDerivatives

/-! ### 2. Non-Diagonal $\mathbb{T}^2$ Witnesses (Zero-Loss and Positive-Loss Systems) -/

section TorusWitnessSystems

private lemma isScalarLeftInvariant_id_torus (r : ℕ) :
    IsScalarLeftInvariant
      (ContinuousLinearMap.id ℂ (SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r))) := by
  rw [isScalarLeftInvariant_def]; intro _ _ _ _; rfl

private lemma isScalarLeftInvariant_posLaplaceBeltrami_torus (r : ℕ) :
    IsScalarLeftInvariant
      (posLaplaceBeltrami (E := EuclideanSpace ℝ (Fin r)) (G := Torus r)) := by
  rw [isScalarLeftInvariant_def]; intro _ y φ x
  exact congrArg (fun f : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) ↦ f x)
    (posLaplaceBeltrami_comp_smoothLeftMul (E := EuclideanSpace ℝ (Fin r)) (G := Torus r) y φ)

private lemma isScalarLeftInvariant_add_torus {r : ℕ}
    {D₁ D₂ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r)}
    (h₁ : IsScalarLeftInvariant D₁) (h₂ : IsScalarLeftInvariant D₂) :
    IsScalarLeftInvariant (D₁ + D₂) := by
  rw [isScalarLeftInvariant_def] at h₁ h₂ ⊢
  intro _ y φ x
  let φy : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) :=
    ⟨fun z ↦ φ (y * z), φ.contMDiff.comp (contMDiff_const.mul contMDiff_id)⟩
  change (D₁ + D₂) φy x = D₁ φ (y * x) + D₂ φ (y * x)
  simp only [add_apply, ContMDiffMap.coe_add, Pi.add_apply]
  rw [show D₁ φy x = D₁ φ (y * x) from h₁ y φ x, show D₂ φy x = D₂ φ (y * x) from h₂ y φ x]

private lemma isScalarLeftInvariant_smul_torus {r : ℕ} (c : ℂ)
    {D₀ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r)}
    (h₀ : IsScalarLeftInvariant D₀) :
    IsScalarLeftInvariant (c • D₀) := by
  rw [isScalarLeftInvariant_def] at h₀ ⊢
  intro _ y φ x
  let φy : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) :=
    ⟨fun z ↦ φ (y * z), φ.contMDiff.comp (contMDiff_const.mul contMDiff_id)⟩
  change (c • D₀) φy x = c * D₀ φ (y * x)
  simp only [smul_apply, complex_smul_apply, smul_eq_mul]
  rw [show D₀ φy x = D₀ φ (y * x) from h₀ y φ x]

private lemma isScalarLeftInvariant_neg_torus {r : ℕ}
    {D₀ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r)}
    (h₀ : IsScalarLeftInvariant D₀) :
    IsScalarLeftInvariant (-D₀) := by
  simpa using isScalarLeftInvariant_smul_torus (-1 : ℂ) h₀

private lemma isScalarLeftInvariant_sub_torus {r : ℕ}
    {D₁ D₂ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r)}
    (h₁ : IsScalarLeftInvariant D₁) (h₂ : IsScalarLeftInvariant D₂) :
    IsScalarLeftInvariant (D₁ - D₂) := by
  rw [sub_eq_add_neg]; exact isScalarLeftInvariant_add_torus h₁ (isScalarLeftInvariant_neg_torus h₂)

private lemma isScalarLeftInvariant_comp_torus {r : ℕ}
    {D₁ D₂ : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r)}
    (h₁ : IsScalarLeftInvariant D₁) (h₂ : IsScalarLeftInvariant D₂) :
    IsScalarLeftInvariant (D₁.comp D₂) := by
  rw [isScalarLeftInvariant_def] at h₁ h₂ ⊢
  intro _ y φ x
  let φy : SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) :=
    ⟨fun z ↦ φ (y * z), φ.contMDiff.comp (contMDiff_const.mul contMDiff_id)⟩
  have hD₂ : D₂ φy =
      ⟨fun z ↦ D₂ φ (y * z), (D₂ φ).contMDiff.comp (contMDiff_const.mul contMDiff_id)⟩ := by
    ext z; exact h₂ y φ z
  change D₁ (D₂ φy) x = D₁ (D₂ φ) (y * x)
  rw [hD₂]; exact h₁ y (D₂ φ) x

/-- Concrete $2 \times 2$ non-diagonal system on $\mathbb{T}^2$ with zero derivative loss:
$P_{00} = I + \Delta_{\mathbb{T}^2}$, $P_{01} = P_{10} = I$,
$P_{11} = 2(I + \Delta_{\mathbb{T}^2})$. -/
noncomputable def torusTwoExampleSystem :
    Fin 2 → Fin 2 →
      (SmoothFun (EuclideanSpace ℝ (Fin 2)) (Torus 2) →L[ℂ]
        SmoothFun (EuclideanSpace ℝ (Fin 2)) (Torus 2))
  | 0, 0 => ContinuousLinearMap.id ℂ _ + posLaplaceBeltrami
  | 0, 1 => ContinuousLinearMap.id ℂ _
  | 1, 0 => ContinuousLinearMap.id ℂ _
  | 1, 1 => (2 : ℂ) • (ContinuousLinearMap.id ℂ _ + posLaplaceBeltrami)

/-- `torusTwoExampleSystem` is genuinely non-diagonal (`P 0 1 ≠ 0` and `P 1 0 ≠ 0`). -/
theorem torusTwoExampleSystem_offDiag_ne_zero :
    torusTwoExampleSystem 0 1 ≠ 0 ∧ torusTwoExampleSystem 1 0 ≠ 0 := by
  have hid_ne : (ContinuousLinearMap.id ℂ
      (SmoothFun (EuclideanSpace ℝ (Fin 2)) (Torus 2))) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun T ↦ T (1 : SmoothFun (EuclideanSpace ℝ (Fin 2)) (Torus 2)) 1) h0
    simp at h1
  exact ⟨hid_ne, hid_ne⟩

private lemma torusTwoExampleSystem_diag_lb :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ξ : Fin 2 → ℤ,
      c₁ ^ 2 * torusBracket ξ ^ 2 ≤ ‖torusSymbol (torusTwoExampleSystem 0 0) ξ‖ ∧
      c₁ ^ 2 * torusBracket ξ ^ 2 ≤ ‖torusSymbol (torusTwoExampleSystem 1 1) ξ‖ := by
  obtain ⟨c₁, _, hc₁_pos, _, hc_eq⟩ := exists_japaneseBracket_torusDualEquiv_equiv 2
  refine ⟨c₁, hc₁_pos, fun ξ ↦ ?_⟩
  have hnn : 0 ≤ 1 + laplaceEigenvalue (E := EuclideanSpace ℝ (Fin 2))
      (torusDualEquiv 2 ξ).model := by
    linarith [laplaceEigenvalue_nonneg (E := EuclideanSpace ℝ (Fin 2)) (torusDualEquiv 2 ξ).model]
  have hn00 : ‖torusSymbol (torusTwoExampleSystem 0 0) ξ‖ =
      japaneseBracket (E := EuclideanSpace ℝ (Fin 2)) (torusDualEquiv 2 ξ) ^ 2 := by
    rw [torusTwoExampleSystem, torusSymbol_add, torusSymbol_id, torusSymbol_posLaplaceBeltrami,
      ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg hnn, sq_japaneseBracket]
  have hn11 : ‖torusSymbol (torusTwoExampleSystem 1 1) ξ‖ =
      2 * japaneseBracket (E := EuclideanSpace ℝ (Fin 2)) (torusDualEquiv 2 ξ) ^ 2 := by
    have h11 : torusTwoExampleSystem 1 1 = (2 : ℂ) • torusTwoExampleSystem 0 0 := rfl
    rw [h11, torusSymbol_smul, norm_mul, hn00]; norm_num
  have hsq : c₁ ^ 2 * torusBracket ξ ^ 2 ≤
      japaneseBracket (E := EuclideanSpace ℝ (Fin 2)) (torusDualEquiv 2 ξ) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hc₁_pos.le (torusBracket_nonneg ξ)) (hc_eq ξ).1 2
  exact ⟨hn00 ▸ hsq, hn11 ▸ hsq.trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))⟩

/-- Non-vacuous cofinal strict diagonal dominance `IsTorusDiagDominant` on
`torusTwoExampleSystem`. -/
theorem isTorusDiagDominant_torusTwoExampleSystem :
    ∃ V₀ : Finset (Fin 2 → ℤ), ∀ ξ : Fin 2 → ℤ, ξ ∉ V₀ →
      IsTorusDiagDominant (Matrix.of fun j i ↦ torusSymbol (torusTwoExampleSystem j i) ξ) := by
  obtain ⟨c₁, hc₁_pos, hdiag_lb⟩ := torusTwoExampleSystem_diag_lb
  let Λ : ℝ := Real.sqrt (2 / c₁ ^ 2)
  refine ⟨(finite_torusBracket_le Λ).toFinset, fun ξ hξ ↦ ?_⟩
  have hξ_gt : Λ < torusBracket ξ :=
    not_le.mp fun hle ↦ hξ ((Set.Finite.mem_toFinset _).mpr hle)
  have h2_lt : 2 < c₁ ^ 2 * torusBracket ξ ^ 2 := by
    have hsq_gt : 2 / c₁ ^ 2 < torusBracket ξ ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm.trans_lt (sq_lt_sq.mpr <| by
        rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (torusBracket_pos ξ)]; exact hξ_gt)
    rw [mul_comm]; exact (div_lt_iff₀ (sq_pos_of_pos hc₁_pos)).mp hsq_gt
  obtain ⟨hb0, hb1⟩ := hdiag_lb ξ
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  rw [isTorusDiagDominant_def, Fin.forall_fin_two, Fin.forall_fin_two, he0, he1]
  simp only [Matrix.of_apply, Finset.sum_singleton, torusTwoExampleSystem, torusSymbol_id,
    norm_one] at hb0 hb1 ⊢
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-- Global hypoellipticity of `torusTwoExampleSystem` on $\mathbb{T}^2$. -/
theorem isSystemGloballyHypoelliptic_torusTwoExampleSystem :
    IsSystemGloballyHypoelliptic torusTwoExampleSystem := by
  obtain ⟨c₁, hc₁_pos, hdiag_lb⟩ := torusTwoExampleSystem_diag_lb
  have hP : ∀ j i : Fin 2, IsScalarLeftInvariant (torusTwoExampleSystem j i) := by
    intro j i; fin_cases j <;> fin_cases i
    · exact isScalarLeftInvariant_add_torus (isScalarLeftInvariant_id_torus 2)
        (isScalarLeftInvariant_posLaplaceBeltrami_torus 2)
    · exact isScalarLeftInvariant_id_torus 2
    · exact isScalarLeftInvariant_id_torus 2
    · exact isScalarLeftInvariant_smul_torus 2 (isScalarLeftInvariant_add_torus
        (isScalarLeftInvariant_id_torus 2) (isScalarLeftInvariant_posLaplaceBeltrami_torus 2))
  have hoff : HasTorusSymbolOrder
      (ContinuousLinearMap.id ℂ (SmoothFun (EuclideanSpace ℝ (Fin 2)) (Torus 2))) 0 :=
    (hasTorusSymbolOrder_def _ _).mpr ⟨1, zero_lt_one, fun ξ ↦ by simp⟩
  refine coro_toro_diag (by omega) hP fun ℓ ↦ ?_
  fin_cases ℓ <;> dsimp [torusTwoExampleSystem]
  · exact ⟨0, fun i hi ↦ by fin_cases i <;> first | exact absurd rfl hi | exact hoff,
      fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | exact hoff,
      c₁ ^ 2, 2, ∅, sq_pos_of_pos hc₁_pos, by norm_num,
      fun ξ _ ↦ by simpa [Real.rpow_two, torusTwoExampleSystem] using (hdiag_lb ξ).1⟩
  · exact ⟨0, fun i hi ↦ by fin_cases i <;> first | exact hoff | exact absurd rfl hi,
      fun j hj ↦ by fin_cases j <;> first | exact hoff | exact absurd rfl hj,
      c₁ ^ 2, 2, ∅, sq_pos_of_pos hc₁_pos, by norm_num,
      fun ξ _ ↦ by simpa [Real.rpow_two, torusTwoExampleSystem] using (hdiag_lb ξ).2⟩

/-- Coordinate positive Laplacian $\Delta_{\mathrm{coord}} = -\sum_{a=1}^r \partial_{x_a}^2$ on
`Torus r`, with exact symbol $\sum_{a=1}^r \xi_a^2$. -/
noncomputable def torusCoordLaplacian (r : ℕ) :
    SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin r)) (Torus r) :=
  -∑ a : Fin r, (torusPartial r a).comp (torusPartial r a)

/-- Diagonal fourth-order operator $D_{\mathrm{loss}} = (I + \Delta_{\mathrm{coord}})(I -
\partial_{x_0}^2)$ on $\mathbb{T}^2$, which has essential order $\tau' = 4$ and sharp derivative
loss $r_{\mathrm{loss}} = 2$. -/
noncomputable def torusLossDiagOp :
    SmoothFun (EuclideanSpace ℝ (Fin 2)) (Torus 2) →L[ℂ]
      SmoothFun (EuclideanSpace ℝ (Fin 2)) (Torus 2) :=
  (ContinuousLinearMap.id ℂ _ + torusCoordLaplacian 2).comp
    (ContinuousLinearMap.id ℂ _ - (torusPartial 2 0).comp (torusPartial 2 0))

/-- Concrete $2 \times 2$ non-diagonal operator system on $\mathbb{T}^2$ with genuine positive
derivative loss ($r_\ell = 2 < 4 - 0$) on its diagonal entries: $P_{00} = D_{\mathrm{loss}}$,
$P_{01} = P_{10} = I$, $P_{11} = 2 D_{\mathrm{loss}}$. -/
noncomputable def torusLossExampleSystem :
    Fin 2 → Fin 2 →
      (SmoothFun (EuclideanSpace ℝ (Fin 2)) (Torus 2) →L[ℂ]
        SmoothFun (EuclideanSpace ℝ (Fin 2)) (Torus 2))
  | 0, 0 => torusLossDiagOp
  | 0, 1 => ContinuousLinearMap.id ℂ _
  | 1, 0 => ContinuousLinearMap.id ℂ _
  | 1, 1 => (2 : ℂ) • torusLossDiagOp

private lemma isScalarLeftInvariant_torusLossDiagOp :
    IsScalarLeftInvariant torusLossDiagOp := by
  have hpart : ∀ a : Fin 2, IsScalarLeftInvariant (torusPartial 2 a) :=
    fun a ↦ isScalarLeftInvariant_torusPartial 2 a
  have hlap : IsScalarLeftInvariant (torusCoordLaplacian 2) := by
    rw [torusCoordLaplacian]
    refine isScalarLeftInvariant_neg_torus ?_
    rw [Fin.sum_univ_two]
    exact isScalarLeftInvariant_add_torus
      (isScalarLeftInvariant_comp_torus (hpart 0) (hpart 0))
      (isScalarLeftInvariant_comp_torus (hpart 1) (hpart 1))
  exact isScalarLeftInvariant_comp_torus
    (isScalarLeftInvariant_add_torus (isScalarLeftInvariant_id_torus 2) hlap)
    (isScalarLeftInvariant_sub_torus (isScalarLeftInvariant_id_torus 2)
      (isScalarLeftInvariant_comp_torus (hpart 0) (hpart 0)))

private lemma torusSymbol_torusLossDiagOp (ξ : Fin 2 → ℤ) :
    torusSymbol torusLossDiagOp ξ =
      ((torusBracket ξ ^ 2 * (1 + (ξ 0 : ℝ) ^ 2) : ℝ) : ℂ) := by
  have hsq : ∀ a : Fin 2, torusSymbol ((torusPartial 2 a).comp (torusPartial 2 a)) ξ =
      -(((ξ a : ℝ) ^ 2 : ℝ) : ℂ) := fun a ↦ by
    rw [torusSymbol_comp_of_isScalarLeftInvariant _ (isScalarLeftInvariant_torusPartial 2 a),
      torusSymbol_torusPartial]
    have : Complex.I * (ξ a : ℂ) * (Complex.I * (ξ a : ℂ)) = -(ξ a : ℂ) ^ 2 := by
      calc Complex.I * (ξ a : ℂ) * (Complex.I * (ξ a : ℂ))
          = (Complex.I * Complex.I) * (ξ a : ℂ) ^ 2 := by ring
        _ = -((ξ a : ℂ) ^ 2) := by rw [Complex.I_mul_I]; ring
    rw [this]; push_cast; ring
  have hlap : torusSymbol (torusCoordLaplacian 2) ξ =
      ((∑ a : Fin 2, (ξ a : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [torusCoordLaplacian, torusSymbol_neg, torusSymbol_sum]
    simp_rw [hsq, Finset.sum_neg_distrib, neg_neg]
    push_cast; rfl
  have hfac2 : IsScalarLeftInvariant
      (ContinuousLinearMap.id ℂ (SmoothFun (EuclideanSpace ℝ (Fin 2)) (Torus 2)) -
        (torusPartial 2 0).comp (torusPartial 2 0)) :=
    isScalarLeftInvariant_sub_torus (isScalarLeftInvariant_id_torus 2)
      (isScalarLeftInvariant_comp_torus (isScalarLeftInvariant_torusPartial 2 0)
        (isScalarLeftInvariant_torusPartial 2 0))
  rw [torusLossDiagOp, torusSymbol_comp_of_isScalarLeftInvariant _ hfac2, torusSymbol_add,
    torusSymbol_id, hlap, torusSymbol_sub, torusSymbol_id, hsq 0, sub_neg_eq_add, sq_torusBracket]
  push_cast; ring

private lemma norm_torusSymbol_torusLossDiagOp (ξ : Fin 2 → ℤ) :
    ‖torusSymbol torusLossDiagOp ξ‖ = torusBracket ξ ^ 2 * (1 + (ξ 0 : ℝ) ^ 2) := by
  rw [torusSymbol_torusLossDiagOp, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (by positivity))]

private lemma hasTorusEssentialOrder_smul_torusLossDiagOp {c : ℂ} (hc : c ≠ 0) :
    HasTorusEssentialOrder (c • torusLossDiagOp) 4 := by
  have hset : {τ : ℝ | HasTorusSymbolOrder (c • torusLossDiagOp) τ} = Set.Ici 4 := by
    ext τ; constructor
    · intro hord
      obtain ⟨C, hC, hbd⟩ := (hasTorusSymbolOrder_def _ _).mp hord
      by_contra hlt
      rw [Set.mem_Ici, not_le] at hlt
      have hdiff : 0 < 4 - τ := sub_pos.mpr hlt
      let K₀ : ℝ := max (C / ‖c‖) 1
      let k : ℕ := ⌈K₀ ^ (4 - τ)⁻¹⌉₊ + 1
      let ξ : Fin 2 → ℤ := fun i ↦ if i = 0 then (k : ℤ) else 0
      have hk_lt : K₀ ^ (4 - τ)⁻¹ < (k : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast Nat.lt_succ_self _)
      have hbr_gt : (k : ℝ) < torusBracket ξ := by
        rw [torusBracket_apply]; apply Real.lt_sqrt_of_sq_lt
        simp [ξ]
      have hnorm_ξ : ‖torusSymbol (c • torusLossDiagOp) ξ‖ = ‖c‖ * torusBracket ξ ^ (4 : ℝ) := by
        rw [torusSymbol_smul, norm_mul, norm_torusSymbol_torusLossDiagOp]
        have hbr_sq : 1 + (ξ 0 : ℝ) ^ 2 = torusBracket ξ ^ 2 := by
          rw [sq_torusBracket, Fin.sum_univ_two]; simp [ξ]
        rw [hbr_sq, ← mul_assoc, mul_assoc ‖c‖]
        norm_cast; ring
      have hCbd := hbd ξ
      rw [hnorm_ξ] at hCbd
      have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hpow_le : torusBracket ξ ^ (4 - τ) ≤ C / ‖c‖ := by
        rw [le_div_iff₀ hc_pos, Real.rpow_sub (torusBracket_pos ξ), div_mul_eq_mul_div,
          div_le_iff₀ (Real.rpow_pos_of_pos (torusBracket_pos ξ) τ)]
        linarith
      have hK_lt : K₀ < torusBracket ξ ^ (4 - τ) := by
        have h1 : K₀ = (K₀ ^ (4 - τ)⁻¹) ^ (4 - τ) := by
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hdiff.ne', Real.rpow_one]
        rw [h1]
        exact Real.rpow_lt_rpow (by positivity) (hk_lt.trans hbr_gt) hdiff
      linarith [le_max_left (C / ‖c‖) 1]
    · intro hτ
      refine (hasTorusSymbolOrder_def _ _).mpr ⟨‖c‖, norm_pos_iff.mpr hc, fun ξ ↦ ?_⟩
      rw [torusSymbol_smul, norm_mul, norm_torusSymbol_torusLossDiagOp]
      have h10 : 1 + (ξ 0 : ℝ) ^ 2 ≤ torusBracket ξ ^ 2 := by
        rw [sq_torusBracket, Fin.sum_univ_two]; linarith [sq_nonneg (ξ 1 : ℝ)]
      calc ‖c‖ * (torusBracket ξ ^ 2 * (1 + (ξ 0 : ℝ) ^ 2))
          ≤ ‖c‖ * (torusBracket ξ ^ 2 * torusBracket ξ ^ 2) := by gcongr
        _ = ‖c‖ * torusBracket ξ ^ (4 : ℝ) := by norm_cast; ring
        _ ≤ ‖c‖ * torusBracket ξ ^ τ :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (one_le_torusBracket ξ) hτ) (norm_nonneg _)
  rw [hasTorusEssentialOrder_def, hset]; exact isGLB_Ici

private lemma isTorusGloballyHypoellipticWithLoss_smul_torusLossDiagOp
    {c : ℂ} (hc : 1 ≤ ‖c‖) :
    IsTorusGloballyHypoellipticWithLoss (c • torusLossDiagOp) 4 2 := by
  have hc_ne : c ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hinv := isScalarLeftInvariant_smul_torus c isScalarLeftInvariant_torusLossDiagOp
  have hDt₀ := hasScalarFormalTranspose_of_isScalarLeftInvariant hinv
  refine ⟨hasTorusEssentialOrder_smul_torusLossDiagOp hc_ne, by norm_num, hDt₀, fun s u hu ↦ ?_⟩
  rw [memSobolevSpace_torusScalar_iff] at hu ⊢
  have heq : ∀ ξ : Fin 2 → ℤ,
      distribFourierMatrix (scalarDistribExtension (c • torusLossDiagOp) hDt₀ u)
          (torusDualEquiv 2 ξ) ⟨0, by simp⟩ ⟨0, by simp⟩ =
        torusSymbol (c • torusLossDiagOp) ξ *
          distribFourierMatrix u (torusDualEquiv 2 ξ) ⟨0, by simp⟩ ⟨0, by simp⟩ := fun ξ ↦ by
    rw [distribFourierMatrix_scalarDistribExtension hinv hDt₀, Matrix.mul_apply]
    let i₀ : Fin (torusDualEquiv 2 ξ).model.dim := ⟨0, by simp⟩
    rw [Finset.sum_eq_single i₀]
    · simp only [i₀, scalarOpMatrixSymbol_torus_apply]
    · intro γ _ hγ; exfalso; apply hγ; ext; have := γ.isLt; simp at this; simp [i₀]; omega
    · intro h; exact absurd (Finset.mem_univ i₀) h
  refine Summable.of_nonneg_of_le
    (fun ξ ↦ mul_nonneg (Real.rpow_nonneg (torusBracket_nonneg ξ) _) (sq_nonneg _))
    (fun ξ ↦ ?_) hu
  rw [heq ξ, norm_mul, mul_pow]
  have hsym : torusBracket ξ ^ (2 : ℝ) ≤ ‖torusSymbol (c • torusLossDiagOp) ξ‖ := by
    rw [torusSymbol_smul, norm_mul, norm_torusSymbol_torusLossDiagOp, Real.rpow_two]
    calc torusBracket ξ ^ 2 = 1 * (torusBracket ξ ^ 2 * 1) := by ring
      _ ≤ ‖c‖ * (torusBracket ξ ^ 2 * (1 + (ξ 0 : ℝ) ^ 2)) := by
          gcongr; linarith [sq_nonneg (ξ 0 : ℝ)]
  have hj_pos := torusBracket_pos ξ
  have hpow : torusBracket ξ ^ (2 * (s + 4 - 2)) =
      torusBracket ξ ^ (2 * s) * (torusBracket ξ ^ (2 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast (torusBracket ξ ^ (2 : ℝ)) 2, ← Real.rpow_mul hj_pos.le,
      ← Real.rpow_add hj_pos]
    congr 1; push_cast; ring
  rw [hpow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.rpow_nonneg hj_pos.le _) hsym 2) (sq_nonneg _))
    (Real.rpow_nonneg hj_pos.le _)

/-- Sharpness of derivative loss `r_loss = 2` for `torusLossDiagOp`: no smaller loss `r' < 2`
satisfies `IsTorusGloballyHypoellipticWithLoss torusLossDiagOp 4 r'`. -/
theorem not_isTorusGloballyHypoellipticWithLoss_torusLossDiagOp_of_lt {r' : ℝ} (hr' : r' < 2) :
    ¬ IsTorusGloballyHypoellipticWithLoss torusLossDiagOp 4 r' := by
  intro hloss
  obtain ⟨C, V, hC, hbd⟩ :=
    isTorusGloballyHypoellipticWithLoss_symbol_lower_bound
      isScalarLeftInvariant_torusLossDiagOp hloss
  let η : ℕ → Fin 2 → ℤ := fun k i ↦ if i = 1 then (k : ℤ) else 0
  have hη_inj : Function.Injective η := fun a b hab ↦ by
    have h1 := congrFun hab 1
    simp only [η, ↓reduceIte] at h1
    exact_mod_cast h1
  let k₀ : ℕ := ⌈C⁻¹ ^ (2 - r')⁻¹⌉₊ + 1
  have hinf_nat : ({k : ℕ | k₀ ≤ k} \ (η ⁻¹' (V : Set (Fin 2 → ℤ)))).Infinite :=
    (Set.Ici_infinite k₀).sdiff (V.finite_toSet.preimage hη_inj.injOn)
  obtain ⟨k, hk_ge, hkV⟩ := hinf_nat.nonempty
  have hk_gt : C⁻¹ ^ (2 - r')⁻¹ < (k : ℝ) := by
    have h1 : C⁻¹ ^ (2 - r')⁻¹ < (k₀ : ℝ) := by
      have hceil : C⁻¹ ^ (2 - r')⁻¹ ≤ (⌈C⁻¹ ^ (2 - r')⁻¹⌉₊ : ℝ) := Nat.le_ceil _
      have hsucc : (⌈C⁻¹ ^ (2 - r')⁻¹⌉₊ : ℝ) < (k₀ : ℝ) := by
        exact_mod_cast Nat.lt_succ_self ⌈C⁻¹ ^ (2 - r')⁻¹⌉₊
      exact hceil.trans_lt hsucc
    have hk' : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast show k₀ ≤ k from hk_ge
    exact h1.trans_le hk'
  have hbr_gt : (k : ℝ) < torusBracket (η k) := by
    rw [torusBracket_apply]; apply Real.lt_sqrt_of_sq_lt; simp [η]
  have hnorm_η : ‖torusSymbol torusLossDiagOp (η k)‖ = torusBracket (η k) ^ (2 : ℝ) := by
    rw [norm_torusSymbol_torusLossDiagOp]; simp [η]
  have hCbd := hbd (η k) hkV
  rw [hnorm_η] at hCbd
  have hdiff_pos : 0 < 2 - r' := sub_pos.mpr hr'
  have hC_gt : C⁻¹ < torusBracket (η k) ^ (2 - r') := by
    have h1 : C⁻¹ = (C⁻¹ ^ (2 - r')⁻¹) ^ (2 - r') := by
      rw [← Real.rpow_mul (inv_nonneg.mpr hC.le), inv_mul_cancel₀ hdiff_pos.ne', Real.rpow_one]
    rw [h1]
    exact Real.rpow_lt_rpow (by positivity) (hk_gt.trans hbr_gt) hdiff_pos
  have hj_pos := torusBracket_pos (η k)
  have hpow : torusBracket (η k) ^ (4 - r') =
      torusBracket (η k) ^ (2 : ℝ) * torusBracket (η k) ^ (2 - r') := by
    rw [← Real.rpow_add hj_pos]; congr 1; ring
  have hprod : 1 < C * torusBracket (η k) ^ (2 - r') := by
    simpa [mul_inv_cancel₀ hC.ne'] using mul_lt_mul_of_pos_left hC_gt hC
  have hbad : torusBracket (η k) ^ (2 : ℝ) < C * torusBracket (η k) ^ (4 - r') := by
    rw [hpow, ← mul_assoc, mul_comm (C : ℝ), mul_assoc]
    exact lt_mul_of_one_lt_right (Real.rpow_pos_of_pos hj_pos _) hprod
  linarith

/-- `torusLossExampleSystem` is genuinely non-diagonal (`P 0 1 ≠ 0` and `P 1 0 ≠ 0`). -/
theorem torusLossExampleSystem_offDiag_ne_zero :
    torusLossExampleSystem 0 1 ≠ 0 ∧ torusLossExampleSystem 1 0 ≠ 0 :=
  torusTwoExampleSystem_offDiag_ne_zero

/-- Global hypoellipticity of the positive-loss non-diagonal $2 \times 2$ operator system
`torusLossExampleSystem` on $\mathbb{T}^2$, verified via `example_torus_loss_of_derivatives` with
$\tau_\ell = 0$, $\tau'_\ell = 4$, and sharp derivative loss $r_\ell = 2$. -/
theorem isSystemGloballyHypoelliptic_torusLossExampleSystem :
    IsSystemGloballyHypoelliptic torusLossExampleSystem := by
  have hP : ∀ j i : Fin 2, IsScalarLeftInvariant (torusLossExampleSystem j i) := by
    intro j i; fin_cases j <;> fin_cases i
    · exact isScalarLeftInvariant_torusLossDiagOp
    · exact isScalarLeftInvariant_id_torus 2
    · exact isScalarLeftInvariant_id_torus 2
    · exact isScalarLeftInvariant_smul_torus 2 isScalarLeftInvariant_torusLossDiagOp
  have hoff : HasTorusSymbolOrder
      (ContinuousLinearMap.id ℂ (SmoothFun (EuclideanSpace ℝ (Fin 2)) (Torus 2))) 0 :=
    (hasTorusSymbolOrder_def _ _).mpr ⟨1, zero_lt_one, fun ξ ↦ by simp⟩
  have h00 : IsTorusGloballyHypoellipticWithLoss torusLossDiagOp 4 2 := by
    simpa using isTorusGloballyHypoellipticWithLoss_smul_torusLossDiagOp (c := 1) (by norm_num)
  refine example_torus_loss_of_derivatives (by omega) hP fun ℓ ↦ ?_
  fin_cases ℓ <;> dsimp [torusLossExampleSystem]
  · exact ⟨0, 4, 2,
      fun i hi ↦ by fin_cases i <;> first | exact absurd rfl hi | exact hoff,
      fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | exact hoff,
      by norm_num, h00⟩
  · exact ⟨0, 4, 2,
      fun i hi ↦ by fin_cases i <;> first | exact hoff | exact absurd rfl hi,
      fun j hj ↦ by fin_cases j <;> first | exact hoff | exact absurd rfl hj,
      by norm_num, isTorusGloballyHypoellipticWithLoss_smul_torusLossDiagOp (c := 2) (by norm_num)⟩

end TorusWitnessSystems

end Papers.arxiv_2505_16958
