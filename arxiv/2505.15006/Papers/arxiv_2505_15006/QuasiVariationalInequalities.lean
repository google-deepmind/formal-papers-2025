module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phan Quoc Khanh, Le Ba Khiet, "On the
   Equilibria Computation of Set-Valued Lur'e Dynamical Systems", arXiv:2505.15006,
   https://arxiv.org/abs/2505.15006. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.InverseVariationalInequality
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Papers.arxiv_2505_15006.Equilibria

/-!
# Applications to Quasi-Variational Inequalities (Section 4)

This module formalizes Section 4 of Phan Quoc Khanh and Le Ba Khiet, *On the Equilibria Computation
of Set-Valued Lur'e Dynamical Systems* (`arXiv:2505.15006`):

1. **Equivalence between specialized Lur'e inclusions and quasi-variational inequalities
   (Proposition 3, and Remark)**:
   for $B = C = I$ and $\mathcal{F} = N_\Omega$,
   $$0 \in f(x^*) + (N_\Omega^{-1} + D)^{-1}(x^*) \iff 0 \in f(x^*) + N_{K(x^*)}(x^*)$$
   where $K(x) := \Omega - D f(x)$ (`qviMovingSet`, `IsQVISol`, `proposition3_inclusion_iff_qvi`,
   `remark_inclusion_iff_shifted_op`).
2. **Resolvent formula for $(N_\Omega^{-1} + D)^{-1}$ (Corollary 1)**:
   specialization of Lemma 1 to $\mathcal{F} = N_\Omega$ for nonempty closed convex $\Omega$
   (`corollary1_resolvent_normalConeInvAdd`).
3. **Inverse moduli and reduction to a strongly monotone variational inequality (Lemma 6, and
   Proposition 4)**:
   if $f$ is $\mu$-strongly monotone and $L$-Lipschitz, then $f^{-1}$ is $(\mu / L^2)$-strongly
   monotone and $\mu^{-1}$-Lipschitz (`lemma6_inv_stronglyMonotone_and_lipschitz`), and under
   $D \ge 0$ solving the QVI $0 \in f(x^*) + N_{K(x^*)}(x^*)$ reduces equivalently via
   $y^* = x^* + D f(x^*)$ to the uniquely solvable strongly monotone variational inequality
   $0 \in (f^{-1} + D)^{-1}(y^*) + N_\Omega(y^*)$ with strongly monotone Lipschitz
   $(f^{-1} + D)^{-1}$ (`dualResolvOp`, `mem_opInv_invAdd_ofFun_iff`,
   `proposition4_qvi_iff_dual_stronglyMonotone_vi`).

## Main declarations

- `qviMovingSet`, `mem_qviMovingSet_iff`, `qviMovingSet_eq_image`, `IsQVISol`, `isQVISol_iff`.
- `proposition3_inclusion_iff_qvi`, `proposition3_inclusion_iff_shifted_normalCone`,
  `remark_inclusion_iff_shifted_op`, `corollary1_resolvent_normalConeInvAdd`.
- `lemma6_inv_stronglyMonotone_and_lipschitz`, `dualResolvOp`, `mem_opInv_invAdd_ofFun_iff`,
  `proposition4_qvi_iff_dual_stronglyMonotone_vi`.

## Source correspondence

Anchored to `Khanh_Khiet_2025.tex` (`arXiv:2505.15006v1`, Section 4):
- Proposition 3 (compiled Proposition 10): `qviMovingSet`, `IsQVISol`, `isQVISol_iff`,
  `proposition3_inclusion_iff_qvi`, `proposition3_inclusion_iff_shifted_normalCone`.
- Remark (compiled Remark 6): `remark_inclusion_iff_shifted_op`.
- Corollary 1 (compiled Corollary 11): `corollary1_resolvent_normalConeInvAdd`.
- Lemma 6 (compiled Lemma 12): `lemma6_inv_stronglyMonotone_and_lipschitz`.
- Proposition 4 (compiled Proposition 13): `dualResolvOp`, `mem_opInv_invAdd_ofFun_iff`,
  `proposition4_qvi_iff_dual_stronglyMonotone_vi`.

## Formalization Notes

- `corollary1_resolvent_normalConeInvAdd` and `proposition4_qvi_iff_dual_stronglyMonotone_vi`
  make explicit the Sections 2–4 standing assumptions ($\Omega$ nonempty, closed, and convex;
  $D \ge 0$; and $f$ $L$-Lipschitz continuous in Proposition 4).
-/

public section

open MonotoneOperator Set VariationalAnalysis
open scoped InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2505_15006

/-! ### Equivalence with Quasi-Variational Inequalities and Corollary 1 -/

section QVIEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The state-dependent moving constraint set
$K(x) := \Omega - D f(x) = \{z \mid z + D f(x) \in \Omega\}$
of the quasi-variational inequality (`Khanh_Khiet_2025.tex:616`). -/
@[nolint defsWithUnderscore]
def qviMovingSet (Ω : Set H) (D : H →L[ℝ] H) (f : H → H) (x : H) : Set H :=
  {z : H | z + D (f x) ∈ Ω}

/-- Membership characterization for `qviMovingSet`. -/
@[simp, grind =]
theorem mem_qviMovingSet_iff {Ω : Set H} {D : H →L[ℝ] H} {f : H → H} {x z : H} :
    z ∈ qviMovingSet Ω D f x ↔ z + D (f x) ∈ Ω := Iff.rfl

/-- Image form $K(x) = \{y - D f(x) \mid y \in \Omega\}$. -/
theorem qviMovingSet_eq_image (Ω : Set H) (D : H →L[ℝ] H) (f : H → H) (x : H) :
    qviMovingSet Ω D f x = (fun y ↦ y - D (f x)) '' Ω := by
  ext z
  simp only [mem_qviMovingSet_iff, Set.mem_image]
  constructor
  · intro hz
    exact ⟨z + D (f x), hz, add_sub_cancel_right z (D (f x))⟩
  · rintro ⟨y, hy, rfl⟩
    rwa [sub_add_cancel]

/-- Predicate asserting that $x^* \in H$ solves the quasi-variational inequality
$0 \in f(x^*) + N_{K(x^*)}(x^*)$ where $K(x^*) = \Omega - D f(x^*)$. -/
@[nolint defsWithUnderscore]
def IsQVISol (Ω : Set H) (D : H →L[ℝ] H) (f : H → H) (x : H) : Prop :=
  0 ∈ opAdd (ofFun f) (convexNormalCone (qviMovingSet Ω D f x)) x

/-- Variational-inequality characterization of `IsQVISol`:
$x^* + D f(x^*) \in \Omega$ and $\langle -f(x^*), y - (x^* + D f(x^*)) \rangle \le 0$ for all
$y \in \Omega$. -/
theorem isQVISol_iff {Ω : Set H} {D : H →L[ℝ] H} {f : H → H} {x : H} :
    IsQVISol Ω D f x ↔ x + D (f x) ∈ Ω ∧ ∀ y ∈ Ω, ⟪-f x, y - (x + D (f x))⟫_ℝ ≤ 0 := by
  rw [IsQVISol, mem_opAdd_iff]
  constructor
  · rintro ⟨_, rfl, v, hv, hv_sum⟩
    have hv_eq : v = -f x := eq_neg_of_add_eq_zero_right hv_sum
    rw [hv_eq, mem_convexNormalCone_iff] at hv
    refine ⟨hv.1, fun y hy ↦ ?_⟩
    have hy' : y - D (f x) ∈ qviMovingSet Ω D f x := by
      rw [mem_qviMovingSet_iff, sub_add_cancel]
      exact hy
    have hineq := hv.2 (y - D (f x)) hy'
    have hdiff : (y - D (f x)) - x = y - (x + D (f x)) := by abel
    rwa [hdiff] at hineq
  · rintro ⟨hxΩ, hvi⟩
    refine ⟨f x, rfl, -f x, ?_, add_neg_cancel _⟩
    rw [mem_convexNormalCone_iff]
    refine ⟨hxΩ, fun z hz ↦ ?_⟩
    have hdiff : z - x = (z + D (f x)) - (x + D (f x)) := by abel
    rw [hdiff]
    exact hvi (z + D (f x)) hz

/-- **Remark**: for any operator $\mathcal{F} : H \to \mathcal{P}(H)$,
$0 \in f(x^*) + (\mathcal{F}^{-1} + D)^{-1}(x^*) \iff
0 \in f(x^*) + \mathcal{F}(x^* + D f(x^*))$. -/
theorem remark_inclusion_iff_shifted_op (f : H → H) (D : H →L[ℝ] H) (F : H → Set H) (x : H) :
    0 ∈ opAdd (ofFun f) (opInv (opAdd (opInv F) (ofFun D))) x ↔
      0 ∈ opAdd (ofFun f) (fun z ↦ F (z + D (f z))) x := by
  rw [mem_opAdd_iff, mem_opAdd_iff]
  constructor
  · rintro ⟨_, rfl, lam, hlam, hsum⟩
    have hlam_eq : lam = -f x := eq_neg_of_add_eq_zero_right hsum
    rw [hlam_eq, mem_opInv_iff, mem_opAdd_iff] at hlam
    obtain ⟨p, hp, _, rfl, hpq⟩ := hlam
    rw [mem_opInv_iff] at hp
    have hp_eq : p = x + D (f x) := by
      have h1 : p = x - D (-f x) := eq_sub_of_add_eq hpq
      rw [h1, map_neg, sub_neg_eq_add]
    refine ⟨f x, rfl, -f x, ?_, add_neg_cancel _⟩
    rwa [← hp_eq]
  · rintro ⟨_, rfl, lam, hlam, hsum⟩
    have hlam_eq : lam = -f x := eq_neg_of_add_eq_zero_right hsum
    rw [hlam_eq] at hlam
    refine ⟨f x, rfl, -f x, ?_, add_neg_cancel _⟩
    rw [mem_opInv_iff, mem_opAdd_iff]
    refine ⟨x + D (f x), ?_, D (-f x), rfl, ?_⟩
    · rwa [mem_opInv_iff]
    · rw [map_neg]
      abel

/-- Shifted normal-cone form of Proposition 3:
$0 \in f(x^*) + (N_\Omega^{-1} + D)^{-1}(x^*) \iff
0 \in f(x^*) + N_\Omega(x^* + D f(x^*))$. -/
theorem proposition3_inclusion_iff_shifted_normalCone (Ω : Set H) (D : H →L[ℝ] H) (f : H → H)
    (x : H) :
    0 ∈ opAdd (ofFun f) (opInv (opAdd (opInv (convexNormalCone Ω)) (ofFun D))) x ↔
      0 ∈ opAdd (ofFun f) (fun z ↦ convexNormalCone Ω (z + D (f z))) x :=
  remark_inclusion_iff_shifted_op f D (convexNormalCone Ω) x

/-- **Proposition 3**: the monotone inclusion
$0 \in f(x^*) + (N_\Omega^{-1} + D)^{-1}(x^*)$ is equivalent to the quasi-variational inequality
$0 \in f(x^*) + N_{K(x^*)}(x^*)$ with moving set $K(x^*) = \Omega - D f(x^*)$. -/
theorem proposition3_inclusion_iff_qvi (Ω : Set H) (D : H →L[ℝ] H) (f : H → H) (x : H) :
    0 ∈ opAdd (ofFun f) (opInv (opAdd (opInv (convexNormalCone Ω)) (ofFun D))) x ↔
      IsQVISol Ω D f x := by
  rw [proposition3_inclusion_iff_shifted_normalCone, isQVISol_iff, mem_opAdd_iff]
  constructor
  · rintro ⟨_, rfl, v, hv, hsum⟩
    have hv_eq : v = -f x := eq_neg_of_add_eq_zero_right hsum
    rw [hv_eq, mem_convexNormalCone_iff] at hv
    exact hv
  · rintro ⟨hxΩ, hvi⟩
    refine ⟨f x, rfl, -f x, ?_, add_neg_cancel _⟩
    rw [mem_convexNormalCone_iff]
    exact ⟨hxΩ, hvi⟩

/-- **Corollary 1**: for nonempty closed convex $\Omega$, positive semidefinite
$D$, and $\gamma > 0$, letting $\mathcal{C} := (N_\Omega^{-1} + D)^{-1}$ and
$E := (\gamma I + D)^{-1}$,
$$y = J_{\gamma \mathcal{C}}(x) \iff y = E(\gamma J^E_{N_\Omega}(E x) + D x).$$ -/
theorem corollary1_resolvent_normalConeInvAdd [CompleteSpace H] {Ω : Set H}
    (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    {D : H →L[ℝ] H} (hD : IsPosSemidef D) {γ : ℝ} (hγ : 0 < γ) (x y : H) :
    y = resolvent (opInv (opAdd (opInv (convexNormalCone Ω)) (ofFun D))) γ x ↔
      y = invAddSmulOp hγ hD
        (γ • metricResolvent (invAddSmulOp hγ hD) (convexNormalCone Ω) (invAddSmulOp hγ hD x) +
          D x) :=
  lemma1_resolvent_invAdd_iff
    (isMaximalMonotone_convexNormalCone hΩ_ne hΩ_closed hΩ_conv) hD hγ x y

end QVIEquivalence

/-! ### Lemma 6 and Proposition 4: Reduction to a Strongly Monotone VI -/

section StronglyMonotoneQVI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The inverse equivalence $f \simeq f^{-1}$ of a $\mu$-strongly monotone ($\mu > 0$) and
$L$-Lipschitz ($L > 0$) operator $f : H \to H$. -/
@[nolint defsWithUnderscore]
noncomputable def stronglyMonotoneEquiv {f : H → H} {μ L : ℝ}
    (hstr : IsStronglyMonotoneOperator μ f) (hμ : 0 < μ) (hL : 0 < L)
    (hlip : ∀ u v : H, ‖f u - f v‖ ≤ L * ‖u - v‖) : H ≃ H :=
  hstr.toEquiv hμ <|
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [Real.coe_toNNReal L hL.le, dist_eq_norm, dist_eq_norm]
      exact hlip u v

/-- Forward evaluation of `stronglyMonotoneEquiv`: `(stronglyMonotoneEquiv ...) x = f x`. -/
@[simp]
theorem stronglyMonotoneEquiv_apply {f : H → H} {μ L : ℝ}
    (hstr : IsStronglyMonotoneOperator μ f) (hμ : 0 < μ) (hL : 0 < L)
    (hlip : ∀ u v : H, ‖f u - f v‖ ≤ L * ‖u - v‖) (x : H) :
    stronglyMonotoneEquiv hstr hμ hL hlip x = f x :=
  hstr.toEquiv_apply hμ _ x

/-- Inverse evaluation of `stronglyMonotoneEquiv`: `f ((stronglyMonotoneEquiv ...).symm y) = y`. -/
theorem apply_stronglyMonotoneEquiv_symm {f : H → H} {μ L : ℝ}
    (hstr : IsStronglyMonotoneOperator μ f) (hμ : 0 < μ) (hL : 0 < L)
    (hlip : ∀ u v : H, ‖f u - f v‖ ≤ L * ‖u - v‖) (y : H) :
    f ((stronglyMonotoneEquiv hstr hμ hL hlip).symm y) = y :=
  hstr.apply_toEquiv_symm hμ _ y

/-- **Lemma 6**: if $f : H \to H$ is $\mu$-strongly monotone ($\mu > 0$) and
$L$-Lipschitz ($L > 0$), then $f^{-1}$ is $(\mu / L^2)$-strongly monotone and
$\mu^{-1}$-Lipschitz continuous. -/
theorem lemma6_inv_stronglyMonotone_and_lipschitz {f : H → H} {μ L : ℝ}
    (hstr : IsStronglyMonotoneOperator μ f) (hμ : 0 < μ) (hL : 0 < L)
    (hlip : ∀ u v : H, ‖f u - f v‖ ≤ L * ‖u - v‖) :
    IsStronglyMonotoneOperator (μ / L ^ 2) (stronglyMonotoneEquiv hstr hμ hL hlip).symm ∧
      ∀ u v : H,
        ‖(stronglyMonotoneEquiv hstr hμ hL hlip).symm u -
          (stronglyMonotoneEquiv hstr hμ hL hlip).symm v‖ ≤ μ⁻¹ * ‖u - v‖ := by
  have hLipW : LipschitzWith (Real.toNNReal L) f :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [Real.coe_toNNReal L hL.le, dist_eq_norm, dist_eq_norm]
      exact hlip u v
  have hK_pos : 0 < Real.toNNReal L := Real.toNNReal_pos.mpr hL
  have hsym_str := hstr.isStronglyMonotoneOperator_symm hμ hLipW hK_pos
  rw [Real.coe_toNNReal L hL.le] at hsym_str
  exact ⟨hsym_str, hstr.norm_toEquiv_symm_sub_le hμ hLipW⟩

/-- Single-valued inverse operator $(f^{-1} + D)^{-1} : H \to H$ for $\mu$-strongly monotone
$L$-Lipschitz $f$ and positive semidefinite bounded linear $D$. -/
@[nolint defsWithUnderscore]
noncomputable def dualResolvOp (D : H →L[ℝ] H) (hD : IsPosSemidef D)
    {f : H → H} {μ L : ℝ} (hstr : IsStronglyMonotoneOperator μ f) (hμ : 0 < μ)
    (hL : 0 ≤ L) (hlip : ∀ u v : H, ‖f u - f v‖ ≤ L * ‖u - v‖) : H → H :=
  let L₁ : ℝ := L + 1
  have hL₁_pos : 0 < L₁ := by linarith
  have hLipW₁ : LipschitzWith (Real.toNNReal L₁) f :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [Real.coe_toNNReal L₁ hL₁_pos.le, dist_eq_norm, dist_eq_norm]
      calc ‖f u - f v‖ ≤ L * ‖u - v‖ := hlip u v
        _ ≤ (L + 1) * ‖u - v‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  let e := hstr.toEquiv hμ hLipW₁
  let T_dual : H → H := fun y ↦ e.symm y + D y
  have hT_str : IsStronglyMonotoneOperator (μ / L₁ ^ 2) T_dual := fun u v ↦ by
    have h1 := (lemma6_inv_stronglyMonotone_and_lipschitz hstr hμ hL₁_pos fun a b ↦ by
      calc ‖f a - f b‖ ≤ L * ‖a - b‖ := hlip a b
        _ ≤ L₁ * ‖a - b‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).1 u v
    dsimp only [stronglyMonotoneEquiv] at h1
    dsimp only [T_dual]
    rw [show (e.symm u + D u) - (e.symm v + D v) =
        (e.symm u - e.symm v) + D (u - v) by rw [map_sub]; abel,
      inner_add_left]
    linarith [isPosSemidef_iff.mp hD (u - v)]
  have hμ_dual_pos : 0 < μ / L₁ ^ 2 := div_pos hμ (sq_pos_of_pos hL₁_pos)
  let L_dual : ℝ := max (μ⁻¹ + ‖D‖ + 1) (μ + 1)
  have hL_dual_pos : 0 < L_dual := lt_max_of_lt_right (by linarith)
  have hT_lipW : LipschitzWith (Real.toNNReal L_dual) T_dual := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.coe_toNNReal L_dual hL_dual_pos.le, dist_eq_norm, dist_eq_norm]
    dsimp only [T_dual]
    rw [show (e.symm u + D u) - (e.symm v + D v) =
        (e.symm u - e.symm v) + D (u - v) by rw [map_sub]; abel]
    have hle_sum : μ⁻¹ + ‖D‖ ≤ L_dual := le_trans (by linarith) (le_max_left _ _)
    calc ‖(e.symm u - e.symm v) + D (u - v)‖
        ≤ ‖e.symm u - e.symm v‖ + ‖D (u - v)‖ := norm_add_le _ _
      _ ≤ μ⁻¹ * ‖u - v‖ + ‖D‖ * ‖u - v‖ :=
          add_le_add (hstr.norm_toEquiv_symm_sub_le hμ hLipW₁ u v) (D.le_opNorm _)
      _ = (μ⁻¹ + ‖D‖) * ‖u - v‖ := by ring
      _ ≤ L_dual * ‖u - v‖ := mul_le_mul_of_nonneg_right hle_sum (norm_nonneg _)
  (hT_str.toEquiv hμ_dual_pos hT_lipW).symm

/-- Relational characterization of `dualResolvOp`: $w \in (f^{-1} + D)^{-1}(y)$ if and only if
$w = \mathrm{dualResolvOp}(y)$. -/
theorem mem_opInv_invAdd_ofFun_iff (D : H →L[ℝ] H) (hD : IsPosSemidef D)
    {f : H → H} {μ L : ℝ} (hstr : IsStronglyMonotoneOperator μ f) (hμ : 0 < μ)
    (hL : 0 ≤ L) (hlip : ∀ u v : H, ‖f u - f v‖ ≤ L * ‖u - v‖) (y w : H) :
    w ∈ opInv (opAdd (opInv (ofFun f)) (ofFun D)) y ↔
      w = dualResolvOp D hD hstr hμ hL hlip y := by
  let L₁ : ℝ := L + 1
  have hL₁_pos : 0 < L₁ := by linarith
  have hLipW₁ : LipschitzWith (Real.toNNReal L₁) f :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [Real.coe_toNNReal L₁ hL₁_pos.le, dist_eq_norm, dist_eq_norm]
      calc ‖f u - f v‖ ≤ L * ‖u - v‖ := hlip u v
        _ ≤ (L + 1) * ‖u - v‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  let e := hstr.toEquiv hμ hLipW₁
  let T_dual : H → H := fun z ↦ e.symm z + D z
  have hT_str : IsStronglyMonotoneOperator (μ / L₁ ^ 2) T_dual := fun u v ↦ by
    have h1 := (lemma6_inv_stronglyMonotone_and_lipschitz hstr hμ hL₁_pos fun a b ↦ by
      calc ‖f a - f b‖ ≤ L * ‖a - b‖ := hlip a b
        _ ≤ L₁ * ‖a - b‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).1 u v
    dsimp only [stronglyMonotoneEquiv] at h1
    dsimp only [T_dual]
    rw [show (e.symm u + D u) - (e.symm v + D v) =
        (e.symm u - e.symm v) + D (u - v) by rw [map_sub]; abel,
      inner_add_left]
    linarith [isPosSemidef_iff.mp hD (u - v)]
  have hμ_dual_pos : 0 < μ / L₁ ^ 2 := div_pos hμ (sq_pos_of_pos hL₁_pos)
  let L_dual : ℝ := max (μ⁻¹ + ‖D‖ + 1) (μ + 1)
  have hL_dual_pos : 0 < L_dual := lt_max_of_lt_right (by linarith)
  have hT_lipW : LipschitzWith (Real.toNNReal L_dual) T_dual := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.coe_toNNReal L_dual hL_dual_pos.le, dist_eq_norm, dist_eq_norm]
    dsimp only [T_dual]
    rw [show (e.symm u + D u) - (e.symm v + D v) =
        (e.symm u - e.symm v) + D (u - v) by rw [map_sub]; abel]
    have hle_sum : μ⁻¹ + ‖D‖ ≤ L_dual := le_trans (by linarith) (le_max_left _ _)
    calc ‖(e.symm u - e.symm v) + D (u - v)‖
        ≤ ‖e.symm u - e.symm v‖ + ‖D (u - v)‖ := norm_add_le _ _
      _ ≤ μ⁻¹ * ‖u - v‖ + ‖D‖ * ‖u - v‖ :=
          add_le_add (hstr.norm_toEquiv_symm_sub_le hμ hLipW₁ u v) (D.le_opNorm _)
      _ = (μ⁻¹ + ‖D‖) * ‖u - v‖ := by ring
      _ ≤ L_dual * ‖u - v‖ := mul_le_mul_of_nonneg_right hle_sum (norm_nonneg _)
  let eDual := hT_str.toEquiv hμ_dual_pos hT_lipW
  have heDual_eq : dualResolvOp D hD hstr hμ hL hlip = eDual.symm := rfl
  rw [heDual_eq, mem_opInv_iff, mem_opAdd_iff]
  constructor
  · rintro ⟨p, hp, _, rfl, hpq⟩
    rw [mem_opInv_iff, mem_ofFun_iff] at hp
    have hpe : p = e.symm w := by
      rw [hp]
      exact (hstr.toEquiv_symm_apply hμ hLipW₁ p).symm
    have hTw : T_dual w = y := by
      dsimp only [T_dual]
      rw [← hpe, hpq]
    exact (eDual.symm_apply_eq.mpr hTw.symm).symm
  · rintro rfl
    refine ⟨e.symm (eDual.symm y), ?_, D (eDual.symm y), rfl, ?_⟩
    · rw [mem_opInv_iff, mem_ofFun_iff]
      exact (hstr.apply_toEquiv_symm hμ hLipW₁ _).symm
    · exact hT_str.apply_toEquiv_symm hμ_dual_pos hT_lipW y

/-- **Proposition 4** (compiled Proposition 13, `Khanh_Khiet_2025.tex:653-661`): if
$f : H \to H$ is $\mu$-strongly monotone ($\mu > 0$) and $L$-Lipschitz ($L \ge 0$),
$D : H \to_L H$ is positive semidefinite, and $\Omega \subseteq H$ is nonempty, closed, and
convex, then $(f^{-1} + D)^{-1}$ (`dualResolvOp`) is strongly monotone and Lipschitz continuous,
$x^*$ solves the QVI (`Khanh_Khiet_2025.tex:616`) if and only if $y^* = x^* + D f(x^*)$ is the
unique solution of the strongly monotone variational inequality
$$0 \in (f^{-1} + D)^{-1}(y^*) + N_\Omega(y^*),$$
and the QVI (`Khanh_Khiet_2025.tex:616`) admits a unique solution. -/
theorem proposition4_qvi_iff_dual_stronglyMonotone_vi {Ω : Set H}
    (hΩ_ne : Ω.Nonempty) (hΩ_closed : IsClosed Ω) (hΩ_conv : Convex ℝ Ω)
    {D : H →L[ℝ] H} (hD : IsPosSemidef D)
    {f : H → H} {μ L : ℝ} (hstr : IsStronglyMonotoneOperator μ f) (hμ : 0 < μ)
    (hL : 0 ≤ L) (hlip : ∀ u v : H, ‖f u - f v‖ ≤ L * ‖u - v‖) :
    (∃ μ_dual > 0, IsStronglyMonotoneOperator μ_dual (dualResolvOp D hD hstr hμ hL hlip)) ∧
    (∃ L_dual > 0, ∀ u v : H,
      ‖dualResolvOp D hD hstr hμ hL hlip u - dualResolvOp D hD hstr hμ hL hlip v‖ ≤
        L_dual * ‖u - v‖) ∧
    (∀ x : H,
      IsQVISol Ω D f x ↔
        GameTheory.IsVariationalInequalitySol Ω (dualResolvOp D hD hstr hμ hL hlip)
            (x + D (f x)) ∧
          0 ∈ opAdd (ofFun (dualResolvOp D hD hstr hμ hL hlip)) (convexNormalCone Ω)
            (x + D (f x))) ∧
    (∃! yStar : H,
      GameTheory.IsVariationalInequalitySol Ω (dualResolvOp D hD hstr hμ hL hlip) yStar) ∧
    (∃! xStar : H, IsQVISol Ω D f xStar) := by
  let L₁ : ℝ := L + 1
  have hL₁_pos : 0 < L₁ := by linarith
  have hLipW₁ : LipschitzWith (Real.toNNReal L₁) f :=
    LipschitzWith.of_dist_le_mul fun u v ↦ by
      rw [Real.coe_toNNReal L₁ hL₁_pos.le, dist_eq_norm, dist_eq_norm]
      calc ‖f u - f v‖ ≤ L * ‖u - v‖ := hlip u v
        _ ≤ (L + 1) * ‖u - v‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  let e := hstr.toEquiv hμ hLipW₁
  let T_dual : H → H := fun y ↦ e.symm y + D y
  have hT_str : IsStronglyMonotoneOperator (μ / L₁ ^ 2) T_dual := fun u v ↦ by
    have h1 := (lemma6_inv_stronglyMonotone_and_lipschitz hstr hμ hL₁_pos fun a b ↦ by
      calc ‖f a - f b‖ ≤ L * ‖a - b‖ := hlip a b
        _ ≤ L₁ * ‖a - b‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).1 u v
    dsimp only [stronglyMonotoneEquiv] at h1
    dsimp only [T_dual]
    rw [show (e.symm u + D u) - (e.symm v + D v) =
        (e.symm u - e.symm v) + D (u - v) by rw [map_sub]; abel,
      inner_add_left]
    linarith [isPosSemidef_iff.mp hD (u - v)]
  have hμ_dual_pos : 0 < μ / L₁ ^ 2 := div_pos hμ (sq_pos_of_pos hL₁_pos)
  let L_dual : ℝ := max (μ⁻¹ + ‖D‖ + 1) (μ + 1)
  have hL_dual_pos : 0 < L_dual := lt_max_of_lt_right (by linarith)
  have hT_lipW : LipschitzWith (Real.toNNReal L_dual) T_dual := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [Real.coe_toNNReal L_dual hL_dual_pos.le, dist_eq_norm, dist_eq_norm]
    dsimp only [T_dual]
    rw [show (e.symm u + D u) - (e.symm v + D v) =
        (e.symm u - e.symm v) + D (u - v) by rw [map_sub]; abel]
    have hle_sum : μ⁻¹ + ‖D‖ ≤ L_dual := le_trans (by linarith) (le_max_left _ _)
    calc ‖(e.symm u - e.symm v) + D (u - v)‖
        ≤ ‖e.symm u - e.symm v‖ + ‖D (u - v)‖ := norm_add_le _ _
      _ ≤ μ⁻¹ * ‖u - v‖ + ‖D‖ * ‖u - v‖ :=
          add_le_add (hstr.norm_toEquiv_symm_sub_le hμ hLipW₁ u v) (D.le_opNorm _)
      _ = (μ⁻¹ + ‖D‖) * ‖u - v‖ := by ring
      _ ≤ L_dual * ‖u - v‖ := mul_le_mul_of_nonneg_right hle_sum (norm_nonneg _)
  let eDual := hT_str.toEquiv hμ_dual_pos hT_lipW
  have heDual_eq : dualResolvOp D hD hstr hμ hL hlip = eDual.symm := rfl
  rw [heDual_eq]
  have hvi_iff_nc : ∀ y : H,
      GameTheory.IsVariationalInequalitySol Ω eDual.symm y ↔
        0 ∈ opAdd (ofFun eDual.symm) (convexNormalCone Ω) y := by
    intro y
    rw [GameTheory.isVariationalInequalitySol_iff, mem_opAdd_iff]
    constructor
    · rintro ⟨hyΩ, hvi⟩
      refine ⟨eDual.symm y, rfl, -eDual.symm y, ?_, add_neg_cancel _⟩
      rw [mem_convexNormalCone_iff]
      refine ⟨hyΩ, fun z hz ↦ ?_⟩
      rw [inner_neg_left]
      linarith [hvi z hz]
    · rintro ⟨_, rfl, v, hv, hsum⟩
      have hv_eq : v = -eDual.symm y := eq_neg_of_add_eq_zero_right hsum
      rw [hv_eq, mem_convexNormalCone_iff] at hv
      refine ⟨hv.1, fun z hz ↦ ?_⟩
      have h1 := hv.2 z hz
      rw [inner_neg_left] at h1
      linarith
  have hdual_eq : ∀ x : H, eDual.symm (x + D (f x)) = f x := by
    intro x
    apply eDual.injective
    rw [Equiv.apply_symm_apply]
    dsimp only [eDual]
    rw [hT_str.toEquiv_apply]
    dsimp only [T_dual]
    have hfx : e.symm (f x) = x := hstr.toEquiv_symm_apply hμ hLipW₁ x
    rw [hfx]
  have hpoint : ∀ x : H,
      IsQVISol Ω D f x ↔
        GameTheory.IsVariationalInequalitySol Ω eDual.symm (x + D (f x)) ∧
          0 ∈ opAdd (ofFun eDual.symm) (convexNormalCone Ω) (x + D (f x)) := by
    intro x
    rw [← hvi_iff_nc, and_self, isQVISol_iff, GameTheory.isVariationalInequalitySol_iff,
      hdual_eq x]
    refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
    rw [inner_neg_left, real_inner_comm]
    constructor <;> intro h <;> linarith
  have hinv_mod := lemma6_inv_stronglyMonotone_and_lipschitz hT_str hμ_dual_pos hL_dual_pos
    fun u v ↦ by
      simpa only [Real.coe_toNNReal L_dual hL_dual_pos.le, dist_eq_norm] using
        hT_lipW.dist_le_mul u v
  dsimp only [stronglyMonotoneEquiv] at hinv_mod
  have hα_pos : 0 < (μ / L₁ ^ 2) / L_dual ^ 2 :=
    div_pos hμ_dual_pos (sq_pos_of_pos hL_dual_pos)
  have hα_le : (μ / L₁ ^ 2) / L_dual ^ 2 ≤ (μ / L₁ ^ 2)⁻¹ := by
    have h1 : μ / L₁ ^ 2 ≤ L_dual := by
      have hL₁_ge : (1 : ℝ) ≤ L₁ := by dsimp only [L₁]; linarith
      have hL₁_sq : (1 : ℝ) ≤ L₁ ^ 2 := by nlinarith
      have hdiv_le : μ / L₁ ^ 2 ≤ μ := by
        rw [div_le_iff₀ (sq_pos_of_pos hL₁_pos)]
        nlinarith
      exact hdiv_le.trans (le_trans (by linarith) (le_max_right _ _))
    rw [div_le_iff₀ (sq_pos_of_pos hL_dual_pos)]
    have hprod : 1 ≤ (μ / L₁ ^ 2)⁻¹ * L_dual := by
      rw [inv_mul_eq_div, one_le_div hμ_dual_pos]
      exact h1
    calc μ / L₁ ^ 2 ≤ L_dual := h1
      _ = L_dual * 1 := by ring
      _ ≤ L_dual * ((μ / L₁ ^ 2)⁻¹ * L_dual) :=
          mul_le_mul_of_nonneg_left hprod hL_dual_pos.le
      _ = (μ / L₁ ^ 2)⁻¹ * L_dual ^ 2 := by ring
  have huniq_y : ∃! yStar : H, GameTheory.IsVariationalInequalitySol Ω eDual.symm yStar :=
    GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone hΩ_ne
      hΩ_closed.isComplete hΩ_conv hα_pos hα_le (fun _ _ _ _ ↦ hinv_mod.1 _ _)
      fun _ _ _ _ ↦ hinv_mod.2 _ _
  refine ⟨⟨(μ / L₁ ^ 2) / L_dual ^ 2, hα_pos, hinv_mod.1⟩,
    ⟨(μ / L₁ ^ 2)⁻¹, inv_pos.mpr hμ_dual_pos, hinv_mod.2⟩, hpoint, huniq_y, ?_⟩
  obtain ⟨yStar, hyStar_vi, hyStar_uniq⟩ := huniq_y
  let xStar : H := yStar - D (eDual.symm yStar)
  have hxStar_rel : xStar + D (f xStar) = yStar := by
    have hT_y : T_dual (eDual.symm yStar) = yStar :=
      hT_str.apply_toEquiv_symm hμ_dual_pos hT_lipW yStar
    have he_eq : e.symm (eDual.symm yStar) = xStar := by
      dsimp only [T_dual] at hT_y
      dsimp only [xStar]
      exact eq_sub_of_add_eq hT_y
    have hfxStar : f xStar = eDual.symm yStar := by
      rw [← he_eq]
      exact hstr.apply_toEquiv_symm hμ hLipW₁ (eDual.symm yStar)
    dsimp only [xStar]
    rw [hfxStar]
    abel
  refine ⟨xStar, ?_, fun z hz ↦ ?_⟩
  · dsimp only
    rw [hpoint xStar, hxStar_rel]
    exact ⟨hyStar_vi, (hvi_iff_nc yStar).mp hyStar_vi⟩
  · have hz_vi := ((hpoint z).mp hz).1
    have hzy : z + D (f z) = yStar := hyStar_uniq (z + D (f z)) hz_vi
    have hfz : f z = eDual.symm yStar := by
      rw [← hdual_eq z, hzy]
    calc z = (z + D (f z)) - D (f z) := (add_sub_cancel_right _ _).symm
      _ = yStar - D (eDual.symm yStar) := by rw [hzy, hfz]
      _ = xStar := rfl

end StronglyMonotoneQVI

end Papers.arxiv_2505_15006
