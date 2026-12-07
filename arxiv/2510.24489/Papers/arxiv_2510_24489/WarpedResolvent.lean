module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqian Qin, Yuchao Tang, Jigen Peng,
   "Nonlinear forward-backward-half forward splitting with momentum for monotone inclusions",
   arXiv:2510.24489 (arXiv:2510.24489v2), https://arxiv.org/abs/2510.24489. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2510_24489.Defs

/-!
# Three-Operator Sums, Warped Resolvents, and Deterministic Algorithm 3.1

Formalizes Section 3.0 of Qin, Tang, and Peng (`arXiv:2510.24489v2`, L336–385):

- Structured three-operator sum `threeOpSum A B C` and its maximal monotonicity
  (`isMaximalMonotone_threeOpSum`).
- Assumption 3.1 (`\label{assumption1}`, `Assumption3_1`).
- Proposition 3.1 (L360–362, `prop_3_1_warped_kernel`): `2 * γ⁻¹`-Lipschitzness, strong
  monotonicity, and maximal monotonicity of the nonlinear kernel `M_k`.
- Global single-valuedness and characterization of the warped resolvent `(M_k + A)⁻¹`
  (`warpedResolvent`, `existsUnique_warpedResolvent_eq`, `eq_warpedResolvent_iff`).
- Algorithm 3.1 (`\label{algorithm1}`, `detX`, `detY`, `detU`) and its per-step resolvent inclusion
  and momentum Lipschitz bound.
-/

public section

namespace Papers.arxiv_2510_24489

open Bornology Filter Set Topology MonotoneOperator VariationalAnalysis
open scoped InnerProductSpace NNReal

section DeterministicSetup

/-- Three-operator sum `A + B + C` for set-valued `A` and single-valued `B, C` (eq. `\label{ABC}`,
L81). -/
def threeOpSum {H : Type*} [Add H] (A : H → Set H) (B C : H → H) : H → Set H :=
  opAdd (opAdd A (ofFun B)) (ofFun C)

/-- Definitional unfolding of `threeOpSum`. -/
theorem threeOpSum_def {H : Type*} [Add H] (A : H → Set H) (B C : H → H) :
    threeOpSum A B C = opAdd (opAdd A (ofFun B)) (ofFun C) := by
  rfl

/-- Rewriting `threeOpSum A B C` as `opAdd A (ofFun (B + C))`. -/
theorem threeOpSum_eq_opAdd {H : Type*} [AddSemigroup H] (A : H → Set H) (B C : H → H) :
    threeOpSum A B C = opAdd A (ofFun fun x ↦ B x + C x) := by
  rw [threeOpSum_def, opAdd_assoc, opAdd_ofFun]

/-- Membership characterization for `threeOpSum`. -/
@[simp] theorem mem_threeOpSum_iff {H : Type*} [AddCommGroup H]
    {A : H → Set H} {B C : H → H} {x w : H} :
    w ∈ threeOpSum A B C x ↔ w - (B x + C x) ∈ A x := by
  rw [threeOpSum_eq_opAdd, mem_opAdd_iff]
  constructor
  · rintro ⟨u, hu, _, rfl, rfl⟩
    simpa using hu
  · intro hu
    exact ⟨w - (B x + C x), hu, B x + C x, rfl, sub_add_cancel w (B x + C x)⟩

/-- Zero-set membership for `threeOpSum` (eq. `\label{ABC}` / Assumption 3.1(iv), L352):
`x ∈ zer(A + B + C) ↔ -(B x + C x) ∈ A x`. -/
theorem mem_zeroSet_threeOpSum_iff {H : Type*} [AddCommGroup H]
    {A : H → Set H} {B C : H → H} {x : H} :
    x ∈ zeroSet (threeOpSum A B C) ↔ -(B x + C x) ∈ A x := by
  rw [mem_zeroSet_iff, mem_threeOpSum_iff, zero_sub]

/-- The warped resolvent operator `(M_k + A)⁻¹(z)` selecting the unique `y ∈ H` with
`z - M_k y ∈ A y` (totalized to `0` when no such `y` exists). -/
noncomputable def warpedResolvent {H : Type*} [AddCommGroup H]
    (Mk : H → H) (A : H → Set H) (z : H) : H := by
  classical
  exact if h : ∃ y : H, z - Mk y ∈ A y then Classical.choose h else 0

/-- Definitional unfolding of `warpedResolvent`. -/
theorem warpedResolvent_def {H : Type*} [AddCommGroup H]
    (Mk : H → H) (A : H → Set H) (z : H) :
    warpedResolvent Mk A z =
      (by classical exact if h : ∃ y : H, z - Mk y ∈ A y then Classical.choose h else 0) := by
  rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Nonnegativity of the Lipschitz constant in `IsMetricLipschitz`. -/
theorem IsMetricLipschitz.nonneg {S : H →L[ℝ] H} {L : ℝ} {T : H → H}
    (h : IsMetricLipschitz S L T) : 0 ≤ L :=
  (isMetricLipschitz_iff.mp h).1

/-- Pointwise bound of `IsMetricLipschitz`. -/
theorem IsMetricLipschitz.bound {S : H →L[ℝ] H} {L : ℝ} {T : H → H}
    (h : IsMetricLipschitz S L T) (x y : H) :
    metricNorm (metricInv S) (T x - T y) ≤ L * metricNorm S (x - y) :=
  (isMetricLipschitz_iff.mp h).2 x y

/-- Positivity of `β` in `IsMetricCocoercive`. -/
theorem IsMetricCocoercive.pos {S : H →L[ℝ] H} {β : ℝ} {T : H → H}
    (h : IsMetricCocoercive S β T) : 0 < β :=
  (isMetricCocoercive_iff.mp h).1

/-- Pointwise inequality of `IsMetricCocoercive`. -/
theorem IsMetricCocoercive.le_inner {S : H →L[ℝ] H} {β : ℝ} {T : H → H}
    (h : IsMetricCocoercive S β T) (x y : H) :
    β⁻¹ * metricNorm (metricInv S) (T x - T y) ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ :=
  (isMetricCocoercive_iff.mp h).2 x y

/-- Positivity of `ρ` in `IsStronglyMonotoneWrt`. -/
theorem IsStronglyMonotoneWrt.pos {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']
    {S : H' →L[ℝ] H'} {ρ : ℝ} {A : H' → Set H'}
    (h : IsStronglyMonotoneWrt S ρ A) : 0 < ρ :=
  (isStronglyMonotoneWrt_iff.mp h).1

/-- Pointwise inequality of `IsStronglyMonotoneWrt`. -/
theorem IsStronglyMonotoneWrt.le_inner {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℝ H'] {S : H' →L[ℝ] H'} {ρ : ℝ} {A : H' → Set H'}
    (h : IsStronglyMonotoneWrt S ρ A) {x y u v : H'} (hu : u ∈ A x) (hv : v ∈ A y) :
    ρ * metricNorm S (x - y) ^ 2 ≤ ⟪u - v, x - y⟫_ℝ :=
  (isStronglyMonotoneWrt_iff.mp h).2 hu hv

/-- Maximal monotonicity of `A + B + C` (used in Theorem 3.1 L525 and Theorem 4.1 L914): if
`S ∈ 𝒫(ℋ)`, `A` is maximally monotone, `B` is monotone and `μ`-Lipschitz w.r.t. `S`, and `C` is
`β⁻¹`-cocoercive w.r.t. `S`, then `threeOpSum A B C` is maximally monotone. -/
theorem isMaximalMonotone_threeOpSum {S : H →L[ℝ] H} (hS : IsStronglyPositiveSelfAdjoint S)
    {A : H → Set H} {B C : H → H} {μ β : ℝ}
    (hA : IsMaximalMonotone A) (hB_mono : IsMonotoneOperator B)
    (hB_lip : IsMetricLipschitz S μ B) (hC : IsMetricCocoercive S β C) :
    IsMaximalMonotone (threeOpSum A B C) := by
  rw [threeOpSum_eq_opAdd]
  have hBC_lip : IsMetricLipschitz S (μ + β) (fun x ↦ B x + C x) :=
    hB_lip.add hS (hC.isMetricLipschitz hS)
  obtain ⟨K, hK⟩ := hBC_lip.exists_lipschitzWith hS
  have hBC_mono : IsMonotoneOperator (fun x ↦ B x + C x) := fun x y ↦ by
    have h1 : 0 ≤ ⟪B x - B y, x - y⟫_ℝ := hB_mono x y
    have h2 : 0 ≤ ⟪C x - C y, x - y⟫_ℝ := hC.isMonotoneOperator x y
    have hsub : (B x + C x) - (B y + C y) = (B x - B y) + (C x - C y) := by abel
    change 0 ≤ ⟪(B x + C x) - (B y + C y), x - y⟫_ℝ
    rw [hsub, inner_add_left]
    linarith
  exact hA.add_ofFun_of_lipschitzWith hBC_mono hK

/-- Assumption 3.1 (`\label{assumption1}`, L338–357) for the deterministic nonlinear FBHF algorithm
with momentum. -/
structure Assumption3_1 (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H)
    (M : ℕ → H → H) (γSeq LSeq : ℕ → ℝ) (μ β γ : ℝ) : Prop where
  /-- `S ∈ 𝒫(ℋ)` (Assumption 3.1(ii),(iii)). -/
  mem_P : IsStronglyPositiveSelfAdjoint S
  /-- (i) `A : H → 2^H` is maximally monotone. -/
  maximalMonotone_A : IsMaximalMonotone A
  /-- (ii) `B : H → H` is single-valued monotone. -/
  monotone_B : IsMonotoneOperator B
  /-- (ii) `B : H → H` is `μ`-Lipschitz continuous with respect to `S`. -/
  lipschitz_B : IsMetricLipschitz S μ B
  /-- (iii) `C : H → H` is `β⁻¹`-cocoercive with respect to `S` (`β > 0`). -/
  cocoercive_C : IsMetricCocoercive S β C
  /-- (iv) `zer(A + B + C)` is nonempty. -/
  nonempty_sol : (zeroSet (threeOpSum A B C)).Nonempty
  /-- (v) `γ_k M_k - S` is `L_k`-Lipschitz continuous with respect to `S` for all `k ∈ ℕ`. -/
  lipschitz_kernel : ∀ k : ℕ, IsMetricLipschitz S (LSeq k) (fun x ↦ γSeq k • M k x - S x)
  /-- (v) `0 ≤ L_k` for all `k ∈ ℕ`. -/
  L_nonneg : ∀ k : ℕ, 0 ≤ LSeq k
  /-- (v) `L_k < 1` for all `k ∈ ℕ`. -/
  L_lt_one : ∀ k : ℕ, LSeq k < 1
  /-- (v) Uniform positive lower bound `γ > 0` on step sizes. -/
  γ_pos : 0 < γ
  /-- (v) `γ_k ≥ γ` for all `k ∈ ℕ`. -/
  γ_ge : ∀ k : ℕ, γ ≤ γSeq k

/-- Positivity `0 < γ_k` for every `k ∈ ℕ` under Assumption 3.1. -/
theorem Assumption3_1.γSeq_pos {S : H →L[ℝ] H} {A : H → Set H} {B C : H → H}
    {M : ℕ → H → H} {γSeq LSeq : ℕ → ℝ} {μ β γ : ℝ}
    (hAssump : Assumption3_1 S A B C M γSeq LSeq μ β γ) (k : ℕ) : 0 < γSeq k :=
  hAssump.γ_pos.trans_le (hAssump.γ_ge k)

/-- Proposition 3.1, part 1 (L360–362): if `S ∈ 𝒫(ℋ)`, `γ_k ≥ γ > 0`, `L_k < 1`, and `γ_k M_k - S`
is `L_k`-Lipschitz w.r.t. `S`, then `M_k` is `2 * γ⁻¹`-Lipschitz continuous w.r.t. `S`. -/
theorem warpedKernel_isMetricLipschitz {S : H →L[ℝ] H} (hS : IsStronglyPositiveSelfAdjoint S)
    {Mk : H → H} {γk Lk γ : ℝ} (hγ : 0 < γ) (hγk : γ ≤ γk) (hLk : Lk < 1)
    (hLip : IsMetricLipschitz S Lk (fun x ↦ γk • Mk x - S x)) :
    IsMetricLipschitz S (2 * γ⁻¹) Mk := by
  have hγk_pos : 0 < γk := hγ.trans_le hγk
  refine isMetricLipschitz_iff.mpr ⟨by positivity, fun x y ↦ ?_⟩
  have hdecomp : γk • (Mk x - Mk y) =
      ((γk • Mk x - S x) - (γk • Mk y - S y)) + S (x - y) := by
    rw [smul_sub, map_sub]
    abel
  have hmul : γk * metricNorm (metricInv S) (Mk x - Mk y) ≤ (Lk + 1) * metricNorm S (x - y) := by
    calc
      γk * metricNorm (metricInv S) (Mk x - Mk y)
          = |γk| * metricNorm (metricInv S) (Mk x - Mk y) := by rw [abs_of_pos hγk_pos]
      _ = metricNorm (metricInv S) (γk • (Mk x - Mk y)) := (metricNorm_smul _ _ _).symm
      _ = metricNorm (metricInv S) (((γk • Mk x - S x) - (γk • Mk y - S y)) + S (x - y)) := by
        rw [hdecomp]
      _ ≤ metricNorm (metricInv S) ((γk • Mk x - S x) - (γk • Mk y - S y)) +
            metricNorm (metricInv S) (S (x - y)) :=
        hS.metricInv.metricNorm_add_le _ _
      _ ≤ Lk * metricNorm S (x - y) + metricNorm S (x - y) := by
        rw [metricNorm_metricInv_apply hS]
        exact add_le_add (hLip.bound x y) le_rfl
      _ = (Lk + 1) * metricNorm S (x - y) := by ring
  have hstep1 : metricNorm (metricInv S) (Mk x - Mk y) ≤
      ((Lk + 1) / γk) * metricNorm S (x - y) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hγk_pos]
    linarith
  have hcoef : (Lk + 1) / γk ≤ 2 * γ⁻¹ := by
    calc
      (Lk + 1) / γk ≤ 2 / γk := div_le_div_of_nonneg_right (by linarith) hγk_pos.le
      _ ≤ 2 / γ := div_le_div_of_nonneg_left (by positivity) hγ hγk
      _ = 2 * γ⁻¹ := div_eq_mul_inv 2 γ
  exact hstep1.trans (mul_le_mul_of_nonneg_right hcoef (metricNorm_nonneg S (x - y)))

/-- Proposition 3.1, part 2 (L360–362): if `S ∈ 𝒫(ℋ)`, `γ_k > 0`, `L_k < 1`, and `γ_k M_k - S` is
`L_k`-Lipschitz w.r.t. `S`, then `M_k` is `((1 - L_k) / γ_k)`-strongly monotone w.r.t. `S`. -/
theorem warpedKernel_isStronglyMonotoneWrt {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) {Mk : H → H} {γk Lk : ℝ}
    (hγk : 0 < γk) (hLk : Lk < 1)
    (hLip : IsMetricLipschitz S Lk (fun x ↦ γk • Mk x - S x)) :
    IsStronglyMonotoneWrt S ((1 - Lk) / γk) (ofFun Mk) := by
  refine isStronglyMonotoneWrt_iff.mpr ⟨div_pos (sub_pos.mpr hLk) hγk, ?_⟩
  rintro x y _ _ rfl rfl
  have hdecomp : γk • (Mk x - Mk y) =
      S (x - y) + ((γk • Mk x - S x) - (γk • Mk y - S y)) := by
    rw [smul_sub, map_sub]
    abel
  have hcs : -Lk * metricNorm S (x - y) ^ 2 ≤
      ⟪(γk • Mk x - S x) - (γk • Mk y - S y), x - y⟫_ℝ := by
    have habs := abs_inner_le_metricNorm_metricInv_mul_metricNorm hS
      ((γk • Mk x - S x) - (γk • Mk y - S y)) (x - y)
    have hle : metricNorm (metricInv S) ((γk • Mk x - S x) - (γk • Mk y - S y)) *
        metricNorm S (x - y) ≤ Lk * metricNorm S (x - y) ^ 2 := by
      calc
        metricNorm (metricInv S) ((γk • Mk x - S x) - (γk • Mk y - S y)) * metricNorm S (x - y)
            ≤ (Lk * metricNorm S (x - y)) * metricNorm S (x - y) :=
          mul_le_mul_of_nonneg_right (hLip.bound x y) (metricNorm_nonneg S (x - y))
        _ = Lk * metricNorm S (x - y) ^ 2 := by ring
    linarith [abs_le.mp habs]
  have hγ_in : (1 - Lk) * metricNorm S (x - y) ^ 2 ≤ γk * ⟪Mk x - Mk y, x - y⟫_ℝ := by
    have hid : γk * ⟪Mk x - Mk y, x - y⟫_ℝ =
        metricNorm S (x - y) ^ 2 + ⟪(γk • Mk x - S x) - (γk • Mk y - S y), x - y⟫_ℝ := by
      calc
        γk * ⟪Mk x - Mk y, x - y⟫_ℝ = ⟪γk • (Mk x - Mk y), x - y⟫_ℝ :=
          (real_inner_smul_left _ _ _).symm
        _ = ⟪S (x - y), x - y⟫_ℝ + ⟪(γk • Mk x - S x) - (γk • Mk y - S y), x - y⟫_ℝ := by
          rw [hdecomp, inner_add_left]
        _ = metricNorm S (x - y) ^ 2 + ⟪(γk • Mk x - S x) - (γk • Mk y - S y), x - y⟫_ℝ := by
          rw [hS.metricNorm_sq, real_inner_comm]
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hγk]
  linarith

/-- Proposition 3.1, part 3 (L360–362): if `S ∈ 𝒫(ℋ)`, `γ_k > 0`, `L_k < 1`, and `γ_k M_k - S` is
`L_k`-Lipschitz w.r.t. `S`, then `ofFun M_k` is maximally monotone. -/
theorem warpedKernel_isMaximalMonotone {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) {Mk : H → H} {γk Lk : ℝ}
    (hγk : 0 < γk) (hLk : Lk < 1)
    (hLip : IsMetricLipschitz S Lk (fun x ↦ γk • Mk x - S x)) :
    IsMaximalMonotone (ofFun Mk) := by
  have hLipM : IsMetricLipschitz S (2 * γk⁻¹) Mk :=
    warpedKernel_isMetricLipschitz hS hγk le_rfl hLk hLip
  obtain ⟨K, hK⟩ := hLipM.exists_lipschitzWith hS
  have hStr : IsStronglyMonotoneWrt S ((1 - Lk) / γk) (ofFun Mk) :=
    warpedKernel_isStronglyMonotoneWrt hS hγk hLk hLip
  have hMono : IsMonotoneOperator Mk := isSetMonotone_ofFun_iff.mp hStr.isSetMonotone
  exact isMaximalMonotone_ofFun_of_continuous hMono hK.continuous

/-- Proposition 3.1 (`\cite{Morin}`, L360–362): under Assumption 3.1(v), for every `k ∈ ℕ`, `M_k`
is `2 * γ⁻¹`-Lipschitz continuous w.r.t. `S`, maximally monotone, and strongly monotone w.r.t.
`S` (with modulus `(1 - L_k) / γ_k > 0`). -/
theorem prop_3_1_warped_kernel {S : H →L[ℝ] H} (hS : IsStronglyPositiveSelfAdjoint S)
    {M : ℕ → H → H} {γSeq LSeq : ℕ → ℝ} {γ : ℝ} (hγ : 0 < γ) (hγ_ge : ∀ k, γ ≤ γSeq k)
    (hL_lt : ∀ k, LSeq k < 1)
    (hLip : ∀ k, IsMetricLipschitz S (LSeq k) (fun x ↦ γSeq k • M k x - S x)) (k : ℕ) :
    IsMetricLipschitz S (2 * γ⁻¹) (M k) ∧
      IsMaximalMonotone (ofFun (M k)) ∧
      IsStronglyMonotoneWrt S ((1 - LSeq k) / γSeq k) (ofFun (M k)) :=
  ⟨warpedKernel_isMetricLipschitz hS hγ (hγ_ge k) (hL_lt k) (hLip k),
   warpedKernel_isMaximalMonotone hS (hγ.trans_le (hγ_ge k)) (hL_lt k) (hLip k),
   warpedKernel_isStronglyMonotoneWrt hS (hγ.trans_le (hγ_ge k)) (hL_lt k) (hLip k)⟩

/-- Global single-valuedness of `(M_k + A)⁻¹` (Section 1 L180 & Section 3 L377): if `S ∈ 𝒫(ℋ)`,
`A` is maximally monotone, `γ_k > 0`, `L_k < 1`, and `γ_k M_k - S` is `L_k`-Lipschitz w.r.t. `S`,
then for every `z ∈ H` there exists a unique `y ∈ H` such that `z - M_k y ∈ A y`. -/
theorem existsUnique_warpedResolvent_eq {S : H →L[ℝ] H} (hS : IsStronglyPositiveSelfAdjoint S)
    {A : H → Set H} (hA : IsMaximalMonotone A) {Mk : H → H} {γk Lk : ℝ}
    (hγk : 0 < γk) (hLk : Lk < 1)
    (hLip : IsMetricLipschitz S Lk (fun x ↦ γk • Mk x - S x)) (z : H) :
    ∃! y : H, z - Mk y ∈ A y := by
  have hLipM : IsMetricLipschitz S (2 * γk⁻¹) Mk :=
    warpedKernel_isMetricLipschitz hS hγk le_rfl hLk hLip
  obtain ⟨K, hK⟩ := hLipM.exists_lipschitzWith hS
  have hStrM : IsStronglyMonotoneWrt S ((1 - Lk) / γk) (ofFun Mk) :=
    warpedKernel_isStronglyMonotoneWrt hS hγk hLk hLip
  have hMonoM : IsMonotoneOperator Mk := isSetMonotone_ofFun_iff.mp hStrM.isSetMonotone
  have hMaxAM : IsMaximalMonotone (opAdd A (ofFun Mk)) :=
    hA.add_ofFun_of_lipschitzWith hMonoM hK
  obtain ⟨μ₀, hμ₀_pos, hStr_std⟩ := hStrM.exists_isSetStronglyMonotone hS
  have hStrAM : IsSetStronglyMonotone μ₀ (opAdd A (ofFun Mk)) := by
    rintro x y _ _ ⟨u₁, hu₁, _, rfl, rfl⟩ ⟨u₂, hu₂, _, rfl, rfl⟩
    have hsub : (u₁ + Mk x) - (u₂ + Mk y) = (u₁ - u₂) + (Mk x - Mk y) := by abel
    rw [hsub, inner_add_right]
    have h1 : 0 ≤ ⟪x - y, u₁ - u₂⟫_ℝ := hA.1 hu₁ hu₂
    have h2 : μ₀ * ‖x - y‖ ^ 2 ≤ ⟪x - y, Mk x - Mk y⟫_ℝ :=
      hStr_std (mem_ofFun_iff.mpr rfl) (mem_ofFun_iff.mpr rfl)
    linarith
  have hMaxShift : IsMaximalMonotone
      (opAdd (opAdd A (ofFun Mk)) (ofFun fun y ↦ -(μ₀ • y))) :=
    hMaxAM.sub_smul_id_of_isSetStronglyMonotone hμ₀_pos.le hStrAM
  obtain ⟨y, ⟨w, ⟨_, ⟨u, hu, _, rfl, rfl⟩, _, rfl, rfl⟩, hw_eq⟩, -⟩ :=
    hMaxShift.existsUnique_resolvent_eq (inv_pos.mpr hμ₀_pos) (μ₀⁻¹ • z)
  have hz_eq : u + Mk y = z := by
    have hsmul := congrArg (μ₀ • ·) hw_eq
    simp only [smul_add, smul_smul, mul_inv_cancel₀ hμ₀_pos.ne', one_smul] at hsmul
    calc
      u + Mk y = μ₀ • y + ((u + Mk y) + -(μ₀ • y)) := by abel
      _ = z := hsmul
  have hy_mem : z - Mk y ∈ A y := by
    have hsub : z - Mk y = u := by
      calc
        z - Mk y = (u + Mk y) - Mk y := by rw [hz_eq]
        _ = u := add_sub_cancel_right u (Mk y)
    exact hsub ▸ hu
  refine ⟨y, hy_mem, fun y' hy' ↦ ?_⟩
  have h1 : 0 ≤ ⟪(z - Mk y') - (z - Mk y), y' - y⟫_ℝ := by
    simpa [real_inner_comm] using hA.1 hy' hy_mem
  have h2 : ((1 - Lk) / γk) * metricNorm S (y' - y) ^ 2 ≤ ⟪Mk y' - Mk y, y' - y⟫_ℝ :=
    hStrM.le_inner (mem_ofFun_iff.mpr rfl) (mem_ofFun_iff.mpr rfl)
  have hsum : ((z - Mk y') - (z - Mk y)) + (Mk y' - Mk y) = 0 := by abel
  have hle0 : ((1 - Lk) / γk) * metricNorm S (y' - y) ^ 2 ≤ 0 := by
    have h0 : ⟪((z - Mk y') - (z - Mk y)) + (Mk y' - Mk y), y' - y⟫_ℝ = 0 := by
      rw [hsum, inner_zero_left]
    rw [inner_add_left] at h0
    linarith
  have hsq0 : metricNorm S (y' - y) ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hle0 (div_pos (sub_pos.mpr hLk) hγk)
  exact sub_eq_zero.mp (hS.metricNorm_eq_zero_iff.mp
    (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))

/-- Inclusion specification of `warpedResolvent`: `z - M_k (warpedResolvent M_k A z) ∈ A (...)`. -/
theorem warpedResolvent_mem {S : H →L[ℝ] H} (hS : IsStronglyPositiveSelfAdjoint S)
    {A : H → Set H} (hA : IsMaximalMonotone A) {Mk : H → H} {γk Lk : ℝ}
    (hγk : 0 < γk) (hLk : Lk < 1)
    (hLip : IsMetricLipschitz S Lk (fun x ↦ γk • Mk x - S x)) (z : H) :
    z - Mk (warpedResolvent Mk A z) ∈ A (warpedResolvent Mk A z) := by
  obtain ⟨y, hy, -⟩ := existsUnique_warpedResolvent_eq hS hA hγk hLk hLip z
  have hex : ∃ y : H, z - Mk y ∈ A y := ⟨y, hy⟩
  rw [warpedResolvent_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact Classical.choose_spec hex

/-- Characterization `y = (M_k + A)⁻¹(z) ↔ z - M_k y ∈ A y` (eq. `\label{2}`, L405–409, and eq.
`\label{20}`, L737–740). -/
theorem eq_warpedResolvent_iff {S : H →L[ℝ] H} (hS : IsStronglyPositiveSelfAdjoint S)
    {A : H → Set H} (hA : IsMaximalMonotone A) {Mk : H → H} {γk Lk : ℝ}
    (hγk : 0 < γk) (hLk : Lk < 1)
    (hLip : IsMetricLipschitz S Lk (fun x ↦ γk • Mk x - S x)) {y z : H} :
    y = warpedResolvent Mk A z ↔ z - Mk y ∈ A y := by
  constructor
  · rintro rfl
    exact warpedResolvent_mem hS hA hγk hLk hLip z
  · intro hy
    obtain ⟨_, -, huniq⟩ := existsUnique_warpedResolvent_eq hS hA hγk hLk hLip z
    exact (huniq y hy).trans (huniq _ (warpedResolvent_mem hS hA hγk hLk hLip z)).symm

/-- When `S = Id` and `M_k = γ⁻¹ Id`, `warpedResolvent M_k A z` coincides with the standard
resolvent `J_{γ A}(γ • z)` (used in Remark 3.1(ii)–(iv)). -/
theorem warpedResolvent_smul_id_eq_resolvent {A : H → Set H} (hA : IsMaximalMonotone A)
    {γ : ℝ} (hγ : 0 < γ) (z : H) :
    warpedResolvent (fun x : H ↦ γ⁻¹ • x) A z = resolvent A γ (γ • z) := by
  have hLip : IsMetricLipschitz (ContinuousLinearMap.id ℝ H) 0
      (fun x : H ↦ γ • (γ⁻¹ • x) - ContinuousLinearMap.id ℝ H x) := by
    refine isMetricLipschitz_iff.mpr ⟨le_rfl, fun x y ↦ ?_⟩
    simp [smul_smul, mul_inv_cancel₀ hγ.ne']
  rw [eq_comm, eq_warpedResolvent_iff isStronglyPositiveSelfAdjoint_id hA hγ zero_lt_one hLip]
  have hmem : γ⁻¹ • (γ • z - resolvent A γ (γ • z)) ∈ A (resolvent A γ (γ • z)) :=
    hA.sub_resolvent_mem hγ (γ • z)
  have hsub : γ⁻¹ • (γ • z - resolvent A γ (γ • z)) = z - γ⁻¹ • resolvent A γ (γ • z) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
  rwa [hsub] at hmem

/-- State `(x_k, u_k)` of Algorithm 3.1 (`\label{algorithm1}`, L364–384): deterministic nonlinear
forward-backward-half forward splitting with momentum. -/
noncomputable def detNFBHFState (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H)
    (M : ℕ → H → H) (γSeq : ℕ → ℝ) (x₀ u₀ : H) : ℕ → H × H
  | 0 => (x₀, u₀)
  | k + 1 =>
    let xk := (detNFBHFState S A B C M γSeq x₀ u₀ k).1
    let uk := (detNFBHFState S A B C M γSeq x₀ u₀ k).2
    let yk := warpedResolvent (M k) A (M k xk - (B xk + C xk) + (γSeq k)⁻¹ • uk)
    (yk - γSeq k • metricInv S (B yk) + γSeq k • metricInv S (B xk),
     (γSeq k • M k yk - S yk) - (γSeq k • M k xk - S xk))

/-- Primal sequence `x_k` generated by Algorithm 3.1 (`\label{algorithm1}`, L378). -/
noncomputable def detX (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H)
    (M : ℕ → H → H) (γSeq : ℕ → ℝ) (x₀ u₀ : H) (k : ℕ) : H :=
  (detNFBHFState S A B C M γSeq x₀ u₀ k).1

/-- Momentum sequence `u_k` generated by Algorithm 3.1 (`\label{algorithm1}`, L379). -/
noncomputable def detU (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H)
    (M : ℕ → H → H) (γSeq : ℕ → ℝ) (x₀ u₀ : H) (k : ℕ) : H :=
  (detNFBHFState S A B C M γSeq x₀ u₀ k).2

/-- Auxiliary warped-resolvent sequence `y_k` generated by Algorithm 3.1 (`\label{algorithm1}`,
L377). -/
noncomputable def detY (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H)
    (M : ℕ → H → H) (γSeq : ℕ → ℝ) (x₀ u₀ : H) (k : ℕ) : H :=
  warpedResolvent (M k) A
    (M k (detX S A B C M γSeq x₀ u₀ k) -
      (B (detX S A B C M γSeq x₀ u₀ k) + C (detX S A B C M γSeq x₀ u₀ k)) +
      (γSeq k)⁻¹ • detU S A B C M γSeq x₀ u₀ k)

/-- Initial iterate `x_0` of Algorithm 3.1. -/
@[simp] theorem detX_zero (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H)
    (M : ℕ → H → H) (γSeq : ℕ → ℝ) (x₀ u₀ : H) :
    detX S A B C M γSeq x₀ u₀ 0 = x₀ := by rfl

/-- Initial momentum `u_0` of Algorithm 3.1. -/
@[simp] theorem detU_zero (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H)
    (M : ℕ → H → H) (γSeq : ℕ → ℝ) (x₀ u₀ : H) :
    detU S A B C M γSeq x₀ u₀ 0 = u₀ := by rfl

/-- Definitional equation for `y_k` in Algorithm 3.1 (eq. `\label{algorithm_1}`, L377). -/
theorem detY_def (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H)
    (M : ℕ → H → H) (γSeq : ℕ → ℝ) (x₀ u₀ : H) (k : ℕ) :
    detY S A B C M γSeq x₀ u₀ k =
      warpedResolvent (M k) A
        (M k (detX S A B C M γSeq x₀ u₀ k) -
          (B (detX S A B C M γSeq x₀ u₀ k) + C (detX S A B C M γSeq x₀ u₀ k)) +
          (γSeq k)⁻¹ • detU S A B C M γSeq x₀ u₀ k) := by rfl

/-- Step equation for `x_{k+1}` in Algorithm 3.1 (eq. `\label{algorithm_1}`, L378). -/
@[simp] theorem detX_succ (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H)
    (M : ℕ → H → H) (γSeq : ℕ → ℝ) (x₀ u₀ : H) (k : ℕ) :
    detX S A B C M γSeq x₀ u₀ (k + 1) =
      detY S A B C M γSeq x₀ u₀ k -
        γSeq k • metricInv S (B (detY S A B C M γSeq x₀ u₀ k)) +
        γSeq k • metricInv S (B (detX S A B C M γSeq x₀ u₀ k)) := by rfl

/-- Step equation for `u_{k+1}` in Algorithm 3.1 (eq. `\label{algorithm_1}`, L379). -/
@[simp] theorem detU_succ (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H)
    (M : ℕ → H → H) (γSeq : ℕ → ℝ) (x₀ u₀ : H) (k : ℕ) :
    detU S A B C M γSeq x₀ u₀ (k + 1) =
      (γSeq k • M k (detY S A B C M γSeq x₀ u₀ k) - S (detY S A B C M γSeq x₀ u₀ k)) -
        (γSeq k • M k (detX S A B C M γSeq x₀ u₀ k) - S (detX S A B C M γSeq x₀ u₀ k)) := by rfl

/-- Resolvent inclusion eq. `\label{2}` (L409) for Algorithm 3.1:
`M_k x_k - M_k y_k - (B + C) x_k + γ_k⁻¹ u_k ∈ A y_k`. -/
theorem detY_inclusion {S : H →L[ℝ] H} {A : H → Set H} {B C : H → H}
    {M : ℕ → H → H} {γSeq LSeq : ℕ → ℝ} {μ β γ : ℝ}
    (hAssump : Assumption3_1 S A B C M γSeq LSeq μ β γ) (x₀ u₀ : H) (k : ℕ) :
    M k (detX S A B C M γSeq x₀ u₀ k) - M k (detY S A B C M γSeq x₀ u₀ k) -
        (B (detX S A B C M γSeq x₀ u₀ k) + C (detX S A B C M γSeq x₀ u₀ k)) +
        (γSeq k)⁻¹ • detU S A B C M γSeq x₀ u₀ k ∈
      A (detY S A B C M γSeq x₀ u₀ k) := by
  have hmem := warpedResolvent_mem hAssump.mem_P hAssump.maximalMonotone_A
    (hAssump.γSeq_pos k) (hAssump.L_lt_one k) (hAssump.lipschitz_kernel k)
    (M k (detX S A B C M γSeq x₀ u₀ k) -
      (B (detX S A B C M γSeq x₀ u₀ k) + C (detX S A B C M γSeq x₀ u₀ k)) +
      (γSeq k)⁻¹ • detU S A B C M γSeq x₀ u₀ k)
  rw [← detY_def] at hmem
  convert hmem using 1
  abel

/-- Lipschitz bound on `u_{k+1}` in Algorithm 3.1:
`‖u_{k+1}‖_{S⁻¹} ≤ L_k * ‖y_k - x_k‖_S`. -/
theorem metricNorm_detU_succ_le {S : H →L[ℝ] H} {A : H → Set H} {B C : H → H}
    {M : ℕ → H → H} {γSeq LSeq : ℕ → ℝ} {μ β γ : ℝ}
    (hAssump : Assumption3_1 S A B C M γSeq LSeq μ β γ) (x₀ u₀ : H) (k : ℕ) :
    metricNorm (metricInv S) (detU S A B C M γSeq x₀ u₀ (k + 1)) ≤
      LSeq k * metricNorm S (detY S A B C M γSeq x₀ u₀ k - detX S A B C M γSeq x₀ u₀ k) := by
  rw [detU_succ]
  exact (hAssump.lipschitz_kernel k).bound _ _

end DeterministicSetup

end Papers.arxiv_2510_24489
