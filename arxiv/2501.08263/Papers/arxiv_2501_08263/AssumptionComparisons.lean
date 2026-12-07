module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TaeHo Yoon, Sayantan Choudhury, Nicolas
   Loizou, "Multiplayer Federated Learning: Reaching Equilibrium with Less Communication",
   arXiv:2501.08263 (v1), https://arxiv.org/abs/2501.08263. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08263.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LaxMilgram

/-!
# Assumption Comparisons, Equilibrium Bridges, and Personalized FL

Formalizes the game-theoretic equilibrium bridges, Personalized Federated Learning equivalence
(`1_arxiv.tex:329-340`), and Appendix D.1 assumption comparisons (`1_arxiv.tex:1452-1520`) from
Yoon–Choudhury–Loizou (`arXiv:2501.08263v2`):

- **Equilibrium & strong-monotonicity bridges**: `isEquilibrium_iff_jointGrad_eq_zero`,
  `hasQSM_of_hasCVX_of_isStronglyMonotoneOperator`, and Lax–Milgram existence/uniqueness helpers
  for affine strongly monotone games.
- **Personalized FL equivalence** (`1_arxiv.tex:329-340`): `pflGame`, `pflGlobalObj`,
  `isEquilibrium_pflGame_iff`, and `isMinOn_pflGlobalObj_iff_isEquilibrium`.
- **Cocoercivity & Lipschitz-SM comparisons** (`1_arxiv.tex:1452-1520`): `(COCO) → (CVX), (SM),
  (SCO)` and `(CVX) + μ-SM + M-Lip → (QSM), (SCO) (M²/μ), (SM) (L_max ≤ M)`.
-/

public section

open scoped InnerProductSpace NNReal
open PaperLib.Optimization.FirstOrder

namespace Papers.arxiv_2501_08263

section CommonBridges

private lemma piLp_norm_sq_eq_sum {ι : Type*} {E : ι → Type*} [Fintype ι]
    [∀ i, SeminormedAddCommGroup (E i)] (x : PiLp 2 E) : ‖x‖ ^ 2 = ∑ i : ι, ‖x.ofLp i‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 E x

private lemma piLp_inner_eq_sum {ι : Type*} {E : ι → Type*} [Fintype ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] (x y : PiLp 2 E) :
    ⟪x, y⟫_ℝ = ∑ i : ι, ⟪x.ofLp i, y.ofLp i⟫_ℝ := by
  simpa [RCLike.inner_apply, mul_comm] using PiLp.inner_apply (𝕜 := ℝ) x y

private lemma norm_ofLp_le {ι : Type*} {E : ι → Type*} [Fintype ι]
    [∀ i, SeminormedAddCommGroup (E i)] (x : PiLp 2 E) (i : ι) : ‖x.ofLp i‖ ≤ ‖x‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| piLp_norm_sq_eq_sum x ▸
    Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x.ofLp j‖) (Finset.mem_univ i)

private lemma inner_updatePlayer_sub {ι : Type*} {E : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    (u x : PiLp 2 E) (i : ι) (y z : E i) :
    ⟪u, updatePlayer x i z - updatePlayer x i y⟫_ℝ = ⟪u.ofLp i, z - y⟫_ℝ := by
  rw [piLp_inner_eq_sum, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]; simp

private lemma norm_updatePlayer_sub_updatePlayer {ι : Type*} {E : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, NormedAddCommGroup (E i)]
    (x : PiLp 2 E) (i : ι) (y z : E i) : ‖updatePlayer x i y - updatePlayer x i z‖ = ‖y - z‖ := by
  rw [show updatePlayer x i y = updatePlayer (updatePlayer x i z) i y from
    (updatePlayer_idem x i z y).symm, norm_updatePlayer_sub_self, updatePlayer_self]

private lemma hasGradientAt_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f g : H → ℝ} {f' g' x : H} (hf : HasGradientAt f f' x)
    (hg : HasGradientAt g g' x) : HasGradientAt (fun y ↦ f y + g y) (f' + g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add]; exact hf.hasFDerivAt.add hg.hasFDerivAt

/-- Under `(CVX)`, equilibrium is equivalent to vanishing of `jointGrad G xStar`. -/
theorem isEquilibrium_iff_jointGrad_eq_zero {ι : Type*} {E : ι → Type*} [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {G : MpFLGame ι E} (hcvx : HasCVX G) (xStar : PiLp 2 E) :
    IsEquilibrium G.f xStar ↔ jointGrad G xStar = 0 := by
  simp only [isEquilibrium_iff, PiLp.ext_iff, jointGrad_apply, WithLp.ofLp_zero, Pi.zero_apply]
  exact forall_congr' fun i ↦ by simpa [IsMinOn, IsMinFilter, Filter.eventually_principal] using
    isMinOn_iff_gradient_eq_zero_of_convexOn (hcvx i xStar).1 (hcvx i xStar).2 (x := xStar.ofLp i)

/-- Under `(CVX)`, `μ`-strong monotonicity (`0 < μ`) and `jointGrad G xStar = 0` imply `(QSM)`. -/
theorem hasQSM_of_hasCVX_of_isStronglyMonotoneOperator {ι : Type*} {E : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] {G : MpFLGame ι E}
    (hcvx : HasCVX G) {μ : ℝ} (hμ : 0 < μ) (hsm : IsStronglyMonotoneOperator μ (jointGrad G))
    {xStar : PiLp 2 E} (hxStar : jointGrad G xStar = 0) : HasQSM G xStar μ :=
  ⟨⟨(isEquilibrium_iff_jointGrad_eq_zero hcvx xStar).mpr hxStar, fun x hx ↦
    hsm.injective hμ (((isEquilibrium_iff_jointGrad_eq_zero hcvx x).mp hx).trans hxStar.symm)⟩,
   hxStar, hμ, fun x ↦ by simpa [hxStar] using hsm x xStar⟩

/-- Helper constructing `(CVX)` from playerwise gradients and slice monotonicity. -/
theorem slice_cvx {ι : Type*} {E : ι → Type*} [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {G : MpFLGame ι E} (hgrad : ∀ (i : ι) (x : PiLp 2 E) (y : E i),
      HasGradientAt (fun z ↦ G.f i (updatePlayer x i z)) (G.grad i (updatePlayer x i y)) y)
    (hmono : ∀ (i : ι) (x : PiLp 2 E) (y z : E i),
      0 ≤ ⟪G.grad i (updatePlayer x i z) - G.grad i (updatePlayer x i y), z - y⟫_ℝ) :
    HasCVX G := fun i x ↦
  ⟨(convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ (fun y _ ↦ hgrad i x y)).mpr
    fun y _ z _ ↦ hmono i x y z, hgrad i x⟩

/-- Helper constructing `(SM)` from playerwise gradients and slice Lipschitz bounds. -/
theorem slice_sm {ι : Type*} {E : ι → Type*} [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {G : MpFLGame ι E} {L : ι → ℝ} (hL : ∀ i, 0 ≤ L i)
    (hgrad : ∀ (i : ι) (x : PiLp 2 E) (y : E i),
      HasGradientAt (fun z ↦ G.f i (updatePlayer x i z)) (G.grad i (updatePlayer x i y)) y)
    (hlip : ∀ (i : ι) (x : PiLp 2 E) (y z : E i),
      ‖G.grad i (updatePlayer x i y) - G.grad i (updatePlayer x i z)‖ ≤ L i * ‖y - z‖) :
    HasSM G L := fun i ↦
  ⟨hL i, fun x ↦ ⟨hL i, fun y ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgrad i x y), hlip i x⟩⟩

/-- Helper constructing `(CVX)` and `(SM)` for games whose slice gradients satisfy
`∇fᵢ(y; x⁻¹) - ∇fᵢ(z; x⁻¹) = cᵢ • (y - z)`. -/
theorem slice_smul_cvx_sm {ι : Type*} {E : ι → Type*} [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {G : MpFLGame ι E} {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (hgrad : ∀ (i : ι) (x : PiLp 2 E) (y : E i),
      HasGradientAt (fun z ↦ G.f i (updatePlayer x i z)) (G.grad i (updatePlayer x i y)) y)
    (hsub : ∀ (i : ι) (x : PiLp 2 E) (y z : E i),
      G.grad i (updatePlayer x i y) - G.grad i (updatePlayer x i z) = c i • (y - z)) :
    HasCVX G ∧ HasSM G c :=
  ⟨slice_cvx hgrad fun i x y z ↦ (mul_nonneg (hc i) (sq_nonneg ‖z - y‖)).trans_eq
     (by rw [hsub, real_inner_smul_left, real_inner_self_eq_norm_sq]),
   slice_sm hc hgrad fun i x y z ↦ by rw [hsub, norm_smul, Real.norm_of_nonneg (hc i)]⟩

end CommonBridges

section PersonalizedFL

/-! ### (A) Personalized Federated Learning Equivalence (`1_arxiv.tex:329-340`) -/

variable {n : ℕ} {H : Type*}

/-- Average player model `x̄ = (1 / n) ∑ j, xʲ` (`1_arxiv.tex:335`). -/
@[expose] noncomputable def xBar [AddCommGroup H] [Module ℝ H]
    (x : PiLp 2 fun _ : Fin n ↦ H) : H := (1 / (n : ℝ)) • ∑ j : Fin n, x.ofLp j

/-- Definitional formula for `xBar`. -/
theorem xBar_def [AddCommGroup H] [Module ℝ H] (x : PiLp 2 fun _ : Fin n ↦ H) :
    xBar x = (1 / (n : ℝ)) • ∑ j : Fin n, x.ofLp j := rfl

/-- Average model vanishes at the zero strategy profile. -/
@[simp] theorem xBar_zero [AddCommGroup H] [Module ℝ H] :
    xBar (0 : PiLp 2 fun _ : Fin n ↦ H) = 0 := by
  simp only [xBar_def, WithLp.ofLp_zero, Pi.zero_apply, Finset.sum_const_zero, smul_zero]

/-- Personalized FL `n`-player game (`1_arxiv.tex:339`): `fᵢ(x) = hᵢ(xⁱ) + (λ/2) ∑ⱼ ‖xʲ - x̄‖²`
with partial gradient `∇hᵢ(xⁱ) + λ (xⁱ - x̄)`. -/
@[expose] noncomputable def pflGame [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h : Fin n → H → ℝ) (gh : Fin n → H → H) (lam : ℝ) : MpFLGame (Fin n) (fun _ ↦ H) where
  f i x := h i (x.ofLp i) + (lam / 2) * ∑ j : Fin n, ‖x.ofLp j - xBar x‖ ^ 2
  grad i x := gh i (x.ofLp i) + lam • (x.ofLp i - xBar x)

/-- Objective evaluation for `pflGame`. -/
@[simp] theorem pflGame_f_apply [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h : Fin n → H → ℝ) (gh : Fin n → H → H) (lam : ℝ) (i : Fin n)
    (x : PiLp 2 fun _ : Fin n ↦ H) : (pflGame h gh lam).f i x =
      h i (x.ofLp i) + (lam / 2) * ∑ j : Fin n, ‖x.ofLp j - xBar x‖ ^ 2 := rfl

/-- Gradient evaluation for `pflGame`. -/
@[simp] theorem pflGame_grad_apply [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h : Fin n → H → ℝ) (gh : Fin n → H → H) (lam : ℝ) (i : Fin n)
    (x : PiLp 2 fun _ : Fin n ↦ H) :
    (pflGame h gh lam).grad i x = gh i (x.ofLp i) + lam • (x.ofLp i - xBar x) := rfl

/-- Global personalized FL objective `(1/n) ∑ᵢ hᵢ(xⁱ) + (λ/(2n)) ∑ᵢ ‖xⁱ - x̄‖²`
(`1_arxiv.tex:333`). -/
@[expose] noncomputable def pflGlobalObj [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (h : Fin n → H → ℝ) (lam : ℝ) (x : PiLp 2 fun _ : Fin n ↦ H) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, h i (x.ofLp i) +
    (lam / (2 * (n : ℝ))) * ∑ i : Fin n, ‖x.ofLp i - xBar x‖ ^ 2

private lemma sum_sub_xBar [AddCommGroup H] [Module ℝ H] (hn : 0 < n)
    (x : PiLp 2 fun _ : Fin n ↦ H) : ∑ j : Fin n, (x.ofLp j - xBar x) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ n,
    xBar_def, smul_smul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hn.ne'), one_smul, sub_self]

private lemma xBar_updatePlayer_sub [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : PiLp 2 fun _ : Fin n ↦ H) (i : Fin n) (y z : H) :
    xBar (updatePlayer x i y) - xBar (updatePlayer x i z) = (1 / (n : ℝ)) • (y - z) := by
  rw [xBar_def, xBar_def, ← smul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i
    (fun k _ hk ↦ by simp [hk]) (by simp)]; simp

private lemma pflGame_slice_hasGradientAt [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (h : Fin n → H → ℝ) (gh : Fin n → H → H) (lam : ℝ)
    (hgrad : ∀ (i : Fin n) (y : H), HasGradientAt (h i) (gh i y) y) (i : Fin n)
    (x : PiLp 2 fun _ : Fin n ↦ H) (y : H) : HasGradientAt
      (fun z ↦ (pflGame h gh lam).f i (updatePlayer x i z))
      ((pflGame h gh lam).grad i (updatePlayer x i y)) y := by
  let u : Fin n → H → H := fun j z ↦ (updatePlayer x i z).ofLp j - xBar (updatePlayer x i z)
  let c : Fin n → ℝ := fun j ↦ (if j = i then 1 else 0) - 1 / (n : ℝ)
  have hu_eq : ∀ j z, u j z = u j 0 + c j • z := fun j z ↦ by
    have hxb := eq_add_of_sub_eq' (by simpa using xBar_updatePlayer_sub x i z 0)
    by_cases hj : j = i <;> simp [u, c, hj, hxb, sub_smul] <;> abel
  have hterm (j : Fin n) : HasFDerivAt (fun z ↦ ‖u j z‖ ^ 2) (innerSL ℝ ((2 * c j) • u j y)) y :=
    ((((hasFDerivAt_id y).const_smul (c j)).const_add (u j 0)).congr_of_eventuallyEq
      (.of_forall (hu_eq j))).norm_sq.congr_fderiv <| by ext v; simp [mul_assoc]
  have hsum_fd : HasFDerivAt (fun z ↦ (lam / 2) * ∑ j : Fin n, ‖u j z‖ ^ 2)
      (innerSL ℝ (∑ j : Fin n, (lam * c j) • u j y)) y :=
    ((HasFDerivAt.fun_sum fun j _ ↦ hterm j).const_mul (lam / 2)).congr_fderiv <| by
      ext v; simp only [smul_apply, sum_apply, innerSL_apply_apply, smul_eq_mul, Finset.mul_sum,
        sum_inner, real_inner_smul_left]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hgrad_pen : ∑ j : Fin n, (lam * c j) • u j y = lam • u i y := by
    simp only [c, mul_sub, sub_smul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, ite_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_div_assoc', mul_one,
      ← Finset.smul_sum, u, sum_sub_xBar i.pos, smul_zero, sub_zero]
  rw [show (pflGame h gh lam).grad i (updatePlayer x i y) = gh i y + lam • u i y by simp [u]]
  exact (hasGradientAt_add (hgrad i y) (hasGradientAt_iff_hasFDerivAt_innerSL.mpr
    (hgrad_pen ▸ hsum_fd))).congr_of_eventuallyEq (.of_forall fun z ↦ by simp [u])

/-- `pflGame` satisfies `(CVX)` when each `h i` is convex and differentiable and `0 ≤ lam`
(`1_arxiv.tex:336-340`). -/
theorem hasCVX_pflGame [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {h : Fin n → H → ℝ} {gh : Fin n → H → H} {lam : ℝ} (hlam : 0 ≤ lam)
    (hconv : ∀ i : Fin n, ConvexOn ℝ Set.univ (h i))
    (hgrad : ∀ (i : Fin n) (y : H), HasGradientAt (h i) (gh i y) y) :
    HasCVX (pflGame h gh lam) :=
  slice_cvx (pflGame_slice_hasGradientAt h gh lam hgrad) fun i x y z ↦ by
    have hsub : (pflGame h gh lam).grad i (updatePlayer x i z) -
        (pflGame h gh lam).grad i (updatePlayer x i y) =
        (gh i z - gh i y) + (lam * (1 - 1 / (n : ℝ))) • (z - y) := by
      simp only [pflGame_grad_apply, updatePlayer_self]
      rw [add_sub_add_comm, ← smul_sub, sub_sub_sub_comm, xBar_updatePlayer_sub, smul_sub,
        smul_smul, mul_one_div, ← sub_smul, mul_sub, mul_one, mul_one_div]
    rw [hsub, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact add_nonneg ((convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
      (fun u _ ↦ hgrad i u)).mp (hconv i) y (Set.mem_univ _) z (Set.mem_univ _)) (mul_nonneg
      (mul_nonneg hlam (sub_nonneg.mpr ((div_le_one (by exact_mod_cast i.pos)).mpr
        (by exact_mod_cast i.pos)))) (sq_nonneg _))

/-- Equivalence between equilibrium of `pflGame` and the first-order optimality condition
`xStarⁱ - x̄* + (1 / λ) ∇hᵢ(xStarⁱ) = 0` (`1_arxiv.tex:337-340`). -/
theorem isEquilibrium_pflGame_iff [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {h : Fin n → H → ℝ} {gh : Fin n → H → H} {lam : ℝ} (hlam : 0 < lam)
    (hconv : ∀ i : Fin n, ConvexOn ℝ Set.univ (h i))
    (hgrad : ∀ (i : Fin n) (y : H), HasGradientAt (h i) (gh i y) y)
    (xStar : PiLp 2 fun _ : Fin n ↦ H) :
    IsEquilibrium (pflGame h gh lam).f xStar ↔
      ∀ i : Fin n, xStar.ofLp i - xBar xStar + (1 / lam) • gh i (xStar.ofLp i) = 0 := by
  rw [isEquilibrium_iff_jointGrad_eq_zero (hasCVX_pflGame hlam.le hconv hgrad), PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [jointGrad_apply, WithLp.ofLp_zero, Pi.zero_apply, pflGame_grad_apply, show gh i (xStar.ofLp i)
      + lam • (xStar.ofLp i - xBar xStar) = lam • (xStar.ofLp i - xBar xStar + (1 / lam) •
      gh i (xStar.ofLp i)) by rw [smul_add, smul_smul, mul_one_div_cancel hlam.ne', one_smul,
      add_comm], smul_eq_zero, or_iff_right hlam.ne']

/-- Equivalence between minimizing `pflGlobalObj` and equilibrium of `pflGame`
(`1_arxiv.tex:333-340`). -/
theorem isMinOn_pflGlobalObj_iff_isEquilibrium (hn : 0 < n) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {h : Fin n → H → ℝ} {gh : Fin n → H → H}
    {lam : ℝ} (hlam : 0 < lam) (hconv : ∀ i : Fin n, ConvexOn ℝ Set.univ (h i))
    (hgrad : ∀ (i : Fin n) (y : H), HasGradientAt (h i) (gh i y) y)
    (xStar : PiLp 2 fun _ : Fin n ↦ H) :
    IsMinOn (pflGlobalObj h lam) Set.univ xStar ↔ IsEquilibrium (pflGame h gh lam).f xStar := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · intro hmin; rw [isEquilibrium_iff]; intro i y; let x' := updatePlayer xStar i y
    have hgap (w : PiLp 2 fun _ : Fin n ↦ H) : (n : ℝ) * pflGlobalObj h lam w -
        (pflGame h gh lam).f i w = ∑ j ∈ Finset.univ.erase i, h j (w.ofLp j) := by
      simp only [pflGlobalObj, pflGame_f_apply, mul_add, ← mul_assoc, mul_one_div_cancel hnR.ne',
        one_mul, show (n : ℝ) * (lam / (2 * (n : ℝ))) = lam / 2 by field_simp]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
    linarith [hgap x', hgap xStar, show ∑ j ∈ Finset.univ.erase i, h j (x'.ofLp j) =
        ∑ j ∈ Finset.univ.erase i, h j (xStar.ofLp j) from Finset.sum_congr rfl fun j hj ↦ by
        rw [updatePlayer_of_ne _ (Finset.ne_of_mem_erase hj)],
      mul_le_mul_of_nonneg_left (hmin (Set.mem_univ x')) hnR.le]
  · intro heq x _; let u : Fin n → H := fun i ↦ x.ofLp i - xBar x
    let v : Fin n → H := fun i ↦ xStar.ofLp i - xBar xStar
    have hcoord : ∀ i : Fin n, gh i (xStar.ofLp i) + lam • v i = 0 := fun i ↦ by
      simpa [v] using congr_arg (fun w : PiLp 2 _ ↦ w.ofLp i)
        ((isEquilibrium_iff_jointGrad_eq_zero (hasCVX_pflGame hlam.le hconv hgrad) xStar).mp heq)
    have ht1 : ∑ i, ⟪gh i (xStar.ofLp i), x.ofLp i - xStar.ofLp i⟫_ℝ ≤
        ∑ i, (h i (x.ofLp i) - h i (xStar.ofLp i)) := Finset.sum_le_sum fun i _ ↦ by
      linarith [(convexOn_iff_tangent_le_of_hasGradientAt convex_univ (fun w _ ↦ hgrad i w)).mp
        (hconv i) (xStar.ofLp i) (Set.mem_univ _) (x.ofLp i) (Set.mem_univ _)]
    have hbar : ∑ i, ⟪v i, u i - v i⟫_ℝ = ∑ i, ⟪v i, x.ofLp i - xStar.ofLp i⟫_ℝ := by
      rw [Finset.sum_congr rfl fun i _ ↦ (by
        rw [show u i - v i = x.ofLp i - xStar.ofLp i - (xBar x - xBar xStar) from
          sub_sub_sub_comm _ _ _ _, inner_sub_right]), Finset.sum_sub_distrib, ← sum_inner,
        sum_sub_xBar hn xStar, inner_zero_left, sub_zero]
    have h2 : 2 * ∑ i, ⟪v i, x.ofLp i - xStar.ofLp i⟫_ℝ ≤ ∑ i, (‖u i‖ ^ 2 - ‖v i‖ ^ 2) := by
      rw [← hbar, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hsq := norm_sub_sq_real (u i) (v i)
      rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
      linarith [sq_nonneg ‖u i - v i‖]
    have hsum0 : ∑ i, ⟪gh i (xStar.ofLp i), x.ofLp i - xStar.ofLp i⟫_ℝ +
        lam * ∑ i, ⟪v i, x.ofLp i - xStar.ofLp i⟫_ℝ = 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_eq_zero fun i _ ↦ by
        rw [← real_inner_smul_left, ← inner_add_left, hcoord i, inner_zero_left]
    have hdiv := mul_nonneg (by positivity : 0 ≤ 1 / (n : ℝ)) (by nlinarith [hlam.le] : 0 ≤
      ∑ i, (h i (x.ofLp i) - h i (xStar.ofLp i)) + (lam / 2) * ∑ i, (‖u i‖ ^ 2 - ‖v i‖ ^ 2))
    rw [mul_add, ← mul_assoc, show (1 / (n : ℝ)) * (lam / 2) = lam / (2 * (n : ℝ)) by field_simp]
      at hdiv
    simp only [pflGlobalObj, u, v, Finset.sum_sub_distrib, mul_sub] at hdiv ⊢
    rw [sub_add_sub_comm, sub_nonneg] at hdiv; exact hdiv

end PersonalizedFL

section CocoercivityAndLipschitz

/-! ### (B)–(C) Cocoercivity vs `(CVX)`, `(SM)`, `(QSM)`, and `(SCO)` (`1_arxiv.tex:1452-1520`) -/

variable {ι : Type*} {E : ι → Type*}

/-- `(COCO) → (CVX)` (`1_arxiv.tex:1466-1488`). -/
theorem hasCVX_of_isCocoercive [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {G : MpFLGame ι E} (hgrad : ∀ (i : ι) (x : PiLp 2 E) (y : E i),
      HasGradientAt (fun z ↦ G.f i (updatePlayer x i z)) (G.grad i (updatePlayer x i y)) y)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hcoco : IsCocoercive (1 / ℓ) (jointGrad G)) : HasCVX G :=
  slice_cvx hgrad fun i x y z ↦ by
    have hxy := hcoco.isMonotoneOperator (by positivity) (updatePlayer x i z) (updatePlayer x i y)
    rwa [inner_updatePlayer_sub, WithLp.ofLp_sub, Pi.sub_apply, jointGrad_apply,
      jointGrad_apply] at hxy

/-- `(COCO) → (SM)` with `Lᵢ = ℓ` (`1_arxiv.tex:1489-1493`). -/
theorem hasSM_of_isCocoercive [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {G : MpFLGame ι E} (hgrad : ∀ (i : ι) (x : PiLp 2 E) (y : E i),
      HasGradientAt (fun z ↦ G.f i (updatePlayer x i z)) (G.grad i (updatePlayer x i y)) y)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hcoco : IsCocoercive (1 / ℓ) (jointGrad G)) :
    HasSM G (fun _ ↦ ℓ) :=
  slice_sm (fun _ ↦ hℓ.le) hgrad fun i x y z ↦ (norm_ofLp_le _ i).trans <| by
    simpa [one_div, norm_updatePlayer_sub_updatePlayer] using
      hcoco.norm_sub_le (one_div_pos.mpr hℓ) (updatePlayer x i y) (updatePlayer x i z)

/-- `(COCO) → (SCO)` at any zero `jointGrad G xStar = 0` (`1_arxiv.tex:1467`). -/
theorem hasSCO_of_isCocoercive [Fintype ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {G : MpFLGame ι E} {xStar : PiLp 2 E} (hxStar : jointGrad G xStar = 0)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hcoco : IsCocoercive (1 / ℓ) (jointGrad G)) : HasSCO G xStar ℓ :=
  ⟨hℓ, fun x ↦ by have h := hcoco x xStar; rwa [hxStar, sub_zero] at h⟩

/-- Combined implication `(COCO) → (CVX) ∧ (SM) ∧ (SCO)` (`1_arxiv.tex:1452-1495`). -/
theorem assumptions_of_isCocoercive [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {G : MpFLGame ι E} (hgrad : ∀ (i : ι) (x : PiLp 2 E) (y : E i),
      HasGradientAt (fun z ↦ G.f i (updatePlayer x i z)) (G.grad i (updatePlayer x i y)) y)
    {xStar : PiLp 2 E} (hxStar : jointGrad G xStar = 0) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hcoco : IsCocoercive (1 / ℓ) (jointGrad G)) :
    HasCVX G ∧ HasSM G (fun _ ↦ ℓ) ∧ HasSCO G xStar ℓ :=
  ⟨hasCVX_of_isCocoercive hgrad hℓ hcoco, hasSM_of_isCocoercive hgrad hℓ hcoco,
   hasSCO_of_isCocoercive hxStar hℓ hcoco⟩

/-- Every `μ`-strongly monotone (`0 < μ`) and `M`-Lipschitz (`0 < M`) operator on a real inner
product space is `(μ / M²)`-cocoercive (`1_arxiv.tex:1509`). -/
theorem isCocoercive_of_isStronglyMonotoneOperator_of_lipschitzWith {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {T : V → V} {μ : ℝ} {M : ℝ≥0}
    (hμ : 0 < μ) (hM : 0 < M) (hsm : IsStronglyMonotoneOperator μ T) (hlip : LipschitzWith M T) :
    IsCocoercive (1 / ((M : ℝ) ^ 2 / μ)) T := fun x y ↦ by
  have hMne : (M : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hM).ne'
  have hsq : ‖T x - T y‖ ^ 2 ≤ (M : ℝ) ^ 2 * ‖x - y‖ ^ 2 := by
    simpa [dist_eq_norm, mul_pow] using pow_le_pow_left₀ dist_nonneg (hlip.dist_le_mul x y) 2
  exact ((mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by field_simp)).trans (hsm x y)

/-- Under `(CVX)`, `μ`-strong monotonicity (`0 < μ`), and `jointGrad G xStar = 0`, `(QSM)` holds
at `xStar` (`1_arxiv.tex:1508-1520`). -/
theorem hasQSM_of_stronglyMonotone_lipschitz [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {G : MpFLGame ι E} (hcvx : HasCVX G) {μ : ℝ} (hμ : 0 < μ)
    (hsm : IsStronglyMonotoneOperator μ (jointGrad G)) {xStar : PiLp 2 E}
    (hxStar : jointGrad G xStar = 0) : HasQSM G xStar μ :=
  hasQSM_of_hasCVX_of_isStronglyMonotoneOperator hcvx hμ hsm hxStar

/-- Under `μ`-strong monotonicity (`0 < μ`), `M`-Lipschitz continuity (`0 < M`), and
`jointGrad G xStar = 0`, `(SCO)` holds at `xStar` with `ℓ = M² / μ` (`1_arxiv.tex:1509`). -/
theorem hasSCO_of_stronglyMonotone_lipschitz [Fintype ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    {G : MpFLGame ι E} {μ : ℝ} {M : ℝ≥0} (hμ : 0 < μ) (hM : 0 < M)
    (hsm : IsStronglyMonotoneOperator μ (jointGrad G)) (hlip : LipschitzWith M (jointGrad G))
    {xStar : PiLp 2 E} (hxStar : jointGrad G xStar = 0) : HasSCO G xStar ((M : ℝ) ^ 2 / μ) :=
  hasSCO_of_isCocoercive hxStar (by positivity)
    (isCocoercive_of_isStronglyMonotoneOperator_of_lipschitzWith hμ hM hsm hlip)

/-- Under `(CVX)` and `M`-Lipschitz continuity of `jointGrad G`, `(SM)` holds with `Lᵢ = M`
(`1_arxiv.tex:1510-1514`). -/
theorem hasSM_of_lipschitzWith [Fintype ι] [DecidableEq ι]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {G : MpFLGame ι E} (hcvx : HasCVX G) {M : ℝ≥0} (hlip : LipschitzWith M (jointGrad G)) :
    HasSM G (fun _ ↦ (M : ℝ)) :=
  slice_sm (fun _ ↦ M.2) (fun i x ↦ (hcvx i x).2) fun i x y z ↦ (norm_ofLp_le _ i).trans <| by
    simpa [dist_eq_norm, norm_updatePlayer_sub_updatePlayer] using
      hlip.dist_le_mul (updatePlayer x i y) (updatePlayer x i z)

/-- `Lmax (fun _ ↦ M) ≤ M` and `qParam (Lmax _) μ (M² / μ) ≤ 1` (`1_arxiv.tex:1512-1520`). -/
theorem lmax_le_and_qParam_le_one_of_lipschitzWith [Fintype ι] {μ : ℝ} {M : ℝ≥0}
    (hμ : 0 < μ) (hM : 0 < M) :
    Lmax (fun _ : ι ↦ (M : ℝ)) ≤ (M : ℝ) ∧
      qParam (Lmax (fun _ : ι ↦ (M : ℝ))) μ ((M : ℝ) ^ 2 / μ) ≤ 1 := by
  have hlmax : Lmax (fun _ : ι ↦ (M : ℝ)) ≤ (M : ℝ) := (lmax_le_iff M.2).mpr fun _ ↦ le_rfl
  have hMpos : (0 : ℝ) < (M : ℝ) := NNReal.coe_pos.mpr hM
  exact ⟨hlmax, by rwa [qParam_def, div_mul_cancel₀ _ hμ.ne', Real.sqrt_sq hMpos.le,
    div_le_one hMpos]⟩

end CocoercivityAndLipschitz

section AffineLaxMilgramHelper

/-- Existence and uniqueness of equilibrium (plus `(QSM)` and `(SCO)`) via Lax–Milgram for an
affine game with `M`-Lipschitz, `μ`-strongly monotone joint gradient. -/
theorem existsUnique_equilibrium_of_affine_lip {ι : Type*} {E : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {G : MpFLGame ι E} (T : PiLp 2 E →L[ℝ] PiLp 2 E) (c₀ : PiLp 2 E)
    (hG : ∀ x, jointGrad G x = T x + c₀) (hcvx : HasCVX G) {μ : ℝ} (hμ : 0 < μ)
    (hsm : IsStronglyMonotoneOperator μ (jointGrad G)) {M : ℝ≥0} (hM : 0 < M)
    (hlip : LipschitzWith M (jointGrad G)) :
    ∃! xStar : PiLp 2 E, IsEquilibrium G.f xStar ∧ jointGrad G xStar = 0 ∧
      HasQSM G xStar μ ∧ HasSCO G xStar ((M : ℝ) ^ 2 / μ) := by
  have hB : IsCoercive ((innerSL ℝ).comp T) := ⟨μ, hμ, fun u ↦ by
    have hT0 : jointGrad G u - jointGrad G 0 = T u := by simp [hG]
    change μ * ‖u‖ * ‖u‖ ≤ ⟪T u, u⟫_ℝ; simpa [mul_assoc, sq, hT0] using hsm u 0⟩
  let e := hB.continuousLinearEquivOfBilin
  have he : ∀ u, e u = T u := fun u ↦ ext_inner_right ℝ (hB.continuousLinearEquivOfBilin_apply u)
  have hxF : jointGrad G (e.symm (-c₀)) = 0 := by rw [hG, ← he, e.apply_symm_apply, neg_add_cancel]
  refine ⟨e.symm (-c₀), ⟨(isEquilibrium_iff_jointGrad_eq_zero hcvx _).mpr hxF, hxF,
    hasQSM_of_hasCVX_of_isStronglyMonotoneOperator hcvx hμ hsm hxF,
    hasSCO_of_stronglyMonotone_lipschitz hμ hM hsm hlip hxF⟩, fun y hy ↦ e.injective ?_⟩
  rw [e.apply_symm_apply]; exact eq_neg_of_add_eq_zero_left (by rw [he, ← hG y]; exact hy.2.1)

/-- Existence and uniqueness of equilibrium (plus `(QSM)` and `(SCO)`) via Lax–Milgram for an
affine game with `μ`-strongly monotone joint gradient. -/
theorem existsUnique_equilibrium_of_affine {ι : Type*} {E : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    {G : MpFLGame ι E} (T : PiLp 2 E →L[ℝ] PiLp 2 E) (c₀ : PiLp 2 E)
    (hG : ∀ x, jointGrad G x = T x + c₀) (hcvx : HasCVX G) {μ : ℝ} (hμ : 0 < μ)
    (hsm : IsStronglyMonotoneOperator μ (jointGrad G)) :
    ∃! xStar : PiLp 2 E, IsEquilibrium G.f xStar ∧ jointGrad G xStar = 0 ∧
      HasQSM G xStar μ ∧ ∃ ℓ : ℝ, 0 < ℓ ∧ HasSCO G xStar ℓ := by
  let M : ℝ≥0 := max ‖T‖₊ 1
  have hM : (0 : ℝ≥0) < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlip : LipschitzWith M (jointGrad G) := LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm, hG x, hG y, add_sub_add_right_eq_sub, ← map_sub]
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (by simp [M, coe_nnNorm]) (norm_nonneg _))
  obtain ⟨xStar, h1, huniq⟩ := existsUnique_equilibrium_of_affine_lip T c₀ hG hcvx hμ hsm hM hlip
  exact ⟨xStar, ⟨h1.1, h1.2.1, h1.2.2.1, _, by positivity, h1.2.2.2⟩, fun y hy ↦
    huniq y ⟨hy.1, hy.2.1, hy.2.2.1, hasSCO_of_stronglyMonotone_lipschitz hμ hM hsm hlip hy.2.1⟩⟩

end AffineLaxMilgramHelper

end Papers.arxiv_2501_08263

end
