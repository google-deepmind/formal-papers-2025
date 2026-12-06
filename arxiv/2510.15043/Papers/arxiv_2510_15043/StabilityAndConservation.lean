module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Dufresne-Piché, Siva Nadarajah,
   "Linearly Stable Generalizations of ESFR Schemes", arXiv:2510.15043,
   https://arxiv.org/abs/2510.15043. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15043.ReferenceElement
public import Papers.arxiv_2510_15043.LegendreOperators

/-!
# Linear Stability and Conservation of FDG, FR, and ESFR Schemes

Formalizes Sections 2.1.1, 2.2.1, and 2.3 (Equations (10)–(24) and Theorems 1–3) of
Dufresne-Piché and Nadarajah (`arXiv:2510.15043v1`) under standard Lean axioms:

* Lax–Friedrichs / upwind numerical flux $\hat{f}^*(u^+, u^-)$ and spatial right-hand side
  operators for Filtered Discontinuous Galerkin (FDG) and Flux Reconstruction (FR) schemes,
  together with the correction function derivatives $g_R'(\xi)$ and $g_L'(\xi)$.
* Theorem 1 (`fdg_periodic_energy_identity`, `fdg_linear_stability_deriv_nonpos`): exact discrete
  energy dissipation identity on periodic meshes and linear stability under
  $\mathbf{M} + \mathbf{K} \succ 0$ and $\alpha \in [0, 1]$.
* Theorem 2 (`fdg_element_conservation`, `fdg_periodic_global_conservation`): elementwise and
  global conservation of FDG schemes in the Legendre basis when
  $(\hat{\mathbf{e}}^0)^T \mathbf{K} = 0$.
* Theorem 3 (`integral_corrRightDeriv_eq_one`, `integral_corrLeftDeriv_eq_neg_one`,
  `fr_element_conservation`): boundary-compatible correction functions and conservation of FR
  schemes in the Legendre basis when
  $(\hat{\mathbf{e}}^0)^T \mathbf{Q} = \mathbf{Q}\hat{\mathbf{e}}^0 = 0$.
* Energy Stable Flux Reconstruction (ESFR) filter operator $(\mathbf{K})_{ESFR} =
  \frac{1}{2} c_p (\mathbf{D}^p)^T \mathbf{M} \mathbf{D}^p$, its consistency identity
  $(\mathbf{K})_{ESFR} \mathbf{D} = 0$, conservation for $p \ge 1$, positivity threshold
  $c_p > c_{ESFR}^-$, and verification for spectral difference ($c_{SD}$) and Huynh's $g_2$
  ($c_{HU}$) parameters.

## Main declarations

* `numFlux`, `fdgGeneralRhs`, `fdgLinearRhs`, `frRhs`, `corrRightDeriv`, `corrLeftDeriv`.
* `nextElem`, `prevElem`, `fdgEnergy`, `fdg_periodic_energy_identity`,
  `fdg_linear_stability_deriv_nonpos`, `fdg_uniform_periodic_energy_identity`.
* `legendreUnitVec0`, `integral_legendrePoly_eq_two_mul_e0`, `fdg_element_conservation`,
  `fdg_periodic_global_conservation`.
* `inv_legendreMassMatrix_add_row_zero`, `integral_corrRightDeriv_eq_one`,
  `integral_corrLeftDeriv_eq_neg_one`, `fr_element_conservation`,
  `fr_periodic_global_conservation`.
* `esfrFilterMatrix`, `esfrMinus`, `esfrParamSD`, `esfrParamHU`,
  `esfrFilterMatrix_mul_derivMatrix_eq_zero`, `esfr_conservative`, `esfr_posDef_iff`,
  `esfrMinus_lt_esfrParamSD`, `esfrMinus_lt_esfrParamHU`.

## Source correspondence

* `paper.tex` (`sec:FDG_theo`, `theo:FDG_stability`,
  `theo:FDG_conservative`, `theo:FR_conservative`, Eqs. (10)–(24)).

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators Matrix Nat Polynomial

namespace Papers.arxiv_2510_15043

private lemma continuous_poly_eval (P : ℝ[X]) : Continuous fun ξ => P.eval ξ := by
  rw [show (fun ξ => P.eval ξ) =
      fun ξ => ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * ξ ^ i from
    funext fun ξ => P.eval_eq_sum_range ξ]
  fun_prop

/-! ## Numerical Flux and Spatial Operators (Equations (10)–(17)) -/

/-- Parameterized upwind/central numerical flux at an elemental interface:
$\hat{f}^*(u^+, u^-) = \hat{a}\frac{u^+ + u^-}{2} - (1 - \alpha)|\hat{a}|\frac{u^+ - u^-}{2}$
(Eq. 14). -/
@[nolint defsWithUnderscore]
def numFlux (a_hat α uPlus uMinus : ℝ) : ℝ :=
  a_hat * (uPlus + uMinus) / 2 - (1 - α) * |a_hat| * (uPlus - uMinus) / 2

lemma numFlux_def :
    numFlux = fun a_hat α uPlus uMinus =>
      a_hat * (uPlus + uMinus) / 2 - (1 - α) * |a_hat| * (uPlus - uMinus) / 2 := by
  unfold numFlux; rfl

@[simp]
lemma numFlux_apply (a_hat α uPlus uMinus : ℝ) :
    numFlux a_hat α uPlus uMinus =
      a_hat * (uPlus + uMinus) / 2 - (1 - α) * |a_hat| * (uPlus - uMinus) / 2 := by
  unfold numFlux; rfl

/-- Interface energy dissipation identity for the numerical flux:
$\hat{f}^*(u^+, u^-)(u^+ - u^-) = \frac{\hat{a}}{2}((u^+)^2 - (u^-)^2) -
\frac{1}{2}(1 - \alpha)|\hat{a}|(u^+ - u^-)^2$. -/
theorem numFlux_energy_identity (a_hat α uPlus uMinus : ℝ) :
    numFlux a_hat α uPlus uMinus * (uPlus - uMinus) =
      (a_hat / 2) * (uPlus ^ 2 - uMinus ^ 2) -
        (1 / 2) * (1 - α) * |a_hat| * (uPlus - uMinus) ^ 2 := by
  rw [numFlux_apply]
  ring

/-- Scaling homogeneity of the numerical flux for $\lambda > 0$. -/
lemma numFlux_smul_of_pos {c : ℝ} (hc : 0 < c) (a_hat α uPlus uMinus : ℝ) :
    numFlux (c * a_hat) α uPlus uMinus = c * numFlux a_hat α uPlus uMinus := by
  rw [numFlux_apply, numFlux_apply, abs_mul, abs_of_pos hc]
  ring

/-- Right-hand side of the general Filtered DG spatial discretization on $[-1, 1]$:
$-\mathbf{M}\mathbf{D}\hat{\mathbf{f}}_k^h +
[(\hat{f}_k^h - \hat{f}_k^*)\bm{\chi}]_{\partial\bar{\Omega}}$ (Eq. 10). -/
@[expose, nolint defsWithUnderscore]
def fdgGeneralRhs {p : ℕ} (B : PolyBasis p) (fHat : Fin (p + 1) → ℝ)
    (fStarR fStarL : ℝ) : Fin (p + 1) → ℝ :=
  -((B.massMatrix * B.derivMatrix).mulVec fHat) +
    ((B.rightVec ⬝ᵥ fHat - fStarR) • B.rightVec - (B.leftVec ⬝ᵥ fHat - fStarL) • B.leftVec)

lemma fdgGeneralRhs_def {p : ℕ} (B : PolyBasis p) :
    fdgGeneralRhs B = fun fHat fStarR fStarL =>
      -((B.massMatrix * B.derivMatrix).mulVec fHat) +
        ((B.rightVec ⬝ᵥ fHat - fStarR) • B.rightVec -
          (B.leftVec ⬝ᵥ fHat - fStarL) • B.leftVec) := rfl

@[simp]
lemma fdgGeneralRhs_apply {p : ℕ} (B : PolyBasis p) (fHat : Fin (p + 1) → ℝ)
    (fStarR fStarL : ℝ) (i : Fin (p + 1)) :
    fdgGeneralRhs B fHat fStarR fStarL i =
      -((B.massMatrix * B.derivMatrix).mulVec fHat) i +
        ((B.rightVec ⬝ᵥ fHat - fStarR) * B.rightVec i -
          (B.leftVec ⬝ᵥ fHat - fStarL) * B.leftVec i) := rfl

/-- Right-hand side of the linear-advection Filtered DG spatial discretization on $[-1, 1]$:
$-\hat{a}_k\mathbf{M}\mathbf{D}\hat{\mathbf{u}}_k^h +
[(\hat{a}_k \hat{u}_k^h - \hat{f}_k^*)\bm{\chi}]_{\partial\bar{\Omega}}$ (Eq. 13). -/
@[expose, nolint defsWithUnderscore]
def fdgLinearRhs {p : ℕ} (B : PolyBasis p) (a_hat fStarR fStarL : ℝ)
    (u : Fin (p + 1) → ℝ) : Fin (p + 1) → ℝ :=
  -(a_hat • (B.massMatrix * B.derivMatrix).mulVec u) +
    ((a_hat * (B.rightVec ⬝ᵥ u) - fStarR) • B.rightVec -
      (a_hat * (B.leftVec ⬝ᵥ u) - fStarL) • B.leftVec)

lemma fdgLinearRhs_def {p : ℕ} (B : PolyBasis p) :
    fdgLinearRhs B = fun a_hat fStarR fStarL u =>
      -(a_hat • (B.massMatrix * B.derivMatrix).mulVec u) +
        ((a_hat * (B.rightVec ⬝ᵥ u) - fStarR) • B.rightVec -
          (a_hat * (B.leftVec ⬝ᵥ u) - fStarL) • B.leftVec) := rfl

@[simp]
lemma fdgLinearRhs_apply {p : ℕ} (B : PolyBasis p) (a_hat fStarR fStarL : ℝ)
    (u : Fin (p + 1) → ℝ) (i : Fin (p + 1)) :
    fdgLinearRhs B a_hat fStarR fStarL u i =
      -(a_hat * ((B.massMatrix * B.derivMatrix).mulVec u i)) +
        ((a_hat * (B.rightVec ⬝ᵥ u) - fStarR) * B.rightVec i -
          (a_hat * (B.leftVec ⬝ᵥ u) - fStarL) * B.leftVec i) := rfl

/-- Consistency of `fdgLinearRhs` with `fdgGeneralRhs` for linear flux $\hat{\mathbf{f}} =
\hat{a}\hat{\mathbf{u}}$. -/
theorem fdgLinearRhs_eq_fdgGeneralRhs {p : ℕ} (B : PolyBasis p) (a_hat fStarR fStarL : ℝ)
    (u : Fin (p + 1) → ℝ) :
    fdgLinearRhs B a_hat fStarR fStarL u = fdgGeneralRhs B (a_hat • u) fStarR fStarL := by
  ext i
  simp only [fdgLinearRhs_apply B, fdgGeneralRhs_apply B, Matrix.mulVec_smul, Pi.smul_apply,
    smul_eq_mul, dotProduct_smul]

/-- Right-hand side of the unconventional Flux Reconstruction spatial discretization:
$-\mathbf{D}\hat{\mathbf{f}}_k^h + (\mathbf{M} + \mathbf{Q})^{-1}
[(\hat{f}_k^h - \hat{f}_k^*)\bm{\chi}]_{\partial\bar{\Omega}}$ (Eq. 15). -/
@[expose, nolint defsWithUnderscore]
def frRhs {p : ℕ} (B : PolyBasis p) (Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (fHat : Fin (p + 1) → ℝ) (fStarR fStarL : ℝ) : Fin (p + 1) → ℝ :=
  -(B.derivMatrix.mulVec fHat) +
    (B.massMatrix + Q)⁻¹.mulVec
      ((B.rightVec ⬝ᵥ fHat - fStarR) • B.rightVec - (B.leftVec ⬝ᵥ fHat - fStarL) • B.leftVec)

lemma frRhs_def {p : ℕ} (B : PolyBasis p) (Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :
    frRhs B Q = fun fHat fStarR fStarL =>
      -(B.derivMatrix.mulVec fHat) +
        (B.massMatrix + Q)⁻¹.mulVec
          ((B.rightVec ⬝ᵥ fHat - fStarR) • B.rightVec -
            (B.leftVec ⬝ᵥ fHat - fStarL) • B.leftVec) := rfl

@[simp]
lemma frRhs_apply {p : ℕ} (B : PolyBasis p) (Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (fHat : Fin (p + 1) → ℝ) (fStarR fStarL : ℝ) (i : Fin (p + 1)) :
    frRhs B Q fHat fStarR fStarL i =
      -(B.derivMatrix.mulVec fHat i) +
        ((B.massMatrix + Q)⁻¹.mulVec
          ((B.rightVec ⬝ᵥ fHat - fStarR) • B.rightVec -
            (B.leftVec ⬝ᵥ fHat - fStarL) • B.leftVec)) i := rfl

/-- Right boundary correction function derivative $g_R'(\xi) =
(\bm{\chi}(\xi))^T (\mathbf{M} + \mathbf{Q})^{-1} \mathbf{r}$ (Eq. 16). -/
@[expose, nolint defsWithUnderscore]
def corrRightDeriv {p : ℕ} (B : PolyBasis p) (Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (ξ : ℝ) : ℝ :=
  ∑ i, ((B.poly i).eval ξ) * (((B.massMatrix + Q)⁻¹.mulVec B.rightVec) i)

lemma corrRightDeriv_def {p : ℕ} (B : PolyBasis p) (Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :
    corrRightDeriv B Q = fun ξ =>
      ∑ i, ((B.poly i).eval ξ) * (((B.massMatrix + Q)⁻¹.mulVec B.rightVec) i) := rfl

@[simp]
lemma corrRightDeriv_apply {p : ℕ} (B : PolyBasis p) (Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (ξ : ℝ) :
    corrRightDeriv B Q ξ =
      ∑ i, ((B.poly i).eval ξ) * (((B.massMatrix + Q)⁻¹.mulVec B.rightVec) i) := rfl

/-- Left boundary correction function derivative $g_L'(\xi) =
-(\bm{\chi}(\xi))^T (\mathbf{M} + \mathbf{Q})^{-1} \mathbf{l}$ (Eq. 17). -/
@[expose, nolint defsWithUnderscore]
def corrLeftDeriv {p : ℕ} (B : PolyBasis p) (Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (ξ : ℝ) : ℝ :=
  -∑ i, ((B.poly i).eval ξ) * (((B.massMatrix + Q)⁻¹.mulVec B.leftVec) i)

lemma corrLeftDeriv_def {p : ℕ} (B : PolyBasis p) (Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :
    corrLeftDeriv B Q = fun ξ =>
      -∑ i, ((B.poly i).eval ξ) * (((B.massMatrix + Q)⁻¹.mulVec B.leftVec) i) := rfl

@[simp]
lemma corrLeftDeriv_apply {p : ℕ} (B : PolyBasis p) (Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (ξ : ℝ) :
    corrLeftDeriv B Q ξ =
      -∑ i, ((B.poly i).eval ξ) * (((B.massMatrix + Q)⁻¹.mulVec B.leftVec) i) := rfl

/-- Polynomial evaluation of `frRhs` in terms of `corrRightDeriv` and `corrLeftDeriv`. -/
theorem eval_frRhs_eq {p : ℕ} (B : PolyBasis p) (Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ)
    (fHat : Fin (p + 1) → ℝ) (fStarR fStarL ξ : ℝ) :
    (∑ i, frRhs B Q fHat fStarR fStarL i * (B.poly i).eval ξ) =
      -(∑ i, B.derivMatrix.mulVec fHat i * (B.poly i).eval ξ) +
        (B.rightVec ⬝ᵥ fHat - fStarR) * corrRightDeriv B Q ξ +
        (B.leftVec ⬝ᵥ fHat - fStarL) * corrLeftDeriv B Q ξ := by
  simp only [frRhs_apply, corrRightDeriv_apply, corrLeftDeriv_apply, Matrix.mulVec_sub,
    Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hterm : ∀ i : Fin (p + 1),
      (-(B.derivMatrix.mulVec fHat i) +
        ((B.rightVec ⬝ᵥ fHat - fStarR) * ((B.massMatrix + Q)⁻¹.mulVec B.rightVec i) -
          (B.leftVec ⬝ᵥ fHat - fStarL) * ((B.massMatrix + Q)⁻¹.mulVec B.leftVec i))) *
        (B.poly i).eval ξ =
      -(B.derivMatrix.mulVec fHat i * (B.poly i).eval ξ) +
        (B.rightVec ⬝ᵥ fHat - fStarR) *
          ((B.poly i).eval ξ * ((B.massMatrix + Q)⁻¹.mulVec B.rightVec i)) -
        (B.leftVec ⬝ᵥ fHat - fStarL) *
          ((B.poly i).eval ξ * ((B.massMatrix + Q)⁻¹.mulVec B.leftVec i)) := fun i => by ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum]
  ring

/-! ## Theorem 1: Linear Stability of FDG Schemes (Equations (18)–(19)) -/

/-- Periodic successor index $k + 1 \pmod N$ on a mesh of $N \ge 1$ elements. -/
@[nolint defsWithUnderscore]
def nextElem {N : ℕ} (hN : 0 < N) (k : Fin N) : Fin N :=
  ⟨(k.1 + 1) % N, Nat.mod_lt _ hN⟩

lemma nextElem_def {N : ℕ} (hN : 0 < N) :
    nextElem hN = fun k => ⟨(k.1 + 1) % N, Nat.mod_lt _ hN⟩ := by
  unfold nextElem; rfl

@[simp]
lemma nextElem_val {N : ℕ} (hN : 0 < N) (k : Fin N) :
    (nextElem hN k).1 = (k.1 + 1) % N := by
  unfold nextElem; rfl

/-- Periodic predecessor index $k - 1 \pmod N$ on a mesh of $N \ge 1$ elements. -/
@[nolint defsWithUnderscore]
def prevElem {N : ℕ} (hN : 0 < N) (k : Fin N) : Fin N :=
  ⟨(k.1 + (N - 1)) % N, Nat.mod_lt _ hN⟩

lemma prevElem_def {N : ℕ} (hN : 0 < N) :
    prevElem hN = fun k => ⟨(k.1 + (N - 1)) % N, Nat.mod_lt _ hN⟩ := by
  unfold prevElem; rfl

@[simp]
lemma prevElem_val {N : ℕ} (hN : 0 < N) (k : Fin N) :
    (prevElem hN k).1 = (k.1 + (N - 1)) % N := by
  unfold prevElem; rfl

@[simp]
lemma prevElem_nextElem {N : ℕ} (hN : 0 < N) (k : Fin N) :
    prevElem hN (nextElem hN k) = k := by
  ext
  simp only [prevElem_val, nextElem_val, Nat.mod_add_mod]
  have hk : k.1 < N := k.2
  have h1 : k.1 + 1 + (N - 1) = k.1 + N := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

@[simp]
lemma nextElem_prevElem {N : ℕ} (hN : 0 < N) (k : Fin N) :
    nextElem hN (prevElem hN k) = k := by
  ext
  simp only [nextElem_val, prevElem_val, Nat.mod_add_mod]
  have hk : k.1 < N := k.2
  have h1 : k.1 + (N - 1) + 1 = k.1 + N := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

lemma nextElem_bijective {N : ℕ} (hN : 0 < N) : Function.Bijective (nextElem hN) :=
  Function.bijective_iff_has_inverse.mpr ⟨prevElem hN, prevElem_nextElem hN, nextElem_prevElem hN⟩

lemma sum_nextElem {N : ℕ} (hN : 0 < N) (g : Fin N → ℝ) :
    ∑ k : Fin N, g (nextElem hN k) = ∑ k : Fin N, g k :=
  Fintype.sum_bijective (nextElem hN) (nextElem_bijective hN) _ _ fun _ => rfl

lemma sum_prevElem {N : ℕ} (hN : 0 < N) (g : Fin N → ℝ) :
    ∑ k : Fin N, g (prevElem hN k) = ∑ k : Fin N, g k := by
  have h := sum_nextElem hN (fun k => g (prevElem hN k))
  simpa only [prevElem_nextElem] using h.symm

/-- SBP quadratic form identity: $\mathbf{u}^T \mathbf{M}\mathbf{D}\mathbf{u} =
\frac{1}{2}((\mathbf{r}\cdot\mathbf{u})^2 - (\mathbf{l}\cdot\mathbf{u})^2)$. -/
theorem dotProduct_massMatrix_mul_derivMatrix_mulVec {p : ℕ} (B : PolyBasis p)
    (u : Fin (p + 1) → ℝ) :
    u ⬝ᵥ (B.massMatrix * B.derivMatrix).mulVec u =
      ((B.rightVec ⬝ᵥ u) ^ 2 - (B.leftVec ⬝ᵥ u) ^ 2) / 2 := by
  have hsym : u ⬝ᵥ (B.massMatrix * B.derivMatrix)ᵀ.mulVec u =
      u ⬝ᵥ (B.massMatrix * B.derivMatrix).mulVec u := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : 2 * (u ⬝ᵥ (B.massMatrix * B.derivMatrix).mulVec u) =
      u ⬝ᵥ (B.massMatrix * B.derivMatrix + (B.massMatrix * B.derivMatrix)ᵀ).mulVec u := by
    rw [Matrix.add_mulVec, dotProduct_add, hsym]
    ring
  rw [B.massMatrix_mul_derivMatrix_sbp] at h2
  have hrhs :
      u ⬝ᵥ (Matrix.vecMulVec B.rightVec B.rightVec -
        Matrix.vecMulVec B.leftVec B.leftVec).mulVec u =
      (B.rightVec ⬝ᵥ u) ^ 2 - (B.leftVec ⬝ᵥ u) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.vecMulVec_apply, sub_mul,
      mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, sq, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hrhs] at h2
  linarith

/-- Single-element physical energy balance for `fdgLinearRhs`:
$\frac{h_k}{2} \mathbf{u}_k \cdot \mathrm{fdgLinearRhs}_k =
\left(\frac{a}{2}(u_k^+)^2 - f^*_{k+1/2} u_k^+\right) -
\left(\frac{a}{2}(u_k^-)^2 - f^*_{k-1/2} u_k^-\right)$. -/
theorem element_fdgLinearRhs_energy {p : ℕ} (I : ElementInterval) (B : PolyBasis p)
    (a fStarR fStarL : ℝ) (u : Fin (p + 1) → ℝ) :
    (I.length / 2) *
        (u ⬝ᵥ fdgLinearRhs B (I.normalizedSpeed a)
          (2 / I.length * fStarR) (2 / I.length * fStarL) u) =
      ((a / 2) * (B.rightVec ⬝ᵥ u) ^ 2 - fStarR * (B.rightVec ⬝ᵥ u)) -
        ((a / 2) * (B.leftVec ⬝ᵥ u) ^ 2 - fStarL * (B.leftVec ⬝ᵥ u)) := by
  have hL : I.length ≠ 0 := I.length_ne_zero
  have ha : (I.length / 2) * I.normalizedSpeed a = a := I.half_length_mul_normalizedSpeed a
  have hfR : (I.length / 2) * (2 / I.length * fStarR) = fStarR := by field_simp [hL]
  have hfL : (I.length / 2) * (2 / I.length * fStarL) = fStarL := by field_simp [hL]
  have hrhs :
      u ⬝ᵥ fdgLinearRhs B (I.normalizedSpeed a)
        (2 / I.length * fStarR) (2 / I.length * fStarL) u =
      -(I.normalizedSpeed a * (u ⬝ᵥ (B.massMatrix * B.derivMatrix).mulVec u)) +
        ((I.normalizedSpeed a * (B.rightVec ⬝ᵥ u) - 2 / I.length * fStarR) *
            (u ⬝ᵥ B.rightVec) -
          (I.normalizedSpeed a * (B.leftVec ⬝ᵥ u) - 2 / I.length * fStarL) *
            (u ⬝ᵥ B.leftVec)) := by
    rw [fdgLinearRhs_def]
    dsimp only
    simp only [dotProduct_add, dotProduct_neg, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [hrhs, dotProduct_massMatrix_mul_derivMatrix_mulVec, dotProduct_comm u B.rightVec,
    dotProduct_comm u B.leftVec]
  calc
    (I.length / 2) *
        (-(I.normalizedSpeed a * (((B.rightVec ⬝ᵥ u) ^ 2 - (B.leftVec ⬝ᵥ u) ^ 2) / 2)) +
          ((I.normalizedSpeed a * (B.rightVec ⬝ᵥ u) - 2 / I.length * fStarR) *
              (B.rightVec ⬝ᵥ u) -
            (I.normalizedSpeed a * (B.leftVec ⬝ᵥ u) - 2 / I.length * fStarL) *
              (B.leftVec ⬝ᵥ u)))
      = -(((I.length / 2) * I.normalizedSpeed a) *
            (((B.rightVec ⬝ᵥ u) ^ 2 - (B.leftVec ⬝ᵥ u) ^ 2) / 2)) +
          ((((I.length / 2) * I.normalizedSpeed a) * (B.rightVec ⬝ᵥ u) -
              (I.length / 2) * (2 / I.length * fStarR)) * (B.rightVec ⬝ᵥ u) -
            (((I.length / 2) * I.normalizedSpeed a) * (B.leftVec ⬝ᵥ u) -
              (I.length / 2) * (2 / I.length * fStarL)) * (B.leftVec ⬝ᵥ u)) := by ring
    _ = -(a * (((B.rightVec ⬝ᵥ u) ^ 2 - (B.leftVec ⬝ᵥ u) ^ 2) / 2)) +
          ((a * (B.rightVec ⬝ᵥ u) - fStarR) * (B.rightVec ⬝ᵥ u) -
            (a * (B.leftVec ⬝ᵥ u) - fStarL) * (B.leftVec ⬝ᵥ u)) := by rw [ha, hfR, hfL]
    _ = ((a / 2) * (B.rightVec ⬝ᵥ u) ^ 2 - fStarR * (B.rightVec ⬝ᵥ u)) -
          ((a / 2) * (B.leftVec ⬝ᵥ u) ^ 2 - fStarL * (B.leftVec ⬝ᵥ u)) := by ring

/-- **Theorem 1 (Discrete Energy Dissipation Identity on Periodic Meshes)**:
For a periodic $N$-element mesh ($N \ge 1$) with element intervals $I_k$ and common interface
numerical fluxes $f^*_{k+1/2} = \mathrm{numFlux}(a, \alpha, u_{k+1}^-, u_k^+)$,
$$\sum_{k=0}^{N-1} \frac{h_k}{2} \mathbf{u}_k \cdot \mathrm{fdgLinearRhs}_k =
-\frac{1}{2}(1 - \alpha)|a| \sum_{k=0}^{N-1} (u_{k+1}^- - u_k^+)^2.$$ -/
theorem fdg_periodic_energy_identity {N p : ℕ} (hN : 0 < N) (I : Fin N → ElementInterval)
    (B : PolyBasis p) (a α : ℝ) (u : Fin N → Fin (p + 1) → ℝ) :
    (∑ k : Fin N, (I k).length / 2 *
        (u k ⬝ᵥ fdgLinearRhs B ((I k).normalizedSpeed a)
          (2 / (I k).length *
            numFlux a α (B.leftVec ⬝ᵥ u (nextElem hN k)) (B.rightVec ⬝ᵥ u k))
          (2 / (I k).length *
            numFlux a α (B.leftVec ⬝ᵥ u k) (B.rightVec ⬝ᵥ u (prevElem hN k)))
          (u k))) =
      -(1 / 2) * (1 - α) * |a| *
        ∑ k : Fin N, (B.leftVec ⬝ᵥ u (nextElem hN k) - B.rightVec ⬝ᵥ u k) ^ 2 := by
  let fStar : Fin N → ℝ := fun k =>
    numFlux a α (B.leftVec ⬝ᵥ u (nextElem hN k)) (B.rightVec ⬝ᵥ u k)
  have hterm : ∀ k : Fin N,
      (I k).length / 2 *
          (u k ⬝ᵥ fdgLinearRhs B ((I k).normalizedSpeed a)
            (2 / (I k).length *
              numFlux a α (B.leftVec ⬝ᵥ u (nextElem hN k)) (B.rightVec ⬝ᵥ u k))
            (2 / (I k).length *
              numFlux a α (B.leftVec ⬝ᵥ u k) (B.rightVec ⬝ᵥ u (prevElem hN k)))
            (u k)) =
        ((a / 2) * (B.rightVec ⬝ᵥ u k) ^ 2 - fStar k * (B.rightVec ⬝ᵥ u k)) -
          ((a / 2) * (B.leftVec ⬝ᵥ u k) ^ 2 - fStar (prevElem hN k) * (B.leftVec ⬝ᵥ u k)) := by
    intro k
    have hprev :
        fStar (prevElem hN k) =
          numFlux a α (B.leftVec ⬝ᵥ u k) (B.rightVec ⬝ᵥ u (prevElem hN k)) := by
      dsimp only [fStar]
      rw [nextElem_prevElem]
    rw [← hprev]
    exact element_fdgLinearRhs_energy (I k) B a (fStar k) (fStar (prevElem hN k)) (u k)
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_sub_distrib]
  have hshift :
      (∑ k : Fin N,
        ((a / 2) * (B.leftVec ⬝ᵥ u k) ^ 2 - fStar (prevElem hN k) * (B.leftVec ⬝ᵥ u k))) =
      ∑ k : Fin N,
        ((a / 2) * (B.leftVec ⬝ᵥ u (nextElem hN k)) ^ 2 -
          fStar k * (B.leftVec ⬝ᵥ u (nextElem hN k))) := by
    rw [← sum_nextElem hN
      (fun k => (a / 2) * (B.leftVec ⬝ᵥ u k) ^ 2 - fStar (prevElem hN k) * (B.leftVec ⬝ᵥ u k))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [prevElem_nextElem]
  rw [hshift, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hflux := numFlux_energy_identity a α
    (B.leftVec ⬝ᵥ u (nextElem hN k)) (B.rightVec ⬝ᵥ u k)
  dsimp only [fStar]
  linarith

/-- Non-positivity of the FDG periodic energy dissipation rate when $\alpha \le 1$. -/
theorem fdg_periodic_energy_rhs_nonpos {N p : ℕ} (hN : 0 < N) (I : Fin N → ElementInterval)
    (B : PolyBasis p) (a α : ℝ) (hα : α ≤ 1) (u : Fin N → Fin (p + 1) → ℝ) :
    (∑ k : Fin N, (I k).length / 2 *
        (u k ⬝ᵥ fdgLinearRhs B ((I k).normalizedSpeed a)
          (2 / (I k).length *
            numFlux a α (B.leftVec ⬝ᵥ u (nextElem hN k)) (B.rightVec ⬝ᵥ u k))
          (2 / (I k).length *
            numFlux a α (B.leftVec ⬝ᵥ u k) (B.rightVec ⬝ᵥ u (prevElem hN k)))
          (u k))) ≤ 0 := by
  rw [fdg_periodic_energy_identity]
  have h1 : 0 ≤ (1 / 2 : ℝ) * (1 - α) * |a| := by
    have : 0 ≤ 1 - α := sub_nonneg.mpr hα
    positivity
  have h2 : 0 ≤ ∑ k : Fin N, (B.leftVec ⬝ᵥ u (nextElem hN k) - B.rightVec ⬝ᵥ u k) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

/-- Uniform-mesh specialization ($h_k = h > 0$, $\hat{a} = 2a/h$) of the discrete FDG energy
dissipation identity (Eq. 19). -/
theorem fdg_uniform_periodic_energy_identity {N p : ℕ} (hN : 0 < N) {h : ℝ} (hh : 0 < h)
    (B : PolyBasis p) (a α : ℝ) (u : Fin N → Fin (p + 1) → ℝ) :
    (∑ k : Fin N,
        u k ⬝ᵥ fdgLinearRhs B (2 * a / h)
          (numFlux (2 * a / h) α (B.leftVec ⬝ᵥ u (nextElem hN k)) (B.rightVec ⬝ᵥ u k))
          (numFlux (2 * a / h) α (B.leftVec ⬝ᵥ u k) (B.rightVec ⬝ᵥ u (prevElem hN k)))
          (u k)) =
      -(1 / 2) * (1 - α) * |2 * a / h| *
        ∑ k : Fin N, (B.leftVec ⬝ᵥ u (nextElem hN k) - B.rightVec ⬝ᵥ u k) ^ 2 := by
  let I : Fin N → ElementInterval := fun _ => ⟨0, h, hh⟩
  have hId := fdg_periodic_energy_identity hN I B a α u
  have hlen : ∀ k, (I k).length = h := fun _ => by simp [I, ElementInterval.length_def]
  have hspd : ∀ k, (I k).normalizedSpeed a = 2 * a / h := fun _ => by
    simp [I, ElementInterval.normalizedSpeed_def, ElementInterval.length_def]
  have h2h : 0 < 2 / h := by positivity
  have hflux : ∀ uP uM, (2 / h) * numFlux a α uP uM = numFlux (2 * a / h) α uP uM := by
    intro uP uM
    rw [show 2 * a / h = (2 / h) * a by ring, numFlux_smul_of_pos h2h]
  simp_rw [hlen, hspd, hflux] at hId
  have hmul : (h / 2) *
      (∑ k : Fin N,
        u k ⬝ᵥ fdgLinearRhs B (2 * a / h)
          (numFlux (2 * a / h) α (B.leftVec ⬝ᵥ u (nextElem hN k)) (B.rightVec ⬝ᵥ u k))
          (numFlux (2 * a / h) α (B.leftVec ⬝ᵥ u k) (B.rightVec ⬝ᵥ u (prevElem hN k)))
          (u k)) =
      (h / 2) *
        (-(1 / 2) * (1 - α) * |2 * a / h| *
          ∑ k : Fin N, (B.leftVec ⬝ᵥ u (nextElem hN k) - B.rightVec ⬝ᵥ u k) ^ 2) := by
    rw [Finset.mul_sum, hId, show 2 * a / h = (2 / h) * a by ring, abs_mul, abs_of_pos h2h]
    have hh0 : h ≠ 0 := hh.ne'
    field_simp [hh0]
  exact mul_left_cancel₀ (by positivity : h / 2 ≠ 0) hmul

/-- Weighted discrete $(\mathbf{M} + \mathbf{K})$-energy functional
$\frac{1}{2}\|u^h\|_{\mathbf{M}+\mathbf{K}}^2 =
\sum_{k=0}^{N-1} \frac{h_k}{2} (\hat{\mathbf{u}}_k^h)^T (\mathbf{M} + \mathbf{K})
\hat{\mathbf{u}}_k^h$ (Eq. 18). -/
@[expose, nolint defsWithUnderscore]
def fdgEnergy {N p : ℕ} (I : Fin N → ElementInterval) (B : PolyBasis p)
    (K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) (u : Fin N → Fin (p + 1) → ℝ) : ℝ :=
  ∑ k : Fin N, (I k).length / 2 * (star (u k) ⬝ᵥ (B.massMatrix + K).mulVec (u k))

lemma fdgEnergy_def {N p : ℕ} (I : Fin N → ElementInterval) (B : PolyBasis p)
    (K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ) :
    fdgEnergy I B K = fun u =>
      ∑ k : Fin N, (I k).length / 2 * (star (u k) ⬝ᵥ (B.massMatrix + K).mulVec (u k)) := rfl

/-- Non-negativity of `fdgEnergy` when $\mathbf{M} + \mathbf{K} \succ 0$. -/
theorem fdgEnergy_nonneg {N p : ℕ} (I : Fin N → ElementInterval) (B : PolyBasis p)
    {K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hMK : (B.massMatrix + K).PosDef)
    (u : Fin N → Fin (p + 1) → ℝ) :
    0 ≤ fdgEnergy I B K u := by
  rw [fdgEnergy_def I B K]
  refine Finset.sum_nonneg fun k _ => mul_nonneg (half_pos (I k).length_pos).le ?_
  by_cases hk : u k = 0
  · simp [hk]
  · exact ((Matrix.posDef_iff_dotProduct_mulVec.mp hMK).2 hk).le

/-- Strict positivity of `fdgEnergy` for any nonzero discrete state when
$\mathbf{M} + \mathbf{K} \succ 0$. -/
theorem fdgEnergy_pos_of_ne_zero {N p : ℕ} (I : Fin N → ElementInterval) (B : PolyBasis p)
    {K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ} (hMK : (B.massMatrix + K).PosDef)
    {u : Fin N → Fin (p + 1) → ℝ} (hu : u ≠ 0) :
    0 < fdgEnergy I B K u := by
  have hex : ∃ k : Fin N, u k ≠ 0 := by
    by_contra! hall
    exact hu (funext hall)
  rcases hex with ⟨k₀, hk₀⟩
  rw [fdgEnergy_def I B K]
  refine Finset.sum_pos' (fun k _ => mul_nonneg (half_pos (I k).length_pos).le ?_)
    ⟨k₀, Finset.mem_univ k₀, mul_pos (half_pos (I k₀).length_pos)
      ((Matrix.posDef_iff_dotProduct_mulVec.mp hMK).2 hk₀)⟩
  by_cases hk : u k = 0
  · simp [hk]
  · exact ((Matrix.posDef_iff_dotProduct_mulVec.mp hMK).2 hk).le

private lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (t : ℝ) (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℝ)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma hasDerivAt_quadForm_symm {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) {v dv : ℝ → Fin n → ℝ} {t : ℝ}
    (hv : ∀ i, HasDerivAt (fun s => v s i) (dv t i) t) :
    HasDerivAt (fun s => v s ⬝ᵥ A.mulVec (v s)) (2 * (v t ⬝ᵥ A.mulVec (dv t))) t := by
  have hexpr :
      (fun s => v s ⬝ᵥ A.mulVec (v s)) =
        fun s => ∑ i : Fin n, ∑ j : Fin n, A i j * (v s i * v s j) := by
    ext s
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hexpr]
  have hsum :
      HasDerivAt (fun s => ∑ i : Fin n, ∑ j : Fin n, A i j * (v s i * v s j))
        (∑ i : Fin n, ∑ j : Fin n, A i j * (dv t i * v t j + v t i * dv t j)) t :=
    hasDerivAt_finset_sum Finset.univ _ _ t fun i _ =>
      hasDerivAt_finset_sum Finset.univ _ _ t fun j _ =>
        ((hv i).mul (hv j)).const_mul (A i j)
  refine hsum.congr_deriv ?_
  have hsplit :
      (∑ i : Fin n, ∑ j : Fin n, A i j * (dv t i * v t j + v t i * dv t j)) =
        (∑ i : Fin n, ∑ j : Fin n, A j i * (v t j * dv t i)) +
          ∑ i : Fin n, ∑ j : Fin n, A i j * (v t i * dv t j) := by
    simp only [mul_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : A i j = A j i := by
      simpa [Matrix.transpose_apply] using congr_fun (congr_fun hA j) i
    rw [hij]; ring
  rw [hsplit, Finset.sum_comm, ← Finset.sum_add_distrib]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma hasDerivAt_weightedQuadFormSum {N m : ℕ} (w : Fin N → ℝ)
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsSymm)
    {u du : ℝ → Fin N → Fin m → ℝ} {t : ℝ}
    (hu : ∀ k i, HasDerivAt (fun s => u s k i) (du t k i) t) :
    HasDerivAt
      (fun s => ∑ k : Fin N, (w k / 2) * (u s k ⬝ᵥ M.mulVec (u s k)))
      (∑ k : Fin N, w k * (u t k ⬝ᵥ M.mulVec (du t k))) t := by
  classical
  have hgen : ∀ S : Finset (Fin N),
      HasDerivAt
        (fun s => ∑ k ∈ S, (w k / 2) * (u s k ⬝ᵥ M.mulVec (u s k)))
        (∑ k ∈ S, w k * (u t k ⬝ᵥ M.mulVec (du t k))) t := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using hasDerivAt_const t (0 : ℝ)
    | @insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_deriv :
          HasDerivAt (fun s => (w a / 2) * (u s a ⬝ᵥ M.mulVec (u s a)))
            (w a * (u t a ⬝ᵥ M.mulVec (du t a))) t := by
        have hq :=
          (hasDerivAt_quadForm_symm hM
            (v := fun s => u s a) (dv := fun s => du s a) (hu a)).const_mul (w a / 2)
        exact hq.congr_deriv (by ring)
      exact ha_deriv.add ih
  exact hgen Finset.univ

/-- **Theorem 1 (Semi-Discrete Time Derivative & Linear Stability)**:
Along any differentiable solution $\mathbf{u}(t)$ of the semi-discrete linear FDG system
$(\mathbf{M} + \mathbf{K})\dot{\mathbf{u}}_k = \mathrm{fdgLinearRhs}_k$ on a periodic mesh
with $\mathbf{M} + \mathbf{K} \succ 0$ and $\alpha \le 1$, the energy
$E(t) = \sum_k \frac{h_k}{2} \mathbf{u}_k(t)^T (\mathbf{M} + \mathbf{K})\mathbf{u}_k(t)$
satisfies $\frac{d}{dt} E(t) \le 0$. -/
theorem fdg_linear_stability_deriv_nonpos {N p : ℕ} (hN : 0 < N) (I : Fin N → ElementInterval)
    (B : PolyBasis p) {K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hMK : (B.massMatrix + K).PosDef) (a α : ℝ) (hα : α ≤ 1)
    {u du : ℝ → Fin N → Fin (p + 1) → ℝ} {t : ℝ}
    (hu : ∀ k i, HasDerivAt (fun s => u s k i) (du t k i) t)
    (hode : ∀ k : Fin N,
      (B.massMatrix + K).mulVec (du t k) =
        fdgLinearRhs B ((I k).normalizedSpeed a)
          (2 / (I k).length *
            numFlux a α (B.leftVec ⬝ᵥ u t (nextElem hN k)) (B.rightVec ⬝ᵥ u t k))
          (2 / (I k).length *
            numFlux a α (B.leftVec ⬝ᵥ u t k) (B.rightVec ⬝ᵥ u t (prevElem hN k)))
          (u t k)) :
    ∃ dE : ℝ, HasDerivAt (fun s => fdgEnergy I B K (u s)) dE t ∧ dE ≤ 0 := by
  refine ⟨∑ k : Fin N, (I k).length * (u t k ⬝ᵥ (B.massMatrix + K).mulVec (du t k)), ?_, ?_⟩
  · rw [fdgEnergy_def]
    simp only [star_trivial]
    exact hasDerivAt_weightedQuadFormSum (fun k => (I k).length) hMK.1 hu
  · have hhalf :
        (∑ k : Fin N, (I k).length * (u t k ⬝ᵥ (B.massMatrix + K).mulVec (du t k))) =
          2 *
            (∑ k : Fin N, (I k).length / 2 *
              (u t k ⬝ᵥ fdgLinearRhs B ((I k).normalizedSpeed a)
                (2 / (I k).length *
                  numFlux a α (B.leftVec ⬝ᵥ u t (nextElem hN k)) (B.rightVec ⬝ᵥ u t k))
                (2 / (I k).length *
                  numFlux a α (B.leftVec ⬝ᵥ u t k) (B.rightVec ⬝ᵥ u t (prevElem hN k)))
                (u t k))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hode k]
      ring
    rw [hhalf]
    have hnonpos := fdg_periodic_energy_rhs_nonpos hN I B a α hα (u t)
    linarith

/-! ## Theorem 2: Conservativeness of FDG Schemes (Equations (20)–(23)) -/

/-- Canonical zeroth unit basis vector $(\hat{\mathbf{e}}^0)_i = \delta_{i0}$ (Theorem 2). -/
@[nolint defsWithUnderscore]
def legendreUnitVec0 (p : ℕ) : Fin (p + 1) → ℝ :=
  fun i => if i = 0 then 1 else 0

lemma legendreUnitVec0_def (p : ℕ) :
    legendreUnitVec0 p = fun i => if i = 0 then 1 else 0 := by
  unfold legendreUnitVec0; rfl

@[simp]
lemma legendreUnitVec0_apply (p : ℕ) (i : Fin (p + 1)) :
    legendreUnitVec0 p i = if i = 0 then 1 else 0 := by
  unfold legendreUnitVec0; rfl

/-- Integral of a Legendre-basis polynomial equals
$2 u_0 = (\hat{\mathbf{e}}^0)^T \mathbf{M} \mathbf{u}$. -/
theorem integral_legendrePoly_eq_two_mul_e0 (p : ℕ) (u : Fin (p + 1) → ℝ) :
    (∫ ξ in (-1 : ℝ)..1, ∑ i : Fin (p + 1), u i * (Polynomial.legendre i.1).eval ξ) =
      2 * u 0 ∧
    legendreUnitVec0 p ⬝ᵥ (legendreMassMatrix p).mulVec u = 2 * u 0 := by
  refine ⟨?_, ?_⟩
  · rw [intervalIntegral.integral_finsetSum]
    · have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (p + 1))),
          (∫ ξ in (-1 : ℝ)..1, u i * (Polynomial.legendre i.1).eval ξ) =
            if i = 0 then 2 * u 0 else 0 := by
        intro i _
        have h0 :
            (fun ξ => u i * (Polynomial.legendre i.1).eval ξ) =
              fun ξ =>
                u i * ((Polynomial.legendre 0).eval ξ * (Polynomial.legendre i.1).eval ξ) := by
          ext ξ; simp [Polynomial.legendre_zero]
        rw [h0, intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre]
        by_cases hi : i = 0
        · subst hi; simp [mul_comm]
        · have hne : (0 : ℕ) ≠ i.1 := fun h => hi (Fin.ext h.symm)
          simp [hi, hne]
      rw [Finset.sum_congr rfl hterm]
      simp
    · intro i _
      exact (continuous_const.mul
        (continuous_poly_eval (Polynomial.legendre i.1))).intervalIntegrable _ _
  · simp only [dotProduct, legendreUnitVec0_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mulVec, legendreMassMatrix_apply]
    simp

/-- When $(\hat{\mathbf{e}}^0)^T \mathbf{K} = 0$,
$(\hat{\mathbf{e}}^0)^T (\mathbf{M} + \mathbf{K}) \mathbf{u} = 2 u_0$. -/
theorem e0_dot_legendreMassMatrix_add_mulVec {p : ℕ}
    {K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hK : ∀ j, K 0 j = 0) (u : Fin (p + 1) → ℝ) :
    legendreUnitVec0 p ⬝ᵥ (legendreMassMatrix p + K).mulVec u = 2 * u 0 := by
  rw [Matrix.add_mulVec, dotProduct_add, (integral_legendrePoly_eq_two_mul_e0 p u).2]
  have hKu : legendreUnitVec0 p ⬝ᵥ K.mulVec u = 0 := by
    simp only [dotProduct, legendreUnitVec0_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mulVec, hK, Finset.sum_const_zero]
  rw [hKu, add_zero]

/-- Row 0 identity of $\mathbf{M}\mathbf{D}$ in the Legendre basis:
$(\mathbf{M}\mathbf{D})_{0 j} = \mathbf{r}_j - \mathbf{l}_j = 1 - (-1)^j$. -/
lemma legendreMassMatrix_mul_diffMatrix_row_zero (p : ℕ) (j : Fin (p + 1)) :
    (legendreMassMatrix p * legendreDiffMatrix p) 0 j =
      legendreRightVec p j - legendreLeftVec p j := by
  simp only [Matrix.mul_apply, legendreMassMatrix_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, legendreDiffMatrix_apply,
    legendreRightVec_apply, legendreLeftVec_apply]
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
  · simp [hj0]
  · by_cases hodd : Odd j.1
    · have hneg : (-1 : ℝ) ^ j.1 = -1 := hodd.neg_one_pow
      simp [hjpos, hodd, hneg]
      ring
    · have heven : Even j.1 := Nat.not_odd_iff_even.mp hodd
      have hpos1 : (-1 : ℝ) ^ j.1 = 1 := heven.neg_one_pow
      simp [hjpos, hodd, hpos1]

/-- **Theorem 2 (Elementwise Conservation of FDG Schemes)**:
In the Legendre basis, $(\hat{\mathbf{e}}^0)^T \mathrm{fdgGeneralRhs}(\bm{\psi},
\hat{\mathbf{f}}^h, \hat{f}^*_R, \hat{f}^*_L) = -(\hat{f}^*_R - \hat{f}^*_L)$, so whenever
$(\hat{\mathbf{e}}^0)^T \mathbf{K} = 0$ and $(\mathbf{M} + \mathbf{K})\dot{\mathbf{u}} =
\mathrm{fdgGeneralRhs}$,
$$\int_{-1}^1 \sum_{i=0}^p \dot{u}_i P_i(\xi)\,d\xi = -(\hat{f}^*_R - \hat{f}^*_L).$$ -/
theorem fdg_e0_dot_fdgGeneralRhs (p : ℕ) (fHat : Fin (p + 1) → ℝ) (fStarR fStarL : ℝ) :
    legendreUnitVec0 p ⬝ᵥ fdgGeneralRhs (legendrePolyBasis p) fHat fStarR fStarL =
      -(fStarR - fStarL) := by
  have hM : (legendrePolyBasis p).massMatrix = legendreMassMatrix p := rfl
  have hD : (legendrePolyBasis p).derivMatrix = legendreDiffMatrix p := rfl
  have hr : (legendrePolyBasis p).rightVec = legendreRightVec p := rfl
  have hl : (legendrePolyBasis p).leftVec = legendreLeftVec p := rfl
  have h0 : legendreUnitVec0 p ⬝ᵥ fdgGeneralRhs (legendrePolyBasis p) fHat fStarR fStarL =
      fdgGeneralRhs (legendrePolyBasis p) fHat fStarR fStarL 0 := by
    simp only [dotProduct, legendreUnitVec0_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [h0, fdgGeneralRhs_apply, hM, hD, hr, hl]
  have hr0 : legendreRightVec p 0 = 1 := by simp
  have hl0 : legendreLeftVec p 0 = 1 := by simp
  rw [hr0, hl0]
  have hMD :
      ((legendreMassMatrix p * legendreDiffMatrix p).mulVec fHat) 0 =
        legendreRightVec p ⬝ᵥ fHat - legendreLeftVec p ⬝ᵥ fHat := by
    simp only [Matrix.mulVec, dotProduct, legendreMassMatrix_mul_diffMatrix_row_zero, sub_mul,
      Finset.sum_sub_distrib]
  rw [hMD]
  ring

theorem fdg_element_conservation {p : ℕ} {K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hK : ∀ j, K 0 j = 0) (fHat du : Fin (p + 1) → ℝ)
    (fStarR fStarL : ℝ)
    (hode : (legendreMassMatrix p + K).mulVec du =
      fdgGeneralRhs (legendrePolyBasis p) fHat fStarR fStarL) :
    (∫ ξ in (-1 : ℝ)..1, ∑ i : Fin (p + 1), du i * (Polynomial.legendre i.1).eval ξ) =
      -(fStarR - fStarL) := by
  rw [(integral_legendrePoly_eq_two_mul_e0 p du).1,
    ← e0_dot_legendreMassMatrix_add_mulVec hK du, hode, fdg_e0_dot_fdgGeneralRhs]

/-- **Theorem 2 (Global Periodic Conservation of FDG Schemes)**:
Summing over periodic elements $k = 0, \dots, N-1$ with single-valued physical interface fluxes
$f^*_{k+1/2}$ yields $\sum_{k=0}^{N-1} \frac{h_k}{2}
\int_{-1}^1 \sum_{i=0}^p (\dot{\mathbf{u}}_k)_i P_i(\xi)\,d\xi = 0$. -/
theorem fdg_periodic_global_conservation {N p : ℕ} (hN : 0 < N)
    (I : Fin N → ElementInterval) {K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hK : ∀ j, K 0 j = 0)
    (fHat du : Fin N → Fin (p + 1) → ℝ) (fStar : Fin N → ℝ)
    (hode : ∀ k : Fin N,
      (legendreMassMatrix p + K).mulVec (du k) =
        fdgGeneralRhs (legendrePolyBasis p) (fHat k)
          (2 / (I k).length * fStar k) (2 / (I k).length * fStar (prevElem hN k))) :
    (∑ k : Fin N, (I k).length / 2 *
        (∫ ξ in (-1 : ℝ)..1,
          ∑ i : Fin (p + 1), du k i * (Polynomial.legendre i.1).eval ξ)) = 0 := by
  have hterm : ∀ k : Fin N,
      (I k).length / 2 *
          (∫ ξ in (-1 : ℝ)..1,
            ∑ i : Fin (p + 1), du k i * (Polynomial.legendre i.1).eval ξ) =
        -(fStar k - fStar (prevElem hN k)) := by
    intro k
    have hL : (I k).length ≠ 0 := (I k).length_ne_zero
    rw [fdg_element_conservation hK (fHat k) (du k) _ _ (hode k)]
    field_simp [hL]
  simp_rw [hterm, neg_sub, Finset.sum_sub_distrib, sum_prevElem]
  exact sub_self _

/-- Global periodic conservation specialized to linear advection (`fdgLinearRhs`, Theorem 2). -/
theorem fdg_linear_periodic_global_conservation {N p : ℕ} (hN : 0 < N)
    (I : Fin N → ElementInterval) {K : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hK : ∀ j, K 0 j = 0) (a : ℝ)
    (u du : Fin N → Fin (p + 1) → ℝ) (fStar : Fin N → ℝ)
    (hode : ∀ k : Fin N,
      (legendreMassMatrix p + K).mulVec (du k) =
        fdgLinearRhs (legendrePolyBasis p) ((I k).normalizedSpeed a)
          (2 / (I k).length * fStar k) (2 / (I k).length * fStar (prevElem hN k)) (u k)) :
    (∑ k : Fin N, (I k).length / 2 *
        (∫ ξ in (-1 : ℝ)..1,
          ∑ i : Fin (p + 1), du k i * (Polynomial.legendre i.1).eval ξ)) = 0 :=
  fdg_periodic_global_conservation hN I hK (fun k => ((I k).normalizedSpeed a) • u k) du fStar
    fun k => by rw [← fdgLinearRhs_eq_fdgGeneralRhs]; exact hode k

/-! ## Theorem 3: Conservativeness of FR Schemes (Equations (16)–(20)) -/

/-- **Theorem 3 (Row 0 of $(\mathbf{M} + \mathbf{Q})^{-1}$ in the Legendre Basis)**:
If $\mathbf{M} + \mathbf{Q}$ is invertible and $(\hat{\mathbf{e}}^0)^T \mathbf{Q} = 0$, then
row $0$ of $(\mathbf{M} + \mathbf{Q})^{-1}$ equals row $0$ of $\mathbf{M}^{-1}$, i.e.,
$((\mathbf{M} + \mathbf{Q})^{-1})_{0j} = \frac{1}{2}\delta_{0j}$. -/
theorem inv_legendreMassMatrix_add_row_zero {p : ℕ}
    {Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hInv : IsUnit (legendreMassMatrix p + Q).det)
    (hQ_left : ∀ j, Q 0 j = 0) (j : Fin (p + 1)) :
    (legendreMassMatrix p + Q)⁻¹ 0 j = if j = 0 then 1 / 2 else 0 := by
  let w : Fin (p + 1) → ℝ := fun k => if k = 0 then 1 / 2 else 0
  have hrow : ∀ i : Fin (p + 1),
      (∑ k : Fin (p + 1), w k * (legendreMassMatrix p + Q) k i) =
        if i = 0 then 1 else 0 := by
    intro i
    simp only [w, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.add_apply, legendreMassMatrix_apply, hQ_left]
    by_cases hi : i = 0
    · subst hi; simp
    · have hne : (0 : Fin (p + 1)) ≠ i := Ne.symm hi
      simp [hi, hne]
  have hmul := Matrix.mul_nonsing_inv (legendreMassMatrix p + Q) hInv
  have hentry :
      (∑ k : Fin (p + 1), w k * ((legendreMassMatrix p + Q) * (legendreMassMatrix p + Q)⁻¹) k j) =
        w j := by
    rw [hmul]
    simp [w, Matrix.one_apply, eq_comm]
  have hlhs :
      (∑ k : Fin (p + 1), w k * ((legendreMassMatrix p + Q) * (legendreMassMatrix p + Q)⁻¹) k j) =
        (legendreMassMatrix p + Q)⁻¹ 0 j := by
    simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner :
        (∑ i : Fin (p + 1), ∑ k : Fin (p + 1),
          w k * ((legendreMassMatrix p + Q) k i * (legendreMassMatrix p + Q)⁻¹ i j)) =
        ∑ i : Fin (p + 1),
          (∑ k : Fin (p + 1), w k * (legendreMassMatrix p + Q) k i) *
            (legendreMassMatrix p + Q)⁻¹ i j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hinner]
    simp_rw [hrow]
    simp
  rw [← hlhs, hentry]

/-- Column 0 of $(\mathbf{M} + \mathbf{Q})^{-1}$ in the Legendre basis when
$\mathbf{Q}\hat{\mathbf{e}}^0 = 0$. -/
theorem inv_legendreMassMatrix_add_col_zero {p : ℕ}
    {Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hInv : IsUnit (legendreMassMatrix p + Q).det)
    (hQ_right : ∀ i, Q i 0 = 0) (i : Fin (p + 1)) :
    (legendreMassMatrix p + Q)⁻¹ i 0 = if i = 0 then 1 / 2 else 0 := by
  let w : Fin (p + 1) → ℝ := fun k => if k = 0 then 1 / 2 else 0
  have hcol : ∀ j : Fin (p + 1),
      (∑ k : Fin (p + 1), (legendreMassMatrix p + Q) j k * w k) =
        if j = 0 then 1 else 0 := by
    intro j
    simp only [w, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Matrix.add_apply, legendreMassMatrix_apply, hQ_right]
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]
  have hmul := Matrix.nonsing_inv_mul (legendreMassMatrix p + Q) hInv
  have hentry :
      (∑ k : Fin (p + 1), ((legendreMassMatrix p + Q)⁻¹ * (legendreMassMatrix p + Q)) i k * w k) =
        w i := by
    rw [hmul]
    simp [w, Matrix.one_apply]
  have hlhs :
      (∑ k : Fin (p + 1), ((legendreMassMatrix p + Q)⁻¹ * (legendreMassMatrix p + Q)) i k * w k) =
        (legendreMassMatrix p + Q)⁻¹ i 0 := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner :
        (∑ j : Fin (p + 1), ∑ k : Fin (p + 1),
          ((legendreMassMatrix p + Q)⁻¹ i j * (legendreMassMatrix p + Q) j k) * w k) =
        ∑ j : Fin (p + 1),
          (legendreMassMatrix p + Q)⁻¹ i j *
            (∑ k : Fin (p + 1), (legendreMassMatrix p + Q) j k * w k) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hinner]
    simp_rw [hcol]
    simp
  rw [← hlhs, hentry]

/-- **Theorem 3 (Right Correction Function Boundary Integral)**:
In the Legendre basis, if $\mathbf{M} + \mathbf{Q}$ is invertible and
$(\hat{\mathbf{e}}^0)^T\mathbf{Q} = \mathbf{Q}\hat{\mathbf{e}}^0 = 0$, then
$\int_{-1}^1 g_R'(\xi)\,d\xi = 1$ (Eq. 19). -/
theorem integral_corrRightDeriv_eq_one {p : ℕ}
    {Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hInv : IsUnit (legendreMassMatrix p + Q).det)
    (hQ_left : ∀ j, Q 0 j = 0)
    (_hQ_right : ∀ i, Q i 0 = 0) :
    ∫ ξ in (-1 : ℝ)..1, corrRightDeriv (legendrePolyBasis p) Q ξ = 1 := by
  have hM : (legendrePolyBasis p).massMatrix = legendreMassMatrix p := rfl
  have hr : (legendrePolyBasis p).rightVec = legendreRightVec p := rfl
  have hp : ∀ i : Fin (p + 1),
      (legendrePolyBasis p).poly i = Polynomial.legendre i.1 := fun _ => rfl
  simp_rw [corrRightDeriv_apply, hM, hr, hp]
  rw [intervalIntegral.integral_finsetSum]
  · have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (p + 1))),
        (∫ ξ in (-1 : ℝ)..1,
          (Polynomial.legendre i.1).eval ξ *
            ((legendreMassMatrix p + Q)⁻¹.mulVec (legendreRightVec p) i)) =
          if i = 0 then
            2 * ((legendreMassMatrix p + Q)⁻¹.mulVec (legendreRightVec p) 0)
          else 0 := by
      intro i _
      rw [intervalIntegral.integral_mul_const]
      have h0 :
          (∫ ξ in (-1 : ℝ)..1, (Polynomial.legendre i.1).eval ξ) =
            ∫ ξ in (-1 : ℝ)..1,
              (Polynomial.legendre 0).eval ξ * (Polynomial.legendre i.1).eval ξ := by
        refine intervalIntegral.integral_congr fun ξ _ => by simp [Polynomial.legendre_zero]
      rw [h0, Polynomial.integral_legendre_mul_legendre]
      by_cases hi : i = 0
      · subst hi; simp [mul_comm]
      · have hne : (0 : ℕ) ≠ i.1 := fun h => hi (Fin.ext h.symm)
        simp [hi, hne]
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct,
      inv_legendreMassMatrix_add_row_zero hInv hQ_left, legendreRightVec_apply, mul_one]
    norm_num
  · intro i _
    exact ((continuous_poly_eval (Polynomial.legendre i.1)).mul continuous_const).intervalIntegrable
      _ _

/-- **Theorem 3 (Left Correction Function Boundary Integral)**:
In the Legendre basis, if $\mathbf{M} + \mathbf{Q}$ is invertible and
$(\hat{\mathbf{e}}^0)^T\mathbf{Q} = \mathbf{Q}\hat{\mathbf{e}}^0 = 0$, then
$\int_{-1}^1 g_L'(\xi)\,d\xi = -1$ (Eq. 20). -/
theorem integral_corrLeftDeriv_eq_neg_one {p : ℕ}
    {Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hInv : IsUnit (legendreMassMatrix p + Q).det)
    (hQ_left : ∀ j, Q 0 j = 0)
    (_hQ_right : ∀ i, Q i 0 = 0) :
    ∫ ξ in (-1 : ℝ)..1, corrLeftDeriv (legendrePolyBasis p) Q ξ = -1 := by
  have hM : (legendrePolyBasis p).massMatrix = legendreMassMatrix p := rfl
  have hl : (legendrePolyBasis p).leftVec = legendreLeftVec p := rfl
  have hp : ∀ i : Fin (p + 1),
      (legendrePolyBasis p).poly i = Polynomial.legendre i.1 := fun _ => rfl
  simp_rw [corrLeftDeriv_apply, hM, hl, hp]
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_finsetSum]
  · have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (p + 1))),
        (∫ ξ in (-1 : ℝ)..1,
          (Polynomial.legendre i.1).eval ξ *
            ((legendreMassMatrix p + Q)⁻¹.mulVec (legendreLeftVec p) i)) =
          if i = 0 then
            2 * ((legendreMassMatrix p + Q)⁻¹.mulVec (legendreLeftVec p) 0)
          else 0 := by
      intro i _
      rw [intervalIntegral.integral_mul_const]
      have h0 :
          (∫ ξ in (-1 : ℝ)..1, (Polynomial.legendre i.1).eval ξ) =
            ∫ ξ in (-1 : ℝ)..1,
              (Polynomial.legendre 0).eval ξ * (Polynomial.legendre i.1).eval ξ := by
        refine intervalIntegral.integral_congr fun ξ _ => by simp [Polynomial.legendre_zero]
      rw [h0, Polynomial.integral_legendre_mul_legendre]
      by_cases hi : i = 0
      · subst hi; simp [mul_comm]
      · have hne : (0 : ℕ) ≠ i.1 := fun h => hi (Fin.ext h.symm)
        simp [hi, hne]
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mulVec, dotProduct,
      inv_legendreMassMatrix_add_row_zero hInv hQ_left, legendreLeftVec_apply, ite_mul, zero_mul]
    norm_num
  · intro i _
    exact ((continuous_poly_eval (Polynomial.legendre i.1)).mul continuous_const).intervalIntegrable
      _ _

/-- **Theorem 3 (Elementwise Conservation of FR Schemes)**:
Under $(\hat{\mathbf{e}}^0)^T\mathbf{Q} = \mathbf{Q}\hat{\mathbf{e}}^0 = 0$ and invertibility of
$\mathbf{M} + \mathbf{Q}$, the FR spatial operator satisfies
$\int_{-1}^1 \sum_{i=0}^p (\mathrm{frRhs})_i P_i(\xi)\,d\xi = -(\hat{f}^*_R - \hat{f}^*_L)$. -/
theorem fr_element_conservation {p : ℕ}
    {Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hInv : IsUnit (legendreMassMatrix p + Q).det)
    (hQ_left : ∀ j, Q 0 j = 0)
    (hQ_right : ∀ i, Q i 0 = 0)
    (fHat : Fin (p + 1) → ℝ) (fStarR fStarL : ℝ) :
    (∫ ξ in (-1 : ℝ)..1,
        ∑ i : Fin (p + 1), frRhs (legendrePolyBasis p) Q fHat fStarR fStarL i *
          (Polynomial.legendre i.1).eval ξ) =
      -(fStarR - fStarL) := by
  have hp : ∀ i : Fin (p + 1),
      (legendrePolyBasis p).poly i = Polynomial.legendre i.1 := fun _ => rfl
  have hr : (legendrePolyBasis p).rightVec = legendreRightVec p := rfl
  have hl : (legendrePolyBasis p).leftVec = legendreLeftVec p := rfl
  have hD : (legendrePolyBasis p).derivMatrix = legendreDiffMatrix p := rfl
  have heval :
      (fun ξ => ∑ i : Fin (p + 1),
        frRhs (legendrePolyBasis p) Q fHat fStarR fStarL i * (Polynomial.legendre i.1).eval ξ) =
      fun ξ =>
        -(∑ i : Fin (p + 1), (legendreDiffMatrix p).mulVec fHat i *
            (Polynomial.legendre i.1).eval ξ) +
          (legendreRightVec p ⬝ᵥ fHat - fStarR) * corrRightDeriv (legendrePolyBasis p) Q ξ +
          (legendreLeftVec p ⬝ᵥ fHat - fStarL) * corrLeftDeriv (legendrePolyBasis p) Q ξ := by
    ext ξ
    simpa only [hp, hr, hl, hD] using eval_frRhs_eq (legendrePolyBasis p) Q fHat fStarR fStarL ξ
  rw [heval]
  have hint1 :
      IntervalIntegrable
        (fun ξ => -(∑ i : Fin (p + 1), (legendreDiffMatrix p).mulVec fHat i *
          (Polynomial.legendre i.1).eval ξ))
        MeasureTheory.volume (-1) 1 :=
    (continuous_finsetSum Finset.univ fun i _ =>
      continuous_const.mul (continuous_poly_eval (Polynomial.legendre i.1))).neg.intervalIntegrable
      _ _
  have hint2 :
      IntervalIntegrable
        (fun ξ => (legendreRightVec p ⬝ᵥ fHat - fStarR) *
          corrRightDeriv (legendrePolyBasis p) Q ξ)
        MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
      (continuous_poly_eval ((legendrePolyBasis p).poly i)).mul
        continuous_const)).intervalIntegrable _ _
  have hint3 :
      IntervalIntegrable
        (fun ξ => (legendreLeftVec p ⬝ᵥ fHat - fStarL) *
          corrLeftDeriv (legendrePolyBasis p) Q ξ)
        MeasureTheory.volume (-1) 1 :=
    (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
      (continuous_poly_eval ((legendrePolyBasis p).poly i)).mul
        continuous_const).neg).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (hint1.add hint2) hint3,
    intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_corrRightDeriv_eq_one hInv hQ_left hQ_right,
    integral_corrLeftDeriv_eq_neg_one hInv hQ_left hQ_right,
    (integral_legendrePoly_eq_two_mul_e0 p ((legendreDiffMatrix p).mulVec fHat)).1]
  have hD0 : ((legendreDiffMatrix p).mulVec fHat) 0 =
      ((legendreRightVec p ⬝ᵥ fHat) - (legendreLeftVec p ⬝ᵥ fHat)) / 2 := by
    have hMD :
        ((legendreMassMatrix p * legendreDiffMatrix p).mulVec fHat) 0 =
          2 * ((legendreDiffMatrix p).mulVec fHat 0) := by
      simp only [Matrix.mulVec, Matrix.mul_apply, legendreMassMatrix_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      norm_num [mul_assoc]
    have hrl :
        ((legendreMassMatrix p * legendreDiffMatrix p).mulVec fHat) 0 =
          legendreRightVec p ⬝ᵥ fHat - legendreLeftVec p ⬝ᵥ fHat := by
      simp only [Matrix.mulVec, dotProduct, legendreMassMatrix_mul_diffMatrix_row_zero, sub_mul,
        Finset.sum_sub_distrib]
    linarith
  rw [hD0]
  ring

/-- **Theorem 3 (Global Periodic Conservation of FR Schemes)**:
Summing over periodic elements with common physical interface fluxes $f^*_{k+1/2}$ yields zero net
rate of change of the global integral. -/
theorem fr_periodic_global_conservation {N p : ℕ} (hN : 0 < N)
    (I : Fin N → ElementInterval) {Q : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ}
    (hInv : IsUnit (legendreMassMatrix p + Q).det)
    (hQ_left : ∀ j, Q 0 j = 0)
    (hQ_right : ∀ i, Q i 0 = 0)
    (fHat : Fin N → Fin (p + 1) → ℝ) (fStar : Fin N → ℝ) :
    (∑ k : Fin N, (I k).length / 2 *
        (∫ ξ in (-1 : ℝ)..1,
          ∑ i : Fin (p + 1),
            frRhs (legendrePolyBasis p) Q (fHat k)
              (2 / (I k).length * fStar k) (2 / (I k).length * fStar (prevElem hN k)) i *
              (Polynomial.legendre i.1).eval ξ)) = 0 := by
  have hterm : ∀ k : Fin N,
      (I k).length / 2 *
        (∫ ξ in (-1 : ℝ)..1,
          ∑ i : Fin (p + 1),
            frRhs (legendrePolyBasis p) Q (fHat k)
              (2 / (I k).length * fStar k) (2 / (I k).length * fStar (prevElem hN k)) i *
              (Polynomial.legendre i.1).eval ξ) =
        -(fStar k - fStar (prevElem hN k)) := by
    intro k
    have hL : (I k).length ≠ 0 := (I k).length_ne_zero
    rw [fr_element_conservation hInv hQ_left hQ_right]
    field_simp [hL]
  simp_rw [hterm, neg_sub, Finset.sum_sub_distrib, sum_prevElem]
  exact sub_self _

/-! ## Energy Stable Flux Reconstruction (ESFR) Schemes (Equations (21)–(24)) -/

/-- ESFR filter/correction matrix in the Legendre basis:
$(\mathbf{K})_{ESFR} = \mathbf{Q}_{ESFR} =
\frac{1}{2} c_p (\mathbf{D}^p)^T \mathbf{M} \mathbf{D}^p$ (Eq. 21). -/
@[nolint defsWithUnderscore]
def esfrFilterMatrix (p : ℕ) (c_p : ℝ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  (c_p / 2) • ((legendreDiffMatrix p ^ p)ᵀ * legendreMassMatrix p * legendreDiffMatrix p ^ p)

lemma esfrFilterMatrix_def (p : ℕ) (c_p : ℝ) :
    esfrFilterMatrix p c_p =
      (c_p / 2) •
        ((legendreDiffMatrix p ^ p)ᵀ * legendreMassMatrix p * legendreDiffMatrix p ^ p) := by
  unfold esfrFilterMatrix; rfl

/-- Explicit diagonal form of `esfrFilterMatrix`:
$(\mathbf{K})_{ESFR} = \mathrm{diag}(0, \dots, 0, c_p k_p^2)$. -/
theorem esfrFilterMatrix_eq_diagonal (p : ℕ) (c_p : ℝ) :
    esfrFilterMatrix p c_p =
      Matrix.diagonal fun i : Fin (p + 1) =>
        if i.1 = p then c_p * (legendreLeadDerivConst p) ^ 2 else 0 := by
  rw [esfrFilterMatrix_def, transpose_diffPow_p_mul_mass_mul_diffPow_p]
  ext i j
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs <;> ring

@[simp]
lemma esfrFilterMatrix_apply (p : ℕ) (c_p : ℝ) (i j : Fin (p + 1)) :
    esfrFilterMatrix p c_p i j =
      if i = j then (if i.1 = p then c_p * (legendreLeadDerivConst p) ^ 2 else 0) else 0 := by
  rw [esfrFilterMatrix_eq_diagonal, Matrix.diagonal_apply]

/-- Lower stability bound $c_{ESFR}^- := \frac{-2}{(2p + 1) k_p^2}$ (Eq. 22). -/
@[nolint defsWithUnderscore]
def esfrMinus (p : ℕ) : ℝ :=
  -2 / ((2 * (p : ℝ) + 1) * (legendreLeadDerivConst p) ^ 2)

lemma esfrMinus_def (p : ℕ) :
    esfrMinus p = -2 / ((2 * (p : ℝ) + 1) * (legendreLeadDerivConst p) ^ 2) := by
  unfold esfrMinus; rfl

/-- ESFR parameter recovering the Spectral Difference scheme:
$c_{SD} := \frac{2p}{(2p + 1)(p + 1) k_p^2}$ (Eq. 24). -/
@[nolint defsWithUnderscore]
def esfrParamSD (p : ℕ) : ℝ :=
  2 * (p : ℝ) / ((2 * (p : ℝ) + 1) * ((p : ℝ) + 1) * (legendreLeadDerivConst p) ^ 2)

lemma esfrParamSD_def (p : ℕ) :
    esfrParamSD p =
      2 * (p : ℝ) / ((2 * (p : ℝ) + 1) * ((p : ℝ) + 1) * (legendreLeadDerivConst p) ^ 2) := by
  unfold esfrParamSD; rfl

/-- ESFR parameter recovering Huynh's $g_2$ scheme:
$c_{HU} := \frac{2(p + 1)}{(2p + 1) p k_p^2}$ (Eq. 24). -/
@[nolint defsWithUnderscore]
def esfrParamHU (p : ℕ) : ℝ :=
  2 * ((p : ℝ) + 1) / ((2 * (p : ℝ) + 1) * (p : ℝ) * (legendreLeadDerivConst p) ^ 2)

lemma esfrParamHU_def (p : ℕ) :
    esfrParamHU p =
      2 * ((p : ℝ) + 1) / ((2 * (p : ℝ) + 1) * (p : ℝ) * (legendreLeadDerivConst p) ^ 2) := by
  unfold esfrParamHU; rfl

/-- Consistency identity $(\mathbf{K})_{ESFR} \mathbf{D} = 0$ ensuring equivalence of the FDG and
FR formulations of ESFR schemes (Section 2.3). -/
theorem esfrFilterMatrix_mul_derivMatrix_eq_zero (p : ℕ) (c_p : ℝ) :
    esfrFilterMatrix p c_p * legendreDiffMatrix p = 0 := by
  rw [esfrFilterMatrix_def, smul_mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← pow_succ,
    legendreDiffMatrix_pow_succ_eq_zero, Matrix.mul_zero, Matrix.mul_zero, smul_zero]

/-- Symmetry $(\mathbf{K})_{ESFR}^T = (\mathbf{K})_{ESFR}$. -/
theorem esfrFilterMatrix_isSymm (p : ℕ) (c_p : ℝ) :
    (esfrFilterMatrix p c_p).IsSymm := by
  rw [esfrFilterMatrix_eq_diagonal]
  exact Matrix.isSymm_diagonal _

/-- Row $0$ and column $0$ of $(\mathbf{K})_{ESFR}$ vanish for all $p \ge 1$, satisfying Theorems 2
and 3 for conservation. -/
theorem esfr_conservative {p : ℕ} (hp : 1 ≤ p) (c_p : ℝ) :
    (∀ j, esfrFilterMatrix p c_p 0 j = 0) ∧
      (∀ i, esfrFilterMatrix p c_p i 0 = 0) := by
  have hp0 : (0 : ℕ) ≠ p := by omega
  refine ⟨fun j => ?_, fun i => ?_⟩
  · simp [esfrFilterMatrix_apply, hp0]
  · simp only [esfrFilterMatrix_apply]
    split_ifs with h1 h2
    · subst h1; simp at h2; omega
    · rfl
    · rfl

/-- Exact linear stability characterization of ESFR schemes (Section 2.3):
$\mathbf{M} + (\mathbf{K})_{ESFR} \succ 0 \iff c_p > c_{ESFR}^-$. -/
theorem esfr_posDef_iff (p : ℕ) (c_p : ℝ) :
    (legendreMassMatrix p + esfrFilterMatrix p c_p).PosDef ↔ esfrMinus p < c_p := by
  have hk_pos : 0 < legendreLeadDerivConst p := legendreLeadDerivConst_pos p
  have hp_pos : (0 : ℝ) < 2 * (p : ℝ) + 1 := by positivity
  have hden_pos : (0 : ℝ) < (2 * (p : ℝ) + 1) * (legendreLeadDerivConst p) ^ 2 := by positivity
  have hsym : (legendreMassMatrix p + esfrFilterMatrix p c_p).IsSymm :=
    (legendrePolyBasis p).massMatrix_isSymm.add (esfrFilterMatrix_isSymm p c_p)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ => ?_, fun hgt => ⟨hsym, fun {v} hv => ?_⟩⟩
  · let ip : Fin (p + 1) := ⟨p, Nat.lt_succ_self p⟩
    let v : Fin (p + 1) → ℝ := fun i => if i = ip then 1 else 0
    have hv_ne : v ≠ 0 := by
      intro h0
      have := congr_fun h0 ip
      simp [v] at this
    have hquad := hpos hv_ne
    have heval :
        star v ⬝ᵥ (legendreMassMatrix p + esfrFilterMatrix p c_p).mulVec v =
          2 / (2 * (p : ℝ) + 1) + c_p * (legendreLeadDerivConst p) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, legendreMassMatrix_apply,
        esfrFilterMatrix_apply, star_trivial, v, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero, ip]
    rw [heval] at hquad
    rw [esfrMinus_def, div_lt_iff₀ hden_pos]
    have hmul := mul_lt_mul_of_pos_right hquad hp_pos
    have hcancel :
        (2 / (2 * (p : ℝ) + 1)) * (2 * (p : ℝ) + 1) = 2 :=
      div_mul_cancel₀ 2 hp_pos.ne'
    have hsimp :
        (2 / (2 * (p : ℝ) + 1) + c_p * (legendreLeadDerivConst p) ^ 2) * (2 * (p : ℝ) + 1) =
          2 + c_p * ((2 * (p : ℝ) + 1) * (legendreLeadDerivConst p) ^ 2) := by
      calc
        (2 / (2 * (p : ℝ) + 1) + c_p * (legendreLeadDerivConst p) ^ 2) * (2 * (p : ℝ) + 1)
          = (2 / (2 * (p : ℝ) + 1)) * (2 * (p : ℝ) + 1) +
              c_p * ((2 * (p : ℝ) + 1) * (legendreLeadDerivConst p) ^ 2) := by ring
        _ = 2 + c_p * ((2 * (p : ℝ) + 1) * (legendreLeadDerivConst p) ^ 2) := by rw [hcancel]
    rw [hsimp, zero_mul] at hmul
    linarith
  · have hquad :
        star v ⬝ᵥ (legendreMassMatrix p + esfrFilterMatrix p c_p).mulVec v =
          ∑ i : Fin (p + 1),
            (2 / (2 * (i.1 : ℝ) + 1) +
              if i.1 = p then c_p * (legendreLeadDerivConst p) ^ 2 else 0) * (v i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, legendreMassMatrix_apply,
        esfrFilterMatrix_apply, star_trivial]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hrow :
          (∑ j : Fin (p + 1),
            ((if i = j then 2 / (2 * (i.1 : ℝ) + 1) else 0) +
              if i = j then if i.1 = p then c_p * (legendreLeadDerivConst p) ^ 2 else 0 else 0) *
              v j) =
          (2 / (2 * (i.1 : ℝ) + 1) +
            if i.1 = p then c_p * (legendreLeadDerivConst p) ^ 2 else 0) * v i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          have hij : i ≠ j := hji.symm
          simp [hij]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [hrow]
      ring
    rw [hquad]
    have hd_pos : ∀ i : Fin (p + 1),
        0 < 2 / (2 * (i.1 : ℝ) + 1) +
          if i.1 = p then c_p * (legendreLeadDerivConst p) ^ 2 else 0 := by
      intro i
      split_ifs with hip
      · rw [esfrMinus_def, div_lt_iff₀ hden_pos] at hgt
        have hnum : 0 < 2 + c_p * ((2 * (p : ℝ) + 1) * (legendreLeadDerivConst p) ^ 2) := by
          linarith
        have hcancel :
            (2 / (2 * (p : ℝ) + 1)) * (2 * (p : ℝ) + 1) = 2 :=
          div_mul_cancel₀ 2 hp_pos.ne'
        have heq :
            2 / (2 * (p : ℝ) + 1) + c_p * (legendreLeadDerivConst p) ^ 2 =
              (2 + c_p * ((2 * (p : ℝ) + 1) * (legendreLeadDerivConst p) ^ 2)) /
                (2 * (p : ℝ) + 1) := by
          rw [eq_div_iff hp_pos.ne']
          calc
            (2 / (2 * (p : ℝ) + 1) + c_p * (legendreLeadDerivConst p) ^ 2) * (2 * (p : ℝ) + 1)
              = (2 / (2 * (p : ℝ) + 1)) * (2 * (p : ℝ) + 1) +
                  c_p * ((2 * (p : ℝ) + 1) * (legendreLeadDerivConst p) ^ 2) := by ring
            _ = 2 + c_p * ((2 * (p : ℝ) + 1) * (legendreLeadDerivConst p) ^ 2) := by rw [hcancel]
        rw [hip, heq]
        exact div_pos hnum hp_pos
      · positivity
    have hex : ∃ i : Fin (p + 1), v i ≠ 0 := by
      by_contra! hall
      exact hv (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    refine Finset.sum_pos' (fun i _ => mul_nonneg (hd_pos i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hd_pos i₀) (sq_pos_of_ne_zero hi₀)⟩

/-- Spectral Difference parameter $c_{SD}$ lies strictly above the ESFR stability threshold
$c_{ESFR}^-$. -/
theorem esfrMinus_lt_esfrParamSD (p : ℕ) : esfrMinus p < esfrParamSD p := by
  have hk_pos : 0 < legendreLeadDerivConst p := legendreLeadDerivConst_pos p
  have hneg : esfrMinus p < 0 := by
    rw [esfrMinus_def]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hnonneg : 0 ≤ esfrParamSD p := by
    rw [esfrParamSD_def]
    positivity
  linarith

/-- Huynh's $g_2$ parameter $c_{HU}$ lies strictly above the ESFR stability threshold
$c_{ESFR}^-$ for all $p \ge 1$. -/
theorem esfrMinus_lt_esfrParamHU {p : ℕ} (hp : 1 ≤ p) : esfrMinus p < esfrParamHU p := by
  have hk_pos : 0 < legendreLeadDerivConst p := legendreLeadDerivConst_pos p
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (by omega)
  have hneg : esfrMinus p < 0 := by
    rw [esfrMinus_def]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hpos : 0 < esfrParamHU p := by
    rw [esfrParamHU_def]
    positivity
  linarith

/-- Positive definiteness $\mathbf{M} + (\mathbf{K})_{ESFR}(c_{SD}) \succ 0$ of the Spectral
Difference scheme. -/
theorem esfr_sd_posDef (p : ℕ) :
    (legendreMassMatrix p + esfrFilterMatrix p (esfrParamSD p)).PosDef :=
  (esfr_posDef_iff p (esfrParamSD p)).mpr (esfrMinus_lt_esfrParamSD p)

/-- Positive definiteness $\mathbf{M} + (\mathbf{K})_{ESFR}(c_{HU}) \succ 0$ of Huynh's $g_2$
scheme for all $p \ge 1$. -/
theorem esfr_hu_posDef {p : ℕ} (hp : 1 ≤ p) :
    (legendreMassMatrix p + esfrFilterMatrix p (esfrParamHU p)).PosDef :=
  (esfr_posDef_iff p (esfrParamHU p)).mpr (esfrMinus_lt_esfrParamHU hp)

end Papers.arxiv_2510_15043
