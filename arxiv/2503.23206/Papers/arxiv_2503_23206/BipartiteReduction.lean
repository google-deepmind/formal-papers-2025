module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Lorenzo Ciardo, Marcin
   Kozik, Jan Tułowiecki, "Classical Simulation of Quantum CSP Strategies", arXiv:2503.23206
   (v1), https://arxiv.org/abs/2503.23206v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23206.BipartiteStrategies
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Schmidt-Subspace Reduction and Repaired Arbitrary-State Theorem 2

This module formalizes the exact Schmidt-rank reduction theorem (`thm_quantum_csp_is_csp_repaired`)
for arbitrary-state bipartite quantum strategies (`BipartiteQuantumStrategy`) over any
finite-dimensional complex Hilbert space $H$:

- `thm_quantum_csp_is_csp_repaired`: an instance $\mathbf{X}$ belongs to
  $\mathrm{CSP}_{\mathrm{bip}}^H(\mathbf{Y})$ if and only if there exists
  $1 \le r \le \dim_{\mathbb{C}}(H)$ such that $\mathbf{X} \to \mathbf{Y}^{\mathbb{C}^r}$.

The proof diagonalizes $N = T^* T$ and $M = T T^*$ where $T$ is the Schmidt operator
`schmidtOp b ψ`, shows that Bob's and Alice's marginal projectors commute with $N$ and $M$
respectively, restricts to the positive singular-value subspaces `V_iso` and `U_iso`
(`subspace_conj_of_commute`, `pvmSubspaceRestrict`), proves the intertwining
$U^* P_y U = V^* Q_y V$, and takes the commuting product PVM (`pvmProdOfCommute`) to witness
membership in $R^{\mathbf{Y}^{\mathbb{C}^r}}$.

## Main declarations

- `Papers.arxiv_2503_23206.thm_quantum_csp_is_csp_repaired`
-/

public section

open scoped InnerProductSpace ComplexOrder TensorProduct

namespace Papers.arxiv_2503_23206

/-! ## Schmidt-Subspace Restriction and Commuting Product PVMs -/

section SchmidtReduction

private lemma subspace_conj_of_commute {r : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (K : H →ₗ[ℂ] H) (hKsym : K.IsSymmetric)
    (W : EuclideanSpace ℂ (Fin r) →ₗᵢ[ℂ] H)
    (wSub : Fin r → H) (hw_eq : ∀ a : Fin r, W (EuclideanSpace.basisFun (Fin r) ℂ a) = wSub a)
    (μ : Fin r → ℝ) (hμ_pos : ∀ a : Fin r, 0 < μ a)
    (hK_eig : ∀ a : Fin r, K (wSub a) = (μ a : ℂ) • wSub a)
    (hK_ker : ∀ z : H, (∀ a : Fin r, ⟪wSub a, z⟫_ℂ = 0) → K z = 0)
    {Q : H →ₗ[ℂ] H} (hQadj : Q.adjoint = Q) (hQcomm : Q * K = K * Q) :
    W.toLinearMap ∘ₗ (W.toLinearMap.adjoint ∘ₗ Q ∘ₗ W.toLinearMap) = Q ∘ₗ W.toLinearMap := by
  let b0 := EuclideanSpace.basisFun (Fin r) ℂ
  have hW_adj : ∀ x : H, W.toLinearMap.adjoint x = ∑ b : Fin r, ⟪wSub b, x⟫_ℂ • b0 b := by
    intro x
    have hsum := (b0.sum_repr (W.toLinearMap.adjoint x)).symm
    rw [hsum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcoeff : (b0.repr (W.toLinearMap.adjoint x)).ofLp b = ⟪wSub b, x⟫_ℂ := by
      rw [OrthonormalBasis.repr_apply_apply, LinearMap.adjoint_inner_right]
      change ⟪W (b0 b), x⟫_ℂ = _
      rw [hw_eq b]
    rw [hcoeff]
  have hPW : ∀ x : H, (W.toLinearMap ∘ₗ W.toLinearMap.adjoint) x =
      ∑ b : Fin r, ⟪wSub b, x⟫_ℂ • wSub b := by
    intro x
    rw [LinearMap.comp_apply, hW_adj x, map_sum]
    refine Finset.sum_congr rfl fun b _ => by
      rw [map_smul]
      change _ • W (b0 b) = _
      rw [hw_eq b]
  have hwSub_orth : Orthonormal ℂ wSub := by
    refine ⟨fun a => ?_, fun a b hab => ?_⟩
    · rw [← hw_eq a, W.norm_map, b0.orthonormal.1 a]
    · change ⟪wSub a, wSub b⟫_ℂ = 0
      rw [← hw_eq a, ← hw_eq b, W.inner_map_map, b0.orthonormal.2 hab]
  have hQ_ker_orth : ∀ y : H, (∀ a : Fin r, ⟪wSub a, y⟫_ℂ = 0) →
      ∀ a : Fin r, ⟪wSub a, Q y⟫_ℂ = 0 := by
    intro y hy a
    have hKy : K y = 0 := hK_ker y hy
    have hKQy : K (Q y) = 0 := by
      have hcomm := LinearMap.congr_fun hQcomm y
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hKy, map_zero] at hcomm
      exact hcomm.symm
    have hmul : (μ a : ℂ) * ⟪wSub a, Q y⟫_ℂ = 0 := by
      calc
        (μ a : ℂ) * ⟪wSub a, Q y⟫_ℂ = ⟪(μ a : ℂ) • wSub a, Q y⟫_ℂ := by
          rw [inner_smul_left, Complex.conj_ofReal]
        _ = ⟪K (wSub a), Q y⟫_ℂ := by rw [hK_eig a]
        _ = ⟪wSub a, K (Q y)⟫_ℂ := hKsym (wSub a) (Q y)
        _ = 0 := by rw [hKQy, inner_zero_right]
    exact (mul_eq_zero.mp hmul).resolve_left (Complex.ofReal_ne_zero.mpr (hμ_pos a).ne')
  refine b0.toBasis.ext fun a => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply]
  change W (W.toLinearMap.adjoint (Q (W (b0 a)))) = Q (W (b0 a))
  rw [hw_eq a]
  change (W.toLinearMap ∘ₗ W.toLinearMap.adjoint) (Q (wSub a)) = Q (wSub a)
  let p : H := (W.toLinearMap ∘ₗ W.toLinearMap.adjoint) (Q (wSub a))
  let z : H := Q (wSub a) - p
  have hz_orth : ∀ b : Fin r, ⟪wSub b, z⟫_ℂ = 0 := by
    intro b
    dsimp [z, p]
    rw [inner_sub_right]
    change ⟪wSub b, Q (wSub a)⟫_ℂ -
      ⟪wSub b, (W.toLinearMap ∘ₗ W.toLinearMap.adjoint) (Q (wSub a))⟫_ℂ = 0
    rw [hPW (Q (wSub a)), inner_sum]
    simp_rw [inner_smul_right, inner_orthonormal_eq_ite hwSub_orth]
    simp
  have hz_self : ⟪z, z⟫_ℂ = 0 := by
    have h1 : ⟪z, Q (wSub a)⟫_ℂ = 0 := by
      have hQsym : Q.IsSymmetric := fun u v => by
        rw [← LinearMap.adjoint_inner_right, hQadj]
      rw [← hQsym z (wSub a)]
      have h0 : ⟪wSub a, Q z⟫_ℂ = 0 := hQ_ker_orth z hz_orth a
      rw [← inner_conj_symm (Q z) (wSub a), h0, map_zero]
    have h2 : ⟪z, p⟫_ℂ = 0 := by
      dsimp [p]
      change ⟪z, (W.toLinearMap ∘ₗ W.toLinearMap.adjoint) (Q (wSub a))⟫_ℂ = 0
      rw [hPW (Q (wSub a)), inner_sum]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [inner_smul_right, ← inner_conj_symm z (wSub b), hz_orth b, map_zero, mul_zero]
    calc
      ⟪z, z⟫_ℂ = ⟪z, Q (wSub a) - p⟫_ℂ := rfl
      _ = ⟪z, Q (wSub a)⟫_ℂ - ⟪z, p⟫_ℂ := inner_sub_right z (Q (wSub a)) p
      _ = 0 - 0 := by rw [h1, h2]
      _ = 0 := sub_zero 0
  have hz0 : z = 0 := inner_self_eq_zero.mp hz_self
  exact (sub_eq_zero.mp hz0).symm

private noncomputable def pvmSubspaceRestrict {r : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (K : H →ₗ[ℂ] H) (hKsym : K.IsSymmetric)
    (W : EuclideanSpace ℂ (Fin r) →ₗᵢ[ℂ] H)
    (wSub : Fin r → H) (hw_eq : ∀ a : Fin r, W (EuclideanSpace.basisFun (Fin r) ℂ a) = wSub a)
    (μ : Fin r → ℝ) (hμ_pos : ∀ a : Fin r, 0 < μ a)
    (hK_eig : ∀ a : Fin r, K (wSub a) = (μ a : ℂ) • wSub a)
    (hK_ker : ∀ z : H, (∀ a : Fin r, ⟪wSub a, z⟫_ℂ = 0) → K z = 0)
    {U : Type*} [Fintype U] (P : PVM H U) (hPcomm : ∀ u : U, P.E u * K = K * P.E u) :
    PVM (EuclideanSpace ℂ (Fin r)) U where
  E u := W.toLinearMap.adjoint ∘ₗ P.E u ∘ₗ W.toLinearMap
  isStarProjection u := by
    have hinv := subspace_conj_of_commute K hKsym W wSub hw_eq μ hμ_pos hK_eig hK_ker
      (P.isSelfAdjoint u) (hPcomm u)
    rw [isStarProjection_iff]
    refine ⟨?_, ?_⟩
    · change (W.toLinearMap.adjoint ∘ₗ P.E u ∘ₗ W.toLinearMap) ∘ₗ
          (W.toLinearMap.adjoint ∘ₗ P.E u ∘ₗ W.toLinearMap) =
          W.toLinearMap.adjoint ∘ₗ P.E u ∘ₗ W.toLinearMap
      calc
        (W.toLinearMap.adjoint ∘ₗ P.E u ∘ₗ W.toLinearMap) ∘ₗ
            (W.toLinearMap.adjoint ∘ₗ P.E u ∘ₗ W.toLinearMap) =
            W.toLinearMap.adjoint ∘ₗ P.E u ∘ₗ
              (W.toLinearMap ∘ₗ (W.toLinearMap.adjoint ∘ₗ P.E u ∘ₗ W.toLinearMap)) := by
          simp only [LinearMap.comp_assoc]
        _ = W.toLinearMap.adjoint ∘ₗ P.E u ∘ₗ (P.E u ∘ₗ W.toLinearMap) := by rw [hinv]
        _ = W.toLinearMap.adjoint ∘ₗ (P.E u * P.E u) ∘ₗ W.toLinearMap := by
          change W.toLinearMap.adjoint ∘ₗ P.E u ∘ₗ P.E u ∘ₗ W.toLinearMap =
            W.toLinearMap.adjoint ∘ₗ (P.E u ∘ₗ P.E u) ∘ₗ W.toLinearMap
          simp only [LinearMap.comp_assoc]
        _ = W.toLinearMap.adjoint ∘ₗ P.E u ∘ₗ W.toLinearMap := by rw [P.mul_self u]
    · change (W.toLinearMap.adjoint ∘ₗ P.E u ∘ₗ W.toLinearMap).adjoint = _
      simp only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint, LinearMap.comp_assoc]
      have hPa : (P.E u).adjoint = P.E u := P.isSelfAdjoint u
      rw [hPa]
  mul_eq_zero u v huv := by
    have hinv := subspace_conj_of_commute K hKsym W wSub hw_eq μ hμ_pos hK_eig hK_ker
      (P.isSelfAdjoint v) (hPcomm v)
    change (W.toLinearMap.adjoint ∘ₗ P.E u ∘ₗ W.toLinearMap) ∘ₗ
      (W.toLinearMap.adjoint ∘ₗ P.E v ∘ₗ W.toLinearMap) = 0
    calc
      (W.toLinearMap.adjoint ∘ₗ P.E u ∘ₗ W.toLinearMap) ∘ₗ
          (W.toLinearMap.adjoint ∘ₗ P.E v ∘ₗ W.toLinearMap) =
          W.toLinearMap.adjoint ∘ₗ P.E u ∘ₗ
            (W.toLinearMap ∘ₗ (W.toLinearMap.adjoint ∘ₗ P.E v ∘ₗ W.toLinearMap)) := by
        simp only [LinearMap.comp_assoc]
      _ = W.toLinearMap.adjoint ∘ₗ (P.E u * P.E v) ∘ₗ W.toLinearMap := by
        rw [hinv]
        change W.toLinearMap.adjoint ∘ₗ P.E u ∘ₗ P.E v ∘ₗ W.toLinearMap =
          W.toLinearMap.adjoint ∘ₗ (P.E u ∘ₗ P.E v) ∘ₗ W.toLinearMap
        simp only [LinearMap.comp_assoc]
      _ = 0 := by rw [P.mul_eq_zero huv, LinearMap.zero_comp, LinearMap.comp_zero]
  sum_eq_one := by
    ext x
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, one_apply_eq_self]
    rw [← map_sum, ← LinearMap.sum_apply, P.sum_eq_one, one_apply_eq_self]
    have hx := LinearMap.congr_fun (isometry_adjoint_comp_self W) x
    change (W.toLinearMap.adjoint (W x)) = x at hx
    exact congrArg (fun z : EuclideanSpace ℂ (Fin r) => z.ofLp _) hx

private lemma commute_list_prod {M : Type*} [Monoid M] {a : M} :
    ∀ {l : List M}, (∀ b ∈ l, Commute a b) → Commute a l.prod
  | [], _ => Commute.one_right a
  | b :: _, h => (h b List.mem_cons_self).mul_right
      (commute_list_prod fun c hc => h c (List.mem_cons_of_mem b hc))

private lemma list_prod_adjoint_of_commute {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] :
    ∀ (l : List (W →ₗ[ℂ] W)),
      (∀ a ∈ l, a.adjoint = a) →
      (∀ a ∈ l, ∀ b ∈ l, Commute a b) →
      l.prod.adjoint = l.prod
  | [], _, _ => by simp
  | a :: l, hadj, hcomm => by
    rw [List.prod_cons]
    have hl : l.prod.adjoint = l.prod := list_prod_adjoint_of_commute l
      (fun b hb => hadj b (List.mem_cons_of_mem a hb))
      (fun b hb c hc => hcomm b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc))
    change (a ∘ₗ l.prod).adjoint = a * l.prod
    rw [LinearMap.adjoint_comp]
    change l.prod.adjoint * a.adjoint = a * l.prod
    rw [hl, hadj a List.mem_cons_self]
    exact (commute_list_prod fun c hc =>
      hcomm a List.mem_cons_self c (List.mem_cons_of_mem a hc)).eq.symm

private lemma list_prod_mul_self_of_commute {M : Type*} [Monoid M] :
    ∀ (l : List M),
      (∀ a ∈ l, a * a = a) →
      (∀ a ∈ l, ∀ b ∈ l, Commute a b) →
      l.prod * l.prod = l.prod
  | [], _, _ => one_mul 1
  | a :: l, hidem, hcomm => by
    rw [List.prod_cons]
    have hcomm_a : Commute a l.prod :=
      commute_list_prod fun c hc => hcomm a List.mem_cons_self c (List.mem_cons_of_mem a hc)
    have hl : l.prod * l.prod = l.prod := list_prod_mul_self_of_commute l
      (fun b hb => hidem b (List.mem_cons_of_mem a hb))
      (fun b hb c hc => hcomm b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc))
    calc
      a * l.prod * (a * l.prod) = a * (l.prod * a) * l.prod := by simp only [mul_assoc]
      _ = (a * a) * (l.prod * l.prod) := by rw [← hcomm_a.eq]; simp only [mul_assoc]
      _ = a * l.prod := by rw [hidem a List.mem_cons_self, hl]

private lemma list_ofFn_prod_mul_list_ofFn_prod_of_commute {M : Type*} [MonoidWithZero M]
    {r : ℕ} (f g : Fin r → M)
    (hcomm : ∀ i j : Fin r, Commute (f i) (g j))
    (hcomm_gg : ∀ i j : Fin r, Commute (g i) (g j))
    {k : Fin r} (hk : f k * g k = 0) :
    (List.ofFn f).prod * (List.ofFn g).prod = 0 := by
  induction r with
  | zero => exact Fin.elim0 k
  | succ r ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    have hcomm_fl_g0 : Commute (List.ofFn (fun i : Fin r => f i.succ)).prod (g 0) :=
      (commute_list_prod (a := g 0) fun b hb => by
        rcases List.mem_ofFn.mp hb with ⟨i, rfl⟩
        exact (hcomm i.succ 0).symm).symm
    have hrew : (f 0 * (List.ofFn (fun i : Fin r => f i.succ)).prod) *
        (g 0 * (List.ofFn (fun i : Fin r => g i.succ)).prod) =
        (f 0 * g 0) * ((List.ofFn (fun i : Fin r => f i.succ)).prod *
          (List.ofFn (fun i : Fin r => g i.succ)).prod) := by
      calc
        (f 0 * (List.ofFn (fun i : Fin r => f i.succ)).prod) *
            (g 0 * (List.ofFn (fun i : Fin r => g i.succ)).prod) =
            f 0 * ((List.ofFn (fun i : Fin r => f i.succ)).prod *
              (g 0 * (List.ofFn (fun i : Fin r => g i.succ)).prod)) := mul_assoc _ _ _
        _ = f 0 * (((List.ofFn (fun i : Fin r => f i.succ)).prod * g 0) *
              (List.ofFn (fun i : Fin r => g i.succ)).prod) := by
          rw [← mul_assoc (List.ofFn (fun i : Fin r => f i.succ)).prod]
        _ = f 0 * ((g 0 * (List.ofFn (fun i : Fin r => f i.succ)).prod) *
              (List.ofFn (fun i : Fin r => g i.succ)).prod) := by rw [hcomm_fl_g0.eq]
        _ = f 0 * (g 0 * ((List.ofFn (fun i : Fin r => f i.succ)).prod *
              (List.ofFn (fun i : Fin r => g i.succ)).prod)) := by rw [mul_assoc (g 0)]
        _ = (f 0 * g 0) * ((List.ofFn (fun i : Fin r => f i.succ)).prod *
              (List.ofFn (fun i : Fin r => g i.succ)).prod) := (mul_assoc _ _ _).symm
    rw [hrew]
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
    · rw [hk, zero_mul]
    · rw [ih (fun i => f i.succ) (fun i => g i.succ)
        (fun i j => hcomm i.succ j.succ) (fun i j => hcomm_gg i.succ j.succ) hk, mul_zero]

private noncomputable def pvmProdOfCommute {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] {U : Type*} [Fintype U] [DecidableEq U]
    {r : ℕ} (P : Fin r → PVM W U)
    (hcomm : ∀ (i j : Fin r) (u v : U), Commute ((P i).E u) ((P j).E v)) :
    PVM W (Fin r → U) where
  E z := (List.ofFn (fun i : Fin r => (P i).E (z i))).prod
  isStarProjection z := by
    rw [isStarProjection_iff]
    refine ⟨?_, ?_⟩
    · refine list_prod_mul_self_of_commute _ (fun a ha => ?_) (fun a ha b hb => ?_)
      · rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
        exact (P i).mul_self (z i)
      · rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
        rcases List.mem_ofFn.mp hb with ⟨j, rfl⟩
        exact hcomm i j (z i) (z j)
    · refine list_prod_adjoint_of_commute _ (fun a ha => ?_) (fun a ha b hb => ?_)
      · rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
        exact (P i).isSelfAdjoint (z i)
      · rcases List.mem_ofFn.mp ha with ⟨i, rfl⟩
        rcases List.mem_ofFn.mp hb with ⟨j, rfl⟩
        exact hcomm i j (z i) (z j)
  mul_eq_zero z₁ z₂ hz := by
    have hex : ∃ k : Fin r, z₁ k ≠ z₂ k := by
      by_contra hall
      push Not at hall
      exact hz (funext hall)
    rcases hex with ⟨k, hk⟩
    exact list_ofFn_prod_mul_list_ofFn_prod_of_commute (fun i => (P i).E (z₁ i))
      (fun j => (P j).E (z₂ j)) (fun i j => hcomm i j (z₁ i) (z₂ j))
      (fun i j => hcomm i j (z₂ i) (z₂ j)) ((P k).mul_eq_zero hk)
  sum_eq_one := by
    induction r with
    | zero => simp
    | succ r ih =>
      let e : U × (Fin r → U) ≃ (Fin (r + 1) → U) := Fin.consEquiv (fun _ => U)
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have heq : (∑ y : U, ∑ z : Fin r → U,
          (List.ofFn (fun i : Fin (r + 1) => (P i).E (e (y, z) i))).prod) =
          ∑ y : U, ∑ z : Fin r → U,
            (P 0).E y * (List.ofFn (fun i : Fin r => (P i.succ).E (z i))).prod := by
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
        rw [List.ofFn_succ, List.prod_cons]
        rfl
      rw [heq]
      simp_rw [← Finset.mul_sum, ih (fun i => P i.succ) (fun i j => hcomm i.succ j.succ), mul_one,
        (P 0).sum_eq_one]

/-- **Repaired Theorem 2** (arbitrary-state characterization): an instance $\mathbf{X}$ admits a
perfect arbitrary-state bipartite quantum strategy over a finite-dimensional complex Hilbert space
$H$ if and only if there exists $1 \le r \le \dim_{\mathbb{C}}(H)$ such that
$\mathbf{X} \to \mathbf{Y}^{\mathbb{C}^r}$. -/
theorem thm_quantum_csp_is_csp_repaired
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {σ : RelSignature} (X Y : RelStructure σ) [Fintype Y.Carrier] [DecidableEq Y.Carrier] :
    X ∈ bipartiteQuantumCSP H Y ↔
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ Module.finrank ℂ H ∧
        Homomorphic X (quantumStructure (EuclideanSpace ℂ (Fin r)) Y) := by
  classical
  refine ⟨?_, fun ⟨r, hr1, hrd, hhom⟩ => bipartiteQuantumCSP_of_homomorphic_dim_le H hr1 hrd hhom⟩
  rw [mem_bipartiteQuantumCSP_iff]
  rintro ⟨S, hS⟩
  let d := Module.finrank ℂ H
  let b : OrthonormalBasis (Fin d) ℂ H := (stdOrthonormalBasis ℂ H).reindex (finCongr rfl)
  let T : H →ₗ[ℂ] H := schmidtOp b S.psi
  let N : H →ₗ[ℂ] H := T.adjoint * T
  let M : H →ₗ[ℂ] H := T * T.adjoint
  have hN_pos : N.IsPositive := LinearMap.isPositive_adjoint_comp_self T
  have hN_sym : N.IsSymmetric := hN_pos.isSymmetric
  have hM_pos : M.IsPositive := LinearMap.isPositive_self_comp_adjoint T
  have hM_sym : M.IsSymmetric := hM_pos.isSymmetric
  let v : OrthonormalBasis (Fin d) ℂ H := hN_sym.eigenvectorBasis rfl
  let ev : Fin d → ℝ := hN_sym.eigenvalues rfl
  have hev_nonneg : ∀ k : Fin d, 0 ≤ ev k := hN_pos.nonneg_eigenvalues rfl
  have hNv : ∀ k : Fin d, N (v k) = (ev k : ℂ) • v k := hN_sym.apply_eigenvectorBasis rfl
  have htrN : LinearMap.trace ℂ H N = 1 := by
    rw [trace_schmidtOp_adjoint_mul_self b S.psi, S.norm_psi, Complex.ofReal_one, one_pow]
  let I_pos : Finset (Fin d) := Finset.univ.filter fun k => 0 < ev k
  have hI_pos_ne : I_pos.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hev_zero : ∀ k : Fin d, ev k = 0 := fun k => by
      have hk_not : k ∉ I_pos := hemp ▸ Finset.notMem_empty k
      have hle : ev k ≤ 0 := not_lt.mp (by simpa [I_pos] using hk_not)
      exact le_antisymm hle (hev_nonneg k)
    have htr0 : LinearMap.trace ℂ H N = 0 := by
      rw [LinearMap.trace_eq_sum_inner N v]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hNv k, hev_zero k, Complex.ofReal_zero, zero_smul, inner_zero_right]
    exact one_ne_zero (htrN.symm.trans htr0)
  let r : ℕ := I_pos.card
  have hr1 : 1 ≤ r := Finset.card_pos.mpr hI_pos_ne
  have hrd : r ≤ d := by
    simpa [r, Fintype.card_fin] using Finset.card_le_univ I_pos
  let ι_idx : Fin r ≃ I_pos :=
    (finCongr (Fintype.card_coe I_pos).symm).trans (Fintype.equivFin I_pos).symm
  let lam (a : Fin r) : ℝ := ev (ι_idx a).1
  have hlam_pos : ∀ a : Fin r, 0 < lam a := fun a => (Finset.mem_filter.mp (ι_idx a).2).2
  let vSub (a : Fin r) : H := v (ι_idx a).1
  let uSub (a : Fin r) : H := ((1 : ℂ) / (Real.sqrt (lam a) : ℂ)) • T (vSub a)
  have hvSub_orth : Orthonormal ℂ vSub :=
    ⟨fun a => v.orthonormal.1 _, fun a b hab => v.orthonormal.2
      (Subtype.coe_ne_coe.mpr (ι_idx.injective.ne hab))⟩
  have hTT_inner : ∀ a b : Fin r,
      ⟪T (vSub a), T (vSub b)⟫_ℂ = (lam b : ℂ) * if a = b then 1 else 0 := by
    intro a b
    rw [← LinearMap.adjoint_inner_right T (vSub a) (T (vSub b))]
    change ⟪vSub a, N (vSub b)⟫_ℂ = _
    rw [hNv (ι_idx b).1, inner_smul_right, inner_orthonormal_eq_ite hvSub_orth a b]
  have huSub_orth : Orthonormal ℂ uSub := by
    refine ⟨fun a => ?_, fun a b hab => ?_⟩
    · have h1 : ⟪uSub a, uSub a⟫_ℂ = 1 := by
        dsimp [uSub]
        rw [inner_smul_left, inner_smul_right, hTT_inner a a,
          ite_eq_left_iff.mpr (fun h => (h rfl).elim), mul_one]
        have hsr : ((Real.sqrt (lam a) : ℂ) * (Real.sqrt (lam a) : ℂ)) = (lam a : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (hlam_pos a).le
        have hne : (lam a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hlam_pos a).ne'
        rw [map_div₀, map_one, Complex.conj_ofReal, ← mul_assoc, one_div_mul_one_div, hsr,
          one_div_mul_cancel hne]
      rw [inner_self_eq_norm_sq_to_K] at h1
      have hsq : ‖uSub a‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using h1)
      nlinarith [norm_nonneg (uSub a)]
    · dsimp [uSub]
      rw [inner_smul_left, inner_smul_right, hTT_inner a b,
        ite_eq_right_iff.mpr (fun h => (hab h).elim), mul_zero, mul_zero, mul_zero]
  let V_iso : EuclideanSpace ℂ (Fin r) →ₗᵢ[ℂ] H := isometryOfOrthonormal vSub hvSub_orth
  let U_iso : EuclideanSpace ℂ (Fin r) →ₗᵢ[ℂ] H := isometryOfOrthonormal uSub huSub_orth
  have hV_eq : ∀ a : Fin r, V_iso (EuclideanSpace.basisFun (Fin r) ℂ a) = vSub a :=
    isometryOfOrthonormal_apply_basis vSub hvSub_orth
  have hU_eq : ∀ a : Fin r, U_iso (EuclideanSpace.basisFun (Fin r) ℂ a) = uSub a :=
    isometryOfOrthonormal_apply_basis uSub huSub_orth
  have hTv_sub : ∀ a : Fin r, T (vSub a) = (Real.sqrt (lam a) : ℂ) • uSub a := fun a => by
    have hne : (Real.sqrt (lam a) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hlam_pos a)).ne'
    change T (vSub a) = (Real.sqrt (lam a) : ℂ) • (((1 : ℂ) / (Real.sqrt (lam a) : ℂ)) • T (vSub a))
    rw [smul_smul, mul_one_div_cancel hne, one_smul]
  have hTv_not_mem : ∀ k : Fin d, k ∉ I_pos → T (v k) = 0 := fun k hk => by
    have hev0 : ev k = 0 := le_antisymm (not_lt.mp (by simpa [I_pos] using hk)) (hev_nonneg k)
    have hself : ⟪T (v k), T (v k)⟫_ℂ = 0 := by
      rw [← LinearMap.adjoint_inner_right T (v k) (T (v k))]
      change ⟪v k, N (v k)⟫_ℂ = 0
      rw [hNv k, hev0, Complex.ofReal_zero, zero_smul, inner_zero_right]
    exact inner_self_eq_zero.mp hself
  have hTadj_u : ∀ a : Fin r, T.adjoint (uSub a) = (Real.sqrt (lam a) : ℂ) • vSub a := fun a => by
    refine v.repr.injective ?_
    ext k
    simp only [OrthonormalBasis.repr_apply_apply, LinearMap.adjoint_inner_right, inner_smul_right]
    by_cases hk : k ∈ I_pos
    · let bIdx : Fin r := ι_idx.symm ⟨k, hk⟩
      have hvk : v k = vSub bIdx := by
        dsimp [vSub, bIdx]
        rw [ι_idx.apply_symm_apply]
      rw [hvk, hTv_sub bIdx, inner_smul_left, Complex.conj_ofReal,
        inner_orthonormal_eq_ite huSub_orth bIdx a, inner_orthonormal_eq_ite hvSub_orth bIdx a]
      split_ifs with hba
      · subst hba; rfl
      · simp
    · rw [hTv_not_mem k hk, inner_zero_left]
      have hne : k ≠ (ι_idx a).1 := fun h => hk (h ▸ (ι_idx a).2)
      rw [inner_orthonormal_eq_ite v.orthonormal k (ι_idx a).1,
        ite_eq_right_iff.mpr (fun h => (hne h).elim), mul_zero]
  have hN_ker : ∀ z : H, (∀ a : Fin r, ⟪vSub a, z⟫_ℂ = 0) → N z = 0 := fun z hz => by
    have hdecomp := (v.sum_repr z).symm
    have hNz : N z = ∑ k : Fin d, (v.repr z k) • N (v k) := by
      conv_lhs => rw [hdecomp, map_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [map_smul]
    rw [hNz]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ∈ I_pos
    · have hcoeff : v.repr z k = 0 := by
        rw [OrthonormalBasis.repr_apply_apply]
        have heq := hz (ι_idx.symm ⟨k, hk⟩)
        dsimp [vSub] at heq
        rwa [ι_idx.apply_symm_apply] at heq
      rw [hcoeff, zero_smul]
    · change v.repr z k • (T.adjoint (T (v k))) = 0
      rw [hTv_not_mem k hk, map_zero, smul_zero]
  have hM_eig : ∀ a : Fin r, M (uSub a) = (lam a : ℂ) • uSub a := fun a => by
    change T (T.adjoint (uSub a)) = (lam a : ℂ) • uSub a
    rw [hTadj_u a, map_smul, hTv_sub a, smul_smul]
    congr 1
    exact_mod_cast Real.mul_self_sqrt (hlam_pos a).le
  have hM_ker : ∀ z : H, (∀ a : Fin r, ⟪uSub a, z⟫_ℂ = 0) → M z = 0 := fun z hz => by
    have hTadj_z : T.adjoint z = 0 := by
      refine v.repr.injective ?_
      ext k
      simp only [OrthonormalBasis.repr_apply_apply, map_zero, LinearMap.adjoint_inner_right,
        WithLp.ofLp_zero, Pi.zero_apply]
      by_cases hk : k ∈ I_pos
      · let a : Fin r := ι_idx.symm ⟨k, hk⟩
        have hvk : v k = vSub a := by dsimp [vSub, a]; rw [ι_idx.apply_symm_apply]
        rw [hvk, hTv_sub a, inner_smul_left, hz a, mul_zero]
      · rw [hTv_not_mem k hk, inner_zero_left]
    change T (T.adjoint z) = 0
    rw [hTadj_z, map_zero]
  have hA_supp_zero : ∀ (R : σ.Symbol) (t : Fin (σ.arity R) → X.Carrier), t ∈ X.rel R →
      ∀ y : Fin (σ.arity R) → Y.Carrier, y ∉ Y.rel R → (S.A R t).E y * T = 0 := by
    intro R t ht y hy
    have hwin : ⟪S.psi, TensorProduct.map ((S.A R t).E y) (1 : H →ₗ[ℂ] H) S.psi⟫_ℂ = 0 :=
      ((BipartiteQuantumStrategy.isWinning_iff S).mp hS R t ht).1 y hy
    have h0 := (inner_tensorProduct_map_eq_zero_iff_schmidtOp b S.psi
      ((S.A R t).isStarProjection y)
      ((isStarProjection_iff (1 : H →ₗ[ℂ] H)).mpr ⟨mul_one _, star_one _⟩)).mp hwin
    rwa [transposeOp_one, mul_one] at h0
  have hA_marg_T : ∀ (R : σ.Symbol) (t : Fin (σ.arity R) → X.Carrier), t ∈ X.rel R →
      ∀ (i : Fin (σ.arity R)) (y : Y.Carrier),
        (∑ z : Fin (σ.arity R) → Y.Carrier with z i = y, (S.A R t).E z) * T =
          T * transposeOp b ((S.B (t i)).E y) := by
    intro R t ht i y
    let P_y : H →ₗ[ℂ] H := ∑ z : Fin (σ.arity R) → Y.Carrier with z i = y, (S.A R t).E z
    let Q_y : H →ₗ[ℂ] H := transposeOp b ((S.B (t i)).E y)
    have hP_comp_T_Q : (1 - P_y) * T * Q_y = 0 := by
      have h1 : 1 - P_y = ∑ z : Fin (σ.arity R) → Y.Carrier with z i ≠ y, (S.A R t).E z := by
        rw [← (S.A R t).sum_eq_one,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun z : Fin (σ.arity R) → Y.Carrier => z i = y)]
        dsimp [P_y]
        rw [add_sub_cancel_left]
      rw [h1, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_eq_zero fun z hz => ?_
      have hzy : z i ≠ y := (Finset.mem_filter.mp hz).2
      have hwin := ((BipartiteQuantumStrategy.isWinning_iff S).mp hS R t ht).2 i y z hzy
      exact (inner_tensorProduct_map_eq_zero_iff_schmidtOp b S.psi
        ((S.A R t).isStarProjection z) ((S.B (t i)).isStarProjection y)).mp hwin
    have hP_T_Q_comp : P_y * T * (1 - Q_y) = 0 := by
      have h1 : 1 - Q_y =
          ∑ y' : Y.Carrier with y' ≠ y, transposeOp b ((S.B (t i)).E y') := by
        have hsumQ : ∑ y' : Y.Carrier, transposeOp b ((S.B (t i)).E y') = 1 := by
          rw [← transposeOp_sum, (S.B (t i)).sum_eq_one, transposeOp_one]
        rw [← hsumQ,
          ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y' : Y.Carrier => y' = y)]
        have hsingle : (∑ y' ∈ Finset.univ.filter (fun y' : Y.Carrier => y' = y),
            transposeOp b ((S.B (t i)).E y')) = Q_y := by
          rw [Finset.sum_eq_single y]
          · intro y' hy' hne; exact (hne (Finset.mem_filter.mp hy').2).elim
          · intro hy; exact (hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, rfl⟩)).elim
        rw [hsingle, add_sub_cancel_left]
      rw [h1, Finset.mul_sum]
      refine Finset.sum_eq_zero fun y' hy' => ?_
      have hy'_ne : y' ≠ y := (Finset.mem_filter.mp hy').2
      dsimp [P_y]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_eq_zero fun z hz => ?_
      have hzi : z i = y := (Finset.mem_filter.mp hz).2
      have hzy' : z i ≠ y' := fun h => hy'_ne (h.symm.trans hzi)
      have hwin := ((BipartiteQuantumStrategy.isWinning_iff S).mp hS R t ht).2 i y' z hzy'
      exact (inner_tensorProduct_map_eq_zero_iff_schmidtOp b S.psi
        ((S.A R t).isStarProjection z) ((S.B (t i)).isStarProjection y')).mp hwin
    have hPTQ₁ : P_y * T * Q_y = T * Q_y := by
      have hsub := hP_comp_T_Q
      rw [sub_mul, one_mul, sub_mul, sub_eq_zero] at hsub
      exact hsub.symm
    have hPTQ₂ : P_y * T * Q_y = P_y * T := by
      have hsub := hP_T_Q_comp
      rw [mul_sub, mul_one, sub_eq_zero] at hsub
      exact hsub.symm
    exact hPTQ₂.symm.trans hPTQ₁
  have hQ_comm_N : ∀ (R : σ.Symbol) (t : Fin (σ.arity R) → X.Carrier), t ∈ X.rel R →
      ∀ (i : Fin (σ.arity R)) (y : Y.Carrier),
        transposeOp b ((S.B (t i)).E y) * N = N * transposeOp b ((S.B (t i)).E y) := by
    intro R t ht i y
    let P_y := ∑ z : Fin (σ.arity R) → Y.Carrier with z i = y, (S.A R t).E z
    let Q_y := transposeOp b ((S.B (t i)).E y)
    have hPT_TQ : P_y * T = T * Q_y := hA_marg_T R t ht i y
    have hPadj : P_y.adjoint = P_y := by
      change (∑ z : Fin (σ.arity R) → Y.Carrier with z i = y, (S.A R t).E z).adjoint = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun z _ => (S.A R t).isSelfAdjoint z
    have hQadj : Q_y.adjoint = Q_y :=
      (isStarProjection_transposeOp b ((S.B (t i)).isStarProjection y)).isSelfAdjoint
    have hTadj_P : T.adjoint * P_y = Q_y * T.adjoint := by
      have hadj := congrArg LinearMap.adjoint hPT_TQ
      change (P_y ∘ₗ T).adjoint = (T ∘ₗ Q_y).adjoint at hadj
      rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp, hPadj, hQadj] at hadj
      exact hadj
    change Q_y * (T.adjoint * T) = (T.adjoint * T) * Q_y
    calc
      Q_y * (T.adjoint * T) = (Q_y * T.adjoint) * T := (mul_assoc _ _ _).symm
      _ = (T.adjoint * P_y) * T := by rw [← hTadj_P]
      _ = T.adjoint * (P_y * T) := mul_assoc _ _ _
      _ = T.adjoint * (T * Q_y) := by rw [hPT_TQ]
      _ = (T.adjoint * T) * Q_y := (mul_assoc _ _ _).symm
  have hP_comm_M : ∀ (R : σ.Symbol) (t : Fin (σ.arity R) → X.Carrier), t ∈ X.rel R →
      ∀ (i : Fin (σ.arity R)) (y : Y.Carrier),
        (∑ z : Fin (σ.arity R) → Y.Carrier with z i = y, (S.A R t).E z) * M =
          M * (∑ z : Fin (σ.arity R) → Y.Carrier with z i = y, (S.A R t).E z) := by
    intro R t ht i y
    let P_y := ∑ z : Fin (σ.arity R) → Y.Carrier with z i = y, (S.A R t).E z
    let Q_y := transposeOp b ((S.B (t i)).E y)
    have hPT_TQ : P_y * T = T * Q_y := hA_marg_T R t ht i y
    have hPadj : P_y.adjoint = P_y := by
      change (∑ z : Fin (σ.arity R) → Y.Carrier with z i = y, (S.A R t).E z).adjoint = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun z _ => (S.A R t).isSelfAdjoint z
    have hQadj : Q_y.adjoint = Q_y :=
      (isStarProjection_transposeOp b ((S.B (t i)).isStarProjection y)).isSelfAdjoint
    have hTadj_P : T.adjoint * P_y = Q_y * T.adjoint := by
      have hadj := congrArg LinearMap.adjoint hPT_TQ
      change (P_y ∘ₗ T).adjoint = (T ∘ₗ Q_y).adjoint at hadj
      rw [LinearMap.adjoint_comp, LinearMap.adjoint_comp, hPadj, hQadj] at hadj
      exact hadj
    change P_y * (T * T.adjoint) = (T * T.adjoint) * P_y
    calc
      P_y * (T * T.adjoint) = (P_y * T) * T.adjoint := (mul_assoc _ _ _).symm
      _ = (T * Q_y) * T.adjoint := by rw [hPT_TQ]
      _ = T * (Q_y * T.adjoint) := mul_assoc _ _ _
      _ = T * (T.adjoint * P_y) := by rw [← hTadj_P]
      _ = (T * T.adjoint) * P_y := (mul_assoc _ _ _).symm
  have hPU_eq_QV : ∀ (R : σ.Symbol) (t : Fin (σ.arity R) → X.Carrier), t ∈ X.rel R →
      ∀ (i : Fin (σ.arity R)) (y : Y.Carrier),
        U_iso.toLinearMap.adjoint ∘ₗ
            (∑ z : Fin (σ.arity R) → Y.Carrier with z i = y, (S.A R t).E z) ∘ₗ
            U_iso.toLinearMap =
          V_iso.toLinearMap.adjoint ∘ₗ transposeOp b ((S.B (t i)).E y) ∘ₗ V_iso.toLinearMap := by
    intro R t ht i y
    let P_y := ∑ z : Fin (σ.arity R) → Y.Carrier with z i = y, (S.A R t).E z
    let Q_y := transposeOp b ((S.B (t i)).E y)
    have hPT_TQ : P_y * T = T * Q_y := hA_marg_T R t ht i y
    have hPadj : P_y.adjoint = P_y := by
      change (∑ z : Fin (σ.arity R) → Y.Carrier with z i = y, (S.A R t).E z).adjoint = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun z _ => (S.A R t).isSelfAdjoint z
    have hQadj : Q_y.adjoint = Q_y :=
      (isStarProjection_transposeOp b ((S.B (t i)).isStarProjection y)).isSelfAdjoint
    have hPsym : P_y.IsSymmetric := fun w₁ w₂ => by
      rw [← LinearMap.adjoint_inner_right, hPadj]
    have hQsym : Q_y.IsSymmetric := fun w₁ w₂ => by
      rw [← LinearMap.adjoint_inner_right, hQadj]
    let b0 := EuclideanSpace.basisFun (Fin r) ℂ
    refine b0.toBasis.ext fun bIdx => b0.repr.injective ?_
    ext aIdx
    simp only [OrthonormalBasis.repr_apply_apply, LinearMap.comp_apply,
      LinearMap.adjoint_inner_right]
    change ⟪U_iso (b0 aIdx), P_y (U_iso (b0 bIdx))⟫_ℂ = ⟪V_iso (b0 aIdx), Q_y (V_iso (b0 bIdx))⟫_ℂ
    rw [hU_eq aIdx, hU_eq bIdx, hV_eq aIdx, hV_eq bIdx]
    have hrel₁ : (Real.sqrt (lam bIdx) : ℂ) * ⟪uSub aIdx, P_y (uSub bIdx)⟫_ℂ =
        (Real.sqrt (lam aIdx) : ℂ) * ⟪vSub aIdx, Q_y (vSub bIdx)⟫_ℂ := by
      calc
        (Real.sqrt (lam bIdx) : ℂ) * ⟪uSub aIdx, P_y (uSub bIdx)⟫_ℂ =
            ⟪uSub aIdx, P_y ((Real.sqrt (lam bIdx) : ℂ) • uSub bIdx)⟫_ℂ := by
          conv_rhs => rw [map_smul, inner_smul_right]
        _ = ⟪uSub aIdx, P_y (T (vSub bIdx))⟫_ℂ := by
          congr 2
          exact (hTv_sub bIdx).symm
        _ = ⟪uSub aIdx, T (Q_y (vSub bIdx))⟫_ℂ := by
          have h := LinearMap.congr_fun hPT_TQ (vSub bIdx)
          rw [mul_apply_eq_comp, mul_apply_eq_comp] at h
          rw [h]
        _ = ⟪T.adjoint (uSub aIdx), Q_y (vSub bIdx)⟫_ℂ :=
          (LinearMap.adjoint_inner_left T (Q_y (vSub bIdx)) (uSub aIdx)).symm
        _ = ⟪(Real.sqrt (lam aIdx) : ℂ) • vSub aIdx, Q_y (vSub bIdx)⟫_ℂ := by
          rw [hTadj_u aIdx]
        _ = (Real.sqrt (lam aIdx) : ℂ) * ⟪vSub aIdx, Q_y (vSub bIdx)⟫_ℂ := by
          rw [inner_smul_left, Complex.conj_ofReal]
    have hrel₂ : (Real.sqrt (lam aIdx) : ℂ) * ⟪uSub bIdx, P_y (uSub aIdx)⟫_ℂ =
        (Real.sqrt (lam bIdx) : ℂ) * ⟪vSub bIdx, Q_y (vSub aIdx)⟫_ℂ := by
      calc
        (Real.sqrt (lam aIdx) : ℂ) * ⟪uSub bIdx, P_y (uSub aIdx)⟫_ℂ =
            ⟪uSub bIdx, P_y ((Real.sqrt (lam aIdx) : ℂ) • uSub aIdx)⟫_ℂ := by
          conv_rhs => rw [map_smul, inner_smul_right]
        _ = ⟪uSub bIdx, P_y (T (vSub aIdx))⟫_ℂ := by
          congr 2
          exact (hTv_sub aIdx).symm
        _ = ⟪uSub bIdx, T (Q_y (vSub aIdx))⟫_ℂ := by
          have h := LinearMap.congr_fun hPT_TQ (vSub aIdx)
          rw [mul_apply_eq_comp, mul_apply_eq_comp] at h
          rw [h]
        _ = ⟪T.adjoint (uSub bIdx), Q_y (vSub aIdx)⟫_ℂ :=
          (LinearMap.adjoint_inner_left T (Q_y (vSub aIdx)) (uSub bIdx)).symm
        _ = ⟪(Real.sqrt (lam bIdx) : ℂ) • vSub bIdx, Q_y (vSub aIdx)⟫_ℂ := by
          rw [hTadj_u bIdx]
        _ = (Real.sqrt (lam bIdx) : ℂ) * ⟪vSub bIdx, Q_y (vSub aIdx)⟫_ℂ := by
          rw [inner_smul_left, Complex.conj_ofReal]
    have hrel₂' : (Real.sqrt (lam aIdx) : ℂ) * ⟪uSub aIdx, P_y (uSub bIdx)⟫_ℂ =
        (Real.sqrt (lam bIdx) : ℂ) * ⟪vSub aIdx, Q_y (vSub bIdx)⟫_ℂ := by
      have hconj := congrArg (starRingEnd ℂ) hrel₂
      simp only [map_mul, Complex.conj_ofReal] at hconj
      rw [inner_conj_symm (P_y (uSub aIdx)) (uSub bIdx), hPsym (uSub aIdx) (uSub bIdx),
        inner_conj_symm (Q_y (vSub aIdx)) (vSub bIdx), hQsym (vSub aIdx) (vSub bIdx)] at hconj
      exact hconj
    by_cases heq : lam aIdx = lam bIdx
    · have hsr_eq : (Real.sqrt (lam aIdx) : ℂ) = (Real.sqrt (lam bIdx) : ℂ) := by rw [heq]
      have hne : (Real.sqrt (lam bIdx) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hlam_pos bIdx)).ne'
      rw [← hsr_eq] at hrel₁
      exact mul_left_cancel₀ (by rwa [hsr_eq]) hrel₁
    · have hprod : ((lam bIdx : ℂ) - (lam aIdx : ℂ)) * ⟪uSub aIdx, P_y (uSub bIdx)⟫_ℂ = 0 := by
        have hsa : (Real.sqrt (lam aIdx) : ℂ) * (Real.sqrt (lam aIdx) : ℂ) = (lam aIdx : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (hlam_pos aIdx).le
        have hsb : (Real.sqrt (lam bIdx) : ℂ) * (Real.sqrt (lam bIdx) : ℂ) = (lam bIdx : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (hlam_pos bIdx).le
        calc
          ((lam bIdx : ℂ) - (lam aIdx : ℂ)) * ⟪uSub aIdx, P_y (uSub bIdx)⟫_ℂ =
              (Real.sqrt (lam bIdx) : ℂ) * ((Real.sqrt (lam bIdx) : ℂ) *
                ⟪uSub aIdx, P_y (uSub bIdx)⟫_ℂ) -
              (Real.sqrt (lam aIdx) : ℂ) * ((Real.sqrt (lam aIdx) : ℂ) *
                ⟪uSub aIdx, P_y (uSub bIdx)⟫_ℂ) := by rw [← hsb, ← hsa]; ring
          _ = (Real.sqrt (lam bIdx) : ℂ) * ((Real.sqrt (lam aIdx) : ℂ) *
                ⟪vSub aIdx, Q_y (vSub bIdx)⟫_ℂ) -
              (Real.sqrt (lam aIdx) : ℂ) * ((Real.sqrt (lam bIdx) : ℂ) *
                ⟪vSub aIdx, Q_y (vSub bIdx)⟫_ℂ) := by rw [hrel₁, hrel₂']
          _ = 0 := by ring
      have hne_lam : (lam bIdx : ℂ) - (lam aIdx : ℂ) ≠ 0 :=
        sub_ne_zero.mpr (Complex.ofReal_injective.ne (Ne.symm heq))
      have hPu0 : ⟪uSub aIdx, P_y (uSub bIdx)⟫_ℂ = 0 :=
        (mul_eq_zero.mp hprod).resolve_left hne_lam
      rw [hPu0, mul_zero] at hrel₁
      have hne_sa : (Real.sqrt (lam aIdx) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hlam_pos aIdx)).ne'
      have hQv0 : ⟪vSub aIdx, Q_y (vSub bIdx)⟫_ℂ = 0 :=
        (mul_eq_zero.mp hrel₁.symm).resolve_left hne_sa
      exact hPu0.trans hQv0.symm
  let IsActive (x : X.Carrier) : Prop :=
    ∃ (R : σ.Symbol) (t : Fin (σ.arity R) → X.Carrier), t ∈ X.rel R ∧ ∃ i : Fin (σ.arity R), t i = x
  have hQ_comm_active : ∀ x : X.Carrier, IsActive x →
      ∀ y : Y.Carrier, transposeOp b ((S.B x).E y) * N = N * transposeOp b ((S.B x).E y) := by
    rintro x ⟨R, t, ht, i, rfl⟩ y
    exact hQ_comm_N R t ht i y
  have hH_nt : Nontrivial H :=
    ⟨⟨0, v ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (hr1.trans hrd)⟩, fun h => by
      have h1 := v.orthonormal.1 ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (hr1.trans hrd)⟩
      rw [← h, norm_zero] at h1
      exact zero_ne_one h1⟩⟩
  let restrictB (x : X.Carrier) : PVM (EuclideanSpace ℂ (Fin r)) Y.Carrier :=
    if hx : IsActive x then
      pvmSubspaceRestrict N hN_sym V_iso vSub hV_eq lam hlam_pos
        (fun a => hNv (ι_idx a).1) hN_ker ((S.B x).transpose b)
        (fun u => by rw [PVM.transpose_E]; exact hQ_comm_active x hx u)
    else
      let _ : Nontrivial H := hH_nt
      PVM.single (EuclideanSpace ℂ (Fin r)) (S.B x).exists_ne_zero.choose
  refine ⟨r, hr1, hrd, ⟨⟨restrictB, fun R t ht => ?_⟩⟩⟩
  let P_marg : Fin (σ.arity R) → PVM H Y.Carrier := fun i => (S.A R t).map (fun z => z i)
  have hP_marg_comm_M : ∀ (i : Fin (σ.arity R)) (y : Y.Carrier),
      (P_marg i).E y * M = M * (P_marg i).E y := fun i y => by
    rw [PVM.map_apply]
    exact hP_comm_M R t ht i y
  have hP_marg_comm : ∀ (i j : Fin (σ.arity R)) (y₁ y₂ : Y.Carrier),
      Commute ((P_marg i).E y₁) ((P_marg j).E y₂) := fun i j y₁ y₂ => by
    rw [PVM.map_apply, PVM.map_apply, Commute, SemiconjBy, (S.A R t).sum_filter_mul_sum_filter,
      (S.A R t).sum_filter_mul_sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext z
    simp [and_comm]
  let Q_res : Fin (σ.arity R) → PVM (EuclideanSpace ℂ (Fin r)) Y.Carrier :=
    fun i => restrictB (t i)
  have hQ_res_eq : ∀ (i : Fin (σ.arity R)) (y : Y.Carrier),
      (Q_res i).E y = U_iso.toLinearMap.adjoint ∘ₗ (P_marg i).E y ∘ₗ U_iso.toLinearMap := by
    intro i y
    have hact : IsActive (t i) := ⟨R, t, ht, i, rfl⟩
    dsimp [Q_res, restrictB]
    simp only [hact, ↓reduceDIte]
    dsimp [pvmSubspaceRestrict]
    rw [PVM.transpose_E, PVM.map_apply]
    exact (hPU_eq_QV R t ht i y).symm
  have hQ_res_comm : ∀ (i j : Fin (σ.arity R)) (y₁ y₂ : Y.Carrier),
      Commute ((Q_res i).E y₁) ((Q_res j).E y₂) := by
    intro i j y₁ y₂
    rw [hQ_res_eq i y₁, hQ_res_eq j y₂]
    have hinv := fun k u => subspace_conj_of_commute M hM_sym U_iso uSub hU_eq lam hlam_pos
      hM_eig hM_ker ((P_marg k).isSelfAdjoint u) (hP_marg_comm_M k u)
    have hmul : ∀ k₁ k₂ u₁ u₂,
        (U_iso.toLinearMap.adjoint ∘ₗ (P_marg k₁).E u₁ ∘ₗ U_iso.toLinearMap) *
          (U_iso.toLinearMap.adjoint ∘ₗ (P_marg k₂).E u₂ ∘ₗ U_iso.toLinearMap) =
        U_iso.toLinearMap.adjoint ∘ₗ ((P_marg k₁).E u₁ * (P_marg k₂).E u₂) ∘ₗ
          U_iso.toLinearMap := fun k₁ k₂ u₁ u₂ => by
      change (U_iso.toLinearMap.adjoint ∘ₗ (P_marg k₁).E u₁ ∘ₗ U_iso.toLinearMap) ∘ₗ
          (U_iso.toLinearMap.adjoint ∘ₗ (P_marg k₂).E u₂ ∘ₗ U_iso.toLinearMap) = _
      calc
        (U_iso.toLinearMap.adjoint ∘ₗ (P_marg k₁).E u₁ ∘ₗ U_iso.toLinearMap) ∘ₗ
            (U_iso.toLinearMap.adjoint ∘ₗ (P_marg k₂).E u₂ ∘ₗ U_iso.toLinearMap) =
            U_iso.toLinearMap.adjoint ∘ₗ (P_marg k₁).E u₁ ∘ₗ
              (U_iso.toLinearMap ∘ₗ
                (U_iso.toLinearMap.adjoint ∘ₗ (P_marg k₂).E u₂ ∘ₗ U_iso.toLinearMap)) := by
          simp only [LinearMap.comp_assoc]
        _ = U_iso.toLinearMap.adjoint ∘ₗ ((P_marg k₁).E u₁ * (P_marg k₂).E u₂) ∘ₗ
            U_iso.toLinearMap := by
          rw [hinv k₂ u₂]
          change U_iso.toLinearMap.adjoint ∘ₗ (P_marg k₁).E u₁ ∘ₗ (P_marg k₂).E u₂ ∘ₗ
              U_iso.toLinearMap =
            U_iso.toLinearMap.adjoint ∘ₗ ((P_marg k₁).E u₁ ∘ₗ (P_marg k₂).E u₂) ∘ₗ
              U_iso.toLinearMap
          simp only [LinearMap.comp_assoc]
    rw [Commute, SemiconjBy, hmul, hmul, (hP_marg_comm i j y₁ y₂).eq]
  let F := pvmProdOfCommute Q_res hQ_res_comm
  have hF_eq_U : ∀ z : Fin (σ.arity R) → Y.Carrier,
      F.E z = U_iso.toLinearMap.adjoint ∘ₗ (S.A R t).E z ∘ₗ U_iso.toLinearMap := by
    intro z
    have hprod_A : (List.ofFn (fun i : Fin (σ.arity R) => (P_marg i).E (z i))).prod =
        (S.A R t).E z := by
      have hfn : (fun i : Fin (σ.arity R) => (P_marg i).E (z i)) =
          (fun i => ∑ w : Fin (σ.arity R) → Y.Carrier with w i = z i, (S.A R t).E w) := rfl
      rw [hfn, (S.A R t).list_ofFn_prod_sum_filter (fun i w => w i = z i), Finset.sum_eq_single z]
      · intro w hw hne; exact (hne (funext (Finset.mem_filter.mp hw).2)).elim
      · intro hz; exact (hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, fun _ => rfl⟩)).elim
    rw [← hprod_A]
    change (List.ofFn (fun i : Fin (σ.arity R) => (Q_res i).E (z i))).prod =
      U_iso.toLinearMap.adjoint ∘ₗ
        (List.ofFn (fun i : Fin (σ.arity R) => (P_marg i).E (z i))).prod ∘ₗ
        U_iso.toLinearMap
    have hinv := fun i => subspace_conj_of_commute M hM_sym U_iso uSub hU_eq lam hlam_pos
      hM_eig hM_ker ((P_marg i).isSelfAdjoint (z i)) (hP_marg_comm_M i (z i))
    have hgen : ∀ (k : ℕ) (P' : Fin k → H →ₗ[ℂ] H),
        (∀ i : Fin k, U_iso.toLinearMap ∘ₗ
          (U_iso.toLinearMap.adjoint ∘ₗ P' i ∘ₗ U_iso.toLinearMap) = P' i ∘ₗ U_iso.toLinearMap) →
        (List.ofFn (fun i : Fin k =>
          U_iso.toLinearMap.adjoint ∘ₗ P' i ∘ₗ U_iso.toLinearMap)).prod =
          U_iso.toLinearMap.adjoint ∘ₗ (List.ofFn P').prod ∘ₗ U_iso.toLinearMap ∧
        U_iso.toLinearMap ∘ₗ (List.ofFn (fun i : Fin k =>
          U_iso.toLinearMap.adjoint ∘ₗ P' i ∘ₗ U_iso.toLinearMap)).prod =
          (List.ofFn P').prod ∘ₗ U_iso.toLinearMap := by
      intro k
      induction k with
      | zero =>
        intro P' _
        simp only [List.ofFn_zero, List.prod_nil]
        refine ⟨?_, rfl⟩
        change (1 : EuclideanSpace ℂ (Fin r) →ₗ[ℂ] _) =
          U_iso.toLinearMap.adjoint ∘ₗ LinearMap.id ∘ₗ U_iso.toLinearMap
        rw [LinearMap.id_comp, isometry_adjoint_comp_self U_iso]
        rfl
      | succ k ih =>
        intro P' hinv'
        have ih_sub := ih (fun i => P' i.succ) (fun i => hinv' i.succ)
        rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
        refine ⟨?_, ?_⟩
        · change (U_iso.toLinearMap.adjoint ∘ₗ P' 0 ∘ₗ U_iso.toLinearMap) ∘ₗ
              (List.ofFn (fun i =>
                U_iso.toLinearMap.adjoint ∘ₗ P' i.succ ∘ₗ U_iso.toLinearMap)).prod =
              U_iso.toLinearMap.adjoint ∘ₗ
                (P' 0 ∘ₗ (List.ofFn (fun i => P' i.succ)).prod) ∘ₗ U_iso.toLinearMap
          calc
            (U_iso.toLinearMap.adjoint ∘ₗ P' 0 ∘ₗ U_iso.toLinearMap) ∘ₗ
                (List.ofFn (fun i =>
                  U_iso.toLinearMap.adjoint ∘ₗ P' i.succ ∘ₗ U_iso.toLinearMap)).prod =
                U_iso.toLinearMap.adjoint ∘ₗ P' 0 ∘ₗ (U_iso.toLinearMap ∘ₗ
                  (List.ofFn (fun i =>
                    U_iso.toLinearMap.adjoint ∘ₗ P' i.succ ∘ₗ U_iso.toLinearMap)).prod) := by
              simp only [LinearMap.comp_assoc]
            _ = U_iso.toLinearMap.adjoint ∘ₗ P' 0 ∘ₗ
                ((List.ofFn (fun i => P' i.succ)).prod ∘ₗ U_iso.toLinearMap) := by rw [ih_sub.2]
            _ = U_iso.toLinearMap.adjoint ∘ₗ
                (P' 0 ∘ₗ (List.ofFn (fun i => P' i.succ)).prod) ∘ₗ U_iso.toLinearMap := by
              simp only [LinearMap.comp_assoc]
        · change U_iso.toLinearMap ∘ₗ
              ((U_iso.toLinearMap.adjoint ∘ₗ P' 0 ∘ₗ U_iso.toLinearMap) ∘ₗ
                (List.ofFn (fun i =>
                  U_iso.toLinearMap.adjoint ∘ₗ P' i.succ ∘ₗ U_iso.toLinearMap)).prod) =
              (P' 0 ∘ₗ (List.ofFn (fun i => P' i.succ)).prod) ∘ₗ U_iso.toLinearMap
          calc
            U_iso.toLinearMap ∘ₗ
                ((U_iso.toLinearMap.adjoint ∘ₗ P' 0 ∘ₗ U_iso.toLinearMap) ∘ₗ
                  (List.ofFn (fun i =>
                    U_iso.toLinearMap.adjoint ∘ₗ P' i.succ ∘ₗ U_iso.toLinearMap)).prod) =
                (U_iso.toLinearMap ∘ₗ (U_iso.toLinearMap.adjoint ∘ₗ P' 0 ∘ₗ U_iso.toLinearMap)) ∘ₗ
                  (List.ofFn (fun i =>
                    U_iso.toLinearMap.adjoint ∘ₗ P' i.succ ∘ₗ U_iso.toLinearMap)).prod := by
              simp only [LinearMap.comp_assoc]
            _ = (P' 0 ∘ₗ U_iso.toLinearMap) ∘ₗ (List.ofFn (fun i =>
                U_iso.toLinearMap.adjoint ∘ₗ P' i.succ ∘ₗ U_iso.toLinearMap)).prod := by
              rw [hinv' 0]
            _ = P' 0 ∘ₗ (U_iso.toLinearMap ∘ₗ (List.ofFn (fun i =>
                U_iso.toLinearMap.adjoint ∘ₗ P' i.succ ∘ₗ U_iso.toLinearMap)).prod) := by
              simp only [LinearMap.comp_assoc]
            _ = P' 0 ∘ₗ ((List.ofFn (fun i => P' i.succ)).prod ∘ₗ U_iso.toLinearMap) := by
              rw [ih_sub.2]
            _ = (P' 0 ∘ₗ (List.ofFn (fun i => P' i.succ)).prod) ∘ₗ U_iso.toLinearMap := by
              simp only [LinearMap.comp_assoc]
    have hfun : (fun i : Fin (σ.arity R) => (Q_res i).E (z i)) =
        (fun i : Fin (σ.arity R) =>
          U_iso.toLinearMap.adjoint ∘ₗ (P_marg i).E (z i) ∘ₗ U_iso.toLinearMap) :=
      funext fun i => hQ_res_eq i (z i)
    rw [hfun]
    exact (hgen (σ.arity R) (fun i => (P_marg i).E (z i)) hinv).1
  refine ⟨F, fun z hz => ?_, fun i y => ?_⟩
  · rw [hF_eq_U z]
    have hAT0 := hA_supp_zero R t ht z hz
    ext w
    have hAU0 : (S.A R t).E z (U_iso w) = 0 := by
      let b0 := EuclideanSpace.basisFun (Fin r) ℂ
      have hw : w = ∑ a : Fin r, w.ofLp a • b0 a := (b0.sum_repr w).symm
      rw [hw, map_sum, map_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [map_smul, map_smul, hU_eq a]
      have hT0 : (S.A R t).E z (T (vSub a)) = 0 := by
        have h' := LinearMap.congr_fun hAT0 (vSub a)
        rw [mul_apply_eq_comp] at h'
        exact h'
      rw [hTv_sub a, map_smul] at hT0
      have hne : (Real.sqrt (lam a) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hlam_pos a)).ne'
      rw [(smul_eq_zero.mp hT0).resolve_left hne, smul_zero]
    simp [LinearMap.comp_apply, hAU0]
  · change (Q_res i).E y = ∑ z : Fin (σ.arity R) → Y.Carrier with z i = y, F.E z
    rw [hQ_res_eq i y]
    simp_rw [hF_eq_U]
    ext w
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    rw [← map_sum, ← LinearMap.sum_apply, PVM.map_apply]

end SchmidtReduction

end Papers.arxiv_2503_23206
