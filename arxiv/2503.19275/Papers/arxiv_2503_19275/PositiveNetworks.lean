module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Whiting, "Boundary measurements of
   positive networks on a cylinder of maximal rank 2 and 3", arXiv:2503.19275,
   https://arxiv.org/abs/2503.19275. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19275.CylindricalNetwork
public import Papers.arxiv_2503_19275.NetworkExamples
public import Papers.arxiv_2503_19275.RankTwo
public import Papers.arxiv_2503_19275.RankThree

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cyclic Order Invariance and Constructive Network Realization

This module formalizes the geometric network realization results from Sections 2 and 3 of David
Whiting, *Boundary measurements of positive networks on a cylinder of maximal rank 2 and 3*
(`arXiv:2503.19275`):

- **Cyclic-order invariance (`Corollary 3.7` & `Remark 3.8`)**: `cor_cyclic_order_invariance` and
  `rem_cyclic_order_identity` show that cyclically rotating the linear ordering of sinks around
  `S¹ × {b}` transforms the boundary measurement matrix by invertible cyclic column shifts
  (`IsPosRescaleShiftFrom`), so constructibility from `I_m` depends only on the circular boundary
  ordering.
- **Positive column operations (`PosColOpStep`, `IsPosConstructibleFrom`)**: inductive closure of
  `I_m` under Join, Double, Cyclic Shift, and strictly positive Re-scale (`0 < a`).
- **Constructive collar realization (`Proposition 3.5`)**:
  `HasCollarNetwork.shift`, `HasCollarNetwork.colRescale_pos`, `HasCollarNetwork.colDouble`, and
  `HasCollarNetwork.colJoin` attach elementary collar cylinders `S¹ × [b, b + 1]` onto a
  cylindrical network.
-/

public section

namespace Papers.arxiv_2503_19275

section CyclicOrderInvariance

/-- Cyclically rotating the linear ordering of sinks by `k` steps transforms the boundary
measurement matrix by `k` inverse cyclic column shifts (`colShiftLeft^[k]`). -/
theorem boundaryMatrix_snks_finRotate_iterate {m n : ℕ} (N : CylindricalNetwork)
    (srcs : Fin m ↪ N.V) (snks : Fin n ↪ N.V) (k : ℕ) :
    N.boundaryMatrix srcs (((finRotate n ^ k).toEmbedding).trans snks) =
      (N.boundaryMatrix srcs snks).submatrix id (finRotate n ^ k) := by
  ext i j
  simp [CylindricalNetwork.boundaryMatrix_apply]

/-- **Corollary 3.7**: If `snks'` is obtained from `snks` by cyclically rotating the linear ordering
of sinks on `S¹ × {b}` (preserving coherent circular orientation), then the corresponding boundary
measurement matrices `M` and `M'` are mutually constructible via cyclic shifts
(`IsPosRescaleShiftFrom`), and for any `M''`, `M` is constructible from `M''` if and only if `M'`
is constructible from `M''`. -/
theorem cor_cyclic_order_invariance {m n : ℕ} (N : CylindricalNetwork)
    (srcs : Fin m ↪ N.V) (snks : Fin n ↪ N.V) (k : ℕ)
    {p : ℕ} (M'' : Matrix (Fin m) (Fin p) ℝ) :
    let snks' : Fin n ↪ N.V := ((finRotate n ^ k).toEmbedding).trans snks
    IsPosRescaleShiftFrom (N.boundaryMatrix srcs snks') (N.boundaryMatrix srcs snks) ∧
    (IsConstructibleFrom (N.boundaryMatrix srcs snks') M'' ↔
      IsConstructibleFrom (N.boundaryMatrix srcs snks) M'') := by
  intro snks'
  have hmat : N.boundaryMatrix srcs snks' =
      (N.boundaryMatrix srcs snks).submatrix id (finRotate n ^ k) :=
    boundaryMatrix_snks_finRotate_iterate N srcs snks k
  have hiter : ∀ t (A : Matrix (Fin m) (Fin n) ℝ),
      IsPosRescaleShiftFrom (colShift^[t] A) A := by
    intro t
    induction t with
    | zero => intro A; exact Relation.ReflTransGen.refl
    | succ t iht =>
        intro A
        rw [Function.iterate_succ_apply']
        exact (iht A).tail (PosRescaleShiftStep.shift _)
  let perm : ℕ → Equiv.Perm (Fin n) := fun t ↦ finRotate n ^ t
  have hprs_rot : ∀ t : ℕ,
      IsPosRescaleShiftFrom ((N.boundaryMatrix srcs snks).submatrix id (perm t))
        (N.boundaryMatrix srcs snks) := by
    intro t
    induction t with
    | zero =>
        have hp0 : perm 0 = 1 := pow_zero _
        rw [hp0, Equiv.Perm.coe_one, Matrix.submatrix_id_id]
        exact Relation.ReflTransGen.refl
    | succ t ih =>
        have hrot_succ : ∀ x : Fin n, perm (t + 1) x = perm t (finRotate n x) := fun x ↦ by
          dsimp [perm]; rw [pow_succ]; rfl
        have hstep :
            (N.boundaryMatrix srcs snks).submatrix id (perm (t + 1)) =
              colShiftLeft ((N.boundaryMatrix srcs snks).submatrix id (perm t)) := by
          ext r j
          simp only [Matrix.submatrix_apply, id_eq, colShiftLeft_apply, hrot_succ]
        rw [hstep]
        have hsl : IsPosRescaleShiftFrom
            (colShiftLeft ((N.boundaryMatrix srcs snks).submatrix id (perm t)))
            ((N.boundaryMatrix srcs snks).submatrix id (perm t)) := by
          rw [colShiftLeft_eq_colShift_iterate]
          exact hiter (n - 1) _
        exact hsl.trans ih
  have hprs : IsPosRescaleShiftFrom (N.boundaryMatrix srcs snks') (N.boundaryMatrix srcs snks) := by
    rw [hmat]
    exact hprs_rot k
  exact ⟨hprs, hprs.isConstructibleFrom_iff⟩

/-- **Remark 3.8**: Whether a boundary measurement matrix of `N` can be constructed from `I_m` is
invariant under cyclic rotation of the sink ordering. -/
theorem rem_cyclic_order_identity {m n : ℕ} (N : CylindricalNetwork)
    (srcs : Fin m ↪ N.V) (snks : Fin n ↪ N.V) (k : ℕ) :
    let snks' : Fin n ↪ N.V := ((finRotate n ^ k).toEmbedding).trans snks
    IsConstructibleFrom (N.boundaryMatrix srcs snks') (1 : Matrix (Fin m) (Fin m) ℝ) ↔
      IsConstructibleFrom (N.boundaryMatrix srcs snks) (1 : Matrix (Fin m) (Fin m) ℝ) :=
  (cor_cyclic_order_invariance N srcs snks k (1 : Matrix (Fin m) (Fin m) ℝ)).2

end CyclicOrderInvariance

section PositiveConstructionAndNetworks

/-- Elementary column operation with strictly positive rescaling (`0 < a`). -/
inductive PosColOpStep {m : ℕ} :
    ∀ {n₁ n₂ : ℕ}, Matrix (Fin m) (Fin n₁) ℝ → Matrix (Fin m) (Fin n₂) ℝ → Prop
  | join {n : ℕ} (M : Matrix (Fin m) (Fin (n + 2)) ℝ) (i : Fin (n + 1)) :
      PosColOpStep M (colJoin M i)
  | double {n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) :
      PosColOpStep M (colDouble M i)
  | shift {n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
      PosColOpStep M (colShift M)
  | rescale {n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin n) {a : ℝ} (ha : 0 < a) :
      PosColOpStep M (colRescale M i a)

/-- Reflexive-transitive closure of `PosColOpStep`: `IsPosConstructibleFrom M M'` means `M` is
constructed from `M'` using Join, Double, Cyclic Shift, and strictly positive Re-scale (`0 < a`). -/
inductive IsPosConstructibleFrom {m : ℕ} :
    ∀ {n₂ n₁ : ℕ}, Matrix (Fin m) (Fin n₂) ℝ → Matrix (Fin m) (Fin n₁) ℝ → Prop
  | refl {n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : IsPosConstructibleFrom M M
  | step {n₁ n₂ n₃ : ℕ} {M₁ : Matrix (Fin m) (Fin n₁) ℝ} {M₂ : Matrix (Fin m) (Fin n₂) ℝ}
      {M₃ : Matrix (Fin m) (Fin n₃) ℝ} (h₁₂ : PosColOpStep M₁ M₂)
      (h₂₃ : IsPosConstructibleFrom M₃ M₂) : IsPosConstructibleFrom M₃ M₁

theorem PosColOpStep.toColOpStep {m n₁ n₂ : ℕ} {M₁ : Matrix (Fin m) (Fin n₁) ℝ}
    {M₂ : Matrix (Fin m) (Fin n₂) ℝ} (h : PosColOpStep M₁ M₂) : ColOpStep M₁ M₂ := by
  cases h with
  | join _ i => exact ColOpStep.join _ i
  | double _ i => exact ColOpStep.double _ i
  | shift _ => exact ColOpStep.shift _
  | rescale _ i ha => exact ColOpStep.rescale _ i ha.le

theorem PosColOpStep.toIsPosConstructibleFrom {m n₁ n₂ : ℕ} {M₁ : Matrix (Fin m) (Fin n₁) ℝ}
    {M₂ : Matrix (Fin m) (Fin n₂) ℝ} (h : PosColOpStep M₁ M₂) : IsPosConstructibleFrom M₂ M₁ :=
  IsPosConstructibleFrom.step h (IsPosConstructibleFrom.refl M₂)

theorem IsPosConstructibleFrom.trans {m n₁ n₂ n₃ : ℕ} {M₃ : Matrix (Fin m) (Fin n₃) ℝ}
    {M₂ : Matrix (Fin m) (Fin n₂) ℝ} {M₁ : Matrix (Fin m) (Fin n₁) ℝ}
    (h₃₂ : IsPosConstructibleFrom M₃ M₂) (h₂₁ : IsPosConstructibleFrom M₂ M₁) :
    IsPosConstructibleFrom M₃ M₁ := by
  induction h₂₁ with
  | refl => exact h₃₂
  | step h₁₂ _ ih => exact IsPosConstructibleFrom.step h₁₂ (ih h₃₂)

theorem IsPosConstructibleFrom.toIsConstructibleFrom {m n₂ n₁ : ℕ}
    {M₂ : Matrix (Fin m) (Fin n₂) ℝ} {M₁ : Matrix (Fin m) (Fin n₁) ℝ}
    (h : IsPosConstructibleFrom M₂ M₁) : IsConstructibleFrom M₂ M₁ := by
  induction h with
  | refl M => exact IsConstructibleFrom.refl M
  | step h₁₂ _ ih => exact IsConstructibleFrom.step h₁₂.toColOpStep ih

private lemma arg_circleExp_eq_of_Ioc {x : ℝ} (hx0 : -Real.pi < x) (hx1 : x ≤ Real.pi) :
    Complex.arg ((Circle.exp x : Circle) : ℂ) = x :=
  Circle.arg_exp hx0 hx1

private lemma circleExp_inj_of_Ioc {x y : ℝ}
    (hx0 : -Real.pi < x) (hx1 : x ≤ Real.pi) (hy0 : -Real.pi < y) (hy1 : y ≤ Real.pi)
    (h : Circle.exp x = Circle.exp y) : x = y := by
  have h1 := congrArg (fun c : Circle ↦ Complex.arg (c : ℂ)) h
  rwa [arg_circleExp_eq_of_Ioc hx0 hx1, arg_circleExp_eq_of_Ioc hy0 hy1] at h1

private lemma convex_mem_Ioc {x y t : ℝ}
    (hx0 : -Real.pi < x) (hx1 : x ≤ Real.pi) (hy0 : -Real.pi < y) (hy1 : y ≤ Real.pi)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    -Real.pi < (1 - t) * x + t * y ∧ (1 - t) * x + t * y ≤ Real.pi := by
  rcases eq_or_lt_of_le ht0 with rfl | ht0'
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by nlinarith, by nlinarith⟩

private lemma circleExp_two_pi_eq_one : Circle.exp (2 * Real.pi) = 1 := by
  ext
  simp

private lemma circleExp_add_two_pi (x : ℝ) : Circle.exp (x + 2 * Real.pi) = Circle.exp x := by
  rw [Circle.exp_add, circleExp_two_pi_eq_one, mul_one]

/-- Coherent sink-rotated cylindrical network realization predicate, closed under all four
elementary column operations (`Join`, `Double`, `Cyclic Shift`, and `Re-scale` with `0 ≤ a`). -/
@[expose]
def HasCollarNetwork {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ (N : CylindricalNetwork) (srcs : Fin m ↪ N.V) (snks : Fin n ↪ N.V) (θ_src θ_snk : ℝ),
    (∀ i : Fin m, N.IsSource (srcs i)) ∧
    (∀ j : Fin n, N.IsSink (snks j)) ∧
    (∀ v : N.V, N.IsSource v → v ∈ Set.range srcs) ∧
    (∀ v : N.V, N.IsSink v → v ∈ Set.range snks) ∧
    (∀ i₁ i₂ : Fin m, i₁ < i₂ →
      Complex.arg ((Circle.exp (-θ_src) * (N.embedV (srcs i₁)).1 : Circle) : ℂ) <
        Complex.arg ((Circle.exp (-θ_src) * (N.embedV (srcs i₂)).1 : Circle) : ℂ)) ∧
    (∀ j₁ j₂ : Fin n, j₁ < j₂ →
      Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks j₁)).1 : Circle) : ℂ) <
        Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks j₂)).1 : Circle) : ℂ)) ∧
    M = CylindricalNetwork.boundaryMatrix N srcs snks

/-- Alias for `HasCollarNetwork` matching the positive-collar terminology. -/
abbrev HasPositiveCollarNetwork {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  HasCollarNetwork M

theorem HasCollarNetwork.toIsBoundaryMeasurementMatrix {m n : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} (h : HasCollarNetwork M) :
    IsBoundaryMeasurementMatrix M := by
  obtain ⟨N, srcs, snks, θ_src, θ_snk, hsrc, hsnk, hsrc_surj,
    hsnk_surj, hinc_s, hinc_t, hmat⟩ := h
  refine ⟨N, srcs, snks, hsrc, hsnk, hsrc_surj, hsnk_surj, ?_, hmat⟩
  exact ⟨θ_src, θ_snk, Or.inl ⟨hinc_s, hinc_t⟩⟩

/-- Base case: `I_m` admits a collar network realization (`identityNetwork m`). -/
theorem hasPositiveCollarNetwork_one (m : ℕ) :
    HasCollarNetwork (1 : Matrix (Fin m) (Fin m) ℝ) := by
  let N := identityNetwork m
  let srcs : Fin m ↪ N.V := ⟨Sum.inl, Sum.inl_injective⟩
  let snks : Fin m ↪ N.V := ⟨Sum.inr, Sum.inr_injective⟩
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have harg_val : ∀ r : Fin m,
      Complex.arg ((Circle.exp (-0) * (N.embedV (srcs r)).1 : Circle) : ℂ) =
        (r : ℝ) / ((m : ℝ) + 1) := by
    intro r
    have hr : (r : ℝ) < (m : ℝ) + 1 := by
      have : (r : ℝ) < (m : ℝ) := Nat.cast_lt.mpr r.isLt; linarith
    have h0 : 0 ≤ (r : ℝ) / ((m : ℝ) + 1) := div_nonneg (Nat.cast_nonneg _) hm_pos.le
    have h1 : (r : ℝ) / ((m : ℝ) + 1) < 1 := (div_lt_one hm_pos).mpr hr
    have hc : (Circle.exp (-0) * (N.embedV (srcs r)).1 : Circle) =
        Circle.exp ((r : ℝ) / ((m : ℝ) + 1)) := by
      change (Circle.exp (-0) * Circle.exp ((r : ℝ) / ((m : ℝ) + 1)) : Circle) =
        Circle.exp ((r : ℝ) / ((m : ℝ) + 1))
      rw [← Circle.exp_add]
      simp
    rw [hc]
    exact arg_circleExp_eq_of_Ioc (by linarith) (by linarith)
  have harg_snk : ∀ r : Fin m,
      Complex.arg ((Circle.exp (-0) * (N.embedV (snks r)).1 : Circle) : ℂ) =
        (r : ℝ) / ((m : ℝ) + 1) := by
    intro r
    have hr : (r : ℝ) < (m : ℝ) + 1 := by
      have : (r : ℝ) < (m : ℝ) := Nat.cast_lt.mpr r.isLt; linarith
    have h0 : 0 ≤ (r : ℝ) / ((m : ℝ) + 1) := div_nonneg (Nat.cast_nonneg _) hm_pos.le
    have h1 : (r : ℝ) / ((m : ℝ) + 1) < 1 := (div_lt_one hm_pos).mpr hr
    have hc : (Circle.exp (-0) * (N.embedV (snks r)).1 : Circle) =
        Circle.exp ((r : ℝ) / ((m : ℝ) + 1)) := by
      change (Circle.exp (-0) * Circle.exp ((r : ℝ) / ((m : ℝ) + 1)) : Circle) =
        Circle.exp ((r : ℝ) / ((m : ℝ) + 1))
      rw [← Circle.exp_add]
      simp
    rw [hc]
    exact arg_circleExp_eq_of_Ioc (by linarith) (by linarith)
  refine ⟨N, srcs, snks, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rfl
  · intro j; rfl
  · intro v hv
    cases v with
    | inl r => exact ⟨r, rfl⟩
    | inr r =>
        change (1 : ℝ) = 0 at hv
        norm_num at hv
  · intro v hv
    cases v with
    | inl r =>
        change (0 : ℝ) = 1 at hv
        norm_num at hv
    | inr r => exact ⟨r, rfl⟩
  · intro i₁ i₂ hlt
    rw [harg_val i₁, harg_val i₂]
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) hm_pos
  · intro j₁ j₂ hlt
    rw [harg_snk j₁, harg_snk j₂]
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) hm_pos
  · ext i j
    simp only [CylindricalNetwork.boundaryMatrix_apply, CylindricalNetwork.boundaryMeasurement_def]
    have hcard : Fintype.card N.V = 2 * m := by
      change Fintype.card (Fin m ⊕ Fin m) = 2 * m
      simp [two_mul]
    rw [hcard]
    have h0 : N.walkWeightSumOfLen 0 (srcs i) (snks j) = 0 := by
      simp [srcs, snks]
    have h1 : N.walkWeightSumOfLen 1 (srcs i) (snks j) = if i = j then 1 else 0 := by
      change (∑ e ∈ Finset.univ.filter fun e : Fin m ↦ Sum.inl e = (Sum.inl i : Fin m ⊕ Fin m),
        (1 : ℝ) * (if (Sum.inr e : Fin m ⊕ Fin m) = Sum.inr j then 1 else 0)) =
        if i = j then 1 else 0
      simp only [Finset.sum_filter, Sum.inl.injEq, Sum.inr.injEq, mul_ite, mul_one, mul_zero]
      by_cases hij : i = j
      · subst hij; simp [eq_comm]
      · simp [hij]
    have hge2 : ∀ k : ℕ, N.walkWeightSumOfLen (k + 2) (srcs i) (snks j) = 0 := by
      intro k
      change (∑ e ∈ Finset.univ.filter fun e : Fin m ↦ Sum.inl e = (Sum.inl i : Fin m ⊕ Fin m),
        (1 : ℝ) * N.walkWeightSumOfLen (k + 1) (Sum.inr e) (Sum.inr j)) = 0
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      have hinner : N.walkWeightSumOfLen (k + 1) (Sum.inr e) (Sum.inr j) = 0 := by
        change (∑ e' ∈ Finset.univ.filter fun e' : Fin m ↦ Sum.inl e' = (Sum.inr e : Fin m ⊕ Fin m),
          (1 : ℝ) * N.walkWeightSumOfLen k (Sum.inr e') (Sum.inr j)) = 0
        simp
      rw [hinner, mul_zero]
    have h2m : 2 * m = (2 * (m - 1)) + 2 := by
      have hi : i.val < m := i.isLt; omega
    rw [h2m, Finset.sum_range_succ', Finset.sum_range_succ', h0, h1]
    have hrest : ∑ x ∈ Finset.range (2 * (m - 1)), N.walkWeightSumOfLen (x + 2) (srcs i) (snks j) =
        0 :=
      Finset.sum_eq_zero fun x _ ↦ hge2 x
    rw [hrest, zero_add, add_zero]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

/-- **Cyclic Shift** preserves `HasCollarNetwork` on the exact same cylindrical network
by rotating the sink basepoint angle `θ_snk` across the branch cut. -/
theorem HasCollarNetwork.shift {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : HasCollarNetwork M) :
    HasCollarNetwork (colShift M) := by
  obtain ⟨N, srcs, snks, θ_src, θ_snk, hsrc, hsnk, hsrc_surj, hsnk_surj,
    hinc_s, hinc_t, hmat⟩ := hM
  let snks' : Fin n ↪ N.V := ((finRotate n).symm.toEmbedding).trans snks
  have hmat' : colShift M = CylindricalNetwork.boundaryMatrix N srcs snks' := by
    ext i j; rw [hmat]; rfl
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · obtain rfl : n = 0 := by omega
    exact ⟨N, srcs, snks', θ_src, θ_snk, hsrc, fun j ↦ j.elim0, hsrc_surj,
      fun v hv ↦ by obtain ⟨j, rfl⟩ := hsnk_surj v hv; exact j.elim0,
      hinc_s, fun j₁ ↦ j₁.elim0, hmat'⟩
  · refine ⟨N, srcs, snks', θ_src, θ_snk, hsrc, fun j ↦ hsnk _, hsrc_surj, ?_, hinc_s,
      fun j₁ j₂ hlt ↦ absurd hlt (by omega), hmat'⟩
    · intro v hv; obtain ⟨j, rfl⟩ := hsnk_surj v hv; exact ⟨finRotate 1 j, by simp [snks']⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    let α : Fin (k + 2) → ℝ := fun j ↦
      Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks j)).1 : Circle) : ℂ)
    have hα_range : ∀ j : Fin (k + 2), -Real.pi < α j ∧ α j ≤ Real.pi := fun j ↦
      ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
    have hα_mono : StrictMono α := fun j₁ j₂ hlt ↦ hinc_t j₁ j₂ hlt
    let j_prev : Fin (k + 2) := ⟨k, by omega⟩
    let j_last : Fin (k + 2) := ⟨k + 1, by omega⟩
    have hj_lt : j_prev < j_last := by rw [Fin.lt_def]; dsimp [j_prev, j_last]; omega
    have hα_lt : α j_prev < α j_last := hα_mono hj_lt
    let δ : ℝ := (α j_prev + α j_last) / 2 + Real.pi
    let θ_snk' : ℝ := θ_snk + δ
    have hrot : ∀ x : Fin (k + 2), finRotate (k + 2) x = x + 1 := by
      intro x; apply Fin.ext; rw [finRotate_apply, Fin.val_add]
    have hprev : ∀ x : Fin (k + 2), (finRotate (k + 2)).symm x = x - 1 := fun x ↦
      (finRotate (k + 2)).symm_apply_eq.2 (by rw [hrot, sub_add_cancel])
    have hcircle_shift : ∀ j : Fin (k + 2),
        Circle.exp (-θ_snk') * (N.embedV (snks j)).1 = Circle.exp (α j - δ) := by
      intro j
      have hexp_α : Circle.exp (α j) = Circle.exp (-θ_snk) * (N.embedV (snks j)).1 :=
        Circle.exp_arg _
      calc Circle.exp (-θ_snk') * (N.embedV (snks j)).1
          = Circle.exp (-δ) * (Circle.exp (-θ_snk) * (N.embedV (snks j)).1) := by
              dsimp [θ_snk']
              rw [neg_add, add_comm (-θ_snk) (-δ), Circle.exp_add, mul_assoc]
        _ = Circle.exp (-δ) * Circle.exp (α j) := by rw [hexp_α]
        _ = Circle.exp (α j - δ) := by
              rw [← Circle.exp_add, add_comm (-δ) (α j), sub_eq_add_neg]
    have harg_zero :
        Complex.arg ((Circle.exp (-θ_snk') * (N.embedV (snks' 0)).1 : Circle) : ℂ) =
          (α j_last - α j_prev) / 2 - Real.pi := by
      have hrot0 : (finRotate (k + 2)).symm 0 = j_last := by
        rw [hprev]
        apply Fin.ext
        simp [j_last]
      have h0 : snks' 0 = snks j_last := by
        change snks ((finRotate (k + 2)).symm 0) = snks j_last
        rw [hrot0]
      rw [h0, hcircle_shift j_last]
      have hval : α j_last - δ = (α j_last - α j_prev) / 2 - Real.pi := by dsimp [δ]; ring
      rw [hval]
      have hlo : -Real.pi < (α j_last - α j_prev) / 2 - Real.pi := by linarith
      have hhi : (α j_last - α j_prev) / 2 - Real.pi ≤ Real.pi := by
        have := (hα_range j_prev).1; have := (hα_range j_last).2; linarith
      exact arg_circleExp_eq_of_Ioc hlo hhi
    have harg_zero_neg :
        Complex.arg ((Circle.exp (-θ_snk') * (N.embedV (snks' 0)).1 : Circle) : ℂ) < 0 := by
      rw [harg_zero]
      have := (hα_range j_prev).1; have := (hα_range j_last).2; linarith
    have harg_succ : ∀ (r : ℕ) (hr : r < k + 1),
        Complex.arg ((Circle.exp (-θ_snk') * (N.embedV (snks' ⟨r + 1, by omega⟩)).1 : Circle) : ℂ) =
          Real.pi + α ⟨r, by omega⟩ - (α j_prev + α j_last) / 2 := by
      intro r hr
      have hne : (⟨r + 1, by omega⟩ : Fin (k + 2)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      have hrot_r : (finRotate (k + 2)).symm ⟨r + 1, by omega⟩ = ⟨r, by omega⟩ := by
        rw [hprev]
        apply Fin.ext
        rw [Fin.val_sub_one_of_ne_zero hne]
        change r + 1 - 1 = r
        omega
      have hs : snks' ⟨r + 1, by omega⟩ = snks ⟨r, by omega⟩ := by
        change snks ((finRotate (k + 2)).symm ⟨r + 1, by omega⟩) = snks ⟨r, by omega⟩
        rw [hrot_r]
      rw [hs, hcircle_shift ⟨r, by omega⟩, ← circleExp_add_two_pi (α ⟨r, by omega⟩ - δ)]
      have hval : α ⟨r, by omega⟩ - δ + 2 * Real.pi =
          Real.pi + α ⟨r, by omega⟩ - (α j_prev + α j_last) / 2 := by
        dsimp [δ]; ring
      rw [hval]
      have hle_prev : α ⟨r, by omega⟩ ≤ α j_prev :=
        hα_mono.monotone (by rw [Fin.le_def]; dsimp [j_prev]; omega)
      have hlo : -Real.pi < Real.pi + α ⟨r, by omega⟩ - (α j_prev + α j_last) / 2 := by
        have := (hα_range ⟨r, by omega⟩).1; have := (hα_range j_last).2; linarith
      have hhi : Real.pi + α ⟨r, by omega⟩ - (α j_prev + α j_last) / 2 ≤ Real.pi := by linarith
      exact arg_circleExp_eq_of_Ioc hlo hhi
    refine ⟨N, srcs, snks', θ_src, θ_snk', hsrc, fun j ↦ hsnk _, hsrc_surj, ?_, hinc_s, ?_,
      hmat'⟩
    · intro v hv; obtain ⟨j, rfl⟩ := hsnk_surj v hv; exact ⟨finRotate (k + 2) j, by simp [snks']⟩
    · intro j₁ j₂ hlt
      rcases j₁ with ⟨_ | r₁, hj₁⟩
      · rcases j₂ with ⟨_ | r₂, hj₂⟩
        · rw [Fin.lt_def] at hlt; change 0 < 0 at hlt; omega
        · have h0eq : (⟨0, hj₁⟩ : Fin (k + 2)) = 0 := rfl
          rw [h0eq, harg_zero, harg_succ r₂ (by omega)]
          have := (hα_range ⟨r₂, by omega⟩).1
          have := (hα_range j_last).2
          linarith
      · rcases j₂ with ⟨_ | r₂, hj₂⟩
        · rw [Fin.lt_def] at hlt; change r₁ + 1 < 0 at hlt; omega
        · rw [harg_succ r₁ (by omega), harg_succ r₂ (by omega)]
          have hr_lt : (⟨r₁, by omega⟩ : Fin (k + 2)) < ⟨r₂, by omega⟩ := by
            rw [Fin.lt_def] at hlt ⊢; change r₁ + 1 < r₂ + 1 at hlt; change r₁ < r₂; omega
          have := hα_mono hr_lt
          linarith

/-- Universal strictly increasing target angles in `(-π, 0) ⊂ (-π, π]` for `k` collar sinks. -/
private noncomputable def collarTargetAngle (k : ℕ) (j : Fin k) : ℝ :=
  -Real.pi + ((j : ℝ) + 1) * Real.pi / ((k : ℝ) + 1)

private lemma collarTargetAngle_Ioc (k : ℕ) (j : Fin k) :
    -Real.pi < collarTargetAngle k j ∧ collarTargetAngle k j ≤ Real.pi := by
  dsimp [collarTargetAngle]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hj_lt : (j : ℝ) + 1 < (k : ℝ) + 1 := by
    have : (j : ℝ) < (k : ℝ) := Nat.cast_lt.mpr j.isLt; linarith
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have h1 : 0 < ((j : ℝ) + 1) * Real.pi / ((k : ℝ) + 1) :=
    div_pos (mul_pos hj_pos hpi_pos) hk_pos
  have h2 : ((j : ℝ) + 1) * Real.pi / ((k : ℝ) + 1) < Real.pi := by
    rw [div_lt_iff₀ hk_pos]
    nlinarith
  exact ⟨by linarith, by linarith⟩

private lemma collarTargetAngle_strictMono (k : ℕ) : StrictMono (collarTargetAngle k) := by
  intro j₁ j₂ hlt
  dsimp [collarTargetAngle]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hj : (j₁ : ℝ) + 1 < (j₂ : ℝ) + 1 := by
    have := (Nat.cast_lt (α := ℝ)).mpr hlt; linarith
  have hdiv : ((j₁ : ℝ) + 1) * Real.pi / ((k : ℝ) + 1) <
      ((j₂ : ℝ) + 1) * Real.pi / ((k : ℝ) + 1) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hj hpi_pos) hk_pos
  linarith

/-- Auxiliary walk-exclusion lemma for `attachSinkCollar`: no walk starting on the new sink layer
`Sum.inr j` can reach the old network layer `Sum.inl w'`. -/
private theorem noCollarWalkFromInr {V₁ V₂ E₁ E₂ : Type}
    (srcF dstF : E₁ ⊕ E₂ → V₁ ⊕ V₂)
    (hsrc_inl : ∀ e : E₁, ∃ u, srcF (Sum.inl e) = Sum.inl u)
    (hsrc_inr : ∀ e : E₂, ∃ u, srcF (Sum.inr e) = Sum.inl u)
    {a b : V₁ ⊕ V₂} (w₀ : DirectedWalk srcF dstF a b) :
    ∀ (j : V₂) (w' : V₁), a = Sum.inr j → b = Sum.inl w' → False := by
  induction w₀ with
  | nil =>
      intro j w' ha hb
      nomatch ha.symm.trans hb
  | cons e' _ _ =>
      intro j _ ha _
      cases e' with
      | inl e' => obtain ⟨u, hu⟩ := hsrc_inl e'; rw [hu] at ha; nomatch ha
      | inr e' => obtain ⟨u, hu⟩ := hsrc_inr e'; rw [hu] at ha; nomatch ha

/-- Auxiliary walk-lifting lemma for `attachSinkCollar`: every walk between two vertices of `N`
lifts to a walk inside `N`. -/
private def liftCollarWalk (N : CylindricalNetwork) {V₂ E₂ : Type}
    (srcF dstF : N.E ⊕ E₂ → N.V ⊕ V₂)
    (hsrc_inl : ∀ e : N.E, srcF (Sum.inl e) = Sum.inl (N.src e))
    (hdst_inl : ∀ e : N.E, dstF (Sum.inl e) = Sum.inl (N.dst e))
    (hsrc_inr : ∀ e : E₂, ∃ u, srcF (Sum.inr e) = Sum.inl u)
    (hdst_inr : ∀ e : E₂, ∃ j, dstF (Sum.inr e) = Sum.inr j)
    {a b : N.V ⊕ V₂} :
    DirectedWalk srcF dstF a b →
      ∀ (u' w' : N.V), a = Sum.inl u' → b = Sum.inl w' →
        DirectedWalk N.src N.dst u' w'
  | .nil, u', w', ha, hb => by
      obtain rfl := Sum.inl.inj (ha.symm.trans hb)
      exact .nil
  | .cons (Sum.inl e') q', u', w', ha, hb => by
      rw [hsrc_inl] at ha
      obtain rfl := Sum.inl.inj ha
      exact .cons e' (liftCollarWalk N srcF dstF hsrc_inl hdst_inl hsrc_inr hdst_inr
        q' (N.dst e') w' (hdst_inl e') hb)
  | .cons (Sum.inr e') q', u', w', _, hb => by
      have hf : False := by
        obtain ⟨j, hj⟩ := hdst_inr e'
        exact noCollarWalkFromInr srcF dstF
          (fun e ↦ ⟨N.src e, hsrc_inl e⟩) hsrc_inr q' j w' hj hb
      exact False.elim hf

/-- Map a directed walk along compatible vertex and edge functions. -/
private def mapWalk {V₁ E₁ V₂ E₂ : Type} {src₁ dst₁ : E₁ → V₁} {src₂ dst₂ : E₂ → V₂}
    (fV : V₁ → V₂) (fE : E₁ → E₂)
    (hsrc : ∀ e, src₂ (fE e) = fV (src₁ e)) (hdst : ∀ e, dst₂ (fE e) = fV (dst₁ e))
    {a b : V₁} : DirectedWalk src₁ dst₁ a b → DirectedWalk src₂ dst₂ (fV a) (fV b)
  | .nil => .nil
  | .cons e p => hsrc e ▸ .cons (fE e) (hdst e ▸ mapWalk fV fE hsrc hdst p)

/-- Attach a collar cylinder `Circle × [N.b, N.b + 1]` onto the sink boundary of `N` with `k` new
sinks on `S¹ × {N.b + 1}` and straight collar arcs from non-isolated old sinks `snks (edgeSrc e)`
to `Sum.inr (edgeDst e)`. -/
private noncomputable def attachSinkCollar {n k eCount : ℕ} (N : CylindricalNetwork)
    (snks : Fin n ↪ N.V) (θ_snk : ℝ)
    (hsnk_isSink : ∀ j : Fin n, N.IsSink (snks j))
    (hsnk_surj : ∀ v : N.V, N.IsSink v → v ∈ Set.range snks)
    (edgeSrc : Fin eCount → Fin n) (edgeDst : Fin eCount → Fin k)
    (edgeWeight : Fin eCount → {x : ℝ // 0 < x})
    (hsrc_cov : ∀ j : Fin n, ∃ e : Fin eCount, edgeSrc e = j)
    (hnoncross : ∀ e₁ e₂ : Fin eCount, e₁ ≠ e₂ → ∀ t : ℝ, 0 < t → t < 1 →
      (1 - t) *
          Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks (edgeSrc e₁))).1 : Circle) : ℂ) +
        t * collarTargetAngle k (edgeDst e₁) ≠
      (1 - t) *
          Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks (edgeSrc e₂))).1 : Circle) : ℂ) +
        t * collarTargetAngle k (edgeDst e₂)) :
    CylindricalNetwork where
  V := {u : N.V // ¬ N.IsSink u ∨ ∃ e : N.E, N.dst e = u} ⊕ Fin k
  E := N.E ⊕ {e : Fin eCount // ∃ e₀ : N.E, N.dst e₀ = snks (edgeSrc e)}
  src e := match e with
    | Sum.inl e => Sum.inl ⟨N.src e, Or.inl fun h ↦ N.boundary_out (N.src e) h e rfl⟩
    | Sum.inr e => Sum.inl ⟨snks (edgeSrc e.1), Or.inr e.2⟩
  dst e := match e with
    | Sum.inl e => Sum.inl ⟨N.dst e, Or.inr ⟨e, rfl⟩⟩
    | Sum.inr e => Sum.inr (edgeDst e.1)
  weight e := match e with
    | Sum.inl e => N.weight e
    | Sum.inr e => edgeWeight e.1
  a := N.a
  b := N.b + 1
  hab := by linarith [N.hab]
  embedV :=
    ⟨fun v ↦ match v with
      | Sum.inl u =>
          ((N.embedV u.1).1, ⟨((N.embedV u.1).2 : ℝ), (N.embedV u.1).2.2.1, by
            linarith [(N.embedV u.1).2.2.2]⟩)
      | Sum.inr j =>
          (Circle.exp (θ_snk + collarTargetAngle k j), ⟨N.b + 1, by linarith [N.hab], le_rfl⟩),
     by
      intro u v huv
      cases u with
      | inl u₁ =>
          cases v with
          | inl u₂ =>
              dsimp only at huv
              obtain ⟨hc, hz⟩ := Prod.mk.inj huv
              have hz' : ((N.embedV u₁.1).2 : ℝ) = ((N.embedV u₂.1).2 : ℝ) :=
                congrArg (fun p : Set.Icc N.a (N.b + 1) ↦ (p : ℝ)) hz
              exact congrArg Sum.inl
                (Subtype.ext (N.embedV.injective (Prod.ext hc (Subtype.ext hz'))))
          | inr j₂ =>
              have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
              dsimp only at hz
              linarith [(N.embedV u₁.1).2.2.2]
      | inr j₁ =>
          cases v with
          | inl u₂ =>
              have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
              dsimp only at hz
              linarith [(N.embedV u₂.1).2.2.2]
          | inr j₂ =>
              have hc := congrArg Prod.fst huv
              dsimp only at hc
              have hc' :
                  Circle.exp (collarTargetAngle k j₁) = Circle.exp (collarTargetAngle k j₂) := by
                have hmul := congrArg (fun c : Circle ↦ Circle.exp (-θ_snk) * c) hc
                simpa [Circle.exp_add, ← mul_assoc] using hmul
              have hang := circleExp_inj_of_Ioc
                (collarTargetAngle_Ioc k j₁).1 (collarTargetAngle_Ioc k j₁).2
                (collarTargetAngle_Ioc k j₂).1 (collarTargetAngle_Ioc k j₂).2 hc'
              exact congrArg Sum.inr ((collarTargetAngle_strictMono k).injective hang)⟩
  embedE e := match e with
    | Sum.inl e =>
        { toFun := fun t ↦
            ((N.embedE e t).1, ⟨((N.embedE e t).2 : ℝ), (N.embedE e t).2.2.1, by
              linarith [(N.embedE e t).2.2.2]⟩),
          continuous_toFun := by
            refine Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _)
            · exact continuous_fst.comp (N.embedE e).continuous
            · exact continuous_subtype_val.comp (continuous_snd.comp (N.embedE e).continuous) }
    | Sum.inr e =>
        let α :=
          Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks (edgeSrc e.1))).1 : Circle) : ℂ)
        straightCylinderArc (by linarith [N.hab]) (θ_snk + α)
          (θ_snk + collarTargetAngle k (edgeDst e.1))
          ⟨N.b, N.hab.le, by linarith⟩ ⟨N.b + 1, by linarith [N.hab], le_rfl⟩
  embedE_zero e := by
    cases e with
    | inl e =>
        dsimp only
        refine Prod.ext ?_ (Subtype.ext ?_)
        · change ((N.embedE e) ⟨0, _⟩).1 = (N.embedV (N.src e)).1
          exact congrArg Prod.fst (N.embedE_zero e)
        · change (((N.embedE e) ⟨0, _⟩).2 : ℝ) = ((N.embedV (N.src e)).2 : ℝ)
          exact congrArg (fun p ↦ (p.2 : ℝ)) (N.embedE_zero e)
    | inr e =>
        refine Prod.ext ?_ (Subtype.ext ?_)
        · change Circle.exp
            ((1 - (0 : ℝ)) *
                (θ_snk +
                  Complex.arg
                    ((Circle.exp (-θ_snk) * (N.embedV (snks (edgeSrc e.1))).1 : Circle) : ℂ)) +
              (0 : ℝ) * (θ_snk + collarTargetAngle k (edgeDst e.1))) =
            (N.embedV (snks (edgeSrc e.1))).1
          simp only [sub_zero, one_mul, zero_mul, add_zero]
          have hexp : Circle.exp (Complex.arg
              ((Circle.exp (-θ_snk) * (N.embedV (snks (edgeSrc e.1))).1 : Circle) : ℂ)) =
              Circle.exp (-θ_snk) * (N.embedV (snks (edgeSrc e.1))).1 := Circle.exp_arg _
          rw [Circle.exp_add, hexp, ← mul_assoc, ← Circle.exp_add, add_neg_cancel,
            Circle.exp_zero, one_mul]
        · rw [straightCylinderArc_apply_snd]
          have hz : ((N.embedV (snks (edgeSrc e.1))).2 : ℝ) = N.b := hsnk_isSink (edgeSrc e.1)
          change (1 - (0 : ℝ)) * N.b + (0 : ℝ) * (N.b + 1) =
            ((N.embedV (snks (edgeSrc e.1))).2 : ℝ)
          linarith
  embedE_one e := by
    cases e with
    | inl e =>
        dsimp only
        refine Prod.ext ?_ (Subtype.ext ?_)
        · change ((N.embedE e) ⟨1, _⟩).1 = (N.embedV (N.dst e)).1
          exact congrArg Prod.fst (N.embedE_one e)
        · change (((N.embedE e) ⟨1, _⟩).2 : ℝ) = ((N.embedV (N.dst e)).2 : ℝ)
          exact congrArg (fun p ↦ (p.2 : ℝ)) (N.embedE_one e)
    | inr e =>
        refine Prod.ext ?_ (Subtype.ext ?_)
        · change Circle.exp
            ((1 - (1 : ℝ)) *
                (θ_snk +
                  Complex.arg
                    ((Circle.exp (-θ_snk) * (N.embedV (snks (edgeSrc e.1))).1 : Circle) : ℂ)) +
              (1 : ℝ) * (θ_snk + collarTargetAngle k (edgeDst e.1))) =
            Circle.exp (θ_snk + collarTargetAngle k (edgeDst e.1))
          simp
        · simp
  embedE_interior e t ht0 ht1 := by
    cases e with
    | inl e =>
        rintro ⟨u | j, hu⟩
        · dsimp only at hu
          obtain ⟨hc, hz⟩ := Prod.mk.inj hu
          apply N.embedE_interior e t ht0 ht1
          refine ⟨u.1, Prod.ext hc (Subtype.ext ?_)⟩
          exact congrArg (fun p : Set.Icc N.a (N.b + 1) ↦ (p : ℝ)) hz
        · have hz := congrArg (fun p ↦ (p.2 : ℝ)) hu
          change N.b + 1 = ((N.embedE e t).2 : ℝ) at hz
          linarith [(N.embedE e t).2.2.2]
    | inr e =>
        have ht0' : 0 < (t : ℝ) := ht0
        have ht1' : (t : ℝ) < 1 := ht1
        rintro ⟨u | j, hu⟩
        · have hz := congrArg (fun p ↦ (p.2 : ℝ)) hu
          change ((N.embedV u.1).2 : ℝ) = (1 - (t : ℝ)) * N.b + (t : ℝ) * (N.b + 1) at hz
          have hlin : (1 - (t : ℝ)) * N.b + (t : ℝ) * (N.b + 1) = N.b + (t : ℝ) := by ring
          linarith [(N.embedV u.1).2.2.2]
        · have hz := congrArg (fun p ↦ (p.2 : ℝ)) hu
          change N.b + 1 = (1 - (t : ℝ)) * N.b + (t : ℝ) * (N.b + 1) at hz
          have hlin : (1 - (t : ℝ)) * N.b + (t : ℝ) * (N.b + 1) = N.b + (t : ℝ) := by ring
          linarith
  embedE_disjoint {e₁ e₂} hne t₁ t₂ ht₁0 ht₁1 ht₂0 ht₂1 hEq := by
    have ht₁0' : 0 < (t₁ : ℝ) := ht₁0
    have ht₁1' : (t₁ : ℝ) < 1 := ht₁1
    have ht₂0' : 0 < (t₂ : ℝ) := ht₂0
    have ht₂1' : (t₂ : ℝ) < 1 := ht₂1
    cases e₁ with
    | inl e₁ =>
        cases e₂ with
        | inl e₂ =>
            simp only [ContinuousMap.coe_mk] at hEq
            obtain ⟨hc, hz⟩ := Prod.mk.inj hEq
            have hz' : (((N.embedE e₁) t₁).2 : ℝ) = (((N.embedE e₂) t₂).2 : ℝ) :=
              congrArg (fun p : Set.Icc N.a (N.b + 1) ↦ (p : ℝ)) hz
            apply N.embedE_disjoint (fun h ↦ hne (congrArg Sum.inl h)) t₁ t₂ ht₁0 ht₁1 ht₂0 ht₂1
            exact Prod.ext hc (Subtype.ext hz')
        | inr e₂ =>
            have hz := congrArg (fun p ↦ (p.2 : ℝ)) hEq
            simp only [ContinuousMap.coe_mk, straightCylinderArc_apply_snd] at hz
            linarith [(N.embedE e₁ t₁).2.2.2]
    | inr e₁ =>
        cases e₂ with
        | inl e₂ =>
            have hz := congrArg (fun p ↦ (p.2 : ℝ)) hEq
            simp only [ContinuousMap.coe_mk, straightCylinderArc_apply_snd] at hz
            have hlin : (1 - (t₁ : ℝ)) * N.b + (t₁ : ℝ) * (N.b + 1) = N.b + (t₁ : ℝ) := by ring
            linarith [(N.embedE e₂ t₂).2.2.2]
        | inr e₂ =>
            have hne' : e₁.1 ≠ e₂.1 := fun h ↦ hne (congrArg Sum.inr (Subtype.ext h))
            have hz := congrArg (fun p ↦ (p.2 : ℝ)) hEq
            simp only [straightCylinderArc_apply_snd] at hz
            have hlin_z1 : (1 - (t₁ : ℝ)) * N.b + (t₁ : ℝ) * (N.b + 1) = N.b + (t₁ : ℝ) := by ring
            have hlin_z2 : (1 - (t₂ : ℝ)) * N.b + (t₂ : ℝ) * (N.b + 1) = N.b + (t₂ : ℝ) := by ring
            have ht_eq : t₁ = t₂ := Subtype.ext (by linarith)
            subst ht_eq
            have hc := congrArg Prod.fst hEq
            simp only [straightCylinderArc_apply_fst] at hc
            let α₁ :=
              Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks (edgeSrc e₁.1))).1 : Circle) : ℂ)
            let α₂ :=
              Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks (edgeSrc e₂.1))).1 : Circle) : ℂ)
            have hlin1 :
                (1 - (t₁ : ℝ)) * (θ_snk + α₁) +
                  (t₁ : ℝ) * (θ_snk + collarTargetAngle k (edgeDst e₁.1)) =
                θ_snk + ((1 - (t₁ : ℝ)) * α₁ + (t₁ : ℝ) * collarTargetAngle k (edgeDst e₁.1)) := by
              ring
            have hlin2 :
                (1 - (t₁ : ℝ)) * (θ_snk + α₂) +
                  (t₁ : ℝ) * (θ_snk + collarTargetAngle k (edgeDst e₂.1)) =
                θ_snk + ((1 - (t₁ : ℝ)) * α₂ + (t₁ : ℝ) * collarTargetAngle k (edgeDst e₂.1)) := by
              ring
            have hc' :
                Circle.exp ((1 - (t₁ : ℝ)) * α₁ + (t₁ : ℝ) * collarTargetAngle k (edgeDst e₁.1)) =
                  Circle.exp
                    ((1 - (t₁ : ℝ)) * α₂ + (t₁ : ℝ) * collarTargetAngle k (edgeDst e₂.1)) := by
              have hmul := congrArg (fun c : Circle ↦ Circle.exp (-θ_snk) * c) hc
              rw [hlin1, hlin2, Circle.exp_add, Circle.exp_add, ← mul_assoc, ← mul_assoc,
                ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, one_mul] at hmul
              rw [← Circle.exp_add] at hmul
              rw [← Circle.exp_add, ← add_assoc, neg_add_cancel, zero_add] at hmul
              exact hmul
            have hconv1 := convex_mem_Ioc (x := α₁) (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
              (collarTargetAngle_Ioc k (edgeDst e₁.1)).1 (collarTargetAngle_Ioc k (edgeDst e₁.1)).2
              ht₁0'.le ht₁1'.le
            have hconv2 := convex_mem_Ioc (x := α₂) (Complex.neg_pi_lt_arg _) (Complex.arg_le_pi _)
              (collarTargetAngle_Ioc k (edgeDst e₂.1)).1 (collarTargetAngle_Ioc k (edgeDst e₂.1)).2
              ht₁0'.le ht₁1'.le
            exact hnoncross e₁.1 e₂.1 hne' (t₁ : ℝ) ht₁0' ht₁1'
              (circleExp_inj_of_Ioc hconv1.1 hconv1.2 hconv2.1 hconv2.2 hc')
  embedE_strictMono e s₁ s₂ hlt := by
    cases e with
    | inl e => exact N.embedE_strictMono e s₁ s₂ hlt
    | inr e =>
        simp only [straightCylinderArc_apply_snd]
        have h1 : (s₁ : ℝ) < (s₂ : ℝ) := hlt
        linarith
  boundary_in v hv e := by
    cases v with
    | inl u =>
        cases e with
        | inl e => exact fun h ↦ N.boundary_in u.1 hv e (congrArg Subtype.val (Sum.inl.inj h))
        | inr e => simp
    | inr j =>
        change N.b + 1 = N.a at hv
        linarith [N.hab]
  boundary_out v hv e := by
    cases v with
    | inl u =>
        change ((N.embedV u.1).2 : ℝ) = N.b + 1 at hv
        linarith [(N.embedV u.1).2.2.2]
    | inr j =>
        cases e <;> simp
  interior_in v hva hvb := by
    cases v with
    | inl u =>
        have hub : ((N.embedV u.1).2 : ℝ) ≤ N.b := (N.embedV u.1).2.2.2
        rcases lt_or_eq_of_le hub with hlt | heq
        · obtain ⟨e, he⟩ := N.interior_in u.1 hva hlt
          exact ⟨Sum.inl e, congrArg Sum.inl (Subtype.ext he)⟩
        · rcases u.2 with hns | ⟨e, he⟩
          · exact False.elim (hns heq)
          · exact ⟨Sum.inl e, congrArg Sum.inl (Subtype.ext he)⟩
    | inr j =>
        change N.b + 1 < N.b + 1 at hvb
        linarith
  interior_out v hva hvb := by
    cases v with
    | inl u =>
        have hub : ((N.embedV u.1).2 : ℝ) ≤ N.b := (N.embedV u.1).2.2.2
        rcases lt_or_eq_of_le hub with hlt | heq
        · obtain ⟨e, he⟩ := N.interior_out u.1 hva hlt
          exact ⟨Sum.inl e, congrArg Sum.inl (Subtype.ext he)⟩
        · obtain ⟨j, hj⟩ := hsnk_surj u.1 heq
          rcases u.2 with hns | ⟨e₀, he₀⟩
          · exact False.elim (hns heq)
          · obtain ⟨e, he⟩ := hsrc_cov j
            have he_act : ∃ e₁ : N.E, N.dst e₁ = snks (edgeSrc e) := ⟨e₀, by rw [he, hj, he₀]⟩
            refine ⟨Sum.inr ⟨e, he_act⟩, ?_⟩
            apply congrArg Sum.inl
            apply Subtype.ext
            dsimp only
            rw [he, hj]
    | inr j =>
        change N.b + 1 < N.b + 1 at hvb
        linarith
  acyclic v p := by
    cases p with
    | nil => rfl
    | cons e q =>
        exfalso
        cases e with
        | inl e =>
            have hcyc := N.acyclic (N.src e)
              (.cons e (liftCollarWalk N
                (fun e' ↦ match e' with
                  | Sum.inl e' => Sum.inl (N.src e')
                  | Sum.inr e' => Sum.inl (snks (edgeSrc e'.1)))
                (fun e' ↦ match e' with
                  | Sum.inl e' => Sum.inl (N.dst e')
                  | Sum.inr e' => Sum.inr (edgeDst e'.1))
                (fun e' ↦ rfl) (fun e' ↦ rfl)
                (fun e' ↦ ⟨snks (edgeSrc e'.1), rfl⟩) (fun e' ↦ ⟨edgeDst e'.1, rfl⟩)
                (mapWalk (fun u ↦ match u with
                  | Sum.inl u => Sum.inl u.1
                  | Sum.inr j => Sum.inr j)
                  (fun e' ↦ e')
                  (fun e' ↦ by cases e' <;> rfl)
                  (fun e' ↦ by cases e' <;> rfl) q)
                (N.dst e) (N.src e) rfl rfl))
            nomatch hcyc
        | inr e =>
            exact noCollarWalkFromInr
              (fun e' ↦ match e' with
                | Sum.inl e' => Sum.inl (N.src e')
                | Sum.inr e' => Sum.inl (snks (edgeSrc e'.1)))
              (fun e' ↦ match e' with
                | Sum.inl e' => Sum.inl (N.dst e')
                | Sum.inr e' => Sum.inr (edgeDst e'.1))
              (fun e' ↦ ⟨N.src e', rfl⟩) (fun e' ↦ ⟨snks (edgeSrc e'.1), rfl⟩)
              (mapWalk (fun u ↦ match u with
                | Sum.inl u => Sum.inl u.1
                | Sum.inr j => Sum.inr j)
                (fun e' ↦ e')
                (fun e' ↦ by cases e' <;> rfl)
                (fun e' ↦ by cases e' <;> rfl) q)
              (edgeDst e.1) (snks (edgeSrc e.1)) rfl rfl

/-- Walk-sum formula for `attachSinkCollar`: every walk from `Sum.inl u` to `Sum.inr j` factors
uniquely as a walk in `N` to `snks (edgeSrc e)` followed by one collar edge `Sum.inr e`
(inactive old sinks have zero incoming walks and contribute `0`). -/
private theorem attachSinkCollar_boundaryMatrix {m n k eCount : ℕ} (N : CylindricalNetwork)
    (srcs : Fin m ↪ N.V) (snks : Fin n ↪ N.V) (θ_snk : ℝ)
    (hsrc_isSource : ∀ i : Fin m, N.IsSource (srcs i))
    (hsnk_isSink : ∀ j : Fin n, N.IsSink (snks j))
    (hsnk_surj : ∀ v : N.V, N.IsSink v → v ∈ Set.range snks)
    (edgeSrc : Fin eCount → Fin n) (edgeDst : Fin eCount → Fin k)
    (edgeWeight : Fin eCount → {x : ℝ // 0 < x})
    (hsrc_cov : ∀ j : Fin n, ∃ e : Fin eCount, edgeSrc e = j)
    (hnoncross : ∀ e₁ e₂ : Fin eCount, e₁ ≠ e₂ → ∀ t : ℝ, 0 < t → t < 1 →
      (1 - t) *
          Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks (edgeSrc e₁))).1 : Circle) : ℂ) +
        t * collarTargetAngle k (edgeDst e₁) ≠
      (1 - t) *
          Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks (edgeSrc e₂))).1 : Circle) : ℂ) +
        t * collarTargetAngle k (edgeDst e₂)) :
    let Nc := attachSinkCollar N snks θ_snk hsnk_isSink hsnk_surj
      edgeSrc edgeDst edgeWeight hsrc_cov hnoncross
    let srcs' : Fin m ↪ Nc.V :=
      ⟨fun i ↦ Sum.inl ⟨srcs i, Or.inl fun h ↦ by
        have h1 := hsrc_isSource i
        have h2 := h
        change ((N.embedV (srcs i)).2 : ℝ) = N.a at h1
        change ((N.embedV (srcs i)).2 : ℝ) = N.b at h2
        linarith [N.hab]⟩,
       fun i₁ i₂ h ↦ srcs.injective (congrArg Subtype.val (Sum.inl.inj h))⟩
    let snks' : Fin k ↪ Nc.V := ⟨Sum.inr, Sum.inr_injective⟩
    Nc.boundaryMatrix srcs' snks' =
      Matrix.of fun r j ↦
        ∑ e ∈ Finset.univ.filter (fun e : Fin eCount ↦ edgeDst e = j),
          (N.boundaryMatrix srcs snks) r (edgeSrc e) * (edgeWeight e : ℝ) := by
  intro Nc srcs' snks'
  let V' := {u : N.V // ¬ N.IsSink u ∨ ∃ e : N.E, N.dst e = u}
  let E' := {e : Fin eCount // ∃ e₀ : N.E, N.dst e₀ = snks (edgeSrc e)}
  let inlV : V' → Nc.V := Sum.inl
  let inrV : Fin k → Nc.V := Sum.inr
  let inlE : N.E → Nc.E := Sum.inl
  let inrE : E' → Nc.E := Sum.inr
  have hsum_E : ∀ (f : Nc.E → ℝ),
      (∑ a : Nc.E, f a) = (∑ e : N.E, f (inlE e)) + (∑ e : E', f (inrE e)) :=
    fun f ↦ Fintype.sum_sum_type (fun x : N.E ⊕ E' ↦ f x)
  have hwalk_inl : ∀ (L : ℕ) (u w : V'),
      Nc.walkWeightSumOfLen L (inlV u) (inlV w) = N.walkWeightSumOfLen L u.1 w.1 := by
    intro L
    induction L with
    | zero =>
        intro u w
        rw [CylindricalNetwork.walkWeightSumOfLen_zero, CylindricalNetwork.walkWeightSumOfLen_zero]
        exact ite_congr
          (propext ⟨fun h ↦ congrArg Subtype.val (Sum.inl.inj h),
            fun h ↦ congrArg Sum.inl (Subtype.ext h)⟩)
          (fun _ ↦ rfl) (fun _ ↦ rfl)
    | succ L ih =>
        intro u w
        rw [CylindricalNetwork.walkWeightSumOfLen_succ, CylindricalNetwork.walkWeightSumOfLen_succ]
        rw [Finset.sum_filter, hsum_E, Finset.sum_filter]
        have h_inr0 : (∑ e : E',
            if Nc.src (inrE e) = inlV u then
              (Nc.weight (inrE e) : ℝ) * Nc.walkWeightSumOfLen L (Nc.dst (inrE e)) (inlV w)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          split_ifs with h
          · have h0 : Nc.walkWeightSumOfLen L (inrV (edgeDst e.1)) (inlV w) = 0 := by
              cases L with
              | zero =>
                  rw [CylindricalNetwork.walkWeightSumOfLen_zero]
                  exact ite_eq_right (c := inrV (edgeDst e.1) = inlV w) (fun h'' ↦ nomatch h'')
              | succ L' =>
                  rw [CylindricalNetwork.walkWeightSumOfLen_succ]
                  rw [Finset.sum_filter, hsum_E]
                  simp [Nc, attachSinkCollar, inrV, inlE, inrE]
            change (edgeWeight e.1 : ℝ) * Nc.walkWeightSumOfLen L (inrV (edgeDst e.1)) (inlV w) = 0
            rw [h0, mul_zero]
          · rfl
        rw [h_inr0, add_zero]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases h : N.src e = u.1
        · have h' : Nc.src (inlE e) = inlV u := congrArg Sum.inl (Subtype.ext h)
          rw [ite_eq_left h', ite_eq_left h]
          change (N.weight e : ℝ) *
            Nc.walkWeightSumOfLen L (inlV ⟨N.dst e, Or.inr ⟨e, rfl⟩⟩) (inlV w) = _
          rw [ih]
        · have h' : Nc.src (inlE e) ≠ inlV u := fun h'' ↦ h (congrArg Subtype.val (Sum.inl.inj h''))
          rw [ite_eq_right h', ite_eq_right h]
  have hwalk_no_in : ∀ (L : ℕ) (u w : N.V), u ≠ w → (¬ ∃ e : N.E, N.dst e = w) →
      N.walkWeightSumOfLen L u w = 0 := by
    intro L
    induction L with
    | zero =>
        intro u w huw _
        rw [CylindricalNetwork.walkWeightSumOfLen_zero]
        exact ite_eq_right huw
    | succ L ih =>
        intro u w huw hno
        rw [CylindricalNetwork.walkWeightSumOfLen_succ]
        refine Finset.sum_eq_zero fun e _ ↦ ?_
        by_cases hdw : N.dst e = w
        · exact False.elim (hno ⟨e, hdw⟩)
        · rw [ih (N.dst e) w hdw hno, mul_zero]
  have hwalk_inr : ∀ (L : ℕ) (u : V') (j : Fin k),
      Nc.walkWeightSumOfLen (L + 1) (inlV u) (inrV j) =
        ∑ e ∈ Finset.univ.filter (fun e : Fin eCount ↦ edgeDst e = j),
          N.walkWeightSumOfLen L u.1 (snks (edgeSrc e)) * (edgeWeight e : ℝ) := by
    intro L
    induction L with
    | zero =>
        intro u j
        rw [CylindricalNetwork.walkWeightSumOfLen_succ]
        rw [Finset.sum_filter, hsum_E, Finset.sum_filter]
        have h_inl0 : (∑ e : N.E,
            if Nc.src (inlE e) = inlV u then
              (Nc.weight (inlE e) : ℝ) * Nc.walkWeightSumOfLen 0 (Nc.dst (inlE e)) (inrV j)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          have h0 : Nc.walkWeightSumOfLen 0 (Nc.dst (inlE e)) (inrV j) = 0 := by
            simp [Nc, attachSinkCollar, inlE, inrV]
          rw [h0, mul_zero, ite_self]
        rw [h_inl0, zero_add]
        have hsub_eq :
            (∑ e : E',
              if Nc.src (inrE e) = inlV u then
                (Nc.weight (inrE e) : ℝ) * Nc.walkWeightSumOfLen 0 (Nc.dst (inrE e)) (inrV j)
              else 0) =
            ∑ e : Fin eCount,
              if edgeDst e = j then
                N.walkWeightSumOfLen 0 u.1 (snks (edgeSrc e)) * (edgeWeight e : ℝ)
              else 0 := by
          symm
          rw [← Finset.sum_subset (Finset.subset_univ
            (Finset.univ.filter fun e : Fin eCount ↦
              ∃ e₀ : N.E, N.dst e₀ = snks (edgeSrc e)))]
          · rw [Finset.sum_subtype
              (p := fun e : Fin eCount ↦ ∃ e₀ : N.E, N.dst e₀ = snks (edgeSrc e))
              (Finset.univ.filter fun e : Fin eCount ↦ ∃ e₀ : N.E, N.dst e₀ = snks (edgeSrc e))
              (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
              (fun e ↦ if edgeDst e = j then
                N.walkWeightSumOfLen 0 u.1 (snks (edgeSrc e)) * (edgeWeight e : ℝ) else 0)]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            by_cases hd : edgeDst e.1 = j
            · rw [ite_eq_left hd]
              by_cases hs : u.1 = snks (edgeSrc e.1)
              · have hs' : Nc.src (inrE e) = inlV u := congrArg Sum.inl (Subtype.ext hs.symm)
                have h0 : Nc.walkWeightSumOfLen 0 (Nc.dst (inrE e)) (inrV j) = 1 := by
                  rw [CylindricalNetwork.walkWeightSumOfLen_zero]
                  exact ite_eq_left (congrArg inrV hd)
                rw [ite_eq_left hs', h0, mul_one]
                rw [CylindricalNetwork.walkWeightSumOfLen_zero, ite_eq_left hs, one_mul]
                rfl
              · have hs' : Nc.src (inrE e) ≠ inlV u :=
                  fun h'' ↦ hs (congrArg Subtype.val (Sum.inl.inj h'')).symm
                rw [ite_eq_right hs']
                rw [CylindricalNetwork.walkWeightSumOfLen_zero, ite_eq_right hs, zero_mul]
            · rw [ite_eq_right hd]
              by_cases hs : Nc.src (inrE e) = inlV u
              · rw [ite_eq_left hs]
                have h0 : Nc.walkWeightSumOfLen 0 (Nc.dst (inrE e)) (inrV j) = 0 := by
                  rw [CylindricalNetwork.walkWeightSumOfLen_zero]
                  exact ite_eq_right (c := inrV (edgeDst e.1) = inrV j)
                    (fun h'' ↦ hd (Sum.inr.inj h''))
                rw [h0, mul_zero]
              · exact (ite_eq_right hs).symm
          · intro e _ hnot
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
            by_cases hd : edgeDst e = j
            · rw [ite_eq_left hd]
              have hu_ne : u.1 ≠ snks (edgeSrc e) := by
                intro heq
                rcases u.2 with hns | ⟨e₀, he₀⟩
                · exact hns (heq ▸ hsnk_isSink (edgeSrc e))
                · exact hnot ⟨e₀, he₀.trans heq⟩
              rw [hwalk_no_in 0 u.1 (snks (edgeSrc e)) hu_ne hnot, zero_mul]
            · exact ite_eq_right hd
        exact hsub_eq
    | succ L ih =>
        intro u j
        rw [CylindricalNetwork.walkWeightSumOfLen_succ]
        rw [Finset.sum_filter, hsum_E]
        have h_inr0 : (∑ e : E',
            if Nc.src (inrE e) = inlV u then
              (Nc.weight (inrE e) : ℝ) * Nc.walkWeightSumOfLen (L + 1) (Nc.dst (inrE e)) (inrV j)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          split_ifs with h
          · have h0 : Nc.walkWeightSumOfLen (L + 1) (inrV (edgeDst e.1)) (inrV j) = 0 := by
              rw [CylindricalNetwork.walkWeightSumOfLen_succ]
              rw [Finset.sum_filter, hsum_E]
              simp [Nc, attachSinkCollar, inrV, inlE, inrE]
            change (edgeWeight e.1 : ℝ) *
              Nc.walkWeightSumOfLen (L + 1) (inrV (edgeDst e.1)) (inrV j) = 0
            rw [h0, mul_zero]
          · rfl
        rw [h_inr0, add_zero, Finset.sum_filter]
        have hrew : (∑ e : N.E,
            if Nc.src (inlE e) = inlV u then
              (Nc.weight (inlE e) : ℝ) * Nc.walkWeightSumOfLen (L + 1) (Nc.dst (inlE e)) (inrV j)
            else 0) =
          ∑ e' ∈ Finset.univ.filter (fun e' : N.E ↦ N.src e' = u.1),
            ∑ e ∈ Finset.univ.filter (fun e : Fin eCount ↦ edgeDst e = j),
              (N.weight e' : ℝ) * (N.walkWeightSumOfLen L (N.dst e') (snks (edgeSrc e)) *
                (edgeWeight e : ℝ)) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun e' _ ↦ ?_
          by_cases h : N.src e' = u.1
          · have h' : Nc.src (inlE e') = inlV u := congrArg Sum.inl (Subtype.ext h)
            rw [ite_eq_left h', ite_eq_left h]
            change (N.weight e' : ℝ) *
              Nc.walkWeightSumOfLen (L + 1) (inlV ⟨N.dst e', Or.inr ⟨e', rfl⟩⟩) (inrV j) = _
            rw [ih, Finset.mul_sum]
          · have h' : Nc.src (inlE e') ≠ inlV u :=
              fun h'' ↦ h (congrArg Subtype.val (Sum.inl.inj h''))
            rw [ite_eq_right h', ite_eq_right h]
        rw [hrew, Finset.sum_comm, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        by_cases hd : edgeDst e = j
        · rw [ite_eq_left hd, ite_eq_left hd, CylindricalNetwork.walkWeightSumOfLen_succ,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun e' _ ↦ ?_
          ring
        · rw [ite_eq_right hd, ite_eq_right hd]
  have hN_ge : ∀ (x : ℕ) (u w : N.V),
      N.walkWeightSumOfLen (Fintype.card N.V + x) u w = 0 := by
    intro x u w
    have hzero_walk : ∀ (L : ℕ) (u w : N.V), Fintype.card N.V ≤ L →
        N.walkWeightSumOfLen L u w = 0 := by
      intro L
      induction L with
      | zero =>
          intro u w hle
          have hpos : 0 < Fintype.card N.V := Fintype.card_pos_iff.2 ⟨u⟩
          omega
      | succ L ih =>
          intro u w hle
          rw [CylindricalNetwork.walkWeightSumOfLen_succ]
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          by_cases hL : Fintype.card N.V ≤ L
          · rw [ih _ _ hL, mul_zero]
          · have hex_walk : ∀ (d : ℕ) (a b : N.V), N.walkWeightSumOfLen d a b ≠ 0 →
                ∃ p : DirectedWalk N.src N.dst a b, p.length = d := by
              intro d
              induction d with
              | zero =>
                  intro a b hne
                  rw [CylindricalNetwork.walkWeightSumOfLen_zero] at hne
                  by_cases hab : a = b
                  · subst hab; exact ⟨.nil, rfl⟩
                  · simp [hab] at hne
              | succ d ihd =>
                  intro a b hne
                  rw [CylindricalNetwork.walkWeightSumOfLen_succ] at hne
                  obtain ⟨e', he'_mem, he'_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
                  have he'_src : N.src e' = a := (Finset.mem_filter.1 he'_mem).2
                  have hsub_ne : N.walkWeightSumOfLen d (N.dst e') b ≠ 0 :=
                    right_ne_zero_of_mul he'_ne
                  obtain ⟨q, hq⟩ := ihd (N.dst e') b hsub_ne
                  subst he'_src
                  exact ⟨.cons e' q, by simp [hq]⟩
            by_cases hne : N.walkWeightSumOfLen L (N.dst e) w = 0
            · rw [hne, mul_zero]
            · obtain ⟨q, hq⟩ := hex_walk L (N.dst e) w hne
              have hlt := (DirectedWalk.cons e q).length_lt_card N.acyclic
              rw [DirectedWalk.length_cons] at hlt
              omega
    exact hzero_walk (Fintype.card N.V + x) u w (Nat.le_add_right _ _)
  ext r j
  simp only [CylindricalNetwork.boundaryMatrix_apply, CylindricalNetwork.boundaryMeasurement_def]
  have h0 : Nc.walkWeightSumOfLen 0 (srcs' r) (snks' j) = 0 := by
    change (if (Sum.inl _ : Nc.V) = Sum.inr j then (1 : ℝ) else 0) = 0
    simp
  have hnc_ge : ∀ (x : ℕ),
      Nc.walkWeightSumOfLen (Fintype.card N.V + 1 + x) (srcs' r) (snks' j) = 0 := by
    intro x
    have hrew_idx : Fintype.card N.V + 1 + x = (Fintype.card N.V + x) + 1 := by omega
    rw [hrew_idx]
    change Nc.walkWeightSumOfLen ((Fintype.card N.V + x) + 1) (inlV _) (inrV j) = 0
    rw [hwalk_inr]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    rw [hN_ge, zero_mul]
  have hrange_eq :
      (∑ L ∈ Finset.range (Fintype.card Nc.V), Nc.walkWeightSumOfLen L (srcs' r) (snks' j)) =
      ∑ L ∈ Finset.range (Fintype.card N.V + 1), Nc.walkWeightSumOfLen L (srcs' r) (snks' j) := by
    have hnc_card_ge : ∀ (x : ℕ),
        Nc.walkWeightSumOfLen (Fintype.card Nc.V + x) (srcs' r) (snks' j) = 0 := by
      intro x
      by_cases hne_c : Nc.walkWeightSumOfLen (Fintype.card Nc.V + x) (srcs' r) (snks' j) = 0
      · exact hne_c
      · obtain ⟨p, hp⟩ : ∃ p : DirectedWalk Nc.src Nc.dst (srcs' r) (snks' j),
            p.length = Fintype.card Nc.V + x := by
          have hex_c : ∀ (d₀ : ℕ) (a b : Nc.V), Nc.walkWeightSumOfLen d₀ a b ≠ 0 →
              ∃ p : DirectedWalk Nc.src Nc.dst a b, p.length = d₀ := by
            intro d₀
            induction d₀ with
            | zero =>
                intro a b hne
                rw [CylindricalNetwork.walkWeightSumOfLen_zero] at hne
                by_cases hab : a = b
                · subst hab; exact ⟨.nil, rfl⟩
                · simp [hab] at hne
            | succ d₀ ihd =>
                intro a b hne
                rw [CylindricalNetwork.walkWeightSumOfLen_succ] at hne
                obtain ⟨e', he'_mem, he'_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
                have he'_src : Nc.src e' = a := (Finset.mem_filter.1 he'_mem).2
                have hsub_ne : Nc.walkWeightSumOfLen d₀ (Nc.dst e') b ≠ 0 :=
                  right_ne_zero_of_mul he'_ne
                obtain ⟨q, hq⟩ := ihd (Nc.dst e') b hsub_ne
                subst he'_src
                exact ⟨.cons e' q, by simp [hq]⟩
          exact hex_c _ _ _ hne_c
        have hlt := p.length_lt_card Nc.acyclic
        omega
    rcases le_or_gt (Fintype.card Nc.V) (Fintype.card N.V + 1) with hle | hgt
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      rw [hd, Finset.sum_range_add]
      have hzero : ∑ x ∈ Finset.range d,
          Nc.walkWeightSumOfLen (Fintype.card Nc.V + x) (srcs' r) (snks' j) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ hnc_card_ge x
      rw [hzero, add_zero]
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hgt.le
      rw [hd, Finset.sum_range_add]
      have hzero : ∑ x ∈ Finset.range d,
          Nc.walkWeightSumOfLen (Fintype.card N.V + 1 + x) (srcs' r) (snks' j) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ hnc_ge x
      rw [hzero, add_zero]
  rw [hrange_eq, Finset.sum_range_succ', h0, add_zero]
  have hrew_sum :
      (∑ x ∈ Finset.range (Fintype.card N.V), Nc.walkWeightSumOfLen (x + 1) (srcs' r) (snks' j)) =
      ∑ e ∈ Finset.univ.filter (fun e : Fin eCount ↦ edgeDst e = j),
        (∑ x ∈ Finset.range (Fintype.card N.V),
            N.walkWeightSumOfLen x (srcs r) (snks (edgeSrc e))) *
          (edgeWeight e : ℝ) := by
    have hterm : ∀ x ∈ Finset.range (Fintype.card N.V),
        Nc.walkWeightSumOfLen (x + 1) (srcs' r) (snks' j) =
          ∑ e ∈ Finset.univ.filter (fun e : Fin eCount ↦ edgeDst e = j),
            N.walkWeightSumOfLen x (srcs r) (snks (edgeSrc e)) * (edgeWeight e : ℝ) := by
      intro x _
      exact hwalk_inr x _ j
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_mul]
  exact hrew_sum

private lemma hasCollarNetwork_of_attachSinkCollar {m n eCount nNew : ℕ}
    {M : Matrix (Fin m) (Fin n) ℝ} {M' : Matrix (Fin m) (Fin nNew) ℝ}
    (N : CylindricalNetwork) (srcs : Fin m ↪ N.V) (snks : Fin n ↪ N.V)
    (θ_src θ_snk : ℝ)
    (hsrc : ∀ i : Fin m, N.IsSource (srcs i))
    (hsnk : ∀ j : Fin n, N.IsSink (snks j))
    (hsrc_surj : ∀ v : N.V, N.IsSource v → v ∈ Set.range srcs)
    (hsnk_surj : ∀ v : N.V, N.IsSink v → v ∈ Set.range snks)
    (hinc_s : ∀ i₁ i₂ : Fin m, i₁ < i₂ →
      Complex.arg ((Circle.exp (-θ_src) * (N.embedV (srcs i₁)).1 : Circle) : ℂ) <
        Complex.arg ((Circle.exp (-θ_src) * (N.embedV (srcs i₂)).1 : Circle) : ℂ))
    (hmat : M = N.boundaryMatrix srcs snks)
    (edgeSrc : Fin eCount → Fin n) (edgeDst : Fin eCount → Fin nNew)
    (wFn : Fin eCount → {x : ℝ // 0 < x})
    (hcov : ∀ j : Fin n, ∃ e : Fin eCount, edgeSrc e = j)
    (hnoncross : ∀ e₁ e₂ : Fin eCount, e₁ ≠ e₂ → ∀ t : ℝ, 0 < t → t < 1 →
      (1 - t) * Complex.arg
          ((Circle.exp (-θ_snk) * (N.embedV (snks (edgeSrc e₁))).1 : Circle) : ℂ) +
        t * collarTargetAngle nNew (edgeDst e₁) ≠
      (1 - t) * Complex.arg
          ((Circle.exp (-θ_snk) * (N.embedV (snks (edgeSrc e₂))).1 : Circle) : ℂ) +
        t * collarTargetAngle nNew (edgeDst e₂))
    (hmat' : M' = Matrix.of fun (r : Fin m) (j : Fin nNew) ↦
      ∑ e ∈ Finset.univ.filter (fun e : Fin eCount ↦ edgeDst e = j),
        M r (edgeSrc e) * (wFn e).1) :
    HasCollarNetwork M' := by
  let Nc := attachSinkCollar N snks θ_snk hsnk hsnk_surj edgeSrc edgeDst wFn hcov hnoncross
  let srcs' : Fin m ↪ Nc.V :=
    ⟨fun r ↦ Sum.inl ⟨srcs r, Or.inl fun h ↦ by
      have h1 := hsrc r
      have h2 := h
      change ((N.embedV (srcs r)).2 : ℝ) = N.a at h1
      change ((N.embedV (srcs r)).2 : ℝ) = N.b at h2
      linarith [N.hab]⟩,
     fun r₁ r₂ h ↦ srcs.injective (congrArg Subtype.val (Sum.inl.inj h))⟩
  let snks' : Fin nNew ↪ Nc.V := ⟨Sum.inr, Sum.inr_injective⟩
  refine ⟨Nc, srcs', snks', θ_src, θ_snk, fun r ↦ hsrc r, fun j ↦ rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    cases v with
    | inl u =>
        obtain ⟨r, hr⟩ := hsrc_surj u.1 hv
        exact ⟨r, congrArg Sum.inl (Subtype.ext hr)⟩
    | inr j =>
        change N.b + 1 = N.a at hv
        linarith [N.hab]
  · intro v hv
    cases v with
    | inl u =>
        change ((N.embedV u.1).2 : ℝ) = N.b + 1 at hv
        linarith [(N.embedV u.1).2.2.2]
    | inr j => exact ⟨j, rfl⟩
  · intro i₁ i₂ hlt; exact hinc_s i₁ i₂ hlt
  · intro j₁ j₂ hlt
    have hc1 : (Circle.exp (-θ_snk) * (Nc.embedV (snks' j₁)).1 : Circle) =
        Circle.exp (collarTargetAngle nNew j₁) := by
      change (Circle.exp (-θ_snk) * Circle.exp (θ_snk + collarTargetAngle nNew j₁) : Circle) =
        Circle.exp (collarTargetAngle nNew j₁)
      rw [Circle.exp_add, ← mul_assoc, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, one_mul]
    have hc2 : (Circle.exp (-θ_snk) * (Nc.embedV (snks' j₂)).1 : Circle) =
        Circle.exp (collarTargetAngle nNew j₂) := by
      change (Circle.exp (-θ_snk) * Circle.exp (θ_snk + collarTargetAngle nNew j₂) : Circle) =
        Circle.exp (collarTargetAngle nNew j₂)
      rw [Circle.exp_add, ← mul_assoc, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, one_mul]
    rw [hc1, hc2,
      arg_circleExp_eq_of_Ioc (collarTargetAngle_Ioc nNew j₁).1 (collarTargetAngle_Ioc nNew j₁).2,
      arg_circleExp_eq_of_Ioc (collarTargetAngle_Ioc nNew j₂).1 (collarTargetAngle_Ioc nNew j₂).2]
    exact collarTargetAngle_strictMono nNew hlt
  · rw [attachSinkCollar_boundaryMatrix N srcs snks θ_snk hsrc hsnk hsnk_surj, ← hmat]
    exact hmat'

/-- **Re-scale (`0 < a`)** preserves `HasCollarNetwork`. -/
theorem HasCollarNetwork.colRescale_pos {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : HasCollarNetwork M) (i : Fin n) {a : ℝ} (ha : 0 < a) :
    HasCollarNetwork (colRescale M i a) := by
  obtain ⟨N, srcs, snks, θ_src, θ_snk, hsrc, hsnk, hsrc_surj, hsnk_surj,
    hinc_s, hinc_t, hmat⟩ := hM
  let wFn : Fin n → {x : ℝ // 0 < x} := fun j ↦ if j = i then ⟨a, ha⟩ else ⟨1, zero_lt_one⟩
  have hnoncross : ∀ e₁ e₂ : Fin n, e₁ ≠ e₂ → ∀ t : ℝ, 0 < t → t < 1 →
      (1 - t) * Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks e₁)).1 : Circle) : ℂ) +
          t * collarTargetAngle n e₁ ≠
        (1 - t) * Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks e₂)).1 : Circle) : ℂ) +
          t * collarTargetAngle n e₂ := by
    intro e₁ e₂ hne t ht0 ht1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hinc_t e₁ e₂ hlt
      have h2 := collarTargetAngle_strictMono n hlt
      nlinarith
    · have h1 := hinc_t e₂ e₁ hgt
      have h2 := collarTargetAngle_strictMono n hgt
      nlinarith
  refine hasCollarNetwork_of_attachSinkCollar N srcs snks θ_src θ_snk hsrc hsnk
    hsrc_surj hsnk_surj hinc_s hmat id id wFn (fun j ↦ ⟨j, rfl⟩) hnoncross ?_
  ext r j
  simp only [colRescale_apply, Matrix.of_apply, Finset.sum_filter, id_eq]
  by_cases hj : j = i
  · subst hj
    simp [wFn, eq_comm, mul_comm]
  · simp [wFn, hj]

/-- **Double** preserves `HasCollarNetwork`. -/
theorem HasCollarNetwork.colDouble {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : HasCollarNetwork M) (i : Fin n) :
    HasCollarNetwork (colDouble M i) := by
  obtain ⟨N, srcs, snks, θ_src, θ_snk, hsrc, hsnk, hsrc_surj, hsnk_surj,
    hinc_s, hinc_t, hmat⟩ := hM
  let edgeSrc : Fin (n + 1) → Fin n := fun j ↦
    if h : j.val ≤ i.val then ⟨j.val, lt_of_le_of_lt h i.isLt⟩ else ⟨j.val - 1, by omega⟩
  have hnoncross : ∀ e₁ e₂ : Fin (n + 1), e₁ ≠ e₂ → ∀ t : ℝ, 0 < t → t < 1 →
      (1 - t) *
          Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks (edgeSrc e₁))).1 : Circle) : ℂ) +
        t * collarTargetAngle (n + 1) e₁ ≠
      (1 - t) *
          Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks (edgeSrc e₂))).1 : Circle) : ℂ) +
        t * collarTargetAngle (n + 1) e₂ := by
    intro e₁ e₂ hne t ht0 ht1
    have hmono_src : Monotone edgeSrc := by
      intro a b hab
      dsimp [edgeSrc]
      split_ifs with ha hb hb <;> rw [Fin.le_def] <;> simp at hab ⊢ <;> omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 :
          Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks (edgeSrc e₁))).1 : Circle) : ℂ) ≤
          Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks (edgeSrc e₂))).1 : Circle) : ℂ) := by
        rcases eq_or_lt_of_le (hmono_src hlt.le) with heq | hslt
        · rw [heq]
        · exact (hinc_t _ _ hslt).le
      have h2 := collarTargetAngle_strictMono (n + 1) hlt
      nlinarith
    · have h1 :
          Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks (edgeSrc e₂))).1 : Circle) : ℂ) ≤
          Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks (edgeSrc e₁))).1 : Circle) : ℂ) := by
        rcases eq_or_lt_of_le (hmono_src hgt.le) with heq | hslt
        · rw [heq]
        · exact (hinc_t _ _ hslt).le
      have h2 := collarTargetAngle_strictMono (n + 1) hgt
      nlinarith
  have hcov : ∀ j : Fin n, ∃ e : Fin (n + 1), edgeSrc e = j := by
    intro j
    by_cases hj : j.val ≤ i.val
    · refine ⟨⟨j.val, by omega⟩, ?_⟩
      dsimp [edgeSrc]
      rw [dite_eq_left hj]
    · refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
      dsimp [edgeSrc]
      rw [dite_eq_right (by omega)]
  refine hasCollarNetwork_of_attachSinkCollar N srcs snks θ_src θ_snk hsrc hsnk
    hsrc_surj hsnk_surj hinc_s hmat edgeSrc id (fun _ ↦ ⟨1, zero_lt_one⟩) hcov hnoncross ?_
  ext r j
  simp only [colDouble_apply, Matrix.of_apply, Finset.sum_filter, id_eq, mul_one]
  have hsum_j : (∑ e : Fin (n + 1), if e = j then M r (edgeSrc e) else 0) = M r (edgeSrc j) := by
    simp
  rw [hsum_j]
  dsimp [edgeSrc]
  split_ifs <;> rfl

/-- **Join** preserves `HasCollarNetwork`. -/
theorem HasCollarNetwork.colJoin {m n : ℕ} {M : Matrix (Fin m) (Fin (n + 2)) ℝ}
    (hM : HasCollarNetwork M) (i : Fin (n + 1)) :
    HasCollarNetwork (colJoin M i) := by
  obtain ⟨N, srcs, snks, θ_src, θ_snk, hsrc, hsnk, hsrc_surj, hsnk_surj,
    hinc_s, hinc_t, hmat⟩ := hM
  let edgeDst : Fin (n + 2) → Fin (n + 1) := fun e ↦
    if h : e.val ≤ i.val then ⟨e.val, by omega⟩ else ⟨e.val - 1, by omega⟩
  have hnoncross : ∀ e₁ e₂ : Fin (n + 2), e₁ ≠ e₂ → ∀ t : ℝ, 0 < t → t < 1 →
      (1 - t) * Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks e₁)).1 : Circle) : ℂ) +
          t * collarTargetAngle (n + 1) (edgeDst e₁) ≠
        (1 - t) * Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks e₂)).1 : Circle) : ℂ) +
          t * collarTargetAngle (n + 1) (edgeDst e₂) := by
    intro e₁ e₂ hne t ht0 ht1
    have hmono_dst : Monotone edgeDst := by
      intro a b hab
      dsimp [edgeDst]
      split_ifs with ha hb hb <;> rw [Fin.le_def] <;> simp at hab ⊢ <;> omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := hinc_t e₁ e₂ hlt
      have h2 : collarTargetAngle (n + 1) (edgeDst e₁) ≤ collarTargetAngle (n + 1) (edgeDst e₂) :=
        (collarTargetAngle_strictMono (n + 1)).monotone (hmono_dst hlt.le)
      nlinarith
    · have h1 := hinc_t e₂ e₁ hgt
      have h2 : collarTargetAngle (n + 1) (edgeDst e₂) ≤ collarTargetAngle (n + 1) (edgeDst e₁) :=
        (collarTargetAngle_strictMono (n + 1)).monotone (hmono_dst hgt.le)
      nlinarith
  refine hasCollarNetwork_of_attachSinkCollar N srcs snks θ_src θ_snk hsrc hsnk
    hsrc_surj hsnk_surj hinc_s hmat id edgeDst (fun _ ↦ ⟨1, zero_lt_one⟩)
    (fun j ↦ ⟨j, rfl⟩) hnoncross ?_
  ext r j
  simp only [colJoin_apply, Matrix.of_apply, Finset.sum_filter, id_eq, mul_one]
  split_ifs with hj_lt hj_eq
  · rw [Finset.sum_eq_single ⟨j.val, by omega⟩]
    · have hd : edgeDst ⟨j.val, by omega⟩ = j := by
        dsimp [edgeDst]; rw [dite_eq_left (by omega)]
      rw [ite_eq_left hd]
    · intro e _ hne
      have hd : edgeDst e ≠ j := by
        intro heq; apply hne
        dsimp [edgeDst] at heq
        split_ifs at heq with hle
        · have hv := congrArg Fin.val heq
          exact Fin.ext hv
        · have := congrArg Fin.val heq; simp at this; omega
      rw [ite_eq_right hd]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · let e₁ : Fin (n + 2) := ⟨i.val, by omega⟩
    let e₂ : Fin (n + 2) := ⟨i.val + 1, by omega⟩
    have he12 : e₁ ≠ e₂ := by intro h; have := congrArg Fin.val h; dsimp [e₁, e₂] at this; omega
    rw [← Finset.sum_subset (s₁ := {e₁, e₂}) (Finset.subset_univ _)]
    · rw [Finset.sum_pair he12]
      have hd1 : edgeDst e₁ = j := by
        dsimp [edgeDst, e₁]; rw [dite_eq_left le_rfl]; exact Fin.ext hj_eq.symm
      have hd2 : edgeDst e₂ = j := by
        dsimp [edgeDst, e₂]; rw [dite_eq_right (by omega)]; ext; simp [hj_eq]
      rw [ite_eq_left hd1, ite_eq_left hd2]
    · intro e _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have hd : edgeDst e ≠ j := by
        intro heq
        dsimp [edgeDst] at heq
        split_ifs at heq with hle
        · have hv := congrArg Fin.val heq
          simp only [hj_eq] at hv
          exact hnot.1 (Fin.ext hv)
        · have hv := congrArg Fin.val heq
          change e.val - 1 = j.val at hv
          rw [hj_eq] at hv
          exact hnot.2 (by apply Fin.ext; change e.val = i.val + 1; omega)
      rw [ite_eq_right hd]
  · rw [Finset.sum_eq_single ⟨j.val + 1, by omega⟩]
    · have hd : edgeDst ⟨j.val + 1, by omega⟩ = j := by
        dsimp [edgeDst]; rw [dite_eq_right (by omega)]
      rw [ite_eq_left hd]
    · intro e _ hne
      have hd : edgeDst e ≠ j := by
        intro heq; apply hne
        dsimp [edgeDst] at heq
        split_ifs at heq with hle
        · have := congrArg Fin.val heq; dsimp only at this; omega
        · have hv := congrArg Fin.val heq
          change e.val - 1 = j.val at hv
          apply Fin.ext; change e.val = j.val + 1; omega
      rw [ite_eq_right hd]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

end PositiveConstructionAndNetworks

end Papers.arxiv_2503_19275
