module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Schildbach, "Robust MPC for
   Large-scale Linear Systems", arXiv:2510.01794, https://arxiv.org/abs/2510.01794. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01794.DiscreteISS

import Papers.arxiv_2510_01794.InputToStateStability

/-!
# Parametric Hyper-Cube Systems and Large-Scale Non-Vacuity Witness

This module formalizes the parametric hyper-cube polyhedral model of Section 5
(`RMPCforLSLinear_vs.tex:565-619`) of Georg Schildbach, *Robust MPC for Large-scale Linear Systems*
(`arXiv:2510.01794v2`), together with a joint intended-domain non-vacuity witness on a $6$-state,
$3$-input system ($n = 6 > 5$, minimal deadbeat horizon $M = 2 = n / m$, prediction horizon
$N = 6 \ge n$):

1. **Parametric hyper-cube H-representations (`hypercubeMatrix`, `symmetricHypercubeSet`)**:
   constructs the half-space matrix $G = \begin{bmatrix} +I_n \\ -I_n \end{bmatrix}$ and
   symmetric hyper-cubes $\{x \in \mathbb{R}^n \mid \forall i,\ |x_i| \le r\}$, proving that
   they are compact convex polytopes (`Convex.IsPolytope`), contain $0$ in their interior whenever
   $0 < r$, and admit exact row-wise $\ell_1$-norm Pontryagin tightening
   $|u_i| \le r_u - r_d \sum_j |K_{i,j}|$.
2. **Dimensional lower bound on the deadbeat horizon**:
   proves `card_le_mul_of_reachableSubmoduleUpTo_eq_top` ($|n| \le M |m|$ whenever
   $\mathscr{R}_M(A, B) = \mathbb{R}^n$), establishing the minimal horizon ratio $M \ge n / m$
   used in Section 5, Table I.
3. **Large-scale $6$-state Section 5 system and joint theorem non-vacuity witness
   (`exists_largeScale_drmpc_joint_witness`)**:
   instantiates $A = I_6 + 0.01 \tilde{A}$ and $B = \tilde{B}$ on `Fin 6` and `Fin 3` ($n = 6 > 5$,
   above the conventional Robust MPC threshold of $5$ states), proves controllability with
   minimal deadbeat horizon `deadbeatHorizon A B hctrl = 2`, exhibits an explicit deadbeat gain
   sequence $K_0, K_1$ with $\Phi_0 \ne 0$, hyper-cube polytopes $\mathbb{X}, \mathbb{U},
   \mathbb{D}$, a smooth stage cost $\ell(x, u)$ satisfying Assumption 16, a non-zero initial
   state $x_0 \ne 0$ in $\mathcal{X}_6$, and existence of a DRMPC feedback law $\kappa$, and
   verifies simultaneously that recursive feasibility (Theorem 14), RPI invariance of
   $\mathcal{X}_6$, and input-to-state stability (Theorem 17) hold on this system.

## Main declarations

- `Papers.arxiv_2510_01794.hypercubeMatrix`,
  `Papers.arxiv_2510_01794.symmetricHypercubeSet`,
  `Papers.arxiv_2510_01794.mem_symmetricHypercubeSet_iff`,
  `Papers.arxiv_2510_01794.symmetricHypercubeSet_isPolytope`,
  `Papers.arxiv_2510_01794.zero_mem_interior_symmetricHypercubeSet`,
  `Papers.arxiv_2510_01794.mem_pontryaginDiff_symmetricHypercubeSet_iff`.
- `Papers.arxiv_2510_01794.card_le_mul_of_reachableSubmoduleUpTo_eq_top`.
- `Papers.arxiv_2510_01794.exists_largeScale_drmpc_joint_witness`.

## Source correspondence

In `RMPCforLSLinear_vs.tex` (`arXiv:2510.01794v2`):
- Section 5 (`RMPCforLSLinear_vs.tex:565-619`), hyper-cube H-representations
  $G^{(u)}, G^{(x)}, G^{(d)}$:
  `hypercubeMatrix`, `symmetricHypercubeSet`, `mem_symmetricHypercubeSet_iff`,
  `symmetricHypercubeSet_isPolytope`, `mem_pontryaginDiff_symmetricHypercubeSet_iff`.
- Section 5, Table I minimal deadbeat horizon scaling:
  `card_le_mul_of_reachableSubmoduleUpTo_eq_top`.
- Sections 1, 3, 4 & 5 ($n \ge 5$ large-scale regime, Theorem 14 at `RMPCforLSLinear_vs.tex:524` &
  Theorem 17 at `RMPCforLSLinear_vs.tex:553`): `exists_largeScale_drmpc_joint_witness`.

## Source notes

`RMPCforLSLinear_vs.tex:619` prints `M = m / n` as a minor typographical slip for `M = n / m`,
cf. `card_le_mul_of_reachableSubmoduleUpTo_eq_top`.
-/

public section

namespace Papers.arxiv_2510_01794

open scoped Matrix

/-! ### 1. Parametric hyper-cube H-representations -/

section HypercubePolytopes

/-- Half-space matrix $G = \begin{bmatrix} +I_n \\ -I_n \end{bmatrix}$ defining hyper-cubes in
`n → ℝ` (Section 5). -/
def hypercubeMatrix (n : Type*) [DecidableEq n] : Matrix (n ⊕ n) n ℝ :=
  Matrix.of fun r j ↦
    match r with
    | Sum.inl i => if i = j then 1 else 0
    | Sum.inr i => if i = j then -1 else 0

/-- Symmetric hyper-cube $\{x \in \mathbb{R}^n \mid \forall i,\ |x_i| \le r\}$ in
H-representation `Matrix.matrixPolyhedron (hypercubeMatrix n) (fun _ ↦ r)`. -/
def symmetricHypercubeSet {n : Type*} [Fintype n] [DecidableEq n] (r : ℝ) : Set (n → ℝ) :=
  Matrix.matrixPolyhedron (hypercubeMatrix n) (fun _ ↦ r)

/-- Membership in `symmetricHypercubeSet r` is equivalent to `|x i| ≤ r` for all `i : n`. -/
@[simp, grind =]
lemma mem_symmetricHypercubeSet_iff {n : Type*} [Fintype n] [DecidableEq n] {r : ℝ}
    {x : n → ℝ} :
    x ∈ symmetricHypercubeSet r ↔ ∀ i : n, |x i| ≤ r := by
  simp only [symmetricHypercubeSet, Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Matrix.mulVec,
    dotProduct, hypercubeMatrix, Matrix.of_apply, abs_le]
  constructor
  · intro h i
    have hpos : x i ≤ r := by simpa using h (Sum.inl i)
    have hneg : -x i ≤ r := by simpa using h (Sum.inr i)
    exact ⟨by linarith, hpos⟩
  · intro h row
    rcases row with i | i
    · simp [(h i).2]
    · simp; linarith [(h i).1]

/-- Every symmetric hyper-cube in `n → ℝ` is bounded. -/
lemma isBounded_symmetricHypercubeSet {n : Type*} [Fintype n] [DecidableEq n] (r : ℝ) :
    Bornology.IsBounded (symmetricHypercubeSet (n := n) r) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : n → ℝ)]
  refine ⟨max r 0, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_pi_le_iff (le_max_right r 0)]
  intro i
  simpa [Real.dist_eq] using (mem_symmetricHypercubeSet_iff.mp hx i).trans (le_max_left r 0)

/-- Every symmetric hyper-cube in `n → ℝ` is a compact polytope (`Convex.IsPolytope`). -/
theorem symmetricHypercubeSet_isPolytope {n : Type*} [Fintype n] [DecidableEq n] (r : ℝ) :
    Convex.IsPolytope (symmetricHypercubeSet (n := n) r) := by
  let e := Fintype.equivFin (n ⊕ n)
  let G : Matrix (Fin (Fintype.card (n ⊕ n))) n ℝ :=
    Matrix.of fun k j ↦ hypercubeMatrix n (e.symm k) j
  let h : Fin (Fintype.card (n ⊕ n)) → ℝ := fun _ ↦ r
  refine (isPolytope_iff_isConvexPolyhedron_and_isBounded _).mpr
    ⟨(isConvexPolyhedron_iff_exists_matrixPolyhedron _).mpr
      ⟨Fintype.card (n ⊕ n), G, h, ?_⟩, isBounded_symmetricHypercubeSet r⟩
  ext x
  simp only [symmetricHypercubeSet, Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Matrix.mulVec,
    dotProduct, G, h, Matrix.of_apply]
  exact ⟨fun hx k ↦ hx (e.symm k), fun hx row ↦ by simpa using hx (e row)⟩

/-- Whenever `0 < r`, the origin belongs to the interior of `symmetricHypercubeSet r`. -/
theorem zero_mem_interior_symmetricHypercubeSet {n : Type*} [Fintype n] [DecidableEq n]
    {r : ℝ} (hr : 0 < r) :
    (0 : n → ℝ) ∈ interior (symmetricHypercubeSet (n := n) r) := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨r, hr, fun x hx ↦ mem_symmetricHypercubeSet_iff.mpr fun i ↦ ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hr] at hx
  simpa [Real.dist_eq] using (hx i).le

/-- **Exact row-wise $\ell_1$-norm Pontryagin tightening of a hyper-cube**: for $0 \le r_d$,
$u \in \mathrm{symmetricHypercubeSet}\ r_u \ominus K (\mathrm{symmetricHypercubeSet}\ r_d)$ if
and only if $|u_i| \le r_u - r_d \sum_j |K_{i,j}|$ for every coordinate $i$. -/
theorem mem_pontryaginDiff_symmetricHypercubeSet_iff {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (K : Matrix m n ℝ) (r_u : ℝ) {r_d : ℝ} (hrd : 0 ≤ r_d)
    {u : m → ℝ} :
    u ∈ Set.pontryaginDiff (symmetricHypercubeSet r_u)
        (K.mulVec '' symmetricHypercubeSet r_d) ↔
      ∀ i : m, |u i| ≤ r_u - r_d * ∑ j : n, |K i j| := by
  simp only [Set.mem_pontryaginDiff_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, mem_symmetricHypercubeSet_iff, Pi.add_apply]
  constructor
  · intro h i
    let d : n → ℝ := fun j ↦ if 0 ≤ K i j then r_d else -r_d
    have hd : ∀ j : n, |d j| ≤ r_d := fun j ↦ by
      dsimp [d]; split_ifs <;> simp [abs_of_nonneg hrd]
    have hkd : (K *ᵥ d) i = r_d * ∑ j : n, |K i j| := by
      simp only [Matrix.mulVec, dotProduct, d, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hnonneg
      · rw [abs_of_nonneg hnonneg]; ring
      · rw [abs_of_neg (lt_of_not_ge hnonneg)]; ring
    have hneg_d : ∀ j : n, |(-d) j| ≤ r_d := fun j ↦ by
      rw [Pi.neg_apply, abs_neg]; exact hd j
    have hkd_neg : (K *ᵥ (-d)) i = -(r_d * ∑ j : n, |K i j|) := by
      rw [Matrix.mulVec_neg, Pi.neg_apply, hkd]
    have hi_pos := h d hd i
    have hi_neg := h (-d) hneg_d i
    rw [hkd, abs_le] at hi_pos
    rw [hkd_neg, abs_le] at hi_neg
    rw [abs_le]
    exact ⟨by linarith [hi_neg.1], by linarith [hi_pos.2]⟩
  · intro h d hd i
    have hkd_abs : |(K *ᵥ d) i| ≤ r_d * ∑ j : n, |K i j| := by
      calc |(K *ᵥ d) i|
          = |∑ j : n, K i j * d j| := rfl
        _ ≤ ∑ j : n, |K i j * d j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : n, |K i j| * |d j| := by simp [abs_mul]
        _ ≤ ∑ j : n, |K i j| * r_d :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hd j) (abs_nonneg _)
        _ = r_d * ∑ j : n, |K i j| := by rw [← Finset.sum_mul, mul_comm]
    have h1 := abs_le.mp (h i)
    have h2 := abs_le.mp hkd_abs
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

end HypercubePolytopes

/-! ### 2. Dimensional lower bound on the deadbeat horizon -/

section DimensionalLowerBound

/-- **Dimensional lower bound on the deadbeat horizon**: whenever the $M$-step reachable
submodule covers $\mathbb{R}^n$, we must have $|n| \le M \cdot |m|$ (i.e., $M \ge |n| / |m|$). -/
theorem card_le_mul_of_reachableSubmoduleUpTo_eq_top {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (M : ℕ)
    (hreach : Matrix.reachableSubmoduleUpTo A B M = ⊤) :
    Fintype.card n ≤ M * Fintype.card m := by
  have hsurj : Function.Surjective (controllabilityBlockMatrix A B M).mulVecLin :=
    (surjective_controllabilityBlockMatrix_iff A B M).mpr hreach
  have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
  simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin] at hle
  exact hle

end DimensionalLowerBound

/-! ### 3. Large-scale 6-state Section 5 system and joint theorem non-vacuity witness -/

section LargeScaleWitness

private noncomputable def lsMatA : Matrix (Fin 6) (Fin 6) ℝ :=
  1 + (1 / 100 : ℝ) • Matrix.of fun (i j : Fin 6) ↦
    if i.1 % 2 = 0 ∧ j.1 = i.1 + 1 then (1 : ℝ) else 0

private noncomputable def lsMatB : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun (i : Fin 6) (k : Fin 3) ↦
    if i.1 = 2 * k.1 + 1 then (1 : ℝ) else 0

private noncomputable def lsGainK : Fin 2 → Matrix (Fin 3) (Fin 6) ℝ
  | ⟨0, _⟩ =>
    Matrix.of fun (k : Fin 3) (j : Fin 6) ↦
      if j.1 = 2 * k.1 then (-100 : ℝ)
      else if j.1 = 2 * k.1 + 1 then (-2 : ℝ)
      else 0
  | ⟨1, _⟩ =>
    Matrix.of fun (k : Fin 3) (j : Fin 6) ↦
      if j.1 = 2 * k.1 then (100 : ℝ)
      else if j.1 = 2 * k.1 + 1 then (1 : ℝ)
      else 0

private lemma ext_fin6_even_odd {v w : Fin 6 → ℝ}
    (heven : ∀ k : Fin 3, v ⟨2 * k.1, by omega⟩ = w ⟨2 * k.1, by omega⟩)
    (hodd : ∀ k : Fin 3, v ⟨2 * k.1 + 1, by omega⟩ = w ⟨2 * k.1 + 1, by omega⟩) :
    v = w := by
  ext i
  rcases Nat.even_or_odd' i.1 with ⟨m, hm | hm⟩
  · have h : i = ⟨2 * m, by omega⟩ := Fin.ext hm
    rw [h]
    exact heven ⟨m, by omega⟩
  · have h : i = ⟨2 * m + 1, by omega⟩ := Fin.ext hm
    rw [h]
    exact hodd ⟨m, by omega⟩

private lemma lsMatA_mulVec_even (v : Fin 6 → ℝ) (k : Fin 3) :
    (lsMatA *ᵥ v) ⟨2 * k.1, by omega⟩ =
      v ⟨2 * k.1, by omega⟩ + (1 / 100 : ℝ) * v ⟨2 * k.1 + 1, by omega⟩ := by
  rw [lsMatA, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨2 * k.1 + 1, by omega⟩]
  · simp
  · intro j _ hj
    have hne : j.1 ≠ 2 * k.1 + 1 := fun h ↦ hj (Fin.ext h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma lsMatA_mulVec_odd (v : Fin 6 → ℝ) (k : Fin 3) :
    (lsMatA *ᵥ v) ⟨2 * k.1 + 1, by omega⟩ = v ⟨2 * k.1 + 1, by omega⟩ := by
  rw [lsMatA, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  have hzero :
      ((Matrix.of fun (i j : Fin 6) ↦
          if i.1 % 2 = 0 ∧ j.1 = i.1 + 1 then (1 : ℝ) else 0) *ᵥ v)
        ⟨2 * k.1 + 1, by omega⟩ = 0 := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp
  rw [hzero, mul_zero, add_zero]

private lemma lsMatB_mulVec_even (u : Fin 3 → ℝ) (k : Fin 3) :
    (lsMatB *ᵥ u) ⟨2 * k.1, by omega⟩ = 0 := by
  rw [lsMatB, Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : 2 * k.1 ≠ 2 * j.1 + 1 := by omega
  simp [hne]

private lemma lsMatB_mulVec_odd (u : Fin 3 → ℝ) (k : Fin 3) :
    (lsMatB *ᵥ u) ⟨2 * k.1 + 1, by omega⟩ = u k := by
  rw [lsMatB, Matrix.mulVec, dotProduct, Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    have hne : k.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma fin6_sum_pair_of_support (k : Fin 3) (f : Fin 6 → ℝ)
    (hf : ∀ j : Fin 6, j.1 ≠ 2 * k.1 → j.1 ≠ 2 * k.1 + 1 → f j = 0) :
    ∑ j : Fin 6, f j = f ⟨2 * k.1, by omega⟩ + f ⟨2 * k.1 + 1, by omega⟩ := by
  let p0 : Fin 6 := ⟨2 * k.1, by omega⟩
  let p1 : Fin 6 := ⟨2 * k.1 + 1, by omega⟩
  have hne : p0 ≠ p1 := fun h ↦ by
    have := congr_arg Fin.val h
    dsimp [p0, p1] at this
    omega
  rw [← Finset.sum_subset (Finset.subset_univ ({p0, p1} : Finset (Fin 6))), Finset.sum_pair hne]
  intro j _ hj
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  exact hf j (fun h ↦ hj.1 (Fin.ext h)) (fun h ↦ hj.2 (Fin.ext h))

private lemma lsGainK0_mulVec (v : Fin 6 → ℝ) (k : Fin 3) :
    (lsGainK ⟨0, by omega⟩ *ᵥ v) k =
      -100 * v ⟨2 * k.1, by omega⟩ - 2 * v ⟨2 * k.1 + 1, by omega⟩ := by
  rw [lsGainK, Matrix.mulVec, dotProduct, fin6_sum_pair_of_support k]
  · have h1 : 2 * k.1 + 1 ≠ 2 * k.1 := by omega
    simp only [Matrix.of_apply, ↓reduceIte, h1]
    ring
  · intro j hj0 hj1
    simp [hj0, hj1]

private lemma lsGainK1_mulVec (v : Fin 6 → ℝ) (k : Fin 3) :
    (lsGainK ⟨1, by omega⟩ *ᵥ v) k =
      100 * v ⟨2 * k.1, by omega⟩ + v ⟨2 * k.1 + 1, by omega⟩ := by
  rw [lsGainK, Matrix.mulVec, dotProduct, fin6_sum_pair_of_support k]
  · have h1 : 2 * k.1 + 1 ≠ 2 * k.1 := by omega
    simp only [Matrix.of_apply, ↓reduceIte, h1]
    ring
  · intro j hj0 hj1
    simp [hj0, hj1]

private lemma lsGainK0_row_abs_sum (k : Fin 3) :
    ∑ j : Fin 6, |lsGainK ⟨0, by omega⟩ k j| = 102 := by
  rw [fin6_sum_pair_of_support k]
  · have h1 : 2 * k.1 + 1 ≠ 2 * k.1 := by omega
    simp only [lsGainK, Matrix.of_apply, ↓reduceIte, h1]
    norm_num
  · intro j hj0 hj1
    simp [lsGainK, hj0, hj1]

private lemma lsGainK_isDeadbeat : IsDeadbeatGainSeq lsMatA lsMatB 2 lsGainK := by
  rw [isDeadbeatGainSeq_iff_controlTrajectory_eq_zero]
  intro d₀
  rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero]
  simp only [show (0 : ℕ) < 2 by omega, show (1 : ℕ) < 2 by omega, ↓reduceDIte]
  apply ext_fin6_even_odd <;> intro k
  · rw [Pi.add_apply, Pi.zero_apply, lsMatA_mulVec_even, lsMatB_mulVec_even, add_zero,
      Pi.add_apply, Pi.add_apply, lsMatA_mulVec_even, lsMatA_mulVec_odd,
      lsMatB_mulVec_even, lsMatB_mulVec_odd, lsGainK0_mulVec]
    ring
  · rw [Pi.add_apply, Pi.zero_apply, lsMatA_mulVec_odd, lsMatB_mulVec_odd,
      Pi.add_apply, lsMatA_mulVec_odd, lsMatB_mulVec_odd, lsGainK0_mulVec, lsGainK1_mulVec]
    ring

private lemma lsMat_reachable_two : Matrix.reachableSubmoduleUpTo lsMatA lsMatB 2 = ⊤ := by
  rw [← surjective_controllabilityBlockMatrix_iff]
  intro y
  let v : Fin 2 × Fin 3 → ℝ := fun p ↦
    if p.1.1 = 0 then 100 * y ⟨2 * p.2.1, by omega⟩
    else y ⟨2 * p.2.1 + 1, by omega⟩ - 100 * y ⟨2 * p.2.1, by omega⟩
  refine ⟨v, ?_⟩
  change controllabilityBlockMatrix lsMatA lsMatB 2 *ᵥ v = y
  rw [controllabilityBlockMatrix_mulVec, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.reduceSub, pow_one, pow_zero,
    ← Matrix.mulVec_mulVec, Matrix.one_mulVec]
  apply ext_fin6_even_odd <;> intro k
  · rw [Pi.add_apply, lsMatA_mulVec_even, lsMatB_mulVec_even, lsMatB_mulVec_odd,
      lsMatB_mulVec_even]
    dsimp [v]
    ring
  · rw [Pi.add_apply, lsMatA_mulVec_odd, lsMatB_mulVec_odd, lsMatB_mulVec_odd]
    dsimp [v]
    ring

private lemma lsMat_controllable : Matrix.IsControllable lsMatA lsMatB := by
  rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, Fintype.card_fin]
  exact eq_top_iff.mpr
    (lsMat_reachable_two ▸ Matrix.reachableSubmoduleUpTo_mono lsMatA lsMatB (by omega : 2 ≤ 6))

private lemma lsMat_deadbeatHorizon :
    deadbeatHorizon lsMatA lsMatB lsMat_controllable = 2 := by
  apply le_antisymm
  · apply deadbeatHorizon_le_of_rank_eq_card
    rw [rank_controllabilityBlockMatrix_eq_card_iff]
    exact lsMat_reachable_two
  · by_contra hlt
    have hle1 : deadbeatHorizon lsMatA lsMatB lsMat_controllable ≤ 1 := by omega
    have htop1 : Matrix.reachableSubmoduleUpTo lsMatA lsMatB 1 = ⊤ :=
      eq_top_iff.mpr
        ((reachableSubmoduleUpTo_deadbeatHorizon lsMatA lsMatB lsMat_controllable) ▸
          Matrix.reachableSubmoduleUpTo_mono lsMatA lsMatB hle1)
    have hcard := card_le_mul_of_reachableSubmoduleUpTo_eq_top lsMatA lsMatB 1 htop1
    simp at hcard

private noncomputable def lsStageCost (x : Fin 6 → ℝ) (u : Fin 3 → ℝ) : ℝ :=
  ‖x‖ ^ 2 * (1 + ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2))

private lemma lsStageCost_bounds (𝕏 : Set (Fin 6 → ℝ)) (𝕌 : Set (Fin 3 → ℝ)) :
    HasStageCostBounds 𝕏 𝕌 lsStageCost (fun r ↦ r ^ 2) (fun r ↦ 2 * r ^ 2) := by
  refine ⟨ODE.isClassKInf_pow two_ne_zero,
    (ODE.isClassKInf_pow two_ne_zero).const_mul zero_lt_two, fun x _ u _ ↦ ?_⟩
  have hu0 : 0 ≤ ‖u‖ ^ 2 := sq_nonneg ‖u‖
  have hx0 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
  have hfrac0 : 0 ≤ ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2) := div_nonneg hu0 (by linarith)
  have hfrac1 : ‖u‖ ^ 2 / (1 + ‖u‖ ^ 2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  dsimp [lsStageCost]
  constructor <;> nlinarith

private lemma lsStageCost_continuous : Continuous (Function.uncurry lsStageCost) := by
  unfold Function.uncurry lsStageCost
  fun_prop (disch := intro p; positivity)

/-- **Joint intended-domain non-vacuity theorem (Section 5 large-scale instance)**:
there exists a $6$-state, $3$-input controllable discrete-time linear system $(A, B)$ of the
Section 5 form $A = I_6 + 0.01 \tilde{A}$ ($n = 6 > 5$), with minimal deadbeat horizon
`deadbeatHorizon A B hctrl = 2 = n / m`, prediction horizon $N = 6 \ge n$, symmetric hyper-cube
polytopes $\mathbb{X}, \mathbb{U}, \mathbb{D}$ (`Convex.IsPolytope`), and smooth stage cost
$\ell$ satisfying all hypotheses of Theorem 14 (`drmpc_recursive_feasibility`,
`isFeedbackRPISet_drmpcFeasibleSet`) and Theorem 17 (`isDiscreteISSOn_drmpc_of_isPolytope`),
together with a non-zero feasible initial state $x_0 \ne 0$ in $\mathcal{X}_6$ and an explicit
existence witness for a DRMPC feedback law $\kappa$. -/
theorem exists_largeScale_drmpc_joint_witness :
    ∃ (A : Matrix (Fin 6) (Fin 6) ℝ) (B : Matrix (Fin 6) (Fin 3) ℝ)
      (hctrl : Matrix.IsControllable A B)
      (K : Fin 2 → Matrix (Fin 3) (Fin 6) ℝ)
      (𝕏 𝔻 : Set (Fin 6 → ℝ)) (𝕌 : Set (Fin 3 → ℝ))
      (ℓ : (Fin 6 → ℝ) → (Fin 3 → ℝ) → ℝ) (ε₁ ε₂ : ℝ → ℝ)
      (x₀ : Fin 6 → ℝ),
      deadbeatHorizon A B hctrl = 2 ∧
        IsDeadbeatGainSeq A B 2 K ∧
        Convex.IsPolytope 𝕏 ∧ Convex.IsPolytope 𝕌 ∧ Convex.IsPolytope 𝔻 ∧
        (0 : Fin 6 → ℝ) ∈ 𝔻 ∧
        (0 : Fin 6 → ℝ) ∈ interior (tightenedStateSet 𝕏 𝔻 A B K 2) ∧
        (0 : Fin 3 → ℝ) ∈ interior (tightenedInputSet 𝕌 𝔻 K 2) ∧
        HasStageCostBounds 𝕏 𝕌 ℓ ε₁ ε₂ ∧
        Continuous (Function.uncurry ℓ) ∧
        x₀ ≠ 0 ∧
        x₀ ∈ drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K 6 ∧
        (∃ κ : (Fin 6 → ℝ) → (Fin 3 → ℝ), IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K 6 ℓ κ) ∧
        ∀ κ : (Fin 6 → ℝ) → (Fin 3 → ℝ),
          IsDRMPCFeedbackLaw A B 𝕏 𝕌 𝔻 K 6 ℓ κ →
          IsFeedbackRPISet A B κ 𝕏 𝕌 𝔻 (drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K 6) ∧
            IsDiscreteISSOn A B κ 𝕏 𝕌 𝔻 (drmpcFeasibleSet A B 𝕏 𝕌 𝔻 K 6) := by
  let 𝕏 := symmetricHypercubeSet (n := Fin 6) 100
  let 𝕌 := symmetricHypercubeSet (n := Fin 3) 10
  let 𝔻 := symmetricHypercubeSet (n := Fin 6) (1 / 50)
  let x₀ : Fin 6 → ℝ := ![1 / 20, 0, 0, 0, 0, 0]
  have hX_poly : Convex.IsPolytope 𝕏 := symmetricHypercubeSet_isPolytope 100
  have hU_poly : Convex.IsPolytope 𝕌 := symmetricHypercubeSet_isPolytope 10
  have hD_poly : Convex.IsPolytope 𝔻 := symmetricHypercubeSet_isPolytope (1 / 50)
  have h0D : (0 : Fin 6 → ℝ) ∈ 𝔻 :=
    mem_symmetricHypercubeSet_iff.mpr fun _ ↦ by norm_num
  have hU1_sup :
      symmetricHypercubeSet (n := Fin 3) (796 / 100) ⊆
        tightenedInputSet 𝕌 𝔻 lsGainK 1 := by
    intro u hu
    rw [tightenedInputSet_succ_of_lt 𝕌 𝔻 lsGainK (by omega : 0 < 2), tightenedInputSet_zero,
      mem_pontryaginDiff_symmetricHypercubeSet_iff (lsGainK ⟨0, by omega⟩) 10 (by norm_num)]
    intro i
    have hui := mem_symmetricHypercubeSet_iff.mp hu i
    rw [lsGainK0_row_abs_sum i]
    linarith
  have hU2_sup :
      symmetricHypercubeSet (n := Fin 3) (594 / 100) ⊆
        tightenedInputSet 𝕌 𝔻 lsGainK 2 := by
    intro u hu
    rw [tightenedInputSet_succ_of_lt 𝕌 𝔻 lsGainK (by omega : 1 < 2), Set.mem_pontryaginDiff_iff]
    rintro _ ⟨d, hd, rfl⟩
    apply hU1_sup
    rw [mem_symmetricHypercubeSet_iff]
    intro i
    have hui := mem_symmetricHypercubeSet_iff.mp hu i
    have hd0 := mem_symmetricHypercubeSet_iff.mp hd ⟨2 * i.1, by omega⟩
    have hd1 := mem_symmetricHypercubeSet_iff.mp hd ⟨2 * i.1 + 1, by omega⟩
    rw [Pi.add_apply, lsGainK1_mulVec]
    have htri1 := abs_add_le (u i) (100 * d ⟨2 * i.1, by omega⟩ + d ⟨2 * i.1 + 1, by omega⟩)
    have htri2 := abs_add_le (100 * d ⟨2 * i.1, by omega⟩) (d ⟨2 * i.1 + 1, by omega⟩)
    rw [abs_mul] at htri2
    norm_num at htri2
    linarith
  have hX1_sup :
      symmetricHypercubeSet (n := Fin 6) (9998 / 100) ⊆
        tightenedStateSet 𝕏 𝔻 lsMatA lsMatB lsGainK 1 := by
    intro x hx
    rw [tightenedStateSet_one, Set.mem_pontryaginDiff_iff]
    intro d hd
    rw [mem_symmetricHypercubeSet_iff]
    intro i
    rw [Pi.add_apply]
    have hxi := mem_symmetricHypercubeSet_iff.mp hx i
    have hdi := mem_symmetricHypercubeSet_iff.mp hd i
    have htri : |x i + d i| ≤ |x i| + |d i| := abs_add_le _ _
    linarith
  have hX2_sup :
      symmetricHypercubeSet (n := Fin 6) (9796 / 100) ⊆
        tightenedStateSet 𝕏 𝔻 lsMatA lsMatB lsGainK 2 := by
    intro x hx
    rw [tightenedStateSet_succ_succ_of_lt 𝕏 𝔻 lsMatA lsMatB lsGainK (by omega : 0 < 2 - 1),
      Set.mem_pontryaginDiff_iff]
    rintro _ ⟨d, hd, rfl⟩
    apply hX1_sup
    rw [mem_symmetricHypercubeSet_iff]
    intro i
    have hxi := mem_symmetricHypercubeSet_iff.mp hx i
    have hdi := mem_symmetricHypercubeSet_iff.mp hd
    have hPhi0 : auxSensMatrix lsMatA lsMatB lsGainK ⟨0, by omega⟩ =
        lsMatA + lsMatB * lsGainK ⟨0, by omega⟩ := auxSensMatrix_zero lsMatA lsMatB lsGainK _
    rw [Pi.add_apply, hPhi0]
    have htri : |x i + ((lsMatA + lsMatB * lsGainK ⟨0, by omega⟩) *ᵥ d) i| ≤
        |x i| + |((lsMatA + lsMatB * lsGainK ⟨0, by omega⟩) *ᵥ d) i| := abs_add_le _ _
    have hrow : |((lsMatA + lsMatB * lsGainK ⟨0, by omega⟩) *ᵥ d) i| ≤ 101 * (1 / 50) := by
      rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Pi.add_apply]
      rcases Nat.even_or_odd' i.1 with ⟨m, hm | hm⟩
      · have hi : i = ⟨2 * m, by omega⟩ := Fin.ext hm
        let k : Fin 3 := ⟨m, by omega⟩
        have hd0 := hdi ⟨2 * k.1, by omega⟩
        have hd1 := hdi ⟨2 * k.1 + 1, by omega⟩
        rw [hi, show (⟨2 * m, by omega⟩ : Fin 6) = ⟨2 * k.1, by omega⟩ from rfl,
          lsMatA_mulVec_even, lsMatB_mulVec_even, add_zero]
        have t1 := abs_add_le (d ⟨2 * k.1, by omega⟩)
          ((1 / 100 : ℝ) * d ⟨2 * k.1 + 1, by omega⟩)
        rw [abs_mul] at t1
        norm_num at t1
        linarith
      · have hi : i = ⟨2 * m + 1, by omega⟩ := Fin.ext hm
        let k : Fin 3 := ⟨m, by omega⟩
        have hd0 := hdi ⟨2 * k.1, by omega⟩
        have hd1 := hdi ⟨2 * k.1 + 1, by omega⟩
        rw [hi, show (⟨2 * m + 1, by omega⟩ : Fin 6) = ⟨2 * k.1 + 1, by omega⟩ from rfl,
          lsMatA_mulVec_odd, lsMatB_mulVec_odd, lsGainK0_mulVec]
        have hrew : d ⟨2 * k.1 + 1, by omega⟩ +
            (-100 * d ⟨2 * k.1, by omega⟩ - 2 * d ⟨2 * k.1 + 1, by omega⟩) =
            -(100 * d ⟨2 * k.1, by omega⟩) + -d ⟨2 * k.1 + 1, by omega⟩ := by ring
        rw [hrew]
        have t1 := abs_add_le (-(100 * d ⟨2 * k.1, by omega⟩)) (-d ⟨2 * k.1 + 1, by omega⟩)
        rw [abs_neg, abs_neg, abs_mul] at t1
        norm_num at t1
        linarith
    linarith
  have h0X_int : (0 : Fin 6 → ℝ) ∈ interior (tightenedStateSet 𝕏 𝔻 lsMatA lsMatB lsGainK 2) :=
    interior_mono hX2_sup (zero_mem_interior_symmetricHypercubeSet (by norm_num))
  have h0U_int : (0 : Fin 3 → ℝ) ∈ interior (tightenedInputSet 𝕌 𝔻 lsGainK 2) :=
    interior_mono hU2_sup (zero_mem_interior_symmetricHypercubeSet (by norm_num))
  have h0U : (0 : Fin 3 → ℝ) ∈ tightenedInputSet 𝕌 𝔻 lsGainK 2 := mem_of_mem_nhds
    (mem_interior_iff_mem_nhds.mp h0U_int)
  have hx₀_ne : x₀ ≠ 0 := by
    intro hzero
    have h0 := congr_fun hzero 0
    simp [x₀] at h0
  let u₀ : Fin 6 → Fin 3 → ℝ := fun j ↦
    if j.1 = 0 then ![-5, 0, 0]
    else if j.1 = 1 then ![5, 0, 0]
    else 0
  have htraj1 : Matrix.controlTrajectory lsMatA lsMatB x₀ (extendInputZero u₀) 1 =
      ![1 / 20, -5, 0, 0, 0, 0] := by
    rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_zero,
      extendInputZero_of_lt u₀ (by omega : 0 < 6)]
    apply ext_fin6_even_odd <;> intro k
    · rw [Pi.add_apply, lsMatA_mulVec_even, lsMatB_mulVec_even, add_zero]
      fin_cases k <;> simp [x₀]
    · rw [Pi.add_apply, lsMatA_mulVec_odd, lsMatB_mulVec_odd]
      fin_cases k <;> simp [x₀, u₀]
  have htraj2 : Matrix.controlTrajectory lsMatA lsMatB x₀ (extendInputZero u₀) 2 = 0 := by
    rw [Matrix.controlTrajectory_succ, htraj1,
      extendInputZero_of_lt u₀ (by omega : 1 < 6)]
    apply ext_fin6_even_odd <;> intro k
    · rw [Pi.add_apply, Pi.zero_apply, lsMatA_mulVec_even, lsMatB_mulVec_even, add_zero]
      fin_cases k <;> simp; norm_num
    · rw [Pi.add_apply, Pi.zero_apply, lsMatA_mulVec_odd, lsMatB_mulVec_odd]
      fin_cases k <;> simp [u₀]
  have htraj_ge2 : ∀ j : ℕ, 2 ≤ j →
      Matrix.controlTrajectory lsMatA lsMatB x₀ (extendInputZero u₀) j = 0 := by
    intro j hj
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
    clear hj
    induction r with
    | zero => simpa using htraj2
    | succ r ih =>
      rw [Nat.add_succ, Matrix.controlTrajectory_succ, ih]
      have hext_zero : extendInputZero u₀ (2 + r) = 0 := by
        rw [extendInputZero_def]
        split_ifs with hlt
        · simp [u₀, show 2 + r ≠ 1 by omega]
        · rfl
      rw [hext_zero, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
  have hx₀_XN : x₀ ∈ drmpcFeasibleSet lsMatA lsMatB 𝕏 𝕌 𝔻 lsGainK 6 := by
    refine ⟨mem_symmetricHypercubeSet_iff.mpr fun i ↦ ?_, u₀, fun j ↦ ?_, fun j ↦ ?_,
      htraj_ge2 6 (by omega)⟩
    · fin_cases i <;> simp [x₀]; norm_num
    · rcases eq_or_ne j.1 0 with hj0 | hj0
      · rw [hj0, tightenedInputSet_zero, mem_symmetricHypercubeSet_iff]
        intro i
        have hu0 : u₀ j = ![-5, 0, 0] := by simp only [u₀, hj0, ↓reduceIte]
        rw [hu0]
        fin_cases i <;> simp; norm_num
      · rcases eq_or_ne j.1 1 with hj1 | hj1
        · rw [hj1]
          apply hU1_sup
          rw [mem_symmetricHypercubeSet_iff]
          intro i
          have hu1 : u₀ j = ![5, 0, 0] := by simp only [u₀, hj1, one_ne_zero, ↓reduceIte]
          rw [hu1]
          fin_cases i <;> simp <;> norm_num
        · rw [tightenedInputSet_of_ge 𝕌 𝔻 lsGainK (by omega : 2 ≤ j.1)]
          have hu_zero : u₀ j = 0 := by simp only [u₀, hj0, hj1, ↓reduceIte]
          rw [hu_zero]
          exact h0U
    · rcases eq_or_ne j.1 0 with hj0 | hj0
      · rw [hj0, zero_add, htraj1]
        apply hX1_sup
        rw [mem_symmetricHypercubeSet_iff]
        intro i; fin_cases i <;> simp <;> norm_num
      · rw [htraj_ge2 (j.1 + 1) (by omega),
          tightenedStateSet_of_ge 𝕏 𝔻 lsMatA lsMatB lsGainK (by omega) (by omega)]
        exact interior_subset h0X_int
  have hex_κ : ∃ κ : (Fin 6 → ℝ) → (Fin 3 → ℝ),
      IsDRMPCFeedbackLaw lsMatA lsMatB 𝕏 𝕌 𝔻 lsGainK 6 lsStageCost κ :=
    exists_isDRMPCFeedbackLaw lsMatA lsMatB (isConvexPolyhedron_of_isPolytope hX_poly).isClosed
      hU_poly.isCompact h0D lsGainK 6 lsStageCost_continuous.continuousOn
  refine ⟨lsMatA, lsMatB, lsMat_controllable, lsGainK, 𝕏, 𝔻, 𝕌, lsStageCost,
    fun r ↦ r ^ 2, fun r ↦ 2 * r ^ 2, x₀,
    lsMat_deadbeatHorizon, lsGainK_isDeadbeat,
    hX_poly, hU_poly, hD_poly,
    h0D, h0X_int, h0U_int,
    lsStageCost_bounds 𝕏 𝕌, lsStageCost_continuous,
    hx₀_ne, hx₀_XN, hex_κ, fun κ hκ ↦ ?_⟩
  exact ⟨isFeedbackRPISet_drmpcFeasibleSet lsGainK_isDeadbeat (by omega) (by omega) h0D h0U hκ,
    isDiscreteISSOn_drmpc_of_isPolytope hX_poly hU_poly hD_poly lsGainK_isDeadbeat
      (by omega) (by omega) h0D h0U (lsStageCost_bounds 𝕏 𝕌)
      lsStageCost_continuous.continuousOn hκ⟩

end LargeScaleWitness

end Papers.arxiv_2510_01794
