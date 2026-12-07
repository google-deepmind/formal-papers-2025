module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chihiro Oguri, Mao Shinoda, "On the
   stability of the penalty function for the $\mathbb{Z}^2$-hard square shift", arXiv:2503.06958
   (v3), https://arxiv.org/abs/2503.06958v3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.MetricSpace.PiNat

/-!
# $\mathbb{Z}^2$ Lattice Geometry and Full-Shift Metric for Nearest-Neighbor SFTs

This module formalizes the $\mathbb{Z}^2$ lattice geometry and full-shift metric of Section 2
(Settings) of Chihiro Oguri and Mao Shinoda, *On the stability of the penalty function for a
nearest-neighbor $\mathbb{Z}^2$ subshift of finite type with the single-site fillability*
(`arXiv:2503.06958v3`):

* $\mathbb{Z}^2$ lattice geometry: the origin $\boldsymbol{0} = (0,0)$ (`origin`, `origin_def`),
  standard basis vectors $e_1 = (1,0)$ (`e₁`, `e₁_def`) and $e_2 = (0,1)$ (`e₂`, `e₂_def`),
  the $\ell^1$-norm $|\boldsymbol{u}| = |u_1| + |u_2|$ (`l1Norm`), the $\ell^\infty$-norm
  $\|\boldsymbol{u}\|_\infty = \max(|u_1|, |u_2|)$ (`infNorm`), adjacency
  $|\boldsymbol{u} - \boldsymbol{v}| = 1$ (`IsAdjacent`), the boundary $\partial S$ of a subset
  $S \subset \mathbb{Z}^2$ (`latticeBoundary`, `setBoundary`), the box
  $\Lambda_n = [-n,n] \times [-n,n]$ (`box`) of cardinality $\lambda_n = (2n+1)^2$ (`card_box`),
  and the concentric shells $\Lambda_i \setminus \Lambda_{i-1}$ (`shell`).
* The $\mathbb{Z}^2$ full shift $\mathcal{A}^{\mathbb{Z}^2}$ equipped with the product topology
  and the compatible ultrametric $d(\underline{x}, \underline{y}) = 2^{-i}$ (`shiftDist`,
  `firstDiffRadius`, `isOpen_iff_shiftDist`, `fullShiftMetricSpace`) where
  $i = \inf\{\|\boldsymbol{u}\|_\infty : x_{\boldsymbol{u}} \neq y_{\boldsymbol{u}}\}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2503_06958

open Filter Function Set SymbolicDynamics SymbolicDynamics.FullShift Topology
open scoped ENNReal NNReal

/-! ### 1. $\mathbb{Z}^2$ Lattice Geometry, Boxes $\Lambda_n$, and Boundaries $\partial S$ -/

/-- The origin $\boldsymbol{0} = (0, 0) \in \mathbb{Z}^2$ (Section 2, p. 2). -/
@[expose] def origin : ℤ × ℤ := (0, 0)

theorem origin_def : origin = (0, 0) := by rfl

theorem origin_fst : origin.1 = 0 := by rfl
theorem origin_snd : origin.2 = 0 := by rfl
@[simp] theorem origin_eq_zero : origin = (0 : ℤ × ℤ) := by rfl

/-- The first standard basis vector $e_1 = (1, 0) \in \mathbb{Z}^2$. -/
@[expose] def e₁ : ℤ × ℤ := (1, 0)

theorem e₁_def : e₁ = (1, 0) := by rfl

@[simp] theorem e₁_fst : e₁.1 = 1 := by rfl
@[simp] theorem e₁_snd : e₁.2 = 0 := by rfl

/-- The second standard basis vector $e_2 = (0, 1) \in \mathbb{Z}^2$. -/
@[expose] def e₂ : ℤ × ℤ := (0, 1)

theorem e₂_def : e₂ = (0, 1) := by rfl

@[simp] theorem e₂_fst : e₂.1 = 0 := by rfl
@[simp] theorem e₂_snd : e₂.2 = 1 := by rfl

/-- The $\ell^1$-norm $|\boldsymbol{u}| = |u_1| + |u_2|$ on $\mathbb{Z}^2$ (Section 2, p. 2). -/
def l1Norm (u : ℤ × ℤ) : ℕ := u.1.natAbs + u.2.natAbs

theorem l1Norm_def (u : ℤ × ℤ) : l1Norm u = u.1.natAbs + u.2.natAbs := by rfl

@[simp] theorem l1Norm_apply (u : ℤ × ℤ) : l1Norm u = u.1.natAbs + u.2.natAbs := by rfl

theorem l1Norm_zero : l1Norm (0 : ℤ × ℤ) = 0 := by rfl

theorem l1Norm_neg (u : ℤ × ℤ) : l1Norm (-u) = l1Norm u := by
  simp [l1Norm]

theorem l1Norm_sub_comm (u v : ℤ × ℤ) : l1Norm (u - v) = l1Norm (v - u) := by
  rw [← neg_sub, l1Norm_neg]

/-- The $\ell^\infty$-norm $\|\boldsymbol{u}\|_\infty = \max(|u_1|, |u_2|)$ on $\mathbb{Z}^2$
(Section 2, p. 3). -/
def infNorm (u : ℤ × ℤ) : ℕ := max u.1.natAbs u.2.natAbs

theorem infNorm_def (u : ℤ × ℤ) : infNorm u = max u.1.natAbs u.2.natAbs := by rfl

@[simp] theorem infNorm_apply (u : ℤ × ℤ) : infNorm u = max u.1.natAbs u.2.natAbs := by rfl

theorem infNorm_zero : infNorm (0 : ℤ × ℤ) = 0 := by rfl

theorem infNorm_neg (u : ℤ × ℤ) : infNorm (-u) = infNorm u := by
  simp [infNorm]

theorem infNorm_sub_comm (u v : ℤ × ℤ) : infNorm (u - v) = infNorm (v - u) := by
  rw [← neg_sub, infNorm_neg]

theorem infNorm_eq_zero_iff {u : ℤ × ℤ} : infNorm u = 0 ↔ u = 0 := by
  rcases u with ⟨u₁, u₂⟩
  simp [infNorm, Prod.ext_iff]

theorem infNorm_add_le (u v : ℤ × ℤ) : infNorm (u + v) ≤ infNorm u + infNorm v := by
  simp only [infNorm, max_le_iff]
  constructor
  · exact (Int.natAbs_add_le u.1 v.1).trans (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (Int.natAbs_add_le u.2 v.2).trans (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem infNorm_le_l1Norm (u : ℤ × ℤ) : infNorm u ≤ l1Norm u := by
  simp only [infNorm, l1Norm, max_le_iff]
  exact ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩

/-- Two sites $\boldsymbol{u}, \boldsymbol{v} \in \mathbb{Z}^2$ are adjacent if
$|\boldsymbol{u} - \boldsymbol{v}| = 1$ (Section 2, p. 2). -/
def IsAdjacent (u v : ℤ × ℤ) : Prop := l1Norm (u - v) = 1

theorem isAdjacent_def (u v : ℤ × ℤ) : IsAdjacent u v = (l1Norm (u - v) = 1) := by rfl

@[simp] theorem isAdjacent_iff {u v : ℤ × ℤ} : IsAdjacent u v ↔ l1Norm (u - v) = 1 := by rfl

theorem IsAdjacent.symm {u v : ℤ × ℤ} (h : IsAdjacent u v) : IsAdjacent v u := by
  rwa [isAdjacent_iff, l1Norm_sub_comm]

theorem isAdjacent_comm (u v : ℤ × ℤ) : IsAdjacent u v ↔ IsAdjacent v u :=
  ⟨IsAdjacent.symm, IsAdjacent.symm⟩

theorem IsAdjacent.ne {u v : ℤ × ℤ} (h : IsAdjacent u v) : u ≠ v := by
  rintro rfl
  simp [IsAdjacent] at h

/-- The 4 nearest neighbors $\{\boldsymbol{u} + e_1, \boldsymbol{u} - e_1, \boldsymbol{u} + e_2,
\boldsymbol{u} - e_2\}$ of a site $\boldsymbol{u} \in \mathbb{Z}^2$. -/
def neighbors (u : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {u + e₁, u - e₁, u + e₂, u - e₂}

theorem neighbors_def (u : ℤ × ℤ) :
    neighbors u = {u + e₁, u - e₁, u + e₂, u - e₂} := by rfl

@[simp] theorem mem_neighbors_iff {u v : ℤ × ℤ} :
    v ∈ neighbors u ↔ IsAdjacent u v := by
  rcases u with ⟨u₁, u₂⟩
  rcases v with ⟨v₁, v₂⟩
  simp only [neighbors, e₁, e₂, Finset.mem_insert, Finset.mem_singleton, Prod.mk_add_mk,
    Prod.mk_sub_mk, add_zero, sub_zero, Prod.mk.injEq, isAdjacent_iff, l1Norm_apply]
  omega

theorem notMem_neighbors_self (u : ℤ × ℤ) : u ∉ neighbors u := by
  rw [mem_neighbors_iff]
  intro h
  exact h.ne rfl

theorem card_neighbors (u : ℤ × ℤ) : (neighbors u).card = 4 := by
  rcases u with ⟨u₁, u₂⟩
  rw [neighbors]
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [e₂]; omega
  · simp [e₁, e₂]
  · simp [e₁, e₂]; omega

/-- The boundary $\partial S$ of a finite set $S \subset \mathbb{Z}^2$ is the set of
$\boldsymbol{v} \in \mathbb{Z}^2 \setminus S$ adjacent to some element of $S$
(Section 2, p. 2). -/
def latticeBoundary (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  (S.biUnion neighbors) \ S

theorem latticeBoundary_def (S : Finset (ℤ × ℤ)) :
    latticeBoundary S = (S.biUnion neighbors) \ S := by rfl

@[simp] theorem mem_latticeBoundary_iff {S : Finset (ℤ × ℤ)} {v : ℤ × ℤ} :
    v ∈ latticeBoundary S ↔ v ∉ S ∧ ∃ u ∈ S, IsAdjacent u v := by
  simp [latticeBoundary, and_comm]

@[simp] theorem latticeBoundary_singleton (u : ℤ × ℤ) :
    latticeBoundary {u} = neighbors u := by
  ext v
  simp only [mem_latticeBoundary_iff, Finset.mem_singleton, exists_eq_left, mem_neighbors_iff]
  exact ⟨And.right, fun h => ⟨h.symm.ne, h⟩⟩

/-- The set-level boundary $\partial S$ of an arbitrary subset $S \subset \mathbb{Z}^2$. -/
def setBoundary (S : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {v | v ∉ S ∧ ∃ u ∈ S, IsAdjacent u v}

theorem setBoundary_def (S : Set (ℤ × ℤ)) :
    setBoundary S = {v | v ∉ S ∧ ∃ u ∈ S, IsAdjacent u v} := by rfl

@[simp] theorem mem_setBoundary_iff {S : Set (ℤ × ℤ)} {v : ℤ × ℤ} :
    v ∈ setBoundary S ↔ v ∉ S ∧ ∃ u ∈ S, IsAdjacent u v := by rfl

@[simp] theorem coe_latticeBoundary (S : Finset (ℤ × ℤ)) :
    (latticeBoundary S : Set (ℤ × ℤ)) = setBoundary (S : Set (ℤ × ℤ)) := by
  ext v
  simp

/-- The integer interval $[a, b] = \{a, a+1, \ldots, b\} \subset \mathbb{Z}$ (Section 2, p. 2). -/
def intInterval (a b : ℤ) : Finset ℤ := Finset.Icc a b

theorem intInterval_def (a b : ℤ) : intInterval a b = Finset.Icc a b := by rfl

@[simp] theorem mem_intInterval_iff {a b x : ℤ} :
    x ∈ intInterval a b ↔ a ≤ x ∧ x ≤ b := Finset.mem_Icc

/-- The box $\Lambda_n = [-n, n] \times [-n, n] \subset \mathbb{Z}^2$ of size $n \ge 0$
(Section 2, p. 2). -/
def box (n : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)

theorem box_def (n : ℕ) :
    box n = Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ) := by rfl

@[simp] theorem mem_box_iff {n : ℕ} {u : ℤ × ℤ} :
    u ∈ box n ↔ infNorm u ≤ n := by
  rcases u with ⟨u₁, u₂⟩
  simp only [box, Finset.mem_product, Finset.mem_Icc, infNorm_apply, max_le_iff]
  omega

@[simp] theorem box_zero : box 0 = {origin} := by
  ext ⟨u₁, u₂⟩
  simp only [mem_box_iff, infNorm_apply, Nat.le_zero, max_eq_zero, Int.natAbs_eq_zero,
    Finset.mem_singleton, origin, Prod.mk.injEq]

theorem origin_mem_box (n : ℕ) : origin ∈ box n := by
  simp [origin]

theorem box_mono {m n : ℕ} (h : m ≤ n) : box m ⊆ box n := by
  intro u hu
  rw [mem_box_iff] at hu ⊢
  exact hu.trans h

/-- The cardinality of $\Lambda_n$ is $\lambda_n = \#\Lambda_n = (2n + 1)^2$
(Section 2, p. 2). -/
@[simp] theorem card_box (n : ℕ) : (box n).card = (2 * n + 1) ^ 2 := by
  rw [box, Finset.card_product, Int.card_Icc]
  have h : ((n : ℤ) + 1 - -(n : ℤ)).toNat = 2 * n + 1 := by omega
  rw [h, sq]

/-- The $i$-th concentric shell of $\mathbb{Z}^2$: $\{\boldsymbol{0}\}$ for $i = 0$ and
$\Lambda_i \setminus \Lambda_{i-1}$ for $i \ge 1$ (Section 3, p. 5). -/
def shell (i : ℕ) : Finset (ℤ × ℤ) :=
  if i = 0 then {origin} else box i \ box (i - 1)

theorem shell_def (i : ℕ) :
    shell i = if i = 0 then {origin} else box i \ box (i - 1) := by rfl

@[simp] theorem shell_zero : shell 0 = {origin} := by rfl

theorem shell_succ (i : ℕ) : shell (i + 1) = box (i + 1) \ box i := by
  simp [shell]

@[simp] theorem mem_shell_iff {i : ℕ} {u : ℤ × ℤ} :
    u ∈ shell i ↔ infNorm u = i := by
  rcases i with _ | i
  · rcases u with ⟨u₁, u₂⟩
    simp [shell, origin, infNorm]
  · simp only [shell_succ, Finset.mem_sdiff, mem_box_iff]
    omega

theorem disjoint_shell {i j : ℕ} (hij : i ≠ j) : Disjoint (shell i) (shell j) := by
  rw [Finset.disjoint_left]
  intro u hui huj
  rw [mem_shell_iff] at hui huj
  exact hij (hui.symm.trans huj)

theorem biUnion_shell (N : ℕ) :
    (Finset.range (N + 1)).biUnion shell = box N := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_shell_iff, mem_box_iff]
  exact ⟨fun ⟨i, hi, hui⟩ => by omega, fun hu => ⟨infNorm u, Nat.lt_succ_of_le hu, rfl⟩⟩

theorem card_shell_succ (n : ℕ) : (shell (n + 1)).card = 8 * (n + 1) := by
  rw [shell_succ, Finset.card_sdiff_of_subset (box_mono (Nat.le_succ n)), card_box, card_box]
  have h : (2 * (n + 1) + 1) ^ 2 = (2 * n + 1) ^ 2 + 8 * (n + 1) := by ring
  rw [h, Nat.add_sub_cancel_left]

/-! ### 2. The Full Shift Metric $d(\underline{x}, \underline{y})$ and Product Topology -/

section FullShiftMetric

variable {A : Type*}

/-- For $\underline{x}, \underline{y} \in \mathcal{A}^{\mathbb{Z}^2}$, `firstDiffRadius x y` is
$\inf\{\|\boldsymbol{u}\|_\infty : x_{\boldsymbol{u}} \neq y_{\boldsymbol{u}}\}$ when
$\underline{x} \neq \underline{y}$, and $0$ when $\underline{x} = \underline{y}$
(Section 2, p. 3). -/
def firstDiffRadius (x y : ℤ × ℤ → A) : ℕ := by
  classical
  exact if h : x ≠ y then
    Nat.find (show ∃ n : ℕ, ∃ u : ℤ × ℤ, infNorm u = n ∧ x u ≠ y u by
      obtain ⟨u, hu⟩ := Function.ne_iff.mp h
      exact ⟨infNorm u, u, rfl, hu⟩)
  else 0

@[simp] theorem firstDiffRadius_self (x : ℤ × ℤ → A) : firstDiffRadius x x = 0 := by
  classical
  simp [firstDiffRadius]

theorem exists_infNorm_eq_firstDiffRadius {x y : ℤ × ℤ → A} (h : x ≠ y) :
    ∃ u : ℤ × ℤ, infNorm u = firstDiffRadius x y ∧ x u ≠ y u := by
  classical
  have hex : ∃ n : ℕ, ∃ u : ℤ × ℤ, infNorm u = n ∧ x u ≠ y u := by
    obtain ⟨u, hu⟩ := Function.ne_iff.mp h
    exact ⟨infNorm u, u, rfl, hu⟩
  have hspec := Nat.find_spec hex
  simpa [firstDiffRadius, h] using hspec

theorem apply_eq_of_infNorm_lt_firstDiffRadius {x y : ℤ × ℤ → A} {u : ℤ × ℤ}
    (hu : infNorm u < firstDiffRadius x y) : x u = y u := by
  classical
  by_cases h : x ≠ y
  · have hex : ∃ n : ℕ, ∃ v : ℤ × ℤ, infNorm v = n ∧ x v ≠ y v := by
      obtain ⟨v, hv⟩ := Function.ne_iff.mp h
      exact ⟨infNorm v, v, rfl, hv⟩
    have hlt : infNorm u < Nat.find hex := by simpa [firstDiffRadius, h] using hu
    have hnot := Nat.find_min hex hlt
    push Not at hnot
    exact hnot u rfl
  · push Not at h
    rw [h]

theorem firstDiffRadius_le_of_ne {x y : ℤ × ℤ → A} {u : ℤ × ℤ} (hu : x u ≠ y u) :
    firstDiffRadius x y ≤ infNorm u := by
  by_contra! hlt
  exact hu (apply_eq_of_infNorm_lt_firstDiffRadius hlt)

theorem le_firstDiffRadius_iff {x y : ℤ × ℤ → A} (h : x ≠ y) {n : ℕ} :
    n ≤ firstDiffRadius x y ↔ ∀ u : ℤ × ℤ, infNorm u < n → x u = y u := by
  refine ⟨fun hn u hu => apply_eq_of_infNorm_lt_firstDiffRadius (hu.trans_le hn), fun hall => ?_⟩
  obtain ⟨u, hu_eq, hu⟩ := exists_infNorm_eq_firstDiffRadius h
  by_contra! hlt
  exact hu (hall u (hu_eq.symm ▸ hlt))

theorem firstDiffRadius_comm (x y : ℤ × ℤ → A) :
    firstDiffRadius x y = firstDiffRadius y x := by
  by_cases h : x = y
  · subst h; rfl
  · have hyx : y ≠ x := Ne.symm h
    refine le_antisymm ?_ ?_
    · rw [le_firstDiffRadius_iff hyx]
      intro u hu
      exact (apply_eq_of_infNorm_lt_firstDiffRadius hu).symm
    · rw [le_firstDiffRadius_iff h]
      intro u hu
      exact (apply_eq_of_infNorm_lt_firstDiffRadius hu).symm

theorem min_firstDiffRadius_le (x y z : ℤ × ℤ → A) (hxz : x ≠ z) :
    min (firstDiffRadius x y) (firstDiffRadius y z) ≤ firstDiffRadius x z := by
  rw [le_firstDiffRadius_iff hxz]
  intro u hu
  rw [lt_min_iff] at hu
  exact (apply_eq_of_infNorm_lt_firstDiffRadius hu.1).trans
    (apply_eq_of_infNorm_lt_firstDiffRadius hu.2)

/-- The metric $d(\underline{x}, \underline{y})$ on $\mathcal{A}^{\mathbb{Z}^2}$ defined by
$2^{-i}$ if $\underline{x} \neq \underline{y}$ (where
$i = \inf\{\|\boldsymbol{u}\|_\infty : x_{\boldsymbol{u}} \neq y_{\boldsymbol{u}}\}$) and $0$
otherwise (Section 2, p. 3). -/
def shiftDist (x y : ℤ × ℤ → A) : ℝ := by
  classical
  exact if x ≠ y then (1 / 2 : ℝ) ^ firstDiffRadius x y else 0

theorem shiftDist_eq_of_ne {x y : ℤ × ℤ → A} (h : x ≠ y) :
    shiftDist x y = (1 / 2 : ℝ) ^ firstDiffRadius x y := by
  classical
  simp [shiftDist, h]

@[simp] theorem shiftDist_self (x : ℤ × ℤ → A) : shiftDist x x = 0 := by
  classical
  simp [shiftDist]

theorem shiftDist_comm (x y : ℤ × ℤ → A) : shiftDist x y = shiftDist y x := by
  classical
  simp [shiftDist, ne_comm, firstDiffRadius_comm]

theorem shiftDist_nonneg (x y : ℤ × ℤ → A) : 0 ≤ shiftDist x y := by
  by_cases h : x ≠ y
  · rw [shiftDist_eq_of_ne h]
    positivity
  · push Not at h; subst h; simp

theorem shiftDist_le_one (x y : ℤ × ℤ → A) : shiftDist x y ≤ 1 := by
  by_cases h : x ≠ y
  · rw [shiftDist_eq_of_ne h]
    exact pow_le_one₀ (by positivity) (by norm_num)
  · push Not at h; subst h; norm_num

theorem shiftDist_pos_of_ne {x y : ℤ × ℤ → A} (h : x ≠ y) : 0 < shiftDist x y := by
  rw [shiftDist_eq_of_ne h]
  positivity

theorem eq_of_shiftDist_eq_zero (x y : ℤ × ℤ → A) (h : shiftDist x y = 0) : x = y := by
  by_contra hne
  exact (shiftDist_pos_of_ne hne).ne' h

theorem shiftDist_triangle_nonarch (x y z : ℤ × ℤ → A) :
    shiftDist x z ≤ max (shiftDist x y) (shiftDist y z) := by
  rcases eq_or_ne x z with rfl | hxz
  · simp [shiftDist_nonneg]
  rcases eq_or_ne x y with rfl | hxy
  · simp
  rcases eq_or_ne y z with rfl | hyz
  · simp
  rw [shiftDist_eq_of_ne hxz, shiftDist_eq_of_ne hxy, shiftDist_eq_of_ne hyz, le_max_iff]
  rcases min_le_iff.mp (min_firstDiffRadius_le x y z hxz) with h1 | h2
  · left
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) h1
  · right
    exact pow_le_pow_of_le_one (by positivity) (by norm_num) h2

theorem shiftDist_triangle (x y z : ℤ × ℤ → A) :
    shiftDist x z ≤ shiftDist x y + shiftDist y z :=
  (shiftDist_triangle_nonarch x y z).trans
    (max_le_add_of_nonneg (shiftDist_nonneg x y) (shiftDist_nonneg y z))

theorem shiftDist_le_pow_iff {x y : ℤ × ℤ → A} {n : ℕ} :
    shiftDist x y ≤ (1 / 2 : ℝ) ^ n ↔ ∀ u : ℤ × ℤ, infNorm u < n → x u = y u := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  · rw [shiftDist_eq_of_ne hne, ← le_firstDiffRadius_iff hne]
    simp only [one_div, inv_pow]
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    exact pow_le_pow_iff_right₀ (by norm_num)

theorem shiftDist_le_pow_of_eq_on_box {x y : ℤ × ℤ → A} {n : ℕ}
    (h : ∀ u ∈ box n, x u = y u) :
    shiftDist x y ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  rw [shiftDist_le_pow_iff]
  intro u hu
  apply h u
  rw [mem_box_iff]
  omega

theorem apply_eq_of_shiftDist_lt {x y : ℤ × ℤ → A} {n : ℕ}
    (h : shiftDist x y < (1 / 2 : ℝ) ^ n) {u : ℤ × ℤ} (hu : infNorm u ≤ n) :
    x u = y u := by
  rcases eq_or_ne x y with rfl | hne
  · rfl
  rw [shiftDist_eq_of_ne hne] at h
  have hlt : n < firstDiffRadius x y := by
    by_contra! hle
    have hpow : (1 / 2 : ℝ) ^ firstDiffRadius x y ≥ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hle
    linarith
  exact apply_eq_of_infNorm_lt_firstDiffRadius (hu.trans_lt hlt)

/-- If two configurations $\underline{x}, \underline{y}$ agree outside a finite set
$S \subset \mathbb{Z}^2$, then for every $\boldsymbol{u} \in \mathbb{Z}^2$ there exists a closest
modified site $\boldsymbol{v} \in S$ (when $\sigma^{\boldsymbol{u}}\underline{x} \neq
\sigma^{\boldsymbol{u}}\underline{y}$) controlling the distance:
$d(\sigma^{\boldsymbol{u}}\underline{x}, \sigma^{\boldsymbol{u}}\underline{y}) \le
\sum_{\boldsymbol{v} \in S} 2^{-\|\boldsymbol{u} - \boldsymbol{v}\|_\infty}$. -/
theorem shiftDist_shift_le_sum_of_eq_outside {x y : ℤ × ℤ → A} {S : Finset (ℤ × ℤ)}
    (h : ∀ w ∉ S, x w = y w) (u : ℤ × ℤ) :
    shiftDist (shift u x) (shift u y) ≤ ∑ v ∈ S, (1 / 2 : ℝ) ^ infNorm (u - v) := by
  rcases eq_or_ne (shift u x) (shift u y) with heq | hne
  · rw [heq, shiftDist_self]
    exact Finset.sum_nonneg fun _ _ => by positivity
  · obtain ⟨w, hw_rad, hw_ne⟩ := exists_infNorm_eq_firstDiffRadius hne
    simp only [shift_apply] at hw_ne
    have huw : u + w ∈ S := by
      by_contra hnot
      exact hw_ne (h (u + w) hnot)
    have hterm : (1 / 2 : ℝ) ^ firstDiffRadius (shift u x) (shift u y) =
        (1 / 2 : ℝ) ^ infNorm (u - (u + w)) := by
      have heq_norm : infNorm (u - (u + w)) = firstDiffRadius (shift u x) (shift u y) := by
        rw [sub_add_cancel_left, infNorm_neg, hw_rad]
      rw [heq_norm]
    rw [shiftDist_eq_of_ne hne, hterm]
    exact Finset.single_le_sum (f := fun v => (1 / 2 : ℝ) ^ infNorm (u - v))
      (fun _ _ => by positivity) huw

/-- Compatibility of the metric $d(\underline{x}, \underline{y})$ with the product topology on
$\mathcal{A}^{\mathbb{Z}^2}$ (Section 2, p. 3). -/
theorem isOpen_iff_shiftDist [TopologicalSpace A] [DiscreteTopology A] (s : Set (ℤ × ℤ → A)) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, shiftDist x y < ε → y ∈ s := by
  constructor
  · intro hs x hx
    obtain ⟨F, u, hFu, hUs⟩ := isOpen_pi_iff.mp hs x hx
    let N : ℕ := F.sup infNorm
    refine ⟨(1 / 2 : ℝ) ^ N, by positivity, fun y hy => hUs ?_⟩
    rw [Set.mem_pi]
    intro i hi
    have hle : infNorm i ≤ N := Finset.le_sup (Finset.mem_coe.mp hi)
    rw [← apply_eq_of_shiftDist_lt hy hle]
    exact (hFu i hi).2
  · intro h
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨ε, hε, hball⟩ := h x hx
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < ε :=
      exists_pow_lt_of_lt_one hε (by norm_num)
    have hcyl_open : IsOpen (cylinder (box n) x) := isOpen_cylinder (box n) x
    have hx_cyl : x ∈ cylinder (box n) x := fun _ _ => rfl
    refine Filter.mem_of_superset (hcyl_open.mem_nhds hx_cyl) fun y hy => hball y ?_
    have hle : shiftDist x y ≤ (1 / 2 : ℝ) ^ (n + 1) :=
      shiftDist_le_pow_of_eq_on_box fun u hu => (hy u hu).symm
    have hlt : (1 / 2 : ℝ) ^ (n + 1) < (1 / 2 : ℝ) ^ n :=
      pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num) (Nat.lt_succ_self n)
    exact (hle.trans_lt hlt).trans hn

/-- The metric space structure on the $\mathbb{Z}^2$ full shift $\mathcal{A}^{\mathbb{Z}^2}$ with
distance $d(\underline{x}, \underline{y}) = \mathrm{shiftDist}(\underline{x}, \underline{y})$ and
underlying topology definitionally equal to `Pi.topologicalSpace` (Section 2, p. 3). -/
@[expose, instance_reducible]
def fullShiftMetricSpace (A : Type*) [TopologicalSpace A] [DiscreteTopology A] :
    MetricSpace (ℤ × ℤ → A) :=
  MetricSpace.ofDistTopology shiftDist shiftDist_self shiftDist_comm shiftDist_triangle
    isOpen_iff_shiftDist eq_of_shiftDist_eq_zero

/-- Scoped `MetricSpace (ℤ × ℤ → A)` instance from `fullShiftMetricSpace`. -/
scoped instance instFullShiftMetricSpace (A : Type*) [TopologicalSpace A]
    [DiscreteTopology A] : MetricSpace (ℤ × ℤ → A) :=
  fullShiftMetricSpace A

@[simp] theorem dist_fullShift_eq_shiftDist [TopologicalSpace A] [DiscreteTopology A]
    (x y : ℤ × ℤ → A) : dist x y = shiftDist x y := by rfl

end FullShiftMetric

end Papers.arxiv_2503_06958
