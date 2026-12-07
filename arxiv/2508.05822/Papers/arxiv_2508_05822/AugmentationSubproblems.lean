module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Yang, Sven Leyffer, and Miles
   Bakenhus, "Augmentation Algorithms for Integer Programs with Total Variation-like
   Regularization", arXiv:2508.05822 (2025-08-20), https://arxiv.org/abs/2508.05822v2.
   Copyright © 2025 Dominic Yang, Sven Leyffer, Miles Bakenhus. Retained manuscript notice:
   created by UChicago Argonne, LLC, Operator of Argonne National Laboratory, under U.S. DOE
   Contract No. DE-AC02-06CH11357, with retained U.S. Government worldwide license.
   Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/ (legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: mathematical definitions, statements, and proofs adapted and
   formalized in Lean 4; no endorsement by the original authors, Argonne National Laboratory, the
   U.S. Department of Energy, or arXiv is implied.
-/

public import Papers.arxiv_2508_05822.PolyhedralStructure

/-!
# Augmentation Subproblem LPs, Complementarity, and Relaxation Exactness

Formalization of the up and down unit-step augmentation subproblems, complementarity projection,
and binary LP-relaxation exactness on loopless digraphs from Section 2.5 of Dominic Yang, Sven
Leyffer, and Miles Bakenhus, *"Augmentation Algorithms for Integer Programs with Total
Variation-like Regularization"* (`arXiv:2508.05822`):

1. **Discrete unit differences and subproblem feasible polytopes**: `fwdDiff`, `bwdDiff`,
   convexity inequality `fwdDiff_add_bwdDiff_nonneg`, continuous and binary feasible sets
   `upAugmentLPFeasible`, `upAugmentBinaryFeasible`, `upAugmentBoxLPFeasible`,
   `downAugmentLPFeasible`, `downAugmentBinaryFeasible`, `downAugmentBoxLPFeasible`.
2. **Complementarity projection**: `enforceComplementarity`, `enforceComplementarity_mul_eq_zero`,
   `enforceComplementarity_preserves_feasible`, and objective monotonicity
   `augmentLPObjective_enforceComplementarity_le`.
3. **Binary LP-relaxation exactness**: `upAugmentLPObjective`, `downAugmentLPObjective`,
   `upAugmentLPObjective_eq_tvObjective_sub`, `downAugmentLPObjective_eq_tvObjective_sub`, and
   exact integer-optimal LP solutions `exists_binary_optimal_upAugmentLP`,
   `exists_binary_optimal_downAugmentLP`, `exists_binary_optimal_upAugmentLP_univ`, and
   `exists_binary_optimal_downAugmentLP_univ`.
-/

namespace Papers.arxiv_2508_05822

public section

open scoped Matrix

/-! ### Augmentation subproblem LPs, complementarity, and relaxation exactness -/

section AugmentationSubproblems

/-- Forward unit difference $\Delta^+ f(t) = f(t + 1) - f(t)$. -/
def fwdDiff (f : ℝ → ℝ) (t : ℝ) : ℝ := f (t + 1) - f t

lemma fwdDiff_def (f : ℝ → ℝ) (t : ℝ) : fwdDiff f t = f (t + 1) - f t := by rfl

@[simp, grind =] theorem fwdDiff_apply (f : ℝ → ℝ) (t : ℝ) : fwdDiff f t = f (t + 1) - f t := by rfl

/-- Backward unit difference $\Delta^- f(t) = f(t - 1) - f(t)$. -/
def bwdDiff (f : ℝ → ℝ) (t : ℝ) : ℝ := f (t - 1) - f t

lemma bwdDiff_def (f : ℝ → ℝ) (t : ℝ) : bwdDiff f t = f (t - 1) - f t := by rfl

@[simp, grind =] theorem bwdDiff_apply (f : ℝ → ℝ) (t : ℝ) : bwdDiff f t = f (t - 1) - f t := by rfl

/-- For any convex function `g : ℝ → ℝ` and `a : ℝ`, `0 ≤ fwdDiff g a + bwdDiff g a`. -/
theorem fwdDiff_add_bwdDiff_nonneg {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g) (a : ℝ) :
    0 ≤ fwdDiff g a + bwdDiff g a := by
  have hmid : (1 / 2 : ℝ) • (a + 1) + (1 / 2 : ℝ) • (a - 1) = a := by simp [smul_eq_mul]; ring
  have hconv := hg.2 (Set.mem_univ (a + 1)) (Set.mem_univ (a - 1))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [hmid] at hconv
  simp only [smul_eq_mul, fwdDiff_apply, bwdDiff_apply] at hconv ⊢
  linarith

/-- Continuous `[0, 1]` feasible polytope of the up augmentation subproblem. -/
def upAugmentLPFeasible {V : Type*} (D : Digraph V) : Set (V ⊕ Arc D ⊕ Arc D → ℝ) :=
  {z | (∀ e : Arc D, z (.inl e.1.1) - z (.inl e.1.2) = z (.inr (.inl e)) - z (.inr (.inr e))) ∧
    ∀ j, 0 ≤ z j ∧ z j ≤ 1}

lemma upAugmentLPFeasible_def {V : Type*} (D : Digraph V) :
    upAugmentLPFeasible D = {z | (∀ e : Arc D,
      z (.inl e.1.1) - z (.inl e.1.2) = z (.inr (.inl e)) - z (.inr (.inr e))) ∧
      ∀ j, 0 ≤ z j ∧ z j ≤ 1} := by rfl

@[simp, grind =] theorem mem_upAugmentLPFeasible_iff {V : Type*} {D : Digraph V}
    {z : V ⊕ Arc D ⊕ Arc D → ℝ} : z ∈ upAugmentLPFeasible D ↔
      (∀ e : Arc D, z (.inl e.1.1) - z (.inl e.1.2) = z (.inr (.inl e)) - z (.inr (.inr e))) ∧
        ∀ j, 0 ≤ z j ∧ z j ≤ 1 := by rfl

/-- Binary `{0, 1}` feasible set of the up augmentation subproblem. -/
def upAugmentBinaryFeasible {V : Type*} (D : Digraph V) : Set (V ⊕ Arc D ⊕ Arc D → ℝ) :=
  {z ∈ upAugmentLPFeasible D | ∀ j, z j = 0 ∨ z j = 1}

lemma upAugmentBinaryFeasible_def {V : Type*} (D : Digraph V) :
    upAugmentBinaryFeasible D = {z ∈ upAugmentLPFeasible D | ∀ j, z j = 0 ∨ z j = 1} := by rfl

@[simp, grind =] theorem mem_upAugmentBinaryFeasible_iff {V : Type*} {D : Digraph V}
    {z : V ⊕ Arc D ⊕ Arc D → ℝ} :
    z ∈ upAugmentBinaryFeasible D ↔ z ∈ upAugmentLPFeasible D ∧ ∀ j, z j = 0 ∨ z j = 1 := by rfl

/-- Box-guarded continuous LP feasible set of the up augmentation subproblem (`xHat + Δx ≤ Q`). -/
def upAugmentBoxLPFeasible {V : Type*} (D : Digraph V) (Q : ℕ) (xHat : V → ℤ) :
    Set (V ⊕ Arc D ⊕ Arc D → ℝ) :=
  {z ∈ upAugmentLPFeasible D | ∀ v : V, (xHat v : ℝ) + z (.inl v) ≤ (Q : ℝ)}

lemma upAugmentBoxLPFeasible_def {V : Type*} (D : Digraph V) (Q : ℕ) (xHat : V → ℤ) :
    upAugmentBoxLPFeasible D Q xHat =
      {z ∈ upAugmentLPFeasible D | ∀ v : V, (xHat v : ℝ) + z (.inl v) ≤ (Q : ℝ)} := by rfl

@[simp, grind =] theorem mem_upAugmentBoxLPFeasible_iff {V : Type*} {D : Digraph V} {Q : ℕ}
    {xHat : V → ℤ} {z : V ⊕ Arc D ⊕ Arc D → ℝ} : z ∈ upAugmentBoxLPFeasible D Q xHat ↔
      z ∈ upAugmentLPFeasible D ∧ ∀ v : V, (xHat v : ℝ) + z (.inl v) ≤ (Q : ℝ) := by rfl

/-- Continuous `[0, 1]` feasible polytope of the down augmentation subproblem
(`Δx_u - Δx_v = Δa⁻_{uv} - Δa⁺_{uv}`). -/
def downAugmentLPFeasible {V : Type*} (D : Digraph V) : Set (V ⊕ Arc D ⊕ Arc D → ℝ) :=
  {z | (∀ e : Arc D, z (.inl e.1.1) - z (.inl e.1.2) = z (.inr (.inr e)) - z (.inr (.inl e))) ∧
    ∀ j, 0 ≤ z j ∧ z j ≤ 1}

lemma downAugmentLPFeasible_def {V : Type*} (D : Digraph V) :
    downAugmentLPFeasible D = {z | (∀ e : Arc D,
      z (.inl e.1.1) - z (.inl e.1.2) = z (.inr (.inr e)) - z (.inr (.inl e))) ∧
      ∀ j, 0 ≤ z j ∧ z j ≤ 1} := by rfl

@[simp, grind =] theorem mem_downAugmentLPFeasible_iff {V : Type*} {D : Digraph V}
    {z : V ⊕ Arc D ⊕ Arc D → ℝ} : z ∈ downAugmentLPFeasible D ↔
      (∀ e : Arc D, z (.inl e.1.1) - z (.inl e.1.2) = z (.inr (.inr e)) - z (.inr (.inl e))) ∧
        ∀ j, 0 ≤ z j ∧ z j ≤ 1 := by rfl

/-- Binary `{0, 1}` feasible set of the down augmentation subproblem. -/
def downAugmentBinaryFeasible {V : Type*} (D : Digraph V) : Set (V ⊕ Arc D ⊕ Arc D → ℝ) :=
  {z ∈ downAugmentLPFeasible D | ∀ j, z j = 0 ∨ z j = 1}

lemma downAugmentBinaryFeasible_def {V : Type*} (D : Digraph V) :
    downAugmentBinaryFeasible D = {z ∈ downAugmentLPFeasible D | ∀ j, z j = 0 ∨ z j = 1} := by rfl

@[simp, grind =] theorem mem_downAugmentBinaryFeasible_iff {V : Type*} {D : Digraph V}
    {z : V ⊕ Arc D ⊕ Arc D → ℝ} : z ∈ downAugmentBinaryFeasible D ↔
      z ∈ downAugmentLPFeasible D ∧ ∀ j, z j = 0 ∨ z j = 1 := by rfl

/-- Box-guarded continuous LP feasible set of the down augmentation subproblem (`0 ≤ xHat - Δx`). -/
def downAugmentBoxLPFeasible {V : Type*} (D : Digraph V) (xHat : V → ℤ) :
    Set (V ⊕ Arc D ⊕ Arc D → ℝ) :=
  {z ∈ downAugmentLPFeasible D | ∀ v : V, 0 ≤ (xHat v : ℝ) - z (.inl v)}

lemma downAugmentBoxLPFeasible_def {V : Type*} (D : Digraph V) (xHat : V → ℤ) :
    downAugmentBoxLPFeasible D xHat =
      {z ∈ downAugmentLPFeasible D | ∀ v : V, 0 ≤ (xHat v : ℝ) - z (.inl v)} := by rfl

@[simp, grind =] theorem mem_downAugmentBoxLPFeasible_iff {V : Type*} {D : Digraph V}
    {xHat : V → ℤ} {z : V ⊕ Arc D ⊕ Arc D → ℝ} : z ∈ downAugmentBoxLPFeasible D xHat ↔
      z ∈ downAugmentLPFeasible D ∧ ∀ v : V, 0 ≤ (xHat v : ℝ) - z (.inl v) := by rfl

/-- Complementarity projection subtracting `min (Δa⁺_e) (Δa⁻_e)` from both `Δa⁺_e` and `Δa⁻_e`. -/
def enforceComplementarity {V : Type*} (D : Digraph V) (z : V ⊕ Arc D ⊕ Arc D → ℝ) :
    V ⊕ Arc D ⊕ Arc D → ℝ :=
  Sum.elim (z ∘ Sum.inl)
    (Sum.elim (fun e ↦ z (.inr (.inl e)) - min (z (.inr (.inl e))) (z (.inr (.inr e))))
      (fun e ↦ z (.inr (.inr e)) - min (z (.inr (.inl e))) (z (.inr (.inr e)))))

lemma enforceComplementarity_def {V : Type*} (D : Digraph V) (z : V ⊕ Arc D ⊕ Arc D → ℝ) :
    enforceComplementarity D z = Sum.elim (z ∘ Sum.inl)
      (Sum.elim (fun e ↦ z (.inr (.inl e)) - min (z (.inr (.inl e))) (z (.inr (.inr e))))
        (fun e ↦ z (.inr (.inr e)) - min (z (.inr (.inl e))) (z (.inr (.inr e))))) := by rfl

@[simp, grind =] theorem enforceComplementarity_inl {V : Type*} (D : Digraph V)
    (z : V ⊕ Arc D ⊕ Arc D → ℝ) (v : V) :
    enforceComplementarity D z (.inl v) = z (.inl v) := by rfl

@[simp, grind =] theorem enforceComplementarity_inr_inl {V : Type*} (D : Digraph V)
    (z : V ⊕ Arc D ⊕ Arc D → ℝ) (e : Arc D) : enforceComplementarity D z (.inr (.inl e)) =
      z (.inr (.inl e)) - min (z (.inr (.inl e))) (z (.inr (.inr e))) := by rfl

@[simp, grind =] theorem enforceComplementarity_inr_inr {V : Type*} (D : Digraph V)
    (z : V ⊕ Arc D ⊕ Arc D → ℝ) (e : Arc D) : enforceComplementarity D z (.inr (.inr e)) =
      z (.inr (.inr e)) - min (z (.inr (.inl e))) (z (.inr (.inr e))) := by rfl

/-- `enforceComplementarity` achieves `Δa'⁺_e * Δa'⁻_e = 0` on every arc. -/
theorem enforceComplementarity_mul_eq_zero {V : Type*} (D : Digraph V)
    (z : V ⊕ Arc D ⊕ Arc D → ℝ) (e : Arc D) :
    enforceComplementarity D z (.inr (.inl e)) *
      enforceComplementarity D z (.inr (.inr e)) = 0 := by
  simp only [enforceComplementarity_inr_inl, enforceComplementarity_inr_inr]
  exact (le_total (z (.inr (.inl e))) (z (.inr (.inr e)))).elim
    (fun h ↦ by rw [min_eq_left h, sub_self, zero_mul])
    (fun h ↦ by rw [min_eq_right h, sub_self, mul_zero])

private lemma enforce_box_zero_one {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) :
    (0 ≤ a - min a b ∧ a - min a b ≤ 1) ∧ (0 ≤ b - min a b ∧ b - min a b ≤ 1) :=
  ⟨⟨sub_nonneg.mpr (min_le_left a b), by linarith [le_min ha.1 hb.1, ha.2]⟩,
    ⟨sub_nonneg.mpr (min_le_right a b), by linarith [le_min ha.1 hb.1, hb.2]⟩⟩

private lemma enforce_binary {a b : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    (a - min a b = 0 ∨ a - min a b = 1) ∧ (b - min a b = 0 ∨ b - min a b = 1) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- `enforceComplementarity` preserves all up and down LP and binary feasible sets. -/
theorem enforceComplementarity_preserves_feasible {V : Type*} (D : Digraph V) {Q : ℕ}
    {xHat : V → ℤ} {z : V ⊕ Arc D ⊕ Arc D → ℝ} :
    (z ∈ upAugmentLPFeasible D → enforceComplementarity D z ∈ upAugmentLPFeasible D) ∧
    (z ∈ upAugmentBinaryFeasible D → enforceComplementarity D z ∈ upAugmentBinaryFeasible D) ∧
    (z ∈ upAugmentBoxLPFeasible D Q xHat →
      enforceComplementarity D z ∈ upAugmentBoxLPFeasible D Q xHat) ∧
    (z ∈ downAugmentLPFeasible D → enforceComplementarity D z ∈ downAugmentLPFeasible D) ∧
    (z ∈ downAugmentBinaryFeasible D →
      enforceComplementarity D z ∈ downAugmentBinaryFeasible D) ∧
    (z ∈ downAugmentBoxLPFeasible D xHat →
      enforceComplementarity D z ∈ downAugmentBoxLPFeasible D xHat) := by
  have hbox' : (∀ j, 0 ≤ z j ∧ z j ≤ 1) →
      ∀ j, 0 ≤ enforceComplementarity D z j ∧ enforceComplementarity D z j ≤ 1 := fun hb j ↦ by
    rcases j with v | (e | e)
    · exact hb (.inl v)
    · exact (enforce_box_zero_one (hb (.inr (.inl e))) (hb (.inr (.inr e)))).1
    · exact (enforce_box_zero_one (hb (.inr (.inl e))) (hb (.inr (.inr e)))).2
  have hbin' : (∀ j, z j = 0 ∨ z j = 1) →
      ∀ j, enforceComplementarity D z j = 0 ∨ enforceComplementarity D z j = 1 := fun hb j ↦ by
    rcases j with v | (e | e)
    · exact hb (.inl v)
    · exact (enforce_binary (hb (.inr (.inl e))) (hb (.inr (.inr e)))).1
    · exact (enforce_binary (hb (.inr (.inl e))) (hb (.inr (.inr e)))).2
  have hup : z ∈ upAugmentLPFeasible D → enforceComplementarity D z ∈ upAugmentLPFeasible D :=
    fun ⟨heq, hb⟩ ↦ ⟨fun e ↦ by simp [heq e], hbox' hb⟩
  have hdn : z ∈ downAugmentLPFeasible D →
      enforceComplementarity D z ∈ downAugmentLPFeasible D :=
    fun ⟨heq, hb⟩ ↦ ⟨fun e ↦ by simp [heq e], hbox' hb⟩
  exact ⟨hup, fun ⟨hz, hb⟩ ↦ ⟨hup hz, hbin' hb⟩, fun ⟨hz, hbx⟩ ↦ ⟨hup hz, hbx⟩,
    hdn, fun ⟨hz, hb⟩ ↦ ⟨hdn hz, hbin' hb⟩, fun ⟨hz, hbx⟩ ↦ ⟨hdn hz, hbx⟩⟩

private lemma arc_diff_eval (g : ℝ → ℝ) (a : ℝ) {u v p m : ℝ}
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1) (hp : p = 0 ∨ p = 1) (hm : m = 0 ∨ m = 1)
    (heq : u - v = p - m) (hc : p * m = 0) :
    fwdDiff g a * p + bwdDiff g a * m = g (a + (u - v)) - g a := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    rcases hp with rfl | rfl <;> rcases hm with rfl | rfl <;>
    simp only [fwdDiff_apply, bwdDiff_apply]
  all_goals first | linarith | ring_nf

section FiniteSubproblemLPs
variable {V : Type*} [Fintype V]

/-- Linear objective of the up augmentation subproblem about `xHat : V → ℤ`. -/
def upAugmentLPObjective (D : Digraph V) [DecidableRel D.Adj] (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (xHat : V → ℤ) (z : V ⊕ Arc D ⊕ Arc D → ℝ) : ℝ :=
  (∑ v : V, fwdDiff (F v) (xHat v : ℝ) * z (.inl v)) +
    ∑ e : Arc D, (fwdDiff (G e) ((xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ)) * z (.inr (.inl e)) +
      bwdDiff (G e) ((xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ)) * z (.inr (.inr e)))

lemma upAugmentLPObjective_def (D : Digraph V) [DecidableRel D.Adj] (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (xHat : V → ℤ) (z : V ⊕ Arc D ⊕ Arc D → ℝ) :
    upAugmentLPObjective D F G xHat z = (∑ v : V, fwdDiff (F v) (xHat v : ℝ) * z (.inl v)) +
      ∑ e : Arc D, (fwdDiff (G e) ((xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ)) * z (.inr (.inl e)) +
        bwdDiff (G e) ((xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ)) * z (.inr (.inr e))) := by rfl

@[simp, grind =] theorem upAugmentLPObjective_apply (D : Digraph V) [DecidableRel D.Adj]
    (F : V → ℝ → ℝ) (G : Arc D → ℝ → ℝ) (xHat : V → ℤ) (z : V ⊕ Arc D ⊕ Arc D → ℝ) :
    upAugmentLPObjective D F G xHat z = (∑ v : V, fwdDiff (F v) (xHat v : ℝ) * z (.inl v)) +
      ∑ e : Arc D, (fwdDiff (G e) ((xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ)) * z (.inr (.inl e)) +
        bwdDiff (G e) ((xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ)) * z (.inr (.inr e))) := by rfl

/-- Linear objective of the down augmentation subproblem about `xHat : V → ℤ`. -/
def downAugmentLPObjective (D : Digraph V) [DecidableRel D.Adj] (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (xHat : V → ℤ) (z : V ⊕ Arc D ⊕ Arc D → ℝ) : ℝ :=
  (∑ v : V, bwdDiff (F v) (xHat v : ℝ) * z (.inl v)) +
    ∑ e : Arc D, (fwdDiff (G e) ((xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ)) * z (.inr (.inl e)) +
      bwdDiff (G e) ((xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ)) * z (.inr (.inr e)))

lemma downAugmentLPObjective_def (D : Digraph V) [DecidableRel D.Adj] (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (xHat : V → ℤ) (z : V ⊕ Arc D ⊕ Arc D → ℝ) :
    downAugmentLPObjective D F G xHat z = (∑ v : V, bwdDiff (F v) (xHat v : ℝ) * z (.inl v)) +
      ∑ e : Arc D, (fwdDiff (G e) ((xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ)) * z (.inr (.inl e)) +
        bwdDiff (G e) ((xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ)) * z (.inr (.inr e))) := by rfl

@[simp, grind =] theorem downAugmentLPObjective_apply (D : Digraph V) [DecidableRel D.Adj]
    (F : V → ℝ → ℝ) (G : Arc D → ℝ → ℝ) (xHat : V → ℤ) (z : V ⊕ Arc D ⊕ Arc D → ℝ) :
    downAugmentLPObjective D F G xHat z = (∑ v : V, bwdDiff (F v) (xHat v : ℝ) * z (.inl v)) +
      ∑ e : Arc D, (fwdDiff (G e) ((xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ)) * z (.inr (.inl e)) +
        bwdDiff (G e) ((xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ)) * z (.inr (.inr e))) := by rfl

/-- Under convex `G e` and nonnegative arc coordinates, `enforceComplementarity` never increases
`upAugmentLPObjective` or `downAugmentLPObjective`. -/
theorem augmentLPObjective_enforceComplementarity_le (D : Digraph V) [DecidableRel D.Adj]
    (F : V → ℝ → ℝ) {G : Arc D → ℝ → ℝ} (hG : ∀ e : Arc D, ConvexOn ℝ Set.univ (G e))
    (xHat : V → ℤ) {z : V ⊕ Arc D ⊕ Arc D → ℝ}
    (hnn : ∀ e : Arc D, 0 ≤ z (.inr (.inl e)) ∧ 0 ≤ z (.inr (.inr e))) :
    upAugmentLPObjective D F G xHat (enforceComplementarity D z) ≤
        upAugmentLPObjective D F G xHat z ∧
      downAugmentLPObjective D F G xHat (enforceComplementarity D z) ≤
        downAugmentLPObjective D F G xHat z := by
  have hsum_le := Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) ↦
    show fwdDiff (G e) ((xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ)) *
        enforceComplementarity D z (.inr (.inl e)) +
      bwdDiff (G e) ((xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ)) *
        enforceComplementarity D z (.inr (.inr e)) ≤
      fwdDiff (G e) ((xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ)) * z (.inr (.inl e)) +
        bwdDiff (G e) ((xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ)) * z (.inr (.inr e)) by
      simp only [enforceComplementarity_inr_inl, enforceComplementarity_inr_inr]
      nlinarith [le_min (hnn e).1 (hnn e).2,
        fwdDiff_add_bwdDiff_nonneg (hG e) ((xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ))]
  exact ⟨by simp only [upAugmentLPObjective_apply, enforceComplementarity_inl]; linarith,
    by simp only [downAugmentLPObjective_apply, enforceComplementarity_inl]; linarith⟩

/-- On binary feasible `z` with complementarity, `upAugmentLPObjective` equals
`tvObjective D F G (xHat + charVec X) - tvObjective D F G xHat`. -/
theorem upAugmentLPObjective_eq_tvObjective_sub (D : Digraph V) [DecidableRel D.Adj]
    (F : V → ℝ → ℝ) (G : Arc D → ℝ → ℝ) (xHat : V → ℤ) {z : V ⊕ Arc D ⊕ Arc D → ℝ}
    (hz : z ∈ upAugmentBinaryFeasible D)
    (hcomp : ∀ e : Arc D, z (.inr (.inl e)) * z (.inr (.inr e)) = 0) :
    let X : Set V := {v | z (.inl v) = 1}
    (∀ v : V, z (.inl v) = (charVec X v : ℝ)) ∧
      upAugmentLPObjective D F G xHat z =
        tvObjective D F G (xHat + charVec X) - tvObjective D F G xHat := by
  classical
  intro X
  have hv_eq : ∀ v : V, z (.inl v) = (charVec X v : ℝ) := fun v ↦
    (hz.2 (.inl v)).elim (fun h0 ↦ by rw [h0, charVec_of_notMem (by simp [X, h0]), Int.cast_zero])
      (fun h1 ↦ by rw [h1, charVec_of_mem (show v ∈ X from h1), Int.cast_one])
  refine ⟨hv_eq, ?_⟩
  rw [upAugmentLPObjective_apply, tvObjective_apply, tvObjective_apply]
  have hF : (∑ v : V, fwdDiff (F v) (xHat v : ℝ) * z (.inl v)) =
      (∑ v : V, F v (((xHat + charVec X) v : ℤ) : ℝ)) - ∑ v : V, F v (xHat v : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hv_eq v]
    simp only [Pi.add_apply, Int.cast_add, fwdDiff_apply]
    by_cases hv : v ∈ X <;> simp [hv]
  have hG_s : (∑ e : Arc D,
        (fwdDiff (G e) ((xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ)) * z (.inr (.inl e)) +
          bwdDiff (G e) ((xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ)) * z (.inr (.inr e)))) =
      (∑ e : Arc D, G e (((xHat + charVec X) e.1.1 : ℝ) - ((xHat + charVec X) e.1.2 : ℝ))) -
        ∑ e : Arc D, G e ((xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [arc_diff_eval (G e) ((xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ))
      (hz.2 (.inl e.1.1)) (hz.2 (.inl e.1.2)) (hz.2 (.inr (.inl e))) (hz.2 (.inr (.inr e)))
      (hz.1.1 e) (hcomp e), hv_eq e.1.1, hv_eq e.1.2]
    congr 2
    simp only [Pi.add_apply, Int.cast_add]
    ring
  linarith

private def arcSwap (D : Digraph V) (z : V ⊕ Arc D ⊕ Arc D → ℝ) : V ⊕ Arc D ⊕ Arc D → ℝ :=
  Sum.elim (z ∘ Sum.inl) (Sum.elim (fun e ↦ z (.inr (.inr e))) fun e ↦ z (.inr (.inl e)))

private lemma down_up_duality (D : Digraph V) [DecidableRel D.Adj] (s : ℤ) (F : V → ℝ → ℝ)
    (G : Arc D → ℝ → ℝ) (xHat : V → ℤ) :
    let F' : V → ℝ → ℝ := fun v t ↦ F v ((s : ℝ) - t)
    let G' : Arc D → ℝ → ℝ := fun e d ↦ G e (-d)
    let xHat' : V → ℤ := fun v ↦ s - xHat v
    (∀ z, arcSwap D (arcSwap D z) = z) ∧
    (∀ z, upAugmentLPObjective D F' G' xHat' (arcSwap D z) =
      downAugmentLPObjective D F G xHat z) ∧
    (∀ y : V → ℤ, tvObjective D F' G' (fun v ↦ s - y v) = tvObjective D F G y) ∧
    (∀ z, z ∈ downAugmentLPFeasible D ↔ arcSwap D z ∈ upAugmentLPFeasible D) ∧
    (∀ z, z ∈ downAugmentBinaryFeasible D ↔ arcSwap D z ∈ upAugmentBinaryFeasible D) ∧
    ((∀ e : Arc D, ConvexOn ℝ Set.univ (G e)) → ∀ e : Arc D, ConvexOn ℝ Set.univ (G' e)) := by
  intro F' G' xHat'
  have hlp : ∀ z, z ∈ downAugmentLPFeasible D ↔ arcSwap D z ∈ upAugmentLPFeasible D := fun z ↦ by
    simp only [mem_downAugmentLPFeasible_iff, mem_upAugmentLPFeasible_iff, arcSwap, Sum.elim_inl,
      Sum.elim_inr, Function.comp_apply, Sum.forall]
    exact ⟨fun ⟨he, h1, h2, h3⟩ ↦ ⟨he, h1, h3, h2⟩, fun ⟨he, h1, h3, h2⟩ ↦ ⟨he, h1, h2, h3⟩⟩
  refine ⟨fun z ↦ by ext k; rcases k with _ | (_ | _) <;> rfl, fun z ↦ ?_, fun y ↦ ?_, hlp,
    fun z ↦ ⟨fun ⟨hz, hb⟩ ↦ ⟨(hlp z).mp hz, fun j ↦ by
        rcases j with v | (e | e)
        exacts [hb (.inl v), hb (.inr (.inr e)), hb (.inr (.inl e))]⟩,
      fun ⟨hz, hb⟩ ↦ ⟨(hlp z).mpr hz, fun j ↦ by
        rcases j with v | (e | e)
        exacts [hb (.inl v), hb (.inr (.inr e)), hb (.inr (.inl e))]⟩⟩,
    fun hG e ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      dsimp only [G']
      rw [show -(a • x + b • y) = a • (-x) + b • (-y) by simp [smul_eq_mul]; ring]
      exact (hG e).2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab⟩⟩
  · simp only [upAugmentLPObjective_apply, downAugmentLPObjective_apply, arcSwap, Sum.elim_inl,
      Sum.elim_inr, Function.comp_apply, fwdDiff_apply, bwdDiff_apply, F', G', xHat', Int.cast_sub]
    congr 1
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [show (s : ℝ) - ((s : ℝ) - (xHat v : ℝ) + 1) = (xHat v : ℝ) - 1 by ring,
        show (s : ℝ) - ((s : ℝ) - (xHat v : ℝ)) = (xHat v : ℝ) by ring]
    · refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [show -(((s : ℝ) - (xHat e.1.1 : ℝ) - ((s : ℝ) - (xHat e.1.2 : ℝ))) + 1) =
          (xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ) - 1 by ring,
        show -(((s : ℝ) - (xHat e.1.1 : ℝ) - ((s : ℝ) - (xHat e.1.2 : ℝ))) - 1) =
          (xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ) + 1 by ring,
        show -((s : ℝ) - (xHat e.1.1 : ℝ) - ((s : ℝ) - (xHat e.1.2 : ℝ))) =
          (xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ) by ring]
      ring
  · simp only [tvObjective_apply, F', G', Int.cast_sub]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_ <;> congr 1 <;> ring

/-- On binary feasible `z` with complementarity, `downAugmentLPObjective` equals
`tvObjective D F G (xHat - charVec X) - tvObjective D F G xHat`. -/
theorem downAugmentLPObjective_eq_tvObjective_sub (D : Digraph V) [DecidableRel D.Adj]
    (F : V → ℝ → ℝ) (G : Arc D → ℝ → ℝ) (xHat : V → ℤ) {z : V ⊕ Arc D ⊕ Arc D → ℝ}
    (hz : z ∈ downAugmentBinaryFeasible D)
    (hcomp : ∀ e : Arc D, z (.inr (.inl e)) * z (.inr (.inr e)) = 0) :
    let X : Set V := {v | z (.inl v) = 1}
    (∀ v : V, z (.inl v) = (charVec X v : ℝ)) ∧
      downAugmentLPObjective D F G xHat z =
        tvObjective D F G (xHat - charVec X) - tvObjective D F G xHat := by
  obtain ⟨_, hobj, hJ, _, hbin, -⟩ := down_up_duality D 0 F G xHat
  obtain ⟨hv, heq⟩ := upAugmentLPObjective_eq_tvObjective_sub D (fun v t ↦ F v ((0 : ℤ) - t))
    (fun e d ↦ G e (-d)) (fun v ↦ 0 - xHat v) ((hbin z).mp hz)
    (fun e ↦ by dsimp [arcSwap]; rw [mul_comm]; exact hcomp e)
  refine ⟨hv, ?_⟩
  rw [← hobj z, heq, ← hJ (xHat - charVec _), ← hJ xHat]
  congr 2
  ext v
  simp [arcSwap]
  ring

private lemma linear_sum_convex_ge {ι : Type*} [Fintype ι] (c : ι → ℝ) (μ : ℝ) :
    Convex ℝ {z : ι → ℝ | μ ≤ ∑ i : ι, c i * z i} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
  rw [show (∑ i : ι, c i * (a * x i + b * y i)) =
      a * (∑ i : ι, c i * x i) + b * (∑ i : ι, c i * y i) by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  calc μ = a * μ + b * μ := by rw [← add_mul, hab, one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

private lemma exists_binary_optimal_upAugmentBounded {D : Digraph V}
    [DecidableRel D.Adj] (hD : D.IsLoopless) (F : V → ℝ → ℝ) {G : Arc D → ℝ → ℝ}
    (hG : ∀ e : Arc D, ConvexOn ℝ Set.univ (G e)) (xHat : V → ℤ) {u : V → ℤ}
    (hu : ∀ v : V, u v = 0 ∨ u v = 1) :
    let P := {z ∈ upAugmentLPFeasible D | ∀ v : V, z (.inl v) ≤ (u v : ℝ)}
    ∃ (X : Set V) (zStar : V ⊕ Arc D ⊕ Arc D → ℝ),
      (∀ v : V, charVec X v ≤ u v) ∧ zStar ∈ upAugmentBinaryFeasible D ∩ P ∧
      (∀ v : V, zStar (.inl v) = (charVec X v : ℝ)) ∧
      (∀ e : Arc D, zStar (.inr (.inl e)) * zStar (.inr (.inr e)) = 0) ∧
      upAugmentLPObjective D F G xHat zStar =
        tvObjective D F G (xHat + charVec X) - tvObjective D F G xHat ∧
      (∀ z ∈ P, upAugmentLPObjective D F G xHat zStar ≤ upAugmentLPObjective D F G xHat z) ∧
      (∀ Y : Set V, (∀ v, charVec Y v ≤ u v) →
        tvObjective D F G (xHat + charVec X) ≤ tvObjective D F G (xHat + charVec Y)) := by
  classical
  intro P
  let uBox : V ⊕ Arc D ⊕ Arc D → ℤ := Sum.elim u (Sum.elim (1 : Arc D → ℤ) (1 : Arc D → ℤ))
  have hu_le1 : ∀ v : V, (u v : ℝ) ≤ 1 := fun v ↦ by rcases hu v with h | h <;> simp [h]
  have hP_tu : P = {z : V ⊕ Arc D ⊕ Arc D → ℝ |
      (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ z ∧ z ≤ (fun j ↦ (uBox j : ℝ)) ∧
      (fun _ : Arc D ↦ ((0 : ℤ) : ℝ)) ≤ (tvSplitMatrix D).map (Int.cast : ℤ → ℝ) *ᵥ z ∧
      (tvSplitMatrix D).map (Int.cast : ℤ → ℝ) *ᵥ z ≤ (fun _ : Arc D ↦ ((0 : ℤ) : ℝ))} := by
    ext z
    have hmul : ∀ e : Arc D, ((tvSplitMatrix D).map (Int.cast : ℤ → ℝ) *ᵥ z) e =
        z (.inl e.1.1) - z (.inl e.1.2) - z (.inr (.inl e)) + z (.inr (.inr e)) := fun e ↦ by
      rw [show ((tvSplitMatrix D).map (Int.cast : ℤ → ℝ) *ᵥ z) e =
          (((coboundaryMatrix D).map (Int.cast : ℤ → ℝ)) *ᵥ (z ∘ Sum.inl)) e -
            z (.inr (.inl e)) + z (.inr (.inr e)) by
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Function.comp_apply,
          Matrix.map_apply, tvSplitMatrix_inl, tvSplitMatrix_inr_inl, tvSplitMatrix_inr_inr,
          Int.cast_ite, Int.cast_neg, Int.cast_one, Int.cast_zero, ite_mul, neg_one_mul,
          one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        ring, coboundaryMatrix_real_mulVec hD]
      rfl
    simp only [P, Set.mem_ofPred_eq, mem_upAugmentLPFeasible_iff, Pi.le_def, Sum.forall, hmul,
      uBox, Sum.elim_inl, Sum.elim_inr, Pi.one_apply, Int.cast_zero, Int.cast_one]
    exact ⟨fun ⟨⟨heq, h01⟩, hvu⟩ ↦ ⟨⟨fun v ↦ (h01.1 v).1, fun e ↦ (h01.2.1 e).1,
        fun e ↦ (h01.2.2 e).1⟩, ⟨hvu, fun e ↦ (h01.2.1 e).2, fun e ↦ (h01.2.2 e).2⟩,
        fun e ↦ by linarith [heq e], fun e ↦ by linarith [heq e]⟩,
      fun ⟨⟨h0v, h0p, h0m⟩, ⟨huv, hup, hum⟩, hge, hle⟩ ↦ ⟨⟨fun e ↦ by linarith [hge e, hle e],
        ⟨fun v ↦ ⟨h0v v, (huv v).trans (hu_le1 v)⟩, fun e ↦ ⟨h0p e, hup e⟩,
          fun e ↦ ⟨h0m e, hum e⟩⟩⟩, huv⟩⟩
  have hhull : integerHull P = P :=
    hP_tu ▸ (isTotallyUnimodular_tvSplitMatrix hD).integerHull_box_inter_eq 0 uBox 0 0
  let hcands_fin := Set.toFinite {Y : Set V | ∀ v, charVec Y v ≤ u v}
  obtain ⟨X, hX_mem, hX_min⟩ := Finset.exists_min_image hcands_fin.toFinset
    (fun Y ↦ tvObjective D F G (xHat + charVec Y))
    ⟨∅, hcands_fin.mem_toFinset.mpr fun v ↦ by rcases hu v with h | h <;> simp [h]⟩
  have hX_u : ∀ v, charVec X v ≤ u v := hcands_fin.mem_toFinset.mp hX_mem
  let zStar : V ⊕ Arc D ⊕ Arc D → ℝ := Sum.elim (fun v ↦ (charVec X v : ℝ))
    (Sum.elim (fun e ↦ (charVec (outCut D X) e : ℝ)) fun e ↦ (charVec (inCut D X) e : ℝ))
  have hzStar_bin : zStar ∈ upAugmentBinaryFeasible D := ⟨⟨fun e ↦ by
      simp only [zStar, Sum.elim_inl, Sum.elim_inr]
      exact_mod_cast charVec_sub_eq_outCut_sub_inCut D X e,
    fun j ↦ by rcases j with v | (e | e) <;> simp only [zStar, Sum.elim_inl, Sum.elim_inr] <;>
      exact ⟨by exact_mod_cast charVec_nonneg _ _, by exact_mod_cast charVec_le_one _ _⟩⟩,
    fun j ↦ by rcases j with v | (e | e) <;>
      simp only [zStar, Sum.elim_inl, Sum.elim_inr, charVec_apply] <;> split_ifs <;> simp⟩
  have hzStar_P : zStar ∈ P := ⟨hzStar_bin.1, fun v ↦ by dsimp [zStar]; exact_mod_cast hX_u v⟩
  have hzStar_comp : ∀ e : Arc D, zStar (.inr (.inl e)) * zStar (.inr (.inr e)) = 0 := fun e ↦ by
    simp only [zStar, Sum.elim_inr, Sum.elim_inl]
    by_cases hout : e ∈ outCut D X
    · rw [charVec_of_notMem (Set.disjoint_left.mp (disjoint_outCut_inCut D X) hout)]; simp
    · rw [charVec_of_notMem hout]; simp
  have hzStar_obj : upAugmentLPObjective D F G xHat zStar =
      tvObjective D F G (xHat + charVec X) - tvObjective D F G xHat := by
    have h := (upAugmentLPObjective_eq_tvObjective_sub D F G xHat hzStar_bin hzStar_comp).2
    rwa [show {v : V | zStar (.inl v) = 1} = X by
      ext v; dsimp [zStar]; by_cases hv : v ∈ X <;> simp [hv]] at h
  have hint_ge : P ∩ intPoints (V ⊕ Arc D ⊕ Arc D) ⊆
      {z | upAugmentLPObjective D F G xHat zStar ≤ upAugmentLPObjective D F G xHat z} := by
    rintro z ⟨hzP, hzZ⟩
    obtain ⟨w, rfl⟩ : ∃ w : V ⊕ Arc D ⊕ Arc D → ℤ, z = fun j ↦ (w j : ℝ) := by
      rw [mem_intPoints_iff] at hzZ
      choose w hw using hzZ
      exact ⟨w, funext fun j ↦ (hw j).symm⟩
    have hw_bin : (fun j ↦ (w j : ℝ)) ∈ upAugmentBinaryFeasible D := ⟨hzP.1, fun j ↦ by
      have h0 : 0 ≤ w j := Int.cast_le.mp (show ((0 : ℤ) : ℝ) ≤ (w j : ℝ) by
        rw [Int.cast_zero]; exact (hzP.1.2 j).1)
      have h1 : w j ≤ 1 := Int.cast_le.mp (show (w j : ℝ) ≤ ((1 : ℤ) : ℝ) by
        rw [Int.cast_one]; exact (hzP.1.2 j).2)
      rcases (show w j = 0 ∨ w j = 1 by omega) with h | h <;> simp [h]⟩
    have hz'_bin := (enforceComplementarity_preserves_feasible D (Q := 0) (xHat := xHat)).2.1 hw_bin
    have hz'_le := (augmentLPObjective_enforceComplementarity_le D F hG xHat
      (z := fun j ↦ (w j : ℝ)) fun e ↦ ⟨(hzP.1.2 (.inr (.inl e))).1, (hzP.1.2 (.inr (.inr e))).1⟩).1
    obtain ⟨hv_Y, hz'_obj⟩ := upAugmentLPObjective_eq_tvObjective_sub D F G xHat hz'_bin
      (enforceComplementarity_mul_eq_zero D _)
    have hY_u : ∀ v,
        charVec {v | enforceComplementarity D (fun j ↦ (w j : ℝ)) (.inl v) = 1} v ≤ u v :=
      fun v ↦ by
        have hhi : enforceComplementarity D (fun j ↦ (w j : ℝ)) (.inl v) ≤ (u v : ℝ) := hzP.2 v
        rw [hv_Y v] at hhi
        exact_mod_cast hhi
    have := hX_min _ (hcands_fin.mem_toFinset.mpr hY_u)
    simp only [Set.mem_ofPred_eq]
    linarith
  let coeff : V ⊕ Arc D ⊕ Arc D → ℝ := Sum.elim (fun v ↦ fwdDiff (F v) (xHat v : ℝ))
    (Sum.elim (fun e ↦ fwdDiff (G e) ((xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ)))
      (fun e ↦ bwdDiff (G e) ((xHat e.1.1 : ℝ) - (xHat e.1.2 : ℝ))))
  have hconv_sup : Convex ℝ
      {z | upAugmentLPObjective D F G xHat zStar ≤ upAugmentLPObjective D F G xHat z} := by
    simp_rw [show ∀ z, upAugmentLPObjective D F G xHat z = ∑ j, coeff j * z j from fun z ↦ by
      simp [upAugmentLPObjective_apply, coeff, Fintype.sum_sum_type, Finset.sum_add_distrib]]
    exact linear_sum_convex_ge coeff _
  exact ⟨X, zStar, hX_u, ⟨hzStar_bin, hzStar_P⟩, fun _ ↦ rfl, hzStar_comp, hzStar_obj,
    fun z hz ↦ convexHull_min hint_ge hconv_sup (by rw [← integerHull_def, hhull]; exact hz),
    fun Y hY ↦ hX_min Y (hcands_fin.mem_toFinset.mpr hY)⟩

/-- Binary LP-relaxation exactness for the box-guarded up augmentation subproblem. -/
theorem exists_binary_optimal_upAugmentLP {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsLoopless) {Q : ℕ} (F : V → ℝ → ℝ) {G : Arc D → ℝ → ℝ}
    (hG : ∀ e : Arc D, ConvexOn ℝ Set.univ (G e)) {xHat : V → ℤ} (hxHat : xHat ∈ intBox V Q) :
    ∃ (X : Set V) (zStar : V ⊕ Arc D ⊕ Arc D → ℝ),
      xHat + charVec X ∈ intBox V Q ∧
      zStar ∈ upAugmentBinaryFeasible D ∩ upAugmentBoxLPFeasible D Q xHat ∧
      (∀ v : V, zStar (.inl v) = (charVec X v : ℝ)) ∧
      (∀ e : Arc D, zStar (.inr (.inl e)) * zStar (.inr (.inr e)) = 0) ∧
      upAugmentLPObjective D F G xHat zStar =
        tvObjective D F G (xHat + charVec X) - tvObjective D F G xHat ∧
      (∀ z ∈ upAugmentBoxLPFeasible D Q xHat,
        upAugmentLPObjective D F G xHat zStar ≤ upAugmentLPObjective D F G xHat z) ∧
      (∀ Y : Set V, xHat + charVec Y ∈ intBox V Q →
        tvObjective D F G (xHat + charVec X) ≤ tvObjective D F G (xHat + charVec Y)) := by
  classical
  let u : V → ℤ := fun v ↦ if xHat v < (Q : ℤ) then 1 else 0
  have hP_eq : {z ∈ upAugmentLPFeasible D | ∀ v, z (.inl v) ≤ (u v : ℝ)} =
      upAugmentBoxLPFeasible D Q xHat := by
    ext z
    refine and_congr_right fun hz ↦ forall_congr' fun v ↦ ?_
    have hz01 := hz.2 (.inl v)
    have hx := mem_intBox_iff.mp hxHat v
    dsimp [u]
    split_ifs with hlt
    · simp only [Int.cast_one]
      exact ⟨fun _ ↦ by
        linarith [show (xHat v : ℝ) ≤ (Q : ℝ) - 1 by exact_mod_cast (by omega : xHat v ≤ Q - 1)],
        fun _ ↦ hz01.2⟩
    · have hQ : (xHat v : ℝ) = (Q : ℝ) := by exact_mod_cast le_antisymm hx.2 (not_lt.mp hlt)
      simp only [Int.cast_zero]
      exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  have hY_iff : ∀ Y : Set V, (∀ v, charVec Y v ≤ u v) ↔ xHat + charVec Y ∈ intBox V Q := fun Y ↦ by
    rw [mem_intBox_iff]
    refine forall_congr' fun v ↦ ?_
    have hx := mem_intBox_iff.mp hxHat v
    have hc0 := charVec_nonneg Y v
    have hc1 := charVec_le_one Y v
    simp only [u, Pi.add_apply]
    split_ifs <;> omega
  obtain ⟨X, zStar, hXu, hzP, hvX, hcomp, hobj, hall, hmin⟩ :=
    exists_binary_optimal_upAugmentBounded hD F hG xHat (u := u) fun v ↦ by
      dsimp [u]; split_ifs <;> simp
  rw [hP_eq] at hzP hall
  exact ⟨X, zStar, (hY_iff X).mp hXu, hzP, hvX, hcomp, hobj, hall,
    fun Y hY ↦ hmin Y ((hY_iff Y).mpr hY)⟩

/-- Binary LP-relaxation exactness for the box-guarded down augmentation subproblem. -/
theorem exists_binary_optimal_downAugmentLP {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsLoopless) {Q : ℕ} (F : V → ℝ → ℝ) {G : Arc D → ℝ → ℝ}
    (hG : ∀ e : Arc D, ConvexOn ℝ Set.univ (G e)) {xHat : V → ℤ} (hxHat : xHat ∈ intBox V Q) :
    ∃ (X : Set V) (zStar : V ⊕ Arc D ⊕ Arc D → ℝ), xHat - charVec X ∈ intBox V Q ∧
      zStar ∈ downAugmentBinaryFeasible D ∩ downAugmentBoxLPFeasible D xHat ∧
      (∀ v : V, zStar (.inl v) = (charVec X v : ℝ)) ∧
      (∀ e : Arc D, zStar (.inr (.inl e)) * zStar (.inr (.inr e)) = 0) ∧
      downAugmentLPObjective D F G xHat zStar =
        tvObjective D F G (xHat - charVec X) - tvObjective D F G xHat ∧
      (∀ z ∈ downAugmentBoxLPFeasible D xHat,
        downAugmentLPObjective D F G xHat zStar ≤ downAugmentLPObjective D F G xHat z) ∧
      (∀ Y : Set V, xHat - charVec Y ∈ intBox V Q →
        tvObjective D F G (xHat - charVec X) ≤ tvObjective D F G (xHat - charVec Y)) := by
  obtain ⟨hinv, hobj, hJ, hlp, hbin, hG_neg⟩ := down_up_duality D (Q : ℤ) F G xHat
  have hxHat' : (fun v ↦ (Q : ℤ) - xHat v) ∈ intBox V Q := mem_intBox_iff.mpr fun v ↦ by
    have := mem_intBox_iff.mp hxHat v; exact ⟨by omega, by omega⟩
  have hbox_iff : ∀ Y : Set V,
      ((fun v ↦ (Q : ℤ) - xHat v) + charVec Y ∈ intBox V Q) ↔ xHat - charVec Y ∈ intBox V Q :=
    fun _ ↦ by
      simp only [mem_intBox_iff, Pi.add_apply, Pi.sub_apply]
      exact forall_congr' fun _ ↦
        ⟨fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩, fun ⟨_, _⟩ ↦ ⟨by omega, by omega⟩⟩
  obtain ⟨X, zUp, hX_up, ⟨hzUp_bin, hzUp_P⟩, hv_X, hzUp_comp, hzUp_obj, hall_up, hmin_up⟩ :=
    exists_binary_optimal_upAugmentLP hD (fun v t ↦ F v (((Q : ℤ) : ℝ) - t)) (hG_neg hG) hxHat'
  have hbox_lp : ∀ z, z ∈ downAugmentBoxLPFeasible D xHat ↔
      arcSwap D z ∈ upAugmentBoxLPFeasible D Q (fun v ↦ (Q : ℤ) - xHat v) := fun z ↦ by
    rw [mem_downAugmentBoxLPFeasible_iff, mem_upAugmentBoxLPFeasible_iff, hlp z]
    exact and_congr_right' <| forall_congr' fun _ ↦ by
      dsimp [arcSwap]; push_cast; exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
  have hsub : ∀ Y : Set V, (fun v ↦ (Q : ℤ) - (xHat - charVec Y) v) =
      (fun v ↦ (Q : ℤ) - xHat v) + charVec Y := fun _ ↦ by ext v; simp; ring
  refine ⟨X, arcSwap D zUp, (hbox_iff X).mp hX_up,
    ⟨(hbin _).mpr (by rwa [hinv]), (hbox_lp _).mpr (by rwa [hinv])⟩, hv_X,
    fun e ↦ by dsimp [arcSwap]; rw [mul_comm]; exact hzUp_comp e, ?_,
    fun z hz ↦ by rw [← hobj, ← hobj z, hinv]; exact hall_up _ ((hbox_lp z).mp hz), fun Y hY ↦ by
      rw [← hJ (xHat - charVec X), ← hJ (xHat - charVec Y), hsub X, hsub Y]
      exact hmin_up Y ((hbox_iff Y).mpr hY)⟩
  rw [← hobj, hinv, hzUp_obj, ← hJ (xHat - charVec X), hsub X, ← hJ xHat]

/-- Binary LP-relaxation exactness for the unguarded `[0, 1]` up augmentation subproblem. -/
theorem exists_binary_optimal_upAugmentLP_univ {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsLoopless) (F : V → ℝ → ℝ) {G : Arc D → ℝ → ℝ}
    (hG : ∀ e : Arc D, ConvexOn ℝ Set.univ (G e)) (xHat : V → ℤ) :
    ∃ (X : Set V) (z : V ⊕ Arc D ⊕ Arc D → ℝ), z ∈ upAugmentBinaryFeasible D ∧
      (∀ v : V, z (.inl v) = (charVec X v : ℝ)) ∧
      (∀ e : Arc D, z (.inr (.inl e)) * z (.inr (.inr e)) = 0) ∧
      upAugmentLPObjective D F G xHat z =
        tvObjective D F G (xHat + charVec X) - tvObjective D F G xHat ∧
      (∀ w ∈ upAugmentLPFeasible D,
        upAugmentLPObjective D F G xHat z ≤ upAugmentLPObjective D F G xHat w) ∧
      ∀ Y : Set V, tvObjective D F G (xHat + charVec X) ≤ tvObjective D F G (xHat + charVec Y) := by
  obtain ⟨X, z, -, ⟨hbin, _⟩, hvX, hcomp, hobj, hall, hmin⟩ :=
    exists_binary_optimal_upAugmentBounded hD F hG xHat (u := fun _ ↦ 1) fun _ ↦ Or.inr rfl
  exact ⟨X, z, hbin, hvX, hcomp, hobj,
    fun w hw ↦ hall w ⟨hw, fun v ↦ by simpa using (hw.2 (.inl v)).2⟩,
    fun Y ↦ hmin Y fun v ↦ charVec_le_one Y v⟩

/-- Binary LP-relaxation exactness for the unguarded `[0, 1]` down augmentation subproblem. -/
theorem exists_binary_optimal_downAugmentLP_univ {D : Digraph V} [DecidableRel D.Adj]
    (hD : D.IsLoopless) (F : V → ℝ → ℝ) {G : Arc D → ℝ → ℝ}
    (hG : ∀ e : Arc D, ConvexOn ℝ Set.univ (G e)) (xHat : V → ℤ) :
    ∃ (X : Set V) (z : V ⊕ Arc D ⊕ Arc D → ℝ), z ∈ downAugmentBinaryFeasible D ∧
      (∀ v : V, z (.inl v) = (charVec X v : ℝ)) ∧
      (∀ e : Arc D, z (.inr (.inl e)) * z (.inr (.inr e)) = 0) ∧
      downAugmentLPObjective D F G xHat z =
        tvObjective D F G (xHat - charVec X) - tvObjective D F G xHat ∧
      (∀ w ∈ downAugmentLPFeasible D,
        downAugmentLPObjective D F G xHat z ≤ downAugmentLPObjective D F G xHat w) ∧
      ∀ Y : Set V, tvObjective D F G (xHat - charVec X) ≤ tvObjective D F G (xHat - charVec Y) := by
  obtain ⟨hinv, hobj, hJ, hlp, hbin, hG_neg⟩ := down_up_duality D 0 F G xHat
  obtain ⟨X, zUp, hzUp_bin, hv_X, hzUp_comp, hzUp_obj, hall_up, hmin_up⟩ :=
    exists_binary_optimal_upAugmentLP_univ hD (fun v t ↦ F v ((0 : ℤ) - t)) (hG_neg hG)
      (fun v ↦ 0 - xHat v)
  have hsub : ∀ Y : Set V, (fun v ↦ (0 : ℤ) - (xHat - charVec Y) v) =
      (fun v ↦ 0 - xHat v) + charVec Y := fun _ ↦ by ext v; simp; ring
  refine ⟨X, arcSwap D zUp, (hbin _).mpr (by rwa [hinv]), hv_X,
    fun e ↦ by dsimp [arcSwap]; rw [mul_comm]; exact hzUp_comp e,
    by rw [← hobj, hinv, hzUp_obj, ← hJ (xHat - charVec X), hsub X, ← hJ xHat],
    fun z hz ↦ by rw [← hobj, ← hobj z, hinv]; exact hall_up _ ((hlp z).mp hz), fun Y ↦ by
      rw [← hJ (xHat - charVec X), ← hJ (xHat - charVec Y), hsub X, hsub Y]; exact hmin_up Y⟩

end FiniteSubproblemLPs
end AugmentationSubproblems

end

end Papers.arxiv_2508_05822
