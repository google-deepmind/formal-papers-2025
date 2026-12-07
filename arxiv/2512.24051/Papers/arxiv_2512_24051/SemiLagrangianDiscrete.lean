module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Basti, Fabio Camilli, "$$L^p$$
   error estimates for numerical approximation of convex Hamilton–Jacobi equations",
   arXiv:2512.24051, https://arxiv.org/abs/2512.24051, DOI:
   https://doi.org/10.1007/s00211-026-01569-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24051.SemiLagrangian

import TauCeti.Data.EReal.Operations

/-!
# Time-Discrete Semi-Lagrangian Scheme: Stability, Semiconcavity, and $O(\Delta t^{1/2})$ Error

Section 3.1 (lines 635–684) time-discrete control problem `\eqref{dynh}`–`\eqref{HJh}`,
dynamic programming equivalence, compact attainment without closedness of `lagrangianDom H₀`,
Lemma 3.1 (`\label{lemma:prop_semilag}`), sharp $O(\Delta t)$ control comparison, and
Theorem 3.2 (`\label{stima_Linfty_semilag}`) for Alessio Basti and Fabio Camilli, *"$L^p$ error
estimates for numerical approximation of convex Hamilton–Jacobi equations"*
(`arXiv:2512.24051v2`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Discrete control problem and Bellman scheme**: `slDiscreteAdmissible`, `slDiscreteTraj`,
  `slDiscreteCost`, `slValue`, `slStep`, `slScheme`, `slScheme_terminal`, `slScheme_eq_slStep`,
  `slValue_eq_slScheme`, `exists_slStep_min_of_continuous`, `exists_slStep_min`,
  `exists_mem_closedBall_slDiscreteCost_min`, `exists_slDiscreteCost_min`,
  `exists_slOptControl`, and `slStep_eq_inf_univ_of_superlinear`.
- **Lemma 3.1 (`\label{lemma:prop_semilag}`)**: `isLatticePeriodic_slValue`, `abs_slValue_le`,
  `lipschitzWith_slValue`, `abs_slValue_sub_le`, `isPeriodicSemiConcaveDiff_slValue`,
  `isPeriodicSemiconcave_slValue`, and `lemma_prop_semilag`.
- **Sharp $O(\Delta t)$ comparison and Theorem 3.2 (`\label{stima_Linfty_semilag}`)**:
  `bolzaValue_le_slValue_add`, `slValue_le_bolzaValue_add`, `abs_slValue_sub_bolzaValue_le`,
  `thm_stima_Linfty_semilag`, and `thm_stima_Linfty_semilag_eLpNorm`.

## Source correspondence

- `error_et_adjoint_6.tex` (`arXiv:2512.24051v2`), lines 635–684:
  - Equations `\eqref{dynh}`–`\eqref{HJh}` (lines 635–660): `slDiscreteAdmissible`,
    `slDiscreteTraj`, `slDiscreteCost`, `slValue`, `slStep`, `slScheme`, `slValue_eq_slScheme`,
    `exists_slDiscreteCost_min`.
  - Lemma 3.1 (`\label{lemma:prop_semilag}`, lines 663–676): `lemma_prop_semilag` (`(i)`
    `abs_slValue_le`, `(ii)` `lipschitzWith_slValue` and `abs_slValue_sub_le`, `(iii)`
    `isPeriodicSemiConcaveDiff_slValue` and `isPeriodicSemiconcave_slValue` under
    `IsSemiconcavePotential`).
  - Theorem 3.2 (`\label{stima_Linfty_semilag}`, lines 679–684): `abs_slValue_sub_bolzaValue_le`,
    `thm_stima_Linfty_semilag`, and `thm_stima_Linfty_semilag_eLpNorm`.

## Formalization notes

In Lemma 3.1(iii) (`\label{lemma:prop_semilag}`, line 674), uniform semiconcavity of `slValue`
requires semiconcavity of the running potential `V` (`IsSemiconcavePotential Kv Cv V`) in addition
to the Lipschitz assumption `(V1)` (`IsPaperPotential Kv V`); under `(V1)` alone `u_0^{\Delta t}`
can fail semiconcavity (counterexample in `Papers/arxiv-2512.24051/Errata.lean` and
`README.md#formalization-notes`). Lemma 3.1(i)–(ii) and Theorem 3.2 hold under
`(H1)`–`(H2)`, `(V1)`, and `(G1)` alone.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_24051

open Filter Finset InnerProductSpace MeasureTheory MeasureTheory.Measure Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Discrete Control Problem, Dynamic Programming, and Compact Attainment -/

section DiscreteControl

variable {d : ℕ}

private lemma bddBelow_range_of_periodic {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous f) (hf_per : Dynamics.IsLatticePeriodic f) :
    BddBelow (Set.range f) := by
  obtain ⟨M, -, hM⟩ := hf_per.exists_abs_le hf_cont
  exact ⟨-M, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hM x)).1⟩

/-- Admissibility of discrete controls `α : Fin (N - n) → EuclideanSpace ℝ (Fin d)` on steps
`{n, ..., N - 1}`: every component lies in `lagrangianDom H₀`, guarding against
`(⊤ : EReal).toReal = 0`. -/
def slDiscreteAdmissible (H₀ : EuclideanSpace ℝ (Fin d) → ℝ) (n N : ℕ)
    (α : Fin (N - n) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ j : Fin (N - n), α j ∈ lagrangianDom H₀

lemma slDiscreteAdmissible_def (H₀ : EuclideanSpace ℝ (Fin d) → ℝ) (n N : ℕ)
    (α : Fin (N - n) → EuclideanSpace ℝ (Fin d)) :
    slDiscreteAdmissible H₀ n N α = ∀ j : Fin (N - n), α j ∈ lagrangianDom H₀ := by
  rw [slDiscreteAdmissible]

lemma slDiscreteAdmissible_iff {H₀ : EuclideanSpace ℝ (Fin d) → ℝ} {n N : ℕ}
    {α : Fin (N - n) → EuclideanSpace ℝ (Fin d)} :
    slDiscreteAdmissible H₀ n N α ↔ ∀ j : Fin (N - n), α j ∈ lagrangianDom H₀ := by
  rw [slDiscreteAdmissible_def]

lemma slDiscreteAdmissible_zero {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀ : IsPaperHamiltonian H₀) (n N : ℕ) :
    slDiscreteAdmissible H₀ n N (0 : Fin (N - n) → EuclideanSpace ℝ (Fin d)) :=
  fun _ ↦ zero_mem_lagrangianDom hH₀

theorem slDiscreteAdmissible_iff_of_lagrangianDom_eq_univ
    {H₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hdom : lagrangianDom H₀ = Set.univ)
    (n N : ℕ) (α : Fin (N - n) → EuclideanSpace ℝ (Fin d)) :
    slDiscreteAdmissible H₀ n N α := by
  rw [slDiscreteAdmissible_iff, hdom]; exact fun _ ↦ mem_univ _

/-- Discrete trajectory `X_{n + j}^{x, n}[α] = x - dt • ∑ i, (if i < j then α i else 0)` for
`\eqref{dynh}`. -/
def slDiscreteTraj (x : EuclideanSpace ℝ (Fin d)) (dt : ℝ) {m : ℕ}
    (α : Fin m → EuclideanSpace ℝ (Fin d)) (j : ℕ) : EuclideanSpace ℝ (Fin d) :=
  x - dt • ∑ i : Fin m, if i.1 < j then α i else 0

lemma slDiscreteTraj_def (x : EuclideanSpace ℝ (Fin d)) (dt : ℝ) {m : ℕ}
    (α : Fin m → EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    slDiscreteTraj x dt α j = x - dt • ∑ i : Fin m, if i.1 < j then α i else 0 := by
  rw [slDiscreteTraj]

@[simp, grind =]
lemma slDiscreteTraj_apply (x : EuclideanSpace ℝ (Fin d)) (dt : ℝ) {m : ℕ}
    (α : Fin m → EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    slDiscreteTraj x dt α j = x - dt • ∑ i : Fin m, if i.1 < j then α i else 0 := by
  rw [slDiscreteTraj_def]

lemma slDiscreteTraj_zero (x : EuclideanSpace ℝ (Fin d)) (dt : ℝ) {m : ℕ}
    (α : Fin m → EuclideanSpace ℝ (Fin d)) : slDiscreteTraj x dt α 0 = x := by
  simp [slDiscreteTraj_apply]

lemma slDiscreteTraj_succ (x : EuclideanSpace ℝ (Fin d)) (dt : ℝ) {m : ℕ}
    (α : Fin m → EuclideanSpace ℝ (Fin d)) {j : ℕ} (hj : j < m) :
    slDiscreteTraj x dt α (j + 1) = slDiscreteTraj x dt α j - dt • α ⟨j, hj⟩ := by
  simp only [slDiscreteTraj_apply]
  have hsingle : (∑ i : Fin m, if i.1 = j then α i else 0) = α ⟨j, hj⟩ := by
    rw [Finset.sum_eq_single ⟨j, hj⟩ (fun i _ hne ↦ by simp [Fin.ext_iff.not.mp hne])
      (fun h ↦ (h (Finset.mem_univ _)).elim), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  have hsplit : (∑ i : Fin m, if i.1 < j + 1 then α i else 0) =
      (∑ i : Fin m, if i.1 < j then α i else 0) + α ⟨j, hj⟩ := by
    rw [← hsingle, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h1 : i.1 < j <;> by_cases h2 : i.1 = j
    · omega
    · simp [h1, h2, Nat.lt_succ_of_lt h1]
    · subst h2; simp
    · simp [h1, h2, show ¬ i.1 < j + 1 by omega]
  rw [hsplit, smul_add, sub_sub]

lemma slDiscreteTraj_succ_tail (x : EuclideanSpace ℝ (Fin d)) (dt : ℝ) {m : ℕ}
    (α : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    slDiscreteTraj x dt α (j + 1) =
      slDiscreteTraj (x - dt • α 0) dt (fun k ↦ α k.succ) j := by
  simp only [slDiscreteTraj_apply, Fin.sum_univ_succ, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte,
    Fin.val_succ, Nat.add_lt_add_iff_right, smul_add, sub_sub]

lemma slDiscreteTraj_intShift (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) (dt : ℝ) {m : ℕ}
    (α : Fin m → EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    slDiscreteTraj (Dynamics.intShift k x) dt α j =
      Dynamics.intShift k (slDiscreteTraj x dt α j) := by
  simp only [slDiscreteTraj_apply, Dynamics.intShift_def]; abel

lemma slDiscreteTraj_sub (x y : EuclideanSpace ℝ (Fin d)) (dt : ℝ) {m : ℕ}
    (α : Fin m → EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    slDiscreteTraj x dt α j - slDiscreteTraj y dt α j = x - y := by
  simp only [slDiscreteTraj_apply]; abel

lemma slDiscreteTraj_add_right (x y : EuclideanSpace ℝ (Fin d)) (dt : ℝ) {m : ℕ}
    (α : Fin m → EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    slDiscreteTraj (x + y) dt α j = slDiscreteTraj x dt α j + y := by
  simp only [slDiscreteTraj_apply]; abel

lemma slDiscreteTraj_sub_right (x y : EuclideanSpace ℝ (Fin d)) (dt : ℝ) {m : ℕ}
    (α : Fin m → EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    slDiscreteTraj (x - y) dt α j = slDiscreteTraj x dt α j - y := by
  simp only [slDiscreteTraj_apply]; abel

lemma norm_slDiscreteTraj_sub_self_le (x : EuclideanSpace ℝ (Fin d)) {dt : ℝ} (hdt : 0 ≤ dt)
    {m : ℕ} (α : Fin m → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    ‖slDiscreteTraj x dt α k - x‖ ≤ ∑ i : Fin m, dt * ‖α i‖ := by
  rw [slDiscreteTraj_apply, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hdt]
  calc dt * ‖∑ i : Fin m, if i.1 < k then α i else 0‖
      ≤ dt * ∑ i : Fin m, ‖if i.1 < k then α i else 0‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hdt
    _ ≤ dt * ∑ i : Fin m, ‖α i‖ := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun i _ ↦ by split_ifs <;> simp [norm_nonneg]) hdt
    _ = ∑ i : Fin m, dt * ‖α i‖ := Finset.mul_sum _ _ _

/-- Discrete Bolza cost functional `J^{\Delta t}(\alpha; x, n)` on `{n, ..., N - 1}`. -/
def slDiscreteCost (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (α : Fin (N - n) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ j : Fin (N - n), dt * (lagrangianOf H₀ (α j) + V (slDiscreteTraj x dt α j.1))) +
    g (slDiscreteTraj x dt α (N - n))

lemma slDiscreteCost_def (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (α : Fin (N - n) → EuclideanSpace ℝ (Fin d)) :
    slDiscreteCost H₀ V g dt N x n α =
      (∑ j : Fin (N - n), dt * (lagrangianOf H₀ (α j) + V (slDiscreteTraj x dt α j.1))) +
        g (slDiscreteTraj x dt α (N - n)) := by
  rw [slDiscreteCost]

@[simp, grind =]
lemma slDiscreteCost_apply (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (α : Fin (N - n) → EuclideanSpace ℝ (Fin d)) :
    slDiscreteCost H₀ V g dt N x n α =
      (∑ j : Fin (N - n), dt * (lagrangianOf H₀ (α j) + V (slDiscreteTraj x dt α j.1))) +
        g (slDiscreteTraj x dt α (N - n)) := by
  rw [slDiscreteCost_def]

lemma slDiscreteCost_intShift (k : Fin d → ℤ) (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ)
    (hV_per : Dynamics.IsLatticePeriodic V) (hg_per : Dynamics.IsLatticePeriodic g)
    (dt : ℝ) (N : ℕ) (x : EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (α : Fin (N - n) → EuclideanSpace ℝ (Fin d)) :
    slDiscreteCost H₀ V g dt N (Dynamics.intShift k x) n α =
      slDiscreteCost H₀ V g dt N x n α := by
  simp only [slDiscreteCost_apply, slDiscreteTraj_intShift, hV_per _ k, hg_per _ k]

lemma slDiscreteCost_zero_ctrl (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    slDiscreteCost H₀ V g dt N x n 0 =
      ((N - n : ℕ) : ℝ) * dt * (lagrangianOf H₀ 0 + V x) + g x := by
  simp [slDiscreteCost_apply, mul_assoc]

private lemma slDiscreteTraj_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (x : EuclideanSpace ℝ (Fin d))
    (dt : ℝ) (α : Fin m₁ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    slDiscreteTraj x dt α k = slDiscreteTraj x dt (fun i : Fin m₂ ↦ α (i.cast h.symm)) k := by
  subst h; rfl

private lemma slDiscreteCost_succ {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {dt : ℝ} {N n : ℕ}
    (hn : n < N) (x : EuclideanSpace ℝ (Fin d)) (α : Fin (N - n) → EuclideanSpace ℝ (Fin d)) :
    slDiscreteCost H₀ V g dt N x n α =
      slDiscreteCost H₀ V g dt N (x - dt • α ⟨0, by omega⟩) (n + 1)
        (fun j ↦ α ⟨j.1 + 1, by omega⟩) + dt * (lagrangianOf H₀ (α ⟨0, by omega⟩) + V x) := by
  have hm : N - (n + 1) + 1 = N - n := by omega
  let e : Fin ((N - (n + 1)) + 1) ≃ Fin (N - n) := (Fin.castOrderIso hm).toEquiv
  let α₀ : EuclideanSpace ℝ (Fin d) := α ⟨0, by omega⟩
  let α_tail : Fin (N - (n + 1)) → EuclideanSpace ℝ (Fin d) := fun j ↦ α ⟨j.1 + 1, by omega⟩
  let β : Fin (N - (n + 1) + 1) → EuclideanSpace ℝ (Fin d) := fun i ↦ α (e i)
  have htr : ∀ k, slDiscreteTraj x dt α k = slDiscreteTraj x dt β k := fun k ↦ by
    simpa [β, e] using slDiscreteTraj_cast hm.symm x dt α k
  have htr_tail : ∀ k, slDiscreteTraj x dt β (k + 1) =
      slDiscreteTraj (x - dt • α₀) dt α_tail k := fun k ↦ by
    simpa [β, α₀, α_tail, show β 0 = α₀ from rfl,
      show ∀ j, β j.succ = α_tail j from fun _ ↦ rfl] using slDiscreteTraj_succ_tail x dt β k
  rw [slDiscreteCost_apply, slDiscreteCost_apply]
  have hsum : (∑ j : Fin (N - n),
        dt * (lagrangianOf H₀ (α j) + V (slDiscreteTraj x dt α j.1))) =
      ∑ i : Fin (N - (n + 1) + 1),
        dt * (lagrangianOf H₀ (β i) + V (slDiscreteTraj x dt β i.1)) :=
    (Fintype.sum_equiv e _ _ fun i ↦ by rw [show (e i).1 = i.1 from rfl, htr i.1]).symm
  rw [hsum, Fin.sum_univ_succ, htr (N - n), congrArg (slDiscreteTraj x dt β) hm.symm,
    htr_tail (N - (n + 1))]
  have hsum_tail : (∑ j : Fin (N - (n + 1)),
        dt * (lagrangianOf H₀ (β j.succ) + V (slDiscreteTraj x dt β j.succ.1))) =
      ∑ j : Fin (N - (n + 1)),
        dt * (lagrangianOf H₀ (α_tail j) + V (slDiscreteTraj (x - dt • α₀) dt α_tail j.1)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [show β j.succ = α_tail j from rfl, Fin.val_succ, htr_tail j.1]
  rw [show slDiscreteTraj x dt β (0 : Fin (N - (n + 1) + 1)).1 = x by simp, hsum_tail,
    show β 0 = α₀ from rfl]
  change (dt * (lagrangianOf H₀ α₀ + V x) + _) + _ = _; ring

/-- Time-discrete Bolza value function `u_n^{\Delta t}(x)` from `\eqref{valueh}`. -/
def slValue (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ) (N n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {r : ℝ | ∃ α : Fin (N - n) → EuclideanSpace ℝ (Fin d),
    slDiscreteAdmissible H₀ n N α ∧ r = slDiscreteCost H₀ V g dt N x n α}

lemma slValue_def (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ) (N n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    slValue H₀ V g dt N n x =
      sInf {r : ℝ | ∃ α : Fin (N - n) → EuclideanSpace ℝ (Fin d),
        slDiscreteAdmissible H₀ n N α ∧ r = slDiscreteCost H₀ V g dt N x n α} := by
  rw [slValue]

theorem slValue_of_le (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ) {N n : ℕ} (hN : N ≤ n)
    (x : EuclideanSpace ℝ (Fin d)) : slValue H₀ V g dt N n x = g x := by
  have hsub : N - n = 0 := Nat.sub_eq_zero_of_le hN
  have hcost : ∀ α : Fin (N - n) → EuclideanSpace ℝ (Fin d),
      slDiscreteCost H₀ V g dt N x n α = g x := fun α ↦ by
    have hempty : IsEmpty (Fin (N - n)) := by rw [hsub]; infer_instance
    simp [slDiscreteCost_apply, hsub]
  have hadm0 : slDiscreteAdmissible H₀ n N (0 : Fin (N - n) → EuclideanSpace ℝ (Fin d)) :=
    fun j ↦ False.elim (by have := j.2; omega)
  rw [slValue_def]
  exact le_antisymm
    (csInf_le ⟨g x, by rintro _ ⟨α, -, rfl⟩; rw [hcost]⟩ ⟨0, hadm0, (hcost 0).symm⟩)
    (le_csInf ⟨g x, ⟨0, hadm0, (hcost 0).symm⟩⟩ (by rintro _ ⟨α, -, rfl⟩; rw [hcost]))

@[simp, grind =]
theorem slValue_terminal (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : slValue H₀ V g dt N N x = g x :=
  slValue_of_le H₀ V g dt le_rfl x

/-- Single backward semi-Lagrangian dynamic programming step `\eqref{HJh}`. -/
def slStep (H₀ V : EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sInf {r : ℝ | ∃ α ∈ lagrangianDom H₀, r = v (x - dt • α) + dt * (lagrangianOf H₀ α + V x)}

lemma slStep_def (H₀ V : EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ)
    (v : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    slStep H₀ V dt v x =
      sInf {r : ℝ | ∃ α ∈ lagrangianDom H₀,
        r = v (x - dt • α) + dt * (lagrangianOf H₀ α + V x)} := by
  rw [slStep]

theorem slStep_eq_inf_univ_of_superlinear {H₀ V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hdom : lagrangianDom H₀ = Set.univ) (dt : ℝ) (v : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    slStep H₀ V dt v x =
      sInf {r : ℝ | ∃ α : EuclideanSpace ℝ (Fin d),
        r = v (x - dt • α) + dt * (lagrangianOf H₀ α + V x)} := by
  simp only [slStep_def, hdom, mem_univ, true_and]

/-- Backward dynamic programming scheme iterates `u_n^{\Delta t}` of `\eqref{HJh}`. -/
def slScheme (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ) (N n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Nat.iterate (slStep H₀ V dt) (N - n) g x

lemma slScheme_def (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ) (N n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    slScheme H₀ V g dt N n x = Nat.iterate (slStep H₀ V dt) (N - n) g x := by
  rw [slScheme]

theorem slScheme_of_le (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ) {N n : ℕ}
    (hN : N ≤ n) (x : EuclideanSpace ℝ (Fin d)) : slScheme H₀ V g dt N n x = g x := by
  rw [slScheme_def, Nat.sub_eq_zero_of_le hN]; rfl

@[simp, grind =]
theorem slScheme_terminal (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : slScheme H₀ V g dt N N x = g x :=
  slScheme_of_le H₀ V g dt le_rfl x

theorem slScheme_eq_slStep (H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ) (dt : ℝ) {N n : ℕ}
    (hn : n < N) (x : EuclideanSpace ℝ (Fin d)) :
    slScheme H₀ V g dt N n x = slStep H₀ V dt (slScheme H₀ V g dt N (n + 1)) x := by
  rw [slScheme_def, show N - n = (N - (n + 1)) + 1 by omega, Function.iterate_succ_apply']; rfl

private lemma bddBelow_slStep_of_bddBelow {H₀ V : EuclideanSpace ℝ (Fin d) → ℝ}
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hV_bdd : BddBelow (Set.range V))
    (hv_bdd : BddBelow (Set.range v)) {dt : ℝ} (hdt : 0 ≤ dt) (x : EuclideanSpace ℝ (Fin d)) :
    BddBelow {r : ℝ | ∃ α ∈ lagrangianDom H₀,
      r = v (x - dt • α) + dt * (lagrangianOf H₀ α + V x)} := by
  obtain ⟨Mv, hMv⟩ := hV_bdd; obtain ⟨mv, hmv⟩ := hv_bdd
  refine ⟨mv + dt * (-H₀ 0 + Mv), fun _ ⟨α, hα, hr⟩ ↦ hr ▸ ?_⟩
  linarith [hmv ⟨x - dt • α, rfl⟩, mul_le_mul_of_nonneg_left
    (add_le_add (neg_apply_zero_le_lagrangianOf hα) (hMv ⟨x, rfl⟩)) hdt]

private lemma bddBelow_slScheme_range {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hne : (lagrangianDom H₀).Nonempty) (hV_bdd : BddBelow (Set.range V))
    (hg_bdd : BddBelow (Set.range g)) {dt : ℝ} (hdt : 0 ≤ dt) (k : ℕ) :
    BddBelow (Set.range (Nat.iterate (slStep H₀ V dt) k g)) := by
  obtain ⟨q₀, hq₀⟩ := hne; obtain ⟨Mv, hMv⟩ := hV_bdd; obtain ⟨Mg, hMg⟩ := hg_bdd
  suffices h : ∃ M : ℝ, ∀ y, M ≤ Nat.iterate (slStep H₀ V dt) k g y from
    ⟨h.choose, by rintro _ ⟨y, rfl⟩; exact h.choose_spec y⟩
  induction k with
  | zero => exact ⟨Mg, fun y ↦ hMg ⟨y, rfl⟩⟩
  | succ k ih =>
    obtain ⟨Mk, hMk⟩ := ih
    refine ⟨Mk + dt * (-H₀ 0 + Mv), fun y ↦ ?_⟩
    rw [Function.iterate_succ_apply', slStep_def]
    refine le_csInf ⟨_, ⟨q₀, hq₀, rfl⟩⟩ fun _ ⟨α, hα, hr⟩ ↦ hr ▸ ?_
    linarith [hMk (y - dt • α), mul_le_mul_of_nonneg_left
      (add_le_add (neg_apply_zero_le_lagrangianOf hα) (hMv ⟨y, rfl⟩)) hdt]

private lemma bddBelow_slDiscreteSet {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_bdd : BddBelow (Set.range V)) (hg_bdd : BddBelow (Set.range g))
    {dt : ℝ} (hdt : 0 ≤ dt) (N n : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    BddBelow {r : ℝ | ∃ α : Fin (N - n) → EuclideanSpace ℝ (Fin d),
      slDiscreteAdmissible H₀ n N α ∧ r = slDiscreteCost H₀ V g dt N x n α} := by
  obtain ⟨Mv, hMv⟩ := hV_bdd; obtain ⟨Mg, hMg⟩ := hg_bdd
  refine ⟨((N - n : ℕ) : ℝ) * dt * (-H₀ 0 + Mv) + Mg, fun _ ⟨α, hα, hr⟩ ↦ ?_⟩
  rw [hr, slDiscreteCost_apply]
  have hc : ∑ _j : Fin (N - n), dt * (-H₀ 0 + Mv) = ((N - n : ℕ) : ℝ) * dt * (-H₀ 0 + Mv) := by
    simp [mul_assoc]
  have hsum : ((N - n : ℕ) : ℝ) * dt * (-H₀ 0 + Mv) ≤
      ∑ j : Fin (N - n), dt * (lagrangianOf H₀ (α j) + V (slDiscreteTraj x dt α j.1)) :=
    hc ▸ Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
      (add_le_add (neg_apply_zero_le_lagrangianOf (hα j)) (hMv ⟨_, rfl⟩)) hdt
  linarith [hMg ⟨slDiscreteTraj x dt α (N - n), rfl⟩]

theorem slValue_eq_slScheme_of_bddBelow {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hne : (lagrangianDom H₀).Nonempty) (hV_bdd : BddBelow (Set.range V))
    (hg_bdd : BddBelow (Set.range g)) {dt : ℝ} (hdt : 0 ≤ dt)
    {N n : ℕ} (hn : n ≤ N) (x : EuclideanSpace ℝ (Fin d)) :
    slValue H₀ V g dt N n x = slScheme H₀ V g dt N n x := by
  obtain ⟨q₀, hq₀⟩ := hne
  suffices h : ∀ m n : ℕ, m = N - n → n ≤ N → ∀ x : EuclideanSpace ℝ (Fin d),
      slValue H₀ V g dt N n x = slScheme H₀ V g dt N n x from h (N - n) n rfl hn x
  intro m; induction m with
  | zero =>
    intro n hm _ x; have hNn : N ≤ n := by omega
    rw [slValue_of_le H₀ V g dt hNn x, slScheme_of_le H₀ V g dt hNn x]
  | succ m ih =>
    intro n hm _ x; have hn_lt : n < N := by omega
    rw [slScheme_eq_slStep H₀ V g dt hn_lt x]
    have hnext : ∀ y, slValue H₀ V g dt N (n + 1) y = slScheme H₀ V g dt N (n + 1) y :=
      fun y ↦ ih (n + 1) (by omega) hn_lt y
    have hbdd_val := bddBelow_slDiscreteSet (H₀ := H₀) hV_bdd hg_bdd hdt N n x
    have hbdd_step := bddBelow_slStep_of_bddBelow (H₀ := H₀) hV_bdd
      (bddBelow_slScheme_range (H₀ := H₀) ⟨q₀, hq₀⟩ hV_bdd hg_bdd hdt (N - (n + 1))) hdt x
    apply le_antisymm
    · rw [slStep_def]
      refine le_csInf ⟨_, ⟨q₀, hq₀, rfl⟩⟩ fun r ⟨α₀, hα₀, hr⟩ ↦ ?_
      rw [hr, ← hnext (x - dt • α₀)]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨_, ⟨α_tail, hα_tail, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
        (⟨_, ⟨fun _ ↦ q₀, fun _ ↦ hq₀, rfl⟩⟩ :
          {r : ℝ | ∃ α : Fin (N - (n + 1)) → EuclideanSpace ℝ (Fin d),
            slDiscreteAdmissible H₀ (n + 1) N α ∧
              r = slDiscreteCost H₀ V g dt N (x - dt • α₀) (n + 1) α}.Nonempty)
        (by rw [← slValue_def]; exact lt_add_of_pos_right _ hε)
      let e : Fin ((N - (n + 1)) + 1) ≃ Fin (N - n) := (Fin.castOrderIso (by omega)).toEquiv
      let α : Fin (N - n) → EuclideanSpace ℝ (Fin d) := (Fin.cons α₀ α_tail) ∘ e.symm
      have hα_adm : slDiscreteAdmissible H₀ n N α := fun j ↦ by
        obtain ⟨i, rfl⟩ := e.surjective j
        exact Fin.cases (by simpa [α] using hα₀) (fun k ↦ by simpa [α] using hα_tail k) i
      have hcost := slDiscreteCost_succ (H₀ := H₀) (V := V) (g := g) (dt := dt) hn_lt x α
      rw [show α ⟨0, by omega⟩ = α₀ from rfl,
        show (fun j : Fin (N - (n + 1)) ↦ α ⟨j.1 + 1, by omega⟩) = α_tail from rfl] at hcost
      have hle : slValue H₀ V g dt N n x ≤ slDiscreteCost H₀ V g dt N x n α := by
        rw [slValue_def]; exact csInf_le hbdd_val ⟨α, hα_adm, rfl⟩
      linarith
    · rw [slValue_def]
      refine le_csInf ⟨_, ⟨fun _ ↦ q₀, fun _ ↦ hq₀, rfl⟩⟩ fun r ⟨α, hα, hr⟩ ↦ ?_
      rw [hr, slDiscreteCost_succ hn_lt x α]
      have hstep_le : slStep H₀ V dt (slScheme H₀ V g dt N (n + 1)) x ≤
          slScheme H₀ V g dt N (n + 1) (x - dt • α ⟨0, by omega⟩) +
            dt * (lagrangianOf H₀ (α ⟨0, by omega⟩) + V x) := by
        rw [slStep_def]; exact csInf_le hbdd_step ⟨α ⟨0, by omega⟩, hα _, rfl⟩
      have htail_le : slValue H₀ V g dt N (n + 1) (x - dt • α ⟨0, by omega⟩) ≤
          slDiscreteCost H₀ V g dt N (x - dt • α ⟨0, by omega⟩) (n + 1)
            (fun j ↦ α ⟨j.1 + 1, by omega⟩) :=
        csInf_le (bddBelow_slDiscreteSet (H₀ := H₀) hV_bdd hg_bdd hdt N (n + 1) _)
          ⟨_, fun j ↦ hα _, rfl⟩
      rw [← hnext _] at hstep_le
      linarith

/-- Equivalence of the discrete control value function `\eqref{valueh}` and backward dynamic
programming scheme `\eqref{HJh}`. -/
theorem slValue_eq_slScheme {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {dt : ℝ} (hdt : 0 < dt)
    {N n : ℕ} (hn : n ≤ N) (x : EuclideanSpace ℝ (Fin d)) :
    slValue H₀ V g dt N n x = slScheme H₀ V g dt N n x :=
  slValue_eq_slScheme_of_bddBelow ⟨0, zero_mem_lagrangianDom hH₀⟩
    (bddBelow_range_of_periodic hV.continuous hV.isLatticePeriodic)
    (bddBelow_range_of_periodic hg.continuous hg.isLatticePeriodic) hdt.le hn x

private lemma lowerSemicontinuous_slStep_obj {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (V v : EuclideanSpace ℝ (Fin d) → ℝ) (hv_cont : Continuous v)
    {dt : ℝ} (hdt : 0 < dt) (x : EuclideanSpace ℝ (Fin d)) :
    LowerSemicontinuous fun α : EuclideanSpace ℝ (Fin d) ↦
      ((v (x - dt • α) + dt * V x : ℝ) : EReal) + (dt : EReal) * lagrangianEReal H₀ α := by
  have hc1 : Continuous fun α : EuclideanSpace ℝ (Fin d) ↦
      ((v (x - dt • α) + dt * V x : ℝ) : EReal) := EReal.continuous_coe_iff.mpr
    ((hv_cont.comp (continuous_const.sub (continuous_id.const_smul dt))).add continuous_const)
  have hmul : Continuous fun y : EReal ↦ (dt : EReal) * y :=
    continuous_iff_continuousAt.mpr fun y ↦ (EReal.continuousAt_mul (p := ((dt : EReal), y))
      (Or.inl (EReal.coe_ne_zero.mpr hdt.ne')) (Or.inl (EReal.coe_ne_zero.mpr hdt.ne'))
      (Or.inl (EReal.coe_ne_bot dt)) (Or.inl (EReal.coe_ne_top dt))).comp
      (continuousAt_const.prodMk continuousAt_id)
  have hlsc_L : LowerSemicontinuous (lagrangianEReal H₀) := by
    rw [funext (lagrangianEReal_def H₀)]
    exact TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _
  exact hc1.lowerSemicontinuous.add' (hmul.comp_lowerSemicontinuous hlsc_L
    fun _ _ hab ↦ mul_le_mul_of_nonneg_left hab (EReal.coe_nonneg.mpr hdt.le)) fun _ ↦
    EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _)) (Or.inl (EReal.coe_ne_bot _))

private lemma exists_slStep_min_in_ball {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (V v : EuclideanSpace ℝ (Fin d) → ℝ) (hv_cont : Continuous v) {dt : ℝ} (hdt : 0 < dt)
    (x q₀ : EuclideanSpace ℝ (Fin d)) (hq₀ : q₀ ∈ lagrangianDom H₀)
    {R : ℝ} (hq₀_ball : q₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
    (hout : ∀ α' ∈ lagrangianDom H₀, R < ‖α'‖ →
      v (x - dt • q₀) + dt * (lagrangianOf H₀ q₀ + V x) <
        v (x - dt • α') + dt * (lagrangianOf H₀ α' + V x)) :
    ∃ α ∈ lagrangianDom H₀, ‖α‖ ≤ R ∧
      slStep H₀ V dt v x = v (x - dt • α) + dt * (lagrangianOf H₀ α + V x) := by
  let φ : EuclideanSpace ℝ (Fin d) → EReal := fun α ↦
    ((v (x - dt • α) + dt * V x : ℝ) : EReal) + (dt : EReal) * lagrangianEReal H₀ α
  obtain ⟨α, hα_ball, hα_min⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨q₀, hq₀_ball⟩
    (isCompact_closedBall 0 R)
    ((lowerSemicontinuous_slStep_obj (H₀ := H₀) V v hv_cont hdt x).lowerSemicontinuousOn _)
  have hφ_coe : ∀ α' ∈ lagrangianDom H₀,
      φ α' = ((v (x - dt • α') + dt * (lagrangianOf H₀ α' + V x) : ℝ) : EReal) :=
    fun α' hα' ↦ by
      dsimp only [φ]; rw [← coe_lagrangianOf_eq hα', ← EReal.coe_mul, ← EReal.coe_add]
      congr 1; ring
  have hle_q₀ : φ α ≤ φ q₀ := isMinOn_iff.mp hα_min q₀ hq₀_ball
  have hα_dom : α ∈ lagrangianDom H₀ := by
    rw [mem_lagrangianDom_iff]; intro htop
    have htop' : φ α = ⊤ := by
      simp only [φ, htop, EReal.coe_mul_top_of_pos hdt, EReal.coe_add_top]
    rw [htop', hφ_coe q₀ hq₀, top_le_iff] at hle_q₀; exact EReal.coe_ne_top _ hle_q₀
  have hle_all : ∀ α' ∈ lagrangianDom H₀,
      v (x - dt • α) + dt * (lagrangianOf H₀ α + V x) ≤
        v (x - dt • α') + dt * (lagrangianOf H₀ α' + V x) := by
    intro α' hα'
    by_cases hball : α' ∈ closedBall (0 : EuclideanSpace ℝ (Fin d)) R
    · have hle : φ α ≤ φ α' := isMinOn_iff.mp hα_min α' hball
      rwa [hφ_coe α hα_dom, hφ_coe α' hα', EReal.coe_le_coe_iff] at hle
    · rw [mem_closedBall, dist_zero_right, not_le] at hball
      rw [hφ_coe α hα_dom, hφ_coe q₀ hq₀, EReal.coe_le_coe_iff] at hle_q₀
      exact hle_q₀.trans (hout α' hα' hball).le
  refine ⟨α, hα_dom, mem_closedBall_zero_iff.mp hα_ball, ?_⟩
  rw [slStep_def]
  exact le_antisymm
    (csInf_le ⟨_, by rintro _ ⟨α', hα', rfl⟩; exact hle_all α' hα'⟩ ⟨α, hα_dom, rfl⟩)
    (le_csInf ⟨_, ⟨α, hα_dom, rfl⟩⟩ (by rintro _ ⟨α', hα', rfl⟩; exact hle_all α' hα'))

/-- Compact attainment for a single semi-Lagrangian Bellman step `slStep` without assuming
`lagrangianDom H₀` is closed, for any continuous bounded-below `v` and `0 < dt`. -/
theorem exists_slStep_min_of_continuous {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀_conv : ConvexOn ℝ Set.univ H₀) (V v : EuclideanSpace ℝ (Fin d) → ℝ)
    (hv_cont : Continuous v) (hv_bdd : BddBelow (Set.range v))
    {dt : ℝ} (hdt : 0 < dt) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ α ∈ lagrangianDom H₀,
      slStep H₀ V dt v x = v (x - dt • α) + dt * (lagrangianOf H₀ α + V x) := by
  have hH₀_cont : Continuous H₀ := continuousOn_univ.mp (hH₀_conv.continuousOn isOpen_univ)
  obtain ⟨q₀, hq₀, _⟩ := Dynamics.exists_fenchelConjugate_innerₗ_toReal_eq_neg_zero hH₀_conv
  rw [← lagrangianEReal_def, ← mem_lagrangianDom_iff] at hq₀
  obtain ⟨Mv, hMv⟩ := hv_bdd
  obtain ⟨C₁, hC₁⟩ := exists_linear_le_lagrangianOf hH₀_cont 1
  let U₀ : ℝ := v (x - dt • q₀) + dt * (lagrangianOf H₀ q₀ + V x)
  obtain ⟨α, hα, -, heq⟩ := exists_slStep_min_in_ball (H₀ := H₀) V v hv_cont hdt x q₀ hq₀
    (mem_closedBall_zero_iff.mpr (le_max_left ‖q₀‖ ((U₀ - Mv) / dt - V x + C₁ + 1)))
    fun α' hα' hlt ↦ by
      have h3 : U₀ - Mv < dt * (‖α'‖ - C₁ + V x) := (div_lt_iff₀' hdt).mp (by
        linarith [le_max_right ‖q₀‖ ((U₀ - Mv) / dt - V x + C₁ + 1)])
      have hL := hC₁ α' hα'; rw [one_mul] at hL; nlinarith [hMv ⟨x - dt • α', rfl⟩]
  exact ⟨α, hα, heq⟩

/-- Uniform compact attainment for `slStep`: when `v` is `Ksp`-Lipschitz, there exists a radius
`R ≥ 0` depending only on `H₀` and `Ksp` (independent of `V, v, dt, x`) attaining `slStep`. -/
theorem exists_slStep_min {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hH₀ : IsPaperHamiltonian H₀) (Ksp : ℝ≥0) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ (V v : EuclideanSpace ℝ (Fin d) → ℝ), LipschitzWith Ksp v →
      ∀ {dt : ℝ}, 0 < dt → ∀ x : EuclideanSpace ℝ (Fin d),
        ∃ α ∈ lagrangianDom H₀, ‖α‖ ≤ R ∧
          slStep H₀ V dt v x = v (x - dt • α) + dt * (lagrangianOf H₀ α + V x) := by
  obtain ⟨CL, hCL⟩ := exists_linear_le_lagrangianOf hH₀.continuous ((Ksp : ℝ) + 1)
  refine ⟨max 0 (CL + lagrangianOf H₀ 0), le_max_left 0 _, fun V v hv {dt} hdt x ↦ ?_⟩
  refine exists_slStep_min_in_ball (H₀ := H₀) V v hv.continuous hdt x 0
    (zero_mem_lagrangianDom hH₀) (mem_closedBall_self (le_max_left 0 _)) fun α' hα' hlt ↦ ?_
  have hdist := hv.dist_le_mul x (x - dt • α')
  rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hdt.le] at hdist
  have hv_lo : v x - (Ksp : ℝ) * dt * ‖α'‖ ≤ v (x - dt • α') := by linarith [(abs_le.mp hdist).2]
  have hL := hCL α' hα'
  have hmul := mul_lt_mul_of_pos_left (by linarith [(le_max_right 0 _).trans_lt hlt] :
    lagrangianOf H₀ 0 + V x < ‖α'‖ - CL + V x) hdt
  simp only [smul_zero, sub_zero]; nlinarith [mul_le_mul_of_nonneg_left hL hdt.le]

private lemma sub_mul_dt_le {T dt : ℝ} {N n : ℕ} (hdt : 0 ≤ dt) (hNT : (N : ℝ) * dt = T)
    (hn : n ≤ N) : ((N - n : ℕ) : ℝ) * dt ≤ T := by
  have hNn : (n : ℝ) + ((N - n : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast Nat.add_sub_of_le hn
  rw [← hNT, ← hNn, add_mul]; linarith [mul_nonneg (Nat.cast_nonneg n) hdt]

/-- Uniform spatial Lipschitz continuity of `slValue H₀ V g dt N n` for all `n ≤ N`. -/
theorem lipschitzWith_slValue {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T dt : ℝ} {N n : ℕ}
    (hdt : 0 ≤ dt) (hNT : (N : ℝ) * dt = T) (hn : n ≤ N) :
    LipschitzWith (Real.toNNReal (T * (Kv : ℝ) + (Kg : ℝ))) (slValue H₀ V g dt N n) := by
  have hK_nn : 0 ≤ T * (Kv : ℝ) + (Kg : ℝ) := by
    have : 0 ≤ T := hNT ▸ mul_nonneg (Nat.cast_nonneg N) hdt; positivity
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ hK_nn, Real.dist_eq, dist_eq_norm]
  have hV_bdd := bddBelow_range_of_periodic hV.continuous hV.isLatticePeriodic
  have hg_bdd := bddBelow_range_of_periodic hg.continuous hg.isLatticePeriodic
  have hlen := sub_mul_dt_le hdt hNT hn
  have hside : ∀ a b : EuclideanSpace ℝ (Fin d),
      slValue H₀ V g dt N n a - slValue H₀ V g dt N n b ≤ (T * (Kv : ℝ) + (Kg : ℝ)) * ‖a - b‖ :=
    fun a b ↦ by
      rw [sub_le_comm, slValue_def, slValue_def]
      refine le_csInf ⟨_, ⟨0, slDiscreteAdmissible_zero hH₀ n N, rfl⟩⟩ ?_
      rintro _ ⟨α, hα, rfl⟩
      have hle := csInf_le (bddBelow_slDiscreteSet hV_bdd hg_bdd hdt N n a) ⟨α, hα, rfl⟩
      have hterm : ∀ j : Fin (N - n),
          dt * (lagrangianOf H₀ (α j) + V (slDiscreteTraj a dt α j.1)) -
          dt * (lagrangianOf H₀ (α j) + V (slDiscreteTraj b dt α j.1)) ≤
            dt * ((Kv : ℝ) * ‖a - b‖) := fun j ↦ by
        have hd := hV.lipschitzWith.dist_le_mul
          (slDiscreteTraj a dt α j.1) (slDiscreteTraj b dt α j.1)
        rw [Real.dist_eq, dist_eq_norm, slDiscreteTraj_sub] at hd
        rw [← mul_sub, add_sub_add_left_eq_sub]
        exact mul_le_mul_of_nonneg_left (abs_le.mp hd).2 hdt
      have hc : ∑ _j : Fin (N - n), dt * ((Kv : ℝ) * ‖a - b‖) =
          (((N - n : ℕ) : ℝ) * dt) * ((Kv : ℝ) * ‖a - b‖) := by simp [mul_assoc]
      have hsum_diff : (∑ j : Fin (N - n), dt * (lagrangianOf H₀ (α j) +
            V (slDiscreteTraj a dt α j.1))) -
          (∑ j : Fin (N - n), dt * (lagrangianOf H₀ (α j) +
            V (slDiscreteTraj b dt α j.1))) ≤ T * (Kv : ℝ) * ‖a - b‖ := by
        rw [← Finset.sum_sub_distrib]
        linarith [Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm j,
          mul_le_mul_of_nonneg_right hlen (by positivity : 0 ≤ (Kv : ℝ) * ‖a - b‖)]
      have hdg := hg.lipschitzWith.dist_le_mul
        (slDiscreteTraj a dt α (N - n)) (slDiscreteTraj b dt α (N - n))
      rw [Real.dist_eq, dist_eq_norm, slDiscreteTraj_sub] at hdg
      linarith [slDiscreteCost_apply H₀ V g dt N a n α, slDiscreteCost_apply H₀ V g dt N b n α,
        (abs_le.mp hdg).2]
  exact abs_le.mpr ⟨by linarith [norm_sub_rev x y ▸ hside y x], hside x y⟩

/-- Uniform compact attainment of an optimal discrete control sequence `α` for `slValue`:
every component satisfies `‖α j‖ ≤ R` for a radius `R ≥ 0` independent of `dt, N, n, x`. -/
theorem exists_mem_closedBall_slDiscreteCost_min {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) (T : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ {dt : ℝ} {N : ℕ}, 0 < dt → (N : ℝ) * dt = T →
      ∀ n : ℕ, n ≤ N → ∀ x : EuclideanSpace ℝ (Fin d),
        ∃ α : Fin (N - n) → EuclideanSpace ℝ (Fin d),
          slDiscreteAdmissible H₀ n N α ∧ (∀ j, ‖α j‖ ≤ R) ∧
            slValue H₀ V g dt N n x = slDiscreteCost H₀ V g dt N x n α := by
  obtain ⟨R, hR0, hstep_min⟩ :=
    exists_slStep_min hH₀ (Real.toNNReal (max T 0 * (Kv : ℝ) + (Kg : ℝ)))
  refine ⟨R, hR0, fun {dt N} hdt hNT n hn x ↦ ?_⟩
  have hmax : max T 0 = T := max_eq_left (hNT ▸ mul_nonneg (Nat.cast_nonneg N) hdt.le)
  suffices h : ∀ m n : ℕ, m = N - n → n ≤ N → ∀ x : EuclideanSpace ℝ (Fin d),
      ∃ α : Fin (N - n) → EuclideanSpace ℝ (Fin d),
        slDiscreteAdmissible H₀ n N α ∧ (∀ j, ‖α j‖ ≤ R) ∧
          slValue H₀ V g dt N n x = slDiscreteCost H₀ V g dt N x n α from h (N - n) n rfl hn x
  intro m; induction m with
  | zero =>
    intro n hm _ x; have hNn : N ≤ n := by omega
    refine ⟨0, fun j ↦ False.elim (by have := j.2; omega),
      fun j ↦ False.elim (by have := j.2; omega), ?_⟩
    rw [slValue_of_le H₀ V g dt hNn x, slDiscreteCost_zero_ctrl, Nat.sub_eq_zero_of_le hNn]; simp
  | succ m ih =>
    intro n hm hn_le x; have hn_lt : n < N := by omega
    have hlip : LipschitzWith (Real.toNNReal (max T 0 * (Kv : ℝ) + (Kg : ℝ)))
        (slScheme H₀ V g dt N (n + 1)) := by
      have heq : slScheme H₀ V g dt N (n + 1) = slValue H₀ V g dt N (n + 1) :=
        funext fun y ↦ (slValue_eq_slScheme hH₀ hV hg hdt hn_lt y).symm
      rw [heq, hmax]; exact lipschitzWith_slValue hH₀ hV hg hdt.le hNT hn_lt
    obtain ⟨α₀, hα₀, hα₀_norm, hstep_eq⟩ := hstep_min V (slScheme H₀ V g dt N (n + 1)) hlip hdt x
    obtain ⟨α_tail, hα_tail, hα_tail_norm, htail_eq⟩ := ih (n + 1) (by omega) hn_lt (x - dt • α₀)
    let e : Fin ((N - (n + 1)) + 1) ≃ Fin (N - n) := (Fin.castOrderIso (by omega)).toEquiv
    let α : Fin (N - n) → EuclideanSpace ℝ (Fin d) := (Fin.cons α₀ α_tail) ∘ e.symm
    refine ⟨α, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := e.surjective j
      exact Fin.cases (by simpa [α] using hα₀) (fun k ↦ by simpa [α] using hα_tail k) i
    · obtain ⟨i, rfl⟩ := e.surjective j
      exact Fin.cases (by simpa [α] using hα₀_norm) (fun k ↦ by simpa [α] using hα_tail_norm k) i
    · rw [slValue_eq_slScheme hH₀ hV hg hdt hn_le x, slScheme_eq_slStep H₀ V g dt hn_lt x,
        hstep_eq, ← slValue_eq_slScheme hH₀ hV hg hdt hn_lt (x - dt • α₀), htail_eq,
        slDiscreteCost_succ hn_lt x α, show α ⟨0, by omega⟩ = α₀ from rfl,
        show (fun j : Fin (N - (n + 1)) ↦ α ⟨j.1 + 1, by omega⟩) = α_tail from rfl]

/-- Existence of an optimal discrete control `α` attaining `slValue H₀ V g dt N n x`, without
assuming `lagrangianDom H₀` is closed. -/
theorem exists_slDiscreteCost_min {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {dt : ℝ} (hdt : 0 < dt)
    {N n : ℕ} (hn : n ≤ N) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ α : Fin (N - n) → EuclideanSpace ℝ (Fin d),
      slDiscreteAdmissible H₀ n N α ∧
        slValue H₀ V g dt N n x = slDiscreteCost H₀ V g dt N x n α := by
  obtain ⟨_, -, h⟩ := exists_mem_closedBall_slDiscreteCost_min hH₀ hV hg ((N : ℝ) * dt)
  obtain ⟨α, hα, -, heq⟩ := h hdt rfl n hn x; exact ⟨α, hα, heq⟩

/-- Compact attainment of a discrete optimal control attaining `slValue H₀ V g dt N n x`
without assuming `lagrangianDom H₀` is closed. -/
theorem exists_slOptControl {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {dt : ℝ} (hdt : 0 < dt)
    {N n : ℕ} (hn : n ≤ N) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ α : Fin (N - n) → EuclideanSpace ℝ (Fin d),
      slDiscreteAdmissible H₀ n N α ∧
        slValue H₀ V g dt N n x = slDiscreteCost H₀ V g dt N x n α :=
  exists_slDiscreteCost_min hH₀ hV hg hdt hn x

end DiscreteControl

/-! ### Lemma 3.1: Uniform Bound, Space-Time Lipschitz, and Semiconcavity -/

section LemmaPropSemilag

variable {d : ℕ}

/-- `ℤ^d`-lattice periodicity of the discrete value function `slValue H₀ V g dt N n`. -/
theorem isLatticePeriodic_slValue {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_per : Dynamics.IsLatticePeriodic V) (hg_per : Dynamics.IsLatticePeriodic g)
    (dt : ℝ) (N n : ℕ) : Dynamics.IsLatticePeriodic (slValue H₀ V g dt N n) := fun x k ↦ by
  simp only [slValue_def]; congr 1; ext r
  exact exists_congr fun α ↦ and_congr_right fun _ ↦ by
    rw [slDiscreteCost_intShift k H₀ V g hV_per hg_per dt N x n α]

/-- **Lemma 3.1(i)**: Uniform `O(1 + T)` bound on `slValue H₀ V g dt N n x`, independent of
`dt, N, n, x`. -/
theorem abs_slValue_le {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {dt : ℝ} {N : ℕ}, 0 < dt → (N : ℝ) * dt = T →
      ∀ n : ℕ, n ≤ N → ∀ x : EuclideanSpace ℝ (Fin d),
        |slValue H₀ V g dt N n x| ≤ C * (1 + T) := by
  obtain ⟨Mv, hMv0, hMv⟩ := hV.isLatticePeriodic.exists_abs_le hV.continuous
  obtain ⟨Mg, -, hMg⟩ := hg.isLatticePeriodic.exists_abs_le hg.continuous
  have hV_bdd := bddBelow_range_of_periodic hV.continuous hV.isLatticePeriodic
  have hg_bdd := bddBelow_range_of_periodic hg.continuous hg.isLatticePeriodic
  let K : ℝ := max (|lagrangianOf H₀ 0| + Mv) (|H₀ 0| + Mv)
  let C : ℝ := max 1 (max K Mg)
  have hK_nn : 0 ≤ K := le_trans (by positivity) (le_max_left _ _)
  refine ⟨C, lt_of_lt_of_le one_pos (le_max_left 1 _), fun {dt N} hdt hNT n hn x ↦ ?_⟩
  have hlen := sub_mul_dt_le hdt.le hNT hn
  have hup : slValue H₀ V g dt N n x ≤ T * K + Mg := by
    rw [slValue_def]
    have h0 := csInf_le (bddBelow_slDiscreteSet hV_bdd hg_bdd hdt.le N n x)
      ⟨0, slDiscreteAdmissible_zero hH₀ n N, rfl⟩
    rw [slDiscreteCost_zero_ctrl] at h0
    have hLV : lagrangianOf H₀ 0 + V x ≤ K :=
      (add_le_add (le_abs_self _) (abs_le.mp (hMv x)).2).trans (le_max_left _ _)
    have hm1 := (mul_le_mul_of_nonneg_left hLV (by positivity :
      0 ≤ ((N - n : ℕ) : ℝ) * dt)).trans (mul_le_mul_of_nonneg_right hlen hK_nn)
    linarith [(abs_le.mp (hMg x)).2]
  have hlo : -(T * K + Mg) ≤ slValue H₀ V g dt N n x := by
    rw [slValue_def]
    refine le_csInf ⟨_, ⟨0, slDiscreteAdmissible_zero hH₀ n N, rfl⟩⟩ fun _ ⟨α, hα, hr⟩ ↦ ?_
    rw [hr, slDiscreteCost_apply]
    have hterm : ∀ j : Fin (N - n),
        dt * (-K) ≤ dt * (lagrangianOf H₀ (α j) + V (slDiscreteTraj x dt α j.1)) := fun j ↦
      mul_le_mul_of_nonneg_left (by
        linarith [neg_le_neg (le_abs_self (H₀ 0)), neg_apply_zero_le_lagrangianOf (hα j),
          (abs_le.mp (hMv (slDiscreteTraj x dt α j.1))).1,
          le_max_right (|lagrangianOf H₀ 0| + Mv) (|H₀ 0| + Mv)]) hdt.le
    have hc : ∑ _j : Fin (N - n), dt * (-K) = ((N - n : ℕ) : ℝ) * dt * (-K) := by simp [mul_assoc]
    have h1 := mul_le_mul_of_nonneg_right hlen hK_nn
    linarith [Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm j,
      (abs_le.mp (hMg (slDiscreteTraj x dt α (N - n)))).1]
  have hCK : T * K + Mg ≤ C * (1 + T) := by
    nlinarith [mul_le_mul_of_nonneg_left ((le_max_left K Mg).trans (le_max_right 1 _)) hT,
      (le_max_right K Mg).trans (le_max_right 1 _)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_slStep_sub_le {H₀ V : EuclideanSpace ℝ (Fin d) → ℝ} {Ksp : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) {Mv CL : ℝ} (hMv : ∀ x, |V x| ≤ Mv)
    (hCL : ∀ q ∈ lagrangianDom H₀, (Ksp : ℝ) * ‖q‖ - CL ≤ lagrangianOf H₀ q)
    {v : EuclideanSpace ℝ (Fin d) → ℝ} (hv_lip : LipschitzWith Ksp v)
    {dt : ℝ} (hdt : 0 ≤ dt) (x : EuclideanSpace ℝ (Fin d)) :
    |slStep H₀ V dt v x - v x| ≤ max 0 (max (|lagrangianOf H₀ 0| + Mv) (CL + Mv)) * dt := by
  let Ct : ℝ := max 0 (max (|lagrangianOf H₀ 0| + Mv) (CL + Mv))
  have hlb : ∀ α ∈ lagrangianDom H₀,
      v x - (CL + Mv) * dt ≤ v (x - dt • α) + dt * (lagrangianOf H₀ α + V x) := fun α hα ↦ by
    have hd := hv_lip.dist_le_mul x (x - dt • α)
    rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hdt] at hd
    nlinarith [(abs_le.mp hd).2,
      mul_le_mul_of_nonneg_left (add_le_add (hCL α hα) (abs_le.mp (hMv x)).1) hdt]
  have hup : slStep H₀ V dt v x - v x ≤ Ct * dt := by
    rw [slStep_def]
    have hbdd : BddBelow {r : ℝ | ∃ α ∈ lagrangianDom H₀,
        r = v (x - dt • α) + dt * (lagrangianOf H₀ α + V x)} :=
      ⟨v x - (CL + Mv) * dt, fun _ ⟨α, hα, hr⟩ ↦ hr ▸ hlb α hα⟩
    have h0 := csInf_le hbdd ⟨0, zero_mem_lagrangianDom hH₀, rfl⟩
    simp only [smul_zero, sub_zero] at h0
    have hCt1 : |lagrangianOf H₀ 0| + Mv ≤ Ct := (le_max_left _ _).trans (le_max_right 0 _)
    nlinarith [le_abs_self (lagrangianOf H₀ 0), (abs_le.mp (hMv x)).2,
      mul_le_mul_of_nonneg_right hCt1 hdt]
  have hlo : v x - Ct * dt ≤ slStep H₀ V dt v x := by
    rw [slStep_def]
    refine le_csInf ⟨_, ⟨0, zero_mem_lagrangianDom hH₀, rfl⟩⟩ fun _ ⟨α, hα, hr⟩ ↦ ?_
    have hCt2 : CL + Mv ≤ Ct := (le_max_right _ _).trans (le_max_right 0 _)
    rw [hr]; linarith [hlb α hα, mul_le_mul_of_nonneg_right hCt2 hdt]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Lemma 3.1(ii)** (`\eqref{estim_Lip_corrected}`): joint space-time Lipschitz regularity of
`slValue H₀ V g dt N n x` uniformly in `dt, N, n, m, x, y`. -/
theorem abs_slValue_sub_le {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {dt : ℝ} {N : ℕ}, 0 < dt → (N : ℝ) * dt = T →
      ∀ n : ℕ, n ≤ N → ∀ m : ℕ, m ≤ N → ∀ x y : EuclideanSpace ℝ (Fin d),
        |slValue H₀ V g dt N n x - slValue H₀ V g dt N m y| ≤
          C₁ * (‖x - y‖ + dt * |(n : ℝ) - m|) := by
  let Ksp : ℝ := T * (Kv : ℝ) + (Kg : ℝ)
  have hKsp_nn : 0 ≤ Ksp := by positivity
  obtain ⟨Mv, -, hMv⟩ := hV.isLatticePeriodic.exists_abs_le hV.continuous
  obtain ⟨CL, hCL⟩ := exists_linear_le_lagrangianOf hH₀.continuous Ksp
  let Ct : ℝ := max 0 (max (|lagrangianOf H₀ 0| + Mv) (CL + Mv))
  refine ⟨max Ksp Ct, hKsp_nn.trans (le_max_left _ _), fun {dt N} hdt hNT n hn m hm x y ↦ ?_⟩
  have hCL' : ∀ q ∈ lagrangianDom H₀, (Real.toNNReal Ksp : ℝ) * ‖q‖ - CL ≤ lagrangianOf H₀ q := by
    simpa [Real.coe_toNNReal Ksp hKsp_nn] using hCL
  have hstep : ∀ k : ℕ, k < N → ∀ z : EuclideanSpace ℝ (Fin d),
      |slValue H₀ V g dt N k z - slValue H₀ V g dt N (k + 1) z| ≤ Ct * dt := fun k hk z ↦ by
    rw [slValue_eq_slScheme hH₀ hV hg hdt hk.le z, slScheme_eq_slStep H₀ V g dt hk z,
      show slScheme H₀ V g dt N (k + 1) = slValue H₀ V g dt N (k + 1) from
        funext fun w ↦ (slValue_eq_slScheme hH₀ hV hg hdt hk w).symm]
    exact abs_slStep_sub_le hH₀ hMv hCL' (lipschitzWith_slValue hH₀ hV hg hdt.le hNT hk) hdt.le z
  have htime_ord : ∀ a b : ℕ, a ≤ b → b ≤ N →
      |slValue H₀ V g dt N a y - slValue H₀ V g dt N b y| ≤ Ct * (dt * ((b : ℝ) - a)) := by
    intro a b hab hbN; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab; clear hab
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ih (by omega); have h2 := hstep (a + k) (by omega) y
      rw [← Nat.add_assoc a k 1]
      have htri := abs_sub_le (slValue H₀ V g dt N a y)
        (slValue H₀ V g dt N (a + k) y) (slValue H₀ V g dt N (a + k + 1) y)
      linarith [show Ct * (dt * (((a + k + 1 : ℕ) : ℝ) - (a : ℝ))) =
        Ct * (dt * (((a + k : ℕ) : ℝ) - (a : ℝ))) + Ct * dt by push_cast; ring]
  have htime : |slValue H₀ V g dt N n y - slValue H₀ V g dt N m y| ≤
      Ct * (dt * |(n : ℝ) - m|) := by
    rcases le_total n m with hnm | hmn
    · rw [abs_sub_comm (n : ℝ) (m : ℝ), abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hnm))]
      exact htime_ord n m hnm hm
    · rw [abs_sub_comm (slValue H₀ V g dt N n y),
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hmn))]
      exact htime_ord m n hmn hn
  have hsp := (lipschitzWith_slValue hH₀ hV hg hdt.le hNT hn).dist_le_mul x y
  rw [Real.coe_toNNReal Ksp hKsp_nn, Real.dist_eq, dist_eq_norm] at hsp
  have htri := abs_sub_le (slValue H₀ V g dt N n x) (slValue H₀ V g dt N n y)
    (slValue H₀ V g dt N m y)
  linarith [mul_le_mul_of_nonneg_right (le_max_left Ksp Ct) (norm_nonneg (x - y)),
    mul_le_mul_of_nonneg_right (le_max_right Ksp Ct)
      (mul_nonneg hdt.le (abs_nonneg ((n : ℝ) - m)))]

/-- **Lemma 3.1(iii)** (symmetric second-difference semiconcavity): under
`IsSemiconcavePotential Kv Cv V`, `slValue H₀ V g dt N n` satisfies
`Dynamics.IsPeriodicSemiConcaveDiff (2 * Cg + T * max Cv 0)` uniformly for all `n ≤ N`. -/
theorem isPeriodicSemiConcaveDiff_slValue {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {Cv : ℝ} (hH₀ : IsPaperHamiltonian H₀)
    (hV : IsSemiconcavePotential Kv Cv V) (hg : IsPaperInitialDatum Kg Cg g)
    {T dt : ℝ} {N n : ℕ} (hdt : 0 ≤ dt) (hNT : (N : ℝ) * dt = T) (hn : n ≤ N) :
    Dynamics.IsPeriodicSemiConcaveDiff (2 * (Cg : ℝ) + T * max Cv 0)
      (slValue H₀ V g dt N n) := by
  have hVp := hV.toIsPaperPotential
  have hV_bdd := bddBelow_range_of_periodic hVp.continuous hVp.isLatticePeriodic
  have hg_bdd := bddBelow_range_of_periodic hg.continuous hg.isLatticePeriodic
  refine ⟨isLatticePeriodic_slValue hVp.isLatticePeriodic hg.isLatticePeriodic dt N n,
    fun x y ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  obtain ⟨_, ⟨α, hα, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
    (⟨_, ⟨0, slDiscreteAdmissible_zero hH₀ n N, rfl⟩⟩ :
      {r : ℝ | ∃ α : Fin (N - n) → EuclideanSpace ℝ (Fin d),
        slDiscreteAdmissible H₀ n N α ∧ r = slDiscreteCost H₀ V g dt N x n α}.Nonempty)
    (by rw [← slValue_def]; exact lt_add_of_pos_right _ (half_pos hε))
  have hp_le : slValue H₀ V g dt N n (x + y) ≤ slDiscreteCost H₀ V g dt N (x + y) n α := by
    rw [slValue_def]
    exact csInf_le (bddBelow_slDiscreteSet hV_bdd hg_bdd hdt N n (x + y)) ⟨α, hα, rfl⟩
  have hm_le : slValue H₀ V g dt N n (x - y) ≤ slDiscreteCost H₀ V g dt N (x - y) n α := by
    rw [slValue_def]
    exact csInf_le (bddBelow_slDiscreteSet hV_bdd hg_bdd hdt N n (x - y)) ⟨α, hα, rfl⟩
  have hterm : ∀ j : Fin (N - n),
      dt * (lagrangianOf H₀ (α j) + V (slDiscreteTraj (x + y) dt α j.1)) +
        dt * (lagrangianOf H₀ (α j) + V (slDiscreteTraj (x - y) dt α j.1)) -
        2 * (dt * (lagrangianOf H₀ (α j) + V (slDiscreteTraj x dt α j.1))) ≤
          dt * (max Cv 0 * ‖y‖ ^ 2) := fun j ↦ by
    rw [slDiscreteTraj_add_right, slDiscreteTraj_sub_right]
    have hsc := (hV.isPeriodicSemiConcaveDiff.mono (le_max_left Cv 0)).2
      (slDiscreteTraj x dt α j.1) y
    have heq : dt * (lagrangianOf H₀ (α j) + V (slDiscreteTraj x dt α j.1 + y)) +
        dt * (lagrangianOf H₀ (α j) + V (slDiscreteTraj x dt α j.1 - y)) -
        2 * (dt * (lagrangianOf H₀ (α j) + V (slDiscreteTraj x dt α j.1))) =
          dt * (V (slDiscreteTraj x dt α j.1 + y) + V (slDiscreteTraj x dt α j.1 - y) -
            2 * V (slDiscreteTraj x dt α j.1)) := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_left hsc hdt
  have hlen := sub_mul_dt_le hdt hNT hn
  have hV_sc : (∑ j : Fin (N - n), dt * (lagrangianOf H₀ (α j) +
        V (slDiscreteTraj (x + y) dt α j.1))) +
      (∑ j : Fin (N - n), dt * (lagrangianOf H₀ (α j) +
        V (slDiscreteTraj (x - y) dt α j.1))) -
      2 * (∑ j : Fin (N - n), dt * (lagrangianOf H₀ (α j) +
        V (slDiscreteTraj x dt α j.1))) ≤ T * max Cv 0 * ‖y‖ ^ 2 := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hc : ∑ _j : Fin (N - n), dt * (max Cv 0 * ‖y‖ ^ 2) =
        (((N - n : ℕ) : ℝ) * dt) * (max Cv 0 * ‖y‖ ^ 2) := by simp [mul_assoc]
    have h1 := mul_le_mul_of_nonneg_right hlen (by positivity : 0 ≤ max Cv 0 * ‖y‖ ^ 2)
    linarith [Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm j]
  have hg_sc := hg.isPeriodicSemiConcaveDiff.2 (slDiscreteTraj x dt α (N - n)) y
  rw [← slDiscreteTraj_add_right, ← slDiscreteTraj_sub_right] at hg_sc
  linarith [slDiscreteCost_apply H₀ V g dt N (x + y) n α,
    slDiscreteCost_apply H₀ V g dt N (x - y) n α, slDiscreteCost_apply H₀ V g dt N x n α]

/-- **Lemma 3.1(iii)** (interpolation semiconcavity): under `IsSemiconcavePotential Kv Cv V`,
`slValue H₀ V g dt N n` satisfies `IsPeriodicSemiconcave (Cg + (T / 2) * max Cv 0)` uniformly
for all `n ≤ N`. (Requires semiconcavity of `V`; `(V1)` alone is insufficient — see
`Papers/arxiv-2512.24051/Errata.lean`.) -/
theorem isPeriodicSemiconcave_slValue {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {Cv : ℝ} (hH₀ : IsPaperHamiltonian H₀)
    (hV : IsSemiconcavePotential Kv Cv V) (hg : IsPaperInitialDatum Kg Cg g)
    {T dt : ℝ} {N n : ℕ} (hdt : 0 ≤ dt) (hNT : (N : ℝ) * dt = T) (hn : n ≤ N) :
    IsPeriodicSemiconcave ((Cg : ℝ) + (T / 2) * max Cv 0) (slValue H₀ V g dt N n) := by
  rw [isPeriodicSemiconcave_iff_diff
    (lipschitzWith_slValue hH₀ hV.toIsPaperPotential hg hdt hNT hn).continuous,
    show 2 * ((Cg : ℝ) + (T / 2) * max Cv 0) = 2 * (Cg : ℝ) + T * max Cv 0 by ring]
  exact isPeriodicSemiConcaveDiff_slValue hH₀ hV hg hdt hNT hn

/-- **Lemma 3.1 (`\label{lemma:prop_semilag}`, lines 663–676)**: uniform bound, space-time
Lipschitz regularity `\eqref{estim_Lip_corrected}`, and uniform semiconcavity (requiring
`IsSemiconcavePotential Kv Cv V`; `(V1)` alone is insufficient — see
`Papers/arxiv-2512.24051/Errata.lean`) for `slValue H₀ V g dt N n`. -/
theorem lemma_prop_semilag {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {Cv : ℝ} (hH₀ : IsPaperHamiltonian H₀)
    (hV : IsSemiconcavePotential Kv Cv V) (hg : IsPaperInitialDatum Kg Cg g)
    {T : ℝ} (hT : 0 ≤ T) :
    (∃ C : ℝ, 0 < C ∧ ∀ {dt : ℝ} {N : ℕ}, 0 < dt → (N : ℝ) * dt = T →
      ∀ n : ℕ, n ≤ N → ∀ x : EuclideanSpace ℝ (Fin d),
        |slValue H₀ V g dt N n x| ≤ C * (1 + T)) ∧
    (∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {dt : ℝ} {N : ℕ}, 0 < dt → (N : ℝ) * dt = T →
      ∀ n : ℕ, n ≤ N → ∀ m : ℕ, m ≤ N → ∀ x y : EuclideanSpace ℝ (Fin d),
        |slValue H₀ V g dt N n x - slValue H₀ V g dt N m y| ≤
          C₁ * (‖x - y‖ + dt * |(n : ℝ) - m|)) ∧
    (∀ {dt : ℝ} {N : ℕ}, 0 < dt → (N : ℝ) * dt = T → ∀ n : ℕ, n ≤ N →
      Dynamics.IsPeriodicSemiConcaveDiff (2 * (Cg : ℝ) + T * max Cv 0)
        (slValue H₀ V g dt N n) ∧
      IsPeriodicSemiconcave ((Cg : ℝ) + (T / 2) * max Cv 0) (slValue H₀ V g dt N n)) :=
  ⟨abs_slValue_le hH₀ hV.toIsPaperPotential hg hT,
    abs_slValue_sub_le hH₀ hV.toIsPaperPotential hg hT,
    fun hdt hNT _ hn ↦ ⟨isPeriodicSemiConcaveDiff_slValue hH₀ hV hg hdt.le hNT hn,
      isPeriodicSemiconcave_slValue hH₀ hV hg hdt.le hNT hn⟩⟩

end LemmaPropSemilag

/-! ### Sharp $O(\Delta t)$ Control Comparison and Theorem 3.2 -/

section LinftyErrorEstimate

variable {d : ℕ}

private lemma integrableOn_pot_bolzaTraj' {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : Continuous V) {f : ℝ → EuclideanSpace ℝ (Fin d)} {t T : ℝ} (htT : t ≤ T)
    (hf : IntegrableOn f (Set.Icc t T) volume) (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun s ↦ V (bolzaTrajectory x t f s)) (Set.Icc t T) volume := by
  have hprim : ContinuousOn (fun s ↦ ∫ r in t..s, f r) (Set.uIcc t T) :=
    intervalIntegral.continuousOn_primitive_interval (by simpa only [Set.uIcc_of_le htT] using hf)
  rw [Set.uIcc_of_le htT] at hprim
  have hc := hV.comp_continuousOn ((continuousOn_const (c := x)).sub hprim)
  exact hc.integrableOn_Icc.congr_fun
    (fun s _ ↦ by simp [bolzaTrajectory_apply]) measurableSet_Icc

private lemma intervalIntegrable_grid_sub {E : Type*} [NormedAddCommGroup E]
    {G : ℝ → E} {t dt : ℝ} {m : ℕ}
    (hG : IntervalIntegrable G volume t (t + (m : ℝ) * dt)) (a b : ℝ)
    (ha1 : t ≤ a) (ha2 : a ≤ t + (m : ℝ) * dt)
    (hb1 : t ≤ b) (hb2 : b ≤ t + (m : ℝ) * dt) :
    IntervalIntegrable G volume a b :=
  hG.mono_set (Set.uIcc_subset_uIcc
    (Set.mem_uIcc.mpr (Or.inl ⟨ha1, ha2⟩)) (Set.mem_uIcc.mpr (Or.inl ⟨hb1, hb2⟩)))

private lemma intervalIntegrable_grid_prefix {E : Type*} [NormedAddCommGroup E]
    {G : ℝ → E} {t dt : ℝ} (hdt : 0 ≤ dt) {m : ℕ}
    (hG : IntervalIntegrable G volume t (t + (m : ℝ) * dt)) {k : ℕ} (hk : k ≤ m) :
    IntervalIntegrable G volume t (t + (k : ℝ) * dt) :=
  intervalIntegrable_grid_sub hG _ _ le_rfl (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_right (by positivity)) (by gcongr)

private lemma intervalIntegrable_grid_cell {E : Type*} [NormedAddCommGroup E]
    {G : ℝ → E} {t dt : ℝ} (hdt : 0 ≤ dt) {m : ℕ}
    (hG : IntervalIntegrable G volume t (t + (m : ℝ) * dt)) {k : ℕ} (hk : k < m) :
    IntervalIntegrable G volume (t + (k : ℝ) * dt) (t + ((k + 1 : ℕ) : ℝ) * dt) :=
  intervalIntegrable_grid_sub hG _ _ (le_add_of_nonneg_right (by positivity)) (by gcongr)
    (le_add_of_nonneg_right (by positivity)) (by gcongr; exact hk)

private lemma intervalIntegral_eq_sum_grid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : ℝ → E} {t dt : ℝ} (hdt : 0 ≤ dt) {m : ℕ}
    (hG : IntervalIntegrable G volume t (t + (m : ℝ) * dt)) (k : ℕ) (hk : k ≤ m) :
    ∫ s in t..(t + (k : ℝ) * dt), G s =
      ∑ j : Fin k, ∫ s in (t + (j.1 : ℝ) * dt)..(t + ((j.1 + 1 : ℕ) : ℝ) * dt), G s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_grid_prefix hdt hG (Nat.le_of_succ_le hk))
      (intervalIntegrable_grid_cell hdt hG hk), Fin.sum_univ_castSucc, ih (Nat.le_of_succ_le hk)]
    rfl

private lemma potential_grid_error_bound {V : EuclideanSpace ℝ (Fin d) → ℝ} {Kv : ℝ≥0}
    (hV : IsPaperPotential Kv V) (x : EuclideanSpace ℝ (Fin d))
    {f : ℝ → EuclideanSpace ℝ (Fin d)} {t dt : ℝ} (hdt : 0 ≤ dt) {m : ℕ}
    (hf_ii : IntervalIntegrable f volume t (t + (m : ℝ) * dt))
    (hf_V_ii : IntervalIntegrable (fun s ↦ V (bolzaTrajectory x t f s)) volume
      t (t + (m : ℝ) * dt)) :
    |(∫ s in t..(t + (m : ℝ) * dt), V (bolzaTrajectory x t f s)) -
        ∑ j : Fin m, dt * V (bolzaTrajectory x t f (t + (j.1 : ℝ) * dt))| ≤
      (Kv : ℝ) * dt * ∫ r in t..(t + (m : ℝ) * dt), ‖f r‖ := by
  have hf_n := hf_ii.norm
  rw [intervalIntegral_eq_sum_grid hdt hf_V_ii m le_rfl,
    intervalIntegral_eq_sum_grid hdt hf_n m le_rfl, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  set a : ℝ := t + (j.1 : ℝ) * dt; set b : ℝ := t + ((j.1 + 1 : ℕ) : ℝ) * dt
  have hle : a ≤ b := by dsimp [a, b]; push_cast; linarith
  have hba : b - a = dt := by dsimp [a, b]; push_cast; ring
  have ha1 : t ≤ a := le_add_of_nonneg_right (by positivity)
  have ha2 : a ≤ t + (m : ℝ) * dt := by dsimp [a]; gcongr; exact j.2.le
  have hb2 : b ≤ t + (m : ℝ) * dt := by dsimp [b]; gcongr; exact j.2
  have hV_j := intervalIntegrable_grid_cell hdt hf_V_ii j.2
  rw [show (∫ s in a..b, V (bolzaTrajectory x t f s)) - dt * V (bolzaTrajectory x t f a) =
      ∫ s in a..b, (V (bolzaTrajectory x t f s) - V (bolzaTrajectory x t f a)) by
    rw [intervalIntegral.integral_sub hV_j intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, hba]]
  have hpt : ∀ s ∈ Set.Icc a b,
      ‖V (bolzaTrajectory x t f s) - V (bolzaTrajectory x t f a)‖ ≤
        (Kv : ℝ) * ∫ r in a..b, ‖f r‖ := fun s hs ↦ by
    have hs1 : t ≤ s := ha1.trans hs.1; have hs2 : s ≤ t + (m : ℝ) * dt := hs.2.trans hb2
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_grid_prefix hdt hf_ii j.2.le)
      (intervalIntegrable_grid_sub hf_ii a s ha1 ha2 hs1 hs2)
    have hd := hV.lipschitzWith.dist_le_mul (bolzaTrajectory x t f s) (bolzaTrajectory x t f a)
    rw [Real.dist_eq, dist_eq_norm, show bolzaTrajectory x t f s - bolzaTrajectory x t f a =
      -∫ r in a..s, f r by simp only [bolzaTrajectory_apply, ← hadj]; abel, norm_neg] at hd
    have hnorm1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f) hs.1
    have hadj_n := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_grid_sub hf_n a s ha1 ha2 hs1 hs2)
      (intervalIntegrable_grid_sub hf_n s b hs1 hs2 (ha1.trans hle) hb2)
    have hn_nn : 0 ≤ ∫ r in s..b, ‖f r‖ :=
      intervalIntegral.integral_nonneg (μ := volume) hs.2 fun _ _ ↦ norm_nonneg _
    have hnorm2 : ‖∫ r in a..s, f r‖ ≤ ∫ r in a..b, ‖f r‖ := by linarith
    rw [Real.norm_eq_abs]; nlinarith [Kv.coe_nonneg]
  have hmono := intervalIntegral.integral_mono_on hle (hV_j.sub intervalIntegrable_const).norm
    (intervalIntegrable_const (c := (Kv : ℝ) * ∫ r in a..b, ‖f r‖)) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, hba] at hmono
  have hni := intervalIntegral.norm_integral_le_integral_norm
    (μ := volume) (f := fun s ↦ V (bolzaTrajectory x t f s) - V (bolzaTrajectory x t f a)) hle
  rw [Real.norm_eq_abs] at hni; exact hni.trans (hmono.trans_eq (by ring))

private lemma bolzaCongr_ae' {H₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {t T : ℝ} (htT : t ≤ T) {f₁ f₂ : ℝ → EuclideanSpace ℝ (Fin d)}
    (hae : f₁ =ᵐ[volume.restrict (Set.Icc t T)] f₂) :
    (∀ x s, s ∈ Set.Icc t T → bolzaTrajectory x t f₁ s = bolzaTrajectory x t f₂ s) ∧
    (∀ V g x, bolzaCost H₀ V g T x t f₁ = bolzaCost H₀ V g T x t f₂) := by
  have htr : ∀ x s, s ∈ Set.Icc t T → bolzaTrajectory x t f₁ s = bolzaTrajectory x t f₂ s :=
    fun x s hs ↦ by
      simp only [bolzaTrajectory_apply, intervalIntegral.integral_of_le hs.1]
      exact congrArg (x - ·) (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
        (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right hs.2)) hae))
  refine ⟨htr, fun V g x ↦ ?_⟩
  simp only [bolzaCost_apply, intervalIntegral.integral_of_le htT,
    htr x T (right_mem_Icc.mpr htT)]
  refine congrArg (· + _) (integral_congr_ae ?_)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self hae,
    ae_restrict_mem measurableSet_Ioc] with s hsEq hsIoc
  rw [hsEq, htr x s (Set.Ioc_subset_Icc_self hsIoc)]

private lemma bolzaCleanRep' {H₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hH₀ : IsPaperHamiltonian H₀)
    {t T : ℝ} (htT : t ≤ T)
    (α : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Set.Icc t T)))
    (hα : bolzaAdmissible H₀ t T α) :
    ∃ f : ℝ → EuclideanSpace ℝ (Fin d),
      (∀ s, f s ∈ lagrangianDom H₀) ∧ IntegrableOn f (Set.Icc t T) volume ∧
      IntegrableOn (fun s ↦ lagrangianOf H₀ (f s)) (Set.Icc t T) volume ∧
      (∀ V g x, bolzaCost H₀ V g T x t α = bolzaCost H₀ V g T x t f) := by
  classical
  have : IsFiniteMeasure (volume.restrict (Set.Icc t T)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  let f : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦
    if s ∈ Set.Icc t T ∧ (α : ℝ → EuclideanSpace ℝ (Fin d)) s ∈ lagrangianDom H₀ then
      (α : ℝ → EuclideanSpace ℝ (Fin d)) s else 0
  have hf_ae : (α : ℝ → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict (Set.Icc t T)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, (bolzaAdmissible_iff.mp hα).1]
      with s hsIcc hsdom
    exact (ite_eq_left_iff.mpr (fun h ↦ (h ⟨hsIcc, hsdom⟩).elim)).symm
  obtain ⟨-, hcost⟩ := bolzaCongr_ae' (H₀ := H₀) htT hf_ae
  exact ⟨f, fun s ↦ by dsimp only [f]; split_ifs with h; exacts [h.2, zero_mem_lagrangianDom hH₀],
    ((Lp.memLp α).integrable one_le_two).congr hf_ae,
    (bolzaAdmissible_iff.mp hα).2.congr_fun_ae
      (hf_ae.mono fun _ hs ↦ congrArg (lagrangianOf H₀) hs), hcost⟩

private lemma bddBelow_bolzaSet' {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T t : ℝ} (htT : t ≤ T) (x : EuclideanSpace ℝ (Fin d)) :
    BddBelow {r : ℝ | ∃ α : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Set.Icc t T)),
      bolzaAdmissible H₀ t T α ∧ r = bolzaCost H₀ V g T x t α} := by
  obtain ⟨Mv, -, hMv⟩ := hV.isLatticePeriodic.exists_abs_le hV.continuous
  obtain ⟨Mg, -, hMg⟩ := hg.isLatticePeriodic.exists_abs_le hg.continuous
  refine ⟨(T - t) * (-H₀ 0 - Mv) - Mg, fun _ ⟨α, hα, hr⟩ ↦ ?_⟩
  obtain ⟨f, hf_dom, hf_int, hf_L, hcost⟩ := bolzaCleanRep' hH₀ htT α hα
  rw [hr, hcost V g x, bolzaCost_apply]
  have hi := intervalIntegral.integral_mono_on htT (intervalIntegrable_const (c := -H₀ 0 - Mv))
    (((intervalIntegrable_iff_integrableOn_Icc_of_le htT).mpr hf_L).add
      ((intervalIntegrable_iff_integrableOn_Icc_of_le htT).mpr
        (integrableOn_pot_bolzaTraj' hV.continuous htT hf_int x))) fun s _ ↦ by
    linarith [neg_apply_zero_le_lagrangianOf (hf_dom s),
      (abs_le.mp (hMv (bolzaTrajectory x t f s))).1]
  rw [intervalIntegral.integral_const, smul_eq_mul] at hi
  linarith [(abs_le.mp (hMg (bolzaTrajectory x t f T))).1]

private lemma bolzaValue_le_of_memLp' {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T t : ℝ} (htT : t ≤ T)
    (x : EuclideanSpace ℝ (Fin d)) {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf_lp : MemLp f 2 (volume.restrict (Set.Icc t T)))
    (hf_dom : ∀ s ∈ Set.Icc t T, f s ∈ lagrangianDom H₀)
    (hf_L : IntegrableOn (fun s ↦ lagrangianOf H₀ (f s)) (Set.Icc t T) volume) :
    bolzaValue H₀ V g T t x ≤ bolzaCost H₀ V g T x t f := by
  have hae := hf_lp.coeFn_toLp
  obtain ⟨-, hcost⟩ := bolzaCongr_ae' (H₀ := H₀) htT hae
  have hadm : bolzaAdmissible H₀ t T (hf_lp.toLp f) := by
    rw [bolzaAdmissible_iff]
    refine ⟨?_, hf_L.congr_fun_ae (hae.symm.mono fun _ hs ↦ congrArg (lagrangianOf H₀) hs)⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae] with s hsIcc hsEq
    exact hsEq ▸ hf_dom s hsIcc
  rw [bolzaValue_def, ← hcost V g x]
  exact csInf_le (bddBelow_bolzaSet' hH₀ hV hg htT x) ⟨hf_lp.toLp f, hadm, rfl⟩

private lemma discrete_ctrl_l1_bound {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T dt Mv CL : ℝ} (hdt : 0 ≤ dt) (hMv0 : 0 ≤ Mv)
    (hMv : ∀ x, |V x| ≤ Mv)
    (hCL : ∀ q ∈ lagrangianDom H₀, ((Kg : ℝ) + 1) * ‖q‖ - CL ≤ lagrangianOf H₀ q)
    {N n : ℕ} (hNT : (N : ℝ) * dt = T) (x : EuclideanSpace ℝ (Fin d))
    {α : Fin (N - n) → EuclideanSpace ℝ (Fin d)} (hα : slDiscreteAdmissible H₀ n N α)
    (hle : slDiscreteCost H₀ V g dt N x n α ≤ slValue H₀ V g dt N n x + 1) :
    ∑ j : Fin (N - n), dt * ‖α j‖ ≤ T * (|lagrangianOf H₀ 0| + Mv + max (CL + Mv) 0) + 1 := by
  have hlen : ((N - n : ℕ) : ℝ) * dt ≤ T := by
    rw [← hNT]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N n)) hdt
  have hval_up : slValue H₀ V g dt N n x ≤ T * (|lagrangianOf H₀ 0| + Mv) + g x := by
    rw [slValue_def]
    have h0 := csInf_le (bddBelow_slDiscreteSet
      (bddBelow_range_of_periodic hV.continuous hV.isLatticePeriodic)
      (bddBelow_range_of_periodic hg.continuous hg.isLatticePeriodic) hdt N n x)
      ⟨0, slDiscreteAdmissible_zero hH₀ n N, rfl⟩
    rw [slDiscreteCost_zero_ctrl] at h0
    have hm := (mul_le_mul_of_nonneg_left (add_le_add (le_abs_self (lagrangianOf H₀ 0))
      (abs_le.mp (hMv x)).2) (by positivity : 0 ≤ ((N - n : ℕ) : ℝ) * dt)).trans
      (mul_le_mul_of_nonneg_right hlen (by positivity))
    linarith
  set S : ℝ := ∑ j : Fin (N - n), dt * ‖α j‖
  have hg_lo : g x - (Kg : ℝ) * S ≤ g (slDiscreteTraj x dt α (N - n)) := by
    have hd := hg.lipschitzWith.dist_le_mul x (slDiscreteTraj x dt α (N - n))
    rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hd
    have := norm_slDiscreteTraj_sub_self_le x hdt α (N - n)
    nlinarith [(abs_le.mp hd).2, Kg.coe_nonneg]
  have hrun_lo : ((Kg : ℝ) + 1) * S - T * max (CL + Mv) 0 ≤
      ∑ j : Fin (N - n), dt * (lagrangianOf H₀ (α j) + V (slDiscreteTraj x dt α j.1)) := by
    have hterm : ∀ j : Fin (N - n),
        dt * (((Kg : ℝ) + 1) * ‖α j‖) - dt * max (CL + Mv) 0 ≤
          dt * (lagrangianOf H₀ (α j) + V (slDiscreteTraj x dt α j.1)) := fun j ↦ by
      have h1 := hCL (α j) (hα j); have h2 := (abs_le.mp (hMv (slDiscreteTraj x dt α j.1))).1
      rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (by linarith [le_max_left (CL + Mv) 0]) hdt
    have hs := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hterm j
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hs
    have hmul : ∑ j : Fin (N - n), dt * (((Kg : ℝ) + 1) * ‖α j‖) = ((Kg : ℝ) + 1) * S := by
      simp [S, Finset.mul_sum, mul_left_comm]
    have hm : ((N - n : ℕ) : ℝ) * (dt * max (CL + Mv) 0) ≤ T * max (CL + Mv) 0 := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hlen (le_max_right (CL + Mv) 0)
    linarith
  rw [slDiscreteCost_apply] at hle; linarith

private lemma slDiscreteSum_split {H₀ V : EuclideanSpace ℝ (Fin d) → ℝ} {dt : ℝ} {m : ℕ}
    (x : EuclideanSpace ℝ (Fin d)) (α : Fin m → EuclideanSpace ℝ (Fin d)) :
    ∑ j : Fin m, dt * (lagrangianOf H₀ (α j) + V (slDiscreteTraj x dt α j.1)) =
      (∑ j : Fin m, dt * lagrangianOf H₀ (α j)) +
        ∑ j : Fin m, dt * V (slDiscreteTraj x dt α j.1) := by
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma bolzaTraj_eq_slDiscreteTraj_grid {x : EuclideanSpace ℝ (Fin d)}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} {t dt : ℝ} (hdt : 0 ≤ dt) {m : ℕ}
    (hf_ii : IntervalIntegrable f volume t (t + (m : ℝ) * dt))
    (α : Fin m → EuclideanSpace ℝ (Fin d))
    (hcell : ∀ j : Fin m,
      ∫ r in (t + (j.1 : ℝ) * dt)..(t + ((j.1 + 1 : ℕ) : ℝ) * dt), f r = dt • α j)
    {k : ℕ} (hk : k ≤ m) :
    bolzaTrajectory x t f (t + (k : ℝ) * dt) = slDiscreteTraj x dt α k := by
  induction k with
  | zero => simp [bolzaTrajectory_apply]
  | succ k ih =>
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_grid_prefix hdt hf_ii (Nat.le_of_succ_le hk))
      (intervalIntegrable_grid_cell hdt hf_ii hk)
    have hstep : bolzaTrajectory x t f (t + ((k + 1 : ℕ) : ℝ) * dt) =
        bolzaTrajectory x t f (t + (k : ℝ) * dt) -
          ∫ r in (t + (k : ℝ) * dt)..(t + ((k + 1 : ℕ) : ℝ) * dt), f r := by
      simp only [bolzaTrajectory_apply, ← hadj]; abel
    rw [hstep, ih (Nat.le_of_succ_le hk), hcell ⟨k, hk⟩, slDiscreteTraj_succ x dt α hk]

private lemma potential_grid_discrete_error {V : EuclideanSpace ℝ (Fin d) → ℝ} {Kv : ℝ≥0}
    (hV : IsPaperPotential Kv V) (x : EuclideanSpace ℝ (Fin d))
    {f : ℝ → EuclideanSpace ℝ (Fin d)} {t T dt : ℝ} (M_ctrl : ℝ) (hdt : 0 ≤ dt) (htT : t ≤ T)
    {m : ℕ} (htT_eq : t + (m : ℝ) * dt = T)
    (hf_int : IntegrableOn f (Set.Icc t T) volume) (α : Fin m → EuclideanSpace ℝ (Fin d))
    (htraj : ∀ k : ℕ, k ≤ m → bolzaTrajectory x t f (t + (k : ℝ) * dt) = slDiscreteTraj x dt α k)
    (hnorm : ∫ r in t..T, ‖f r‖ ≤ M_ctrl) :
    |(∫ s in t..T, V (bolzaTrajectory x t f s)) -
        ∑ j : Fin m, dt * V (slDiscreteTraj x dt α j.1)| ≤ (Kv : ℝ) * M_ctrl * dt := by
  have hf_ii : IntervalIntegrable f volume t (t + (m : ℝ) * dt) := by
    rw [htT_eq]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le htT).mpr hf_int
  have hf_V_ii : IntervalIntegrable (fun s ↦ V (bolzaTrajectory x t f s)) volume
      t (t + (m : ℝ) * dt) := by
    rw [htT_eq]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le htT).mpr
      (integrableOn_pot_bolzaTraj' hV.continuous htT hf_int x)
  have hV_err := potential_grid_error_bound hV x hdt hf_ii hf_V_ii
  rw [htT_eq] at hV_err
  have hV_sum : ∑ j : Fin m, dt * V (bolzaTrajectory x t f (t + (j.1 : ℝ) * dt)) =
      ∑ j : Fin m, dt * V (slDiscreteTraj x dt α j.1) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [htraj j.1 j.2.le]
  rw [hV_sum] at hV_err
  have := mul_le_mul_of_nonneg_left hnorm (mul_nonneg Kv.coe_nonneg hdt)
  exact hV_err.trans (by linarith)

/-- Direction 1 of the sharp `O(Δt)` comparison: `bolzaValue ≤ slValue + C₁ * Δt`. -/
theorem bolzaValue_le_slValue_add {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {dt : ℝ} {N : ℕ}, 0 < dt → (N : ℝ) * dt = T →
      ∀ n : ℕ, n ≤ N → ∀ x : EuclideanSpace ℝ (Fin d),
        bolzaValue H₀ V g T ((n : ℝ) * dt) x ≤ slValue H₀ V g dt N n x + C₁ * dt := by
  obtain ⟨Mv, hMv0, hMv⟩ := hV.isLatticePeriodic.exists_abs_le hV.continuous
  obtain ⟨CL, hCL⟩ := exists_linear_le_lagrangianOf hH₀.continuous ((Kg : ℝ) + 1)
  let M_ctrl : ℝ := T * (|lagrangianOf H₀ 0| + Mv + max (CL + Mv) 0) + 1
  have hM_nn : 0 ≤ M_ctrl := by positivity
  refine ⟨(Kv : ℝ) * M_ctrl, mul_nonneg Kv.coe_nonneg hM_nn, fun {dt N} hdt hNT n hn x ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn_lt
  · rw [hNT, bolzaValue_terminal hH₀ V g T x, slValue_terminal]
    linarith [mul_nonneg (mul_nonneg Kv.coe_nonneg hM_nn) hdt.le]
  obtain ⟨α, hα, hcost_eq⟩ := exists_slDiscreteCost_min hH₀ hV hg hdt hn x
  have hS_bd := discrete_ctrl_l1_bound hH₀ hV hg hdt.le hMv0 hMv hCL hNT x hα (by linarith)
  let t : ℝ := (n : ℝ) * dt; let m : ℕ := N - n
  have htT_eq : t + (m : ℝ) * dt = T := by
    rw [← hNT, ← Nat.add_sub_of_le hn]; push_cast; ring
  have htT : t ≤ T := by linarith [mul_nonneg (Nat.cast_nonneg m) hdt.le]
  let I_j : Fin m → Set ℝ := fun j ↦
    Set.Ico (t + (j.1 : ℝ) * dt) (t + ((j.1 + 1 : ℕ) : ℝ) * dt)
  let f : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ ∑ j : Fin m, (I_j j).indicator (fun _ ↦ α j) s
  have hdisj : ∀ {j₁ j₂ : Fin m} {s : ℝ}, s ∈ I_j j₁ → s ∈ I_j j₂ → j₁ = j₂ := by
    intro j₁ j₂ s h1 h2; by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have : t + ((j₁.1 + 1 : ℕ) : ℝ) * dt ≤ t + (j₂.1 : ℝ) * dt := by gcongr; exact hlt
      linarith [h1.2, h2.1]
    · have : t + ((j₂.1 + 1 : ℕ) : ℝ) * dt ≤ t + (j₁.1 : ℝ) * dt := by gcongr; exact hlt
      linarith [h2.2, h1.1]
  have hf_on_cell : ∀ (j₀ : Fin m) {s : ℝ}, s ∈ I_j j₀ → f s = α j₀ := fun j₀ s hs ↦ by
    dsimp only [f]
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ Set.indicator_of_notMem
      (fun hm ↦ hj (hdisj hm hs)) _) (fun h ↦ (h (Finset.mem_univ _)).elim),
      Set.indicator_of_mem hs]
  have hf_dom : ∀ s, f s ∈ lagrangianDom H₀ := fun s ↦ by
    by_cases hex : ∃ j₀ : Fin m, s ∈ I_j j₀
    · obtain ⟨j₀, hj₀⟩ := hex; rw [hf_on_cell j₀ hj₀]; exact hα j₀
    · push Not at hex
      rw [show f s = 0 from Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (hex j) _]
      exact zero_mem_lagrangianDom hH₀
  have : IsFiniteMeasure (volume.restrict (Set.Icc t T)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hf_lp : MemLp f 2 (volume.restrict (Set.Icc t T)) :=
    MemLp.of_bound (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.indicator measurableSet_Ico).aestronglyMeasurable (∑ j : Fin m, ‖α j‖)
      (Eventually.of_forall fun s ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
        by_cases hs : s ∈ I_j j <;> simp [hs]))
  have hf_L_eq : ∀ s : ℝ, lagrangianOf H₀ (f s) = lagrangianOf H₀ 0 +
      ∑ j : Fin m, (I_j j).indicator (fun _ ↦ lagrangianOf H₀ (α j) - lagrangianOf H₀ 0) s := by
    intro s; by_cases hex : ∃ j₀ : Fin m, s ∈ I_j j₀
    · obtain ⟨j₀, hj₀⟩ := hex
      rw [hf_on_cell j₀ hj₀, Finset.sum_eq_single j₀
        (fun j _ hj ↦ Set.indicator_of_notMem (fun hm ↦ hj (hdisj hm hj₀)) _)
        (fun h ↦ (h (Finset.mem_univ _)).elim), Set.indicator_of_mem hj₀]; ring
    · push Not at hex
      simp [show f s = 0 from Finset.sum_eq_zero fun j _ ↦ Set.indicator_of_notMem (hex j) _,
        Set.indicator_of_notMem (hex _)]
  have hf_L_int : IntegrableOn (fun s ↦ lagrangianOf H₀ (f s)) (Set.Icc t T) volume := by
    have hm : Measurable (fun s ↦ lagrangianOf H₀ (f s)) := by
      rw [funext hf_L_eq]
      exact measurable_const.add (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.indicator measurableSet_Ico)
    refine (MemLp.of_bound hm.aestronglyMeasurable
      (|lagrangianOf H₀ 0| + ∑ j : Fin m, |lagrangianOf H₀ (α j) - lagrangianOf H₀ 0|)
      (Eventually.of_forall fun s ↦ ?_)).integrable one_le_two
    rw [hf_L_eq s, Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ ↦ by by_cases hs : s ∈ I_j j <;> simp [hs])))
  have hf_int_on : IntegrableOn f (Set.Icc t T) volume := hf_lp.integrable one_le_two
  have hf_ii : IntervalIntegrable f volume t (t + (m : ℝ) * dt) := by
    rw [htT_eq]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le htT).mpr hf_int_on
  have hcell_val : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      (φ : EuclideanSpace ℝ (Fin d) → F) (j : Fin m),
      ∫ r in (t + (j.1 : ℝ) * dt)..(t + ((j.1 + 1 : ℕ) : ℝ) * dt), φ (f r) = dt • φ (α j) := by
    intro F _ _ _ φ j
    have hle_j : t + (j.1 : ℝ) * dt ≤ t + ((j.1 + 1 : ℕ) : ℝ) * dt := by push_cast; linarith
    rw [intervalIntegral.integral_of_le hle_j, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      setIntegral_congr_fun measurableSet_Ioo (fun r hr ↦ congrArg φ
        (hf_on_cell j ⟨hr.1.le, hr.2⟩)), Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hle_j, intervalIntegral.integral_const,
      show t + ((j.1 + 1 : ℕ) : ℝ) * dt - (t + (j.1 : ℝ) * dt) = dt by push_cast; ring]
  have htraj : ∀ k : ℕ, k ≤ m →
      bolzaTrajectory x t f (t + (k : ℝ) * dt) = slDiscreteTraj x dt α k := fun k hk ↦
    bolzaTraj_eq_slDiscreteTraj_grid hdt.le hf_ii α
      (fun j ↦ by simpa using hcell_val id j) hk
  have hgrid_sum : ∀ (φ : EuclideanSpace ℝ (Fin d) → ℝ),
      IntervalIntegrable (fun s ↦ φ (f s)) volume t (t + (m : ℝ) * dt) →
      ∫ s in t..T, φ (f s) = ∑ j : Fin m, dt * φ (α j) := fun φ hφ ↦ by
    rw [← htT_eq, intervalIntegral_eq_sum_grid hdt.le hφ m le_rfl]
    exact Finset.sum_congr rfl fun j _ ↦ by simpa using hcell_val φ j
  have hL_split := hgrid_sum (lagrangianOf H₀)
    (by rw [htT_eq]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le htT).mpr hf_L_int)
  have hV_err := potential_grid_discrete_error hV x M_ctrl hdt.le htT htT_eq hf_int_on α htraj
    (by rw [hgrid_sum norm hf_ii.norm]; exact hS_bd)
  have hle_b := bolzaValue_le_of_memLp' hH₀ hV hg htT x hf_lp (fun s _ ↦ hf_dom s) hf_L_int
  rw [bolzaCost_apply, intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Icc_of_le htT).mpr hf_L_int)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le htT).mpr
        (integrableOn_pot_bolzaTraj' hV.continuous htT hf_int_on x)),
    hL_split, ← htT_eq, htraj m le_rfl, htT_eq] at hle_b
  rw [hcost_eq, slDiscreteCost_apply, slDiscreteSum_split x α]
  change bolzaValue H₀ V g T t x ≤ _
  linarith [(abs_le.mp hV_err).2]

private lemma continuous_ctrl_l1_bound {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T t Mv CL : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hMv0 : 0 ≤ Mv) (hMv : ∀ x, |V x| ≤ Mv)
    (hCL : ∀ q ∈ lagrangianDom H₀, ((Kg : ℝ) + 1) * ‖q‖ - CL ≤ lagrangianOf H₀ q)
    (x : EuclideanSpace ℝ (Fin d)) {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf_dom : ∀ s, f s ∈ lagrangianDom H₀) (hf_int : IntegrableOn f (Set.Icc t T) volume)
    (hf_L : IntegrableOn (fun s ↦ lagrangianOf H₀ (f s)) (Set.Icc t T) volume)
    (hlt : bolzaCost H₀ V g T x t f < bolzaValue H₀ V g T t x + 1) :
    ∫ s in t..T, ‖f s‖ ≤ T * (|lagrangianOf H₀ 0| + Mv + max (CL + Mv) 0) + 1 := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc t T)) :=
    isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hval_up : bolzaValue H₀ V g T t x ≤ T * (|lagrangianOf H₀ 0| + Mv) + g x := by
    have hle0 := bolzaValue_le_of_memLp' hH₀ hV hg htT x
      (memLp_const (0 : EuclideanSpace ℝ (Fin d))) (fun _ _ ↦ zero_mem_lagrangianDom hH₀)
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
    simp only [bolzaCost_apply, bolzaTrajectory_apply, intervalIntegral.integral_const,
      smul_zero, sub_zero, smul_eq_mul] at hle0
    have hm := (mul_le_mul_of_nonneg_left (add_le_add (le_abs_self (lagrangianOf H₀ 0))
      (abs_le.mp (hMv x)).2) (sub_nonneg.mpr htT)).trans
      (mul_le_mul_of_nonneg_right (sub_le_self T ht0) (by positivity))
    linarith
  set S : ℝ := ∫ s in t..T, ‖f s‖
  have htr_norm : ‖bolzaTrajectory x t f T - x‖ ≤ S := by
    simpa [bolzaTrajectory_apply, sub_sub_cancel_left, norm_neg] using
      intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f) htT
  have hg_lo : g x - (Kg : ℝ) * S ≤ g (bolzaTrajectory x t f T) := by
    have hd := hg.lipschitzWith.dist_le_mul x (bolzaTrajectory x t f T)
    rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hd
    nlinarith [(abs_le.mp hd).2, Kg.coe_nonneg]
  have hf_n := (intervalIntegrable_iff_integrableOn_Icc_of_le htT).mpr hf_int.norm
  have hrun_lo : ((Kg : ℝ) + 1) * S - T * max (CL + Mv) 0 ≤
      ∫ s in t..T, (lagrangianOf H₀ (f s) + V (bolzaTrajectory x t f s)) := by
    have hle_i := intervalIntegral.integral_mono_on htT
      ((hf_n.const_mul ((Kg : ℝ) + 1)).sub (intervalIntegrable_const (c := max (CL + Mv) 0)))
      (((intervalIntegrable_iff_integrableOn_Icc_of_le htT).mpr hf_L).add
        ((intervalIntegrable_iff_integrableOn_Icc_of_le htT).mpr
          (integrableOn_pot_bolzaTraj' hV.continuous htT hf_int x))) fun s _ ↦ by
      linarith [hCL (f s) (hf_dom s), (abs_le.mp (hMv (bolzaTrajectory x t f s))).1,
        le_max_left (CL + Mv) 0]
    rw [intervalIntegral.integral_sub (hf_n.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hle_i
    have hm := mul_le_mul_of_nonneg_right (sub_le_self T ht0) (le_max_right (CL + Mv) 0)
    linarith
  rw [bolzaCost_apply] at hlt; linarith

/-- Direction 2 of the sharp `O(Δt)` comparison: `slValue ≤ bolzaValue + C₂ * Δt`. -/
theorem slValue_le_bolzaValue_add {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ {dt : ℝ} {N : ℕ}, 0 < dt → (N : ℝ) * dt = T →
      ∀ n : ℕ, n ≤ N → ∀ x : EuclideanSpace ℝ (Fin d),
        slValue H₀ V g dt N n x ≤ bolzaValue H₀ V g T ((n : ℝ) * dt) x + C₂ * dt := by
  obtain ⟨Mv, hMv0, hMv⟩ := hV.isLatticePeriodic.exists_abs_le hV.continuous
  obtain ⟨CL, hCL⟩ := exists_linear_le_lagrangianOf hH₀.continuous ((Kg : ℝ) + 1)
  let M_ctrl : ℝ := T * (|lagrangianOf H₀ 0| + Mv + max (CL + Mv) 0) + 1
  refine ⟨(Kv : ℝ) * M_ctrl, mul_nonneg Kv.coe_nonneg (by positivity),
    fun {dt N} hdt hNT n hn x ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn_lt
  · rw [hNT, bolzaValue_terminal hH₀ V g T x, slValue_terminal]
    linarith [mul_nonneg (mul_nonneg Kv.coe_nonneg (by positivity : 0 ≤ M_ctrl)) hdt.le]
  let t : ℝ := (n : ℝ) * dt; let m : ℕ := N - n
  have htT_eq : t + (m : ℝ) * dt = T := by
    rw [← hNT, ← Nat.add_sub_of_le hn]; push_cast; ring
  have htT : t ≤ T := by linarith [mul_nonneg (Nat.cast_nonneg m) hdt.le]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨α_c, hα_c, rfl⟩, hα_lt⟩ := exists_lt_of_csInf_lt
    (⟨_, ⟨0, bolzaAdmissible_zero hH₀ t T, rfl⟩⟩ :
      {r : ℝ | ∃ α : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Set.Icc t T)),
        bolzaAdmissible H₀ t T α ∧ r = bolzaCost H₀ V g T x t α}.Nonempty)
    (by rw [← bolzaValue_def]; exact lt_add_of_pos_right _ (lt_min hε one_pos))
  obtain ⟨f, hf_dom, hf_int, hf_L, hcost_eq⟩ := bolzaCleanRep' hH₀ htT α_c hα_c
  rw [hcost_eq V g x] at hα_lt
  have hS_bd := continuous_ctrl_l1_bound hH₀ hV hg (mul_nonneg (Nat.cast_nonneg n) hdt.le)
    htT hMv0 hMv hCL x hf_dom hf_int hf_L (by linarith [min_le_right ε 1])
  let α : Fin m → EuclideanSpace ℝ (Fin d) := fun j ↦
    dt⁻¹ • ∫ s in (t + (j.1 : ℝ) * dt)..(t + ((j.1 + 1 : ℕ) : ℝ) * dt), f s
  have hcell_sub : ∀ j : Fin m,
      Set.Icc (t + (j.1 : ℝ) * dt) (t + ((j.1 + 1 : ℕ) : ℝ) * dt) ⊆ Set.Icc t T := fun j s hs ↦
    ⟨le_trans (by nlinarith) hs.1, hs.2.trans (by rw [← htT_eq]; gcongr; exact j.2)⟩
  have havg : ∀ j : Fin m, α j ∈ lagrangianDom H₀ ∧ dt * lagrangianOf H₀ (α j) ≤
      ∫ s in (t + (j.1 : ℝ) * dt)..(t + ((j.1 + 1 : ℕ) : ℝ) * dt), lagrangianOf H₀ (f s) := by
    intro j
    have h := lagrangianOf_interval_average_le (H₀ := H₀)
      (by push_cast; linarith : t + (j.1 : ℝ) * dt < t + ((j.1 + 1 : ℕ) : ℝ) * dt)
      (hf_int.mono_set (hcell_sub j)) (Eventually.of_forall fun s ↦ hf_dom s)
      (hf_L.mono_set (hcell_sub j))
    rwa [show t + ((j.1 + 1 : ℕ) : ℝ) * dt - (t + (j.1 : ℝ) * dt) = dt by push_cast; ring] at h
  have hf_ii : IntervalIntegrable f volume t (t + (m : ℝ) * dt) := by
    rw [htT_eq]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le htT).mpr hf_int
  have htraj : ∀ k : ℕ, k ≤ m →
      bolzaTrajectory x t f (t + (k : ℝ) * dt) = slDiscreteTraj x dt α k := fun k hk ↦
    bolzaTraj_eq_slDiscreteTraj_grid hdt.le hf_ii α (fun j ↦ by
      dsimp only [α]; rw [smul_smul, mul_inv_cancel₀ hdt.ne', one_smul]) hk
  have hL_le : ∑ j : Fin m, dt * lagrangianOf H₀ (α j) ≤
      ∫ s in t..T, lagrangianOf H₀ (f s) := by
    rw [← htT_eq, intervalIntegral_eq_sum_grid hdt.le (by rw [htT_eq]; exact
      (intervalIntegrable_iff_integrableOn_Icc_of_le htT).mpr hf_L) m le_rfl]
    exact Finset.sum_le_sum fun j _ ↦ (havg j).2
  have hV_err := potential_grid_discrete_error hV x M_ctrl hdt.le htT htT_eq hf_int α htraj hS_bd
  have hval_le : slValue H₀ V g dt N n x ≤ slDiscreteCost H₀ V g dt N x n α := by
    rw [slValue_def]
    exact csInf_le (bddBelow_slDiscreteSet
      (bddBelow_range_of_periodic hV.continuous hV.isLatticePeriodic)
      (bddBelow_range_of_periodic hg.continuous hg.isLatticePeriodic) hdt.le N n x)
      ⟨α, fun j ↦ (havg j).1, rfl⟩
  rw [bolzaCost_apply, intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Icc_of_le htT).mpr hf_L)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le htT).mpr
        (integrableOn_pot_bolzaTraj' hV.continuous htT hf_int x))] at hα_lt
  rw [slDiscreteCost_apply, slDiscreteSum_split x α, ← htraj m le_rfl, htT_eq] at hval_le
  change slValue H₀ V g dt N n x ≤ bolzaValue H₀ V g T t x + (Kv : ℝ) * M_ctrl * dt + ε
  linarith [(abs_le.mp hV_err).1, min_le_left ε 1]

/-- Sharp `O(Δt)` comparison between the time-discrete semi-Lagrangian value `slValue` and the
continuous-time Bolza value `bolzaValue` under `(H1)`–`(H2)`, `(V1)`, `(G1)`. -/
theorem abs_slValue_sub_bolzaValue_le {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {dt : ℝ} {N : ℕ}, 0 < dt → (N : ℝ) * dt = T →
      ∀ n : ℕ, n ≤ N → ∀ x : EuclideanSpace ℝ (Fin d),
        |slValue H₀ V g dt N n x - bolzaValue H₀ V g T ((n : ℝ) * dt) x| ≤ C * dt := by
  obtain ⟨C₁, _, hup⟩ := bolzaValue_le_slValue_add hH₀ hV hg hT
  obtain ⟨C₂, _, hlo⟩ := slValue_le_bolzaValue_add hH₀ hV hg hT
  refine ⟨max (max C₁ C₂) 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun hdt hNT n hn x ↦ ?_⟩
  have hC1 := mul_le_mul_of_nonneg_right ((le_max_left C₁ C₂).trans (le_max_left _ 1)) hdt.le
  have hC2 := mul_le_mul_of_nonneg_right ((le_max_right C₁ C₂).trans (le_max_left _ 1)) hdt.le
  exact abs_le.mpr ⟨by linarith [hup hdt hNT n hn x], by linarith [hlo hdt hNT n hn x]⟩

/-- **Theorem 3.2 (`\label{stima_Linfty_semilag}`, lines 679–684)**: $L^\infty$ convergence rate
`O(Δt^{1/2})` of the semi-Lagrangian scheme `slValue` (which coincides with `slScheme` by
`slValue_eq_slScheme`) to the periodic viscosity solution `u` of `\eqref{HJb}` under
`(H1)`–`(H2)`, `(V1)`, `(G1)`. -/
theorem thm_stima_Linfty_semilag {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ} {Kv Kg Cg : ℝ≥0}
    {T : ℝ} (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {dt : ℝ} {N : ℕ}, 0 < dt → (N : ℝ) * dt = T →
      ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsBackwardSeparableHJSolution H₀ V g T u →
        ∀ n : ℕ, n ≤ N → ∀ x : EuclideanSpace ℝ (Fin d),
          |slValue H₀ V g dt N n x - u ((n : ℝ) * dt) x| ≤ C * Real.sqrt dt := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := abs_slValue_sub_bolzaValue_le hH₀ hV hg hT.le
  refine ⟨C₀ * Real.sqrt T, mul_pos hC₀_pos (Real.sqrt_pos.mpr hT),
    fun {dt N} hdt hNT u hu n hn x ↦ ?_⟩
  have hN_pos : 1 ≤ N := by
    by_contra! hN0; obtain rfl : N = 0 := by omega
    rw [Nat.cast_zero, zero_mul] at hNT; linarith
  have hn_mem : (n : ℝ) * dt ∈ Set.Icc 0 T :=
    ⟨by positivity, by rw [← hNT]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt.le⟩
  rw [hu.eq_bolzaValue hH₀ hV hg hT hn_mem x]
  have hdt_le_T : dt ≤ T := by
    rw [← hNT]; exact le_mul_of_one_le_left hdt.le (by exact_mod_cast hN_pos)
  calc |slValue H₀ V g dt N n x - bolzaValue H₀ V g T ((n : ℝ) * dt) x|
      ≤ C₀ * dt := hC₀ hdt hNT n hn x
    _ = C₀ * (Real.sqrt dt * Real.sqrt dt) := by rw [Real.mul_self_sqrt hdt.le]
    _ ≤ C₀ * (Real.sqrt T * Real.sqrt dt) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdt_le_T) (Real.sqrt_nonneg dt))
        hC₀_pos.le
    _ = (C₀ * Real.sqrt T) * Real.sqrt dt := by ring

/-- `eLpNorm ... ⊤` version of Theorem 3.2 on `fundamentalCube d`:
`‖u_n^{\Delta t} - u(\cdot, n \Delta t)‖_{L^\infty(\mathbb{T}^d)} \le C \Delta t^{1/2}`. -/
theorem thm_stima_Linfty_semilag_eLpNorm {H₀ V g : EuclideanSpace ℝ (Fin d) → ℝ}
    {Kv Kg Cg : ℝ≥0} {T : ℝ} (hH₀ : IsPaperHamiltonian H₀) (hV : IsPaperPotential Kv V)
    (hg : IsPaperInitialDatum Kg Cg g) (hT : 0 < T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {dt : ℝ} {N : ℕ}, 0 < dt → (N : ℝ) * dt = T →
      ∀ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ, IsBackwardSeparableHJSolution H₀ V g T u →
        ∀ n : ℕ, n ≤ N →
          eLpNorm (fun x ↦ slValue H₀ V g dt N n x - u ((n : ℝ) * dt) x) ⊤
              (volume.restrict (Dynamics.fundamentalCube d)) ≤
            ENNReal.ofReal (C * Real.sqrt dt) := by
  obtain ⟨C, hC_pos, hC⟩ := thm_stima_Linfty_semilag hH₀ hV hg hT
  refine ⟨C, hC_pos, fun {dt N} hdt hNT u hu n hn ↦ ?_⟩
  have hn_mem : (n : ℝ) * dt ∈ Set.Icc 0 T :=
    ⟨by positivity, by rw [← hNT]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt.le⟩
  have hcont : Continuous (fun x ↦ slValue H₀ V g dt N n x - u ((n : ℝ) * dt) x) :=
    (lipschitzWith_slValue hH₀ hV hg hdt.le hNT hn).continuous.sub
      ((isBackwardSeparableHJSolution_iff.mp hu).1.comp_continuous
        (continuous_const.prodMk continuous_id) fun _ ↦ ⟨hn_mem, trivial⟩)
  rw [eLpNorm_exponent_top hcont.aestronglyMeasurable]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ ?_)
  rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hC hdt hNT u hu n hn x)

end LinftyErrorEstimate

end Papers.arxiv_2512_24051
