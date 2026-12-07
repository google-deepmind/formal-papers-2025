module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhaval Pujara, Ankur Sinha, "A Review of
   Bilevel Optimization: Methods, Emerging Applications, and Recent Advancements",
   arXiv:2511.03448 (v2), https://arxiv.org/abs/2511.03448v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03448.Formulation
public import PaperLib.Optimization.Bilevel.Classical
public import PaperLib.Optimization.Bilevel.Existence
public import PaperLib.Optimization.Bilevel.Decomposition
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.Equiv.Pi
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# BOBD Instance, Non-Vacuity Witnesses, and Smooth Counterexamples (`arXiv:2511.03448v2`)

Concrete worked instances, joint non-vacuity witnesses, and smooth polynomial counterexamples for
Dhaval Pujara and Ankur Sinha, *"A Review of Bilevel Optimization: Methods, Emerging Applications,
and Recent Advancements"* (`arXiv:2511.03448v2`), proved under standard Lean axioms:

1. **BOBD 3-Variable Nonconvex Polynomial Instance (`main.tex:481-512`, Figure 3 `AutoOpt.PNG`)**:
   `bobdExampleSingle`, `bobdExampleDecomp`, upper-only constraints, slice reaction set
   `Ψ(u) = {(5, 0)}`, slice attainment, and unique optimum `(5, 2, 0)` of value `-11`.
2. **Joint Non-Vacuity and Optimistic-vs-Pessimistic Gap Witnesses (`main.tex:196-240`)**:
   coupled smooth instance `optimistic_exists_witness` and multi-follower gap instance
   `optimistic_vs_pessimistic_gap_witness` witnessing strict leader ambiguity `0 < 1`.
3. **Smooth Polynomial Sharpness Counterexamples (`README.md#formalization-notes`)**: smooth
   `EuclideanBilevelProgram`
   counterexamples establishing sharpness of lower-level MFCQ on `pr₁(Φ) ×_slice Ω` in Theorem 1
   and of slice nonemptiness and `I^p` nonemptiness under coupled upper constraints in Theorem 2.
-/

namespace Papers.arxiv_2511_03448

open Set Filter Optimization Optimization.Bilevel
open scoped Topology ContDiff

public section

/-! ### 1. BOBD 3-Variable Nonconvex Polynomial Numerical Instance -/

/-- The 3-variable nonconvex polynomial single-level optimization problem minimizing
`x₀ - 2 x₁³ + 4 x₂` over `ℝ³` subject to `-x₀ - x₂ + 5 ≤ 0`, `x₁² + x₂ - 4 ≤ 0`, and
`0 ≤ xᵢ ≤ 10`, represented on `Optimization.NonlinearProgram` via `0 ≤ ineqCon r x`. -/
def bobdExampleSingle : Optimization.NonlinearProgram (Fin 3 → ℝ) Empty (Fin 8) where
  obj x := x 0 - 2 * (x 1) ^ 3 + 4 * x 2
  eqCon := Empty.elim
  ineqCon r x := match r with
    | 0 => x 0 + x 2 - 5 | 1 => 4 - (x 1) ^ 2 - x 2 | 2 => x 0 | 3 => 10 - x 0
    | 4 => x 1 | 5 => 10 - x 1 | 6 => x 2 | 7 => 10 - x 2

@[simp] lemma bobdExampleSingle_obj (x : Fin 3 → ℝ) :
    bobdExampleSingle.obj x = x 0 - 2 * (x 1) ^ 3 + 4 * x 2 := by rfl

theorem bobdExampleSingle_ineqCon_def (r : Fin 8) (x : Fin 3 → ℝ) :
    bobdExampleSingle.ineqCon r x = match r with
      | 0 => x 0 + x 2 - 5 | 1 => 4 - (x 1) ^ 2 - x 2 | 2 => x 0 | 3 => 10 - x 0
      | 4 => x 1 | 5 => 10 - x 1 | 6 => x 2 | 7 => 10 - x 2 := by fin_cases r <;> rfl

private def bobdVarEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3 where
  toFun | .inl _ => 1 | .inr 0 => 0 | .inr 1 => 2
  invFun | 0 => .inr 0 | 1 => .inl 0 | 2 => .inr 1
  left_inv := fun | .inl i => by fin_cases i; rfl | .inr j => by fin_cases j <;> rfl
  right_inv v := by fin_cases v <;> rfl

private def bobdConEquiv : Fin 2 ⊕ Fin 6 ≃ Fin 8 where
  toFun | .inl 0 => 4 | .inl 1 => 5 | .inr 0 => 0 | .inr 1 => 1 | .inr 2 => 2
        | .inr 3 => 3 | .inr 4 => 6 | .inr 5 => 7
  invFun | 0 => .inr 0 | 1 => .inr 1 | 2 => .inr 2 | 3 => .inr 3
         | 4 => .inl 0 | 5 => .inl 1 | 6 => .inr 4 | 7 => .inr 5
  left_inv := fun | .inl i => by fin_cases i <;> rfl | .inr j => by fin_cases j <;> rfl
  right_inv r := by fin_cases r <;> rfl

/-- BOBD variable and constraint partition of `bobdExampleSingle`, assigning complexity-causing
variable `x₁` (`u₀`) and its box bounds to the upper level and linear variables `(x₀, x₂)`
(`(l₀, l₁)`) with all remaining constraints to the lower level. -/
def bobdExampleDecomp : BOBDProgram (Fin 3) (Fin 8) (Fin 1) (Fin 2) (Fin 2) (Fin 6) where
  single := bobdExampleSingle
  varEquiv := bobdVarEquiv
  conEquiv := bobdConEquiv

@[simp] lemma bobdExampleDecomp_single : bobdExampleDecomp.single = bobdExampleSingle := by rfl
@[simp] private lemma bobdExampleDecomp_conEquiv :
    bobdExampleDecomp.conEquiv = bobdConEquiv := by rfl

/-- Coordinate assembly `σ(u, l) = (l₀, u₀, l₁)` for `bobdExampleDecomp`. -/
@[simp] theorem bobdExampleDecomp_sigma (u : Fin 1 → ℝ) (l : Fin 2 → ℝ) :
    bobdExampleDecomp.sigma u l = ![l 0, u 0, l 1] := by
  ext v; fin_cases v <;> simp [bobdExampleDecomp, bobdVarEquiv]

/-- The upper-retained constraints `0 ≤ u₀ ≤ 10` of `bobdExampleDecomp` depend only on `u`. -/
theorem bobdExampleDecomp_upperOnly : bobdExampleDecomp.UpperOnlyConstraints := by
  rw [BOBDProgram.upperOnlyConstraints_iff]
  intro rP u l₁ l₂; fin_cases rP <;> simp [bobdConEquiv, bobdExampleSingle_ineqCon_def]

/-- For every upper slice `u₀ ∈ [0, 2]`, the lower-level linear subproblem of `bobdExampleDecomp`
attains its unique minimum at `l = (5, 0)`. -/
theorem bobdExampleDecomp_reactionSet_eq {u : Fin 1 → ℝ} (hu : u 0 ∈ Icc (0 : ℝ) 2) :
    bobdExampleDecomp.toBilevelProgram.reactionSet u = {![5, 0]} := by
  let B := bobdExampleDecomp.toBilevelProgram
  have h50 : (![5, 0] : Fin 2 → ℝ) ∈ B.lowerFeasibleSet u := B.mem_lowerFeasibleSet_iff.mpr
    fun q ↦ by fin_cases q <;> simp [B, bobdConEquiv, bobdExampleSingle_ineqCon_def] <;>
      nlinarith [hu.1, hu.2]
  have hbounds : ∀ z ∈ B.lowerFeasibleSet u, 5 ≤ z 0 + z 1 ∧ 0 ≤ z 1 := fun z hz ↦ by
    have h0 := (B.mem_lowerFeasibleSet_iff.mp hz) 0
    have h4 := (B.mem_lowerFeasibleSet_iff.mp hz) 4
    simp [B, bobdConEquiv, bobdExampleSingle_ineqCon_def] at h0 h4; exact ⟨by linarith, by linarith⟩
  ext l; rw [B.mem_reactionSet_iff, mem_singleton_iff]
  refine ⟨fun ⟨hl, hmin⟩ ↦ ?_, fun h ↦ h ▸ ⟨h50, fun z hz ↦ ?_⟩⟩
  · obtain ⟨_, _⟩ := hbounds l hl; have hle := hmin ![5, 0] h50; simp [B] at hle
    have hl1 : l 1 = 0 := by linarith
    have hl0 : l 0 = 5 := by linarith
    ext j; fin_cases j <;> simp [hl0, hl1]
  · obtain ⟨_, _⟩ := hbounds z hz; simp [B]; linarith

/-- Lower-level attainment holds on every upper slice `u` of `bobdExampleDecomp` that admits a
single-level feasible extension. -/
theorem bobdExampleDecomp_slice_attained (u : Fin 1 → ℝ)
    (hfeas : ∃ l, bobdExampleDecomp.sigma u l ∈ bobdExampleSingle.feasibleSet) :
    (bobdExampleDecomp.toBilevelProgram.reactionSet u).Nonempty := by
  rcases hfeas with ⟨l, hl⟩
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
    Optimization.NonlinearProgram.isFeasible_iff] at hl
  have h1 := hl.2 1; have h4 := hl.2 4; have h6 := hl.2 6
  simp [bobdExampleSingle_ineqCon_def] at h1 h4 h6
  rw [bobdExampleDecomp_reactionSet_eq ⟨by linarith, by nlinarith⟩]; exact singleton_nonempty _

/-- Unique global optimality of `(5, 2, 0)` for `bobdExampleSingle` with optimal value `-11`. -/
theorem bobdExampleSingle_unique_globalMin :
    (![5, 2, 0] ∈ bobdExampleSingle.feasibleSet ∧
        IsMinOn bobdExampleSingle.obj bobdExampleSingle.feasibleSet ![5, 2, 0]) ∧
      bobdExampleSingle.obj ![5, 2, 0] = -11 ∧
      ∀ x ∈ bobdExampleSingle.feasibleSet, x ≠ ![5, 2, 0] → -11 < bobdExampleSingle.obj x := by
  have hfeas : (![5, 2, 0] : Fin 3 → ℝ) ∈ bobdExampleSingle.feasibleSet := by
    rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
      Optimization.NonlinearProgram.isFeasible_iff]
    refine ⟨fun i ↦ Empty.elim i, fun r ↦ ?_⟩
    fin_cases r <;> norm_num [bobdExampleSingle_ineqCon_def]
  have hstrict : ∀ x ∈ bobdExampleSingle.feasibleSet, x ≠ ![5, 2, 0] →
      -11 < bobdExampleSingle.obj x := fun x hx hne ↦ by
    rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
      Optimization.NonlinearProgram.isFeasible_iff] at hx
    have h0 := hx.2 0; have h1 := hx.2 1; have h4 := hx.2 4; have h6 := hx.2 6
    simp only [bobdExampleSingle_ineqCon_def] at h0 h1 h4 h6
    have hx1_le2 : x 1 ≤ 2 := by nlinarith
    have hquad : 0 < (x 1) ^ 2 + 2 * x 1 + 4 := by nlinarith [sq_nonneg (x 1)]
    have hident : bobdExampleSingle.obj x + 11 =
        (x 0 + x 2 - 5) + 3 * x 2 + 2 * (2 - x 1) * ((x 1) ^ 2 + 2 * x 1 + 4) := by
      simp only [bobdExampleSingle_obj]; ring
    have hcub : 0 ≤ 2 * (2 - x 1) * ((x 1) ^ 2 + 2 * x 1 + 4) := mul_nonneg (by linarith) hquad.le
    by_contra hle; push Not at hle
    have hx2 : x 2 = 0 := by linarith
    have hx0 : x 0 = 5 := by linarith
    have hx1 : x 1 = 2 := by
      nlinarith [show 2 * (2 - x 1) * ((x 1) ^ 2 + 2 * x 1 + 4) = 0 by linarith]
    exact hne (by ext i; fin_cases i <;> simp [hx0, hx1, hx2])
  have hval : bobdExampleSingle.obj ![5, 2, 0] = -11 := by norm_num
  refine ⟨⟨hfeas, isMinOn_iff.mpr fun x hx ↦ ?_⟩, hval, hstrict⟩
  by_cases h : x = ![5, 2, 0]
  · rw [h]
  · linarith [hstrict x hx h]

/-- Unique optimistic bilevel optimality of `(![2], ![5, 0])` for `bobdExampleDecomp` with optimal
objective value `-11`. -/
theorem bobdExampleDecomp_unique_bilevelOpt :
    bobdExampleDecomp.toBilevelProgram.IsOptimisticOptimum (![2], ![5, 0]) ∧
      bobdExampleDecomp.toBilevelProgram.upperObj ![2] ![5, 0] = -11 ∧
      ∀ z, bobdExampleDecomp.toBilevelProgram.IsOptimisticOptimum z ↔ z = (![2], ![5, 0]) := by
  have hiff : ∀ z, bobdExampleDecomp.toBilevelProgram.IsOptimisticOptimum z ↔
      z = (![2], ![5, 0]) := by
    rintro ⟨u, l⟩
    rw [bobdExampleDecomp.isOptimisticOptimum_iff_isGlobalMin_of_attained
      bobdExampleDecomp_upperOnly bobdExampleDecomp_slice_attained]
    simp only [bobdExampleDecomp_single]
    refine ⟨fun ⟨hxFeas, hmin⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hmin' := isMinOn_iff.mp hmin
      have heq : bobdExampleDecomp.sigma u l = ![5, 2, 0] := by
        by_contra hne
        linarith [bobdExampleSingle_unique_globalMin.2.2 _ hxFeas hne,
          hmin' ![5, 2, 0] bobdExampleSingle_unique_globalMin.1.1,
          bobdExampleSingle_unique_globalMin.2.1]
      rw [bobdExampleDecomp_sigma] at heq
      have hu0 : u 0 = 2 := by simpa using congr_fun heq 1
      have hl0 : l 0 = 5 := by simpa using congr_fun heq 0
      have hl1 : l 1 = 0 := by simpa using congr_fun heq 2
      exact Prod.ext (by ext i; fin_cases i; simp [hu0])
        (by ext j; fin_cases j <;> simp [hl0, hl1])
    · cases h
      have hsig : bobdExampleDecomp.sigma ![2] ![5, 0] = ![5, 2, 0] := by
        rw [bobdExampleDecomp_sigma]; ext v; fin_cases v <;> rfl
      simpa [hsig] using bobdExampleSingle_unique_globalMin.1
  exact ⟨(hiff _).mpr rfl, by simp; norm_num, hiff⟩

/-! ### Private 1D Euclidean Smoothness, Compactness, and Derivative Helpers -/

private abbrev e₁ : (Fin 1 → ℝ) ≃L[ℝ] ℝ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ
private abbrev e₁Prod : ((Fin 1 → ℝ) × (Fin 1 → ℝ)) ≃L[ℝ] (ℝ × ℝ) := e₁.prodCongr e₁

private lemma eq_vec1_iff (y : Fin 1 → ℝ) (t : ℝ) : y = ![t] ↔ y 0 = t :=
  ⟨fun h ↦ by simp [h], fun h ↦ by ext i; fin_cases i; exact h⟩

private lemma contDiff_uncurry_1D {h : ℝ → ℝ → ℝ} (hh : ContDiff ℝ ⊤ (Function.uncurry h)) :
    ContDiff ℝ ⊤ (Function.uncurry fun x y : Fin 1 → ℝ ↦ h (x 0) (y 0)) := by
  have heq : (Function.uncurry fun x y : Fin 1 → ℝ ↦ h (x 0) (y 0)) =
      (Function.uncurry h) ∘ e₁Prod := by ext ⟨_, _⟩; rfl
  exact heq ▸ hh.comp e₁Prod.contDiff

private def mk1D {P Q : ℕ} (F f : ℝ → ℝ → ℝ) (G : Fin P → ℝ → ℝ → ℝ)
    (g : Fin Q → ℝ → ℝ → ℝ) : EuclideanBilevelProgram 1 1 P Q where
  upperObj x y := F (x 0) (y 0)
  lowerObj x y := f (x 0) (y 0)
  upperCon p x y := G p (x 0) (y 0)
  lowerCon q x y := g q (x 0) (y 0)

private def SmoothData {P Q : ℕ} (prob : EuclideanBilevelProgram 1 1 P Q) : Prop :=
  ContDiff ℝ ⊤ (Function.uncurry prob.upperObj) ∧
    ContDiff ℝ ⊤ (Function.uncurry prob.lowerObj) ∧
    (∀ p, ContDiff ℝ ⊤ (Function.uncurry (prob.upperCon p))) ∧
    (∀ q, ContDiff ℝ ⊤ (Function.uncurry (prob.lowerCon q)))

private lemma mk1D_smooth {P Q : ℕ} {F f : ℝ → ℝ → ℝ} {G : Fin P → ℝ → ℝ → ℝ}
    {g : Fin Q → ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ ⊤ (Function.uncurry F) := by rw [Function.uncurry_def]; fun_prop)
    (hf : ContDiff ℝ ⊤ (Function.uncurry f) := by rw [Function.uncurry_def]; fun_prop)
    (hG : ∀ p, ContDiff ℝ ⊤ (Function.uncurry (G p)) := by
      intro p; fin_cases p <;> (rw [Function.uncurry_def]; dsimp; fun_prop))
    (hg : ∀ q, ContDiff ℝ ⊤ (Function.uncurry (g q)) := by
      intro q; fin_cases q <;> (rw [Function.uncurry_def]; dsimp; fun_prop)) :
    SmoothData (mk1D F f G g) :=
  ⟨contDiff_uncurry_1D hF, contDiff_uncurry_1D hf,
    fun p ↦ contDiff_uncurry_1D (hG p), fun q ↦ contDiff_uncurry_1D (hg q)⟩

private lemma isCompact_constraintSet_1D {P Q : ℕ} (prob : EuclideanBilevelProgram 1 1 P Q)
    {a b c d : ℝ} (hG : ∀ p, ContDiff ℝ ⊤ (Function.uncurry (prob.upperCon p)))
    (hg : ∀ q, ContDiff ℝ ⊤ (Function.uncurry (prob.lowerCon q)))
    (hsub : ∀ z ∈ prob.constraintSet, (z.1 0, z.2 0) ∈ Icc a b ×ˢ Icc c d) :
    IsClosed prob.constraintSet ∧ IsCompact prob.constraintSet := by
  have heq : prob.constraintSet = (⋂ p, {z | Function.uncurry (prob.upperCon p) z ≤ 0}) ∩
      (⋂ q, {z | Function.uncurry (prob.lowerCon q) z ≤ 0}) := by
    ext ⟨_, _⟩; simp [BilevelProgram.mem_constraintSet_iff]
  have hcl : IsClosed prob.constraintSet := heq ▸
    (isClosed_iInter fun p ↦ isClosed_le (hG p).continuous continuous_const).inter
      (isClosed_iInter fun q ↦ isClosed_le (hg q).continuous continuous_const)
  have hbox :=
    ((isCompact_Icc (a := a) (b := b)).prod (isCompact_Icc (a := c) (b := d))).image
      e₁Prod.symm.continuous
  exact ⟨hcl, hbox.of_isClosed_subset hcl fun z hz ↦
    ⟨e₁Prod z, hsub z hz, e₁Prod.symm_apply_apply z⟩⟩

private lemma fderiv_1D_eq {h : ℝ × ℝ → ℝ} {f' : (ℝ × ℝ) →L[ℝ] ℝ}
    {z d : (Fin 1 → ℝ) × (Fin 1 → ℝ)} (hh : HasFDerivAt h f' (z.1 0, z.2 0)) :
    fderiv ℝ (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ h (p.1 0, p.2 0)) z d = f' (d.1 0, d.2 0) := by
  change fderiv ℝ (h ∘ e₁Prod) z d = _
  rw [(hh.comp z e₁Prod.hasFDerivAt).fderiv]; rfl

private abbrev hf_fst (p : ℝ × ℝ) := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)
private abbrev hf_snd (p : ℝ × ℝ) := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)

private lemma fderiv_1D_fst (a c : ℝ) (z d : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    fderiv ℝ (Function.uncurry fun x (_ : Fin 1 → ℝ) ↦ a * x 0 + c) z d = a * d.1 0 :=
  (fderiv_1D_eq (((hf_fst _).const_mul a).add_const c)).trans (by simp)

private lemma fderiv_1D_snd (b c : ℝ) (z d : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    fderiv ℝ (Function.uncurry fun (_ : Fin 1 → ℝ) y ↦ b * y 0 + c) z d = b * d.2 0 :=
  (fderiv_1D_eq (((hf_snd _).const_mul b).add_const c)).trans (by simp)

private lemma fderiv_1D_cubic_fst (z d : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    fderiv ℝ (Function.uncurry fun x y : Fin 1 → ℝ ↦ (y 0 - 1) * (y 0 - 2) ^ 2 + x 0) z d =
      ((z.2 0 - 2) ^ 2 + 2 * (z.2 0 - 1) * (z.2 0 - 2)) * d.2 0 + d.1 0 :=
  (fderiv_1D_eq ((((hf_snd _).sub_const 1).mul (((hf_snd _).sub_const 2).pow 2)).add
    (hf_fst _))).trans (by simp; linarith)

private lemma fderiv_1D_cubic_fst_sq (z d : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    fderiv ℝ (Function.uncurry fun x y : Fin 1 → ℝ ↦ (y 0 - 1) * (y 0 - 2) ^ 2 + (x 0) ^ 2) z d =
      ((z.2 0 - 2) ^ 2 + 2 * (z.2 0 - 1) * (z.2 0 - 2)) * d.2 0 + 2 * z.1 0 * d.1 0 :=
  (fderiv_1D_eq ((((hf_snd _).sub_const 1).mul (((hf_snd _).sub_const 2).pow 2)).add
    ((hf_fst _).pow 2))).trans (by simp; linarith)

private lemma unitInterval_1D_hasLowerMFCQ {P : ℕ} (prob : EuclideanBilevelProgram 1 1 P 2)
    (hl : prob.lowerCon = fun q _ y ↦ match q with | 0 => -y 0 | 1 => y 0 - 1)
    {x y : Fin 1 → ℝ} (hy : y ∈ prob.lowerFeasibleSet x) : prob.HasLowerMFCQ x y := by
  refine (prob.hasLowerMFCQ_iff).mpr ⟨hy, ![1 / 2 - y 0], fun q hq ↦ ?_⟩
  rw [hl] at hq ⊢; fin_cases q <;> dsimp at hq ⊢
  · exact (fderiv_1D_eq (hf_snd _).neg).trans_lt (by simp; linarith)
  · exact (fderiv_1D_eq ((hf_snd _).sub_const 1)).trans_lt (by simp; linarith)

private lemma unitConstLower_reactionSet {P : ℕ} (prob : EuclideanBilevelProgram 1 1 P 2)
    (hf : prob.lowerObj = fun _ _ ↦ 0)
    (hg : prob.lowerCon = fun q _ y ↦ match q with | 0 => -y 0 | 1 => y 0 - 1) :
    (∀ x, prob.reactionSet x = {y : Fin 1 → ℝ | 0 ≤ y 0 ∧ y 0 ≤ 1}) ∧
      LowerHemicontinuous prob.reactionSet := by
  have hΨ : ∀ x, prob.reactionSet x = {y : Fin 1 → ℝ | 0 ≤ y 0 ∧ y 0 ≤ 1} := fun _ ↦ by
    ext y; rw [prob.mem_reactionSet_iff, prob.mem_lowerFeasibleSet_iff, mem_ofPred, hf, hg]
    refine ⟨fun ⟨hy, _⟩ ↦ ?_, fun ⟨hy0, hy1⟩ ↦
      ⟨fun q ↦ by fin_cases q <;> dsimp <;> linarith, fun _ _ ↦ le_rfl⟩⟩
    have l0 := hy 0; have l1 := hy 1; exact ⟨by dsimp at l0; linarith, by dsimp at l1; linarith⟩
  exact ⟨hΨ, lowerHemicontinuous_iff.mpr fun _ ↦ lowerHemicontinuousAt_iff.mpr fun _ _ hne ↦
    Filter.Eventually.of_forall fun _ ↦ by simpa [hΨ] using hne⟩

/-! ### 2. Joint Non-Vacuity and Optimistic-vs-Pessimistic Gap Witnesses (`main.tex:196-240`) -/

/-- Joint non-vacuity witness for `optimistic_bilevel_optimum_exists_of_contDiff`: a smooth
coupled `EuclideanBilevelProgram 1 1 2 2` satisfying all hypotheses of the optimistic existence
theorem and admitting an optimistic bilevel optimum. -/
theorem optimistic_exists_witness :
    ∃ prob : EuclideanBilevelProgram 1 1 2 2,
      ¬ prob.IsUncoupled ∧ ContDiff ℝ ⊤ (Function.uncurry prob.upperObj) ∧
      ContDiff ℝ ⊤ (Function.uncurry prob.lowerObj) ∧
      (∀ p, ContDiff ℝ ⊤ (Function.uncurry (prob.upperCon p))) ∧
      (∀ q, ContDiff ℝ ⊤ (Function.uncurry (prob.lowerCon q))) ∧
      IsCompact prob.constraintSet ∧
      (∀ x ∈ Prod.fst '' prob.constraintSet, ∀ y ∈ prob.lowerFeasibleSet x,
        prob.HasLowerMFCQ x y) ∧ prob.inducibleRegion.Nonempty ∧
      ∃ z, prob.IsOptimisticOptimum z := by
  let prob := mk1D (P := 2) (Q := 2) (fun u v ↦ (u - 1 / 2) ^ 2 + v ^ 2) (fun u v ↦ (v - u) ^ 2)
    (fun p u v ↦ match p with | 0 => -u | 1 => u + v - 1)
    (fun q _ v ↦ match q with | 0 => -v | 1 => v - 1)
  have hnot_unc : ¬ prob.IsUncoupled := fun h ↦ by
    have h1 := (prob.isUncoupled_iff.mp h) 1 ![0] ![0] ![1]; norm_num [prob, mk1D] at h1
  obtain ⟨hF, hf, hG, hg⟩ : SmoothData prob := mk1D_smooth
  obtain ⟨_, hΦ_comp⟩ := isCompact_constraintSet_1D prob (a := 0) (b := 1) (c := 0) (d := 1) hG hg
    fun z hz ↦ by
      rcases (prob.mem_constraintSet_iff).mp hz with ⟨hU, hL⟩
      have u0 := hU 0; have u1 := hU 1; have l0 := hL 0; have l1 := hL 1
      exact ⟨⟨by dsimp [prob, mk1D] at u0; linarith, by dsimp [prob, mk1D] at u1 l0; linarith⟩,
        ⟨by dsimp [prob, mk1D] at l0; linarith, by dsimp [prob, mk1D] at l1; linarith⟩⟩
  have hmfcq : ∀ x ∈ Prod.fst '' prob.constraintSet, ∀ y ∈ prob.lowerFeasibleSet x,
      prob.HasLowerMFCQ x y := fun _ _ _ hy ↦
    unitInterval_1D_hasLowerMFCQ prob (by ext q _ _; fin_cases q <;> rfl) hy
  have hFeas : prob.inducibleRegion.Nonempty := ⟨(![0], ![0]),
    (mem_inducibleRegion_iff_bilevel_constraints prob _ _).mpr
      ⟨fun p ↦ by fin_cases p <;> norm_num [prob, mk1D],
        fun q ↦ by fin_cases q <;> norm_num [prob, mk1D],
        fun z _ ↦ by dsimp [prob, mk1D]; nlinarith [sq_nonneg (z 0)]⟩⟩
  exact ⟨prob, hnot_unc, hF, hf, hG, hg, hΦ_comp, hmfcq, hFeas,
    optimistic_bilevel_optimum_exists_of_contDiff (le_top : (1 : WithTop ℕ∞) ≤ ⊤) prob
      hF hf hG hg hΦ_comp hmfcq hFeas⟩

/-- Smooth non-vacuity and optimistic-vs-pessimistic gap witness simultaneously satisfying all
hypotheses of `optimistic_bilevel_optimum_exists_of_contDiff`,
`pessimistic_bilevel_optimum_exists_of_uncoupled`, and
`pessimistic_bilevel_optimum_exists_of_coupled`, with optimistic optimum `(![0], ![0])` of value
`0` and pessimistic optimum `(![0], ![1])` of strictly larger value `1`. -/
theorem optimistic_vs_pessimistic_gap_witness :
    ∃ prob : EuclideanBilevelProgram 1 1 2 2,
      prob.IsUncoupled ∧ ContDiff ℝ ⊤ (Function.uncurry prob.upperObj) ∧
      ContDiff ℝ ⊤ (Function.uncurry prob.lowerObj) ∧
      (∀ p, ContDiff ℝ ⊤ (Function.uncurry (prob.upperCon p))) ∧
      (∀ q, ContDiff ℝ ⊤ (Function.uncurry (prob.lowerCon q))) ∧
      prob.constraintSet.Nonempty ∧ IsCompact prob.constraintSet ∧
      (∀ x ∈ Prod.fst '' prob.constraintSet, ∀ y ∈ prob.lowerFeasibleSet x,
        prob.HasLowerMFCQ x y) ∧ prob.inducibleRegion.Nonempty ∧
      (∀ x ∈ Prod.fst '' prob.constraintSet, (prob.reactionSet x).Nonempty) ∧
      LowerHemicontinuousOn prob.reactionSet (Prod.fst '' prob.constraintSet) ∧
      prob.pessimisticSet.Nonempty ∧
      prob.IsOptimisticOptimum (![0], ![0]) ∧ prob.upperObj ![0] ![0] = 0 ∧
      prob.IsPessimisticOptimum (![0], ![1]) ∧ prob.upperObj ![0] ![1] = 1 ∧
      prob.upperObj ![0] ![0] < prob.upperObj ![0] ![1] := by
  let prob := mk1D (P := 2) (Q := 2) (fun u v ↦ u + v) (fun _ _ ↦ 0)
    (fun p u _ ↦ match p with | 0 => -u | 1 => u - 1)
    (fun q _ v ↦ match q with | 0 => -v | 1 => v - 1)
  have hunc : prob.IsUncoupled := (prob.isUncoupled_iff).mpr fun p _ _ _ ↦ by fin_cases p <;> rfl
  obtain ⟨hF, hf, hG, hg⟩ : SmoothData prob := mk1D_smooth
  have hΦ_iff : ∀ {z}, z ∈ prob.constraintSet ↔
      (0 ≤ z.1 0 ∧ z.1 0 ≤ 1) ∧ (0 ≤ z.2 0 ∧ z.2 0 ≤ 1) := fun {z} ↦ by
    rw [prob.mem_constraintSet_iff]
    refine ⟨fun ⟨hU, hL⟩ ↦ ?_, fun ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ ↦
      ⟨fun p ↦ by fin_cases p <;> dsimp [prob, mk1D] <;> linarith,
        fun q ↦ by fin_cases q <;> dsimp [prob, mk1D] <;> linarith⟩⟩
    have u0 := hU 0; have u1 := hU 1; have l0 := hL 0; have l1 := hL 1
    exact ⟨⟨by dsimp [prob, mk1D] at u0; linarith, by dsimp [prob, mk1D] at u1; linarith⟩,
      ⟨by dsimp [prob, mk1D] at l0; linarith, by dsimp [prob, mk1D] at l1; linarith⟩⟩
  obtain ⟨hΨ_eq, hΨ_lhc⟩ := unitConstLower_reactionSet prob rfl
    (by ext q _ _; fin_cases q <;> rfl)
  obtain ⟨_, hΦ_comp⟩ := isCompact_constraintSet_1D prob (a := 0) (b := 1) (c := 0) (d := 1) hG hg
    fun _ hz ↦ hΦ_iff.mp hz
  have hopt : prob.IsOptimisticOptimum (![0], ![0]) := by
    rw [prob.isOptimisticOptimum_iff, prob.mem_inducibleRegion_iff, hΦ_iff, hΨ_eq]
    refine ⟨⟨by norm_num, by norm_num⟩, fun w hw ↦ ?_⟩
    have hwΦ := hΦ_iff.mp ((prob.mem_inducibleRegion_iff).mp hw).1
    dsimp [prob, mk1D]; linarith [hwΦ.1.1, hwΦ.2.1]
  have hpess : prob.IsPessimisticOptimum (![0], ![1]) := by
    rw [prob.isPessimisticOptimum_iff, prob.mem_pessimisticSet_iff,
      prob.mem_pessimisticChoice_iff, hΦ_iff, hΨ_eq]
    refine ⟨⟨by norm_num, by norm_num, fun z hz ↦ by dsimp [prob, mk1D]; linarith [hz.2]⟩,
      fun w hw ↦ ?_⟩
    rcases (prob.mem_pessimisticSet_iff).mp hw with ⟨hwΦ, hwψ⟩
    have hmax := ((prob.mem_pessimisticChoice_iff).mp hwψ).2 ![1] (by rw [hΨ_eq]; norm_num)
    dsimp [prob, mk1D] at hmax ⊢; linarith [(hΦ_iff.mp hwΦ).1.1]
  exact ⟨prob, hunc, hF, hf, hG, hg, ⟨(![0], ![0]), hΦ_iff.mpr (by norm_num)⟩, hΦ_comp,
    fun _ _ _ hy ↦ unitInterval_1D_hasLowerMFCQ prob (by ext q _ _; fin_cases q <;> rfl) hy,
    ⟨(![0], ![0]), ((prob.isOptimisticOptimum_iff).mp hopt).1⟩,
    fun _ _ ↦ ⟨![0], by rw [hΨ_eq]; norm_num⟩, hΨ_lhc.lowerHemicontinuousOn _,
    ⟨(![0], ![1]), ((prob.isPessimisticOptimum_iff).mp hpess).1⟩,
    hopt, by norm_num [prob, mk1D], hpess, by norm_num [prob, mk1D], by norm_num [prob, mk1D]⟩

/-! ### 3. Smooth Polynomial Sharpness Counterexamples on `EuclideanBilevelProgram`
(`README.md#formalization-notes`) -/

/-- Smooth polynomial counterexample on `EuclideanBilevelProgram 1 1 2 3` with uncoupled upper
constraints, nonempty compact `Φ`, nonempty `I`, and joint `(x, y)`-MFCQ at every point of `Φ`,
for which no optimistic bilevel optimum exists. -/
theorem erratum_theo1_joint_mfcq_counterexample :
    ∃ prob : EuclideanBilevelProgram 1 1 2 3,
      ContDiff ℝ ⊤ (Function.uncurry prob.upperObj) ∧
      ContDiff ℝ ⊤ (Function.uncurry prob.lowerObj) ∧
      (∀ p, ContDiff ℝ ⊤ (Function.uncurry (prob.upperCon p))) ∧
      (∀ q, ContDiff ℝ ⊤ (Function.uncurry (prob.lowerCon q))) ∧
      prob.IsUncoupled ∧ prob.constraintSet.Nonempty ∧ IsCompact prob.constraintSet ∧
      prob.inducibleRegion.Nonempty ∧
      (∀ z ∈ prob.constraintSet, ∃ d : (Fin 1 → ℝ) × (Fin 1 → ℝ),
        (∀ p, prob.upperCon p z.1 z.2 = 0 →
          fderiv ℝ (Function.uncurry (prob.upperCon p)) z d < 0) ∧
        (∀ q, prob.lowerCon q z.1 z.2 = 0 →
          fderiv ℝ (Function.uncurry (prob.lowerCon q)) z d < 0)) ∧
      ¬ ∃ z, prob.IsOptimisticOptimum z := by
  let prob := mk1D (P := 2) (Q := 3) (fun u v ↦ u ^ 2 + (v - 1) ^ 2) (fun _ v ↦ -v)
    (fun p u _ ↦ match p with | 0 => (-1 : ℝ) * u + (-1) | 1 => (1 : ℝ) * u + (-1))
    (fun q u v ↦ match q with
      | 0 => (-1 : ℝ) * v + 0 | 1 => (1 : ℝ) * v + (-3) | 2 => (v - 1) * (v - 2) ^ 2 + u)
  have hunc : prob.IsUncoupled := (prob.isUncoupled_iff).mpr fun p _ _ _ ↦ by fin_cases p <;> rfl
  obtain ⟨hF, hf, hG, hg⟩ : SmoothData prob := mk1D_smooth
  have h02Φ : (![0], ![2]) ∈ prob.constraintSet := (prob.mem_constraintSet_iff).mpr
    ⟨fun p ↦ by fin_cases p <;> norm_num [prob, mk1D],
      fun q ↦ by fin_cases q <;> norm_num [prob, mk1D]⟩
  have hΦ_sub : ∀ z ∈ prob.constraintSet, (z.1 0, z.2 0) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 3 :=
    fun z hz ↦ by
      rcases (prob.mem_constraintSet_iff).mp hz with ⟨hU, hL⟩
      have h0 := hU 0; have h1 := hU 1; have h2 := hL 0; have h3 := hL 1
      exact ⟨⟨by dsimp [prob, mk1D] at h0; linarith, by dsimp [prob, mk1D] at h1; linarith⟩,
        ⟨by dsimp [prob, mk1D] at h2; linarith, by dsimp [prob, mk1D] at h3; linarith⟩⟩
  obtain ⟨hΦ_closed, hΦ_comp⟩ := isCompact_constraintSet_1D prob hG hg hΦ_sub
  have h02I : (![0], ![2]) ∈ prob.inducibleRegion := by
    rw [prob.mem_inducibleRegion_iff, prob.mem_reactionSet_iff]
    refine ⟨h02Φ, prob.mem_lowerFeasibleSet_of_mem_constraintSet h02Φ, fun y hy ↦ ?_⟩
    have hy2 : (y 0 - 1) * (y 0 - 2) ^ 2 ≤ 0 := by
      simpa [prob, mk1D] using (prob.mem_lowerFeasibleSet_iff.mp hy) 2
    have hle2 : y 0 ≤ 2 := by
      by_contra hgt; push Not at hgt
      linarith [mul_pos (show 0 < y 0 - 1 by linarith)
        (sq_pos_of_pos (show 0 < y 0 - 2 by linarith))]
    dsimp [prob, mk1D]; linarith
  have hmfcq_joint : ∀ z ∈ prob.constraintSet, ∃ d : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      (∀ p, prob.upperCon p z.1 z.2 = 0 → fderiv ℝ (Function.uncurry (prob.upperCon p)) z d < 0) ∧
      (∀ q, prob.lowerCon q z.1 z.2 = 0 →
        fderiv ℝ (Function.uncurry (prob.lowerCon q)) z d < 0) := fun ⟨x, y⟩ hz ↦ by
    obtain ⟨⟨hx_lo, _⟩, _⟩ : (-1 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ y 0 ∧ y 0 ≤ 3) := hΦ_sub _ hz
    have hg2_le : (y 0 - 1) * (y 0 - 2) ^ 2 + x 0 ≤ 0 := ((prob.mem_constraintSet_iff).mp hz).2 2
    have hy_ne3 : (1 : ℝ) * y 0 + (-3) ≠ 0 := fun h3 ↦ by nlinarith
    by_cases hx_eq : x 0 = -1
    · let α : ℝ := (y 0 - 2) ^ 2 + 2 * (y 0 - 1) * (y 0 - 2)
      let d2 : ℝ :=
        if y 0 = 0 then 1 else if (y 0 - 1) * (y 0 - 2) ^ 2 + x 0 = 0 then -2 / α else 0
      refine ⟨(![1], ![d2]), fun p hp ↦ ?_, fun q hq ↦ ?_⟩
      · fin_cases p
        · dsimp only [prob, mk1D]; rw [fderiv_1D_fst]; norm_num
        · exfalso; dsimp [prob, mk1D] at hp; linarith
      · fin_cases q
        · dsimp only [prob, mk1D, d2] at hq ⊢; rw [fderiv_1D_snd]; simp [show y 0 = 0 by linarith]
        · exfalso; exact hy_ne3 hq
        · dsimp [prob, mk1D] at hq
          have hy0 : y 0 ≠ 0 := fun h ↦ by linarith [show x 0 = 4 by nlinarith]
          have hy_gt2 : 2 < y 0 := by
            by_contra hle2; push Not at hle2
            by_cases hy1 : y 0 ≤ 1
            · linarith [mul_nonpos_of_nonpos_of_nonneg
                (show y 0 - 1 ≤ 0 by linarith) (sq_nonneg (y 0 - 2))]
            · push Not at hy1; nlinarith [show (y 0 - 2) ^ 2 < 1 by nlinarith]
          have hα_pos : 0 < α := by dsimp [α]; nlinarith
          dsimp only [prob, mk1D, d2]; rw [fderiv_1D_cubic_fst]
          simp only [hy0, hq, ↓reduceIte, Matrix.cons_val_zero]
          change α * (-2 / α) + 1 < 0; rw [mul_div_cancel₀ (-2) hα_pos.ne']; norm_num
    · have hx_gt : -1 < x 0 := lt_of_le_of_ne hx_lo (Ne.symm hx_eq)
      refine ⟨(![-1], ![if y 0 = 0 then 1 else 0]), fun p hp ↦ ?_, fun q hq ↦ ?_⟩
      · fin_cases p
        · exfalso; dsimp [prob, mk1D] at hp; linarith
        · dsimp only [prob, mk1D]; rw [fderiv_1D_fst]; norm_num
      · fin_cases q
        · dsimp only [prob, mk1D] at hq ⊢; rw [fderiv_1D_snd]; simp [show y 0 = 0 by linarith]
        · exfalso; exact hy_ne3 hq
        · dsimp only [prob, mk1D] at hq ⊢
          rw [fderiv_1D_cubic_fst]; simp [show y 0 ≠ 0 from fun h ↦ by nlinarith]
  have hno_opt : ¬ ∃ z, prob.IsOptimisticOptimum z := by
    rintro ⟨⟨x₀, y₀⟩, hopt⟩; rcases (prob.isOptimisticOptimum_iff).mp hopt with ⟨hz₀I, hz₀_min⟩
    let δ : ℝ := prob.upperObj x₀ y₀
    have hδ_pos : 0 < δ := by
      by_contra hle; push Not at hle
      have hx0 : x₀ = ![0] := (eq_vec1_iff _ _).mpr (by dsimp [δ, prob, mk1D] at hle; nlinarith)
      have hy1 : y₀ 0 = 1 := by dsimp [δ, prob, mk1D] at hle; nlinarith
      subst hx0
      have hle_f := ((prob.mem_reactionSet_iff).mp ((prob.mem_inducibleRegion_iff).mp hz₀I).2).2
        ![2] (prob.mem_lowerFeasibleSet_of_mem_constraintSet h02Φ)
      dsimp [prob, mk1D] at hle_f; linarith
    let t : ℝ := min (1 / 2) (δ / 3)
    have ht_pos : 0 < t := lt_min (by norm_num) (by linarith)
    have ht_memΦ : (![t], ![1 - t]) ∈ prob.constraintSet := (prob.mem_constraintSet_iff).mpr
      ⟨fun p ↦ by fin_cases p <;> dsimp [prob, mk1D] <;> linarith [min_le_left (1 / 2) (δ / 3)],
        fun q ↦ by fin_cases q <;> dsimp [prob, mk1D] <;>
          nlinarith [min_le_left (1 / 2) (δ / 3), mul_nonneg ht_pos.le (sq_nonneg t)]⟩
    obtain ⟨-, -, ⟨y₁, hy₁Ψ⟩, -⟩ := prob.isCompact_reactionSet_of_uncoupled hunc hF.continuous
      hf.continuous hΦ_comp hΦ_closed ⟨(![t], ![1 - t]), ht_memΦ, rfl⟩
    have hy₁Φ : (![t], y₁) ∈ prob.constraintSet :=
      (prob.mem_constraintSet_iff_mem_lowerFeasibleSet_of_uncoupled hunc
        ⟨(![t], ![1 - t]), ht_memΦ, rfl⟩ y₁).mpr ((prob.mem_reactionSet_iff).mp hy₁Ψ).1
    have hy₁_ge : 1 - t ≤ y₁ 0 := by
      have hmin := ((prob.mem_reactionSet_iff).mp hy₁Ψ).2 ![1 - t]
        (prob.mem_lowerFeasibleSet_of_mem_constraintSet ht_memΦ)
      dsimp [prob, mk1D] at hmin; linarith
    have hy₁_lt1 : y₁ 0 < 1 := by
      have hg2 : (y₁ 0 - 1) * (y₁ 0 - 2) ^ 2 + t ≤ 0 := ((prob.mem_constraintSet_iff).mp hy₁Φ).2 2
      by_contra hge1; push Not at hge1
      linarith [mul_nonneg (show 0 ≤ y₁ 0 - 1 by linarith) (sq_nonneg (y₁ 0 - 2))]
    have hmin_le : δ ≤ prob.upperObj ![t] y₁ :=
      hz₀_min (![t], y₁) ((prob.mem_inducibleRegion_iff).mpr ⟨hy₁Φ, hy₁Ψ⟩)
    dsimp [prob, mk1D] at hmin_le
    nlinarith [show t ≤ 1 / 2 from min_le_left _ _, show t ≤ δ / 3 from min_le_right _ _]
  exact ⟨prob, hF, hf, hG, hg, hunc, ⟨(![0], ![2]), h02Φ⟩, hΦ_comp, ⟨(![0], ![2]), h02I⟩,
    hmfcq_joint, hno_opt⟩

/-- Smooth polynomial counterexample on `EuclideanBilevelProgram 1 1 4 2` with nonempty compact
`Φ` and nonempty `I` satisfying both lower-level MFCQ and joint `(x, y)`-MFCQ at every point of
`Φ`, yet admitting no optimistic bilevel optimum because lower-level MFCQ fails on `gph Ω \ Φ`. -/
theorem erratum_theo1_restricted_mfcq_counterexample :
    ∃ prob : EuclideanBilevelProgram 1 1 4 2,
      ContDiff ℝ ⊤ (Function.uncurry prob.upperObj) ∧
      ContDiff ℝ ⊤ (Function.uncurry prob.lowerObj) ∧
      (∀ p, ContDiff ℝ ⊤ (Function.uncurry (prob.upperCon p))) ∧
      (∀ q, ContDiff ℝ ⊤ (Function.uncurry (prob.lowerCon q))) ∧
      prob.constraintSet.Nonempty ∧ IsCompact prob.constraintSet ∧
      prob.inducibleRegion.Nonempty ∧
      (∀ z ∈ prob.constraintSet, prob.HasLowerMFCQ z.1 z.2) ∧
      (∀ z ∈ prob.constraintSet, ∃ d : (Fin 1 → ℝ) × (Fin 1 → ℝ),
        (∀ p, prob.upperCon p z.1 z.2 = 0 →
          fderiv ℝ (Function.uncurry (prob.upperCon p)) z d < 0) ∧
        (∀ q, prob.lowerCon q z.1 z.2 = 0 →
          fderiv ℝ (Function.uncurry (prob.lowerCon q)) z d < 0)) ∧
      ¬ ∃ z, prob.IsOptimisticOptimum z := by
  let prob := mk1D (P := 4) (Q := 2) (fun u _ ↦ u) (fun _ v ↦ -v)
    (fun p u v ↦ match p with
      | 0 => (-1 : ℝ) * u + 0 | 1 => (1 : ℝ) * u + (-1)
      | 2 => (-1 : ℝ) * v + 0 | 3 => (1 : ℝ) * v + (-1))
    (fun q u v ↦ match q with | 0 => (-1 : ℝ) * v + 0 | 1 => (v - 1) * (v - 2) ^ 2 + u ^ 2)
  obtain ⟨hF, hf, hG, hg⟩ : SmoothData prob := mk1D_smooth
  have h00Φ : (![0], ![0]) ∈ prob.constraintSet := (prob.mem_constraintSet_iff).mpr
    ⟨fun p ↦ by fin_cases p <;> norm_num [prob, mk1D],
      fun q ↦ by fin_cases q <;> norm_num [prob, mk1D]⟩
  have hΦ_sub : ∀ z ∈ prob.constraintSet, (z.1 0, z.2 0) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    fun z hz ↦ by
      have ⟨hU, _⟩ := (prob.mem_constraintSet_iff).mp hz
      have h0 := hU 0; have h1 := hU 1; have h2 := hU 2; have h3 := hU 3
      exact ⟨⟨by dsimp [prob, mk1D] at h0; linarith, by dsimp [prob, mk1D] at h1; linarith⟩,
        ⟨by dsimp [prob, mk1D] at h2; linarith, by dsimp [prob, mk1D] at h3; linarith⟩⟩
  obtain ⟨_, hΦ_comp⟩ := isCompact_constraintSet_1D prob hG hg hΦ_sub
  have hex_slice : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → ∃ y, (![t], y) ∈ prob.inducibleRegion :=
    fun t ht_pos _ ↦ by
    have h0Ω : (![0] : Fin 1 → ℝ) ∈ prob.lowerFeasibleSet ![t] :=
      (prob.mem_lowerFeasibleSet_iff).mpr fun q ↦ by
        fin_cases q <;> dsimp [prob, mk1D] <;> nlinarith
    have hΩ_sub : prob.lowerFeasibleSet ![t] ⊆ e₁.symm '' Icc (0 : ℝ) 1 := fun y hy ↦ by
      have hy' := (prob.mem_lowerFeasibleSet_iff).mp hy; have hy0 := hy' 0; have hy1 := hy' 1
      refine ⟨y 0, ⟨by dsimp [prob, mk1D] at hy0; linarith, ?_⟩, e₁.symm_apply_apply y⟩
      by_contra hgt1; push Not at hgt1; dsimp [prob, mk1D] at hy1
      linarith [sq_pos_of_pos ht_pos,
        mul_nonneg (show 0 ≤ y 0 - 1 by linarith) (sq_nonneg (y 0 - 2))]
    have hΩ_closed : IsClosed (prob.lowerFeasibleSet ![t]) := by
      have heq : prob.lowerFeasibleSet ![t] = ⋂ q, {y | prob.lowerCon q ![t] y ≤ 0} := by
        ext y; simp [prob.mem_lowerFeasibleSet_iff]
      rw [heq]; refine isClosed_iInter fun q ↦ isClosed_le ?_ continuous_const
      exact (hg q).continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨y, hyΩ, hy_min⟩ := ((isCompact_Icc.image e₁.symm.continuous).of_isClosed_subset
      hΩ_closed hΩ_sub).exists_isMinOn ⟨![0], h0Ω⟩
      (hf.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
    rcases hΩ_sub hyΩ with ⟨v, hv, hy_eq⟩; have hv0 : y 0 = v := by simp [← hy_eq, e₁]
    exact ⟨y, (prob.mem_inducibleRegion_iff).mpr ⟨(prob.mem_constraintSet_iff).mpr
      ⟨fun p ↦ by fin_cases p <;> dsimp [prob, mk1D] <;> linarith [hv.1, hv.2],
        (prob.mem_lowerFeasibleSet_iff).mp hyΩ⟩,
      (prob.mem_reactionSet_iff).mpr ⟨hyΩ, isMinOn_iff.mp hy_min⟩⟩⟩
  obtain ⟨y_half, hy_half⟩ := hex_slice (1 / 2) (by norm_num) le_rfl
  have hmfcq_lower : ∀ z ∈ prob.constraintSet, prob.HasLowerMFCQ z.1 z.2 := fun ⟨x, y⟩ hz ↦ by
    obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ : (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ y 0 ∧ y 0 ≤ 1) := hΦ_sub _ hz
    refine (prob.hasLowerMFCQ_iff).mpr ⟨prob.mem_lowerFeasibleSet_of_mem_constraintSet hz,
      ![if y 0 = 0 then 1 else -1], fun q hq ↦ ?_⟩
    fin_cases q
    · dsimp only [prob, mk1D] at hq ⊢; rw [fderiv_1D_snd]; simp [show y 0 = 0 by linarith]
    · dsimp [prob, mk1D] at hq; have hy_ne : y 0 ≠ 0 := fun h ↦ by nlinarith
      dsimp only [prob, mk1D]; rw [fderiv_1D_cubic_fst_sq]
      simp only [hy_ne, ↓reduceIte, Matrix.cons_val_zero, Pi.zero_apply]; nlinarith
  have hmfcq_joint : ∀ z ∈ prob.constraintSet, ∃ d : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      (∀ p, prob.upperCon p z.1 z.2 = 0 → fderiv ℝ (Function.uncurry (prob.upperCon p)) z d < 0) ∧
      (∀ q, prob.lowerCon q z.1 z.2 = 0 →
        fderiv ℝ (Function.uncurry (prob.lowerCon q)) z d < 0) := fun ⟨x, y⟩ hz ↦ by
    obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ : (0 ≤ x 0 ∧ x 0 ≤ 1) ∧ (0 ≤ y 0 ∧ y 0 ≤ 1) := hΦ_sub _ hz
    refine ⟨(![if x 0 = 0 then 1 else -1], ![if y 0 = 0 then 1 else -1]),
      fun p hp ↦ ?_, fun q hq ↦ ?_⟩
    · fin_cases p
      · dsimp only [prob, mk1D] at hp ⊢; rw [fderiv_1D_fst]; simp [show x 0 = 0 by linarith]
      · dsimp only [prob, mk1D] at hp ⊢; rw [fderiv_1D_fst]; simp [show x 0 ≠ 0 by linarith]
      · dsimp only [prob, mk1D] at hp ⊢; rw [fderiv_1D_snd]; simp [show y 0 = 0 by linarith]
      · dsimp only [prob, mk1D] at hp ⊢; rw [fderiv_1D_snd]; simp [show y 0 ≠ 0 by linarith]
    · fin_cases q
      · dsimp only [prob, mk1D] at hq ⊢; rw [fderiv_1D_snd]; simp [show y 0 = 0 by linarith]
      · dsimp [prob, mk1D] at hq; have hy_ne : y 0 ≠ 0 := fun h ↦ by nlinarith
        dsimp only [prob, mk1D]; rw [fderiv_1D_cubic_fst_sq]
        simp only [hy_ne, ↓reduceIte, Matrix.cons_val_zero]
        by_cases hx_eq : x 0 = 0 <;> simp [hx_eq] <;> nlinarith
  have hno_opt : ¬ ∃ z, prob.IsOptimisticOptimum z := by
    rintro ⟨⟨x₀, y₀⟩, hopt⟩; rcases (prob.isOptimisticOptimum_iff).mp hopt with ⟨hz₀I, hz₀_min⟩
    obtain ⟨⟨hx₀_nonneg, _⟩, ⟨_, hy₀_le1⟩⟩ : (0 ≤ x₀ 0 ∧ x₀ 0 ≤ 1) ∧ (0 ≤ y₀ 0 ∧ y₀ 0 ≤ 1) :=
      hΦ_sub _ ((prob.mem_inducibleRegion_iff).mp hz₀I).1
    have hx₀_ne0 : x₀ 0 ≠ 0 := fun hx0 ↦ by
      have hx0' : x₀ = ![0] := (eq_vec1_iff _ _).mpr hx0; subst hx0'
      have h2Ω0 : (![2] : Fin 1 → ℝ) ∈ prob.lowerFeasibleSet ![0] :=
        (prob.mem_lowerFeasibleSet_iff).mpr fun q ↦ by fin_cases q <;> norm_num [prob, mk1D]
      have hmin := ((prob.mem_reactionSet_iff).mp ((prob.mem_inducibleRegion_iff).mp hz₀I).2).2
        ![2] h2Ω0
      dsimp [prob, mk1D] at hmin; linarith
    have hx₀_pos : 0 < x₀ 0 := lt_of_le_of_ne hx₀_nonneg (Ne.symm hx₀_ne0)
    obtain ⟨y₁, hy₁I⟩ := hex_slice (min (1 / 2) (x₀ 0 / 2))
      (lt_min (by norm_num) (by linarith)) (min_le_left _ _)
    have hle := hz₀_min (![min (1 / 2) (x₀ 0 / 2)], y₁) hy₁I
    dsimp [prob, mk1D] at hle; linarith [min_le_right (1 / 2) (x₀ 0 / 2)]
  exact ⟨prob, hF, hf, hG, hg, ⟨(![0], ![0]), h00Φ⟩, hΦ_comp, ⟨(![1 / 2], y_half), hy_half⟩,
    hmfcq_lower, hmfcq_joint, hno_opt⟩

/-- Smooth coupled linear counterexample on `EuclideanBilevelProgram 1 1 3 2` with nonempty
compact `Φ`, `I = Φ`, and globally lower hemicontinuous `Ψ`, whose pessimistic feasible set `I^p`
is empty and which therefore admits no pessimistic bilevel optimum. -/
theorem erratum_theo2_empty_pessimisticSet_counterexample :
    ∃ prob : EuclideanBilevelProgram 1 1 3 2,
      ContDiff ℝ ⊤ (Function.uncurry prob.upperObj) ∧
      ContDiff ℝ ⊤ (Function.uncurry prob.lowerObj) ∧
      (∀ p, ContDiff ℝ ⊤ (Function.uncurry (prob.upperCon p))) ∧
      (∀ q, ContDiff ℝ ⊤ (Function.uncurry (prob.lowerCon q))) ∧
      prob.constraintSet.Nonempty ∧ IsCompact prob.constraintSet ∧
      prob.inducibleRegion = prob.constraintSet ∧ LowerHemicontinuous prob.reactionSet ∧
      prob.pessimisticSet = ∅ ∧ ¬ ∃ z, prob.IsPessimisticOptimum z := by
  let prob := mk1D (P := 3) (Q := 2) (fun u v ↦ u + v) (fun _ _ ↦ 0)
    (fun p u v ↦ match p with | 0 => -u | 1 => u - 1 | 2 => v - 1 / 2)
    (fun q _ v ↦ match q with | 0 => -v | 1 => v - 1)
  obtain ⟨hF, hf, hG, hg⟩ : SmoothData prob := mk1D_smooth
  have hΦ_iff : ∀ {z}, z ∈ prob.constraintSet ↔
      (0 ≤ z.1 0 ∧ z.1 0 ≤ 1) ∧ (0 ≤ z.2 0 ∧ z.2 0 ≤ 1 / 2) := fun {z} ↦ by
    rw [prob.mem_constraintSet_iff]
    refine ⟨fun ⟨hU, hL⟩ ↦ ?_, fun ⟨⟨hx0, hx1⟩, ⟨hy0, hy_half⟩⟩ ↦
      ⟨fun p ↦ by fin_cases p <;> dsimp [prob, mk1D] <;> linarith,
        fun q ↦ by fin_cases q <;> dsimp [prob, mk1D] <;> linarith⟩⟩
    have h0 := hU 0; have h1 := hU 1; have h2 := hU 2; have h3 := hL 0
    exact ⟨⟨by dsimp [prob, mk1D] at h0; linarith, by dsimp [prob, mk1D] at h1; linarith⟩,
      ⟨by dsimp [prob, mk1D] at h3; linarith, by dsimp [prob, mk1D] at h2; linarith⟩⟩
  obtain ⟨hΨ_eq, hΨ_lhc⟩ := unitConstLower_reactionSet prob rfl
    (by ext q _ _; fin_cases q <;> rfl)
  obtain ⟨_, hΦ_comp⟩ :=
    isCompact_constraintSet_1D prob (a := 0) (b := 1) (c := 0) (d := 1 / 2) hG hg fun _ hz ↦
      hΦ_iff.mp hz
  have hIp_empty : prob.pessimisticSet = ∅ := by
    ext ⟨x, y⟩; simp only [prob.mem_pessimisticSet_iff, prob.mem_pessimisticChoice_iff, hΦ_iff,
      hΨ_eq, mem_ofPred, mem_empty_iff_false, iff_false]
    rintro ⟨⟨_, _, hy_half⟩, _, hmax⟩
    have hle := hmax ![1] ⟨zero_le_one, le_rfl⟩; dsimp [prob, mk1D] at hle; linarith
  refine ⟨prob, hF, hf, hG, hg, ⟨(![0], ![0]), hΦ_iff.mpr (by norm_num)⟩, hΦ_comp, ?_, hΨ_lhc,
    hIp_empty, fun ⟨z, hz⟩ ↦ by
      have h := ((prob.isPessimisticOptimum_iff).mp hz).1; simp [hIp_empty] at h⟩
  ext z; rw [prob.mem_inducibleRegion_iff, hΨ_eq, hΦ_iff, mem_ofPred]
  exact ⟨fun h ↦ h.1, fun ⟨hx, hy0, hy_half⟩ ↦ ⟨⟨hx, hy0, hy_half⟩, hy0, by linarith⟩⟩

/-- Smooth coupled bilinear counterexample on `EuclideanBilevelProgram 1 1 3 2` with nonempty
compact `Φ`, globally lower hemicontinuous `Ψ`, and nonempty `I^p`, for which `Ψ(![0]) = ∅` at
`![0] ∈ pr₁(Φ)` and no pessimistic bilevel optimum exists. -/
theorem erratum_theo2_empty_reaction_counterexample :
    ∃ prob : EuclideanBilevelProgram 1 1 3 2,
      ContDiff ℝ ⊤ (Function.uncurry prob.upperObj) ∧
      ContDiff ℝ ⊤ (Function.uncurry prob.lowerObj) ∧
      (∀ p, ContDiff ℝ ⊤ (Function.uncurry (prob.upperCon p))) ∧
      (∀ q, ContDiff ℝ ⊤ (Function.uncurry (prob.lowerCon q))) ∧
      prob.constraintSet.Nonempty ∧ IsCompact prob.constraintSet ∧
      LowerHemicontinuous prob.reactionSet ∧ prob.pessimisticSet.Nonempty ∧
      prob.reactionSet ![0] = ∅ ∧ ¬ ∃ z, prob.IsPessimisticOptimum z := by
  let prob := mk1D (P := 3) (Q := 2) (fun u _ ↦ u) (fun _ v ↦ -v)
    (fun p u v ↦ match p with | 0 => -u | 1 => u - 1 | 2 => v - 1)
    (fun q u v ↦ match q with | 0 => -v | 1 => u * (v - 1))
  obtain ⟨hF, hf, hG, hg⟩ : SmoothData prob := mk1D_smooth
  have hΦ_iff : ∀ {z}, z ∈ prob.constraintSet ↔
      (0 ≤ z.1 0 ∧ z.1 0 ≤ 1) ∧ (0 ≤ z.2 0 ∧ z.2 0 ≤ 1) := fun {z} ↦ by
    rw [prob.mem_constraintSet_iff]
    refine ⟨fun ⟨hU, hL⟩ ↦ ?_, fun ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ ↦
      ⟨fun p ↦ by fin_cases p <;> dsimp [prob, mk1D] <;> linarith, fun q ↦ ?_⟩⟩
    · have h0 := hU 0; have h1 := hU 1; have h2 := hU 2; have h3 := hL 0
      exact ⟨⟨by dsimp [prob, mk1D] at h0; linarith, by dsimp [prob, mk1D] at h1; linarith⟩,
        ⟨by dsimp [prob, mk1D] at h3; linarith, by dsimp [prob, mk1D] at h2; linarith⟩⟩
    · fin_cases q <;> dsimp [prob, mk1D] <;> nlinarith
  obtain ⟨_, hΦ_comp⟩ := isCompact_constraintSet_1D prob (a := 0) (b := 1) (c := 0) (d := 1) hG hg
    fun _ hz ↦ hΦ_iff.mp hz
  have hΨ_pos : ∀ {x : Fin 1 → ℝ}, 0 < x 0 → prob.reactionSet x = {![1]} := fun {x} hx ↦ by
    ext y; rw [prob.mem_reactionSet_iff, prob.mem_lowerFeasibleSet_iff, mem_singleton_iff,
      eq_vec1_iff]
    refine ⟨fun ⟨hy, hmin⟩ ↦ ?_, fun hy1 ↦ ?_⟩
    · have hy_le1 : y 0 ≤ 1 := by have h1 := hy 1; dsimp [prob, mk1D] at h1; nlinarith
      have hle := hmin ![1] ((prob.mem_lowerFeasibleSet_iff).mpr fun q ↦ by
        fin_cases q <;> dsimp [prob, mk1D] <;> linarith)
      dsimp [prob, mk1D] at hle; linarith
    · refine ⟨fun q ↦ by fin_cases q <;> dsimp [prob, mk1D] <;> nlinarith, fun z hz ↦ ?_⟩
      have hz1 := ((prob.mem_lowerFeasibleSet_iff).mp hz) 1
      dsimp [prob, mk1D] at hz1 ⊢; nlinarith
  have hΨ_nonpos : ∀ {x : Fin 1 → ℝ}, x 0 ≤ 0 → prob.reactionSet x = ∅ := fun {x} hx ↦ by
    ext y; simp only [prob.mem_reactionSet_iff, mem_empty_iff_false, iff_false]
    rintro ⟨_, hmin⟩; let z : Fin 1 → ℝ := ![max (y 0) 1 + 1]
    have hzΩ : z ∈ prob.lowerFeasibleSet x := (prob.mem_lowerFeasibleSet_iff).mpr fun q ↦ by
      fin_cases q <;> dsimp [prob, mk1D, z] <;> nlinarith [le_max_right (y 0) 1]
    have hle := hmin z hzΩ; dsimp [prob, mk1D, z] at hle; linarith [le_max_left (y 0) 1]
  have hΨ_lhc : LowerHemicontinuous prob.reactionSet := by
    rw [lowerHemicontinuous_iff]; intro x₀; rw [lowerHemicontinuousAt_iff]; intro W _ hne
    by_cases hx₀ : x₀ 0 ≤ 0
    · rw [hΨ_nonpos hx₀, empty_inter] at hne; exact False.elim (not_nonempty_empty hne)
    · push Not at hx₀; rw [hΨ_pos hx₀] at hne; rcases hne with ⟨y, rfl, h1W⟩
      filter_upwards [(isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hx₀] with x' hx'
      rw [hΨ_pos hx']; exact ⟨![1], rfl, h1W⟩
  have hIp_iff : ∀ {z}, z ∈ prob.pessimisticSet ↔ (0 < z.1 0 ∧ z.1 0 ≤ 1) ∧ z.2 = ![1] :=
    fun {z} ↦ by
    rw [prob.mem_pessimisticSet_iff, prob.mem_pessimisticChoice_iff, hΦ_iff]
    refine ⟨fun ⟨⟨⟨_, hx1⟩, _⟩, hyΨ, _⟩ ↦ ?_, fun ⟨⟨hx_pos, hx1⟩, hy1⟩ ↦ ?_⟩
    · have hx_pos : 0 < z.1 0 := by
        by_contra hle; push Not at hle; rw [hΨ_nonpos hle] at hyΨ; exact hyΨ
      rw [hΨ_pos hx_pos, mem_singleton_iff] at hyΨ; exact ⟨⟨hx_pos, hx1⟩, hyΨ⟩
    · rw [hy1]
      exact ⟨⟨⟨hx_pos.le, hx1⟩, by norm_num⟩, by rw [hΨ_pos hx_pos]; rfl, fun _ _ ↦ le_rfl⟩
  have hno_opt : ¬ ∃ z, prob.IsPessimisticOptimum z := by
    rintro ⟨⟨x₀, y₀⟩, hopt⟩; rw [prob.isPessimisticOptimum_iff, hIp_iff] at hopt
    rcases hopt with ⟨⟨⟨hx₀_pos, hx₀_le1⟩, _⟩, hmin⟩
    have hle := hmin (![x₀ 0 / 2], ![1])
      (hIp_iff.mpr ⟨⟨by simp; linarith, by simp; linarith⟩, rfl⟩)
    dsimp [prob, mk1D] at hle; linarith
  exact ⟨prob, hF, hf, hG, hg, ⟨(![0], ![0]), hΦ_iff.mpr (by norm_num)⟩, hΦ_comp, hΨ_lhc,
    ⟨(![1], ![1]), hIp_iff.mpr ⟨⟨zero_lt_one, le_rfl⟩, rfl⟩⟩, hΨ_nonpos (by norm_num), hno_opt⟩

end

end Papers.arxiv_2511_03448
