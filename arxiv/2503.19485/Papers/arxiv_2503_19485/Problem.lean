/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2503_19485.CBF

import Mathlib.Tactic
import Mathlib.Topology.Order.Compact

/-!
# The robust predictive control barrier function

Sections 2 and 4 of `arXiv:2503.19485v1`: the data of the robust predictive control problem, and its
optimal value `h` in (7).

The problem is reduced to the minimisation of a continuous function `cost` over the error
`x - z₀ ∈ ℰ` and the nominal input sequence.  The constraints `z_i ∈ 𝒳̄_i(ξ_i) ⊖ ℰ` are expressed by
the worst case `worst z = max_{e ∈ ℰ} c_x(z + e)`.

## Main declarations

* `RobustProblem`: the data of the problem, with Assumptions 1 to 4.
* `RobustProblem.h`: the optimal value (7), `RobustProblem.isLeast_h`: the minimum exists.
* `RobustProblem.continuous_h`: part 1 of the proof of Theorem 1.
* `RobustProblem.isCompact_D`: the domain `𝒟 = {x | h(x) ≤ α_f γ_f}` is compact.
* `RobustProblem.S_subset_constraints`: `𝒮 ⊆ 𝒳`.
-/

@[expose] public section

open Set Filter Topology

namespace Papers.arxiv_2503_19485

/-- The Pontryagin difference `𝒜 ⊖ ℬ = {a | a + b ∈ 𝒜 for all b ∈ ℬ}`. -/
def pontryaginDiff {Y : Type*} [Add Y] (A B : Set Y) : Set Y := {a | ∀ b ∈ B, a + b ∈ A}

/-- The data of the robust predictive control problems (7), (8) and (11), with Assumptions 1 to 4.
-/
structure RobustProblem (X U W ι : Type*) [NormedAddCommGroup X] [NormedAddCommGroup U]
    [NormedAddCommGroup W] where
  /-- The dynamics `f` in (1). -/
  f : X → U → W → X
  /-- `f` is continuous (Assumption 1). -/
  continuous_f : Continuous fun p : X × U × W ↦ f p.1 p.2.1 p.2.2
  /-- The set `𝒲` of disturbances. -/
  Ws : Set W
  /-- `𝒲` is compact (Assumption 1). -/
  isCompact_Ws : IsCompact Ws
  /-- `𝒲` contains the origin in its interior (Assumption 1). -/
  zero_mem_interior_Ws : 0 ∈ interior Ws
  /-- The input constraints `𝒰`. -/
  Us : Set U
  /-- `𝒰` is compact (Assumption 1). -/
  isCompact_Us : IsCompact Us
  /-- The constraint function `c_x`. -/
  c : X → ι → ℝ
  /-- `c_x` is continuous (Assumption 1). -/
  continuous_c : Continuous c
  /-- `𝒳(ξ)` is compact for `ξ ≥ 0` (Assumption 1). -/
  isCompact_soft : ∀ ξ : ι → ℝ, 0 ≤ ξ → IsCompact {x | c x ≤ ξ}
  /-- The horizon `N`. -/
  N : ℕ
  /-- `N ≥ 1`. -/
  N_pos : 0 < N
  /-- The constraint tightenings `Δ_i`.  Only `Δ_0, …, Δ_{N-1}` are used. -/
  Δ : ℕ → ℝ
  /-- `Δ_0 = 0`. -/
  Δ_zero : Δ 0 = 0
  /-- `Δ_{i+1} > Δ_i`. -/
  Δ_strictMono : StrictMono Δ
  /-- The robust positive invariant set `ℰ`. -/
  E : Set X
  /-- `ℰ` is compact (Assumption 3). -/
  isCompact_E : IsCompact E
  /-- `ℰ` is non-empty.  Otherwise (7) has no feasible point. -/
  nonempty_E : E.Nonempty
  /-- The error feedback `κ`. -/
  κ : X → U
  /-- `κ` is continuous (Assumption 3). -/
  continuous_κ : Continuous κ
  /-- The invariance of `ℰ` (Assumption 3).  It is only needed for nominal inputs which satisfy the
  tightened constraints. -/
  rpi : ∀ x z, x - z ∈ E → ∀ v ∈ pontryaginDiff Us (κ '' E), ∀ w ∈ Ws,
    f x (v + κ (x - z)) w - f z v 0 ∈ E
  /-- The terminal CBF `h_f`. -/
  hf : X → ℝ
  /-- `h_f` is continuous. -/
  continuous_hf : Continuous hf
  /-- The level `γ_f` of the terminal domain `𝒟_f = {z | h_f(z) ≤ γ_f}`. -/
  γf : ℝ
  /-- `γ_f > 0`. -/
  γf_pos : 0 < γf
  /-- `h_f` is a nominal CBF on `𝒟_f` for the tightened inputs `𝒰 ⊖ κ(ℰ)` (Assumptions 2 and 4). -/
  isCBF_hf : IsCBF (fun z v ↦ f z v 0) (pontryaginDiff Us (κ '' E)) hf {z | hf z ≤ γf}
  /-- `𝒮_f ⊆ 𝒳̄_{N-1}(0) ⊖ ℰ` (Assumption 4). -/
  terminal_subset : ∀ z, hf z ≤ 0 → ∀ e ∈ E, ∀ j, c (z + e) j ≤ -Δ (N - 1)

namespace RobustProblem
variable {X U W ι : Type*} [NormedAddCommGroup X] [NormedAddCommGroup U] [NormedAddCommGroup W]
  (P : RobustProblem X U W ι)

/-- The nominal dynamics `f(z, v, 0)` of eq. (2). -/
def nom (z : X) (v : U) : X := P.f z v 0

/-- The tightened input constraints `𝒰 ⊖ κ(ℰ)`. -/
def Vs : Set U := pontryaginDiff P.Us (P.κ '' P.E)

/-- The tightened soft constraints `𝒳̄_i(ξ) = {z | c_x(z) ≤ ξ - Δ_i 𝟏}`. -/
def softSet (i : ℕ) (ξ : ι → ℝ) : Set X := {z | ∀ j, P.c z j ≤ ξ j - P.Δ i}

/-- The constraints (7b) to (7f) of the robust problem. -/
def IsFeasible (x : X) (zs : ℕ → X) (vs : ℕ → U) (ξ : ℕ → ι → ℝ) (ξN : ℝ) : Prop :=
  x - zs 0 ∈ P.E ∧ (∀ i < P.N, zs (i + 1) = P.nom (zs i) (vs i)) ∧ (∀ i < P.N, vs i ∈ P.Vs) ∧
    (∀ i < P.N, zs i ∈ pontryaginDiff (P.softSet i (ξ i)) P.E ∧ ∀ j, 0 ≤ ξ i j) ∧
    P.hf (zs P.N) ≤ ξN ∧ 0 ≤ ξN

section Definitions
variable [Fintype ι]

/-- The value `h̃(ξ) = α_f ξ_N + ∑_{i < N} ‖ξ_i‖` of a sequence of slack variables. -/
noncomputable def slackCost (αf : ℝ) (ξ : ℕ → ι → ℝ) (ξN : ℝ) : ℝ :=
  αf * ξN + ∑ i ∈ Finset.range P.N, ‖(WithLp.toLp 2 (ξ i) : EuclideanSpace ℝ ι)‖

/-- The objective values of the problem (7). -/
def values (αf : ℝ) (x : X) : Set ℝ :=
  {a | ∃ zs vs ξ ξN, P.IsFeasible x zs vs ξ ξN ∧ a = P.slackCost αf ξ ξN}

/-- **The robust PCBF** `h`, the optimal value of the problem (7).  The minimum exists, see
`isLeast_h`. -/
noncomputable def h (αf : ℝ) (x : X) : ℝ := sInf (P.values αf x)

/-- The domain `𝒟 = {x | h(x) ≤ α_f γ_f}`. -/
def D (αf : ℝ) : Set X := {x | P.h αf x ≤ αf * P.γf}

/-- The safe set `𝒮 = {x | h(x) ≤ 0}`. -/
def S (αf : ℝ) : Set X := {x | P.h αf x ≤ 0}

end Definitions

/-! ### The tightened constraints -/

lemma zero_mem_Ws : 0 ∈ P.Ws := interior_subset P.zero_mem_interior_Ws

lemma continuous_nom : Continuous fun p : X × U ↦ P.nom p.1 p.2 :=
  P.continuous_f.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))

/-- The tightened input constraints are compact. -/
lemma isCompact_Vs : IsCompact P.Vs := by
  obtain ⟨e, he⟩ := P.nonempty_E
  have hclosed : IsClosed P.Vs := by
    have : P.Vs = ⋂ u ∈ P.κ '' P.E, (fun v ↦ v + u) ⁻¹' P.Us := by
      ext; simp [Vs, pontryaginDiff]
    rw [this]
    exact isClosed_biInter fun u _ ↦
      P.isCompact_Us.isClosed.preimage (continuous_id.add continuous_const)
  have hcomp := P.isCompact_Us.image (continuous_id.sub (continuous_const (y := P.κ e)))
  refine hcomp.of_isClosed_subset hclosed fun v hv ↦
    ⟨v + P.κ e, hv _ ⟨e, he, rfl⟩, add_sub_cancel_right _ _⟩

/-- The input which is applied to the system satisfies the input constraints. -/
lemma applied_input_mem {v : U} (hv : v ∈ P.Vs) {e : X} (he : e ∈ P.E) : v + P.κ e ∈ P.Us :=
  hv _ ⟨e, he, rfl⟩

/-- The worst case `max_{e ∈ ℰ} c_x(z + e)` of the constraint function. -/
noncomputable def worst (z : X) (j : ι) : ℝ := sSup ((fun e ↦ P.c (z + e) j) '' P.E)

lemma continuous_pair (j : ι) : Continuous fun p : X × X ↦ P.c (p.1 + p.2) j :=
  (continuous_apply j).comp (P.continuous_c.comp (continuous_fst.add continuous_snd))

lemma worst_le_iff (z : X) (j : ι) (a : ℝ) : P.worst z j ≤ a ↔ ∀ e ∈ P.E, P.c (z + e) j ≤ a := by
  have hbdd : BddAbove ((fun e ↦ P.c (z + e) j) '' P.E) := P.isCompact_E.bddAbove_image
    ((P.continuous_pair j).comp (continuous_const.prodMk continuous_id)).continuousOn
  rw [worst, csSup_le_iff hbdd (P.nonempty_E.image _), forall_mem_image]

lemma continuous_worst (j : ι) : Continuous fun z ↦ P.worst z j :=
  P.isCompact_E.continuous_sSup (f := fun z e ↦ P.c (z + e) j) (P.continuous_pair j)

lemma mem_pontryaginDiff_iff (z : X) (i : ℕ) (ξ : ι → ℝ) :
    z ∈ pontryaginDiff (P.softSet i ξ) P.E ↔ ∀ j, P.worst z j ≤ ξ j - P.Δ i := by
  simp only [worst_le_iff]
  exact ⟨fun h j e he ↦ h e he j, fun h e he j ↦ h j e he⟩

/-! ### Nominal trajectories -/

/-- The nominal trajectory from `z` under the inputs `𝐯`. -/
def traj (z : X) (vs : ℕ → U) : ℕ → X
  | 0 => z
  | i + 1 => P.nom (traj z vs i) (vs i)

lemma continuous_traj (i : ℕ) : Continuous fun p : X × (ℕ → U) ↦ P.traj p.1 p.2 i := by
  induction i with
  | zero => exact continuous_fst
  | succ i ih => exact P.continuous_nom.comp (ih.prodMk ((continuous_apply i).comp continuous_snd))

lemma eq_traj {zs : ℕ → X} {vs us : ℕ → U} {n : ℕ} (hvs : ∀ i < n, vs i = us i)
    (h : ∀ i < n, zs (i + 1) = P.nom (zs i) (vs i)) : ∀ i ≤ n, zs i = P.traj (zs 0) us i := by
  intro i
  induction i with
  | zero => exact fun _ ↦ rfl
  | succ i ih => exact fun hi ↦ by rw [h i (by lia), ih (by lia), hvs i (by lia), traj]

/-- `h_f` is a nominal CBF. -/
lemma isCBF_hf' : IsCBF P.nom P.Vs P.hf {z | P.hf z ≤ P.γf} := P.isCBF_hf

lemma mem_safeSet_hf {z : X} : z ∈ safeSet P.hf {z | P.hf z ≤ P.γf} ↔ P.hf z ≤ 0 :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans P.γf_pos.le, h⟩⟩

lemma exists_hf_nonpos : ∃ z, P.hf z ≤ 0 := by
  obtain ⟨_, H⟩ := P.isCBF_hf'
  obtain ⟨z, hz⟩ := H.nonempty_safeSet
  exact ⟨z, hz.2⟩

lemma Vs_nonempty : P.Vs.Nonempty := by
  obtain ⟨_, H⟩ := P.isCBF_hf'
  obtain ⟨z, hz⟩ := H.nonempty_safeSet
  obtain ⟨v, hv, -⟩ := H.exists_safeInput P.continuous_nom P.isCompact_Vs hz.1
  exact ⟨v, hv.1⟩

/-- The admissible nominal input sequences. -/
def inputSeqs : Set (ℕ → U) := univ.pi fun _ ↦ P.Vs

lemma isCompact_inputSeqs : IsCompact P.inputSeqs := isCompact_univ_pi fun _ ↦ P.isCompact_Vs

/-- An input sequence which is admissible for `i < N` agrees there with an element of
`inputSeqs`. -/
lemma exists_mem_inputSeqs {vs : ℕ → U} (hvs : ∀ i < P.N, vs i ∈ P.Vs) :
    ∃ us ∈ P.inputSeqs, ∀ i < P.N, vs i = us i := by
  obtain ⟨v, hv⟩ := P.Vs_nonempty
  refine ⟨fun i ↦ if i < P.N then vs i else v, fun i _ ↦ ?_, fun i hi ↦ (ite_eq_left hi).symm⟩
  change (if i < P.N then vs i else v) ∈ _
  split_ifs with h
  · exact hvs i h
  · exact hv

/-- The compact set of all errors `e = x - z₀` and nominal input sequences. -/
def decisions : Set (X × (ℕ → U)) := P.E ×ˢ P.inputSeqs

lemma isCompact_decisions : IsCompact P.decisions := P.isCompact_E.prod P.isCompact_inputSeqs

lemma decisions_nonempty : P.decisions.Nonempty := by
  obtain ⟨v, hv⟩ := P.Vs_nonempty
  obtain ⟨e, he⟩ := P.nonempty_E
  exact ⟨(e, fun _ ↦ v), he, fun _ _ ↦ hv⟩

/-! ### The optimal slack variables -/

section Cost
variable [Fintype ι]

/-- The Euclidean norm is monotone on non-negative vectors. -/
lemma norm_toLp_le {a b : ι → ℝ} (ha : ∀ j, 0 ≤ a j) (hab : ∀ j, a j ≤ b j) :
    ‖(WithLp.toLp 2 a : EuclideanSpace ℝ ι)‖ ≤ ‖(WithLp.toLp 2 b : EuclideanSpace ℝ ι)‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ ?_)
  simp only [Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_abs_of_nonneg (ha j) (hab j)) 2

/-- The norm `‖max {0, worst z + t 𝟏}‖` of the smallest slack for the constraint tightened by `t`.
-/
noncomputable def penalty (z : X) (t : ℝ) : ℝ :=
  ‖(WithLp.toLp 2 (fun j ↦ max 0 (P.worst z j + t)) : EuclideanSpace ℝ ι)‖

lemma penalty_nonneg (z : X) (t : ℝ) : 0 ≤ P.penalty z t := norm_nonneg _

lemma penalty_mono (z : X) {s t : ℝ} (hst : s ≤ t) : P.penalty z s ≤ P.penalty z t :=
  norm_toLp_le (fun _ ↦ le_max_left _ _) fun _ ↦ max_le_max le_rfl (by linarith)

lemma le_penalty (z : X) (t : ℝ) (j : ι) : P.worst z j + t ≤ P.penalty z t := by
  have h := PiLp.norm_apply_le
    (WithLp.toLp 2 (fun j ↦ max 0 (P.worst z j + t)) : EuclideanSpace ℝ ι) j
  exact (le_max_right _ _).trans ((le_abs_self _).trans h)

lemma penalty_eq_zero {z : X} {t : ℝ} (h : ∀ j, P.worst z j + t ≤ 0) : P.penalty z t = 0 := by
  have : (fun j ↦ max 0 (P.worst z j + t)) = 0 := funext fun j ↦ max_eq_left (h j)
  rw [penalty, this, WithLp.toLp_zero, norm_zero]

lemma continuous_penalty (t : ℝ) : Continuous fun z ↦ P.penalty z t := by
  refine continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦ ?_))
  exact continuous_const.max ((P.continuous_worst j).add continuous_const)

/-- The objective of (7) with the smallest slack variables. -/
noncomputable def cost (αf : ℝ) (z : X) (vs : ℕ → U) : ℝ :=
  αf * max 0 (P.hf (P.traj z vs P.N)) +
    ∑ i ∈ Finset.range P.N, P.penalty (P.traj z vs i) (P.Δ i)

lemma continuous_cost (αf : ℝ) : Continuous fun p : X × (ℕ → U) ↦ P.cost αf p.1 p.2 :=
  (continuous_const.mul (continuous_const.max (P.continuous_hf.comp (P.continuous_traj _)))).add
    (continuous_finsetSum _ fun i _ ↦ (P.continuous_penalty _).comp (P.continuous_traj i))

omit [Fintype ι] in
/-- The smallest slack variables are feasible. -/
lemma isFeasible_traj {x e : X} {vs : ℕ → U} (he : e ∈ P.E) (hvs : vs ∈ P.inputSeqs) :
    P.IsFeasible x (P.traj (x - e) vs) vs
      (fun i j ↦ max 0 (P.worst (P.traj (x - e) vs i) j + P.Δ i))
      (max 0 (P.hf (P.traj (x - e) vs P.N))) := by
  refine ⟨?_, fun _ _ ↦ rfl, fun i _ ↦ hvs i (mem_univ i), fun i _ ↦
    ⟨(P.mem_pontryaginDiff_iff _ _ _).mpr fun j ↦ ?_, fun j ↦ le_max_left _ _⟩,
    le_max_right _ _, le_max_left _ _⟩
  · rw [traj, sub_sub_cancel]
    exact he
  · linarith [le_max_right 0 (P.worst (P.traj (x - e) vs i) j + P.Δ i)]

/-- The smallest slack variables are optimal for the given decisions. -/
lemma cost_le_slackCost {αf : ℝ} (hα : 0 ≤ αf) {x : X} {zs : ℕ → X} {vs : ℕ → U} {ξ : ℕ → ι → ℝ}
    {ξN : ℝ} (hfeas : P.IsFeasible x zs vs ξ ξN) {us : ℕ → U} (heq : ∀ i < P.N, vs i = us i) :
    P.cost αf (zs 0) us ≤ P.slackCost αf ξ ξN := by
  obtain ⟨-, hdyn, -, hξ, hN, hN0⟩ := hfeas
  have hzs := P.eq_traj heq hdyn
  refine add_le_add (mul_le_mul_of_nonneg_left (max_le hN0 ?_) hα)
    (Finset.sum_le_sum fun i hi ↦ ?_)
  · rw [← hzs _ le_rfl]
    exact hN
  · have hi' := Finset.mem_range.mp hi
    rw [← hzs i hi'.le]
    refine norm_toLp_le (fun _ ↦ le_max_left _ _) fun j ↦ max_le ((hξ i hi').2 j) ?_
    linarith [(P.mem_pontryaginDiff_iff _ _ _).mp (hξ i hi').1 j]

/-- Optimal decisions exist. -/
lemma exists_optimal {αf : ℝ} (hα : 0 ≤ αf) (x : X) : ∃ p ∈ P.decisions,
    IsLeast (P.values αf x) (P.cost αf (x - p.1) p.2) ∧
      ∀ q ∈ P.decisions, P.cost αf (x - p.1) p.2 ≤ P.cost αf (x - q.1) q.2 := by
  obtain ⟨p, hp, hmin⟩ := P.isCompact_decisions.exists_isMinOn P.decisions_nonempty
    ((P.continuous_cost αf).comp ((continuous_const.sub continuous_fst).prodMk continuous_snd) :
      Continuous fun p : X × (ℕ → U) ↦ P.cost αf (x - p.1) p.2).continuousOn
  refine ⟨p, hp, ⟨⟨_, _, _, _, P.isFeasible_traj hp.1 hp.2, rfl⟩, ?_⟩, fun q hq ↦ hmin hq⟩
  rintro _ ⟨zs, vs, ξ, ξN, hfeas, rfl⟩
  obtain ⟨us, hus, heq⟩ := P.exists_mem_inputSeqs hfeas.2.2.1
  have h1 := P.cost_le_slackCost hα hfeas heq
  have h2 : P.cost αf (x - p.1) p.2 ≤ P.cost αf (x - (x - zs 0)) us :=
    hmin (show (x - zs 0, us) ∈ P.decisions from ⟨hfeas.1, hus⟩)
  rw [sub_sub_cancel] at h2
  exact h2.trans h1

/-- The minimum (7) exists for every state.  In particular (7) is always feasible. -/
theorem isLeast_h {αf : ℝ} (hα : 0 ≤ αf) (x : X) : IsLeast (P.values αf x) (P.h αf x) := by
  obtain ⟨p, -, hp, -⟩ := P.exists_optimal hα x
  rw [h, hp.csInf_eq]
  exact hp

lemma h_le_slackCost {αf : ℝ} (hα : 0 ≤ αf) {x : X} {zs : ℕ → X} {vs : ℕ → U} {ξ : ℕ → ι → ℝ}
    {ξN : ℝ} (hfeas : P.IsFeasible x zs vs ξ ξN) : P.h αf x ≤ P.slackCost αf ξ ξN :=
  (P.isLeast_h hα x).2 ⟨zs, vs, ξ, ξN, hfeas, rfl⟩

lemma h_le_cost {αf : ℝ} (hα : 0 ≤ αf) {x e : X} {vs : ℕ → U} (he : e ∈ P.E)
    (hvs : vs ∈ P.inputSeqs) : P.h αf x ≤ P.cost αf (x - e) vs :=
  P.h_le_slackCost hα (P.isFeasible_traj he hvs)

lemma exists_h_eq_cost {αf : ℝ} (hα : 0 ≤ αf) (x : X) :
    ∃ e ∈ P.E, ∃ vs ∈ P.inputSeqs, P.h αf x = P.cost αf (x - e) vs := by
  obtain ⟨p, hp, hp', -⟩ := P.exists_optimal hα x
  exact ⟨p.1, hp.1, p.2, hp.2, hp'.csInf_eq⟩

lemma slackCost_nonneg {αf : ℝ} (hα : 0 ≤ αf) {ξ : ℕ → ι → ℝ} {ξN : ℝ} (hN : 0 ≤ ξN) :
    0 ≤ P.slackCost αf ξ ξN :=
  add_nonneg (mul_nonneg hα hN) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

lemma h_nonneg {αf : ℝ} (hα : 0 ≤ αf) (x : X) : 0 ≤ P.h αf x := by
  obtain ⟨_, _, _, _, hfeas, heq⟩ := (P.isLeast_h hα x).1
  rw [heq]
  exact P.slackCost_nonneg hα hfeas.2.2.2.2.2

/-- **Part 1 of the proof of Theorem 1**: `h` is continuous, on the whole state space. -/
theorem continuous_h {αf : ℝ} (hα : 0 ≤ αf) : Continuous (P.h αf) := by
  refine (P.isCompact_decisions.continuous_sInf
    (f := fun x (p : X × (ℕ → U)) ↦ P.cost αf (x - p.1) p.2)
    ((P.continuous_cost αf).comp ((continuous_fst.sub (continuous_fst.comp continuous_snd)).prodMk
      (continuous_snd.comp continuous_snd)))).congr fun x ↦ ?_
  obtain ⟨p, hp, hleast, hmin⟩ := P.exists_optimal hα x
  rw [h, hleast.csInf_eq]
  refine IsLeast.csInf_eq ⟨⟨p, hp, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact hmin q hq

/-- `𝒮 ⊆ 𝒟`. -/
lemma S_subset_D {αf : ℝ} (hα : 0 ≤ αf) : P.S αf ⊆ P.D αf := fun x hx ↦
  (show P.h αf x ≤ 0 from hx).trans (mul_nonneg hα P.γf_pos.le)

/-- `𝒮` is the safe set of `h` on `𝒟`. -/
lemma safeSet_h {αf : ℝ} (hα : 0 ≤ αf) : safeSet (P.h αf) (P.D αf) = P.S αf :=
  Set.ext fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨P.S_subset_D hα h, h⟩⟩

/-- The constraint violation in the current state is at most `h(x)`. -/
lemma constraint_le_h {αf : ℝ} (hα : 0 ≤ αf) (x : X) (j : ι) : P.c x j ≤ P.h αf x := by
  obtain ⟨e, he, vs, -, heq⟩ := P.exists_h_eq_cost hα x
  have h1 := Finset.single_le_sum (f := fun i ↦ P.penalty (P.traj (x - e) vs i) (P.Δ i))
    (fun _ _ ↦ P.penalty_nonneg _ _) (Finset.mem_range.mpr P.N_pos)
  have h2 := P.le_penalty (P.traj (x - e) vs 0) (P.Δ 0) j
  have h3 := (P.worst_le_iff (x - e) j _).mp le_rfl e he
  rw [sub_add_cancel] at h3
  have h4 : P.worst (P.traj (x - e) vs 0) j = P.worst (x - e) j := rfl
  rw [P.Δ_zero, add_zero, h4] at h2
  rw [P.Δ_zero] at h1
  rw [heq, cost]
  linarith [mul_nonneg hα (le_max_left 0 (P.hf (P.traj (x - e) vs P.N)))]

/-- The safe set satisfies the constraints: `𝒮 ⊆ 𝒳`. -/
theorem S_subset_constraints {αf : ℝ} (hα : 0 ≤ αf) : P.S αf ⊆ {x | ∀ j, P.c x j ≤ 0} :=
  fun x hx j ↦ (P.constraint_le_h hα x j).trans hx

/-- `𝒟` is compact. -/
theorem isCompact_D {αf : ℝ} (hα : 0 ≤ αf) : IsCompact (P.D αf) :=
  (P.isCompact_soft (fun _ ↦ αf * P.γf) fun _ ↦ mul_nonneg hα P.γf_pos.le).of_isClosed_subset
    (isClosed_le (P.continuous_h hα) continuous_const) fun x hx j ↦
      (P.constraint_le_h hα x j).trans hx

/-- `𝒮` is compact. -/
theorem isCompact_S {αf : ℝ} (hα : 0 ≤ αf) : IsCompact (P.S αf) :=
  (P.isCompact_D hα).of_isClosed_subset (isClosed_le (P.continuous_h hα) continuous_const)
    (P.S_subset_D hα)

end Cost
end RobustProblem

end Papers.arxiv_2503_19485
