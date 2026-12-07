module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Pengcheng Wu, Yaohua Hu, Shaohua
   Pan, Xiaoqi Yang, "A Globalized Semismooth Newton Method for Prox-regular Optimization
   Problems", arXiv:2509.05765, https://arxiv.org/abs/2509.05765v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05765.FusedSeparableProx
import PaperLib.Data.EReal.Lattice

/-!
# Dynamic Programming and Pruning Algorithm for Fused Zero-Norm Proximal Mappings

This module formalizes Subsection A.1 of Yuqia Wu, Pengcheng Wu,
Yaohua Hu, Shaohua Pan, and Xiaoqi Yang, *A Globalized Semismooth Newton Method for Prox-regular
Optimization Problems* (`arXiv:2509.05765v1`), establishing exact dynamic-programming
characterizations, active changepoint region recurrences, backtracking pruning traces, and
single-valuedness criteria for proximal mappings of `g(x) = λ₀ ‖B x‖₀ + λ ‖x‖₀ + δ_{[l, u]}(x)`.

## Main declarations

- `fusedPrefixObj`, `fusedOptVal`, `changepointObj`, `changepointProfile`, `stayRegion`,
  `activeRegion`: prefix objective `h_s`, optimal value `H(s)`, candidate changepoint objective
  `P_s(i, α)`, profile `P_s*(α)`, and active index sets `𝒱_s^{s-1}` and `ℛ_s^i`.
- `fusedOptVal_eq_iInf_changepointObj`, `changepointObj_isMin_iff_concat_isMin`: dynamic
  programming recurrence and global minimizer correspondence.
- `changepointProfile_one`, `changepointProfile_succ`,
  `mem_activeRegion_imp_changepointProfile_eq`, `changepointProfile_eq_iff_mem_activeRegion`,
  `counterexample_prop_Ps_outside_box`: recursive Bellman profile formula and active-region
  characterization, together with the concrete out-of-box counterexample.
- `IsPruningTrace`, `exists_pruningTrace`, `IsPruningTrace.mem_highOrderProxOp`,
  `IsPruningTrace.singleton_highOrderProxOp_iff`: backtracking changepoint algorithm and
  single-valuedness equivalence for `𝒫₁ g(z)`.

## Source correspondence

- Fused zero-norm proximal subproblem `Eq. (34)`, `Eq. (35)`, `Eq. (36)`
  (`Final_version.tex:1146-1162`).
- Lemma A.1 (`Final_version.tex:1164-1194`).
- Proposition A.1 (`Final_version.tex:1203-1249`).
- Proposition A.2 and Algorithm 2 (`Final_version.tex:1252-1288`).

## Source clarifications

- In `Eq. (36)` (`Final_version.tex:1161`), the summand is written `\omega_j(y_j)` instead of
  `\omega_j(\alpha)` (used consistently as `\omega_j(\alpha)` in
  `Final_version.tex:1178,1190,1228`).
- In Proposition A.1(ii) (`Final_version.tex:1213,1243`), the forward
  implication `P_s*(α) = P_s(i, α) → α ∈ ℛ_s^i` subtracts `(1/2)(α - z_s)^2 + ω_s(α)` on both
  sides, which requires `α ∈ [l_s, u_s]` (`ω_s(α) ≠ ⊤`); outside `[l_s, u_s]` both sides equal `⊤`
  while `α ∉ ℛ_s^i` (`counterexample_prop_Ps_outside_box`). The backward implication holds for all
  `α ∈ ℝ`, and every minimizer `α_s*` of `P_s*` automatically lies in `[l_s, u_s]`, so Algorithm 2
  and Proposition A.2 remain unaffected.
-/

public section

namespace Papers.arxiv_2509_05765

open Filter Set VariationalAnalysis
open scoped Topology ENNReal NNReal RealInnerProductSpace

/-! ### Subsection A.1: Fused Zero-Norms Regularization with Box Constraints -/

section FusedZeroBoxDP

/-- Prefix objective `h_s(y; z_{1:s})` for fused zero-norm plus box regularization. -/
noncomputable def fusedPrefixObj {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s ≤ n) (y : EuclideanSpace ℝ (Fin s)) : EReal :=
  (((1 / 2 : ℝ) * ‖y - prefixVec s hs z‖ ^ 2 + lam₀ * (fusedJumpCount y : ℝ) : ℝ) : EReal) +
    ∑ j : Fin s, coordZeroBox lam (l ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩)
      (u ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) (y j)

theorem fusedPrefixObj_def {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s ≤ n) :
    fusedPrefixObj lam₀ lam l u z s hs = fun y ↦
      (((1 / 2 : ℝ) * ‖y - prefixVec s hs z‖ ^ 2 + lam₀ * (fusedJumpCount y : ℝ) : ℝ) : EReal) +
        ∑ j : Fin s, coordZeroBox lam (l ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩)
          (u ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) (y j) := by rfl

@[simp, grind =]
theorem fusedPrefixObj_apply {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s ≤ n) (y : EuclideanSpace ℝ (Fin s)) :
    fusedPrefixObj lam₀ lam l u z s hs y =
      (((1 / 2 : ℝ) * ‖y - prefixVec s hs z‖ ^ 2 + lam₀ * (fusedJumpCount y : ℝ) : ℝ) : EReal) +
        ∑ j : Fin s, coordZeroBox lam (l ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩)
          (u ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) (y j) := by rfl

private theorem fusedPrefixObj_eq_sep {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s ≤ n) :
    fusedPrefixObj lam₀ lam l u z s hs =
      sepPrefixObj lam₀ (fun i ↦ coordZeroBox lam (l i) (u i)) z s hs := by
  funext y; rw [fusedPrefixObj_apply, sepPrefixObj_apply]

/-- Full-dimension identity `h_n(x; z) = highOrderProxObj (fusedZeroBoxReg lam₀ lam l u) 2 1 z x`.
-/
theorem fusedPrefixObj_eq_highOrderProxObj {n : ℕ} (lam₀ lam : ℝ)
    (l u z x : EuclideanSpace ℝ (Fin n)) :
    fusedPrefixObj lam₀ lam l u z n le_rfl x =
      highOrderProxObj (fusedZeroBoxReg lam₀ lam l u) 2 1 z x := by
  have hreg : fusedZeroBoxReg lam₀ lam l u =
      fusedSeparableReg lam₀ (fun i ↦ coordZeroBox lam (l i) (u i)) := by
    ext w
    rw [fusedZeroBoxReg_apply, fusedSeparableReg_apply, separableReg_apply, EReal.coe_add,
      add_assoc, zeroNorm_add_box_eq_sum_coordZeroBox]
  rw [fusedPrefixObj_eq_sep, hreg, sepPrefixObj_eq_highOrderProxObj]

/-- Optimal prefix value `H(s)` with `H(0) = -λ₀` and `H(s) = inf_y h_s(y; z_{1:s})` for `s ≥ 1`. -/
noncomputable def fusedOptVal {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s ≤ n) : EReal :=
  if s = 0 then ((-lam₀ : ℝ) : EReal)
  else ⨅ y : EuclideanSpace ℝ (Fin s), fusedPrefixObj lam₀ lam l u z s hs y

theorem fusedOptVal_def {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s ≤ n) :
    fusedOptVal lam₀ lam l u z s hs =
      if s = 0 then ((-lam₀ : ℝ) : EReal)
      else ⨅ y : EuclideanSpace ℝ (Fin s), fusedPrefixObj lam₀ lam l u z s hs y := by rfl

@[simp]
theorem fusedOptVal_zero {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n)) :
    fusedOptVal lam₀ lam l u z 0 (Nat.zero_le n) = ((-lam₀ : ℝ) : EReal) := by
  rw [fusedOptVal_def]; simp

theorem fusedOptVal_of_pos {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) :
    fusedOptVal lam₀ lam l u z s hs =
      ⨅ y : EuclideanSpace ℝ (Fin s), fusedPrefixObj lam₀ lam l u z s hs y := by
  have hne : s ≠ 0 := by omega
  simp [fusedOptVal_def, hne]

private theorem fusedOptVal_eq_sep {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s ≤ n) :
    fusedOptVal lam₀ lam l u z s hs =
      sepOptVal lam₀ (fun i ↦ coordZeroBox lam (l i) (u i)) z s hs := by
  rw [fusedOptVal_def, sepOptVal_def, fusedPrefixObj_eq_sep]

/-- Candidate changepoint objective `P_s(i, α)` on `Fin s × ℝ`. -/
noncomputable def changepointObj {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s ≤ n) (i : Fin s) (α : ℝ) : EReal :=
  fusedOptVal lam₀ lam l u z i.1 (Nat.le_trans i.isLt.le hs) +
    (((1 / 2 : ℝ) * ∑ j ∈ Finset.Ici i,
        (α - z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) ^ 2 : ℝ) : EReal) +
    (∑ j ∈ Finset.Ici i, coordZeroBox lam (l ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩)
      (u ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) α) + (lam₀ : EReal)

theorem changepointObj_def {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s ≤ n) (i : Fin s) (α : ℝ) :
    changepointObj lam₀ lam l u z s hs i α =
      fusedOptVal lam₀ lam l u z i.1 (Nat.le_trans i.isLt.le hs) +
        (((1 / 2 : ℝ) * ∑ j ∈ Finset.Ici i,
            (α - z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) ^ 2 : ℝ) : EReal) +
        (∑ j ∈ Finset.Ici i, coordZeroBox lam (l ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩)
          (u ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) α) + (lam₀ : EReal) := by rfl

private theorem changepointObj_eq_sep {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s ≤ n) (i : Fin s) (α : ℝ) :
    changepointObj lam₀ lam l u z s hs i α =
      sepChangepointObj lam₀ (fun k ↦ coordZeroBox lam (l k) (u k)) z s hs i α := by
  rw [changepointObj_def, sepChangepointObj_apply, fusedOptVal_eq_sep]

/-- Changepoint profile `P_s*(α) := inf_{i < s} P_s(i, α)`. -/
noncomputable def changepointProfile {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s ≤ n) (α : ℝ) : EReal :=
  ⨅ i : Fin s, changepointObj lam₀ lam l u z s hs i α

theorem changepointProfile_def {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s ≤ n) (α : ℝ) :
    changepointProfile lam₀ lam l u z s hs α =
      ⨅ i : Fin s, changepointObj lam₀ lam l u z s hs i α := by rfl

/-- Continuation region `𝒱_s^{s-1} = {α ∈ ℝ | P_{s-1}*(α) ≤ inf_{α'} P_{s-1}*(α') + λ₀}`. -/
def stayRegion {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s ≤ n) : Set ℝ :=
  if h2 : 2 ≤ s then
    {α : ℝ | changepointProfile lam₀ lam l u z (s - 1) (by omega) α ≤
      (⨅ α' : ℝ, changepointProfile lam₀ lam l u z (s - 1) (by omega) α') + (lam₀ : EReal)}
  else Set.univ

theorem stayRegion_def {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (s : ℕ) (hs : s ≤ n) :
    stayRegion lam₀ lam l u z s hs =
      if h2 : 2 ≤ s then
        {α : ℝ | changepointProfile lam₀ lam l u z (s - 1) (by omega) α ≤
          (⨅ α' : ℝ, changepointProfile lam₀ lam l u z (s - 1) (by omega) α') + (lam₀ : EReal)}
      else Set.univ := by rfl

@[simp]
theorem mem_stayRegion_iff {n : ℕ} {lam₀ lam : ℝ} {l u z : EuclideanSpace ℝ (Fin n)}
    {s : ℕ} (h2 : 2 ≤ s) (hs : s ≤ n) {α : ℝ} :
    α ∈ stayRegion lam₀ lam l u z s hs ↔
      changepointProfile lam₀ lam l u z (s - 1) (by omega) α ≤
        (⨅ α' : ℝ, changepointProfile lam₀ lam l u z (s - 1) (by omega) α') + (lam₀ : EReal) := by
  rw [stayRegion_def, dite_eq_left h2]; rfl

/-- Active changepoint index region `ℛ_s^i` defined recursively from `ℛ_1^0 = ℝ`. -/
def activeRegion {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n)) :
    (s : ℕ) → s ≤ n → Fin s → Set ℝ
  | 0, _, i => i.elim0
  | 1, _, _ => Set.univ
  | k + 2, hs, i =>
    if hi : i.1 < k + 1 then
      activeRegion lam₀ lam l u z (k + 1) (by omega) ⟨i.1, hi⟩ ∩
        stayRegion lam₀ lam l u z (k + 2) hs
    else
      {α : ℝ | (⨅ α' : ℝ, changepointProfile lam₀ lam l u z (k + 1) (by omega) α') +
        (lam₀ : EReal) ≤ changepointProfile lam₀ lam l u z (k + 1) (by omega) α}

@[simp]
theorem activeRegion_one {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (hs : 1 ≤ n) (i : Fin 1) :
    activeRegion lam₀ lam l u z 1 hs i = Set.univ := by rfl

theorem activeRegion_last {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    {s : ℕ} (h2 : 2 ≤ s) (hs : s ≤ n) :
    activeRegion lam₀ lam l u z s hs ⟨s - 1, by omega⟩ =
      {α : ℝ | (⨅ α' : ℝ, changepointProfile lam₀ lam l u z (s - 1) (by omega) α') +
        (lam₀ : EReal) ≤ changepointProfile lam₀ lam l u z (s - 1) (by omega) α} := by
  rcases s with _ | _ | k
  · omega
  · omega
  · simp [activeRegion]

theorem activeRegion_lt {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    {s : ℕ} (h2 : 2 ≤ s) (hs : s ≤ n) {i : Fin s} (hi : i.1 < s - 1) :
    activeRegion lam₀ lam l u z s hs i =
      activeRegion lam₀ lam l u z (s - 1) (by omega) ⟨i.1, hi⟩ ∩
        stayRegion lam₀ lam l u z s hs := by
  rcases s with _ | _ | k
  · omega
  · omega
  · simp [activeRegion, show i.1 < k + 1 by omega]

private theorem fusedPrefixObj_congr {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    {s₁ s₂ : ℕ} (hs₁ : s₁ ≤ n) (hs₂ : s₂ ≤ n) (hs_eq : s₁ = s₂)
    (x : EuclideanSpace ℝ (Fin n)) :
    fusedPrefixObj lam₀ lam l u z s₁ hs₁ (prefixVec s₁ hs₁ x) =
      fusedPrefixObj lam₀ lam l u z s₂ hs₂ (prefixVec s₂ hs₂ x) := by subst hs_eq; rfl

private theorem isMinOn_fusedPrefixObj_congr {n : ℕ} (lam₀ lam : ℝ)
    (l u z : EuclideanSpace ℝ (Fin n)) {s₁ s₂ : ℕ} (hs₁ : s₁ ≤ n) (hs₂ : s₂ ≤ n)
    (hs_eq : s₁ = s₂) (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (fusedPrefixObj lam₀ lam l u z s₁ hs₁) Set.univ (prefixVec s₁ hs₁ x) ↔
      IsMinOn (fusedPrefixObj lam₀ lam l u z s₂ hs₂) Set.univ (prefixVec s₂ hs₂ x) := by
  subst hs_eq; rfl

private theorem changepointObj_congr {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    {s₁ s₂ : ℕ} (hs₁ : s₁ ≤ n) (hs₂ : s₂ ≤ n) (hs_eq : s₁ = s₂)
    {i₁ : Fin s₁} {i₂ : Fin s₂} (hi_eq : i₁.1 = i₂.1) (α : ℝ) :
    changepointObj lam₀ lam l u z s₁ hs₁ i₁ α =
      changepointObj lam₀ lam l u z s₂ hs₂ i₂ α := by
  subst hs_eq; have hi : i₁ = i₂ := Fin.ext hi_eq; subst hi; rfl

private theorem changepointProfile_congr {n : ℕ} (lam₀ lam : ℝ)
    (l u z : EuclideanSpace ℝ (Fin n)) {s₁ s₂ : ℕ} (hs₁ : s₁ ≤ n) (hs₂ : s₂ ≤ n)
    (hs_eq : s₁ = s₂) (α : ℝ) :
    changepointProfile lam₀ lam l u z s₁ hs₁ α =
      changepointProfile lam₀ lam l u z s₂ hs₂ α := by
  subst hs_eq; rfl

private theorem activeRegion_congr {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    {s₁ s₂ : ℕ} (hs₁ : s₁ ≤ n) (hs₂ : s₂ ≤ n) (hs_eq : s₁ = s₂)
    {i₁ : Fin s₁} {i₂ : Fin s₂} (hi_eq : i₁.1 = i₂.1) :
    activeRegion lam₀ lam l u z s₁ hs₁ i₁ =
      activeRegion lam₀ lam l u z s₂ hs₂ i₂ := by
  subst hs_eq; have hi : i₁ = i₂ := Fin.ext hi_eq; subst hi; rfl

/-- Block scalar proximal accessibility of the box zero-norm coordinate family `ω_i` when
`0 ≤ lam` and `l < 0 < u`. -/
theorem coordZeroBox_isSeparableBlockProxAccessible {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {l u : EuclideanSpace ℝ (Fin n)} (hl : ∀ i : Fin n, l i < 0) (hu : ∀ i : Fin n, 0 < u i) :
    IsSeparableBlockProxAccessible (fun i : Fin n ↦ coordZeroBox lam (l i) (u i)) := by
  rw [isSeparableBlockProxAccessible_iff]
  refine ⟨fun i α ↦ coordZeroBox_ne_bot _ _ _ _, fun j k hjk γ hγ β ↦ ?_⟩
  let S : Finset (Fin n) := Finset.Icc j k
  have hS : S.Nonempty := ⟨j, Finset.mem_Icc.2 ⟨le_rfl, hjk⟩⟩
  let m : ℝ := (S.card : ℝ)
  have hm_nonneg : 0 ≤ m := Nat.cast_nonneg _
  let L : ℝ := S.sup' hS fun i ↦ l i
  let U : ℝ := S.inf' hS fun i ↦ u i
  have hL0 : L ≤ 0 := (Finset.sup'_lt_iff hS).2 (fun i _ ↦ hl i) |>.le
  have h0U : 0 ≤ U := (Finset.lt_inf'_iff hS).2 (fun i _ ↦ hu i) |>.le
  have h0_mem : (0 : ℝ) ∈ Set.Icc L U := ⟨hL0, h0U⟩
  have hmem_iff : ∀ α : ℝ, (∀ i ∈ S, α ∈ Set.Icc (l i) (u i)) ↔ α ∈ Set.Icc L U := by
    intro α; simp only [Set.mem_Icc, L, U, Finset.sup'_le_iff, Finset.le_inf'_iff]
    exact ⟨fun h ↦ ⟨fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2⟩,
      fun h i hi ↦ ⟨h.1 i hi, h.2 i hi⟩⟩
  let φ : ℝ → EReal := fun α ↦ ∑ i ∈ S, coordZeroBox lam (l i) (u i) α
  have hφ_eval : ∀ α : ℝ, φ α = if α ∈ Set.Icc L U then
      ((if α = 0 then (0 : ℝ) else m * lam : ℝ) : EReal) else ⊤ := by
    intro α; by_cases hα : α ∈ Set.Icc L U
    · rw [ite_eq_left_iff.2 (fun h ↦ False.elim (h hα))]
      have h1 : ∀ i ∈ S, coordZeroBox lam (l i) (u i) α =
          ((if α = 0 then (0 : ℝ) else lam : ℝ) : EReal) :=
        fun i hi ↦ coordZeroBox_of_mem ((hmem_iff α).2 hα i hi)
      dsimp only [φ]
      rw [Finset.sum_congr rfl h1, ← ereal_coe_sum, Finset.sum_const, nsmul_eq_mul]
      by_cases hα0 : α = 0 <;> simp [hα0, m]
    · rw [ite_eq_right_iff.2 (fun h ↦ False.elim (hα h))]
      rw [ereal_sum_eq_top_iff (fun i _ ↦ coordZeroBox_ne_bot _ _ _ _)]
      have hnot := mt (hmem_iff α).1 hα; push Not at hnot
      obtain ⟨i, hiS, hi_not⟩ := hnot; exact ⟨i, hiS, coordZeroBox_eq_top_iff.2 hi_not⟩
  let q : ℝ → ℝ := fun α ↦ m * lam + (β - α) ^ 2 / (2 * γ)
  have hq_cont : Continuous q := by fun_prop
  obtain ⟨α₁, hα₁_mem, hα₁_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, h0_mem⟩ hq_cont.continuousOn
  have hnorm_sq : ∀ α : ℝ, ‖β - α‖ ^ (2 : ℝ) / (2 * γ) = (β - α) ^ 2 / (2 * γ) := fun α ↦ by
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
  let v₀ : ℝ := (β - 0) ^ 2 / (2 * γ)
  have hobj_0 : highOrderProxObj φ 2 γ β 0 = (v₀ : EReal) := by
    rw [highOrderProxObj_apply]
    change φ 0 + (‖β - 0‖ ^ (2 : ℝ) / (2 * γ) : ℝ) = (v₀ : EReal)
    rw [hφ_eval 0, hnorm_sq 0]; simp [h0_mem, v₀]
  by_cases hcmp : v₀ ≤ q α₁
  · refine ⟨0, mem_highOrderProxOp_of_isMinOn
      (hobj_0 ▸ EReal.coe_ne_bot _) (hobj_0 ▸ EReal.coe_ne_top _) (isMinOn_univ_iff.2 fun α ↦ ?_)⟩
    by_cases hα : α ∈ Set.Icc L U
    · by_cases hα0 : α = 0
      · subst hα0; exact le_rfl
      · rw [hobj_0, highOrderProxObj_apply]
        change (v₀ : EReal) ≤ φ α + (‖β - α‖ ^ (2 : ℝ) / (2 * γ) : ℝ)
        rw [hφ_eval α, hnorm_sq α]
        simp only [hα, ↓reduceIte, hα0, ← EReal.coe_add, EReal.coe_le_coe_iff]
        exact hcmp.trans (isMinOn_iff.1 hα₁_min α hα)
    · rw [highOrderProxObj_apply]
      change _ ≤ φ α + (‖β - α‖ ^ (2 : ℝ) / (2 * γ) : ℝ)
      rw [hφ_eval α]; simp [hα]
  · push Not at hcmp
    have hq0 : v₀ ≤ q 0 := by dsimp [q, v₀]; nlinarith [mul_nonneg hm_nonneg hlam]
    have hα₁_ne : α₁ ≠ 0 := by intro h0; subst h0; linarith
    have hobj_1 : highOrderProxObj φ 2 γ β α₁ = (q α₁ : EReal) := by
      rw [highOrderProxObj_apply]
      change φ α₁ + (‖β - α₁‖ ^ (2 : ℝ) / (2 * γ) : ℝ) = (q α₁ : EReal)
      rw [hφ_eval α₁, hnorm_sq α₁]
      simp [hα₁_mem, hα₁_ne, q]
    refine ⟨α₁, mem_highOrderProxOp_of_isMinOn
      (hobj_1 ▸ EReal.coe_ne_bot _) (hobj_1 ▸ EReal.coe_ne_top _) (isMinOn_univ_iff.2 fun α ↦ ?_)⟩
    by_cases hα : α ∈ Set.Icc L U
    · by_cases hα0 : α = 0
      · subst hα0; rw [hobj_1, hobj_0, EReal.coe_le_coe_iff]; exact hcmp.le
      · rw [hobj_1, highOrderProxObj_apply]
        change (q α₁ : EReal) ≤ φ α + (‖β - α‖ ^ (2 : ℝ) / (2 * γ) : ℝ)
        rw [hφ_eval α, hnorm_sq α]
        simp only [hα, ↓reduceIte, hα0, ← EReal.coe_add, EReal.coe_le_coe_iff]
        exact isMinOn_iff.1 hα₁_min α hα
    · rw [highOrderProxObj_apply]
      change _ ≤ φ α + (‖β - α‖ ^ (2 : ℝ) / (2 * γ) : ℝ)
      rw [hφ_eval α]; simp [hα]

/-- Dynamic-programming optimal-value identity `H(s) = min_{i < s, α ∈ ℝ} P_s(i, α)` and
attainment for fused zero-norm plus box regularization. -/
theorem fusedOptVal_eq_iInf_changepointObj {n : ℕ} {lam₀ lam : ℝ}
    (hlam₀ : 0 ≤ lam₀) (hlam : 0 ≤ lam) {l u : EuclideanSpace ℝ (Fin n)}
    (hl : ∀ i : Fin n, l i < 0) (hu : ∀ i : Fin n, 0 < u i) (z : EuclideanSpace ℝ (Fin n))
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) :
    fusedOptVal lam₀ lam l u z s hs =
        ⨅ (i : Fin s) (α : ℝ), changepointObj lam₀ lam l u z s hs i α ∧
      (∃ yStar : EuclideanSpace ℝ (Fin s),
        IsMinOn (fusedPrefixObj lam₀ lam l u z s hs) Set.univ yStar ∧
          fusedPrefixObj lam₀ lam l u z s hs yStar = fusedOptVal lam₀ lam l u z s hs) ∧
      (∃ p : Fin s × ℝ,
        IsMinOn (fun q : Fin s × ℝ ↦ changepointObj lam₀ lam l u z s hs q.1 q.2) Set.univ p ∧
          changepointObj lam₀ lam l u z s hs p.1 p.2 = fusedOptVal lam₀ lam l u z s hs) := by
  have hacc := coordZeroBox_isSeparableBlockProxAccessible hlam hl hu
  obtain ⟨_, _, hy, hp⟩ := exists_isMin_sepPrefixObj_and_sepChangepointObj hlam₀ hacc z hs1 hs
  have hrec := sepOptVal_eq_iInf_sepChangepointObj hlam₀ hacc z hs1 hs
  refine ⟨?_, ?_, ?_⟩
  · rw [fusedOptVal_eq_sep, hrec]; congr 1; funext i; congr 1; funext α
    exact (changepointObj_eq_sep lam₀ lam l u z s hs i α).symm
  · obtain ⟨yStar, hy_min, hy_eq⟩ := hy
    refine ⟨yStar, ?_, ?_⟩
    · rwa [fusedPrefixObj_eq_sep]
    · rwa [fusedPrefixObj_eq_sep, fusedOptVal_eq_sep]
  · obtain ⟨p, hp_min, hp_eq⟩ := hp
    refine ⟨p, ?_, ?_⟩
    · have hfn : (fun q : Fin s × ℝ ↦ changepointObj lam₀ lam l u z s hs q.1 q.2) =
          (fun q : Fin s × ℝ ↦ sepChangepointObj lam₀ (fun k ↦ coordZeroBox lam (l k) (u k))
            z s hs q.1 q.2) := by
        funext q; exact changepointObj_eq_sep lam₀ lam l u z s hs q.1 q.2
      rwa [hfn]
    · rwa [changepointObj_eq_sep, fusedOptVal_eq_sep]

/-- Global-minimizer correspondence between `P_s(i, α)` and concatenated prefix solutions
`(y_{1:i}; α 1)` when `0 < lam₀`, `0 ≤ lam`, and `l < 0 < u`. -/
theorem changepointObj_isMin_iff_concat_isMin {n : ℕ} {lam₀ lam : ℝ}
    (hlam₀ : 0 < lam₀) (hlam : 0 ≤ lam) {l u : EuclideanSpace ℝ (Fin n)}
    (hl : ∀ i : Fin n, l i < 0) (hu : ∀ i : Fin n, 0 < u i) (z : EuclideanSpace ℝ (Fin n))
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) (i : Fin s) (α : ℝ)
    (yPrev : EuclideanSpace ℝ (Fin i.1))
    (hyPrev : ∀ _ : 1 ≤ i.1, IsMinOn (fusedPrefixObj lam₀ lam l u z i.1 (Nat.le_trans i.isLt.le hs))
      Set.univ yPrev) :
    IsMinOn (fun q : Fin s × ℝ ↦ changepointObj lam₀ lam l u z s hs q.1 q.2) Set.univ (i, α) ↔
      IsMinOn (fusedPrefixObj lam₀ lam l u z s hs) Set.univ
        (concatPrefix i.isLt.le yPrev (α • onesVec (s - i.1))) ∧
        (∀ _ : 0 < i.1, yPrev ⟨i.1 - 1, by omega⟩ ≠ α) := by
  have hfn : (fun q : Fin s × ℝ ↦ changepointObj lam₀ lam l u z s hs q.1 q.2) =
      (fun q : Fin s × ℝ ↦ sepChangepointObj lam₀ (fun k ↦ coordZeroBox lam (l k) (u k))
        z s hs q.1 q.2) := by
    funext q; exact changepointObj_eq_sep lam₀ lam l u z s hs q.1 q.2
  rw [hfn, fusedPrefixObj_eq_sep]
  have hyPrev' : ∀ _ : 1 ≤ i.1,
      IsMinOn (sepPrefixObj lam₀ (fun k ↦ coordZeroBox lam (l k) (u k)) z i.1
        (Nat.le_trans i.isLt.le hs)) Set.univ yPrev := by
    intro hi1; have h := hyPrev hi1; rwa [fusedPrefixObj_eq_sep] at h
  exact sepChangepointObj_isMin_iff_concat_isMin hlam₀
    (coordZeroBox_isSeparableBlockProxAccessible hlam hl hu) z hs1 hs i α yPrev hyPrev'

/-- Base profile formula `P_1*(α) = (1/2)(α - z_1)² + ω_1(α)`. -/
theorem changepointProfile_one {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (hs : 1 ≤ n) (α : ℝ) :
    changepointProfile lam₀ lam l u z 1 hs α =
      (((1 / 2 : ℝ) * (α - z ⟨0, hs⟩) ^ 2 : ℝ) : EReal) +
        coordZeroBox lam (l ⟨0, hs⟩) (u ⟨0, hs⟩) α := by
  rw [changepointProfile_def,
    ciInf_unique (s := fun i : Fin 1 ↦ changepointObj lam₀ lam l u z 1 hs i α)]
  have hdefault : (default : Fin 1) = ⟨0, Nat.one_pos⟩ := Fin.ext rfl
  have hIci : Finset.Ici (⟨0, Nat.one_pos⟩ : Fin 1) = {⟨0, Nat.one_pos⟩} := by
    ext j; exact ⟨fun _ ↦ Finset.mem_singleton.2 (Fin.ext (by have := j.isLt; omega)),
      fun _ ↦ Finset.mem_Ici.2 (Fin.le_iff_val_le_val.2 (Nat.zero_le _))⟩
  rw [hdefault, changepointObj_def, fusedOptVal_zero, hIci, Finset.sum_singleton,
    Finset.sum_singleton]
  set X : EReal := (((1 / 2 : ℝ) * (α - z ⟨0, hs⟩) ^ 2 : ℝ) : EReal) +
    coordZeroBox lam (l ⟨0, hs⟩) (u ⟨0, hs⟩) α
  change ((-lam₀ : ℝ) : EReal) + _ + _ + (lam₀ : EReal) = X
  rw [add_assoc ((-lam₀ : ℝ) : EReal)]
  change ((-lam₀ : ℝ) : EReal) + X + (lam₀ : EReal) = X
  rw [add_assoc, add_comm X (lam₀ : EReal), ← add_assoc, ← EReal.coe_add, neg_add_cancel,
    EReal.coe_zero, zero_add]

private theorem iInf_changepointProfile_eq_fusedOptVal {n : ℕ} {lam₀ lam : ℝ}
    (hlam₀ : 0 ≤ lam₀) (hlam : 0 ≤ lam) {l u : EuclideanSpace ℝ (Fin n)}
    (hl : ∀ i : Fin n, l i < 0) (hu : ∀ i : Fin n, 0 < u i) (z : EuclideanSpace ℝ (Fin n))
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) :
    (⨅ α : ℝ, changepointProfile lam₀ lam l u z s hs α) = fusedOptVal lam₀ lam l u z s hs := by
  rw [(fusedOptVal_eq_iInf_changepointObj hlam₀ hlam hl hu z hs1 hs).1]
  simp_rw [changepointProfile_def]; exact iInf_comm

private theorem finset_sum_Ici_split_last {M : Type*} [AddCommMonoid M] {s : ℕ} (h2 : 2 ≤ s)
    (i : Fin (s - 1)) (g : ℕ → M) :
    ∑ j ∈ Finset.Ici (⟨i.1, by omega⟩ : Fin s), g j.1 =
      (∑ j ∈ Finset.Ici i, g j.1) + g (s - 1) := by
  classical
  let lastS : Fin s := ⟨s - 1, by omega⟩
  have hmem : lastS ∈ Finset.Ici (⟨i.1, by omega⟩ : Fin s) :=
    Finset.mem_Ici.2 (Fin.le_iff_val_le_val.2 (by dsimp [lastS]; have := i.isLt; omega))
  rw [← Finset.add_sum_erase _ _ hmem, add_comm]; congr 1
  refine Finset.sum_bij (fun (j : Fin s) hj ↦ (⟨j.1, by
      obtain ⟨h1, _⟩ := Finset.mem_erase.1 hj
      have : j.1 ≠ s - 1 := fun hEq ↦ h1 (Fin.ext hEq)
      have := j.isLt; omega⟩ : Fin (s - 1)))
    (fun j hj ↦ by
      have hj' : (⟨i.1, by omega⟩ : Fin s) ≤ j := Finset.mem_Ici.1 (Finset.mem_erase.1 hj).2
      exact Finset.mem_Ici.2 (Fin.le_iff_val_le_val.2 (Fin.le_iff_val_le_val.1 hj')))
    (fun _ _ _ _ hab ↦ Fin.ext (by simpa using congrArg Fin.val hab))
    (fun b hb ↦ ⟨⟨b.1, by have := b.isLt; omega⟩, Finset.mem_erase.2
      ⟨fun hEq ↦ by have := b.isLt; have : b.1 = s - 1 := congrArg Fin.val hEq; omega,
        Finset.mem_Ici.2 (Fin.le_iff_val_le_val.2
          (Fin.le_iff_val_le_val.1 (Finset.mem_Ici.1 hb : i ≤ b)))⟩,
      Fin.ext rfl⟩) (fun _ _ ↦ rfl)

private theorem changepointObj_step {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    {s : ℕ} (h2 : 2 ≤ s) (hs : s ≤ n) (i : Fin (s - 1)) (α : ℝ) :
    changepointObj lam₀ lam l u z s hs ⟨i.1, by omega⟩ α =
      changepointObj lam₀ lam l u z (s - 1) (by omega) i α +
        ((((1 / 2 : ℝ) * (α - z ⟨s - 1, by omega⟩) ^ 2 : ℝ) : EReal) +
          coordZeroBox lam (l ⟨s - 1, by omega⟩) (u ⟨s - 1, by omega⟩) α) := by
  rw [changepointObj_def, changepointObj_def]
  have h1 := finset_sum_Ici_split_last h2 i
    (fun k ↦ if hk : k < n then (α - z ⟨k, hk⟩) ^ 2 else 0)
  have h1_lhs : ∑ j ∈ Finset.Ici (⟨i.1, by omega⟩ : Fin s),
      (α - z ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) ^ 2 =
      ∑ j ∈ Finset.Ici (⟨i.1, by omega⟩ : Fin s),
        (if hk : j.1 < n then (α - z ⟨j.1, hk⟩) ^ 2 else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [Nat.lt_of_lt_of_le j.isLt hs]
  have h1_rhs : ∑ j ∈ Finset.Ici i, (α - z ⟨j.1, by have := j.isLt; omega⟩) ^ 2 =
      ∑ j ∈ Finset.Ici i, (if hk : j.1 < n then (α - z ⟨j.1, hk⟩) ^ 2 else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [show j.1 < n by have := j.isLt; omega]
  have h2_sum := finset_sum_Ici_split_last h2 i
    (fun k ↦ if hk : k < n then coordZeroBox lam (l ⟨k, hk⟩) (u ⟨k, hk⟩) α else 0)
  have h2_lhs : ∑ j ∈ Finset.Ici (⟨i.1, by omega⟩ : Fin s),
      coordZeroBox lam (l ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩)
        (u ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) α =
      ∑ j ∈ Finset.Ici (⟨i.1, by omega⟩ : Fin s),
        (if hk : j.1 < n then coordZeroBox lam (l ⟨j.1, hk⟩) (u ⟨j.1, hk⟩) α else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [Nat.lt_of_lt_of_le j.isLt hs]
  have h2_rhs : ∑ j ∈ Finset.Ici i,
      coordZeroBox lam (l ⟨j.1, by have := j.isLt; omega⟩)
        (u ⟨j.1, by have := j.isLt; omega⟩) α =
      ∑ j ∈ Finset.Ici i,
        (if hk : j.1 < n then coordZeroBox lam (l ⟨j.1, hk⟩) (u ⟨j.1, hk⟩) α else 0) :=
    Finset.sum_congr rfl fun j _ ↦ by simp [show j.1 < n by have := j.isLt; omega]
  rw [h1_lhs, h1, ← h1_rhs, h2_lhs, h2_sum, ← h2_rhs]
  have hs_lt : s - 1 < n := by omega
  simp only [hs_lt, ↓reduceDIte, mul_add, EReal.coe_add]; ac_rfl

/-- Recursive Bellman formula for `P_s*(α)` (`2 ≤ s ≤ n`). -/
theorem changepointProfile_succ {n : ℕ} {lam₀ lam : ℝ} (hlam₀ : 0 ≤ lam₀) (hlam : 0 ≤ lam)
    {l u : EuclideanSpace ℝ (Fin n)} (hl : ∀ i : Fin n, l i < 0) (hu : ∀ i : Fin n, 0 < u i)
    (z : EuclideanSpace ℝ (Fin n)) {s : ℕ} (h2 : 2 ≤ s) (hs : s ≤ n) (α : ℝ) :
    changepointProfile lam₀ lam l u z s hs α =
      min (changepointProfile lam₀ lam l u z (s - 1) (by omega) α)
        ((⨅ α' : ℝ, changepointProfile lam₀ lam l u z (s - 1) (by omega) α') + (lam₀ : EReal)) +
        (((1 / 2 : ℝ) * (α - z ⟨s - 1, by omega⟩) ^ 2 : ℝ) : EReal) +
        coordZeroBox lam (l ⟨s - 1, by omega⟩) (u ⟨s - 1, by omega⟩) α := by
  have hacc := coordZeroBox_isSeparableBlockProxAccessible hlam hl hu
  have hlast_obj : changepointObj lam₀ lam l u z s hs ⟨s - 1, by omega⟩ α =
      ((⨅ α' : ℝ, changepointProfile lam₀ lam l u z (s - 1) (by omega) α') + (lam₀ : EReal)) +
        ((((1 / 2 : ℝ) * (α - z ⟨s - 1, by omega⟩) ^ 2 : ℝ) : EReal) +
          coordZeroBox lam (l ⟨s - 1, by omega⟩) (u ⟨s - 1, by omega⟩) α) := by
    have hIci : Finset.Ici (⟨s - 1, by omega⟩ : Fin s) = {⟨s - 1, by omega⟩} := by
      ext j
      exact ⟨fun hj ↦ Finset.mem_singleton.2 (Fin.ext (by
          have := j.isLt
          have : s - 1 ≤ j.1 := Fin.le_iff_val_le_val.1 (Finset.mem_Ici.1 hj)
          dsimp; omega)),
        fun hj ↦ by rw [Finset.mem_singleton.1 hj]; exact Finset.mem_Ici.2 le_rfl⟩
    rw [changepointObj_def, hIci, Finset.sum_singleton, Finset.sum_singleton,
      iInf_changepointProfile_eq_fusedOptVal hlam₀ hlam hl hu z (by omega) (by omega)]
    dsimp; ac_rfl
  set C : EReal := (((1 / 2 : ℝ) * (α - z ⟨s - 1, by omega⟩) ^ 2 : ℝ) : EReal) +
    coordZeroBox lam (l ⟨s - 1, by omega⟩) (u ⟨s - 1, by omega⟩) α
  have hsplit_iInf : changepointProfile lam₀ lam l u z s hs α =
      min (⨅ i : Fin (s - 1), (changepointObj lam₀ lam l u z (s - 1) (by omega) i α + C))
        (((⨅ α' : ℝ, changepointProfile lam₀ lam l u z (s - 1) (by omega) α') +
          (lam₀ : EReal)) + C) := by
    rw [changepointProfile_def, ← hlast_obj]
    refine le_antisymm (le_min (le_iInf fun i ↦ ?_) (iInf_le _ (⟨s - 1, by omega⟩ : Fin s)))
      (le_iInf fun j ↦ ?_)
    · rw [← changepointObj_step lam₀ lam l u z h2 hs i α]
      exact iInf_le _ (⟨i.1, by omega⟩ : Fin s)
    · by_cases hj : j.1 < s - 1
      · refine (min_le_left _ _).trans ((iInf_le _ (⟨j.1, hj⟩ : Fin (s - 1))).trans ?_)
        rw [← changepointObj_step lam₀ lam l u z h2 hs ⟨j.1, hj⟩ α]
      · have hj_eq : j = ⟨s - 1, by omega⟩ := Fin.ext (by have := j.isLt; dsimp; omega)
        rw [hj_eq]; exact min_le_right _ _
  rw [hsplit_iInf]; conv_rhs => rw [add_assoc]
  change _ = min _ _ + C
  by_cases hα : α ∈ Set.Icc (l ⟨s - 1, by omega⟩) (u ⟨s - 1, by omega⟩)
  · let c : ℝ := (1 / 2 : ℝ) * (α - z ⟨s - 1, by omega⟩) ^ 2 + if α = 0 then 0 else lam
    have hC : C = (c : EReal) := by
      dsimp only [C, c]; rw [coordZeroBox_of_mem hα, ← EReal.coe_add]
    rw [hC, ← EReal.iInf_add_coe, ← changepointProfile_def]
    rcases le_total (changepointProfile lam₀ lam l u z (s - 1) (by omega) α)
      ((⨅ α' : ℝ, changepointProfile lam₀ lam l u z (s - 1) (by omega) α') +
        (lam₀ : EReal)) with hle | hle
    · rw [min_eq_left hle, min_eq_left ((EReal.add_le_add_iff_coe_right c).2 hle)]
    · rw [min_eq_right hle, min_eq_right ((EReal.add_le_add_iff_coe_right c).2 hle)]
  · have hC_top : C = ⊤ := by
      dsimp only [C]; rw [coordZeroBox_eq_top_iff.2 hα]; exact EReal.coe_add_top _
    have hP_ne_bot : ∀ i : Fin (s - 1),
        changepointObj lam₀ lam l u z (s - 1) (by omega) i α ≠ ⊥ := fun i ↦ by
      rw [changepointObj_eq_sep, sepChangepointObj_eq_add_sepBlockObj]
      obtain ⟨hi_bot, _⟩ := sepOptVal_ne_bot_and_ne_top hlam₀ hacc z i.1 (by have := i.isLt; omega)
      intro hb; rcases EReal.add_eq_bot_iff.1 hb with h1 | h2
      · rcases EReal.add_eq_bot_iff.1 h1 with h1a | h1b
        · exact hi_bot h1a
        · rw [sepBlockObj_apply] at h1b
          rcases EReal.add_eq_bot_iff.1 h1b with h1b1 | h1b2
          · exact EReal.coe_ne_bot _ h1b1
          · exact ereal_sum_ne_bot _ (fun _ _ ↦ coordZeroBox_ne_bot _ _ _ _) h1b2
      · exact EReal.coe_ne_bot _ h2
    obtain ⟨hHs_bot, _⟩ := sepOptVal_ne_bot_and_ne_top hlam₀ hacc z (s - 1) (by omega)
    have hprof_ne_bot : changepointProfile lam₀ lam l u z (s - 1) (by omega) α ≠ ⊥ := fun hb ↦ by
      have hle : fusedOptVal lam₀ lam l u z (s - 1) (by omega) ≤
          changepointProfile lam₀ lam l u z (s - 1) (by omega) α := by
        rw [← iInf_changepointProfile_eq_fusedOptVal hlam₀ hlam hl hu z (by omega) (by omega)]
        exact iInf_le _ α
      rw [hb, le_bot_iff, fusedOptVal_eq_sep] at hle; exact hHs_bot hle
    have hmin_ne_bot : min (changepointProfile lam₀ lam l u z (s - 1) (by omega) α)
        ((⨅ α' : ℝ, changepointProfile lam₀ lam l u z (s - 1) (by omega) α') +
          (lam₀ : EReal)) ≠ ⊥ := by
      rw [iInf_changepointProfile_eq_fusedOptVal hlam₀ hlam hl hu z (by omega) (by omega),
        fusedOptVal_eq_sep]
      intro hb; rcases min_eq_bot.1 hb with h1 | h2
      · exact hprof_ne_bot h1
      · rcases EReal.add_eq_bot_iff.1 h2 with h2a | h2b
        · exact hHs_bot h2a
        · exact EReal.coe_ne_bot _ h2b
    rw [hC_top, EReal.add_top_of_ne_bot hmin_ne_bot]
    have : Nonempty (Fin (s - 1)) := ⟨⟨0, by omega⟩⟩
    have h1 : (⨅ i : Fin (s - 1),
        (changepointObj lam₀ lam l u z (s - 1) (by omega) i α + ⊤)) = ⊤ := by
      have hterm : ∀ i : Fin (s - 1),
          changepointObj lam₀ lam l u z (s - 1) (by omega) i α + ⊤ = ⊤ :=
        fun i ↦ EReal.add_top_of_ne_bot (hP_ne_bot i)
      simp_rw [hterm]; exact iInf_const
    rw [h1, min_eq_right le_top,
      iInf_changepointProfile_eq_fusedOptVal hlam₀ hlam hl hu z (by omega) (by omega),
      fusedOptVal_eq_sep]
    refine EReal.add_top_of_ne_bot fun hb ↦ ?_
    rcases EReal.add_eq_bot_iff.1 hb with hba | hbb
    · exact hHs_bot hba
    · exact EReal.coe_ne_bot _ hbb

/-- Unconditional backward implication `α ∈ ℛ_s^i → P_s*(α) = P_s(i, α)` for all `α ∈ ℝ`. -/
theorem mem_activeRegion_imp_changepointProfile_eq {n : ℕ} {lam₀ lam : ℝ}
    (hlam₀ : 0 ≤ lam₀) (hlam : 0 ≤ lam) {l u : EuclideanSpace ℝ (Fin n)}
    (hl : ∀ i : Fin n, l i < 0) (hu : ∀ i : Fin n, 0 < u i) (z : EuclideanSpace ℝ (Fin n))
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) (i : Fin s) {α : ℝ}
    (hα : α ∈ activeRegion lam₀ lam l u z s hs i) :
    changepointProfile lam₀ lam l u z s hs α = changepointObj lam₀ lam l u z s hs i α := by
  induction s with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; have hi0 : i = ⟨0, Nat.one_pos⟩ := Fin.ext (by have := i.isLt; omega)
      subst hi0; rw [changepointProfile_def,
        ciInf_unique (s := fun j : Fin 1 ↦ changepointObj lam₀ lam l u z 1 hs j α)]; rfl
    · have h2 : 2 ≤ k + 1 := by omega
      rw [changepointProfile_succ hlam₀ hlam hl hu z h2 hs α]
      by_cases hi : i.1 < k
      · have hact_rw : α ∈ activeRegion lam₀ lam l u z (k + 1 - 1) (by omega) ⟨i.1, hi⟩ ∩
            stayRegion lam₀ lam l u z (k + 1) hs := by
          rwa [← activeRegion_lt lam₀ lam l u z h2 hs hi]
        obtain ⟨hact, hstay⟩ := hact_rw; rw [mem_stayRegion_iff h2 hs] at hstay
        have hact' : α ∈ activeRegion lam₀ lam l u z k (by omega) ⟨i.1, hi⟩ := by
          rwa [← activeRegion_congr lam₀ lam l u z _ _ (Nat.add_sub_cancel k 1) rfl]
        have hih := ih (by omega) (by omega) ⟨i.1, hi⟩ hact'
        have hstep := changepointObj_step lam₀ lam l u z h2 hs ⟨i.1, hi⟩ α
        have hi_eq : (⟨i.1, by omega⟩ : Fin (k + 1)) = i := Fin.ext rfl
        rw [hi_eq] at hstep; simp only [Nat.add_sub_cancel] at hstay hstep ⊢
        rw [changepointObj_congr lam₀ lam l u z (by omega) (by omega)
          (Nat.add_sub_cancel k 1) rfl α] at hstep
        rw [min_eq_left hstay, hih, hstep, add_assoc]
      · have hi_eq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        subst hi_eq
        have hact : α ∈ activeRegion lam₀ lam l u z (k + 1) hs ⟨k + 1 - 1, by omega⟩ := hα
        rw [activeRegion_last lam₀ lam l u z h2 hs] at hact
        simp only [Nat.add_sub_cancel] at hact ⊢
        rw [min_eq_right hact]
        have hIci : Finset.Ici (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) =
            {⟨k, Nat.lt_succ_self k⟩} := by
          ext j
          exact ⟨fun hj ↦ Finset.mem_singleton.2 (Fin.ext (by
              have := j.isLt
              have : k ≤ j.1 := Fin.le_iff_val_le_val.1 (Finset.mem_Ici.1 hj)
              dsimp; omega)),
            fun hj ↦ by rw [Finset.mem_singleton.1 hj]; exact Finset.mem_Ici.2 le_rfl⟩
        rw [changepointObj_def, hIci, Finset.sum_singleton, Finset.sum_singleton,
          iInf_changepointProfile_eq_fusedOptVal hlam₀ hlam hl hu z (by omega) (by omega)]
        simp only [Fin.val_mk]; ac_rfl

/-- Repaired active-region equivalence `P_s*(α) = P_s(i, α) ↔ α ∈ ℛ_s^i` for `α ∈ [l_s, u_s]`. -/
theorem changepointProfile_eq_iff_mem_activeRegion {n : ℕ} {lam₀ lam : ℝ}
    (hlam₀ : 0 ≤ lam₀) (hlam : 0 ≤ lam) {l u : EuclideanSpace ℝ (Fin n)}
    (hl : ∀ i : Fin n, l i < 0) (hu : ∀ i : Fin n, 0 < u i) (z : EuclideanSpace ℝ (Fin n))
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) (i : Fin s) {α : ℝ}
    (hα_box : α ∈ Set.Icc (l ⟨s - 1, by omega⟩) (u ⟨s - 1, by omega⟩)) :
    changepointProfile lam₀ lam l u z s hs α = changepointObj lam₀ lam l u z s hs i α ↔
      α ∈ activeRegion lam₀ lam l u z s hs i := by
  refine ⟨?_, mem_activeRegion_imp_changepointProfile_eq hlam₀ hlam hl hu z hs1 hs i⟩
  induction s with
  | zero => omega
  | succ k ih =>
    intro hEq; by_cases hk0 : k = 0
    · subst hk0; simp [activeRegion_one]
    · have h2 : 2 ≤ k + 1 := by omega
      have hacc := coordZeroBox_isSeparableBlockProxAccessible hlam hl hu
      let c : ℝ := (1 / 2 : ℝ) * (α - z ⟨k, by omega⟩) ^ 2 + if α = 0 then 0 else lam
      have hC : (((1 / 2 : ℝ) * (α - z ⟨k, by omega⟩) ^ 2 : ℝ) : EReal) +
          coordZeroBox lam (l ⟨k, by omega⟩) (u ⟨k, by omega⟩) α = (c : EReal) := by
        have hbox' : α ∈ Set.Icc (l ⟨k, by omega⟩) (u ⟨k, by omega⟩) := hα_box
        rw [coordZeroBox_of_mem hbox', EReal.coe_add]
      have hsucc := changepointProfile_succ hlam₀ hlam hl hu z h2 hs α
      simp only [Nat.add_sub_cancel] at hsucc; rw [add_assoc, hC] at hsucc
      by_cases hi : i.1 < k
      · have hstep := changepointObj_step lam₀ lam l u z h2 hs ⟨i.1, hi⟩ α
        have hi_eq : (⟨i.1, by omega⟩ : Fin (k + 1)) = i := Fin.ext rfl
        rw [hi_eq] at hstep; simp only [Nat.add_sub_cancel] at hstep; rw [hC] at hstep
        rw [changepointObj_congr lam₀ lam l u z (by omega) (by omega)
          (Nat.add_sub_cancel k 1) rfl α] at hstep
        have hmin_eq : min (changepointProfile lam₀ lam l u z k (by omega) α)
            ((⨅ α' : ℝ, changepointProfile lam₀ lam l u z k (by omega) α') + (lam₀ : EReal)) =
            changepointObj lam₀ lam l u z k (by omega) ⟨i.1, hi⟩ α := by
          apply (EReal.add_coe_eq_add_coe_iff c).1; rw [← hsucc, ← hstep, hEq]
        have hle_prof : changepointProfile lam₀ lam l u z k (by omega) α ≤
            changepointObj lam₀ lam l u z k (by omega) ⟨i.1, hi⟩ α :=
          iInf_le (fun j : Fin k ↦ changepointObj lam₀ lam l u z k (by omega) j α) ⟨i.1, hi⟩
        have hprof_eq : changepointProfile lam₀ lam l u z k (by omega) α =
            changepointObj lam₀ lam l u z k (by omega) ⟨i.1, hi⟩ α :=
          le_antisymm hle_prof (hmin_eq ▸ min_le_left _ _)
        have hstay_le : changepointProfile lam₀ lam l u z k (by omega) α ≤
            (⨅ α' : ℝ, changepointProfile lam₀ lam l u z k (by omega) α') + (lam₀ : EReal) := by
          rw [hprof_eq, ← hmin_eq]; exact min_le_right _ _
        have hP_ne_top : changepointObj lam₀ lam l u z k (by omega) ⟨i.1, hi⟩ α ≠ ⊤ := by
          intro htop
          rw [hprof_eq, htop, top_le_iff,
            iInf_changepointProfile_eq_fusedOptVal hlam₀ hlam hl hu z (by omega) (by omega),
            fusedOptVal_eq_sep] at hstay_le
          obtain ⟨_, hHk_top⟩ := sepOptVal_ne_bot_and_ne_top hlam₀ hacc z k (by omega)
          exact EReal.add_ne_top hHk_top (EReal.coe_ne_top _) hstay_le
        have hbox_prev : α ∈ Set.Icc (l ⟨k - 1, by omega⟩) (u ⟨k - 1, by omega⟩) := by
          by_contra hnot; apply hP_ne_top
          rw [changepointObj_eq_sep, sepChangepointObj_eq_add_sepBlockObj]
          obtain ⟨hHi_bot, _⟩ := sepOptVal_ne_bot_and_ne_top hlam₀ hacc z i.1 (by omega)
          have hblk_top : sepBlockObj (fun j ↦ coordZeroBox lam (l j) (u j)) z k (by omega)
              ⟨i.1, hi⟩ α = ⊤ := by
            rw [sepBlockObj_apply, ereal_add_eq_top_of_ne_bot (EReal.coe_ne_bot _)
              (ereal_sum_ne_bot _ (fun _ _ ↦ coordZeroBox_ne_bot _ _ _ _))]
            right; rw [ereal_sum_eq_top_iff (fun _ _ ↦ coordZeroBox_ne_bot _ _ _ _)]
            exact ⟨⟨k - 1, by omega⟩,
              Finset.mem_Ici.2 (Fin.le_iff_val_le_val.2 (by dsimp; omega)),
              coordZeroBox_eq_top_iff.2 hnot⟩
          rw [hblk_top, EReal.add_top_of_ne_bot hHi_bot,
            EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        have hact_k := ih (by omega) (by omega) ⟨i.1, hi⟩ hbox_prev hprof_eq
        rw [activeRegion_lt lam₀ lam l u z h2 hs (show i.1 < k + 1 - 1 by omega)]
        exact ⟨by rwa [← activeRegion_congr lam₀ lam l u z _ _ (Nat.add_sub_cancel k 1).symm rfl],
          (mem_stayRegion_iff h2 hs).2 (by simpa only [Nat.add_sub_cancel] using hstay_le)⟩
      · have hi_eq : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (by have := i.isLt; dsimp; omega)
        subst hi_eq
        have hIci : Finset.Ici (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) =
            {⟨k, Nat.lt_succ_self k⟩} := by
          ext j
          exact ⟨fun hj ↦ Finset.mem_singleton.2 (Fin.ext (by
              have := j.isLt
              have : k ≤ j.1 := Fin.le_iff_val_le_val.1 (Finset.mem_Ici.1 hj)
              dsimp; omega)),
            fun hj ↦ by rw [Finset.mem_singleton.1 hj]; exact Finset.mem_Ici.2 le_rfl⟩
        have hlast_eq : changepointObj lam₀ lam l u z (k + 1) hs ⟨k, Nat.lt_succ_self k⟩ α =
            ((⨅ α' : ℝ, changepointProfile lam₀ lam l u z k (by omega) α') + (lam₀ : EReal)) +
              (c : EReal) := by
          rw [changepointObj_def, hIci, Finset.sum_singleton, Finset.sum_singleton,
            iInf_changepointProfile_eq_fusedOptVal hlam₀ hlam hl hu z (by omega) (by omega)]
          simp only [Fin.val_mk]
          rw [add_assoc (fusedOptVal lam₀ lam l u z k (by omega)), hC]; ac_rfl
        have hmin_eq : min (changepointProfile lam₀ lam l u z k (by omega) α)
            ((⨅ α' : ℝ, changepointProfile lam₀ lam l u z k (by omega) α') + (lam₀ : EReal)) =
            (⨅ α' : ℝ, changepointProfile lam₀ lam l u z k (by omega) α') + (lam₀ : EReal) := by
          apply (EReal.add_coe_eq_add_coe_iff c).1; rw [← hsucc, ← hlast_eq, hEq]
        change α ∈ activeRegion lam₀ lam l u z (k + 1) hs ⟨k + 1 - 1, by omega⟩
        rw [activeRegion_last lam₀ lam l u z h2 hs]
        simp only [Nat.add_sub_cancel]; exact min_eq_right_iff.1 hmin_eq

/-- Concrete genuine-carrier counterexample showing that outside the coordinate box `[l_s, u_s]`,
`P_s*(α) = P_s(i, α)` (`= ⊤`) can hold while `α ∉ ℛ_s^i` under all standing assumptions
(`n = 2`, `l = (-1, -1) < 0 < (1, 1) = u`, `lam = 0`, `lam₀ = 1`, `z = 0`, `α = 2`). -/
theorem counterexample_prop_Ps_outside_box :
    let l : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (-1 : ℝ)
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    let z : EuclideanSpace ℝ (Fin 2) := 0
    (∀ j : Fin 2, l j < 0) ∧ (∀ j : Fin 2, 0 < u j) ∧
      changepointProfile 1 0 l u z 2 le_rfl 2 = ⊤ ∧
      changepointObj 1 0 l u z 2 le_rfl 0 2 = ⊤ ∧
      changepointProfile 1 0 l u z 2 le_rfl 2 = changepointObj 1 0 l u z 2 le_rfl 0 2 ∧
      (2 : ℝ) ∉ activeRegion 1 0 l u z 2 le_rfl 0 := by
  intro l u z
  have hl : ∀ j : Fin 2, l j < 0 := fun _ ↦ by simp [l]
  have hu : ∀ j : Fin 2, 0 < u j := fun _ ↦ by simp [u]
  have hω2 : ∀ j : Fin 2, coordZeroBox 0 (l j) (u j) 2 = ⊤ := fun j ↦
    coordZeroBox_eq_top_iff.2 (by simp [l, u])
  have hP1_2 : changepointProfile 1 0 l u z 1 (by omega) 2 = ⊤ := by
    rw [changepointProfile_one, hω2 ⟨0, by omega⟩, EReal.coe_add_top]
  have hP1_0 : changepointProfile 1 0 l u z 1 (by omega) 0 = 0 := by
    rw [changepointProfile_one, coordZeroBox_of_mem (by simp [l, u])]; simp [z]
  have hiInf_le : (⨅ α' : ℝ, changepointProfile 1 0 l u z 1 (by omega) α') ≤ 0 :=
    (iInf_le _ (0 : ℝ)).trans hP1_0.le
  have hP2_prof : changepointProfile 1 0 l u z 2 le_rfl 2 = ⊤ := by
    rw [changepointProfile_succ zero_le_one le_rfl hl hu z le_rfl le_rfl 2, hω2 ⟨1, by omega⟩]
    have hH1 := iInf_changepointProfile_eq_fusedOptVal zero_le_one le_rfl hl hu z
      (s := 1) le_rfl (by omega)
    obtain ⟨hH1_bot, _⟩ := sepOptVal_ne_bot_and_ne_top (lam₀ := 1) zero_le_one
      (coordZeroBox_isSeparableBlockProxAccessible (lam := 0) le_rfl hl hu) z 1 (by omega)
    refine EReal.add_top_of_ne_bot fun hb ↦ ?_
    rcases EReal.add_eq_bot_iff.1 hb with h1 | h2
    · rcases min_eq_bot.1 h1 with h1a | h1b
      · rw [hP1_2] at h1a; exact top_ne_bot h1a
      · rw [hH1, fusedOptVal_eq_sep] at h1b
        rcases EReal.add_eq_bot_iff.1 h1b with h1b1 | h1b2
        · exact hH1_bot h1b1
        · exact EReal.coe_ne_bot _ h1b2
    · exact EReal.coe_ne_bot _ h2
  have hP2_0 : changepointObj 1 0 l u z 2 le_rfl 0 2 = ⊤ := by
    rw [changepointObj_eq_sep, sepChangepointObj_eq_add_sepBlockObj]
    have hblk : sepBlockObj (fun j ↦ coordZeroBox 0 (l j) (u j)) z 2 le_rfl 0 2 = ⊤ := by
      rw [sepBlockObj_apply, ereal_add_eq_top_of_ne_bot (EReal.coe_ne_bot _)
        (ereal_sum_ne_bot _ (fun _ _ ↦ coordZeroBox_ne_bot _ _ _ _))]
      right; rw [ereal_sum_eq_top_iff (fun _ _ ↦ coordZeroBox_ne_bot _ _ _ _)]
      exact ⟨0, Finset.mem_Ici.2 le_rfl, hω2 0⟩
    have h0val : sepOptVal 1 (fun k ↦ coordZeroBox 0 (l k) (u k)) z (0 : Fin 2).1
        (Nat.le_trans (0 : Fin 2).isLt.le le_rfl) = ((-1 : ℝ) : EReal) := sepOptVal_zero _ _ _
    rw [hblk, h0val, EReal.coe_add_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  refine ⟨hl, hu, hP2_prof, hP2_0, hP2_prof.trans hP2_0.symm, fun hmem ↦ ?_⟩
  rw [activeRegion_lt 1 0 l u z le_rfl le_rfl (show (0 : Fin 2).1 < 2 - 1 by decide)] at hmem
  have hstay := (mem_stayRegion_iff le_rfl le_rfl).1 hmem.2
  simp only [Nat.reduceSub, EReal.coe_one] at hstay
  rw [hP1_2, top_le_iff] at hstay
  have hle1 : (⨅ α' : ℝ, changepointProfile 1 0 l u z 1 (by omega) α') + (1 : EReal) ≤
      (1 : EReal) := by simpa using add_le_add_left hiInf_le (1 : EReal)
  rw [hstay, top_le_iff] at hle1
  exact EReal.coe_ne_top (1 : ℝ) hle1

/-- Backtracking changepoint trace produced by the pruning algorithm (`cp 0 = n > ... > cp m = 0`
selecting `α_r ∈ argmin P_{cp_r}*` and `cp_{r+1}` with `α_r ∈ ℛ_{cp_r}^{cp_{r+1}}`). -/
def IsPruningTrace {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (m : ℕ) (cp : Fin (m + 1) → ℕ) (α : Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) : Prop :=
  cp 0 = n ∧ cp (Fin.last m) = 0 ∧
    ∀ r : Fin m, ∃ (hs : cp r.castSucc ≤ n) (hi : cp r.succ < cp r.castSucc),
      IsMinOn (changepointProfile lam₀ lam l u z (cp r.castSucc) hs) Set.univ (α r) ∧
      α r ∈ activeRegion lam₀ lam l u z (cp r.castSucc) hs ⟨cp r.succ, hi⟩ ∧
      ∀ j : Fin n, cp r.succ ≤ j.1 → j.1 < cp r.castSucc → xStar j = α r

theorem isPruningTrace_def {n : ℕ} (lam₀ lam : ℝ) (l u z : EuclideanSpace ℝ (Fin n))
    (m : ℕ) (cp : Fin (m + 1) → ℕ) (α : Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n)) :
    IsPruningTrace lam₀ lam l u z m cp α xStar =
      (cp 0 = n ∧ cp (Fin.last m) = 0 ∧
        ∀ r : Fin m, ∃ (hs : cp r.castSucc ≤ n) (hi : cp r.succ < cp r.castSucc),
          IsMinOn (changepointProfile lam₀ lam l u z (cp r.castSucc) hs) Set.univ (α r) ∧
          α r ∈ activeRegion lam₀ lam l u z (cp r.castSucc) hs ⟨cp r.succ, hi⟩ ∧
          ∀ j : Fin n, cp r.succ ≤ j.1 → j.1 < cp r.castSucc → xStar j = α r) := by rfl

private theorem profile_and_active_iff_changepointObj_isMin {n : ℕ} {lam₀ lam : ℝ}
    (hlam₀ : 0 ≤ lam₀) (hlam : 0 ≤ lam) {l u : EuclideanSpace ℝ (Fin n)}
    (hl : ∀ i : Fin n, l i < 0) (hu : ∀ i : Fin n, 0 < u i) (z : EuclideanSpace ℝ (Fin n))
    {s : ℕ} (hs1 : 1 ≤ s) (hs : s ≤ n) (i : Fin s) (α : ℝ) :
    IsMinOn (changepointProfile lam₀ lam l u z s hs) Set.univ α ∧
        α ∈ activeRegion lam₀ lam l u z s hs i ↔
      IsMinOn (fun q : Fin s × ℝ ↦ changepointObj lam₀ lam l u z s hs q.1 q.2)
        Set.univ (i, α) := by
  have hacc := coordZeroBox_isSeparableBlockProxAccessible hlam hl hu
  obtain ⟨_, hHs_top, _, ⟨p₀, _, hp₀⟩⟩ :=
    exists_isMin_sepPrefixObj_and_sepChangepointObj hlam₀ hacc z hs1 hs
  have hiInf_prof := iInf_changepointProfile_eq_fusedOptVal hlam₀ hlam hl hu z hs1 hs
  have hM : (⨅ q : Fin s × ℝ, changepointObj lam₀ lam l u z s hs q.1 q.2) =
      fusedOptVal lam₀ lam l u z s hs := by
    rw [(fusedOptVal_eq_iInf_changepointObj hlam₀ hlam hl hu z hs1 hs).1]
    exact le_antisymm (le_iInf fun i' ↦ le_iInf fun α' ↦ iInf_le _ (i', α'))
      (le_iInf fun q ↦ (iInf_le _ q.1).trans (iInf_le _ q.2))
  constructor
  · rintro ⟨hmin_prof, hact⟩
    have hP_eq := mem_activeRegion_imp_changepointProfile_eq hlam₀ hlam hl hu z hs1 hs i hact
    have hprof_eq : changepointProfile lam₀ lam l u z s hs α =
        fusedOptVal lam₀ lam l u z s hs := by
      rw [← hiInf_prof]; exact le_antisymm (le_iInf (isMinOn_univ_iff.1 hmin_prof)) (iInf_le _ α)
    exact isMinOn_univ_iff.2 fun q ↦ by rw [← hP_eq, hprof_eq, ← hM]; exact iInf_le _ q
  · intro hminP
    have hP_eq : changepointObj lam₀ lam l u z s hs i α = fusedOptVal lam₀ lam l u z s hs :=
      le_antisymm ((isMinOn_univ_iff.1 hminP p₀).trans (by
        simpa [changepointObj_eq_sep, fusedOptVal_eq_sep] using hp₀.le)) (hM ▸ iInf_le _ (i, α))
    have hprof_eq : changepointProfile lam₀ lam l u z s hs α =
        fusedOptVal lam₀ lam l u z s hs := by
      refine le_antisymm ((iInf_le _ i).trans hP_eq.le) ?_
      rw [← hiInf_prof]; exact iInf_le _ α
    have hbox : α ∈ Set.Icc (l ⟨s - 1, by omega⟩) (u ⟨s - 1, by omega⟩) := by
      by_contra hnot; apply hHs_top
      rw [← fusedOptVal_eq_sep, ← hP_eq, changepointObj_eq_sep]
      rw [sepChangepointObj_eq_add_sepBlockObj]
      obtain ⟨hHi_bot, _⟩ := sepOptVal_ne_bot_and_ne_top hlam₀ hacc z i.1
        (Nat.le_trans i.isLt.le hs)
      have hblk : sepBlockObj (fun j ↦ coordZeroBox lam (l j) (u j)) z s hs i α = ⊤ := by
        rw [sepBlockObj_apply, ereal_add_eq_top_of_ne_bot (EReal.coe_ne_bot _)
          (ereal_sum_ne_bot _ (fun _ _ ↦ coordZeroBox_ne_bot _ _ _ _))]
        right; rw [ereal_sum_eq_top_iff (fun _ _ ↦ coordZeroBox_ne_bot _ _ _ _)]
        exact ⟨⟨s - 1, by omega⟩,
          Finset.mem_Ici.2 (Fin.le_iff_val_le_val.2 (by dsimp; have := i.isLt; omega)),
          coordZeroBox_eq_top_iff.2 hnot⟩
      rw [hblk, EReal.add_top_of_ne_bot hHi_bot, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    refine ⟨isMinOn_univ_iff.2 fun α' ↦ ?_,
      (changepointProfile_eq_iff_mem_activeRegion hlam₀ hlam hl hu z hs1 hs i hbox).1
        (hprof_eq.trans hP_eq.symm)⟩
    rw [hprof_eq, ← hiInf_prof]; exact iInf_le _ α'

/-- Existence of a valid backtracking pruning trace for every `z ∈ ℝⁿ` under `0 ≤ lam₀`,
`0 ≤ lam`, and `l < 0 < u`. -/
theorem exists_pruningTrace {n : ℕ} {lam₀ lam : ℝ} (hlam₀ : 0 ≤ lam₀) (hlam : 0 ≤ lam)
    {l u : EuclideanSpace ℝ (Fin n)} (hl : ∀ i : Fin n, l i < 0) (hu : ∀ i : Fin n, 0 < u i)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∃ (m : ℕ) (cp : Fin (m + 1) → ℕ) (α : Fin m → ℝ) (xStar : EuclideanSpace ℝ (Fin n)),
      IsPruningTrace lam₀ lam l u z m cp α xStar := by
  suffices hrec : ∀ s : ℕ, s ≤ n →
      ∃ (m : ℕ) (cp : Fin (m + 1) → ℕ) (α : Fin m → ℝ) (yStar : EuclideanSpace ℝ (Fin s)),
        cp 0 = s ∧ cp (Fin.last m) = 0 ∧
        ∀ r : Fin m, ∃ (hs' : cp r.castSucc ≤ n) (hi : cp r.succ < cp r.castSucc)
          (hrs : cp r.castSucc ≤ s),
          IsMinOn (changepointProfile lam₀ lam l u z (cp r.castSucc) hs') Set.univ (α r) ∧
          α r ∈ activeRegion lam₀ lam l u z (cp r.castSucc) hs' ⟨cp r.succ, hi⟩ ∧
          ∀ j : Fin s, cp r.succ ≤ j.1 → j.1 < cp r.castSucc → yStar j = α r by
    obtain ⟨m, cp, α, xStar, h0, hlast, hstep⟩ := hrec n le_rfl
    exact ⟨m, cp, α, xStar, h0, hlast, fun r ↦ by
      obtain ⟨hs', hi, _, hm1, hm2, hj⟩ := hstep r; exact ⟨hs', hi, hm1, hm2, hj⟩⟩
  intro s; induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs; by_cases hs0 : s = 0
    · subst hs0; exact ⟨0, fun _ ↦ 0, Fin.elim0, 0, rfl, rfl, fun r ↦ r.elim0⟩
    · have hs1 : 1 ≤ s := by omega
      obtain ⟨_, _, ⟨⟨iStar, αStar⟩, hp_min, _⟩⟩ :=
        fusedOptVal_eq_iInf_changepointObj hlam₀ hlam hl hu z hs1 hs
      obtain ⟨hprof_min, hact⟩ :=
        (profile_and_active_iff_changepointObj_isMin hlam₀ hlam hl hu z hs1 hs iStar αStar).2 hp_min
      obtain ⟨m', cp', α', yPrev, hcp'0, hcp'last, hstep'⟩ :=
        ih iStar.1 iStar.isLt (Nat.le_trans iStar.isLt.le hs)
      let cp : Fin (m' + 2) → ℕ := Fin.cases (motive := fun _ ↦ ℕ) s cp'
      let α : Fin (m' + 1) → ℝ := Fin.cases (motive := fun _ ↦ ℝ) αStar α'
      let yStar : EuclideanSpace ℝ (Fin s) :=
        concatPrefix iStar.isLt.le yPrev (αStar • onesVec (s - iStar.1))
      refine ⟨m' + 1, cp, α, yStar, rfl, by simpa [cp, Fin.last] using hcp'last, fun r ↦ ?_⟩
      refine Fin.cases (motive := fun r ↦
          ∃ (hs' : cp r.castSucc ≤ n) (hi : cp r.succ < cp r.castSucc) (hrs : cp r.castSucc ≤ s),
            IsMinOn (changepointProfile lam₀ lam l u z (cp r.castSucc) hs') Set.univ (α r) ∧
            α r ∈ activeRegion lam₀ lam l u z (cp r.castSucc) hs' ⟨cp r.succ, hi⟩ ∧
            ∀ j : Fin s, cp r.succ ≤ j.1 → j.1 < cp r.castSucc → yStar j = α r)
        ?_ (fun r' ↦ ?_) r
      · have hcp0_val : cp (0 : Fin (m' + 1)).castSucc = s := rfl
        have hsucc0 : cp (0 : Fin (m' + 1)).succ = iStar.1 := hcp'0
        refine ⟨hcp0_val.symm ▸ hs, by rw [hcp0_val, hsucc0]; exact iStar.isLt, hcp0_val.le,
          ?_, ?_, fun j hj1 _ ↦ ?_⟩
        · rw [show changepointProfile lam₀ lam l u z (cp (0 : Fin (m' + 1)).castSucc)
              (hcp0_val.symm ▸ hs) = changepointProfile lam₀ lam l u z s hs from
            funext (changepointProfile_congr lam₀ lam l u z _ hs hcp0_val)]
          exact hprof_min
        · rw [activeRegion_congr lam₀ lam l u z _ hs hcp0_val hsucc0]; exact hact
        · have hge : iStar.1 ≤ j.1 := hsucc0 ▸ hj1
          simp [yStar, concatPrefix_apply_ge iStar.isLt.le yPrev _ hge, α]
      · obtain ⟨hs', hi', hrs', hm1, hm2, hj'⟩ := hstep' r'
        refine ⟨hs', hi', hrs'.trans iStar.isLt.le, hm1, hm2, fun j hj1 hj2 ↦ ?_⟩
        have hj_lt : j.1 < iStar.1 := Nat.lt_of_lt_of_le hj2 hrs'
        rw [show yStar j = yPrev ⟨j.1, hj_lt⟩ from
          concatPrefix_apply_lt iStar.isLt.le yPrev _ hj_lt]
        exact hj' ⟨j.1, hj_lt⟩ hj1 hj2

private theorem isPruningTrace_prefix_isMin {n : ℕ} {lam₀ lam : ℝ}
    (hlam₀ : 0 ≤ lam₀) (hlam : 0 ≤ lam) {l u : EuclideanSpace ℝ (Fin n)}
    (hl : ∀ i : Fin n, l i < 0) (hu : ∀ i : Fin n, 0 < u i) (z : EuclideanSpace ℝ (Fin n))
    {m : ℕ} {cp : Fin (m + 1) → ℕ} {α : Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hT : IsPruningTrace lam₀ lam l u z m cp α xStar) :
    ∀ k : Fin (m + 1), 1 ≤ cp k → ∀ (hsk : cp k ≤ n),
      IsMinOn (fusedPrefixObj lam₀ lam l u z (cp k) hsk) Set.univ (prefixVec (cp k) hsk xStar) := by
  obtain ⟨_, hlast, hstep⟩ := hT
  have hacc := coordZeroBox_isSeparableBlockProxAccessible hlam hl hu
  suffices hback : ∀ q : ℕ, ∀ _hq : q ≤ m, 1 ≤ cp ⟨m - q, by omega⟩ →
      ∀ (hsk : cp ⟨m - q, by omega⟩ ≤ n),
      IsMinOn (fusedPrefixObj lam₀ lam l u z (cp ⟨m - q, by omega⟩) hsk) Set.univ
        (prefixVec (cp ⟨m - q, by omega⟩) hsk xStar) by
    intro k hpos hsk
    have hk_eq : k = ⟨m - (m - k.1), by have := k.isLt; omega⟩ :=
      Fin.ext (by dsimp; have := k.isLt; omega)
    have hres := hback (m - k.1) (by omega) (hk_eq ▸ hpos) (hk_eq ▸ hsk)
    exact (isMinOn_fusedPrefixObj_congr lam₀ lam l u z _ hsk
      (congrArg cp hk_eq.symm) xStar).1 hres
  intro q; induction q with
  | zero =>
    intro _ hpos _
    have h0 : cp ⟨m - 0, by omega⟩ = 0 := by simpa [Fin.last] using hlast
    omega
  | succ q ih =>
    intro hq hpos hsk
    let r : Fin m := ⟨m - (q + 1), by omega⟩
    obtain ⟨hs_r, hi_r, hmin_prof, hact, hj_eq⟩ := hstep r
    have hcast_eq : r.castSucc = ⟨m - (q + 1), by omega⟩ := Fin.ext rfl
    have hsucc_eq : r.succ = ⟨m - q, by omega⟩ := Fin.ext (by dsimp [r]; omega)
    have hp_min := (profile_and_active_iff_changepointObj_isMin hlam₀ hlam hl hu z
      (hcast_eq.symm ▸ hpos) hs_r ⟨cp r.succ, hi_r⟩ (α r)).1 ⟨hmin_prof, hact⟩
    obtain ⟨_, hHs_top, _, ⟨p₀, _, hp₀⟩⟩ :=
      exists_isMin_sepPrefixObj_and_sepChangepointObj hlam₀ hacc z (hcast_eq.symm ▸ hpos) hs_r
    have hM : (⨅ p : Fin (cp r.castSucc) × ℝ,
        changepointObj lam₀ lam l u z (cp r.castSucc) hs_r p.1 p.2) =
        fusedOptVal lam₀ lam l u z (cp r.castSucc) hs_r := by
      rw [(fusedOptVal_eq_iInf_changepointObj hlam₀ hlam hl hu z (hcast_eq.symm ▸ hpos) hs_r).1]
      exact le_antisymm (le_iInf fun i' ↦ le_iInf fun α' ↦ iInf_le _ (i', α'))
        (le_iInf fun p ↦ (iInf_le _ p.1).trans (iInf_le _ p.2))
    have hP_val : changepointObj lam₀ lam l u z (cp r.castSucc) hs_r ⟨cp r.succ, hi_r⟩ (α r) =
        fusedOptVal lam₀ lam l u z (cp r.castSucc) hs_r :=
      le_antisymm ((isMinOn_univ_iff.1 hp_min p₀).trans (by
        simpa [changepointObj_eq_sep, fusedOptVal_eq_sep] using hp₀.le))
        (hM ▸ iInf_le _ ((⟨cp r.succ, hi_r⟩ : Fin (cp r.castSucc)), α r))
    have hconcat_eq : prefixVec (cp r.castSucc) hs_r xStar =
        concatPrefix hi_r.le (prefixVec (cp r.succ) (Nat.le_trans hi_r.le hs_r) xStar)
          (α r • onesVec (cp r.castSucc - cp r.succ)) := by
      ext j; by_cases hj : j.1 < cp r.succ
      · simp [concatPrefix_apply_lt hi_r.le _ _ hj]
      · have hge : cp r.succ ≤ j.1 := Nat.not_lt.1 hj
        simp [concatPrefix_apply_ge hi_r.le _ _ hge,
          hj_eq ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs_r⟩ hge j.isLt]
    have hmain : IsMinOn (fusedPrefixObj lam₀ lam l u z (cp r.castSucc) hs_r) Set.univ
        (prefixVec (cp r.castSucc) hs_r xStar) := by
      refine isMinOn_univ_iff.2 fun y ↦ ?_
      have hy_ge : fusedOptVal lam₀ lam l u z (cp r.castSucc) hs_r ≤
          fusedPrefixObj lam₀ lam l u z (cp r.castSucc) hs_r y := by
        rw [fusedOptVal_of_pos lam₀ lam l u z (hcast_eq.symm ▸ hpos) hs_r]; exact iInf_le _ y
      refine le_trans ?_ hy_ge
      rw [← hP_val, hconcat_eq]
      by_cases hi0 : cp r.succ = 0
      · have hcat0 : concatPrefix hi_r.le (prefixVec (cp r.succ) (Nat.le_trans hi_r.le hs_r) xStar)
            (α r • onesVec (cp r.castSucc - cp r.succ)) = α r • onesVec (cp r.castSucc) :=
          concatPrefix_zero_smul_onesVec (i := ⟨cp r.succ, hi_r⟩) hi0 _ (α r)
        rw [hcat0, fusedPrefixObj_eq_sep,
          sepPrefixObj_smul_onesVec_eq_sepChangepointObj_zero _ _ _ (hcast_eq.symm ▸ hpos) hs_r,
          ← changepointObj_eq_sep]
        have hfin_eq : (⟨0, hcast_eq.symm ▸ hpos⟩ : Fin (cp r.castSucc)) = ⟨cp r.succ, hi_r⟩ :=
          Fin.ext hi0.symm
        rw [hfin_eq]
      · have hi_pos : 0 < cp r.succ := by omega
        have hprev_min := ih (by omega) (hsucc_eq ▸ hi_pos) (hsucc_eq ▸ Nat.le_trans hi_r.le hs_r)
        have hprev_min' : IsMinOn (fusedPrefixObj lam₀ lam l u z (cp r.succ)
            (Nat.le_trans hi_r.le hs_r)) Set.univ
            (prefixVec (cp r.succ) (Nat.le_trans hi_r.le hs_r) xStar) :=
          (isMinOn_fusedPrefixObj_congr lam₀ lam l u z _ _ (congrArg cp hsucc_eq) xStar).2
            hprev_min
        have hprev_val : fusedPrefixObj lam₀ lam l u z (cp r.succ) (Nat.le_trans hi_r.le hs_r)
            (prefixVec (cp r.succ) (Nat.le_trans hi_r.le hs_r) xStar) =
            fusedOptVal lam₀ lam l u z (cp r.succ) (Nat.le_trans hi_r.le hs_r) := by
          rw [fusedOptVal_of_pos lam₀ lam l u z hi_pos]
          exact le_antisymm (le_iInf (isMinOn_univ_iff.1 hprev_min')) (iInf_le _ _)
        have hsplit := sepPrefixObj_concatPrefix_split lam₀
          (fun j ↦ coordZeroBox lam (l j) (u j)) z hs_r (i := ⟨cp r.succ, hi_r⟩) hi_pos
          (prefixVec (cp r.succ) (Nat.le_trans hi_r.le hs_r) xStar) (α r)
        rw [fusedPrefixObj_eq_sep, hsplit, ← fusedPrefixObj_eq_sep, hprev_val,
          changepointObj_eq_sep, sepChangepointObj_eq_add_sepBlockObj, fusedOptVal_eq_sep]
        refine add_le_add_right ?_ _; split_ifs <;> simp [hlam₀]
    exact (isMinOn_fusedPrefixObj_congr lam₀ lam l u z _ hsk
      (congrArg cp hcast_eq) xStar).1 hmain

/-- Every output `xStar` of the pruning trace lies in `highOrderProxOp (fusedZeroBoxReg ...) 2 1 z`
for `1 ≤ n`, `0 ≤ lam₀`, `0 ≤ lam`, and `l < 0 < u`. -/
theorem IsPruningTrace.mem_highOrderProxOp {n : ℕ} {lam₀ lam : ℝ}
    (hlam₀ : 0 ≤ lam₀) (hlam : 0 ≤ lam) {l u : EuclideanSpace ℝ (Fin n)}
    (hl : ∀ i : Fin n, l i < 0) (hu : ∀ i : Fin n, 0 < u i) {z : EuclideanSpace ℝ (Fin n)}
    (hn : 1 ≤ n) {m : ℕ} {cp : Fin (m + 1) → ℕ} {α : Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hT : IsPruningTrace lam₀ lam l u z m cp α xStar) :
    xStar ∈ highOrderProxOp (fusedZeroBoxReg lam₀ lam l u) 2 1 z := by
  have hcp0 := hT.1
  have hmin0 := isPruningTrace_prefix_isMin hlam₀ hlam hl hu z hT 0 (hcp0 ▸ hn) (hcp0 ▸ le_rfl)
  have hmin_n : IsMinOn (fusedPrefixObj lam₀ lam l u z n le_rfl) Set.univ xStar := by
    have h1 := (isMinOn_fusedPrefixObj_congr lam₀ lam l u z (hcp0 ▸ le_rfl) le_rfl hcp0 xStar).1
      hmin0
    rwa [prefixVec_self] at h1
  have hacc := coordZeroBox_isSeparableBlockProxAccessible hlam hl hu
  obtain ⟨hbot, htop⟩ := sepOptVal_ne_bot_and_ne_top hlam₀ hacc z n le_rfl
  have hx_val : fusedPrefixObj lam₀ lam l u z n le_rfl xStar =
      fusedOptVal lam₀ lam l u z n le_rfl := by
    rw [fusedOptVal_of_pos lam₀ lam l u z hn le_rfl]
    exact le_antisymm (le_iInf (isMinOn_univ_iff.1 hmin_n)) (iInf_le _ xStar)
  have hmin_prox : IsMinOn (highOrderProxObj (fusedZeroBoxReg lam₀ lam l u) 2 1 z)
      Set.univ xStar := by
    refine isMinOn_univ_iff.2 fun w ↦ ?_
    rw [← fusedPrefixObj_eq_highOrderProxObj, ← fusedPrefixObj_eq_highOrderProxObj]
    exact isMinOn_univ_iff.1 hmin_n w
  exact mem_highOrderProxOp_of_isMinOn
    (by rw [← fusedPrefixObj_eq_highOrderProxObj, hx_val, fusedOptVal_eq_sep]; exact hbot)
    (by rw [← fusedPrefixObj_eq_highOrderProxObj, hx_val, fusedOptVal_eq_sep]; exact htop)
    hmin_prox

/-- Equivalent characterization of single-valuedness of `𝒫₁ g(z)` along a pruning trace:
for `1 ≤ n`, `0 < lam₀`, `0 ≤ lam`, and `l < 0 < u`, `highOrderProxOp (fusedZeroBoxReg ...) 2 1 z`
is a singleton if and only if at every visited `s = cp r.castSucc` both `argmin P_s*` and
`{i | α_s* ∈ ℛ_s^i}` are singletons. -/
theorem IsPruningTrace.singleton_highOrderProxOp_iff {n : ℕ} {lam₀ lam : ℝ}
    (hlam₀ : 0 < lam₀) (hlam : 0 ≤ lam) {l u : EuclideanSpace ℝ (Fin n)}
    (hl : ∀ i : Fin n, l i < 0) (hu : ∀ i : Fin n, 0 < u i) {z : EuclideanSpace ℝ (Fin n)}
    (hn : 1 ≤ n) {m : ℕ} {cp : Fin (m + 1) → ℕ} {α : Fin m → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hT : IsPruningTrace lam₀ lam l u z m cp α xStar) :
    (∃ x₀ : EuclideanSpace ℝ (Fin n),
        highOrderProxOp (fusedZeroBoxReg lam₀ lam l u) 2 1 z = {x₀}) ↔
      ∀ r : Fin m, ∀ (hs : cp r.castSucc ≤ n) (hi : cp r.succ < cp r.castSucc),
        {α' : ℝ | IsMinOn (changepointProfile lam₀ lam l u z (cp r.castSucc) hs) Set.univ α'} =
          {α r} ∧
        {i : Fin (cp r.castSucc) | α r ∈ activeRegion lam₀ lam l u z (cp r.castSucc) hs i} =
          {⟨cp r.succ, hi⟩} := by
  have hxStar_mem := hT.mem_highOrderProxOp hlam₀.le hlam hl hu hn
  obtain ⟨hcp0, hlast, hstep⟩ := hT
  have hacc := coordZeroBox_isSeparableBlockProxAccessible hlam hl hu
  constructor
  · rintro ⟨x₀, hx₀_eq⟩ r hs hi
    have hxStar_eq_x₀ : xStar = x₀ := by rwa [hx₀_eq, Set.mem_singleton_iff] at hxStar_mem
    subst hxStar_eq_x₀
    have hs1 : 1 ≤ cp r.castSucc := by omega
    have huniq_prefix : ∀ y' : EuclideanSpace ℝ (Fin (cp r.castSucc)),
        IsMinOn (fusedPrefixObj lam₀ lam l u z (cp r.castSucc) hs) Set.univ y' →
        y' = prefixVec (cp r.castSucc) hs xStar := by
      intro y' hy'_min
      let xSplice : EuclideanSpace ℝ (Fin n) := concatPrefix hs y'
        (WithLp.toLp 2 fun k : Fin (n - cp r.castSucc) ↦ xStar ⟨cp r.castSucc + k.1, by omega⟩)
      have hsplice_min : ∀ q : ℕ, ∀ hq : q ≤ r.1,
          ∀ (hsk : cp ⟨r.1 - q, by have := r.isLt; omega⟩ ≤ n)
            (_ : cp r.castSucc ≤ cp ⟨r.1 - q, by have := r.isLt; omega⟩),
          IsMinOn (fusedPrefixObj lam₀ lam l u z (cp ⟨r.1 - q, by have := r.isLt; omega⟩) hsk)
            Set.univ (prefixVec (cp ⟨r.1 - q, by have := r.isLt; omega⟩) hsk xSplice) := by
        intro q; induction q with
        | zero =>
          intro _ hsk _
          have hr_eq : (⟨r.1 - 0, by have := r.isLt; omega⟩ : Fin (m + 1)) = r.castSucc :=
            Fin.ext (by simp)
          have hpref : prefixVec (cp r.castSucc) hs xSplice = y' := by
            ext j; rw [prefixVec_apply]; dsimp [xSplice]
            exact concatPrefix_apply_lt hs y' _
              (j := ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) j.isLt
          exact (isMinOn_fusedPrefixObj_congr lam₀ lam l u z hs hsk (congrArg cp hr_eq.symm)
            xSplice).1 (hpref ▸ hy'_min)
        | succ q ih =>
          intro hq hsk _
          let r' : Fin m := ⟨r.1 - (q + 1), by have := r.isLt; omega⟩
          obtain ⟨hs_r', hi_r', hmin_p', hact', hj_r'⟩ := hstep r'
          have hr'_succ : r'.succ = ⟨r.1 - q, by have := r.isLt; omega⟩ :=
            Fin.ext (by dsimp [r']; omega)
          have hr'_cast : r'.castSucc = ⟨r.1 - (q + 1), by have := r.isLt; omega⟩ := Fin.ext rfl
          have hge_succ : cp r.castSucc ≤ cp r'.succ := by
            suffices hmono : ∀ a b : Fin (m + 1), a ≤ b → cp b ≤ cp a from
              hmono r'.succ r.castSucc (Fin.le_iff_val_le_val.2 (by dsimp [r']; omega))
            intro a b hab
            obtain ⟨d, hd⟩ : ∃ d : ℕ, b.1 = a.1 + d := ⟨b.1 - a.1, by
              have := Fin.le_iff_val_le_val.1 hab; omega⟩
            induction d generalizing b with
            | zero => have : b = a := Fin.ext (by omega); subst this; exact le_rfl
            | succ d ihd =>
              let b' : Fin m := ⟨a.1 + d, by have := b.isLt; omega⟩
              have hb_eq : b = b'.succ := Fin.ext (by dsimp [b']; omega)
              obtain ⟨_, hi_b', _⟩ := hstep b'
              exact (hb_eq ▸ hi_b'.le).trans
                (ihd b'.castSucc (Fin.le_iff_val_le_val.2 (by dsimp [b']; omega)) rfl)
          have hpos_succ : 1 ≤ cp r'.succ := hs1.trans hge_succ
          have hp_min' := (profile_and_active_iff_changepointObj_isMin hlam₀.le hlam hl hu z
            (hpos_succ.trans hi_r'.le) hs_r' ⟨cp r'.succ, hi_r'⟩ (α r')).1 ⟨hmin_p', hact'⟩
          have hprev_min := ih (by omega) (hr'_succ ▸ Nat.le_trans hi_r'.le hs_r')
            (hr'_succ ▸ hge_succ)
          have hprev_min' : IsMinOn (fusedPrefixObj lam₀ lam l u z (cp r'.succ)
              (Nat.le_trans hi_r'.le hs_r')) Set.univ
              (prefixVec (cp r'.succ) (Nat.le_trans hi_r'.le hs_r') xSplice) :=
            (isMinOn_fusedPrefixObj_congr lam₀ lam l u z _ _ (congrArg cp hr'_succ.symm)
              xSplice).1 hprev_min
          have hcat_min := ((changepointObj_isMin_iff_concat_isMin hlam₀ hlam hl hu z
            (hpos_succ.trans hi_r'.le) hs_r' ⟨cp r'.succ, hi_r'⟩ (α r')
            (prefixVec (cp r'.succ) (Nat.le_trans hi_r'.le hs_r') xSplice)
            (fun _ ↦ hprev_min')).1 hp_min').1
          have hcat_eq : prefixVec (cp r'.castSucc) hs_r' xSplice =
              concatPrefix hi_r'.le (prefixVec (cp r'.succ) (Nat.le_trans hi_r'.le hs_r') xSplice)
                (α r' • onesVec (cp r'.castSucc - cp r'.succ)) := by
            ext j; by_cases hj : j.1 < cp r'.succ
            · rw [prefixVec_apply, concatPrefix_apply_lt hi_r'.le _ _ hj, prefixVec_apply]
            · have hge : cp r'.succ ≤ j.1 := Nat.not_lt.1 hj
              have hge_r : cp r.castSucc ≤ j.1 := hge_succ.trans hge
              rw [prefixVec_apply, concatPrefix_apply_ge hi_r'.le _ _ hge]
              dsimp [xSplice]
              rw [concatPrefix_apply_ge hs y' _
                (j := ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs_r'⟩) hge_r]
              simp only [onesVec_apply, mul_one]
              change xStar ⟨cp r.castSucc + (j.1 - cp r.castSucc), _⟩ = α r'
              have hj_fin : (⟨cp r.castSucc + (j.1 - cp r.castSucc), by omega⟩ : Fin n) =
                  ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs_r'⟩ := Fin.ext (by dsimp; omega)
              rw [hj_fin]
              exact hj_r' ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs_r'⟩ hge j.isLt
          rw [← hcat_eq] at hcat_min
          exact (isMinOn_fusedPrefixObj_congr lam₀ lam l u z hs_r' hsk
            (congrArg cp hr'_cast) xSplice).1 hcat_min
      have h0_eq : (⟨r.1 - r.1, by have := r.isLt; omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp)
      have hge_n : cp r.castSucc ≤ cp ⟨r.1 - r.1, by have := r.isLt; omega⟩ := by
        rw [h0_eq, hcp0]; exact hs
      have hmin_full := hsplice_min r.1 le_rfl (by rw [h0_eq, hcp0]) hge_n
      have hmin_n : IsMinOn (fusedPrefixObj lam₀ lam l u z n le_rfl) Set.univ xSplice := by
        have h1 := (isMinOn_fusedPrefixObj_congr lam₀ lam l u z _ le_rfl
          (by rw [h0_eq, hcp0]) xSplice).1 hmin_full
        rwa [prefixVec_self] at h1
      have hx_val : fusedPrefixObj lam₀ lam l u z n le_rfl xSplice =
          fusedOptVal lam₀ lam l u z n le_rfl := by
        rw [fusedOptVal_of_pos lam₀ lam l u z hn le_rfl]
        exact le_antisymm (le_iInf (isMinOn_univ_iff.1 hmin_n)) (iInf_le _ xSplice)
      obtain ⟨hbot, htop⟩ := sepOptVal_ne_bot_and_ne_top hlam₀.le hacc z n le_rfl
      have hmem_splice : xSplice ∈ highOrderProxOp (fusedZeroBoxReg lam₀ lam l u) 2 1 z := by
        refine mem_highOrderProxOp_of_isMinOn ?_ ?_ (isMinOn_univ_iff.2 fun w ↦ ?_)
        · rwa [← fusedPrefixObj_eq_highOrderProxObj, hx_val, fusedOptVal_eq_sep]
        · rwa [← fusedPrefixObj_eq_highOrderProxObj, hx_val, fusedOptVal_eq_sep]
        · rw [← fusedPrefixObj_eq_highOrderProxObj, ← fusedPrefixObj_eq_highOrderProxObj]
          exact isMinOn_univ_iff.1 hmin_n w
      rw [hx₀_eq, Set.mem_singleton_iff] at hmem_splice
      ext j
      have : xSplice ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩ =
          xStar ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩ := by rw [hmem_splice]
      rw [prefixVec_apply]; dsimp [xSplice] at this
      rw [concatPrefix_apply_lt hs y' _ (j := ⟨j.1, Nat.lt_of_lt_of_le j.isLt hs⟩) j.isLt] at this
      simpa using this
    obtain ⟨hs_r, hi_r, hmin_r, hact_r, hj_r⟩ := hstep r
    have huniq_pair : ∀ (i' : Fin (cp r.castSucc)) (α' : ℝ),
        IsMinOn (fun q : Fin (cp r.castSucc) × ℝ ↦
          changepointObj lam₀ lam l u z (cp r.castSucc) hs q.1 q.2) Set.univ (i', α') →
        i' = ⟨cp r.succ, hi⟩ ∧ α' = α r := by
      intro i' α' hp'_min
      obtain ⟨v', hv'_min⟩ : ∃ v' : EuclideanSpace ℝ (Fin i'.1),
          ∀ _ : 1 ≤ i'.1, IsMinOn (fusedPrefixObj lam₀ lam l u z i'.1
            (Nat.le_trans i'.isLt.le hs)) Set.univ v' := by
        by_cases hpos' : 1 ≤ i'.1
        · obtain ⟨_, ⟨v', hv', _⟩, _⟩ := fusedOptVal_eq_iInf_changepointObj hlam₀.le hlam hl hu
            z hpos' (Nat.le_trans i'.isLt.le hs)
          exact ⟨v', fun _ ↦ hv'⟩
        · exact ⟨0, fun hp ↦ by omega⟩
      obtain ⟨hy'_min, hy'_jump⟩ :=
        (changepointObj_isMin_iff_concat_isMin hlam₀ hlam hl hu z hs1 hs i' α' v' hv'_min).1 hp'_min
      have hy'_eq := huniq_prefix _ hy'_min
      have hα_eq : α' = α r := by
        have hlast_idx := congrArg (fun w : EuclideanSpace ℝ (Fin (cp r.castSucc)) ↦
          w ⟨cp r.castSucc - 1, by omega⟩) hy'_eq
        have hlhs : concatPrefix i'.isLt.le v' (α' • onesVec (cp r.castSucc - i'.1))
            ⟨cp r.castSucc - 1, by omega⟩ = α' := by
          have hge : i'.1 ≤ (⟨cp r.castSucc - 1, by omega⟩ : Fin (cp r.castSucc)).1 := by
            dsimp; have := i'.isLt; omega
          rw [concatPrefix_apply_ge i'.isLt.le v' _ hge]; simp
        have hrhs : prefixVec (cp r.castSucc) hs xStar ⟨cp r.castSucc - 1, by omega⟩ = α r := by
          rw [prefixVec_apply]
          exact hj_r ⟨cp r.castSucc - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        exact hlhs.symm.trans (hlast_idx.trans hrhs)
      subst hα_eq
      have hr_minP := (profile_and_active_iff_changepointObj_isMin hlam₀.le hlam hl hu z hs1 hs
        ⟨cp r.succ, hi⟩ (α r)).1 ⟨hmin_r, hact_r⟩
      have hr_jump : ∀ h0 : 0 < cp r.succ,
          (prefixVec (cp r.succ) (Nat.le_trans hi.le hs) xStar)
            ⟨cp r.succ - 1, by omega⟩ ≠ α r := by
        intro h0
        have hprev_r := isPruningTrace_prefix_isMin hlam₀.le hlam hl hu z
          ⟨hcp0, hlast, hstep⟩ r.succ h0 (Nat.le_trans hi.le hs)
        exact ((changepointObj_isMin_iff_concat_isMin hlam₀ hlam hl hu z hs1 hs
          ⟨cp r.succ, hi⟩ (α r) (prefixVec (cp r.succ) (Nat.le_trans hi.le hs) xStar)
          (fun _ ↦ hprev_r)).1 hr_minP).2 h0
      refine ⟨Fin.ext ?_, rfl⟩
      dsimp
      by_contra hne_idx; rcases lt_or_gt_of_ne hne_idx with hlt | hgt
      · have hpos_r : 0 < cp r.succ := by omega
        have h_eq := congrArg (fun w : EuclideanSpace ℝ (Fin (cp r.castSucc)) ↦
          w ⟨cp r.succ - 1, by omega⟩) hy'_eq
        have hge_i' : i'.1 ≤ (⟨cp r.succ - 1, by omega⟩ : Fin (cp r.castSucc)).1 := by
          dsimp; omega
        rw [concatPrefix_apply_ge i'.isLt.le v' _ hge_i', prefixVec_apply] at h_eq
        simp only [PiLp.smul_apply, onesVec_apply, smul_eq_mul, mul_one] at h_eq
        have h1 : prefixVec (cp r.succ) (Nat.le_trans hi.le hs) xStar
            ⟨cp r.succ - 1, by omega⟩ = α r := by
          rw [prefixVec_apply]; exact h_eq.symm
        exact hr_jump hpos_r h1
      · have hpos_i' : 0 < i'.1 := by omega
        have h1 : concatPrefix i'.isLt.le v' (α r • onesVec (cp r.castSucc - i'.1))
            ⟨i'.1 - 1, by omega⟩ = α r := by
          rw [hy'_eq, prefixVec_apply]
          exact hj_r ⟨i'.1 - 1, by have := i'.isLt; omega⟩ (by dsimp; omega) (by dsimp; omega)
        have h2 : concatPrefix i'.isLt.le v' (α r • onesVec (cp r.castSucc - i'.1))
            ⟨i'.1 - 1, by omega⟩ = v' ⟨i'.1 - 1, by omega⟩ :=
          concatPrefix_apply_lt i'.isLt.le v' _ (j := ⟨i'.1 - 1, by omega⟩) (by dsimp; omega)
        exact hy'_jump hpos_i' (h2.symm.trans h1)
    constructor
    · ext α'; simp only [Set.mem_singleton_iff]
      refine ⟨fun hmin' ↦ ?_, fun hEq ↦ hEq ▸ hmin_r⟩
      have hne_fin : (Finset.univ : Finset (Fin (cp r.castSucc))).Nonempty :=
        ⟨⟨0, hs1⟩, Finset.mem_univ _⟩
      obtain ⟨i', _, hi'_min⟩ := Finset.exists_min_image Finset.univ
        (fun i ↦ changepointObj lam₀ lam l u z (cp r.castSucc) hs i α') hne_fin
      have hP_prof : changepointObj lam₀ lam l u z (cp r.castSucc) hs i' α' =
          changepointProfile lam₀ lam l u z (cp r.castSucc) hs α' :=
        le_antisymm (le_iInf fun j ↦ hi'_min j (Finset.mem_univ j)) (iInf_le _ i')
      have hp'_min : IsMinOn (fun q : Fin (cp r.castSucc) × ℝ ↦
          changepointObj lam₀ lam l u z (cp r.castSucc) hs q.1 q.2) Set.univ (i', α') := by
        refine isMinOn_univ_iff.2 fun q ↦ ?_; rw [hP_prof]
        exact (isMinOn_univ_iff.1 hmin' q.2).trans (iInf_le _ q.1)
      exact (huniq_pair i' α' hp'_min).2
    · ext i'; simp only [Set.mem_singleton_iff]
      refine ⟨fun hact' ↦ ?_, fun hEq ↦ hEq ▸ hact_r⟩
      have hp'_min := (profile_and_active_iff_changepointObj_isMin hlam₀.le hlam hl hu z hs1 hs
        i' (α r)).1 ⟨hmin_r, hact'⟩
      exact (huniq_pair i' (α r) hp'_min).1
  · intro huniq
    refine ⟨xStar, Set.Subset.antisymm (fun x' hx' ↦ ?_) (Set.singleton_subset_iff.2 hxStar_mem)⟩
    rw [Set.mem_singleton_iff]
    have hmin_n : IsMinOn (fusedPrefixObj lam₀ lam l u z n le_rfl) Set.univ x' := by
      have hm := isMinOn_highOrderProxObj_of_mem_highOrderProxOp hx'
      refine isMinOn_univ_iff.2 fun w ↦ ?_
      rw [fusedPrefixObj_eq_highOrderProxObj, fusedPrefixObj_eq_highOrderProxObj]
      exact isMinOn_univ_iff.1 hm w
    suffices hrec : ∀ k : Fin (m + 1),
        (∀ j : Fin n, cp k ≤ j.1 → x' j = xStar j) ∧
        (∀ (hpos : 1 ≤ cp k) (hsk : cp k ≤ n),
          IsMinOn (fusedPrefixObj lam₀ lam l u z (cp k) hsk) Set.univ (prefixVec (cp k) hsk x')) by
      obtain ⟨hag, _⟩ := hrec (Fin.last m); ext j
      exact hag j (by rw [hlast]; exact Nat.zero_le _)
    intro k; induction k using Fin.induction with
    | zero =>
      refine ⟨fun j hj ↦ by have := j.isLt; rw [hcp0] at hj; omega, fun _ hsk ↦ ?_⟩
      have h1 := (isMinOn_fusedPrefixObj_congr lam₀ lam l u z le_rfl hsk hcp0.symm x').1
        (by rwa [prefixVec_self])
      exact h1
    | succ r ih =>
      obtain ⟨hag_prev, hmin_prev⟩ := ih
      obtain ⟨hs_r, hi_r, _, _, hj_r⟩ := hstep r
      have hs1 : 1 ≤ cp r.castSucc := by omega
      have hy'_min := hmin_prev hs1 hs_r
      let y' := prefixVec (cp r.castSucc) hs_r x'
      obtain ⟨i', hy'_eq, hy'_jump⟩ := exists_last_const_run hs1 y'
      let α' := y' ⟨cp r.castSucc - 1, by omega⟩
      obtain ⟨_, hHs_top, _, _⟩ :=
        exists_isMin_sepPrefixObj_and_sepChangepointObj hlam₀.le hacc z hs1 hs_r
      have hy'_val : fusedPrefixObj lam₀ lam l u z (cp r.castSucc) hs_r y' =
          fusedOptVal lam₀ lam l u z (cp r.castSucc) hs_r := by
        rw [fusedOptVal_of_pos lam₀ lam l u z hs1 hs_r]
        exact le_antisymm (le_iInf (isMinOn_univ_iff.1 hy'_min)) (iInf_le _ y')
      have hp'_and_prev : changepointObj lam₀ lam l u z (cp r.castSucc) hs_r i' α' =
          fusedOptVal lam₀ lam l u z (cp r.castSucc) hs_r ∧
          ∀ (hpos_i' : 1 ≤ i'.1),
            IsMinOn (fusedPrefixObj lam₀ lam l u z i'.1 (Nat.le_trans i'.isLt.le hs_r)) Set.univ
              (prefixVec i'.1 i'.isLt.le y') := by
        by_cases hi'0 : i'.1 = 0
        · refine ⟨?_, fun hp ↦ by omega⟩
          have hi'_eq : i' = ⟨0, hs1⟩ := Fin.ext hi'0
          have hy'_ones : y' = α' • onesVec (cp r.castSucc) := by
            rw [hy'_eq]; exact concatPrefix_zero_smul_onesVec hi'0 _ α'
          rw [hi'_eq, changepointObj_eq_sep, ← sepPrefixObj_smul_onesVec_eq_sepChangepointObj_zero,
            ← fusedPrefixObj_eq_sep, ← hy'_ones, hy'_val, fusedOptVal_eq_sep]
        · have hi'_pos : 0 < i'.1 := by omega
          have hne_jump : (prefixVec i'.1 i'.isLt.le y') ⟨i'.1 - 1, by omega⟩ ≠ α' := by
            rw [prefixVec_apply]; exact hy'_jump hi'_pos
          have hsplit := sepPrefixObj_concatPrefix_split lam₀
            (fun j ↦ coordZeroBox lam (l j) (u j)) z hs_r (i := i') hi'_pos
            (prefixVec i'.1 i'.isLt.le y') α'
          rw [← hy'_eq, ← fusedPrefixObj_eq_sep, hy'_val,
            ite_eq_left_iff.2 (fun h ↦ False.elim (h hne_jump))] at hsplit
          have hv_ge : fusedOptVal lam₀ lam l u z i'.1 (Nat.le_trans i'.isLt.le hs_r) ≤
              fusedPrefixObj lam₀ lam l u z i'.1 (Nat.le_trans i'.isLt.le hs_r)
                (prefixVec i'.1 i'.isLt.le y') := by
            rw [fusedOptVal_of_pos lam₀ lam l u z hi'_pos]; exact iInf_le _ _
          have hHs_le_P : fusedOptVal lam₀ lam l u z (cp r.castSucc) hs_r ≤
              changepointObj lam₀ lam l u z (cp r.castSucc) hs_r i' α' := by
            rw [(fusedOptVal_eq_iInf_changepointObj hlam₀.le hlam hl hu z hs1 hs_r).1]
            exact (iInf_le _ i').trans (iInf_le _ α')
          have hP_le_Hs : changepointObj lam₀ lam l u z (cp r.castSucc) hs_r i' α' ≤
              fusedOptVal lam₀ lam l u z (cp r.castSucc) hs_r := by
            rw [hsplit, changepointObj_eq_sep, sepChangepointObj_eq_add_sepBlockObj,
              ← fusedOptVal_eq_sep, ← fusedPrefixObj_eq_sep]
            exact add_le_add_left (add_le_add_left hv_ge _) _
          have hP_eq := le_antisymm hP_le_Hs hHs_le_P
          refine ⟨hP_eq, fun _ ↦ isMinOn_univ_iff.2 fun w ↦ ?_⟩
          have hw_ge : fusedOptVal lam₀ lam l u z i'.1 (Nat.le_trans i'.isLt.le hs_r) ≤
              fusedPrefixObj lam₀ lam l u z i'.1 (Nat.le_trans i'.isLt.le hs_r) w := by
            rw [fusedOptVal_of_pos lam₀ lam l u z hi'_pos]; exact iInf_le _ w
          refine le_trans ?_ hw_ge
          have hsum_eq : sepPrefixObj lam₀ (fun j ↦ coordZeroBox lam (l j) (u j)) z i'.1
              (Nat.le_trans i'.isLt.le hs_r) (prefixVec i'.1 i'.isLt.le y') +
              (sepBlockObj (fun j ↦ coordZeroBox lam (l j) (u j)) z (cp r.castSucc) hs_r i' α' +
                (lam₀ : EReal)) =
              sepOptVal lam₀ (fun j ↦ coordZeroBox lam (l j) (u j)) z i'.1
                (Nat.le_trans i'.isLt.le hs_r) +
              (sepBlockObj (fun j ↦ coordZeroBox lam (l j) (u j)) z (cp r.castSucc) hs_r i' α' +
                (lam₀ : EReal)) := by
            have := hsplit.symm.trans hP_eq.symm
            rw [changepointObj_eq_sep, sepChangepointObj_eq_add_sepBlockObj] at this
            simpa [add_assoc] using this
          let C_tail := sepBlockObj (fun j ↦ coordZeroBox lam (l j) (u j)) z (cp r.castSucc) hs_r
            i' α' + (lam₀ : EReal)
          change _ + C_tail = _ + C_tail at hsum_eq
          obtain ⟨hHi_bot, _, _, _⟩ :=
            exists_isMin_sepPrefixObj_and_sepChangepointObj hlam₀.le hacc z hi'_pos
              (Nat.le_trans i'.isLt.le hs_r)
          have hC_top : C_tail ≠ ⊤ := fun ht ↦ hHs_top (by
            rw [← fusedOptVal_eq_sep, ← hP_eq, changepointObj_eq_sep,
              sepChangepointObj_eq_add_sepBlockObj, add_assoc]
            change _ + C_tail = ⊤; rw [ht, EReal.add_top_of_ne_bot hHi_bot])
          have hC_bot : C_tail ≠ ⊥ := fun hb ↦ by
            rcases EReal.add_eq_bot_iff.1 hb with hb1 | hb2
            · rw [sepBlockObj_apply] at hb1
              rcases EReal.add_eq_bot_iff.1 hb1 with hb1a | hb1b
              · exact EReal.coe_ne_bot _ hb1a
              · exact ereal_sum_ne_bot _ (fun _ _ ↦ coordZeroBox_ne_bot _ _ _ _) hb1b
            · exact EReal.coe_ne_bot _ hb2
          rw [← EReal.coe_toReal hC_top hC_bot, EReal.add_coe_eq_add_coe_iff] at hsum_eq
          rw [fusedPrefixObj_eq_sep, fusedOptVal_eq_sep]
          exact hsum_eq.le
      have hp'_min : IsMinOn (fun q : Fin (cp r.castSucc) × ℝ ↦
          changepointObj lam₀ lam l u z (cp r.castSucc) hs_r q.1 q.2) Set.univ (i', α') := by
        refine isMinOn_univ_iff.2 fun q ↦ ?_
        rw [hp'_and_prev.1, (fusedOptVal_eq_iInf_changepointObj hlam₀.le hlam hl hu z hs1 hs_r).1]
        exact (iInf_le _ q.1).trans (iInf_le _ q.2)
      obtain ⟨hmin_p', hact'⟩ := (profile_and_active_iff_changepointObj_isMin hlam₀.le hlam hl hu z
        hs1 hs_r i' α').2 hp'_min
      obtain ⟨huniq_α, huniq_i⟩ := huniq r hs_r hi_r
      have hα_eq : α' = α r := Set.mem_singleton_iff.1 (huniq_α ▸ hmin_p')
      rw [hα_eq] at hact'
      have hi'_eq : i' = ⟨cp r.succ, hi_r⟩ := Set.mem_singleton_iff.1 (huniq_i ▸ hact')
      have hi'_val : i'.1 = cp r.succ := congrArg Fin.val hi'_eq
      refine ⟨fun j hj ↦ ?_, fun hpos_succ hsk_succ ↦ ?_⟩
      · by_cases hj_lt : j.1 < cp r.castSucc
        · have hy'_j : x' j = y' ⟨j.1, hj_lt⟩ := by dsimp [y']; rw [prefixVec_apply]
          have hge_i' : i'.1 ≤ (⟨j.1, hj_lt⟩ : Fin (cp r.castSucc)).1 := by dsimp; omega
          rw [hy'_j, hy'_eq, concatPrefix_apply_ge i'.isLt.le _ _ hge_i']
          simp only [PiLp.smul_apply, onesVec_apply, smul_eq_mul, mul_one]
          exact hα_eq.trans (hj_r j hj hj_lt).symm
        · exact hag_prev j (Nat.not_lt.1 hj_lt)
      · have hprev := hp'_and_prev.2 (hi'_val ▸ hpos_succ)
        have hpref_eq : prefixVec i'.1 i'.isLt.le y' =
            prefixVec i'.1 (Nat.le_trans i'.isLt.le hs_r) x' := by
          ext j; rw [prefixVec_apply, prefixVec_apply]; dsimp [y']; rw [prefixVec_apply]
        rw [hpref_eq] at hprev
        exact (isMinOn_fusedPrefixObj_congr lam₀ lam l u z _ hsk_succ hi'_val x').1 hprev

end FusedZeroBoxDP

end Papers.arxiv_2509_05765
