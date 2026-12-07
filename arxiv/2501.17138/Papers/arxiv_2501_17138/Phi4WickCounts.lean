module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovani Peruzzo, "Useful trick to compute
   correlation functions of composite operators", arXiv:2501.17138 (v3),
   https://arxiv.org/abs/2501.17138. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Partition.Finpartition
public import TauCeti.Order.Partition.Pairing
public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Pairing
public import PaperLib.Order.Partition.Pairing
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Combinatorial Wick-Pairing Counts for $\langle O(x) O(y) \rangle_c^S$ in $\lambda\phi^4$

Main declarations: `Phi4Leg0`, `IsConnected0`, `card_filter_isConnected0`, `coeff_lambda0`,
`Phi4Leg1`, `IsDoubleBubble1`, `card_filter_isDoubleBubble1`, `coeff_doubleBubble1`,
`IsTadpoleOnBubble1`, `card_filter_isTadpoleOnBubble1`, `coeff_tadpoleOnBubble1`,
`card_filter_isConnected1`, `Phi4Leg2`, `IsFig4Cross2`, `card_filter_isFig4Cross2`,
`coeff_fig4Cross2`, `IsThreeBubbleChain2`, `card_filter_isThreeBubbleChain2`,
`coeff_threeBubbleChain2`, under standard Lean axioms.
Source: Section 4 (Eqs. (279)–(281), Fig. 4) of `arXiv:2501.17138v3`.
-/

public section

namespace Papers.arxiv_2501_17138

open Finset
open scoped BigOperators Nat

/-! ### 1. Shared Perfect-Matching Combinatorics Helpers -/

private def pmSubtypeEquiv {α : Type*} [Fintype α] [DecidableEq α]
    {Pred : Finpartition (univ : Finset α) → Prop} (hIsP : ∀ {P}, Pred P → P.IsPairing)
    (Qpm : TauCeti.PerfectMatching α → Prop) (hiff : ∀ D, Pred D.toFinpartition ↔ Qpm D) :
    {P : Finpartition (univ : Finset α) // Pred P} ≃ {D : TauCeti.PerfectMatching α // Qpm D} where
  toFun P := ⟨(hIsP P.2).toPerfectMatching, (hiff _).mp
    (by have := P.2; rwa [(hIsP P.2).toFinpartition_toPerfectMatching])⟩
  invFun D := ⟨D.1.toFinpartition, (hiff D.1).mpr D.2⟩
  left_inv P := Subtype.ext (hIsP P.2).toFinpartition_toPerfectMatching
  right_inv D := Subtype.ext D.1.toPerfectMatching_toFinpartition

private lemma mem_part_toFinpartition_ne {α : Type*} [Fintype α] [DecidableEq α]
    (D : TauCeti.PerfectMatching α) {u v : α} (huv : u ≠ v) :
    v ∈ D.toFinpartition.part u ↔ D.val u = v := by
  rw [D.part_toFinpartition, mem_insert, mem_singleton, or_iff_right huv.symm, eq_comm]

private lemma card_exists_disjoint {α ι : Type*} [Finite α] [Fintype ι]
    (P : ι → α → Prop) (hdisj : ∀ i₁ i₂ a, P i₁ a → P i₂ a → i₁ = i₂) :
    Nat.card {a : α // ∃ i : ι, P i a} = ∑ i : ι, Nat.card {a : α // P i a} := by
  classical
  let _ := Fintype.ofFinite α
  let e : {a : α // ∃ i : ι, P i a} ≃ Σ i : ι, {a : α // P i a} :=
    { toFun a := ⟨a.2.choose, a.1, a.2.choose_spec⟩
      invFun p := ⟨p.2.1, p.1, p.2.2⟩
      left_inv _ := Subtype.ext rfl
      right_inv p := by
        rcases p with ⟨i, a, ha⟩
        dsimp only
        have hi : (⟨i, ha⟩ : ∃ j, P j a).choose = i :=
          hdisj _ i a (⟨i, ha⟩ : ∃ j, P j a).choose_spec ha
        have hP : (fun x : α ↦ P (⟨i, ha⟩ : ∃ j, P j a).choose x) = fun x ↦ P i x := by
          funext x; rw [hi]
        exact Sigma.ext hi ((Subtype.heq_iff_coe_eq (fun x ↦ iff_of_eq (congrFun hP x))).mpr rfl) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp_rw [← Nat.card_eq_fintype_card]

private def bipartitePM {α β : Type*} (σ : α ≃ β) : TauCeti.PerfectMatching (α ⊕ β) :=
  TauCeti.PerfectMatching.ofInvolutive
    (f := fun u : α ⊕ β ↦ match u with | .inl a => .inr (σ a) | .inr b => .inl (σ.symm b))
    (fun u ↦ by cases u <;> simp) (fun u ↦ by cases u <;> simp)

private lemma bipartitePM_apply {α β : Type*} (σ : α ≃ β) (u : α ⊕ β) :
    (bipartitePM σ).val u =
      match u with | .inl a => .inr (σ a) | .inr b => .inl (σ.symm b) :=
  TauCeti.PerfectMatching.ofInvolutive_apply _ _ u

private lemma card_pm_bipartite {α β : Type*} [Fintype α] [Fintype β]
    (hc : Fintype.card α = Fintype.card β) :
    Nat.card {D : TauCeti.PerfectMatching (α ⊕ β) //
      ∀ a₁ a₂ : α, D.val (.inl a₁) ≠ .inl a₂} = Nat.factorial (Fintype.card α) := by
  classical
  have hbij : ∀ D : {D : TauCeti.PerfectMatching (α ⊕ β) //
      ∀ a₁ a₂ : α, D.val (.inl a₁) ≠ .inl a₂}, ∀ a : α, ∃ b : β, D.1.val (.inl a) = .inr b :=
    fun D a ↦ match h : D.1.val (.inl a) with
      | .inl a' => absurd h (D.2 a a') | .inr b => ⟨b, rfl⟩
  let toEquiv (D : {D : TauCeti.PerfectMatching (α ⊕ β) //
      ∀ a₁ a₂ : α, D.val (.inl a₁) ≠ .inl a₂}) : α ≃ β :=
    let g := fun a ↦ (hbij D a).choose
    have hinj : Function.Injective g := fun a₁ a₂ h ↦ Sum.inl.inj <| D.1.val.injective <|
      (hbij D a₁).choose_spec.trans (congrArg Sum.inr h |>.trans (hbij D a₂).choose_spec.symm)
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hinj, hc⟩)
  let e : {D : TauCeti.PerfectMatching (α ⊕ β) //
      ∀ a₁ a₂ : α, D.val (.inl a₁) ≠ .inl a₂} ≃ (α ≃ β) :=
    { toFun := toEquiv
      invFun σ := ⟨bipartitePM σ, fun a₁ a₂ ↦ by rw [bipartitePM_apply]; simp⟩
      left_inv D := Subtype.ext <| Subtype.ext <| Equiv.ext fun u ↦ by
        rw [bipartitePM_apply]
        rcases u with a | b
        · exact (hbij D a).choose_spec.symm
        · set a := (toEquiv D).symm b
          have ha : toEquiv D a = b := (toEquiv D).apply_symm_apply b
          have hspec : D.1.val (.inl a) = .inr b := ha ▸ (hbij D a).choose_spec
          exact (D.1.apply_eq_of_apply_eq hspec).symm
      right_inv σ := Equiv.ext fun a ↦ by
        have hs : (bipartitePM σ).val (.inl a) = .inr (σ a) := by rw [bipartitePM_apply]
        have h := (hbij ⟨bipartitePM σ, fun a₁ a₂ ↦ by rw [bipartitePM_apply]; simp⟩ a).choose_spec
        exact Sum.inr.inj (h.symm.trans hs) }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_congr (Equiv.equivCongr
    (Equiv.refl α) (Fintype.equivOfCardEq hc).symm), Fintype.card_perm]

private abbrev Perm4Lt := {σ : Equiv.Perm (Fin 4) // σ 2 < σ 3}

private lemma card_perm4Lt : Fintype.card Perm4Lt = 12 := by
  classical
  let s : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) := fun σ ↦ (Equiv.swap (2 : Fin 4) 3).trans σ
  let e : Equiv.Perm (Fin 4) ≃ Perm4Lt ⊕ Perm4Lt :=
    { toFun σ := if h : σ 2 < σ 3 then .inl ⟨σ, h⟩
        else .inr ⟨s σ, lt_of_le_of_ne (not_lt.mp h) (σ.injective.ne (by decide)).symm⟩
      invFun u := u.elim (fun σ ↦ σ.1) (fun σ ↦ s σ.1)
      left_inv σ := by
        dsimp only; split_ifs
        · rfl
        · ext i; fin_cases i <;> rfl
      right_inv u := by
        rcases u with ⟨σ, h⟩ | ⟨σ, h⟩
        · simp [h]
        · have hn : ¬ (s σ) 2 < (s σ) 3 := by
            simp only [s, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
            exact not_lt.mpr h.le
          dsimp only; split_ifs with h'
          · exact absurd h' hn
          · exact congrArg Sum.inr (Subtype.ext (by ext i; fin_cases i <;> rfl)) }
  have hc := Fintype.card_congr e
  rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_sum] at hc
  norm_num [Nat.factorial] at hc; omega

private lemma perm4_exists (a₀ a₁ : Fin 4) (h : a₀ ≠ a₁) :
    ∃ σ : Perm4Lt, σ.1 0 = a₀ ∧ σ.1 1 = a₁ := by
  let τ₁ := Equiv.swap (0 : Fin 4) a₀
  have h1 : τ₁.symm a₁ ≠ 0 := fun hz ↦ h (by
    have h' := congrArg τ₁ hz
    rw [Equiv.apply_symm_apply, Equiv.swap_apply_left] at h'
    exact h'.symm)
  let τ := (Equiv.swap (1 : Fin 4) (τ₁.symm a₁)).trans τ₁
  have hτ0 : τ 0 = a₀ := by
    rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) h1.symm,
      Equiv.swap_apply_left]
  have hτ1 : τ 1 = a₁ := by simp [τ, τ₁]
  have hs0 : (Equiv.swap (2 : Fin 4) 3) 0 = 0 := by decide
  have hs1 : (Equiv.swap (2 : Fin 4) 3) 1 = 1 := by decide
  by_cases hlt : τ 2 < τ 3
  · exact ⟨⟨τ, hlt⟩, hτ0, hτ1⟩
  · refine ⟨⟨(Equiv.swap (2 : Fin 4) 3).trans τ,
      lt_of_le_of_ne (not_lt.mp hlt) (τ.injective.ne (by decide)).symm⟩, ?_, ?_⟩
    · simp [hs0, hτ0]
    · simp [hs1, hτ1]

private lemma perm4_unique {σ₁ σ₂ : Perm4Lt} (h0 : σ₁.1 0 = σ₂.1 0) (h1 : σ₁.1 1 = σ₂.1 1) :
    σ₁ = σ₂ := by
  have hk : ∀ k : Fin 4, σ₁.1 k = σ₂.1 k := by
    have h2 : σ₁.1 2 = σ₂.1 2 := by
      rcases h : σ₂.1.symm (σ₁.1 2) with ⟨k, hk⟩
      have heq : σ₁.1 2 = σ₂.1 ⟨k, hk⟩ := (Equiv.symm_apply_eq _).mp h
      interval_cases k
      · exact absurd (σ₁.1.injective (heq.trans h0.symm)) (by decide)
      · exact absurd (σ₁.1.injective (heq.trans h1.symm)) (by decide)
      · exact heq
      · rcases h' : σ₂.1.symm (σ₁.1 3) with ⟨m, hm⟩
        have heq' : σ₁.1 3 = σ₂.1 ⟨m, hm⟩ := (Equiv.symm_apply_eq _).mp h'
        interval_cases m
        · exact absurd (σ₁.1.injective (heq'.trans h0.symm)) (by decide)
        · exact absurd (σ₁.1.injective (heq'.trans h1.symm)) (by decide)
        · have h23 : σ₂.1 ⟨3, hk⟩ < σ₂.1 ⟨2, hm⟩ := by rw [← heq, ← heq']; exact σ₁.2
          exact absurd (lt_trans σ₂.2 h23) (lt_irrefl _)
        · exact absurd (σ₁.1.injective (heq.trans heq'.symm)) (by decide)
    have h3 : σ₁.1 3 = σ₂.1 3 := by
      rcases h' : σ₂.1.symm (σ₁.1 3) with ⟨m, hm⟩
      have heq' : σ₁.1 3 = σ₂.1 ⟨m, hm⟩ := (Equiv.symm_apply_eq _).mp h'
      interval_cases m
      · exact absurd (σ₁.1.injective (heq'.trans h0.symm)) (by decide)
      · exact absurd (σ₁.1.injective (heq'.trans h1.symm)) (by decide)
      · exact absurd (σ₁.1.injective (heq'.trans h2.symm)) (by decide)
      · exact heq'
    intro k; fin_cases k <;> assumption
  exact Subtype.ext (Equiv.ext hk)

private lemma fin2_sub_ne (i : Fin 2) : 1 - i ≠ i := by fin_cases i <;> decide
private lemma fin2_sub_sub (i : Fin 2) : 1 - (1 - i) = i := by fin_cases i <;> decide
private lemma fin2_add_one_eq_one_sub (i : Fin 2) : i + 1 = 1 - i := by fin_cases i <;> decide
private lemma fin2_eq_or_sub {x i : Fin 2} (h : x ≠ i) : x = 1 - i := by
  fin_cases x <;> fin_cases i <;> simp_all
private def fin2To4 : Fin 2 → Fin 4 | 0 => 0 | 1 => 1

/-! ### 2. Orders `λ⁰` and `λ¹`: Bubble, Double-Bubble, and Tadpole-on-Bubble -/

/-- Half-edges at order `λ⁰`: `x₀, x₁` and `y₀, y₁`. -/
abbrev Phi4Leg0 := Fin 2 ⊕ Fin 2

/-- Connected pairing predicate at order `λ⁰`: every `x`-leg pairs with a `y`-leg. -/
def IsConnected0 (P : Finpartition (univ : Finset Phi4Leg0)) : Prop :=
  P.IsPairing ∧ ∀ i : Fin 2, ∃ j : Fin 2, Sum.inr j ∈ P.part (Sum.inl i)
theorem isConnected0_def : IsConnected0 = fun P : Finpartition (univ : Finset Phi4Leg0) ↦
    P.IsPairing ∧ ∀ i : Fin 2, ∃ j : Fin 2, Sum.inr j ∈ P.part (Sum.inl i) := by
  funext P; rw [IsConnected0]
@[simp] theorem isConnected0_iff (P : Finpartition (univ : Finset Phi4Leg0)) :
    IsConnected0 P ↔ P.IsPairing ∧ ∀ i : Fin 2, ∃ j : Fin 2, Sum.inr j ∈ P.part (Sum.inl i) := by
  rw [IsConnected0]
noncomputable instance instDecidablePredIsConnected0 : DecidablePred IsConnected0 := by
  classical exact inferInstance

theorem card_filter_isPairing_leg0 :
    #(univ.filter fun P : Finpartition (univ : Finset Phi4Leg0) ↦ P.IsPairing) = 3 := by
  rw [Finpartition.card_filter_isPairing_univ]; decide

/-- Exact connected pairing count at order `λ⁰` is `2` (prefactor `2 / 4 = 1 / 2`). -/
theorem card_filter_isConnected0 :
    #(univ.filter fun P : Finpartition (univ : Finset Phi4Leg0) ↦ IsConnected0 P) = 2 := by
  classical
  let Qpm (D : TauCeti.PerfectMatching Phi4Leg0) : Prop :=
    ∀ i₁ i₂ : Fin 2, D.val (.inl i₁) ≠ .inl i₂
  let ePM := pmSubtypeEquiv (Pred := IsConnected0) (fun h ↦ h.1) Qpm fun D ↦ by
    have hxy : ∀ i j : Fin 2, Sum.inr j ∈ D.toFinpartition.part (Sum.inl i) ↔
        D.val (.inl i) = .inr j := fun i j ↦ mem_part_toFinpartition_ne D (by simp)
    simp only [isConnected0_iff, D.isPairing_toFinpartition, true_and, hxy, Qpm]
    constructor
    · intro h i₁ i₂ he
      rcases h i₁ with ⟨j, hj⟩; rw [he] at hj; cases hj
    · intro h i
      cases hD : D.val (.inl i) with
      | inl i' => exact absurd hD (h i i')
      | inr j => exact ⟨j, rfl⟩
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr ePM,
    card_pm_bipartite rfl]
  decide

/-- Prefactor `2 / (2! · 2!) = 1 / 2` of the one-loop `λ⁰` bubble diagram. -/
theorem coeff_lambda0 :
    (#(univ.filter fun P : Finpartition (univ : Finset Phi4Leg0) ↦ IsConnected0 P) : ℝ) /
      (Nat.factorial 2 * Nat.factorial 2) = 1 / 2 := by
  rw [card_filter_isConnected0]; norm_num [Nat.factorial]

/-- Half-edges at order `λ¹`: `x : Fin 2`, `y : Fin 2`, `z : Fin 4` (`8` total). -/
abbrev Phi4Leg1 := Fin 2 ⊕ Fin 2 ⊕ Fin 4
/-- Half-edge `i` of `O(x)` at order `λ¹`. -/
def xLeg1 (i : Fin 2) : Phi4Leg1 := Sum.inl i
/-- Half-edge `j` of `O(y)` at order `λ¹`. -/
def yLeg1 (j : Fin 2) : Phi4Leg1 := Sum.inr (Sum.inl j)
/-- Half-edge `a` of the `φ⁴(z)` interaction vertex at order `λ¹`. -/
def zLeg1 (a : Fin 4) : Phi4Leg1 := Sum.inr (Sum.inr a)
@[simp] theorem xLeg1_apply (i : Fin 2) : xLeg1 i = Sum.inl i := by rw [xLeg1]
@[simp] theorem yLeg1_apply (j : Fin 2) : yLeg1 j = Sum.inr (Sum.inl j) := by rw [yLeg1]
@[simp] theorem zLeg1_apply (a : Fin 4) : zLeg1 a = Sum.inr (Sum.inr a) := by rw [zLeg1]
private lemma zLeg1_inj {a b : Fin 4} (h : zLeg1 a = zLeg1 b) : a = b :=
  Sum.inr.inj (Sum.inr.inj h)

theorem card_filter_isPairing_leg1 :
    #(univ.filter fun P : Finpartition (univ : Finset Phi4Leg1) ↦ P.IsPairing) = 105 := by
  rw [Finpartition.card_filter_isPairing_univ]; decide

/-- Double-bubble predicate at order `λ¹`: both `x`-legs and both `y`-legs pair with `z`-legs. -/
def IsDoubleBubble1 (P : Finpartition (univ : Finset Phi4Leg1)) : Prop :=
  P.IsPairing ∧ (∀ i : Fin 2, ∃ a : Fin 4, zLeg1 a ∈ P.part (xLeg1 i)) ∧
    (∀ j : Fin 2, ∃ b : Fin 4, zLeg1 b ∈ P.part (yLeg1 j))
theorem isDoubleBubble1_def : IsDoubleBubble1 = fun P : Finpartition (univ : Finset Phi4Leg1) ↦
    P.IsPairing ∧ (∀ i : Fin 2, ∃ a : Fin 4, zLeg1 a ∈ P.part (xLeg1 i)) ∧
      (∀ j : Fin 2, ∃ b : Fin 4, zLeg1 b ∈ P.part (yLeg1 j)) := by
  funext P; rw [IsDoubleBubble1]
@[simp] theorem isDoubleBubble1_iff (P : Finpartition (univ : Finset Phi4Leg1)) :
    IsDoubleBubble1 P ↔ P.IsPairing ∧ (∀ i : Fin 2, ∃ a : Fin 4, zLeg1 a ∈ P.part (xLeg1 i)) ∧
      (∀ j : Fin 2, ∃ b : Fin 4, zLeg1 b ∈ P.part (yLeg1 j)) := by rw [IsDoubleBubble1]
noncomputable instance instDecidablePredIsDoubleBubble1 : DecidablePred IsDoubleBubble1 := by
  classical exact inferInstance

/-- Exact double-bubble pairing count at order `λ¹` is `24` (coeff `-λ * 24 / 96 = -λ / 4`). -/
theorem card_filter_isDoubleBubble1 :
    #(univ.filter fun P : Finpartition (univ : Finset Phi4Leg1) ↦ IsDoubleBubble1 P) = 24 := by
  classical
  let Qpm (D : TauCeti.PerfectMatching Phi4Leg1) : Prop :=
    (∀ i : Fin 2, ∃ a : Fin 4, D.val (xLeg1 i) = zLeg1 a) ∧
      (∀ j : Fin 2, ∃ b : Fin 4, D.val (yLeg1 j) = zLeg1 b)
  let Q2 (E : TauCeti.PerfectMatching ((Fin 2 ⊕ Fin 2) ⊕ Fin 4)) : Prop :=
    ∀ s₁ s₂ : Fin 2 ⊕ Fin 2, E.val (.inl s₁) ≠ .inl s₂
  let eL : Phi4Leg1 ≃ (Fin 2 ⊕ Fin 2) ⊕ Fin 4 := (Equiv.sumAssoc (Fin 2) (Fin 2) (Fin 4)).symm
  let ePM := pmSubtypeEquiv (Pred := IsDoubleBubble1) (fun h ↦ h.1) Qpm fun D ↦ by
    have hxz : ∀ i a, zLeg1 a ∈ D.toFinpartition.part (xLeg1 i) ↔ D.val (xLeg1 i) = zLeg1 a :=
      fun i a ↦ mem_part_toFinpartition_ne D (by simp)
    have hyz : ∀ j b, zLeg1 b ∈ D.toFinpartition.part (yLeg1 j) ↔ D.val (yLeg1 j) = zLeg1 b :=
      fun j b ↦ mem_part_toFinpartition_ne D (by simp)
    simp only [isDoubleBubble1_iff, D.isPairing_toFinpartition, true_and, hxz, hyz, Qpm]
  let xy : Fin 2 ⊕ Fin 2 → Phi4Leg1 := Sum.elim xLeg1 yLeg1
  have hxy : ∀ s, eL (xy s) = .inl s := fun s ↦ by cases s <;> rfl
  let eC : {D // Qpm D} ≃ {E // Q2 E} :=
    Equiv.subtypeEquiv (TauCeti.PerfectMatching.congr eL) fun D ↦ by
      have hD : ∀ s, (TauCeti.PerfectMatching.congr eL D).val (.inl s) = eL (D.val (xy s)) :=
        fun s ↦ by
          rw [TauCeti.PerfectMatching.congr_val_apply, (Equiv.symm_apply_eq eL).mpr (hxy s).symm]
      refine ⟨fun ⟨h1, h2⟩ s₁ s₂ he ↦ ?_, fun h ↦ ⟨fun i ↦ ?_, fun j ↦ ?_⟩⟩
      · have hs : ∃ a, D.val (xy s₁) = zLeg1 a := by
          rcases s₁ with i | j
          · exact h1 i
          · exact h2 j
        rcases hs with ⟨a, ha⟩; rw [hD, ha] at he; cases he
      · rcases hv : (TauCeti.PerfectMatching.congr eL D).val (.inl (.inl i)) with s' | a
        · exact absurd hv (h (.inl i) s')
        · refine ⟨a, eL.injective ?_⟩
          have hDi : (TauCeti.PerfectMatching.congr eL D).val (.inl (.inl i)) =
              eL (D.val (xLeg1 i)) := hD (.inl i)
          rw [← hDi, hv]; rfl
      · rcases hv : (TauCeti.PerfectMatching.congr eL D).val (.inl (.inr j)) with s' | b
        · exact absurd hv (h (.inr j) s')
        · refine ⟨b, eL.injective ?_⟩
          have hDj : (TauCeti.PerfectMatching.congr eL D).val (.inl (.inr j)) =
              eL (D.val (yLeg1 j)) := hD (.inr j)
          rw [← hDj, hv]; rfl
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr (ePM.trans eC),
    card_pm_bipartite (by simp)]
  decide

/-- Double-bubble prefactor `-λ * 24 / (2! · 2! · 4!) = -λ / 4`. -/
theorem coeff_doubleBubble1 (lam : ℝ) :
    -lam * ((#(univ.filter fun P : Finpartition (univ : Finset Phi4Leg1) ↦
      IsDoubleBubble1 P) : ℝ) / (Nat.factorial 2 * Nat.factorial 2 * Nat.factorial 4)) =
      -lam / 4 := by
  rw [card_filter_isDoubleBubble1]; norm_num [Nat.factorial]; ring

/-- Tadpole-on-bubble predicate at order `λ¹`: one `x`-leg hits a `y`-leg, the other a `z`-leg. -/
def IsTadpoleOnBubble1 (P : Finpartition (univ : Finset Phi4Leg1)) : Prop :=
  P.IsPairing ∧ (∃ i j : Fin 2, yLeg1 j ∈ P.part (xLeg1 i)) ∧
    (∃ i : Fin 2, ∃ a : Fin 4, zLeg1 a ∈ P.part (xLeg1 i))
theorem isTadpoleOnBubble1_def : IsTadpoleOnBubble1 =
    fun P : Finpartition (univ : Finset Phi4Leg1) ↦ P.IsPairing ∧
      (∃ i j : Fin 2, yLeg1 j ∈ P.part (xLeg1 i)) ∧
      (∃ i : Fin 2, ∃ a : Fin 4, zLeg1 a ∈ P.part (xLeg1 i)) := by
  funext P; rw [IsTadpoleOnBubble1]
@[simp] theorem isTadpoleOnBubble1_iff (P : Finpartition (univ : Finset Phi4Leg1)) :
    IsTadpoleOnBubble1 P ↔ P.IsPairing ∧ (∃ i j : Fin 2, yLeg1 j ∈ P.part (xLeg1 i)) ∧
      (∃ i : Fin 2, ∃ a : Fin 4, zLeg1 a ∈ P.part (xLeg1 i)) := by rw [IsTadpoleOnBubble1]
noncomputable instance instDecidablePredIsTadpoleOnBubble1 :
    DecidablePred IsTadpoleOnBubble1 := by classical exact inferInstance

private def tadpolePred (D : TauCeti.PerfectMatching Phi4Leg1) : Prop :=
  (∃ i j : Fin 2, D.val (xLeg1 i) = yLeg1 j) ∧
    (∃ i : Fin 2, ∃ a : Fin 4, D.val (xLeg1 i) = zLeg1 a)

private def tadpoleBaseFn : Phi4Leg1 → Phi4Leg1
  | .inl 0 => .inr (.inl 0) | .inl 1 => .inr (.inr 0)
  | .inr (.inl 0) => .inl 0 | .inr (.inl 1) => .inr (.inr 1)
  | .inr (.inr 0) => .inl 1 | .inr (.inr 1) => .inr (.inl 1)
  | .inr (.inr 2) => .inr (.inr 3) | .inr (.inr 3) => .inr (.inr 2)

private def tadpoleBaseM : TauCeti.PerfectMatching Phi4Leg1 :=
  TauCeti.PerfectMatching.ofInvolutive (f := tadpoleBaseFn)
    (fun u ↦ by rcases u with i | j | a <;> [fin_cases i; fin_cases j; fin_cases a] <;> rfl)
    (fun u ↦ by rcases u with i | j | a <;> [fin_cases i; fin_cases j; fin_cases a] <;>
      simp [tadpoleBaseFn])

private lemma tadpoleBaseM_apply (u : Phi4Leg1) : tadpoleBaseM.val u = tadpoleBaseFn u :=
  TauCeti.PerfectMatching.ofInvolutive_apply _ _ u

private def tadpoleMkE (i j : Fin 2) (σ : Perm4Lt) : Phi4Leg1 ≃ Phi4Leg1 :=
  Equiv.sumCongr (Equiv.addLeft i) (Equiv.sumCongr (Equiv.addLeft j) σ.1)

private def tadpoleMkM (k : Fin 2 × Fin 2 × Perm4Lt) : TauCeti.PerfectMatching Phi4Leg1 :=
  TauCeti.PerfectMatching.congr (tadpoleMkE k.1 k.2.1 k.2.2) tadpoleBaseM

private lemma tadpoleMkE_inl (i j : Fin 2) (σ : Perm4Lt) (x : Fin 2) :
    tadpoleMkE i j σ (.inl x) = xLeg1 (i + x) := rfl
private lemma tadpoleMkE_y (i j : Fin 2) (σ : Perm4Lt) (y : Fin 2) :
    tadpoleMkE i j σ (.inr (.inl y)) = yLeg1 (j + y) := rfl
private lemma tadpoleMkE_z (i j : Fin 2) (σ : Perm4Lt) (a : Fin 4) :
    tadpoleMkE i j σ (.inr (.inr a)) = zLeg1 (σ.1 a) := rfl

private lemma tadpole_hyz_of (D : TauCeti.PerfectMatching Phi4Leg1) {i j : Fin 2} {a : Fin 4}
    (hij : D.val (xLeg1 i) = yLeg1 j) (ha : D.val (xLeg1 (1 - i)) = zLeg1 a) :
    ∃ b : Fin 4, D.val (yLeg1 (1 - j)) = zLeg1 b := by
  rcases hw : D.val (yLeg1 (1 - j)) with i₀ | j₀ | b
  · rcases eq_or_ne i₀ i with rfl | hne
    · exact absurd (Sum.inl.inj (Sum.inr.inj ((D.apply_eq_of_apply_eq hw).symm.trans hij)))
        (fin2_sub_ne j)
    · exact absurd ((D.apply_eq_of_apply_eq hw).symm.trans (fin2_eq_or_sub hne ▸ ha)) (by simp)
  · have hj0 : j₀ = j :=
      (fin2_eq_or_sub fun h0 ↦ D.apply_ne _ (hw.trans (congrArg yLeg1 h0))).trans (fin2_sub_sub j)
    have hD1 : D.val (yLeg1 j₀) = yLeg1 (1 - j) := D.apply_eq_of_apply_eq hw
    have hD2 : D.val (yLeg1 j) = xLeg1 i := D.apply_eq_of_apply_eq hij
    rw [hj0, hD2] at hD1
    cases hD1
  · exact ⟨b, rfl⟩

private lemma tadpole_hi' (D : {D : TauCeti.PerfectMatching Phi4Leg1 // tadpolePred D}) :
    D.2.2.choose = 1 - D.2.1.choose := fin2_eq_or_sub fun h0 ↦ by
  have hij := D.2.1.choose_spec.choose_spec
  generalize D.2.2.choose_spec.choose = a, D.2.2.choose_spec.choose_spec = hia
  rw [h0] at hia; have hc := hij.symm.trans hia; cases hc

private lemma tadpole_ha (D : {D : TauCeti.PerfectMatching Phi4Leg1 // tadpolePred D}) :
    D.1.val (xLeg1 (1 - D.2.1.choose)) = zLeg1 D.2.2.choose_spec.choose :=
  tadpole_hi' D ▸ D.2.2.choose_spec.choose_spec

private lemma tadpoleToFun_hab (D : {D : TauCeti.PerfectMatching Phi4Leg1 // tadpolePred D}) :
    D.2.2.choose_spec.choose ≠
      (tadpole_hyz_of D.1 D.2.1.choose_spec.choose_spec (tadpole_ha D)).choose := fun h0 ↦
  absurd (D.1.val.injective ((tadpole_ha D).trans (congrArg zLeg1 h0 |>.trans
    (tadpole_hyz_of D.1 D.2.1.choose_spec.choose_spec (tadpole_ha D)).choose_spec.symm))) (by simp)

private noncomputable def tadpoleToFun_σ
    (D : {D : TauCeti.PerfectMatching Phi4Leg1 // tadpolePred D}) : Perm4Lt :=
  (perm4_exists D.2.2.choose_spec.choose
    (tadpole_hyz_of D.1 D.2.1.choose_spec.choose_spec (tadpole_ha D)).choose
    (tadpoleToFun_hab D)).choose

private lemma tadpoleToFun_σ_apply0
    (D : {D : TauCeti.PerfectMatching Phi4Leg1 // tadpolePred D}) :
    (tadpoleToFun_σ D).1 0 = D.2.2.choose_spec.choose :=
  (perm4_exists _ _ (tadpoleToFun_hab D)).choose_spec.1

private lemma tadpoleToFun_σ_apply1
    (D : {D : TauCeti.PerfectMatching Phi4Leg1 // tadpolePred D}) :
    D.1.val (yLeg1 (1 - D.2.1.choose_spec.choose)) = zLeg1 ((tadpoleToFun_σ D).1 1) := by
  dsimp only [tadpoleToFun_σ]
  rw [(perm4_exists _ _ (tadpoleToFun_hab D)).choose_spec.2]
  exact (tadpole_hyz_of D.1 D.2.1.choose_spec.choose_spec (tadpole_ha D)).choose_spec

private noncomputable def tadpoleToFun
    (D : {D : TauCeti.PerfectMatching Phi4Leg1 // tadpolePred D}) :
    Fin 2 × Fin 2 × Perm4Lt :=
  (D.2.1.choose, D.2.1.choose_spec.choose, tadpoleToFun_σ D)

private def tadpoleInvFun (k : Fin 2 × Fin 2 × Perm4Lt) :
    {D : TauCeti.PerfectMatching Phi4Leg1 // tadpolePred D} :=
  ⟨tadpoleMkM k,
    ⟨k.1, k.2.1, by
      have hcv := TauCeti.PerfectMatching.congr_val_apply_apply
        (tadpoleMkE k.1 k.2.1 k.2.2) tadpoleBaseM (.inl 0)
      rw [tadpoleBaseM_apply] at hcv
      simpa [tadpoleMkM, tadpoleMkE_inl, tadpoleMkE_y, tadpoleBaseFn] using hcv⟩,
    ⟨1 - k.1, k.2.2.1 0, by
      have hcv := TauCeti.PerfectMatching.congr_val_apply_apply
        (tadpoleMkE k.1 k.2.1 k.2.2) tadpoleBaseM (.inl 1)
      rw [tadpoleBaseM_apply] at hcv
      simpa [tadpoleMkM, tadpoleMkE_inl, tadpoleMkE_z, fin2_add_one_eq_one_sub, tadpoleBaseFn]
        using hcv⟩⟩

private lemma tadpole_left_inv (D : {D : TauCeti.PerfectMatching Phi4Leg1 // tadpolePred D}) :
    tadpoleInvFun (tadpoleToFun D) = D := by
  apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro u
  dsimp only [tadpoleInvFun, tadpoleToFun]
  set i := D.2.1.choose; set j := D.2.1.choose_spec.choose; set a := D.2.2.choose_spec.choose
  have hij : D.1.val (xLeg1 i) = yLeg1 j := D.2.1.choose_spec.choose_spec
  have ha : D.1.val (xLeg1 (1 - i)) = zLeg1 a := tadpole_ha D
  set b := (tadpole_hyz_of D.1 hij ha).choose
  have hb : D.1.val (yLeg1 (1 - j)) = zLeg1 b := (tadpole_hyz_of D.1 hij ha).choose_spec
  set σ := tadpoleToFun_σ D
  have hσ0 : σ.1 0 = a := tadpoleToFun_σ_apply0 D
  have hσ1 : σ.1 1 = b := zLeg1_inj ((tadpoleToFun_σ_apply1 D).symm.trans hb)
  have hz2 : D.1.val (zLeg1 (σ.1 2)) = zLeg1 (σ.1 3) := by
    rcases hv : D.1.val (zLeg1 (σ.1 2)) with i₀ | j₀ | c
    · rcases eq_or_ne i₀ i with rfl | hne
      · exact absurd ((D.1.apply_eq_of_apply_eq hv).symm.trans hij) (by simp)
      · have hi0 : i₀ = 1 - i := fin2_eq_or_sub hne
        have hinj := zLeg1_inj (ha.symm.trans (hi0 ▸ D.1.apply_eq_of_apply_eq hv))
        rw [← hσ0] at hinj
        exact absurd (σ.1.injective hinj) (by decide)
    · rcases eq_or_ne j₀ j with rfl | hne
      · exact absurd ((D.1.apply_eq_of_apply_eq hv).symm.trans
          (D.1.apply_eq_of_apply_eq hij)) (by simp)
      · have hj0 : j₀ = 1 - j := fin2_eq_or_sub hne
        have hinj := zLeg1_inj (hb.symm.trans (hj0 ▸ D.1.apply_eq_of_apply_eq hv))
        rw [← hσ1] at hinj
        exact absurd (σ.1.injective hinj) (by decide)
    · rcases hc : σ.1.symm c with ⟨m, hm⟩
      have hcm : c = σ.1 ⟨m, hm⟩ := (Equiv.symm_apply_eq _).mp hc
      interval_cases m
      · cases (D.1.val.injective ((hv.trans (congrArg zLeg1 (hcm.trans hσ0))).trans ha.symm))
      · cases (D.1.val.injective ((hv.trans (congrArg zLeg1 (hcm.trans hσ1))).trans hb.symm))
      · exact absurd (hv.trans (by rw [hcm]; rfl)) (D.1.apply_ne _)
      · rw [hcm]; rfl
  set v := (tadpoleMkE i j σ).symm u
  rw [show u = tadpoleMkE i j σ v from ((tadpoleMkE i j σ).apply_symm_apply u).symm,
    show (tadpoleMkM (i, j, σ)).val (tadpoleMkE i j σ v) =
      tadpoleMkE i j σ (tadpoleBaseM.val v) from
        TauCeti.PerfectMatching.congr_val_apply_apply _ _ _, tadpoleBaseM_apply]
  rcases v with i₀ | j₀ | m
  · fin_cases i₀
    · simpa [tadpoleMkE_inl, tadpoleMkE_y, tadpoleBaseFn] using hij.symm
    · simpa [tadpoleMkE_inl, tadpoleMkE_z, fin2_add_one_eq_one_sub, hσ0, tadpoleBaseFn]
        using ha.symm
  · fin_cases j₀
    · simpa [tadpoleMkE_inl, tadpoleMkE_y, tadpoleBaseFn]
        using (D.1.apply_eq_of_apply_eq hij).symm
    · simpa [tadpoleMkE_y, tadpoleMkE_z, fin2_add_one_eq_one_sub, hσ1, tadpoleBaseFn]
        using hb.symm
  · fin_cases m
    · simpa [tadpoleMkE_inl, tadpoleMkE_z, fin2_add_one_eq_one_sub, hσ0, tadpoleBaseFn]
        using (D.1.apply_eq_of_apply_eq ha).symm
    · simpa [tadpoleMkE_y, tadpoleMkE_z, fin2_add_one_eq_one_sub, hσ1, tadpoleBaseFn]
        using (D.1.apply_eq_of_apply_eq hb).symm
    · simpa [tadpoleMkE_z, tadpoleBaseFn] using hz2.symm
    · simpa [tadpoleMkE_z, tadpoleBaseFn] using (D.1.apply_eq_of_apply_eq hz2).symm

private lemma tadpole_right_inv (k : Fin 2 × Fin 2 × Perm4Lt) :
    tadpoleToFun (tadpoleInvFun k) = k := by
  rcases k with ⟨i, j, σ⟩; dsimp only [tadpoleToFun, tadpoleInvFun]
  set E := tadpoleInvFun (i, j, σ); set D := E.1
  have hDxy : D.val (xLeg1 i) = yLeg1 j := by
    have hcv :=
      TauCeti.PerfectMatching.congr_val_apply_apply (tadpoleMkE i j σ) tadpoleBaseM (.inl 0)
    rw [tadpoleBaseM_apply] at hcv
    simpa [D, E, tadpoleInvFun, tadpoleMkM, tadpoleMkE_inl, tadpoleMkE_y, tadpoleBaseFn] using hcv
  have hDxz : D.val (xLeg1 (1 - i)) = zLeg1 (σ.1 0) := by
    have hcv :=
      TauCeti.PerfectMatching.congr_val_apply_apply (tadpoleMkE i j σ) tadpoleBaseM (.inl 1)
    rw [tadpoleBaseM_apply] at hcv
    simpa [D, E, tadpoleInvFun, tadpoleMkM, tadpoleMkE_inl, tadpoleMkE_z, fin2_add_one_eq_one_sub,
      tadpoleBaseFn] using hcv
  have hDyz : D.val (yLeg1 (1 - j)) = zLeg1 (σ.1 1) := by
    have hcv := TauCeti.PerfectMatching.congr_val_apply_apply
      (tadpoleMkE i j σ) tadpoleBaseM (.inr (.inl 1))
    rw [tadpoleBaseM_apply] at hcv
    simpa [D, E, tadpoleInvFun, tadpoleMkM, tadpoleMkE_y, tadpoleMkE_z, fin2_add_one_eq_one_sub,
      tadpoleBaseFn] using hcv
  have hij0 : ∀ i₀ j₀, D.val (xLeg1 i₀) = yLeg1 j₀ → i₀ = i ∧ j₀ = j := fun i₀ j₀ h ↦ by
    rcases eq_or_ne i₀ i with rfl | hne
    · exact ⟨rfl, Sum.inl.inj (Sum.inr.inj (h.symm.trans hDxy))⟩
    · rw [fin2_eq_or_sub hne, hDxz] at h; cases h
  set q₁ := E.2.1; set q₂ := E.2.2
  have hij1 := hij0 q₁.choose q₁.choose_spec.choose q₁.choose_spec.choose_spec
  have ha0 : ∀ i' a', D.val (xLeg1 i') = zLeg1 a' → a' = σ.1 0 := fun i' a' h ↦ by
    rcases eq_or_ne i' i with rfl | hne
    · rw [hDxy] at h; cases h
    · rw [fin2_eq_or_sub hne, hDxz] at h; exact zLeg1_inj h.symm
  have ha1 := ha0 q₂.choose q₂.choose_spec.choose q₂.choose_spec.choose_spec
  have hqi : q₁.choose = i := hij1.1
  have hqj : q₁.choose_spec.choose = j := hij1.2
  ext1
  · exact hqi
  · refine Prod.ext hqj (perm4_unique ?_ ?_)
    · exact (tadpoleToFun_σ_apply0 E).trans ha1
    · have h1 := tadpoleToFun_σ_apply1 E
      rw [hqj, hDyz] at h1
      exact zLeg1_inj h1.symm

/-- Exact tadpole-on-bubble pairing count at order `λ¹` is `48` (coeff `-λ * 48 / 96 = -λ / 2`). -/
theorem card_filter_isTadpoleOnBubble1 :
    #(univ.filter fun P : Finpartition (univ : Finset Phi4Leg1) ↦ IsTadpoleOnBubble1 P) = 48 := by
  classical
  let ePM := pmSubtypeEquiv (Pred := IsTadpoleOnBubble1) (fun h ↦ h.1) tadpolePred fun D ↦ by
    have hxy : ∀ i j, yLeg1 j ∈ D.toFinpartition.part (xLeg1 i) ↔ D.val (xLeg1 i) = yLeg1 j :=
      fun i j ↦ mem_part_toFinpartition_ne D (by simp)
    have hxz : ∀ i a, zLeg1 a ∈ D.toFinpartition.part (xLeg1 i) ↔ D.val (xLeg1 i) = zLeg1 a :=
      fun i a ↦ mem_part_toFinpartition_ne D (by simp)
    simp only [isTadpoleOnBubble1_iff, D.isPairing_toFinpartition, true_and, hxy, hxz, tadpolePred]
  let eK : {D : TauCeti.PerfectMatching Phi4Leg1 // tadpolePred D} ≃ Fin 2 × Fin 2 × Perm4Lt :=
    ⟨tadpoleToFun, tadpoleInvFun, tadpole_left_inv, tadpole_right_inv⟩
  rw [← Fintype.card_subtype, Fintype.card_congr (ePM.trans eK), Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, card_perm4Lt]

/-- Tadpole-on-bubble prefactor `-λ * 48 / (2! · 2! · 4!) = -λ / 2`. -/
theorem coeff_tadpoleOnBubble1 (lam : ℝ) :
    -lam * ((#(univ.filter fun P : Finpartition (univ : Finset Phi4Leg1) ↦
      IsTadpoleOnBubble1 P) : ℝ) / (Nat.factorial 2 * Nat.factorial 2 * Nat.factorial 4)) =
      -lam / 2 := by
  rw [card_filter_isTadpoleOnBubble1]; norm_num [Nat.factorial]; ring

theorem isDoubleBubble1_disjoint_isTadpoleOnBubble1
    (P : Finpartition (univ : Finset Phi4Leg1)) : ¬ (IsDoubleBubble1 P ∧ IsTadpoleOnBubble1 P) := by
  rintro ⟨⟨hP, hx, _⟩, ⟨_, ⟨i, j, hij⟩, _⟩⟩
  rcases hx i with ⟨a, ha⟩
  have h1 := (hP.toPerfectMatching_apply_eq_iff (xLeg1 i) (zLeg1 a)).mpr ⟨ha, by simp⟩
  have h2 := (hP.toPerfectMatching_apply_eq_iff (xLeg1 i) (yLeg1 j)).mpr ⟨hij, by simp⟩
  rw [h1] at h2; cases h2

theorem card_filter_isConnected1 :
    #(univ.filter fun P : Finpartition (univ : Finset Phi4Leg1) ↦
      IsDoubleBubble1 P ∨ IsTadpoleOnBubble1 P) = 72 := by
  classical
  let e : {P : Finpartition (univ : Finset Phi4Leg1) //
      IsDoubleBubble1 P ∨ IsTadpoleOnBubble1 P} ≃
      {P : Finpartition (univ : Finset Phi4Leg1) // IsDoubleBubble1 P} ⊕
        {P : Finpartition (univ : Finset Phi4Leg1) // IsTadpoleOnBubble1 P} :=
    { toFun P := if h : IsDoubleBubble1 P.1 then .inl ⟨P.1, h⟩
        else .inr ⟨P.1, P.2.resolve_left h⟩
      invFun s := s.elim (fun P ↦ ⟨P.1, .inl P.2⟩) (fun P ↦ ⟨P.1, .inr P.2⟩)
      left_inv P := by dsimp only; split_ifs <;> rfl
      right_inv s := by
        rcases s with P | P
        · simp only [Sum.elim_inl, P.2, ↓reduceDIte]
        · have hn : ¬ IsDoubleBubble1 P.1 :=
            fun h ↦ isDoubleBubble1_disjoint_isTadpoleOnBubble1 P.1 ⟨h, P.2⟩
          simp only [Sum.elim_inr, hn, ↓reduceDIte] }
  rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_sum,
    Fintype.card_subtype, Fintype.card_subtype,
    card_filter_isDoubleBubble1, card_filter_isTadpoleOnBubble1]

/-! ### 3. Order `λ²`: Fig. 4 Cross/Eye Diagram and Three-Bubble Chain -/

/-- Half-edges at order `λ²`: `x, y : Fin 2` and `z₁, z₂ : Fin 4` (`12` total). -/
abbrev Phi4Leg2 := Fin 2 ⊕ Fin 2 ⊕ Fin 4 ⊕ Fin 4
/-- Half-edge `i` of `O(x)` at order `λ²`. -/
def xLeg2 (i : Fin 2) : Phi4Leg2 := Sum.inl i
/-- Half-edge `j` of `O(y)` at order `λ²`. -/
def yLeg2 (j : Fin 2) : Phi4Leg2 := Sum.inr (Sum.inl j)
/-- Half-edge `a` of the first `φ⁴(z₁)` interaction vertex at order `λ²`. -/
def z1Leg2 (a : Fin 4) : Phi4Leg2 := Sum.inr (Sum.inr (Sum.inl a))
/-- Half-edge `b` of the second `φ⁴(z₂)` interaction vertex at order `λ²`. -/
def z2Leg2 (b : Fin 4) : Phi4Leg2 := Sum.inr (Sum.inr (Sum.inr b))
@[simp] theorem xLeg2_apply (i : Fin 2) : xLeg2 i = Sum.inl i := by rw [xLeg2]
@[simp] theorem yLeg2_apply (j : Fin 2) : yLeg2 j = Sum.inr (Sum.inl j) := by rw [yLeg2]
@[simp] theorem z1Leg2_apply (a : Fin 4) : z1Leg2 a = Sum.inr (Sum.inr (Sum.inl a)) := by
  rw [z1Leg2]
@[simp] theorem z2Leg2_apply (b : Fin 4) : z2Leg2 b = Sum.inr (Sum.inr (Sum.inr b)) := by
  rw [z2Leg2]
private lemma z1Leg2_inj {a b : Fin 4} (h : z1Leg2 a = z1Leg2 b) : a = b :=
  Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))

private abbrev Leg2Base := (Fin 2 ⊕ Fin 2) ⊕ (Fin 4 ⊕ Fin 4)
private def xyLeg2 : Fin 2 ⊕ Fin 2 → Phi4Leg2 := Sum.elim xLeg2 yLeg2
private def leg2BasePred (D : TauCeti.PerfectMatching Leg2Base) : Prop :=
  (∀ i : Fin 2, ∃ a : Fin 4, D.val (.inl (.inl i)) = .inr (.inl a)) ∧
  (∀ j : Fin 2, ∃ b : Fin 4, D.val (.inl (.inr j)) = .inr (.inr b)) ∧
  (∀ a₁ a₂ : Fin 4, D.val (.inr (.inl a₁)) ≠ .inr (.inl a₂))
private def leg2Pred (p : Equiv.Perm (Fin 2 ⊕ Fin 2))
    (D : TauCeti.PerfectMatching Phi4Leg2) : Prop :=
  (∀ i : Fin 2, ∃ a : Fin 4, D.val (xyLeg2 (p (.inl i))) = z1Leg2 a) ∧
  (∀ j : Fin 2, ∃ b : Fin 4, D.val (xyLeg2 (p (.inr j))) = z2Leg2 b) ∧
  (∀ a₁ a₂ : Fin 4, D.val (z1Leg2 a₁) ≠ z1Leg2 a₂)

private def leg2BaseFn : Leg2Base → Leg2Base
  | .inl (.inl 0) => .inr (.inl 0) | .inl (.inl 1) => .inr (.inl 1)
  | .inl (.inr 0) => .inr (.inr 0) | .inl (.inr 1) => .inr (.inr 1)
  | .inr (.inl 0) => .inl (.inl 0) | .inr (.inl 1) => .inl (.inl 1)
  | .inr (.inl 2) => .inr (.inr 2) | .inr (.inl 3) => .inr (.inr 3)
  | .inr (.inr 0) => .inl (.inr 0) | .inr (.inr 1) => .inl (.inr 1)
  | .inr (.inr 2) => .inr (.inl 2) | .inr (.inr 3) => .inr (.inl 3)

private def leg2BaseM : TauCeti.PerfectMatching Leg2Base :=
  TauCeti.PerfectMatching.ofInvolutive (f := leg2BaseFn)
    (fun u ↦ by
      rcases u with (i | j) | (a | b) <;> [fin_cases i; fin_cases j; fin_cases a; fin_cases b] <;>
        rfl)
    (fun u ↦ by
      rcases u with (i | j) | (a | b) <;> [fin_cases i; fin_cases j; fin_cases a; fin_cases b] <;>
        simp [leg2BaseFn])

private lemma leg2BaseM_apply (u : Leg2Base) : leg2BaseM.val u = leg2BaseFn u :=
  TauCeti.PerfectMatching.ofInvolutive_apply _ _ u

private def leg2MkE (σ₁ : Perm4Lt) (σ₂ : Equiv.Perm (Fin 4)) : Leg2Base ≃ Leg2Base :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr σ₁.1 σ₂)

private def leg2MkM (k : Perm4Lt × Equiv.Perm (Fin 4)) : TauCeti.PerfectMatching Leg2Base :=
  TauCeti.PerfectMatching.congr (leg2MkE k.1 k.2) leg2BaseM

private lemma leg2_hz2 (D : TauCeti.PerfectMatching Leg2Base) (hD : leg2BasePred D) (a : Fin 4)
    (hna : ∀ i : Fin 2, D.val (.inr (.inl a)) ≠ .inl (.inl i)) :
    ∃ b : Fin 4, D.val (.inr (.inl a)) = .inr (.inr b) := by
  rcases hv : D.val (.inr (.inl a)) with (i | j) | (c | b)
  · exact absurd hv (hna i)
  · rcases hD.2.1 j with ⟨b, hb⟩
    exact absurd ((D.apply_eq_of_apply_eq hv).symm.trans hb) (by simp)
  · exact absurd hv (hD.2.2 a c)
  · exact ⟨b, rfl⟩

private def leg2Src (σ₁ : Perm4Lt) : Fin 4 → Leg2Base
  | 0 => .inl (.inr 0)
  | 1 => .inl (.inr 1)
  | 2 => .inr (.inl (σ₁.1 2))
  | 3 => .inr (.inl (σ₁.1 3))

private lemma leg2Src_inj (σ₁ : Perm4Lt) : Function.Injective (leg2Src σ₁) := fun m n h ↦ by
  fin_cases m <;> fin_cases n <;> simp [leg2Src] at h ⊢

private lemma leg2ToFun_ha (D : {D : TauCeti.PerfectMatching Leg2Base // leg2BasePred D}) :
    (D.2.1 0).choose ≠ (D.2.1 1).choose := fun h ↦ by
  have hinj := D.1.val.injective ((D.2.1 0).choose_spec.trans
    ((congrArg (fun x ↦ Sum.inr (Sum.inl x)) h).trans (D.2.1 1).choose_spec.symm))
  cases hinj

private noncomputable def leg2ToFun_σ₁
    (D : {D : TauCeti.PerfectMatching Leg2Base // leg2BasePred D}) : Perm4Lt :=
  (perm4_exists (D.2.1 0).choose (D.2.1 1).choose (leg2ToFun_ha D)).choose

private lemma leg2ToFun_σ₁_apply0
    (D : {D : TauCeti.PerfectMatching Leg2Base // leg2BasePred D}) :
    (leg2ToFun_σ₁ D).1 0 = (D.2.1 0).choose :=
  (perm4_exists (D.2.1 0).choose (D.2.1 1).choose (leg2ToFun_ha D)).choose_spec.1

private lemma leg2ToFun_σ₁_apply1
    (D : {D : TauCeti.PerfectMatching Leg2Base // leg2BasePred D}) :
    (leg2ToFun_σ₁ D).1 1 = (D.2.1 1).choose :=
  (perm4_exists (D.2.1 0).choose (D.2.1 1).choose (leg2ToFun_ha D)).choose_spec.2

private lemma leg2ToFun_hna (D : {D : TauCeti.PerfectMatching Leg2Base // leg2BasePred D})
    {k : Fin 4} (hk : k = 2 ∨ k = 3) (i : Fin 2) :
    D.1.val (.inr (.inl ((leg2ToFun_σ₁ D).1 k))) ≠ .inl (.inl i) := fun heq ↦ by
  have ha' := Sum.inl.inj (Sum.inr.inj
    ((D.1.apply_eq_of_apply_eq heq).symm.trans (D.2.1 i).choose_spec))
  have hσi : (leg2ToFun_σ₁ D).1 (fin2To4 i) = (D.2.1 i).choose := by
    fin_cases i
    · exact leg2ToFun_σ₁_apply0 D
    · exact leg2ToFun_σ₁_apply1 D
  have hki := (leg2ToFun_σ₁ D).1.injective (ha'.trans hσi.symm)
  rcases hk with rfl | rfl <;> fin_cases i <;> simp [fin2To4] at hki

private noncomputable def leg2ToFun_g
    (D : {D : TauCeti.PerfectMatching Leg2Base // leg2BasePred D}) : Fin 4 → Fin 4 :=
  ![(D.2.2.1 0).choose, (D.2.2.1 1).choose,
    (leg2_hz2 D.1 D.2 ((leg2ToFun_σ₁ D).1 2) (leg2ToFun_hna D (.inl rfl))).choose,
    (leg2_hz2 D.1 D.2 ((leg2ToFun_σ₁ D).1 3) (leg2ToFun_hna D (.inr rfl))).choose]

private lemma leg2ToFun_g_spec
    (D : {D : TauCeti.PerfectMatching Leg2Base // leg2BasePred D}) (k : Fin 4) :
    D.1.val (leg2Src (leg2ToFun_σ₁ D) k) = .inr (.inr (leg2ToFun_g D k)) := by
  fin_cases k
  · exact (D.2.2.1 0).choose_spec
  · exact (D.2.2.1 1).choose_spec
  · exact (leg2_hz2 D.1 D.2 ((leg2ToFun_σ₁ D).1 2) (leg2ToFun_hna D (.inl rfl))).choose_spec
  · exact (leg2_hz2 D.1 D.2 ((leg2ToFun_σ₁ D).1 3) (leg2ToFun_hna D (.inr rfl))).choose_spec

private lemma leg2ToFun_g_inj
    (D : {D : TauCeti.PerfectMatching Leg2Base // leg2BasePred D}) :
    Function.Injective (leg2ToFun_g D) := fun m n hmn ↦ leg2Src_inj _ <| D.1.val.injective <|
  (leg2ToFun_g_spec D m).trans ((congrArg (fun x ↦ Sum.inr (Sum.inr x)) hmn).trans
    (leg2ToFun_g_spec D n).symm)

private noncomputable def leg2ToFun
    (D : {D : TauCeti.PerfectMatching Leg2Base // leg2BasePred D}) :
    Perm4Lt × Equiv.Perm (Fin 4) :=
  (leg2ToFun_σ₁ D, Equiv.ofBijective (leg2ToFun_g D)
    ((Fintype.bijective_iff_injective_and_card (leg2ToFun_g D)).mpr ⟨leg2ToFun_g_inj D, rfl⟩))

private def leg2InvFun (k : Perm4Lt × Equiv.Perm (Fin 4)) :
    {D : TauCeti.PerfectMatching Leg2Base // leg2BasePred D} :=
  ⟨leg2MkM k,
    fun i ↦ ⟨k.1.1 (fin2To4 i), by
      have hcv := TauCeti.PerfectMatching.congr_val_apply_apply
        (leg2MkE k.1 k.2) leg2BaseM (.inl (.inl i))
      rw [leg2BaseM_apply] at hcv
      fin_cases i
      · exact hcv
      · exact hcv⟩,
    fun j ↦ ⟨k.2 (fin2To4 j), by
      have hcv := TauCeti.PerfectMatching.congr_val_apply_apply
        (leg2MkE k.1 k.2) leg2BaseM (.inl (.inr j))
      rw [leg2BaseM_apply] at hcv
      fin_cases j
      · exact hcv
      · exact hcv⟩,
    fun a₁ a₂ heq ↦ by
      rcases hi : k.1.1.symm a₁ with ⟨m, hm⟩
      have ha₁ : a₁ = k.1.1 ⟨m, hm⟩ := (Equiv.symm_apply_eq _).mp hi
      have hv := TauCeti.PerfectMatching.congr_val_apply_apply (leg2MkE k.1 k.2) leg2BaseM
        (.inr (.inl ⟨m, hm⟩))
      have hmE : leg2MkE k.1 k.2 (.inr (.inl ⟨m, hm⟩)) = .inr (.inl a₁) := by
        simp [leg2MkE, ha₁]
      rw [hmE] at hv; change (leg2MkM k).val (.inr (.inl a₁)) = _ at hv
      rw [hv] at heq
      interval_cases m <;> simp [leg2MkE, leg2BaseM_apply, leg2BaseFn] at heq⟩

private lemma leg2_left_inv (D : {D : TauCeti.PerfectMatching Leg2Base // leg2BasePred D}) :
    leg2InvFun (leg2ToFun D) = D := by
  apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro u
  dsimp only [leg2InvFun, leg2ToFun]
  set σ₁ := leg2ToFun_σ₁ D
  set σ₂ := Equiv.ofBijective (leg2ToFun_g D)
    ((Fintype.bijective_iff_injective_and_card (leg2ToFun_g D)).mpr ⟨leg2ToFun_g_inj D, rfl⟩)
  have hσ0 : σ₁.1 0 = (D.2.1 0).choose := leg2ToFun_σ₁_apply0 D
  have hσ1 : σ₁.1 1 = (D.2.1 1).choose := leg2ToFun_σ₁_apply1 D
  have hσ₂ : ∀ m : Fin 4, σ₂ m = leg2ToFun_g D m := fun _ ↦ rfl
  have hg2 : D.1.val (.inr (.inl (σ₁.1 2))) = .inr (.inr (leg2ToFun_g D 2)) :=
    leg2ToFun_g_spec D 2
  have hg3 : D.1.val (.inr (.inl (σ₁.1 3))) = .inr (.inr (leg2ToFun_g D 3)) :=
    leg2ToFun_g_spec D 3
  set v := (leg2MkE σ₁ σ₂).symm u
  rw [show u = leg2MkE σ₁ σ₂ v from ((leg2MkE σ₁ σ₂).apply_symm_apply u).symm,
    show (leg2MkM (σ₁, σ₂)).val (leg2MkE σ₁ σ₂ v) = leg2MkE σ₁ σ₂ (leg2BaseM.val v) from
      TauCeti.PerfectMatching.congr_val_apply_apply _ _ _, leg2BaseM_apply]
  rcases v with (i | j) | (m | n)
  · fin_cases i
    · simpa [leg2MkE, hσ0, leg2BaseFn] using (D.2.1 0).choose_spec.symm
    · simpa [leg2MkE, hσ1, leg2BaseFn] using (D.2.1 1).choose_spec.symm
  · fin_cases j
    · simpa [leg2MkE, hσ₂, leg2ToFun_g, leg2BaseFn] using (D.2.2.1 0).choose_spec.symm
    · simpa [leg2MkE, hσ₂, leg2ToFun_g, leg2BaseFn] using (D.2.2.1 1).choose_spec.symm
  · fin_cases m
    · simpa [leg2MkE, hσ0, leg2BaseFn] using (D.1.apply_eq_of_apply_eq (D.2.1 0).choose_spec).symm
    · simpa [leg2MkE, hσ1, leg2BaseFn] using (D.1.apply_eq_of_apply_eq (D.2.1 1).choose_spec).symm
    · simpa [leg2MkE, hσ₂, leg2BaseFn] using hg2.symm
    · simpa [leg2MkE, hσ₂, leg2BaseFn] using hg3.symm
  · fin_cases n
    · simpa [leg2MkE, hσ₂, leg2ToFun_g, leg2BaseFn] using
        (D.1.apply_eq_of_apply_eq (D.2.2.1 0).choose_spec).symm
    · simpa [leg2MkE, hσ₂, leg2ToFun_g, leg2BaseFn] using
        (D.1.apply_eq_of_apply_eq (D.2.2.1 1).choose_spec).symm
    · simpa [leg2MkE, hσ₂, leg2BaseFn] using (D.1.apply_eq_of_apply_eq hg2).symm
    · simpa [leg2MkE, hσ₂, leg2BaseFn] using (D.1.apply_eq_of_apply_eq hg3).symm

private lemma leg2_right_inv (k : Perm4Lt × Equiv.Perm (Fin 4)) :
    leg2ToFun (leg2InvFun k) = k := by
  rcases k with ⟨σ₁, σ₂⟩; dsimp only [leg2ToFun]
  set E := leg2InvFun (σ₁, σ₂); set D := E.1
  have hs : ∀ i : Fin 2, D.val (.inl (.inl i)) = .inr (.inl (σ₁.1 (fin2To4 i))) := fun i ↦ by
    have hcv := TauCeti.PerfectMatching.congr_val_apply_apply
      (leg2MkE σ₁ σ₂) leg2BaseM (.inl (.inl i))
    rw [leg2BaseM_apply] at hcv
    fin_cases i
    · exact hcv
    · exact hcv
  have ht : ∀ j : Fin 2, D.val (.inl (.inr j)) = .inr (.inr (σ₂ (fin2To4 j))) := fun j ↦ by
    have hcv := TauCeti.PerfectMatching.congr_val_apply_apply
      (leg2MkE σ₁ σ₂) leg2BaseM (.inl (.inr j))
    rw [leg2BaseM_apply] at hcv
    fin_cases j
    · exact hcv
    · exact hcv
  have ha0 : (E.2.1 0).choose = σ₁.1 0 :=
    Sum.inl.inj (Sum.inr.inj ((E.2.1 0).choose_spec.symm.trans (hs 0)))
  have ha1 : (E.2.1 1).choose = σ₁.1 1 :=
    Sum.inl.inj (Sum.inr.inj ((E.2.1 1).choose_spec.symm.trans (hs 1)))
  have hσ : leg2ToFun_σ₁ E = σ₁ :=
    perm4_unique ((leg2ToFun_σ₁_apply0 E).trans ha0) ((leg2ToFun_σ₁_apply1 E).trans ha1)
  have hz_eq : ∀ {a b : Fin 4} (hD : D.val (.inr (.inl a)) = .inr (.inr b))
      (hna : ∀ i : Fin 2, D.val (.inr (.inl a)) ≠ .inl (.inl i)),
      (leg2_hz2 D E.2 a hna).choose = b := fun {a b} hD hna ↦
    Sum.inr.inj (Sum.inr.inj ((leg2_hz2 D E.2 a hna).choose_spec.symm.trans hD))
  refine Prod.ext hσ (Equiv.ext fun n ↦ ?_)
  simp only [Equiv.ofBijective_apply, leg2ToFun_g]
  fin_cases n
  · exact Sum.inr.inj (Sum.inr.inj ((E.2.2.1 0).choose_spec.symm.trans (ht 0)))
  · exact Sum.inr.inj (Sum.inr.inj ((E.2.2.1 1).choose_spec.symm.trans (ht 1)))
  · have hv := TauCeti.PerfectMatching.congr_val_apply_apply
      (leg2MkE σ₁ σ₂) leg2BaseM (.inr (.inl 2))
    rw [leg2BaseM_apply] at hv
    have hv' : D.val (.inr (.inl (σ₁.1 2))) = .inr (.inr (σ₂ 2)) := by
      simpa [D, E, leg2InvFun, leg2MkM, leg2MkE, leg2BaseFn] using hv
    have hv'' : D.val (.inr (.inl ((leg2ToFun_σ₁ E).1 2))) = .inr (.inr (σ₂ 2)) := by
      rw [hσ]; exact hv'
    exact hz_eq hv'' (leg2ToFun_hna E (.inl rfl))
  · have hv := TauCeti.PerfectMatching.congr_val_apply_apply
      (leg2MkE σ₁ σ₂) leg2BaseM (.inr (.inl 3))
    rw [leg2BaseM_apply] at hv
    have hv' : D.val (.inr (.inl (σ₁.1 3))) = .inr (.inr (σ₂ 3)) := by
      simpa [D, E, leg2InvFun, leg2MkM, leg2MkE, leg2BaseFn] using hv
    have hv'' : D.val (.inr (.inl ((leg2ToFun_σ₁ E).1 3))) = .inr (.inr (σ₂ 3)) := by
      rw [hσ]; exact hv'
    exact hz_eq hv'' (leg2ToFun_hna E (.inr rfl))

private lemma leg2BaseEquiv_card :
    Nat.card {D : TauCeti.PerfectMatching Leg2Base // leg2BasePred D} = 288 := by
  let e : {D : TauCeti.PerfectMatching Leg2Base // leg2BasePred D} ≃
      Perm4Lt × Equiv.Perm (Fin 4) :=
    ⟨leg2ToFun, leg2InvFun, leg2_left_inv, leg2_right_inv⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, card_perm4Lt,
    Fintype.card_perm, Fintype.card_fin]
  decide

private lemma leg2Pred_card (p : Equiv.Perm (Fin 2 ⊕ Fin 2)) :
    Nat.card {D : TauCeti.PerfectMatching Phi4Leg2 // leg2Pred p D} = 288 := by
  let eL : Leg2Base ≃ Phi4Leg2 :=
    (Equiv.sumCongr p (Equiv.refl (Fin 4 ⊕ Fin 4))).trans
      (Equiv.sumAssoc (Fin 2) (Fin 2) (Fin 4 ⊕ Fin 4))
  have heL_inl : ∀ s, eL (.inl s) = xyLeg2 (p s) := fun s ↦ by cases s <;> rfl
  have h1 : ∀ a, eL (.inr (.inl a)) = z1Leg2 a := fun _ ↦ rfl
  have h2 : ∀ b, eL (.inr (.inr b)) = z2Leg2 b := fun _ ↦ rfl
  have hiff : ∀ D : TauCeti.PerfectMatching Leg2Base,
      leg2BasePred D ↔ leg2Pred p (TauCeti.PerfectMatching.congr eL D) := by
    intro D
    have hval (u : Leg2Base) :
        (TauCeti.PerfectMatching.congr eL D).val (eL u) = eL (D.val u) :=
      TauCeti.PerfectMatching.congr_val_apply_apply eL D u
    refine ⟨fun ⟨hA, hB, hC⟩ ↦ ⟨fun i ↦ ?_, fun j ↦ ?_, fun a₁ a₂ heq ↦ ?_⟩,
      fun ⟨hA, hB, hC⟩ ↦ ⟨fun i ↦ ?_, fun j ↦ ?_, fun a₁ a₂ heq ↦ ?_⟩⟩
    · rcases hA i with ⟨a, ha⟩
      exact ⟨a, by rw [← heL_inl, hval, ha, h1]⟩
    · rcases hB j with ⟨b, hb⟩
      exact ⟨b, by rw [← heL_inl, hval, hb, h2]⟩
    · rw [← h1, hval, ← h1 a₂, eL.injective.eq_iff] at heq
      exact hC a₁ a₂ heq
    · rcases hA i with ⟨a, ha⟩
      rw [← heL_inl, hval, ← h1, eL.injective.eq_iff] at ha
      exact ⟨a, ha⟩
    · rcases hB j with ⟨b, hb⟩
      rw [← heL_inl, hval, ← h2, eL.injective.eq_iff] at hb
      exact ⟨b, hb⟩
    · exact hC a₁ a₂ (by rw [← h1, hval, heq, h1])
  rw [← leg2BaseEquiv_card]
  exact Nat.card_congr (Equiv.subtypeEquiv (TauCeti.PerfectMatching.congr eL) hiff).symm

private lemma leg2_part_iff (D : TauCeti.PerfectMatching Phi4Leg2) :
    (∀ i a, z1Leg2 a ∈ D.toFinpartition.part (xLeg2 i) ↔ D.val (xLeg2 i) = z1Leg2 a) ∧
    (∀ i a, z2Leg2 a ∈ D.toFinpartition.part (xLeg2 i) ↔ D.val (xLeg2 i) = z2Leg2 a) ∧
    (∀ j b, z1Leg2 b ∈ D.toFinpartition.part (yLeg2 j) ↔ D.val (yLeg2 j) = z1Leg2 b) ∧
    (∀ j b, z2Leg2 b ∈ D.toFinpartition.part (yLeg2 j) ↔ D.val (yLeg2 j) = z2Leg2 b) ∧
    ((∀ a₁ a₂ : Fin 4, z1Leg2 a₁ ∈ D.toFinpartition.part (z1Leg2 a₂) → a₁ = a₂) ↔
      (∀ a₁ a₂ : Fin 4, D.val (z1Leg2 a₁) ≠ z1Leg2 a₂)) := by
  refine ⟨fun i a ↦ mem_part_toFinpartition_ne D (by simp),
    fun i a ↦ mem_part_toFinpartition_ne D (by simp),
    fun j b ↦ mem_part_toFinpartition_ne D (by simp),
    fun j b ↦ mem_part_toFinpartition_ne D (by simp), ?_⟩
  simp_rw [D.part_toFinpartition, mem_insert, mem_singleton]
  refine ⟨fun h a₁ a₂ heq ↦ D.apply_ne _ (heq.trans (congrArg z1Leg2
    (h a₁ a₂ (.inr (D.apply_eq_of_apply_eq heq).symm)).symm)), fun h a₁ a₂ hm ↦ ?_⟩
  rcases hm with he | he
  · exact z1Leg2_inj he
  · exact absurd he.symm (h a₂ a₁)

/-- Figure 4 cross/eye topology at order `λ²`. -/
def IsFig4Cross2 (P : Finpartition (univ : Finset Phi4Leg2)) : Prop :=
  P.IsPairing ∧
    (∃ i : Fin 2, (∃ a₁ : Fin 4, z1Leg2 a₁ ∈ P.part (xLeg2 i)) ∧
      (∃ a₂ : Fin 4, z2Leg2 a₂ ∈ P.part (xLeg2 (1 - i)))) ∧
    (∃ j : Fin 2, (∃ b₁ : Fin 4, z1Leg2 b₁ ∈ P.part (yLeg2 j)) ∧
      (∃ b₂ : Fin 4, z2Leg2 b₂ ∈ P.part (yLeg2 (1 - j)))) ∧
    (∀ a₁ a₂ : Fin 4, z1Leg2 a₁ ∈ P.part (z1Leg2 a₂) → a₁ = a₂)
theorem isFig4Cross2_def : IsFig4Cross2 = fun P : Finpartition (univ : Finset Phi4Leg2) ↦
    P.IsPairing ∧
      (∃ i : Fin 2, (∃ a₁ : Fin 4, z1Leg2 a₁ ∈ P.part (xLeg2 i)) ∧
        (∃ a₂ : Fin 4, z2Leg2 a₂ ∈ P.part (xLeg2 (1 - i)))) ∧
      (∃ j : Fin 2, (∃ b₁ : Fin 4, z1Leg2 b₁ ∈ P.part (yLeg2 j)) ∧
        (∃ b₂ : Fin 4, z2Leg2 b₂ ∈ P.part (yLeg2 (1 - j)))) ∧
      (∀ a₁ a₂ : Fin 4, z1Leg2 a₁ ∈ P.part (z1Leg2 a₂) → a₁ = a₂) := by
  funext P; rw [IsFig4Cross2]
@[simp] theorem isFig4Cross2_iff (P : Finpartition (univ : Finset Phi4Leg2)) :
    IsFig4Cross2 P ↔ P.IsPairing ∧
      (∃ i : Fin 2, (∃ a₁ : Fin 4, z1Leg2 a₁ ∈ P.part (xLeg2 i)) ∧
        (∃ a₂ : Fin 4, z2Leg2 a₂ ∈ P.part (xLeg2 (1 - i)))) ∧
      (∃ j : Fin 2, (∃ b₁ : Fin 4, z1Leg2 b₁ ∈ P.part (yLeg2 j)) ∧
        (∃ b₂ : Fin 4, z2Leg2 b₂ ∈ P.part (yLeg2 (1 - j)))) ∧
      (∀ a₁ a₂ : Fin 4, z1Leg2 a₁ ∈ P.part (z1Leg2 a₂) → a₁ = a₂) := by rw [IsFig4Cross2]
noncomputable instance instDecidablePredIsFig4Cross2 : DecidablePred IsFig4Cross2 := by
  classical exact inferInstance

private def crossPerm (k : Fin 2 × Fin 2) : Equiv.Perm (Fin 2 ⊕ Fin 2) :=
  (Equiv.swap (Sum.inl (1 : Fin 2)) (Sum.inr (0 : Fin 2))).trans
    (Equiv.sumCongr (Equiv.addLeft k.1) (Equiv.addLeft k.2))

private lemma crossPerm_eval (i j : Fin 2) :
    crossPerm (i, j) (.inl 0) = .inl i ∧ crossPerm (i, j) (.inl 1) = .inr j ∧
      crossPerm (i, j) (.inr 0) = .inl (1 - i) ∧ crossPerm (i, j) (.inr 1) = .inr (1 - j) := by
  fin_cases i <;> fin_cases j <;> decide

/-- Exact Fig. 4 cross/eye count at order `λ²` is `1152` (coeff `λ² * 1152 / 4608 = λ² / 4`). -/
theorem card_filter_isFig4Cross2 :
    #(univ.filter fun P : Finpartition (univ : Finset Phi4Leg2) ↦ IsFig4Cross2 P) = 1152 := by
  classical
  let Qpm (D : TauCeti.PerfectMatching Phi4Leg2) : Prop :=
    ∃ k : Fin 2 × Fin 2, leg2Pred (crossPerm k) D
  let ePM := pmSubtypeEquiv (Pred := IsFig4Cross2) (fun h ↦ h.1) Qpm fun D ↦ by
    have hp := leg2_part_iff D
    simp only [isFig4Cross2_iff, D.isPairing_toFinpartition, true_and, hp.1, hp.2.1, hp.2.2.1,
      hp.2.2.2.1, hp.2.2.2.2, Qpm]
    constructor
    · rintro ⟨⟨i, hi1, hi2⟩, ⟨j, hj1, hj2⟩, hnz⟩
      have hc := crossPerm_eval i j
      refine ⟨(i, j), fun u ↦ ?_, fun u ↦ ?_, hnz⟩ <;>
        (have hu : u = 0 ∨ u = 1 := by fin_cases u <;> simp) <;> rcases hu with rfl | rfl
      · rw [hc.1]; exact hi1
      · rw [hc.2.1]; exact hj1
      · rw [hc.2.2.1]; exact hi2
      · rw [hc.2.2.2]; exact hj2
    · rintro ⟨⟨i, j⟩, h1, h2, hnz⟩
      have hc := crossPerm_eval i j
      refine ⟨⟨i, ?_, ?_⟩, ⟨j, ?_, ?_⟩, hnz⟩
      · have h := h1 0; rw [hc.1] at h; exact h
      · have h := h2 0; rw [hc.2.2.1] at h; exact h
      · have h := h1 1; rw [hc.2.1] at h; exact h
      · have h := h2 1; rw [hc.2.2.2] at h; exact h
  have hdisj : ∀ k₁ k₂ D, leg2Pred (crossPerm k₁) D → leg2Pred (crossPerm k₂) D → k₁ = k₂ := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ D h1 h2; ext1
    · by_contra hne
      have hne' : i₁ ≠ i₂ := hne
      have hA := h1.1 0; have hB := h2.2.1 0
      rw [(crossPerm_eval i₁ j₁).1, fin2_eq_or_sub hne'] at hA
      rw [(crossPerm_eval i₂ j₂).2.2.1] at hB
      rcases hA with ⟨a, ha⟩; rcases hB with ⟨b, hb⟩; rw [ha] at hb; cases hb
    · by_contra hne
      have hne' : j₁ ≠ j₂ := hne
      have hA := h1.1 1; have hB := h2.2.1 1
      rw [(crossPerm_eval i₁ j₁).2.1, fin2_eq_or_sub hne'] at hA
      rw [(crossPerm_eval i₂ j₂).2.2.2] at hB
      rcases hA with ⟨a, ha⟩; rcases hB with ⟨b, hb⟩; rw [ha] at hb; cases hb
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr ePM,
    card_exists_disjoint (fun k D ↦ leg2Pred (crossPerm k) D) hdisj]
  simp only [leg2Pred_card, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin]; decide

/-- Fig. 4 cross/eye prefactor `λ² * 1152 / (2! · 2! · 4! · 4! · 2!) = λ² / 4`. -/
theorem coeff_fig4Cross2 (lam : ℝ) :
    lam ^ 2 * ((#(univ.filter fun P : Finpartition (univ : Finset Phi4Leg2) ↦
      IsFig4Cross2 P) : ℝ) / (Nat.factorial 2 * Nat.factorial 2 *
        Nat.factorial 4 * Nat.factorial 4 * Nat.factorial 2)) = lam ^ 2 / 4 := by
  rw [card_filter_isFig4Cross2]; norm_num [Nat.factorial]; ring

/-- Omitted three-bubble chain topology at order `λ²`. -/
def IsThreeBubbleChain2 (P : Finpartition (univ : Finset Phi4Leg2)) : Prop :=
  P.IsPairing ∧
    (((∀ i : Fin 2, ∃ a : Fin 4, z1Leg2 a ∈ P.part (xLeg2 i)) ∧
        (∀ j : Fin 2, ∃ b : Fin 4, z2Leg2 b ∈ P.part (yLeg2 j))) ∨
      ((∀ i : Fin 2, ∃ a : Fin 4, z2Leg2 a ∈ P.part (xLeg2 i)) ∧
        (∀ j : Fin 2, ∃ b : Fin 4, z1Leg2 b ∈ P.part (yLeg2 j)))) ∧
    (∀ a₁ a₂ : Fin 4, z1Leg2 a₁ ∈ P.part (z1Leg2 a₂) → a₁ = a₂)
theorem isThreeBubbleChain2_def : IsThreeBubbleChain2 =
    fun P : Finpartition (univ : Finset Phi4Leg2) ↦ P.IsPairing ∧
      (((∀ i : Fin 2, ∃ a : Fin 4, z1Leg2 a ∈ P.part (xLeg2 i)) ∧
          (∀ j : Fin 2, ∃ b : Fin 4, z2Leg2 b ∈ P.part (yLeg2 j))) ∨
        ((∀ i : Fin 2, ∃ a : Fin 4, z2Leg2 a ∈ P.part (xLeg2 i)) ∧
          (∀ j : Fin 2, ∃ b : Fin 4, z1Leg2 b ∈ P.part (yLeg2 j)))) ∧
      (∀ a₁ a₂ : Fin 4, z1Leg2 a₁ ∈ P.part (z1Leg2 a₂) → a₁ = a₂) := by
  funext P; rw [IsThreeBubbleChain2]
@[simp] theorem isThreeBubbleChain2_iff (P : Finpartition (univ : Finset Phi4Leg2)) :
    IsThreeBubbleChain2 P ↔ P.IsPairing ∧
      (((∀ i : Fin 2, ∃ a : Fin 4, z1Leg2 a ∈ P.part (xLeg2 i)) ∧
          (∀ j : Fin 2, ∃ b : Fin 4, z2Leg2 b ∈ P.part (yLeg2 j))) ∨
        ((∀ i : Fin 2, ∃ a : Fin 4, z2Leg2 a ∈ P.part (xLeg2 i)) ∧
          (∀ j : Fin 2, ∃ b : Fin 4, z1Leg2 b ∈ P.part (yLeg2 j)))) ∧
      (∀ a₁ a₂ : Fin 4, z1Leg2 a₁ ∈ P.part (z1Leg2 a₂) → a₁ = a₂) := by rw [IsThreeBubbleChain2]
noncomputable instance instDecidablePredIsThreeBubbleChain2 :
    DecidablePred IsThreeBubbleChain2 := by classical exact inferInstance

private def chainPerm (s : Bool) : Equiv.Perm (Fin 2 ⊕ Fin 2) :=
  if s then Equiv.sumComm (Fin 2) (Fin 2) else Equiv.refl _

private lemma chainPerm_false (s : Fin 2 ⊕ Fin 2) : chainPerm false s = s := rfl
private lemma chainPerm_true_inl (i : Fin 2) : chainPerm true (.inl i) = .inr i := rfl
private lemma chainPerm_true_inr (j : Fin 2) : chainPerm true (.inr j) = .inl j := rfl

/-- Exact 3-bubble chain count at order `λ²` is `576` (coeff `λ² * 576 / 4608 = λ² / 8`). -/
theorem card_filter_isThreeBubbleChain2 :
    #(univ.filter fun P : Finpartition (univ : Finset Phi4Leg2) ↦ IsThreeBubbleChain2 P) = 576 := by
  classical
  let Qpm (D : TauCeti.PerfectMatching Phi4Leg2) : Prop := ∃ s : Bool, leg2Pred (chainPerm s) D
  let ePM := pmSubtypeEquiv (Pred := IsThreeBubbleChain2) (fun h ↦ h.1) Qpm fun D ↦ by
    have hp := leg2_part_iff D
    simp only [isThreeBubbleChain2_iff, D.isPairing_toFinpartition, true_and, hp.1, hp.2.1,
      hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, Qpm]
    constructor
    · rintro ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hnz⟩
      · exact ⟨false, h1, h2, hnz⟩
      · exact ⟨true, h2, h1, hnz⟩
    · rintro ⟨s, h1, h2, hnz⟩; cases s
      · exact ⟨.inl ⟨h1, h2⟩, hnz⟩
      · exact ⟨.inr ⟨h2, h1⟩, hnz⟩
  have hdisj : ∀ s₁ s₂ D, leg2Pred (chainPerm s₁) D → leg2Pred (chainPerm s₂) D → s₁ = s₂ := by
    rintro ⟨_ | _⟩ ⟨_ | _⟩ D h1 h2 <;> try rfl
    · rcases h1.1 0 with ⟨a, ha⟩; rcases h2.2.1 0 with ⟨b, hb⟩
      rw [chainPerm_false] at ha; rw [chainPerm_true_inr] at hb
      change D.val (xLeg2 0) = z1Leg2 a at ha
      change D.val (xLeg2 0) = z2Leg2 b at hb
      rw [ha] at hb; cases hb
    · rcases h1.2.1 0 with ⟨b, hb⟩; rcases h2.1 0 with ⟨a, ha⟩
      rw [chainPerm_true_inr] at hb; rw [chainPerm_false] at ha
      change D.val (xLeg2 0) = z2Leg2 b at hb
      change D.val (xLeg2 0) = z1Leg2 a at ha
      rw [ha] at hb; cases hb
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, Nat.card_congr ePM,
    card_exists_disjoint (fun s D ↦ leg2Pred (chainPerm s) D) hdisj]
  simp only [leg2Pred_card, sum_const, card_univ, Fintype.card_bool]; decide

/-- Three-bubble chain prefactor `λ² * 576 / (2! · 2! · 4! · 4! · 2!) = λ² / 8`. -/
theorem coeff_threeBubbleChain2 (lam : ℝ) :
    lam ^ 2 * ((#(univ.filter fun P : Finpartition (univ : Finset Phi4Leg2) ↦
      IsThreeBubbleChain2 P) : ℝ) / (Nat.factorial 2 * Nat.factorial 2 *
        Nat.factorial 4 * Nat.factorial 4 * Nat.factorial 2)) = lam ^ 2 / 8 := by
  rw [card_filter_isThreeBubbleChain2]; norm_num [Nat.factorial]; ring

end Papers.arxiv_2501_17138
