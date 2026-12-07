module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Reza Rastegar, "Growing Avoiders from the Right: An Operator-Theoretic Approach",
   arXiv:2511.06118, https://arxiv.org/abs/2511.06118v4. Original paper copyright (c) 2025 Reza
   Rastegar, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import PaperLib.Combinatorics.PermutationPattern.MarcusTardos
public import Papers.arxiv_2511_06118.DualOperator

/-!
# Dual Iterates, Legal Insertion Histories, and the Avoidance Generating Series

Completes `arXiv:2511.06118` (Sections 4.4–4.5) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
- Coordinate push-forward `(T_1^* μ)(y) = ∑_{Φ(x, r) = y} μ(x)` (`\eqref{eq:T_v1}`).
- Inductive legal histories (`SnocHistory`, `ForwardHistory`, `legalHistoryCount` = `a_n`),
  `forwardHistoryEquivSnoc`, and `∑_y ((T_1^*)^n δ_{x_∅})(y) = a_n`
  (`def:RV-system`, `lem:Tv-iterates-count`).
- Bijection with `v`-avoiders (`avoidsCount`, `tsum_iterate_dualAvoidanceTransferOp_dirac`),
  summability, analyticity ↔ `limsup < ⊤` (`thm:MT-operator`),
  `stanleyWilf_from_rightVisible_neumann` (`cor:SW-from-RV`), and the `allPermGrowthSystem`
  divergence/nowhere-analyticity remark (`rem:noncontinuous-count`).

## Source correspondence (`main6_fixed_continuity_issue.tex`)
- `\eqref{eq:T_v1}`: `dualRVTransferOp_apply`.
- `def:RV-system`, `lem:Tv-iterates-count`: `SnocHistory`, `ForwardHistory`, `legalHistoryCount`,
  `forwardHistoryEquivSnoc`, `iterate_dualRVTransferOp_dirac_apply`,
  `summable_iterate_dualRVTransferOp_dirac`, `tsum_iterate_dualRVTransferOp_dirac`, `avoidsCount`,
  `summable_iterate_dualAvoidanceTransferOp_dirac`, `tsum_iterate_dualAvoidanceTransferOp_dirac`.
- `thm:MT-operator`: `avoidanceGeneratingSeries`, `avoidanceCount_pow_one_div_le`,
  `limsup_avoidanceCount_rpow_le`, `limsup_avoidanceCount_rpow_lt_top`,
  `avoidanceGeneratingSeries_analyticOnNhd`, `avoidanceGeneratingSeries_summable`,
  `avoidanceGeneratingSeries_analytic_iff_limsup_lt_top`,
  `avoidanceGeneratingSeries_eq_neumann_tsum`.
- `cor:SW-from-RV`: `stanleyWilf_from_rightVisible`, `stanleyWilf_from_rightVisible_neumann`,
  `countingSeries_witness_perm231`.
- `rem:noncontinuous-count`: `legalHistoryCount_allPerm`,
  `tsum_iterate_dualAllPermTransferOp_dirac`, `not_summable_factorial_series`,
  `not_analyticOnNhd_factorial_series`.
-/

@[expose] public section

namespace Papers.arxiv_2511_06118

open scoped ENNReal NNReal Topology
open Equiv (Perm)

section DualPushforward

/-- Coordinate push-forward formula `\eqref{eq:T_v1}`: for every
`μ : WeightedL1 (sys.weight_pos hθ₀ hκ₀)` and `y : sys.State`, `(T_1^* μ)(y)` sums `μ(x)` over all
legal predecessors `(x, r)` with `sys.step x r = y`. -/
theorem dualRVTransferOp_apply (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1)
    (μ : WeightedL1 (sys.weight_pos hθ₀ hκ₀)) (y : sys.State) :
    dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ μ y =
      ∑ x ∈ (sys.finite_length_le (sys.length y)).toFinset,
        ((Finset.univ.filter fun r : sys.Ext x ↦ sys.step x r = y).card : ℂ) * μ x := by
  classical
  let hw := sys.weight_pos hθ₀ hκ₀; let e_y : WeightedC0 hw := c0Single hw y 1
  have hlhs : pairing (dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ μ) e_y.toWeightedLp =
      dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ μ y := by simp [e_y]
  have hrhs : pairing μ (rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ 1 e_y).toWeightedLp =
      ∑ x ∈ (sys.finite_length_le (sys.length y)).toFinset,
        ((Finset.univ.filter fun r : sys.Ext x ↦ sys.step x r = y).card : ℂ) * μ x := by
    rw [pairing_def]
    have hterm : ∀ x : sys.State,
        μ x * (rvTransferOpC0 sys hθ₀ hθ₁ hκ₀ hκ₁ 1 e_y).toWeightedLp x =
          ((Finset.univ.filter fun r : sys.Ext x ↦ sys.step x r = y).card : ℂ) * μ x := fun x ↦ by
      rw [SequenceSpace.WeightedC0.toWeightedLp_apply, rvTransferOpC0_apply]
      have hestep : ∀ r : sys.Ext x, e_y (sys.step x r) = if sys.step x r = y then 1 else 0 :=
        fun r ↦ c0Single_apply hw y 1 (sys.step x r)
      simp only [one_mul, hestep, Finset.sum_boole, mul_comm (μ x)]
    simp_rw [hterm]
    refine tsum_eq_sum fun x hx ↦ ?_
    have hemp : (Finset.univ.filter fun r : sys.Ext x ↦ sys.step x r = y) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun r _ hstep ↦ by
        have hlen := sys.length_step x r; rw [hstep] at hlen
        have hle : sys.length x ≤ sys.length y := by omega
        exact hx ((sys.finite_length_le (sys.length y)).mem_toFinset.mpr hle)
    simp [hemp]
  rw [← hlhs, pairing_dualRVTransferOp, hrhs]

end DualPushforward

section LegalHistories

noncomputable section

/-- Legal insertion histories of length `n` from `sys.root` to `y` (`lem:Tv-iterates-count`),
indexed by the final step so that `SnocHistory sys (n + 1) y` splits at `sys.step x r = y`. -/
def SnocHistory (sys : RightVisibleSystem) : ℕ → sys.State → Type
  | 0, y => PLift (sys.root = y)
  | n + 1, y =>
      Σ x : (sys.finite_length_le (sys.length y)).toFinset,
        Σ r : sys.Ext x.1, PLift (sys.step x.1 r = y) × SnocHistory sys n x.1

/-- Equivalence unfolding zero-step `SnocHistory` to `PLift (sys.root = y)`. -/
def snocHistoryZeroEquiv (sys : RightVisibleSystem) (y : sys.State) :
    SnocHistory sys 0 y ≃ PLift (sys.root = y) := Equiv.refl _

/-- Equivalence unfolding `(n + 1)`-step `SnocHistory` at its final transition. -/
def snocHistorySuccEquiv (sys : RightVisibleSystem) (n : ℕ) (y : sys.State) :
    SnocHistory sys (n + 1) y ≃
      Σ x : (sys.finite_length_le (sys.length y)).toFinset,
        Σ r : sys.Ext x.1, PLift (sys.step x.1 r = y) × SnocHistory sys n x.1 := Equiv.refl _

instance instFintypeSnocHistory (sys : RightVisibleSystem) :
    (n : ℕ) → (y : sys.State) → Fintype (SnocHistory sys n y)
  | 0, y => Fintype.ofEquiv (PLift (sys.root = y)) (snocHistoryZeroEquiv sys y).symm
  | n + 1, y =>
      let _ := instFintypeSnocHistory sys n
      Fintype.ofEquiv
        (Σ x : (sys.finite_length_le (sys.length y)).toFinset,
          Σ r : sys.Ext x.1, PLift (sys.step x.1 r = y) × SnocHistory sys n x.1)
        (snocHistorySuccEquiv sys n y).symm

instance instFintypeSnocHistoryAvoidance (v : PatternPerm) (n : ℕ) (y : AvoidanceState v) :
    Fintype (SnocHistory (avoidanceGrowthSystem v) n y) :=
  instFintypeSnocHistory (avoidanceGrowthSystem v) n y

theorem card_snocHistory_zero (sys : RightVisibleSystem) (y : sys.State) :
    Fintype.card (SnocHistory sys 0 y) = if y = sys.root then 1 else 0 := by
  by_cases hy : y = sys.root
  · subst hy; simpa using Fintype.card_eq_one_iff.mpr ⟨⟨rfl⟩, fun ⟨_⟩ ↦ rfl⟩
  · have : IsEmpty (SnocHistory sys 0 y) := ⟨fun ⟨h⟩ ↦ hy h.symm⟩; simp [hy]

theorem card_snocHistory_succ (sys : RightVisibleSystem) (n : ℕ) (y : sys.State) :
    Fintype.card (SnocHistory sys (n + 1) y) =
      ∑ x ∈ (sys.finite_length_le (sys.length y)).toFinset,
        (Finset.univ.filter fun r : sys.Ext x ↦ sys.step x r = y).card *
          Fintype.card (SnocHistory sys n x) := by
  classical
  rw [Fintype.card_congr (snocHistorySuccEquiv sys n y), Fintype.card_sigma,
    Finset.sum_coe_sort _ (fun x ↦
      Fintype.card (Σ r : sys.Ext x, PLift (sys.step x r = y) × SnocHistory sys n x))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.card_sigma]
  have hinner : ∀ r : sys.Ext x, Fintype.card (PLift (sys.step x r = y) × SnocHistory sys n x) =
      (if sys.step x r = y then 1 else 0) * Fintype.card (SnocHistory sys n x) := fun r ↦ by
    rw [Fintype.card_prod]; by_cases h : sys.step x r = y
    · simp [h]
    · have : IsEmpty (PLift (sys.step x r = y)) := ⟨fun ⟨h'⟩ ↦ h h'⟩; simp [h]
  simp only [hinner, ← Finset.sum_mul, Finset.sum_boole, Nat.cast_id]

end

/-- **Coordinate history identity `\eqref{eq:mu-n-histories}`**: for every `n : ℕ` and
`y : sys.State`, `((T_1^*)^n δ_{x_∅})(y)` equals `Fintype.card (SnocHistory sys n y)`. -/
theorem iterate_dualRVTransferOp_dirac_apply (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (n : ℕ) (y : sys.State) :
    ((dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ ^ n)
      (dirac (sys.weight_pos hθ₀ hκ₀) sys.root)) y =
      (Fintype.card (SnocHistory sys n y) : ℂ) := by
  induction n generalizing y with
  | zero => rw [pow_zero, one_apply_eq_self, dirac_apply, card_snocHistory_zero]; split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, dualRVTransferOp_apply]
    simp_rw [ih]; rw [card_snocHistory_succ]; push_cast; rfl

/-- Auxiliary recursion pairing `ForwardHistory sys n` with its endpoint map. -/
def forwardHistoryPair (sys : RightVisibleSystem) : ℕ → Σ T : Type, T → sys.State
  | 0 => ⟨Unit, fun _ ↦ sys.root⟩
  | n + 1 => let prev := forwardHistoryPair sys n
      ⟨Σ h : prev.1, sys.Ext (prev.2 h), fun hr ↦ sys.step (prev.2 hr.1) hr.2⟩

/-- Legal forward insertion histories of length `n` from `sys.root` (`def:RV-system`,
`lem:Tv-iterates-count`). -/
def ForwardHistory (sys : RightVisibleSystem) (n : ℕ) : Type := (forwardHistoryPair sys n).1

/-- Final state `x_n` reached by a legal forward history `h : ForwardHistory sys n`. -/
def ForwardHistory.endpoint {sys : RightVisibleSystem} {n : ℕ} (h : ForwardHistory sys n) :
    sys.State := (forwardHistoryPair sys n).2 h

/-- Equivalence unfolding `ForwardHistory sys (n + 1)` as a one-step extension. -/
def forwardHistorySuccEquiv (sys : RightVisibleSystem) (n : ℕ) :
    ForwardHistory sys (n + 1) ≃ Σ h : ForwardHistory sys n, sys.Ext h.endpoint := Equiv.refl _

instance instFintypeForwardHistory (sys : RightVisibleSystem) :
    (n : ℕ) → Fintype (ForwardHistory sys n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => let _ := instFintypeForwardHistory sys n
      Fintype.ofEquiv (Σ h : ForwardHistory sys n, sys.Ext h.endpoint)
        (forwardHistorySuccEquiv sys n).symm

/-- Number `a_n` of legal insertion histories of length `n` from `sys.root` (`def:RV-system`). -/
def legalHistoryCount (sys : RightVisibleSystem) (n : ℕ) : ℕ :=
  Fintype.card (ForwardHistory sys n)

theorem forwardHistory_length_endpoint (sys : RightVisibleSystem) :
    ∀ (n : ℕ) (h : ForwardHistory sys n), sys.length h.endpoint = sys.length sys.root + n
  | 0, _ => rfl
  | n + 1, hr => by
      let p := (forwardHistorySuccEquiv sys n) hr
      change sys.length (sys.step p.1.endpoint p.2) = sys.length sys.root + (n + 1)
      rw [sys.length_step, forwardHistory_length_endpoint sys n p.1]; ring

theorem snocHistory_length_eq (sys : RightVisibleSystem) :
    ∀ (n : ℕ) (y : sys.State), SnocHistory sys n y → sys.length y = sys.length sys.root + n
  | 0, _, ⟨hy⟩ => by rw [← hy, add_zero]
  | n + 1, _, ⟨x, _, ⟨hstep⟩, hx⟩ => by
      rw [← hstep, sys.length_step, snocHistory_length_eq sys n x.1 hx]; ring

private lemma snocHistory_succ_ext {sys : RightVisibleSystem} {n : ℕ} {y : sys.State}
    {x₁ x₂ : (sys.finite_length_le (sys.length y)).toFinset} (hx : x₁.1 = x₂.1)
    {r₁ : sys.Ext x₁.1} {r₂ : sys.Ext x₂.1} (hr : r₁ = hx.symm ▸ r₂)
    {h₁ : sys.step x₁.1 r₁ = y} {h₂ : sys.step x₂.1 r₂ = y}
    {s₁ : SnocHistory sys n x₁.1} {s₂ : SnocHistory sys n x₂.1}
    (hs : (⟨x₁.1, s₁⟩ : Σ z : sys.State, SnocHistory sys n z) = ⟨x₂.1, s₂⟩) :
    (⟨x₁, r₁, ⟨h₁⟩, s₁⟩ : SnocHistory sys (n + 1) y) = ⟨x₂, r₂, ⟨h₂⟩, s₂⟩ := by
  rcases x₁ with ⟨v₁, _⟩; rcases x₂ with ⟨v₂, _⟩
  dsimp only at hx hr h₁ h₂ hs ⊢; subst hx hr
  have hs' : s₁ = s₂ := by simpa using hs
  subst hs'; rfl

private lemma sigma_forward_ext {sys : RightVisibleSystem} {n : ℕ}
    {h₀ h₁ : ForwardHistory sys n} (hh : h₀ = h₁) {r : sys.Ext h₁.endpoint}
    (he : h₀.endpoint = h₁.endpoint := congrArg ForwardHistory.endpoint hh) :
    (⟨h₀, he.symm ▸ r⟩ : Σ h : ForwardHistory sys n, sys.Ext h.endpoint) = ⟨h₁, r⟩ := by
  subst hh; rfl

/-- Forward legal history mapped to its backward `SnocHistory` ending at `h.endpoint`. -/
noncomputable def forwardHistoryToSnoc (sys : RightVisibleSystem) :
    ∀ (n : ℕ) (h : ForwardHistory sys n), SnocHistory sys n h.endpoint
  | 0, _ => ⟨rfl⟩
  | n + 1, hr => let p := (forwardHistorySuccEquiv sys n) hr
      ⟨⟨p.1.endpoint, (sys.finite_length_le _).mem_toFinset.mpr (by
        have := sys.length_step p.1.endpoint p.2
        change sys.length p.1.endpoint ≤ sys.length (sys.step p.1.endpoint p.2); omega)⟩,
        p.2, ⟨rfl⟩, forwardHistoryToSnoc sys n p.1⟩

/-- Backward `SnocHistory` mapped to a forward legal history ending at `y`. -/
noncomputable def forwardHistoryOfSnoc (sys : RightVisibleSystem) :
    ∀ (n : ℕ) (y : sys.State), SnocHistory sys n y → {h : ForwardHistory sys n // h.endpoint = y}
  | 0, _, ⟨hy⟩ => ⟨(), hy⟩
  | n + 1, _, ⟨x, r, ⟨hstep⟩, sx⟩ => let prev := forwardHistoryOfSnoc sys n x.1 sx
      ⟨(forwardHistorySuccEquiv sys n).symm ⟨prev.1, prev.2.symm ▸ r⟩, by
        have haux : ∀ {a b : sys.State} (hab : b = a) (ra : sys.Ext a),
            sys.step b (hab.symm ▸ ra) = sys.step a ra := by rintro a _ rfl _; rfl
        change sys.step prev.1.endpoint (prev.2.symm ▸ r) = _; rw [haux prev.2 r, hstep]⟩

private lemma forwardHistoryOfSnoc_toSnoc (sys : RightVisibleSystem) :
    ∀ (n : ℕ) (h : ForwardHistory sys n),
      (forwardHistoryOfSnoc sys n h.endpoint (forwardHistoryToSnoc sys n h)).1 = h
  | 0, () => rfl
  | n + 1, hr => by
      let p := (forwardHistorySuccEquiv sys n) hr; have ih := forwardHistoryOfSnoc_toSnoc sys n p.1
      change (forwardHistorySuccEquiv sys n).symm
        ⟨(forwardHistoryOfSnoc sys n p.1.endpoint (forwardHistoryToSnoc sys n p.1)).1, _⟩ = hr
      exact (congrArg (forwardHistorySuccEquiv sys n).symm (sigma_forward_ext ih)).trans
        ((forwardHistorySuccEquiv sys n).symm_apply_apply hr)

private lemma forwardHistoryToSnoc_ofSnoc_aux (sys : RightVisibleSystem) (n : ℕ)
    {xv y : sys.State} (hxv : xv ∈ (sys.finite_length_le (sys.length y)).toFinset)
    (r : sys.Ext xv) (hstep : sys.step xv r = y) (sx : SnocHistory sys n xv)
    (h : ForwardHistory sys n) (hx : h.endpoint = xv)
    (ih : (⟨h.endpoint, forwardHistoryToSnoc sys n h⟩ : Σ z : sys.State, SnocHistory sys n z) =
      ⟨xv, sx⟩) :
    (⟨((forwardHistorySuccEquiv sys n).symm ⟨h, hx.symm ▸ r⟩).endpoint,
      forwardHistoryToSnoc sys (n + 1) ((forwardHistorySuccEquiv sys n).symm ⟨h, hx.symm ▸ r⟩)⟩ :
      Σ z : sys.State, SnocHistory sys (n + 1) z) = ⟨y, ⟨⟨xv, hxv⟩, r, ⟨hstep⟩, sx⟩⟩ := by
  subst hx hstep; exact Sigma.ext rfl (heq_of_eq (snocHistory_succ_ext rfl rfl ih))

private lemma forwardHistoryToSnoc_ofSnoc (sys : RightVisibleSystem) :
    ∀ (n : ℕ) (y : sys.State) (s : SnocHistory sys n y),
      (⟨(forwardHistoryOfSnoc sys n y s).1.endpoint,
        forwardHistoryToSnoc sys n (forwardHistoryOfSnoc sys n y s).1⟩ :
        Σ z : sys.State, SnocHistory sys n z) = ⟨y, s⟩
  | 0, _, ⟨hy⟩ => by subst hy; rfl
  | n + 1, _, ⟨⟨xv, hxv⟩, r, ⟨hstep⟩, sx⟩ => forwardHistoryToSnoc_ofSnoc_aux sys n hxv r hstep sx _
      (forwardHistoryOfSnoc sys n xv sx).2 (forwardHistoryToSnoc_ofSnoc sys n xv sx)

/-- Equivalence between forward histories ending at `y` and `SnocHistory sys n y`. -/
noncomputable def forwardHistoryAtEquiv (sys : RightVisibleSystem) (n : ℕ) (y : sys.State) :
    {h : ForwardHistory sys n // h.endpoint = y} ≃ SnocHistory sys n y where
  toFun h := h.2 ▸ forwardHistoryToSnoc sys n h.1
  invFun s := forwardHistoryOfSnoc sys n y s
  left_inv := fun ⟨h, hy⟩ ↦ Subtype.ext <| by cases hy; exact forwardHistoryOfSnoc_toSnoc sys n h
  right_inv s := by
    dsimp only; have h := forwardHistoryToSnoc_ofSnoc sys n y s
    generalize forwardHistoryOfSnoc sys n y s = prev at h ⊢
    rcases prev with ⟨h', hx⟩; dsimp only at h hx; cases hx
    exact eq_of_heq (Sigma.ext_iff.mp h).2

/-- Canonical equivalence between forward legal histories `ForwardHistory sys n` and
endpoint-indexed backward histories `Σ y, SnocHistory sys n y.1` (`lem:Tv-iterates-count`). -/
noncomputable def forwardHistoryEquivSnoc (sys : RightVisibleSystem) (n : ℕ) :
    ForwardHistory sys n ≃
      Σ y : (sys.finite_length_le (sys.length sys.root + n)).toFinset, SnocHistory sys n y.1 :=
  Equiv.trans
    { toFun := fun h ↦ ⟨⟨h.endpoint, (sys.finite_length_le _).mem_toFinset.mpr
        (forwardHistory_length_endpoint sys n h).le⟩, ⟨h, rfl⟩⟩
      invFun := fun p ↦ p.2.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, rfl⟩⟩ ↦ rfl }
    (Equiv.sigmaCongrRight fun y ↦ forwardHistoryAtEquiv sys n y.1)

theorem card_forwardHistory_eq_sum_snocHistory (sys : RightVisibleSystem) (n : ℕ) :
    legalHistoryCount sys n =
      ∑ y ∈ (sys.finite_length_le (sys.length sys.root + n)).toFinset,
        Fintype.card (SnocHistory sys n y) := by
  rw [legalHistoryCount, Fintype.card_congr (forwardHistoryEquivSnoc sys n), Fintype.card_sigma,
    Finset.sum_coe_sort _ (fun y ↦ Fintype.card (SnocHistory sys n y))]

/-- Coordinate vanishing of `(T_1^*)^n δ_{x_∅}` outside `{y | s(y) ≤ s(x_∅) + n}`. -/
theorem iterate_dualRVTransferOp_dirac_eq_zero_of_length_gt (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (n : ℕ) {y : sys.State}
    (hy : sys.length sys.root + n < sys.length y) :
    ((dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ ^ n)
      (dirac (sys.weight_pos hθ₀ hκ₀) sys.root)) y = 0 := by
  rw [iterate_dualRVTransferOp_dirac_apply]
  have : IsEmpty (SnocHistory sys n y) := ⟨fun s ↦
    by have := snocHistory_length_eq sys n y s; omega⟩
  simp

/-- For every `RightVisibleSystem`, `(T_1^*)^n δ_{x_∅}` has finite support on
`{y | sys.length y ≤ sys.length sys.root + n}` and is unconditionally summable. -/
theorem summable_iterate_dualRVTransferOp_dirac (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (n : ℕ) :
    Summable fun y : sys.State ↦
      ((dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ ^ n)
        (dirac (sys.weight_pos hθ₀ hκ₀) sys.root)) y :=
  summable_of_ne_finset_zero fun y hy ↦
    iterate_dualRVTransferOp_dirac_eq_zero_of_length_gt sys hθ₀ hθ₁ hκ₀ hκ₁ n (by
      by_contra hle
      exact hy ((sys.finite_length_le _).mem_toFinset.mpr (not_lt.mp hle)))

/-- General right-visible counting identity (`def:RV-system`, `lem:Tv-iterates-count`): summing
`(T_1^*)^n δ_{x_∅}` over all states equals `a_n = legalHistoryCount sys n`. -/
theorem tsum_iterate_dualRVTransferOp_dirac (sys : RightVisibleSystem) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (n : ℕ) :
    ∑' y : sys.State,
      ((dualRVTransferOp sys hθ₀ hθ₁ hκ₀ hκ₁ ^ n)
        (dirac (sys.weight_pos hθ₀ hκ₀) sys.root)) y = (legalHistoryCount sys n : ℂ) := by
  rw [tsum_eq_sum (s := (sys.finite_length_le (sys.length sys.root + n)).toFinset) fun y hy ↦
    iterate_dualRVTransferOp_dirac_eq_zero_of_length_gt sys hθ₀ hθ₁ hκ₀ hκ₁ n (by
      by_contra hle
      exact hy ((sys.finite_length_le _).mem_toFinset.mpr (not_lt.mp hle)))]
  simp_rw [iterate_dualRVTransferOp_dirac_apply, ← Nat.cast_sum,
    card_forwardHistory_eq_sum_snocHistory]

end LegalHistories

section AvoidanceHistoryBijection

/-- Construct an `AvoidanceState v` directly from a `v`-avoiding permutation `π : Perm (Fin n)`. -/
def avoidanceStateOfPerm (v : PatternPerm) {n : ℕ} (π : Perm (Fin n))
    (hπ : π.AvoidsPattern v) : AvoidanceState v := ⟨n, π, hπ⟩

@[simp] theorem avoidanceStateOfPerm_zero (v : PatternPerm) (π : Perm (Fin 0))
    (hπ : π.AvoidsPattern v) : avoidanceStateOfPerm v π hπ = AvoidanceState.empty v := by
  have hpi : π = 1 := Subsingleton.elim _ _; subst hpi; rfl

theorem snocHistory_avoidance_length_eq (v : PatternPerm) :
    ∀ (n : ℕ) (y : AvoidanceState v), SnocHistory (avoidanceGrowthSystem v) n y → y.length = n
  | 0, _, ⟨hy⟩ => by rw [← hy]; rfl
  | n + 1, y, ⟨x, r, ⟨hstep⟩, hx⟩ => by
      have hlen_x := snocHistory_avoidance_length_eq v n x.1 hx
      have hlen_step := (avoidanceGrowthSystem v).length_step x.1 r
      rw [hstep] at hlen_step; change y.length = x.1.length + 1 at hlen_step; omega

/-- Every `v`-avoiding permutation `π : Perm (Fin n)` is reached by a unique legal insertion
history in `SnocHistory (avoidanceGrowthSystem v) n (avoidanceStateOfPerm v π hπ)`
(`\eqref{eq:Hn_Av}`). -/
theorem existsUnique_snocHistory_avoidance (v : PatternPerm) :
    ∀ (n : ℕ) (π : Perm (Fin n)) (hπ : π.AvoidsPattern v),
      Nonempty (SnocHistory (avoidanceGrowthSystem v) n (avoidanceStateOfPerm v π hπ)) ∧
      Subsingleton (SnocHistory (avoidanceGrowthSystem v) n (avoidanceStateOfPerm v π hπ)) := by
  intro n; induction n with
  | zero => intro π hπ; exact ⟨⟨⟨(avoidanceStateOfPerm_zero v π hπ).symm⟩⟩, ⟨fun ⟨_⟩ ⟨_⟩ ↦ rfl⟩⟩
  | succ n ih =>
    intro σ hσ
    let pair := (rightInsertStepEquiv n).symm σ
    have hins_eq : rightInsert pair.1 pair.2 = σ := (rightInsertStepEquiv n).apply_symm_apply σ
    have hπ : pair.1.AvoidsPattern v := avoidsPattern_of_rightInsert (hins_eq.symm ▸ hσ)
    have hr : pair.2 ∈ (avoidanceStateOfPerm v pair.1 hπ).admissibleRanks :=
      (mem_legalRanks_iff_avoidsPattern_rightInsert hπ pair.2).mpr (hins_eq.symm ▸ hσ)
    let x₀_mem : ((avoidanceGrowthSystem v).finite_length_le
        ((avoidanceGrowthSystem v).length (avoidanceStateOfPerm v σ hσ))).toFinset :=
      ⟨avoidanceStateOfPerm v pair.1 hπ,
        ((avoidanceGrowthSystem v).finite_length_le _).mem_toFinset.mpr
          (by change n ≤ n + 1; omega)⟩
    have hstep_eq : (avoidanceGrowthSystem v).step x₀_mem.1 ⟨pair.2, hr⟩ =
        avoidanceStateOfPerm v σ hσ :=
      AvoidanceState.toSigma_injective v (Sigma.ext rfl (heq_of_eq hins_eq))
    obtain ⟨⟨h₀⟩, hsub⟩ := ih pair.1 hπ
    have hcanon : ∀ h : SnocHistory (avoidanceGrowthSystem v) (n + 1) (avoidanceStateOfPerm v σ hσ),
        h = ⟨x₀_mem, ⟨pair.2, hr⟩, ⟨hstep_eq⟩, h₀⟩ := by
      rintro ⟨x, r, ⟨hstep⟩, hx⟩
      have hx_len : x.1.length = n := snocHistory_avoidance_length_eq v n x.1 hx
      rcases x with ⟨⟨lx, px, ax⟩, hx_mem⟩; dsimp at hx_len; subst lx
      have hstep_perm : rightInsert px r.1 = σ := by injection hstep with _ hp
      have hpair_eq := (rightInsertStepEquiv n).injective
        (show rightInsertStepEquiv n (px, r.1) = rightInsertStepEquiv n pair from
          hstep_perm.trans hins_eq.symm)
      have hpx : px = pair.1 := congrArg Prod.fst hpair_eq
      have hr1 : r.1 = pair.2 := congrArg Prod.snd hpair_eq
      subst hpx; have hr_eq : r = ⟨pair.2, hr⟩ := Subtype.ext hr1; subst hr_eq
      have hhx : hx = h₀ := hsub.elim hx h₀; subst hhx; rfl
    exact ⟨⟨⟨x₀_mem, ⟨pair.2, hr⟩, ⟨hstep_eq⟩, h₀⟩⟩, ⟨fun a b ↦ (hcanon a).trans (hcanon b).symm⟩⟩

/-- Cardinality of `SnocHistory (avoidanceGrowthSystem v) n y`: `1` when `y.length = n`, and `0`
otherwise. -/
theorem card_snocHistory_avoidance (v : PatternPerm) (n : ℕ) (y : AvoidanceState v) :
    Fintype.card (SnocHistory (avoidanceGrowthSystem v) n y) = if y.length = n then 1 else 0 := by
  by_cases hlen : y.length = n
  · simp only [hlen, ↓reduceIte]; rcases y with ⟨ly, py, ay⟩; dsimp at hlen; subst ly
    obtain ⟨⟨h₀⟩, hsub⟩ := existsUnique_snocHistory_avoidance v n py ay
    exact Fintype.card_eq_one_iff.mpr ⟨h₀, fun h ↦ hsub.elim h h₀⟩
  · have : IsEmpty (SnocHistory (avoidanceGrowthSystem v) n y) :=
      ⟨fun h ↦ hlen (snocHistory_avoidance_length_eq v n y h)⟩
    simp [hlen]

/-- Number `|\Av_n(v)|` of permutations `π : Equiv.Perm (Fin n)` avoiding `v`. -/
noncomputable def avoidsCount (v : PatternPerm) (n : ℕ) : ℕ := by
  classical exact ((Finset.univ : Finset (Perm (Fin n))).filter fun π ↦ π.AvoidsPattern v).card

theorem summable_iterate_dualAvoidanceTransferOp_dirac (v : PatternPerm) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (n : ℕ) :
    Summable fun y : AvoidanceState v ↦
      ((dualAvoidanceTransferOp v hθ₀ hθ₁ hκ₀ hκ₁ ^ n)
        (dirac ((avoidanceGrowthSystem v).weight_pos hθ₀ hκ₀) (AvoidanceState.empty v))) y :=
  summable_iterate_dualRVTransferOp_dirac (avoidanceGrowthSystem v) hθ₀ hθ₁ hκ₀ hκ₁ n

/-- **Lemma `lem:Tv-iterates-count`**: for every classical pattern `v` and every `n : ℕ`,
evaluating `(T_{v,1}^*)^n δ_{x_∅}` against the constant `1` function equals `|\Av_n(v)|`. -/
theorem tsum_iterate_dualAvoidanceTransferOp_dirac (v : PatternPerm) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (n : ℕ) :
    ∑' y : AvoidanceState v,
      ((dualAvoidanceTransferOp v hθ₀ hθ₁ hκ₀ hκ₁ ^ n)
        (dirac ((avoidanceGrowthSystem v).weight_pos hθ₀ hκ₀) (AvoidanceState.empty v))) y =
      (avoidsCount v n : ℂ) := by
  classical
  have hterm : ∀ y : AvoidanceState v,
      ((dualAvoidanceTransferOp v hθ₀ hθ₁ hκ₀ hκ₁ ^ n)
        (dirac ((avoidanceGrowthSystem v).weight_pos hθ₀ hκ₀) (AvoidanceState.empty v))) y =
      ((if y.length = n then 1 else 0 : ℕ) : ℂ) := fun y ↦ by
    change ((dualRVTransferOp (avoidanceGrowthSystem v) hθ₀ hθ₁ hκ₀ hκ₁ ^ n)
      (dirac ((avoidanceGrowthSystem v).weight_pos hθ₀ hκ₀) (avoidanceGrowthSystem v).root)) y = _
    rw [iterate_dualRVTransferOp_dirac_apply (avoidanceGrowthSystem v) hθ₀ hθ₁ hκ₀ hκ₁ n y,
      card_snocHistory_avoidance v n y]
  simp_rw [hterm]
  let S : Finset (AvoidanceState v) := ((avoidanceGrowthSystem v).finite_length_le n).toFinset
  rw [tsum_eq_sum (s := S) (fun y hy ↦ by
    have : ¬ y.length ≤ n := fun hle ↦
      hy (((avoidanceGrowthSystem v).finite_length_le n).mem_toFinset.mpr hle)
    simp [show y.length ≠ n by omega])]
  let levelN : Finset (AvoidanceState v) := S.filter fun y ↦ y.length = n
  rw [show (∑ y ∈ S, ((if y.length = n then 1 else 0 : ℕ) : ℂ)) = (levelN.card : ℂ) by
    rw [← Nat.cast_sum]; exact congrArg Nat.cast (by simp [levelN, Finset.sum_boole])]
  congr 1
  refine Finset.card_bij
    (fun (y : AvoidanceState v) (hy : y ∈ levelN) ↦ (Finset.mem_filter.mp hy).2 ▸ y.perm)
    (fun y hy ↦ by
      have hlen := (Finset.mem_filter.mp hy).2; rcases y with ⟨ly, py, ay⟩
      dsimp at hlen; subst ly; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ay⟩)
    (fun y₁ hy₁ y₂ hy₂ heq ↦ by
      have h₁ := (Finset.mem_filter.mp hy₁).2; have h₂ := (Finset.mem_filter.mp hy₂).2
      rcases y₁ with ⟨l₁, _, _⟩; rcases y₂ with ⟨l₂, _, _⟩
      dsimp at h₁ h₂ heq; subst l₁ l₂; dsimp at heq; subst heq; rfl)
    (fun π hπ ↦ ⟨avoidanceStateOfPerm v π (Finset.mem_filter.mp hπ).2,
      Finset.mem_filter.mpr ⟨((avoidanceGrowthSystem v).finite_length_le n).mem_toFinset.mpr
        (show (avoidanceGrowthSystem v).length (avoidanceStateOfPerm v π _) ≤ n from le_rfl),
        rfl⟩, rfl⟩)

end AvoidanceHistoryBijection

section MainTheoremAndCorollary

/-- Ordinary generating function `F_v(z) = ∑_{n ≥ 0} |\Av_n(v)| z^n` (`thm:MT-operator`). -/
noncomputable def avoidanceGeneratingSeries (v : PatternPerm) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (avoidsCount v n : ℂ) * z ^ n

/-- **Theorem `thm:MT-operator` (exponential growth bound)**:
`|\Av_n(v)|^{1/n} ≤ marcusTardosConst v`. -/
theorem avoidanceCount_pow_one_div_le (v : PatternPerm) {n : ℕ} (hn : 1 ≤ n) :
    (avoidsCount v n : ℝ) ^ ((1 : ℝ) / (n : ℝ)) ≤ (Equiv.Perm.marcusTardosConst v : ℝ) := by
  have hcard : (avoidsCount v n : ℝ) ≤ (Equiv.Perm.marcusTardosConst v : ℝ) ^ n := by
    exact_mod_cast Equiv.Perm.card_avoidsPattern_le v n
  have hpos_n : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hcard (one_div_nonneg.mpr hpos_n.le)
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hpos_n.ne',
    Real.rpow_one] at hrpow

private lemma ennreal_rpow_one_div_le {a b : ℝ≥0∞} {n : ℕ} (hn : n ≠ 0) (hab : a ≤ b ^ n) :
    a ^ ((1 : ℝ) / (n : ℝ)) ≤ b := by
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  calc a ^ ((1 : ℝ) / (n : ℝ)) ≤ (b ^ n) ^ ((1 : ℝ) / (n : ℝ)) :=
        ENNReal.rpow_le_rpow hab (by positivity)
    _ = (b ^ (n : ℝ)) ^ ((1 : ℝ) / (n : ℝ)) := by rw [ENNReal.rpow_natCast]
    _ = b ^ ((n : ℝ) * ((1 : ℝ) / (n : ℝ))) := by rw [← ENNReal.rpow_mul]
    _ = b := by rw [mul_one_div_cancel hne, ENNReal.rpow_one]

/-- **Theorem `thm:MT-operator` (limsup bound)**:
`limsup_{n → ∞} |\Av_n(v)|^{1/n} ≤ marcusTardosConst v`. -/
theorem limsup_avoidanceCount_rpow_le (v : PatternPerm) :
    Filter.limsup (fun n : ℕ ↦ ((avoidsCount v n : ℝ≥0∞) ^ ((1 : ℝ) / (n : ℝ)))) Filter.atTop ≤
      (Equiv.Perm.marcusTardosConst v : ℝ≥0∞) :=
  Filter.limsup_le_of_le (h := Filter.eventually_atTop.2 ⟨1, fun _ hn ↦
    ennreal_rpow_one_div_le (by omega) (by
      dsimp only [avoidsCount]; exact_mod_cast Equiv.Perm.card_avoidsPattern_le v _)⟩)

/-- **Theorem `thm:MT-operator` (finite exponential growth rate)**:
`limsup |\Av_n(v)|^{1/n} < ∞`. -/
theorem limsup_avoidanceCount_rpow_lt_top (v : PatternPerm) :
    Filter.limsup (fun n : ℕ ↦ ((avoidsCount v n : ℝ≥0∞) ^ ((1 : ℝ) / (n : ℝ)))) Filter.atTop <
      ⊤ :=
  lt_of_le_of_lt (limsup_avoidanceCount_rpow_le v) (ENNReal.natCast_lt_top _)

private lemma avoidanceSeries_radius_bound (v : PatternPerm) :
    let R_v : ℝ := 1 / (Equiv.Perm.marcusTardosConst v : ℝ)
    0 < R_v ∧
      let p : FormalMultilinearSeries ℂ ℂ ℂ := fun n ↦
        ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (avoidsCount v n : ℂ)
      ∀ z ∈ Metric.ball (0 : ℂ) R_v, z ∈ Metric.eball (0 : ℂ) p.radius := by
  let C : ℝ := (Equiv.Perm.marcusTardosConst v : ℝ)
  have hC_pos : 0 < C := Nat.cast_pos.mpr (Equiv.Perm.marcusTardosConst_pos v)
  let R_v : ℝ := 1 / C
  refine ⟨by positivity, fun z hz ↦ ?_⟩
  let p : FormalMultilinearSeries ℂ ℂ ℂ := fun n ↦
    ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (avoidsCount v n : ℂ)
  let rNN : ℝ≥0 := ⟨R_v, (by positivity : 0 ≤ R_v)⟩
  have hrad : (rNN : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound 1 fun n ↦ ?_
    rw [ContinuousMultilinearMap.norm_mkPiRing, Complex.norm_natCast]
    have hcard : (avoidsCount v n : ℝ) ≤ C ^ n := by
      dsimp only [avoidsCount, C]; exact_mod_cast Equiv.Perm.card_avoidsPattern_le v n
    calc (avoidsCount v n : ℝ) * (rNN : ℝ) ^ n ≤ C ^ n * (1 / C) ^ n := by
          rw [show (rNN : ℝ) = 1 / C from rfl]; gcongr
      _ = 1 := by rw [← mul_pow, mul_one_div_cancel hC_pos.ne', one_pow]
  rw [Metric.mem_ball, dist_zero_right] at hz; rw [Metric.mem_eball, edist_zero_right]
  exact lt_of_lt_of_le (by exact_mod_cast hz : (‖z‖₊ : ℝ≥0∞) < rNN) hrad

/-- **Theorem `thm:MT-operator` (analyticity in a disc)**:
`F_v(z)` is analytic on `Metric.ball 0 R_v`. -/
theorem avoidanceGeneratingSeries_analyticOnNhd (v : PatternPerm) :
    ∃ R_v : ℝ, 0 < R_v ∧ AnalyticOnNhd ℂ (avoidanceGeneratingSeries v) (Metric.ball 0 R_v) := by
  obtain ⟨hR_pos, hball⟩ := avoidanceSeries_radius_bound v
  let p : FormalMultilinearSeries ℂ ℂ ℂ := fun n ↦
    ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (avoidsCount v n : ℂ)
  rw [show avoidanceGeneratingSeries v = p.sum from
    funext fun z ↦ by simp [avoidanceGeneratingSeries, FormalMultilinearSeries.sum, p, mul_comm]]
  exact ⟨_, hR_pos, fun z hz ↦ p.analyticOnNhd z (hball z hz)⟩

/-- **Theorem `thm:MT-operator` (series summability on a disc)**: `∑ |\Av_n(v)| z^n` is summable
for all `z ∈ Metric.ball 0 R_v`. -/
theorem avoidanceGeneratingSeries_summable (v : PatternPerm) :
    ∃ R_v : ℝ, 0 < R_v ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R_v, Summable (fun n : ℕ ↦ (avoidsCount v n : ℂ) * z ^ n) := by
  obtain ⟨hR_pos, hball⟩ := avoidanceSeries_radius_bound v
  let p : FormalMultilinearSeries ℂ ℂ ℂ := fun n ↦
    ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (avoidsCount v n : ℂ)
  exact ⟨_, hR_pos, fun z hz ↦ by simpa [p, mul_comm] using p.summable (hball z hz)⟩

/-- **Theorem `thm:MT-operator` (equivalence of analyticity near `0` and finite exponential growth
rate)**: `F_v(z)` is summable and analytic on a positive disc `Metric.ball 0 R_v` iff
`limsup_{n → ∞} |\Av_n(v)|^{1/n} < ∞`. -/
theorem avoidanceGeneratingSeries_analytic_iff_limsup_lt_top (v : PatternPerm) :
    (∃ R_v : ℝ, 0 < R_v ∧
      (∀ z ∈ Metric.ball (0 : ℂ) R_v, Summable (fun n : ℕ ↦ (avoidsCount v n : ℂ) * z ^ n)) ∧
      AnalyticOnNhd ℂ (avoidanceGeneratingSeries v) (Metric.ball 0 R_v)) ↔
      Filter.limsup (fun n : ℕ ↦ ((avoidsCount v n : ℝ≥0∞) ^ ((1 : ℝ) / (n : ℝ)))) Filter.atTop <
        ⊤ := by
  constructor
  · rintro ⟨R_v, hR_pos, hsum, _⟩
    let r : ℝ := R_v / 2; have hr_pos : 0 < r := by positivity
    have hmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) R_v := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      dsimp [r]; linarith
    have hev : ∀ᶠ n : ℕ in Filter.atTop, ‖(avoidsCount v n : ℂ) * (r : ℂ) ^ n‖ < 1 :=
      (hsum (r : ℂ) hmem).tendsto_atTop_zero.norm.eventually (gt_mem_nhds (by simp))
    have hbdd : ∀ᶠ n : ℕ in Filter.atTop,
        ((avoidsCount v n : ℝ≥0∞) ^ ((1 : ℝ) / (n : ℝ))) ≤ ENNReal.ofReal (1 / r) := by
      filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hn _
      have hnorm : (avoidsCount v n : ℝ) * r ^ n ≤ 1 := by
        simpa [Complex.norm_real, Real.norm_of_nonneg hr_pos.le] using hn.le
      refine ennreal_rpow_one_div_le (by omega) ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [one_div, inv_pow, ← one_div]; exact (le_div_iff₀ (pow_pos hr_pos n)).mpr hnorm
    exact lt_of_le_of_lt (Filter.limsup_le_of_le (h := hbdd)) ENNReal.ofReal_lt_top
  · intro _
    obtain ⟨R_v, hR_pos, hsum⟩ := avoidanceGeneratingSeries_summable v
    obtain ⟨R', hR', hana⟩ := avoidanceGeneratingSeries_analyticOnNhd v
    exact ⟨min R_v R', lt_min hR_pos hR',
      fun z hz ↦ hsum z (Metric.ball_subset_ball (min_le_left _ _) hz),
      hana.mono (Metric.ball_subset_ball (min_le_right _ _))⟩

/-- **Theorem `thm:MT-operator` (operator-Neumann representation)**: for every `z : ℂ`,
`F_v(z) = ∑' n : ℕ, z ^ n * ∑' y, ((T_{v,1}^*)^n δ_{x_∅})(y)`. -/
theorem avoidanceGeneratingSeries_eq_neumann_tsum (v : PatternPerm) {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (z : ℂ) :
    avoidanceGeneratingSeries v z =
      ∑' n : ℕ, z ^ n *
        ∑' y : AvoidanceState v,
          ((dualAvoidanceTransferOp v hθ₀ hθ₁ hκ₀ hκ₁ ^ n)
            (dirac ((avoidanceGrowthSystem v).weight_pos hθ₀ hκ₀)
              (AvoidanceState.empty v))) y := by
  unfold avoidanceGeneratingSeries
  exact tsum_congr fun n ↦ by
    rw [tsum_iterate_dualAvoidanceTransferOp_dirac v hθ₀ hθ₁ hκ₀ hκ₁ n, mul_comm]

/-- **Corollary `cor:SW-from-RV` (Operator-theoretic Stanley--Wilf for classical patterns)**:
for every classical pattern `v : PatternPerm`, `avoidanceGrowthSystem v` is a
`RightVisibleSystem`, `T_{v,z}` is quasi-compact for `‖z‖ ≤ 1`, dual iterates recover `|\Av_n(v)|`,
`F_v(z)` is analytic on `Metric.ball 0 R_v`, and `limsup |\Av_n(v)|^{1/n} < ∞`. -/
theorem stanleyWilf_from_rightVisible (v : PatternPerm) :
    ∃ (θ κ R_v : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1), 0 < R_v ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 →
        (avoidanceTransferOp v hθ₀ hθ₁ hκ₀ hκ₁ z).IsQuasiCompactOperator) ∧
      (∀ n : ℕ,
        ∑' y : AvoidanceState v,
          ((dualAvoidanceTransferOp v hθ₀ hθ₁ hκ₀ hκ₁ ^ n)
            (dirac ((avoidanceGrowthSystem v).weight_pos hθ₀ hκ₀)
              (AvoidanceState.empty v))) y = (avoidsCount v n : ℂ)) ∧
      AnalyticOnNhd ℂ (avoidanceGeneratingSeries v) (Metric.ball 0 R_v) ∧
      Filter.limsup (fun n : ℕ ↦ ((avoidsCount v n : ℝ≥0∞) ^ ((1 : ℝ) / (n : ℝ)))) Filter.atTop <
        ⊤ := by
  obtain ⟨θ, κ, hθ₀, hθ₁, hκ₀, hκ₁, hqc⟩ := avoidanceGrowthSystem_quasiCompact v
  obtain ⟨R_v, hR_pos, hana⟩ := avoidanceGeneratingSeries_analyticOnNhd v
  exact ⟨θ, κ, R_v, hθ₀, hθ₁, hκ₀, hκ₁, hR_pos, hqc,
    fun n ↦ tsum_iterate_dualAvoidanceTransferOp_dirac v hθ₀ hθ₁ hκ₀ hκ₁ n, hana,
    limsup_avoidanceCount_rpow_lt_top v⟩

/-- **Corollary `cor:SW-from-RV` (full operator-Neumann refinement)**: extends
`stanleyWilf_from_rightVisible` with operator Neumann-series summability on `Metric.ball 0 R_v`,
scalar counting-series summability on `Metric.ball 0 R_v`, and the Neumann-series identity
expressing `F_v(z)` in terms of iterates of `dualAvoidanceTransferOp`. -/
theorem stanleyWilf_from_rightVisible_neumann (v : PatternPerm) :
    ∃ (θ κ R_v : ℝ) (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1), 0 < R_v ∧
      (∀ z : ℂ, ‖z‖ ≤ 1 →
        (avoidanceTransferOp v hθ₀ hθ₁ hκ₀ hκ₁ z).IsQuasiCompactOperator) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) R_v,
        Summable (fun n : ℕ ↦ z ^ n • (dualAvoidanceTransferOp v hθ₀ hθ₁ hκ₀ hκ₁ ^ n))) ∧
      (∀ n : ℕ,
        ∑' y : AvoidanceState v,
          ((dualAvoidanceTransferOp v hθ₀ hθ₁ hκ₀ hκ₁ ^ n)
            (dirac ((avoidanceGrowthSystem v).weight_pos hθ₀ hκ₀)
              (AvoidanceState.empty v))) y = (avoidsCount v n : ℂ)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) R_v,
        Summable (fun n : ℕ ↦ (avoidsCount v n : ℂ) * z ^ n)) ∧
      (∀ z : ℂ,
        avoidanceGeneratingSeries v z =
          ∑' n : ℕ, z ^ n *
            ∑' y : AvoidanceState v,
              ((dualAvoidanceTransferOp v hθ₀ hθ₁ hκ₀ hκ₁ ^ n)
                (dirac ((avoidanceGrowthSystem v).weight_pos hθ₀ hκ₀)
                  (AvoidanceState.empty v))) y) ∧
      AnalyticOnNhd ℂ (avoidanceGeneratingSeries v) (Metric.ball 0 R_v) ∧
      Filter.limsup (fun n : ℕ ↦ ((avoidsCount v n : ℝ≥0∞) ^ ((1 : ℝ) / (n : ℝ)))) Filter.atTop <
        ⊤ := by
  obtain ⟨θ, κ, R₁, hθ₀, hθ₁, hκ₀, hκ₁, hR₁, hqc, hsumOp, _⟩ :=
    abstract_rightVisible_growth (avoidanceGrowthSystem v)
  obtain ⟨R₂, hR₂, hsumSer⟩ := avoidanceGeneratingSeries_summable v
  obtain ⟨R₃, hR₃, hana⟩ := avoidanceGeneratingSeries_analyticOnNhd v
  refine ⟨θ, κ, min R₁ (min R₂ R₃), hθ₀, hθ₁, hκ₀, hκ₁, lt_min hR₁ (lt_min hR₂ hR₃), hqc,
    fun z hz ↦ hsumOp z (Metric.ball_subset_ball (min_le_left _ _) hz),
    fun n ↦ tsum_iterate_dualAvoidanceTransferOp_dirac v hθ₀ hθ₁ hκ₀ hκ₁ n,
    fun z hz ↦ hsumSer z (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz),
    fun z ↦ avoidanceGeneratingSeries_eq_neumann_tsum v hθ₀ hθ₁ hκ₀ hκ₁ z,
    hana.mono (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))),
    limsup_avoidanceCount_rpow_lt_top v⟩

/-- Concrete non-degenerate witness for `v = PatternPerm.perm231` at length `n = 3`:
`|\Av_3(231)| = 5` (Catalan number `C_3 = 5`), and for all `0 < θ < 1` and `0 < κ < 1`, the
third dual iterate evaluates to `5`. -/
theorem countingSeries_witness_perm231 {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) :
    avoidsCount PatternPerm.perm231 3 = 5 ∧
      ∑' y : AvoidanceState PatternPerm.perm231,
        ((dualAvoidanceTransferOp PatternPerm.perm231 hθ₀ hθ₁ hκ₀ hκ₁ ^ 3)
          (dirac ((avoidanceGrowthSystem PatternPerm.perm231).weight_pos hθ₀ hκ₀)
            (AvoidanceState.empty PatternPerm.perm231))) y = 5 := by
  classical
  have hchar : ∀ σ : Perm (Fin 3), ¬ σ.AvoidsPattern PatternPerm.perm231 →
      σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0 := fun σ hnot ↦ by
    rw [Equiv.Perm.avoidsPattern_perm231_iff] at hnot; push Not at hnot
    rcases hnot with ⟨i, j, k, hij, hjk, hki, hij'⟩
    have : i = 0 := Fin.ext (by omega); have : j = 1 := Fin.ext (by omega)
    have : k = 2 := Fin.ext (by omega); subst i j k
    have := (σ 0).isLt; have := (σ 1).isLt; have := (σ 2).isLt
    change (σ 2).val < (σ 0).val at hki; change (σ 0).val < (σ 1).val at hij'
    exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
  let p0 : Perm (Fin 3) := PatternPerm.perm231.perm
  have hp0_not : ¬ p0.AvoidsPattern PatternPerm.perm231 := by
    rw [Equiv.Perm.avoidsPattern_iff, not_not]; exact Equiv.Perm.perm231_witness_fin3.1
  have hp0_vals := hchar p0 hp0_not
  have hbad : ((Finset.univ : Finset (Perm (Fin 3))).filter
      fun π ↦ ¬ π.AvoidsPattern PatternPerm.perm231) = {p0} := by
    ext π; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hnot ↦ Equiv.ext fun x ↦ by
      have hv := hchar π hnot; fin_cases x <;>
        first | exact hv.1.trans hp0_vals.1.symm | exact hv.2.1.trans hp0_vals.2.1.symm |
          exact hv.2.2.trans hp0_vals.2.2.symm, fun h ↦ h ▸ hp0_not⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Perm (Fin 3))))
    (p := fun π ↦ π.AvoidsPattern PatternPerm.perm231)
  have hcard5 : avoidsCount PatternPerm.perm231 3 = 5 := by
    rw [hbad, Finset.card_singleton, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at hsum
    change avoidsCount PatternPerm.perm231 3 + 1 = Nat.factorial 3 at hsum
    norm_num [Nat.factorial] at hsum; omega
  exact ⟨hcard5, by
    rw [tsum_iterate_dualAvoidanceTransferOp_dirac PatternPerm.perm231 hθ₀ hθ₁ hκ₀ hκ₁ 3, hcard5]
    norm_num⟩

end MainTheoremAndCorollary

section AllPermRemark

/-- **Remark `rem:noncontinuous-count` (factorial legal-history count)**: for
`allPermGrowthSystem`, the number of legal insertion histories of length `n` is `n!`. -/
theorem legalHistoryCount_allPerm (n : ℕ) :
    legalHistoryCount allPermGrowthSystem n = n.factorial := by
  induction n with
  | zero => change Fintype.card Unit = 1; simp
  | succ n ih =>
      have hlen : ∀ h : ForwardHistory allPermGrowthSystem n, h.endpoint.1 = n := fun h ↦ by
        have hlen' := forwardHistory_length_endpoint allPermGrowthSystem n h
        change h.endpoint.1 = 0 + n at hlen'; omega
      have hext : ∀ h : ForwardHistory allPermGrowthSystem n,
          Fintype.card (allPermGrowthSystem.Ext h.endpoint) = n + 1 := fun h ↦ by
        change Fintype.card (Fin (h.endpoint.1 + 1)) = n + 1; rw [Fintype.card_fin, hlen h]
      rw [legalHistoryCount, Fintype.card_congr (forwardHistorySuccEquiv allPermGrowthSystem n),
        Fintype.card_sigma]; simp_rw [hext]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm,
        ← legalHistoryCount, ih, Nat.factorial_succ]

/-- **Remark `rem:noncontinuous-count` (all-permutations dual iterate)**: summing
`(T_1^*)^n δ_{x_∅}` for `allPermGrowthSystem` equals `n!`. -/
theorem tsum_iterate_dualAllPermTransferOp_dirac {θ κ : ℝ}
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hκ₀ : 0 < κ) (hκ₁ : κ < 1) (n : ℕ) :
    ∑' y : allPermGrowthSystem.State,
      ((dualRVTransferOp allPermGrowthSystem hθ₀ hθ₁ hκ₀ hκ₁ ^ n)
        (dirac (allPermGrowthSystem.weight_pos hθ₀ hκ₀) allPermGrowthSystem.root)) y =
      (n.factorial : ℂ) := by
  rw [tsum_iterate_dualRVTransferOp_dirac allPermGrowthSystem hθ₀ hθ₁ hκ₀ hκ₁ n,
    legalHistoryCount_allPerm]

/-- **Remark `rem:noncontinuous-count` (divergence of `∑ n! z^n`)**: for every `z ≠ 0`,
`∑_{n ≥ 0} n! z^n` is not summable. -/
theorem not_summable_factorial_series {z : ℂ} (hz : z ≠ 0) :
    ¬ Summable (fun n : ℕ ↦ (n.factorial : ℂ) * z ^ n) := by
  intro hsum
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ‖z‖)
  have hN_ge : 1 ≤ (N : ℝ) * ‖z‖ := by linarith [(div_lt_iff₀ hz_pos).mp hN]
  have hge : ∀ k : ℕ, (N.factorial : ℝ) * ‖z‖ ^ N ≤
      ‖((N + k).factorial : ℂ) * z ^ (N + k)‖ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
        have hstep_pos : 1 ≤ ((N + k + 1 : ℕ) : ℝ) * ‖z‖ := hN_ge.trans (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.le_add_right N (k + 1)) hz_pos.le)
        rw [norm_mul, Complex.norm_natCast, Complex.norm_pow] at ih ⊢
        rw [show N + (k + 1) = (N + k) + 1 by omega, pow_succ]
        calc (N.factorial : ℝ) * ‖z‖ ^ N ≤ ((N + k).factorial : ℝ) * ‖z‖ ^ (N + k) := ih
          _ ≤ (((N + k).factorial : ℝ) * ‖z‖ ^ (N + k)) * (((N + k + 1 : ℕ) : ℝ) * ‖z‖) :=
                le_mul_of_one_le_right (by positivity) hstep_pos
          _ = ((N + k + 1).factorial : ℝ) * (‖z‖ ^ (N + k) * ‖z‖) := by
                rw [Nat.factorial_succ]; push_cast; ring
  have hc_pos : 0 < (N.factorial : ℝ) * ‖z‖ ^ N :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos N)) (pow_pos hz_pos N)
  have htend := hsum.tendsto_atTop_zero.norm; rw [norm_zero] at htend
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp htend ((N.factorial : ℝ) * ‖z‖ ^ N) hc_pos
  have hlt := hM (N + M) (Nat.le_add_left _ _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt; linarith [hge M]

/-- **Remark `rem:noncontinuous-count` (nowhere-analytic factorial OGF)**:
`z ↦ ∑' n : ℕ, (n.factorial : ℂ) * z ^ n` is not analytic on any `Metric.ball 0 R` (`R > 0`). -/
theorem not_analyticOnNhd_factorial_series :
    ¬ ∃ R : ℝ, 0 < R ∧
      AnalyticOnNhd ℂ (fun z : ℂ ↦ ∑' n : ℕ, (n.factorial : ℂ) * z ^ n) (Metric.ball 0 R) := by
  rintro ⟨R, hR_pos, hana⟩
  have hf0 : (∑' n : ℕ, (n.factorial : ℂ) * (0 : ℂ) ^ n) = 1 := by
    rw [tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]]; simp
  have hf_ne : ∀ z : ℂ, z ≠ 0 → (∑' n : ℕ, (n.factorial : ℂ) * z ^ n) = 0 := fun z hz ↦
    tsum_eq_zero_of_not_summable (not_summable_factorial_series hz)
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    (Metric.continuousAt_iff.mp (hana 0 (Metric.mem_ball_self hR_pos)).continuousAt) 1 one_pos
  let z : ℂ := ((min δ R / 2 : ℝ) : ℂ); have hz_pos : 0 < min δ R / 2 := by positivity
  have hnorm_lt := hδ (show dist z 0 < δ by
    rw [dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hz_pos.le]
    linarith [min_le_left δ R])
  rw [hf_ne z (Complex.ofReal_ne_zero.mpr hz_pos.ne'), hf0, dist_zero_left, norm_one] at hnorm_lt
  exact lt_irrefl (1 : ℝ) hnorm_lt

end AllPermRemark

end Papers.arxiv_2511_06118
