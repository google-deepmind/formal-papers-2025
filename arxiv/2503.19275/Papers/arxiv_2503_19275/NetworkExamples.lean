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

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cylindrical Network Cuts and Figure 1 / Figure 2 Realizations

Formalization of `Definition 3.1` and the explicit benchmark networks
from Figure 1 and Figure 2 of David
Whiting, *Boundary measurements of positive networks on a cylinder of maximal rank 2 and 3*,
`arXiv:2503.19275`.

## Main declarations

- `cutNetwork` (`Definition 3.1`): induced subnetwork `N_t` on `Circle × [a, t]` obtained by
  intersecting a strictly axially monotone network `N` with `Circle × [a, t]`.
- `figure1Network`, `figure1Network_isPerfect`, `figure1Network_isBoundaryMeasurementMatrix`:
  explicit `14`-vertex, `15`-edge perfect cylindrical network realizing
  `B = !![1, 2, 1; 1, 2, 1; 0, 1, 1]`.
- `figure1CutNetwork_isBoundaryMeasurementMatrix`: cutting `figure1Network` at `t = 3 / 5`
  produces the `2`-sink subnetwork `N_t` realizing `M_t = !![1, 1; 1, 1; 0, 1]`.
-/

public section

namespace Papers.arxiv_2503_19275

private lemma circleExp_injective_of_Ico_ex {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1)
    (h : Circle.exp x = Circle.exp y) : x = y := by
  have hpi : (1 : ℝ) - 0 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
  exact Circle.exp_injOn_Ico hpi ⟨hx0, hx1⟩ ⟨hy0, hy1⟩ h

private lemma arg_circleExp_eq_of_Ico_ex {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Complex.arg ((Circle.exp x : Circle) : ℂ) = x := by
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  exact Circle.arg_exp (by linarith) (by linarith)

/-- **Definition 3.1 (`cutNetwork`)**: Given a cylindrical network `N` on
`S¹ × [a, b]` and a cut height `t ∈ (a, b)`, `cutNetwork` produces the induced subnetwork `N_t` on
`S¹ × [a, t]` whose vertices are `(V ∩ C_t) ∪ (E ∩ ℓ_t)` and whose edges `e_t = e ∩ C_t` inherit
weights `w_t(e_t) = w(e)`. -/
@[expose] noncomputable def cutNetwork (N : CylindricalNetwork)
    (t : ℝ) (hat : N.a < t) (htb : t < N.b) : CylindricalNetwork := by
  let hmon := N.embedE_strictMono
  have hax : ∀ e : N.E, ((N.embedV (N.src e)).2 : ℝ) < ((N.embedV (N.dst e)).2 : ℝ) :=
    N.src_snd_lt_dst_snd
  have hmon_le : ∀ (e : N.E) (s₁ s₂ : Set.Icc (0 : ℝ) 1),
      s₁ ≤ s₂ → ((N.embedE e s₁).2 : ℝ) ≤ ((N.embedE e s₂).2 : ℝ) := by
    intro e s₁ s₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (hmon e s₁ s₂ hlt).le
  let LeftV := {v : N.V // ((N.embedV v).2 : ℝ) ≤ t}
  let CrossE := {e : N.E // ((N.embedV (N.src e)).2 : ℝ) < t ∧ t < ((N.embedV (N.dst e)).2 : ℝ)}
  let LeftE := {e : N.E // ((N.embedV (N.dst e)).2 : ℝ) ≤ t}
  have hex_cross : ∀ e : CrossE,
      ∃ s : Set.Icc (0 : ℝ) 1, 0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧
        ((N.embedE e.1 s).2 : ℝ) = t := by
    intro e
    let clamp : ℝ → Set.Icc (0 : ℝ) 1 := fun x ↦
      ⟨max 0 (min 1 x), by constructor <;> simp⟩
    have hcont : Continuous fun x : ℝ ↦ ((N.embedE e.1 (clamp x)).2 : ℝ) :=
      continuous_subtype_val.comp
        (continuous_snd.comp ((N.embedE e.1).continuous.comp (by fun_prop)))
    have h0 : ((N.embedE e.1 (clamp 0)).2 : ℝ) ≤ t := by
      have hc0 : clamp 0 = ⟨0, by norm_num⟩ := by ext; simp [clamp]
      rw [hc0, N.embedE_zero]; exact e.2.1.le
    have h1 : t ≤ ((N.embedE e.1 (clamp 1)).2 : ℝ) := by
      have hc1 : clamp 1 = ⟨1, by norm_num⟩ := by ext; simp [clamp]
      rw [hc1, N.embedE_one]; exact e.2.2.le
    obtain ⟨s, hs_mem, hs_eq⟩ :=
      intermediate_value_Icc zero_le_one hcont.continuousOn ⟨h0, h1⟩
    have hclamp_s : clamp s = ⟨s, hs_mem⟩ := by
      ext; dsimp [clamp]
      rw [min_eq_right hs_mem.2, max_eq_right hs_mem.1]
    dsimp only at hs_eq
    rw [hclamp_s] at hs_eq
    have hs_pos : 0 < s := by
      refine lt_of_le_of_ne hs_mem.1 fun h0' ↦ ?_
      have hs0 : (⟨s, hs_mem⟩ : Set.Icc (0 : ℝ) 1) = ⟨0, by norm_num⟩ := Subtype.ext h0'.symm
      rw [hs0, N.embedE_zero] at hs_eq
      linarith [e.2.1]
    have hs_lt1 : s < 1 := by
      refine lt_of_le_of_ne hs_mem.2 fun h1' ↦ ?_
      have hs1 : (⟨s, hs_mem⟩ : Set.Icc (0 : ℝ) 1) = ⟨1, by norm_num⟩ := Subtype.ext h1'
      rw [hs1, N.embedE_one] at hs_eq
      linarith [e.2.2]
    exact ⟨⟨s, hs_mem⟩, hs_pos, hs_lt1, hs_eq⟩
  let sCross : CrossE → Set.Icc (0 : ℝ) 1 := fun e ↦ (hex_cross e).choose
  have hsCross_pos : ∀ e : CrossE, 0 < (sCross e : ℝ) := fun e ↦ (hex_cross e).choose_spec.1
  have hsCross_lt1 : ∀ e : CrossE, (sCross e : ℝ) < 1 := fun e ↦ (hex_cross e).choose_spec.2.1
  have hsCross_val : ∀ e : CrossE, ((N.embedE e.1 (sCross e)).2 : ℝ) = t :=
    fun e ↦ (hex_cross e).choose_spec.2.2
  have hLeftE_src : ∀ e : LeftE, ((N.embedV (N.src e.1)).2 : ℝ) ≤ t :=
    fun e ↦ (hax e.1).le.trans e.2
  have hLeftE_le : ∀ (e : LeftE) (τ : Set.Icc (0 : ℝ) 1), ((N.embedE e.1 τ).2 : ℝ) ≤ t := by
    intro e τ
    have hle := hmon_le e.1 τ ⟨1, zero_le_one, le_rfl⟩ τ.2.2
    rw [N.embedE_one e.1] at hle
    exact hle.trans e.2
  let subParam : CrossE → Set.Icc (0 : ℝ) 1 → Set.Icc (0 : ℝ) 1 := fun e τ ↦
    ⟨(τ : ℝ) * (sCross e : ℝ),
     ⟨mul_nonneg τ.2.1 (hsCross_pos e).le,
      (mul_le_of_le_one_left (hsCross_pos e).le τ.2.2).trans (hsCross_lt1 e).le⟩⟩
  have hCrossE_le : ∀ (e : CrossE) (τ : Set.Icc (0 : ℝ) 1),
      ((N.embedE e.1 (subParam e τ)).2 : ℝ) ≤ t := by
    intro e τ
    have hle_p : subParam e τ ≤ sCross e :=
      Subtype.mk_le_mk.mpr (mul_le_of_le_one_left (hsCross_pos e).le τ.2.2)
    have hle := hmon_le e.1 (subParam e τ) (sCross e) hle_p
    rwa [hsCross_val e] at hle
  let cutSrc : LeftE ⊕ CrossE → LeftV ⊕ CrossE := fun e ↦ match e with
    | Sum.inl e => Sum.inl ⟨N.src e.1, hLeftE_src e⟩
    | Sum.inr e => Sum.inl ⟨N.src e.1, e.2.1.le⟩
  let cutDst : LeftE ⊕ CrossE → LeftV ⊕ CrossE := fun e ↦ match e with
    | Sum.inl e => Sum.inl ⟨N.dst e.1, e.2⟩
    | Sum.inr e => Sum.inr e
  let cutEmbedVFun : LeftV ⊕ CrossE → Circle × Set.Icc N.a t := fun v ↦ match v with
    | Sum.inl v =>
        ((N.embedV v.1).1, ⟨((N.embedV v.1).2 : ℝ), (N.embedV v.1).2.2.1, v.2⟩)
    | Sum.inr e =>
        ((N.embedE e.1 (sCross e)).1, ⟨t, hat.le, le_rfl⟩)
  have hcut_embedV_inj : Function.Injective cutEmbedVFun := by
    intro u v huv
    cases u with
    | inl u =>
        cases v with
        | inl v =>
            have hc := congrArg Prod.fst huv
            have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
            dsimp [cutEmbedVFun] at hc hz
            have hv_eq : N.embedV u.1 = N.embedV v.1 := Prod.ext hc (Subtype.ext hz)
            exact congrArg Sum.inl (Subtype.ext (N.embedV.injective hv_eq))
        | inr e =>
            have hc := congrArg Prod.fst huv
            have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
            dsimp [cutEmbedVFun] at hc hz
            exact False.elim (N.embedE_interior e.1 (sCross e) (hsCross_pos e) (hsCross_lt1 e)
              ⟨u.1, Prod.ext hc (Subtype.ext (hz.trans (hsCross_val e).symm))⟩)
    | inr e₁ =>
        cases v with
        | inl v =>
            have hc := congrArg Prod.fst huv
            have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
            dsimp [cutEmbedVFun] at hc hz
            exact False.elim (N.embedE_interior e₁.1 (sCross e₁)
              (hsCross_pos e₁) (hsCross_lt1 e₁)
              ⟨v.1, Prod.ext hc.symm (Subtype.ext (hz.symm.trans (hsCross_val e₁).symm))⟩)
        | inr e₂ =>
            by_contra hne
            have he12 : e₁.1 ≠ e₂.1 := fun h ↦ hne (congrArg Sum.inr (Subtype.ext h))
            have hc := congrArg Prod.fst huv
            dsimp [cutEmbedVFun] at hc
            have heq : N.embedE e₁.1 (sCross e₁) = N.embedE e₂.1 (sCross e₂) :=
              Prod.ext hc (Subtype.ext ((hsCross_val e₁).trans (hsCross_val e₂).symm))
            exact N.embedE_disjoint he12 (sCross e₁) (sCross e₂)
              (hsCross_pos e₁) (hsCross_lt1 e₁) (hsCross_pos e₂) (hsCross_lt1 e₂) heq
  let cutEmbedE :
      LeftE ⊕ CrossE → C(Set.Icc (0 : ℝ) 1, Circle × Set.Icc N.a t) := fun e ↦ match e with
    | Sum.inl e =>
        { toFun := fun τ ↦
            ((N.embedE e.1 τ).1,
             ⟨((N.embedE e.1 τ).2 : ℝ), (N.embedE e.1 τ).2.2.1, hLeftE_le e τ⟩)
          continuous_toFun :=
            Continuous.prodMk (continuous_fst.comp (N.embedE e.1).continuous)
              (Continuous.subtype_mk
                (continuous_subtype_val.comp
                  (continuous_snd.comp (N.embedE e.1).continuous)) _) }
    | Sum.inr e =>
        { toFun := fun τ ↦
            ((N.embedE e.1 (subParam e τ)).1,
             ⟨((N.embedE e.1 (subParam e τ)).2 : ℝ),
              (N.embedE e.1 (subParam e τ)).2.2.1, hCrossE_le e τ⟩)
          continuous_toFun := by
            have hsub_cont : Continuous (subParam e) := Continuous.subtype_mk (by fun_prop) _
            exact Continuous.prodMk
              (continuous_fst.comp ((N.embedE e.1).continuous.comp hsub_cont))
              (Continuous.subtype_mk
                (continuous_subtype_val.comp
                  (continuous_snd.comp ((N.embedE e.1).continuous.comp hsub_cont))) _) }
  exact {
    V := LeftV ⊕ CrossE
    E := LeftE ⊕ CrossE
    src := cutSrc
    dst := cutDst
    weight := fun e ↦ match e with
      | Sum.inl e => N.weight e.1
      | Sum.inr e => N.weight e.1
    a := N.a
    b := t
    hab := hat
    embedV := ⟨cutEmbedVFun, hcut_embedV_inj⟩
    embedE := cutEmbedE
    embedE_zero := fun e ↦ by
      cases e with
      | inl e =>
          dsimp [cutEmbedE, cutEmbedVFun, cutSrc, ContinuousMap.coe_mk]
          have hz0 : N.embedE e.1 0 = N.embedV (N.src e.1) := N.embedE_zero e.1
          have hfst := congrArg Prod.fst hz0
          exact Prod.ext hfst (Subtype.ext (congrArg (fun p ↦ (p.2 : ℝ)) hz0))
      | inr e =>
          have h0 : subParam e 0 = ⟨0, le_rfl, zero_le_one⟩ := by
            ext; simp [subParam]
          dsimp [cutEmbedE, cutEmbedVFun, cutSrc, ContinuousMap.coe_mk]
          have hz0 : N.embedE e.1 (subParam e 0) = N.embedV (N.src e.1) := by
            rw [h0]; exact N.embedE_zero e.1
          have hfst := congrArg Prod.fst hz0
          exact Prod.ext hfst (Subtype.ext (congrArg (fun p ↦ (p.2 : ℝ)) hz0))
    embedE_one := fun e ↦ by
      cases e with
      | inl e =>
          dsimp [cutEmbedE, cutEmbedVFun, cutDst, ContinuousMap.coe_mk]
          have hz1 : N.embedE e.1 1 = N.embedV (N.dst e.1) := N.embedE_one e.1
          have hfst := congrArg Prod.fst hz1
          exact Prod.ext hfst (Subtype.ext (congrArg (fun p ↦ (p.2 : ℝ)) hz1))
      | inr e =>
          have h1 : subParam e 1 = sCross e := by
            ext; simp [subParam]
          dsimp [cutEmbedE, cutEmbedVFun, cutDst, ContinuousMap.coe_mk]
          have hc1 : ((N.embedE e.1 (subParam e 1)).1) = ((N.embedE e.1 (sCross e)).1) := by
            rw [h1]
          have hz1 : ((N.embedE e.1 (subParam e 1)).2 : ℝ) = t := by
            rw [h1]; exact hsCross_val e
          exact Prod.ext hc1 (Subtype.ext hz1)
    embedE_interior := fun e τ hτ0 hτ1 hmem ↦ by
      rcases hmem with ⟨u, hu⟩
      cases e with
      | inl e =>
          cases u with
          | inl u =>
              have hc := congrArg Prod.fst hu
              have hz := congrArg (fun p ↦ (p.2 : ℝ)) hu
              dsimp [cutEmbedE, cutEmbedVFun, ContinuousMap.coe_mk] at hc hz
              exact N.embedE_interior e.1 τ hτ0 hτ1 ⟨u.1, Prod.ext hc (Subtype.ext hz)⟩
          | inr e' =>
              have hz := congrArg (fun p ↦ (p.2 : ℝ)) hu
              dsimp [cutEmbedE, cutEmbedVFun, ContinuousMap.coe_mk] at hz
              have hlt1 : ((N.embedE e.1 τ).2 : ℝ) < ((N.embedV (N.dst e.1)).2 : ℝ) := by
                have hlt := hmon e.1 τ ⟨1, zero_le_one, le_rfl⟩ (Subtype.mk_lt_mk.mpr hτ1)
                rw [N.embedE_one] at hlt
                exact hlt
              linarith [e.2]
      | inr e =>
          have hsp0 : 0 < (subParam e τ : ℝ) := mul_pos hτ0 (hsCross_pos e)
          have hsp1 : (subParam e τ : ℝ) < 1 :=
            lt_trans (mul_lt_of_lt_one_left (hsCross_pos e) hτ1) (hsCross_lt1 e)
          cases u with
          | inl u =>
              have hc := congrArg Prod.fst hu
              have hz := congrArg (fun p ↦ (p.2 : ℝ)) hu
              dsimp [cutEmbedE, cutEmbedVFun, ContinuousMap.coe_mk] at hc hz
              exact N.embedE_interior e.1 (subParam e τ) hsp0 hsp1
                ⟨u.1, Prod.ext hc (Subtype.ext hz)⟩
          | inr e' =>
              have hz := congrArg (fun p ↦ (p.2 : ℝ)) hu
              dsimp [cutEmbedE, cutEmbedVFun, ContinuousMap.coe_mk] at hz
              have hlt_p : subParam e τ < sCross e :=
                Subtype.mk_lt_mk.mpr (mul_lt_of_lt_one_left (hsCross_pos e) hτ1)
              have hlt_z := hmon e.1 (subParam e τ) (sCross e) hlt_p
              rw [hsCross_val e] at hlt_z
              linarith
    embedE_disjoint := fun {e₁ e₂} hne τ₁ τ₂ hτ₁0 hτ₁1 hτ₂0 hτ₂1 heq ↦ by
      have hc := congrArg Prod.fst heq
      have hz := congrArg (fun p ↦ (p.2 : ℝ)) heq
      cases e₁ with
      | inl e₁ =>
          cases e₂ with
          | inl e₂ =>
              have he12 : e₁.1 ≠ e₂.1 := fun h ↦ hne (congrArg Sum.inl (Subtype.ext h))
              exact N.embedE_disjoint he12 τ₁ τ₂ hτ₁0 hτ₁1 hτ₂0 hτ₂1
                (Prod.ext hc (Subtype.ext hz))
          | inr e₂ =>
              have he12 : e₁.1 ≠ e₂.1 := fun h ↦ by
                have h2 := e₂.2.2
                rw [← h] at h2
                linarith [e₁.2]
              have hsp0 : 0 < (subParam e₂ τ₂ : ℝ) := mul_pos hτ₂0 (hsCross_pos e₂)
              have hsp1 : (subParam e₂ τ₂ : ℝ) < 1 :=
                lt_trans (mul_lt_of_lt_one_left (hsCross_pos e₂) hτ₂1) (hsCross_lt1 e₂)
              exact N.embedE_disjoint he12 τ₁ (subParam e₂ τ₂) hτ₁0 hτ₁1 hsp0 hsp1
                (Prod.ext hc (Subtype.ext hz))
      | inr e₁ =>
          have hsp₁0 : 0 < (subParam e₁ τ₁ : ℝ) := mul_pos hτ₁0 (hsCross_pos e₁)
          have hsp₁1 : (subParam e₁ τ₁ : ℝ) < 1 :=
            lt_trans (mul_lt_of_lt_one_left (hsCross_pos e₁) hτ₁1) (hsCross_lt1 e₁)
          cases e₂ with
          | inl e₂ =>
              have he12 : e₁.1 ≠ e₂.1 := fun h ↦ by
                have h1 := e₁.2.2
                rw [h] at h1
                linarith [e₂.2]
              exact N.embedE_disjoint he12 (subParam e₁ τ₁) τ₂ hsp₁0 hsp₁1 hτ₂0 hτ₂1
                (Prod.ext hc (Subtype.ext hz))
          | inr e₂ =>
              have he12 : e₁.1 ≠ e₂.1 := fun h ↦ hne (congrArg Sum.inr (Subtype.ext h))
              have hsp₂0 : 0 < (subParam e₂ τ₂ : ℝ) := mul_pos hτ₂0 (hsCross_pos e₂)
              have hsp₂1 : (subParam e₂ τ₂ : ℝ) < 1 :=
                lt_trans (mul_lt_of_lt_one_left (hsCross_pos e₂) hτ₂1) (hsCross_lt1 e₂)
              exact N.embedE_disjoint he12 (subParam e₁ τ₁) (subParam e₂ τ₂)
                hsp₁0 hsp₁1 hsp₂0 hsp₂1 (Prod.ext hc (Subtype.ext hz))
    embedE_strictMono := fun e τ₁ τ₂ hlt ↦ by
      cases e with
      | inl e => exact N.embedE_strictMono e.1 τ₁ τ₂ hlt
      | inr e =>
          exact N.embedE_strictMono e.1 (subParam e τ₁) (subParam e τ₂)
            (Subtype.mk_lt_mk.mpr (mul_lt_mul_of_pos_right (Subtype.mk_lt_mk.mp hlt)
              (hsCross_pos e)))
    boundary_in := fun v hv e ↦ by
      cases v with
      | inl v =>
          have hv_src : N.IsSource v.1 := hv
          cases e with
          | inl e =>
              intro hdst
              have h1 : N.dst e.1 = v.1 := Subtype.ext_iff.mp (Sum.inl.inj hdst)
              exact N.boundary_in v.1 hv_src e.1 h1
          | inr e => simp [cutDst]
      | inr e =>
          dsimp at hv
          linarith
    boundary_out := fun v hv e ↦ by
      cases v with
      | inl v =>
          dsimp at hv
          cases e with
          | inl e' =>
              intro hsrc
              have heq : N.src e'.1 = v.1 := Subtype.ext_iff.mp (Sum.inl.inj hsrc)
              have hlt : ((N.embedV (N.src e'.1)).2 : ℝ) < t := (hax e'.1).trans_le e'.2
              rw [heq] at hlt
              linarith
          | inr e' =>
              intro hsrc
              have heq : N.src e'.1 = v.1 := Subtype.ext_iff.mp (Sum.inl.inj hsrc)
              have hlt : ((N.embedV (N.src e'.1)).2 : ℝ) < t := e'.2.1
              rw [heq] at hlt
              linarith
      | inr e' =>
          cases e with
          | inl e => simp [cutSrc]
          | inr e => simp [cutSrc]
    interior_in := fun v hva hvb ↦ by
      cases v with
      | inl v =>
          obtain ⟨e, he⟩ := N.interior_in v.1 hva (hvb.trans htb)
          have he_left : ((N.embedV (N.dst e)).2 : ℝ) ≤ t := by rw [he]; exact hvb.le
          exact ⟨Sum.inl ⟨e, he_left⟩, congrArg Sum.inl (Subtype.ext he)⟩
      | inr e =>
          dsimp at hvb
          linarith
    interior_out := fun v hva hvb ↦ by
      cases v with
      | inl v =>
          obtain ⟨e, he⟩ := N.interior_out v.1 hva (hvb.trans htb)
          by_cases hle : ((N.embedV (N.dst e)).2 : ℝ) ≤ t
          · exact ⟨Sum.inl ⟨e, hle⟩, congrArg Sum.inl (Subtype.ext he)⟩
          · have hgt : t < ((N.embedV (N.dst e)).2 : ℝ) := lt_of_not_ge hle
            have hsrc_lt : ((N.embedV (N.src e)).2 : ℝ) < t := by rw [he]; exact hvb
            exact ⟨Sum.inr ⟨e, hsrc_lt, hgt⟩, congrArg Sum.inl (Subtype.ext he)⟩
      | inr e =>
          dsimp at hvb
          linarith
    acyclic := fun v p ↦ by
      let toOrigV : LeftV ⊕ CrossE → N.V := fun x ↦ match x with
        | Sum.inl u => u.1
        | Sum.inr e => N.dst e.1
      let toOrigWalk : ∀ {u w : LeftV ⊕ CrossE},
          DirectedWalk cutSrc cutDst u w → DirectedWalk N.src N.dst (toOrigV u) (toOrigV w) :=
        @DirectedWalk.rec _ _ cutSrc cutDst
          (fun {u w} _ ↦ DirectedWalk N.src N.dst (toOrigV u) (toOrigV w))
          .nil
          (fun e {w} _ ih ↦ match e with
            | Sum.inl e => .cons e.1 ih
            | Sum.inr e => .cons e.1 ih)
      have hlen : ∀ {u w : LeftV ⊕ CrossE} (q : DirectedWalk cutSrc cutDst u w),
          (toOrigWalk q).length = q.length := by
        intro u w q
        induction q with
        | nil => rfl
        | cons e q ih =>
            cases e
            · change (DirectedWalk.cons _ (toOrigWalk q)).length = q.length + 1
              simp [ih]
            · change (DirectedWalk.cons _ (toOrigWalk q)).length = q.length + 1
              simp [ih]
      have hnil := N.acyclic (toOrigV v) (toOrigWalk p)
      cases p with
      | nil => rfl
      | cons e q =>
          have h0 := congrArg DirectedWalk.length hnil
          rw [hlen (.cons e q)] at h0
          simp at h0
  }

/-- Axial coordinate of the source of an edge whose destination lies below `t` is below `t`. -/
lemma cutNetwork_src_lt (N : CylindricalNetwork)
    {t : ℝ} (e : N.E) (he : ((N.embedV (N.dst e)).2 : ℝ) < t) :
    ((N.embedV (N.src e)).2 : ℝ) < t :=
  (N.src_snd_lt_dst_snd e).trans he

/-- Axial coordinate of the source of an edge whose destination lies at or below `t` is at or
below `t`. -/
lemma cutNetwork_src_le (N : CylindricalNetwork)
    {t : ℝ} (e : N.E) (he : ((N.embedV (N.dst e)).2 : ℝ) ≤ t) :
    ((N.embedV (N.src e)).2 : ℝ) ≤ t :=
  (N.src_snd_lt_dst_snd e).le.trans he

/-- One-step recurrence for `walkWeightSumOfLen` on `cutNetwork N t hat htb`. -/
theorem cutNetwork_walkWeightSumOfLen_succ (N : CylindricalNetwork)
    (t : ℝ) (hat : N.a < t) (htb : t < N.b)
    (k : ℕ)
    (u v : (cutNetwork N t hat htb).V) :
    (cutNetwork N t hat htb).walkWeightSumOfLen (k + 1) u v =
      (∑ e : { e : N.E // ((N.embedV (N.dst e)).2 : ℝ) ≤ t },
        @ite _ (u = Sum.inl ⟨N.src e.1, cutNetwork_src_le N e.1 e.2⟩)
          (Classical.propDecidable _)
          ((N.weight e.1 : ℝ) *
            (cutNetwork N t hat htb).walkWeightSumOfLen k
              (Sum.inl ⟨N.dst e.1, e.2⟩) v)
          0) +
      (∑ e : { e : N.E // ((N.embedV (N.src e)).2 : ℝ) < t ∧ t < ((N.embedV (N.dst e)).2 : ℝ) },
        @ite _ (u = Sum.inl ⟨N.src e.1, e.2.1.le⟩)
          (Classical.propDecidable _)
          ((N.weight e.1 : ℝ) *
            (cutNetwork N t hat htb).walkWeightSumOfLen k (Sum.inr e) v)
          0) := by
  classical
  rw [CylindricalNetwork.walkWeightSumOfLen_succ, Finset.sum_filter]
  change (∑ e : { e : N.E // ((N.embedV (N.dst e)).2 : ℝ) ≤ t } ⊕
      { e : N.E // ((N.embedV (N.src e)).2 : ℝ) < t ∧ t < ((N.embedV (N.dst e)).2 : ℝ) }, _) = _
  rw [Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : u = Sum.inl ⟨N.src e.1, cutNetwork_src_le N e.1 e.2⟩
    · have h' : (cutNetwork N t hat htb).src (Sum.inl e) = u := h.symm
      rw [ite_eq_left h', ite_eq_left h]; rfl
    · have h' : (cutNetwork N t hat htb).src (Sum.inl e) ≠ u := Ne.symm h
      rw [ite_eq_right h', ite_eq_right h]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases h : u = Sum.inl ⟨N.src e.1, e.2.1.le⟩
    · have h' : (cutNetwork N t hat htb).src (Sum.inr e) = u := h.symm
      rw [ite_eq_left h', ite_eq_left h]; rfl
    · have h' : (cutNetwork N t hat htb).src (Sum.inr e) ≠ u := Ne.symm h
      rw [ite_eq_right h', ite_eq_right h]

/-- Each cut vertex `Sum.inr e` on the slice `S¹ × {t}` lies on the edge arc `N.embedE e.1` at
some parameter `s ∈ [0, 1]` with axial coordinate `t`. -/
theorem cutNetwork_embedV_inr_exists (N : CylindricalNetwork)
    (t : ℝ) (hat : N.a < t) (htb : t < N.b)
    (e : { e : N.E // ((N.embedV (N.src e)).2 : ℝ) < t ∧ t < ((N.embedV (N.dst e)).2 : ℝ) }) :
    ∃ s : Set.Icc (0 : ℝ) 1,
      (N.embedE e.1 s).1 = ((cutNetwork N t hat htb).embedV (Sum.inr e)).1 ∧
      ((N.embedE e.1 s).2 : ℝ) = t := by
  dsimp [cutNetwork]
  let P : Set.Icc (0 : ℝ) 1 → Prop := fun s ↦
    0 < (s : ℝ) ∧ (s : ℝ) < 1 ∧ ((N.embedE e.1 s).2 : ℝ) = t
  exact ⟨_, rfl, (Classical.choose_spec (p := P) _).2.2⟩

/-! ### Figure 1 and Figure 2 Benchmark Network -/

/-- Tail vertex map for the 15 edges of the Figure 1 network. -/
def fig1Src : Fin 15 → Fin 14
  | 0 => 0 | 1 => 1 | 2 => 2
  | 3 => 3 | 4 => 3
  | 5 => 6 | 6 => 6
  | 7 => 5 | 8 => 4 | 9 => 8
  | 10 => 7 | 11 => 7
  | 12 => 10 | 13 => 10
  | 14 => 9
/-- Head vertex map for the 15 edges of the Figure 1 network. -/
def fig1Dst : Fin 15 → Fin 14
  | 0 => 3 | 1 => 6 | 2 => 5
  | 3 => 4 | 4 => 5
  | 5 => 4 | 6 => 8
  | 7 => 8 | 8 => 7 | 9 => 10
  | 10 => 11 | 11 => 9
  | 12 => 9 | 13 => 13
  | 14 => 12
/-- Integer axial coordinates (in hundredths) of the 14 vertices in Figure 1. -/
def fig1Z100 : Fin 14 → ℤ
  | 0 => 0 | 1 => 0 | 2 => 0
  | 3 => 20 | 4 => 50 | 5 => 35 | 6 => 20
  | 7 => 75 | 8 => 50 | 9 => 88 | 10 => 75
  | 11 => 100 | 12 => 100 | 13 => 100
/-- Integer angular coordinates (in hundredths of a radian) of the 14 vertices in Figure 1. -/
def fig1Theta100 : Fin 14 → ℤ
  | 0 => 10 | 1 => 45 | 2 => 85
  | 3 => 10 | 4 => 25 | 5 => 70 | 6 => 45
  | 7 => 20 | 8 => 78 | 9 => 45 | 10 => 80
  | 11 => 10 | 12 => 45 | 13 => 85
/-- Rational axial coordinates of the 14 vertices in Figure 1. -/
def fig1ZRat : Fin 14 → ℚ := fun v ↦ (fig1Z100 v : ℚ) / 100
/-- Rational angular coordinates of the 14 vertices in Figure 1. -/
def fig1ThetaRat : Fin 14 → ℚ := fun v ↦ (fig1Theta100 v : ℚ) / 100
/-- Real axial coordinates of the 14 vertices in Figure 1. -/
noncomputable def fig1Z (v : Fin 14) : ℝ := (fig1Z100 v : ℝ) / 100
/-- Real angular coordinates of the 14 vertices in Figure 1. -/
noncomputable def fig1Theta (v : Fin 14) : ℝ := (fig1Theta100 v : ℝ) / 100
/-- Terminal lift angle for each edge arc in Figure 1. -/
noncomputable def fig1EdgeThetaEnd : Fin 15 → ℝ
  | 4 => 7 / 10 - 2 * Real.pi
  | e => fig1Theta (fig1Dst e)

lemma fig1Z_bounds (v : Fin 14) : 0 ≤ fig1Z v ∧ fig1Z v ≤ 1 := by
  fin_cases v <;> constructor <;> norm_num [fig1Z, fig1Z100]

lemma fig1Theta_Ioo (v : Fin 14) : 0 < fig1Theta v ∧ fig1Theta v < 1 := by
  fin_cases v <;> constructor <;> norm_num [fig1Theta, fig1Theta100]

lemma fig1Edge_strict_z (e : Fin 15) : fig1Z (fig1Src e) < fig1Z (fig1Dst e) := by
  fin_cases e <;> norm_num [fig1Src, fig1Dst, fig1Z, fig1Z100]

private def segInteriorsDisjointZ (a₁ za₁ b₁ zb₁ a₂ za₂ b₂ zb₂ : ℤ) : Bool :=
  let dθ₁ := b₁ - a₁
  let dz₁ := zb₁ - za₁
  let dθ₂ := b₂ - a₂
  let dz₂ := zb₂ - za₂
  let det := dθ₁ * dz₂ - dz₁ * dθ₂
  let s₁ := (a₂ - a₁) * dz₂ - (za₂ - za₁) * dθ₂
  let s₂ := (a₂ - a₁) * dz₁ - (za₂ - za₁) * dθ₁
  if det == 0 then
    s₂ != 0 || (za₁ < zb₁ && za₂ < zb₂ && (zb₁ <= za₂ || zb₂ <= za₁))
  else if 0 < det then
    !(decide (0 < s₁ ∧ s₁ < det ∧ 0 < s₂ ∧ s₂ < det))
  else
    !(decide (det < s₁ ∧ s₁ < 0 ∧ det < s₂ ∧ s₂ < 0))

private lemma segInteriorsDisjoint_of_Z (a₁ za₁ b₁ zb₁ a₂ za₂ b₂ zb₂ : ℤ)
    (hok : segInteriorsDisjointZ a₁ za₁ b₁ zb₁ a₂ za₂ b₂ zb₂ = true)
    (t₁ t₂ : ℝ) (ht₁0 : 0 < t₁) (ht₁1 : t₁ < 1) (ht₂0 : 0 < t₂) (ht₂1 : t₂ < 1)
    (hth : (1 - t₁) * (a₁ : ℝ) + t₁ * (b₁ : ℝ) = (1 - t₂) * (a₂ : ℝ) + t₂ * (b₂ : ℝ))
    (hz : (1 - t₁) * (za₁ : ℝ) + t₁ * (zb₁ : ℝ) = (1 - t₂) * (za₂ : ℝ) + t₂ * (zb₂ : ℝ)) :
    False := by
  have heq₁ :
      t₁ * (((b₁ - a₁) * (zb₂ - za₂) - (zb₁ - za₁) * (b₂ - a₂) : ℤ) : ℝ) =
        (((a₂ - a₁) * (zb₂ - za₂) - (za₂ - za₁) * (b₂ - a₂) : ℤ) : ℝ) := by
    push_cast
    linear_combination (zb₂ - za₂ : ℝ) * hth - (b₂ - a₂ : ℝ) * hz
  have heq₂ :
      t₂ * (((b₁ - a₁) * (zb₂ - za₂) - (zb₁ - za₁) * (b₂ - a₂) : ℤ) : ℝ) =
        (((a₂ - a₁) * (zb₁ - za₁) - (za₂ - za₁) * (b₁ - a₁) : ℤ) : ℝ) := by
    push_cast
    linear_combination (zb₁ - za₁ : ℝ) * hth - (b₁ - a₁ : ℝ) * hz
  dsimp [segInteriorsDisjointZ] at hok
  split_ifs at hok with hdet hpos
  · have hdet0 : (((b₁ - a₁) * (zb₂ - za₂) - (zb₁ - za₁) * (b₂ - a₂) : ℤ) : ℝ) = 0 := by
      exact_mod_cast (beq_iff_eq.mp hdet)
    simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok
    rcases hok with hs₂ | ⟨⟨hza1, hza2⟩, hdisj⟩
    · have hs₂_ne : (((a₂ - a₁) * (zb₁ - za₁) - (za₂ - za₁) * (b₁ - a₁) : ℤ) : ℝ) ≠ 0 := by
        exact_mod_cast hs₂
      rw [hdet0, mul_zero] at heq₂
      exact hs₂_ne heq₂.symm
    · have hza1_r : (za₁ : ℝ) < (zb₁ : ℝ) := by exact_mod_cast hza1
      have hza2_r : (za₂ : ℝ) < (zb₂ : ℝ) := by exact_mod_cast hza2
      have hlt1 : (1 - t₁) * (za₁ : ℝ) + t₁ * (zb₁ : ℝ) < (zb₁ : ℝ) := by
        have : (1 - t₁) * (za₁ : ℝ) < (1 - t₁) * (zb₁ : ℝ) :=
          mul_lt_mul_of_pos_left hza1_r (by linarith)
        linarith
      have hgt1 : (za₁ : ℝ) < (1 - t₁) * (za₁ : ℝ) + t₁ * (zb₁ : ℝ) := by
        have : t₁ * (za₁ : ℝ) < t₁ * (zb₁ : ℝ) := mul_lt_mul_of_pos_left hza1_r ht₁0
        linarith
      have hlt2 : (1 - t₂) * (za₂ : ℝ) + t₂ * (zb₂ : ℝ) < (zb₂ : ℝ) := by
        have : (1 - t₂) * (za₂ : ℝ) < (1 - t₂) * (zb₂ : ℝ) :=
          mul_lt_mul_of_pos_left hza2_r (by linarith)
        linarith
      have hgt2 : (za₂ : ℝ) < (1 - t₂) * (za₂ : ℝ) + t₂ * (zb₂ : ℝ) := by
        have : t₂ * (za₂ : ℝ) < t₂ * (zb₂ : ℝ) := mul_lt_mul_of_pos_left hza2_r ht₂0
        linarith
      rcases hdisj with hle12 | hle21
      · have hz12 : (zb₁ : ℝ) ≤ (za₂ : ℝ) := by exact_mod_cast hle12
        linarith
      · have hz21 : (zb₂ : ℝ) ≤ (za₁ : ℝ) := by exact_mod_cast hle21
        linarith
  · have hdet_pos : (0 : ℝ) < (((b₁ - a₁) * (zb₂ - za₂) - (zb₁ - za₁) * (b₂ - a₂) : ℤ) : ℝ) := by
      exact_mod_cast hpos
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at hok
    apply hok
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact_mod_cast (heq₁ ▸ mul_pos ht₁0 hdet_pos)
    · have hlt : t₁ * (((b₁ - a₁) * (zb₂ - za₂) - (zb₁ - za₁) * (b₂ - a₂) : ℤ) : ℝ) <
          1 * (((b₁ - a₁) * (zb₂ - za₂) - (zb₁ - za₁) * (b₂ - a₂) : ℤ) : ℝ) :=
        mul_lt_mul_of_pos_right ht₁1 hdet_pos
      rw [heq₁, one_mul] at hlt
      exact_mod_cast hlt
    · exact_mod_cast (heq₂ ▸ mul_pos ht₂0 hdet_pos)
    · have hlt : t₂ * (((b₁ - a₁) * (zb₂ - za₂) - (zb₁ - za₁) * (b₂ - a₂) : ℤ) : ℝ) <
          1 * (((b₁ - a₁) * (zb₂ - za₂) - (zb₁ - za₁) * (b₂ - a₂) : ℤ) : ℝ) :=
        mul_lt_mul_of_pos_right ht₂1 hdet_pos
      rw [heq₂, one_mul] at hlt
      exact_mod_cast hlt
  · have hdet_ne : ((b₁ - a₁) * (zb₂ - za₂) - (zb₁ - za₁) * (b₂ - a₂) : ℤ) ≠ 0 :=
      fun h ↦ hdet (beq_iff_eq.mpr h)
    have hdet_neg : (((b₁ - a₁) * (zb₂ - za₂) - (zb₁ - za₁) * (b₂ - a₂) : ℤ) : ℝ) < 0 := by
      exact_mod_cast lt_of_le_of_ne (not_lt.mp hpos) hdet_ne
    rw [Bool.not_eq_true', decide_eq_false_iff_not] at hok
    apply hok
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hlt : 1 * (((b₁ - a₁) * (zb₂ - za₂) - (zb₁ - za₁) * (b₂ - a₂) : ℤ) : ℝ) <
          t₁ * (((b₁ - a₁) * (zb₂ - za₂) - (zb₁ - za₁) * (b₂ - a₂) : ℤ) : ℝ) :=
        mul_lt_mul_of_neg_right ht₁1 hdet_neg
      rw [heq₁, one_mul] at hlt
      exact_mod_cast hlt
    · exact_mod_cast (heq₁ ▸ mul_neg_of_pos_of_neg ht₁0 hdet_neg)
    · have hlt : 1 * (((b₁ - a₁) * (zb₂ - za₂) - (zb₁ - za₁) * (b₂ - a₂) : ℤ) : ℝ) <
          t₂ * (((b₁ - a₁) * (zb₂ - za₂) - (zb₁ - za₁) * (b₂ - a₂) : ℤ) : ℝ) :=
        mul_lt_mul_of_neg_right ht₂1 hdet_neg
      rw [heq₂, one_mul] at hlt
      exact_mod_cast hlt
    · exact_mod_cast (heq₂ ▸ mul_neg_of_pos_of_neg ht₂0 hdet_neg)

private lemma fig1_nonwrap_edges_disjoint :
    ∀ e₁ e₂ : Fin 15, e₁ ≠ 4 → e₂ ≠ 4 → e₁ ≠ e₂ →
      segInteriorsDisjointZ
        (fig1Theta100 (fig1Src e₁)) (fig1Z100 (fig1Src e₁))
        (fig1Theta100 (fig1Dst e₁)) (fig1Z100 (fig1Dst e₁))
        (fig1Theta100 (fig1Src e₂)) (fig1Z100 (fig1Src e₂))
        (fig1Theta100 (fig1Dst e₂)) (fig1Z100 (fig1Dst e₂)) = true := by
  decide

private lemma fig1_edge4_interior_disjoint (u : Fin 14) (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1)
    (hc4 : Circle.exp ((1 - s) * (1 / 10) + s * (7 / 10 - 2 * Real.pi)) =
      Circle.exp (fig1Theta u))
    (hz4 : (1 - s) * (1 / 5) + s * (7 / 20) = fig1Z u) : False := by
  rw [Circle.exp_eq_exp] at hc4
  obtain ⟨k, hk⟩ := hc4
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hu_lt : fig1Theta u < 1 := (fig1Theta_Ioo u).2
  have hu_pos : 0 < fig1Theta u := (fig1Theta_Ioo u).1
  have hk_cases : k = 0 ∨ k = -1 := by
    by_contra hne; push Not at hne
    have h1 : (k : ℝ) ≤ -2 ∨ (1 : ℝ) ≤ (k : ℝ) := by
      rcases lt_or_gt_of_ne hne.1 with hlt | hgt
      · left
        exact_mod_cast Int.le_sub_one_of_lt
          (Int.lt_iff_le_and_ne.2 ⟨Int.le_sub_one_of_lt hlt, hne.2⟩)
      · right; exact_mod_cast Int.add_one_le_iff.mpr hgt
    rcases h1 with hle | hge <;> nlinarith
  rcases hk_cases with rfl | rfl
  · simp at hk
    fin_cases u <;> norm_num [fig1Theta, fig1Theta100] at hk <;> nlinarith
  · simp at hk
    fin_cases u <;>
      norm_num [fig1Theta, fig1Theta100, fig1Z, fig1Z100] at hk hz4 <;> nlinarith

private lemma fig1_edge4_disjoint_other :
    ∀ e₂ : Fin 15, e₂ ≠ 4 →
      ∀ (t₁ t₂ : ℝ), 0 < t₁ → t₁ < 1 → 0 < t₂ → t₂ < 1 →
        Circle.exp ((1 - t₁) * (1 / 10) + t₁ * (7 / 10 - 2 * Real.pi)) =
        Circle.exp ((1 - t₂) * fig1Theta (fig1Src e₂) + t₂ * fig1Theta (fig1Dst e₂)) →
        (1 - t₁) * (1 / 5) + t₁ * (7 / 20) =
        (1 - t₂) * fig1Z (fig1Src e₂) + t₂ * fig1Z (fig1Dst e₂) → False := by
  intro e₂ he₂ t₁ t₂ ht₁0 ht₁1 ht₂0 ht₂1 hcirc hz4
  rw [Circle.exp_eq_exp] at hcirc
  obtain ⟨k, hk⟩ := hcirc
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have ha0 := (fig1Theta_Ioo (fig1Src e₂)).1
  have ha1 := (fig1Theta_Ioo (fig1Src e₂)).2
  have hb0 := (fig1Theta_Ioo (fig1Dst e₂)).1
  have hb1 := (fig1Theta_Ioo (fig1Dst e₂)).2
  have hk_cases : k = 0 ∨ k = -1 := by
    by_contra hne'; push Not at hne'
    have h1 : (k : ℝ) ≤ -2 ∨ (1 : ℝ) ≤ (k : ℝ) := by
      rcases lt_or_gt_of_ne hne'.1 with hlt | hgt
      · left
        exact_mod_cast Int.le_sub_one_of_lt
          (Int.lt_iff_le_and_ne.2 ⟨Int.le_sub_one_of_lt hlt, hne'.2⟩)
      · right; exact_mod_cast Int.add_one_le_iff.mpr hgt
    rcases h1 with hle | hge <;> nlinarith
  rcases hk_cases with rfl | rfl
  · simp at hk
    fin_cases e₂ <;> simp at he₂ <;>
      norm_num [fig1Src, fig1Dst, fig1Theta, fig1Theta100, fig1Z, fig1Z100] at hk hz4 <;>
      nlinarith
  · simp at hk
    fin_cases e₂ <;> simp at he₂ <;>
      norm_num [fig1Src, fig1Dst, fig1Theta, fig1Theta100, fig1Z, fig1Z100] at hk hz4 <;>
      nlinarith

lemma fig1_embedV_inj :
    Function.Injective (fun v : Fin 14 ↦
      (Circle.exp (fig1Theta v), (⟨fig1Z v, fig1Z_bounds v⟩ : Set.Icc (0 : ℝ) 1))) := by
  intro u v huv
  have hc := congrArg Prod.fst huv
  have hz := congrArg (fun p ↦ (p.2 : ℝ)) huv
  dsimp at hc hz
  have hth := circleExp_injective_of_Ico_ex (fig1Theta_Ioo u).1.le (fig1Theta_Ioo u).2
    (fig1Theta_Ioo v).1.le (fig1Theta_Ioo v).2 hc
  fin_cases u <;> fin_cases v <;>
    norm_num [fig1Theta, fig1Theta100] at hth <;>
    norm_num [fig1Z, fig1Z100] at hz <;>
    rfl

private def pointOffOpenSegZ (a za b zb u zu : ℤ) : Bool :=
  let dθ := b - a
  let dz := zb - za
  let uθ := u - a
  let uz := zu - za
  uθ * dz != uz * dθ || (0 < dz && (uz <= 0 || dz <= uz))

private lemma segPointDisjoint_of_Z (a za b zb u zu : ℤ)
    (hok : pointOffOpenSegZ a za b zb u zu = true)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hth : (u : ℝ) = (1 - t) * (a : ℝ) + t * (b : ℝ))
    (hz : (zu : ℝ) = (1 - t) * (za : ℝ) + t * (zb : ℝ)) : False := by
  have heqθ : t * ((b - a : ℤ) : ℝ) = ((u - a : ℤ) : ℝ) := by push_cast; linarith
  have heqz : t * ((zb - za : ℤ) : ℝ) = ((zu - za : ℤ) : ℝ) := by push_cast; linarith
  dsimp [pointOffOpenSegZ] at hok
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hok
  rcases hok with hcol | ⟨hdz, huz⟩
  · have hcol_r : (((u - a) * (zb - za) : ℤ) : ℝ) ≠ (((zu - za) * (b - a) : ℤ) : ℝ) := by
      exact_mod_cast hcol
    apply hcol_r
    push_cast
    linear_combination ((zb : ℝ) - (za : ℝ)) * hth - ((b : ℝ) - (a : ℝ)) * hz
  · have hdz_r : (0 : ℝ) < ((zb - za : ℤ) : ℝ) := by exact_mod_cast hdz
    rcases huz with hle0 | hge1
    · have huz_r : ((zu - za : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hle0
      have hpos : 0 < t * ((zb - za : ℤ) : ℝ) := mul_pos ht0 hdz_r
      linarith
    · have huz_r : ((zb - za : ℤ) : ℝ) ≤ ((zu - za : ℤ) : ℝ) := by exact_mod_cast hge1
      have hlt : t * ((zb - za : ℤ) : ℝ) < 1 * ((zb - za : ℤ) : ℝ) :=
        mul_lt_mul_of_pos_right ht1 hdz_r
      linarith

private lemma fig1_nonwrap_interior_disjoint :
    ∀ e : Fin 15, e ≠ 4 → ∀ u : Fin 14,
      pointOffOpenSegZ
        (fig1Theta100 (fig1Src e)) (fig1Z100 (fig1Src e))
        (fig1Theta100 (fig1Dst e)) (fig1Z100 (fig1Dst e))
        (fig1Theta100 u) (fig1Z100 u) = true := by
  decide

/-- Explicit realization of the `3 × 3` perfect cylindrical network from Figure 1 with `14`
vertices (`3` sources, `8` trivalent interior vertices, `3` sinks) and `15` unit-weight directed
edges (edge `4` wraps across the periodic seam). -/
@[expose] noncomputable def figure1Network : CylindricalNetwork where
  V := Fin 14
  E := Fin 15
  src := fig1Src
  dst := fig1Dst
  weight _ := ⟨1, zero_lt_one⟩
  a := 0
  b := 1
  hab := zero_lt_one
  embedV := ⟨fun v ↦ (Circle.exp (fig1Theta v), ⟨fig1Z v, fig1Z_bounds v⟩), fig1_embedV_inj⟩
  embedE e :=
    straightCylinderArc zero_lt_one (fig1Theta (fig1Src e)) (fig1EdgeThetaEnd e)
      ⟨fig1Z (fig1Src e), fig1Z_bounds (fig1Src e)⟩
      ⟨fig1Z (fig1Dst e), fig1Z_bounds (fig1Dst e)⟩
  embedE_zero e := by ext <;> simp
  embedE_one e := by
    refine Prod.ext ?_ (Subtype.ext ?_)
    · rw [straightCylinderArc_apply_fst]
      have h1 : (1 - (1 : ℝ)) * fig1Theta (fig1Src e) + (1 : ℝ) * fig1EdgeThetaEnd e =
          fig1EdgeThetaEnd e := by ring
      rw [h1]
      fin_cases e <;>
        simp only [Function.Embedding.coeFn_mk, fig1EdgeThetaEnd, fig1Dst, fig1Theta,
          fig1Theta100];
        norm_num
    · simp
  embedE_interior e t ht0 ht1 hmem := by
    rcases hmem with ⟨u, hu⟩
    have hc := congrArg Prod.fst hu
    have hz := congrArg (fun p ↦ (p.2 : ℝ)) hu
    simp only [straightCylinderArc_apply_fst] at hc
    simp only [straightCylinderArc_apply_snd] at hz
    by_cases he4 : e = 4
    · subst he4
      have hc4 : Circle.exp (fig1Theta u) =
          Circle.exp ((1 - (t : ℝ)) * (1 / 10) + (t : ℝ) * (7 / 10 - 2 * Real.pi)) := by
        convert hc using 2
        norm_num [fig1EdgeThetaEnd, fig1Src, fig1Dst, fig1Theta, fig1Theta100]
      have hz4 : fig1Z u = (1 - (t : ℝ)) * (1 / 5) + (t : ℝ) * (7 / 20) := by
        have hs : fig1Z (fig1Src 4) = 1 / 5 := by norm_num [fig1Src, fig1Z, fig1Z100]
        have hd : fig1Z (fig1Dst 4) = 7 / 20 := by norm_num [fig1Dst, fig1Z, fig1Z100]
        rw [hs, hd] at hz
        exact hz
      exact fig1_edge4_interior_disjoint u (t : ℝ) ht0 ht1 hc4.symm hz4.symm
    · have hend : fig1EdgeThetaEnd e = fig1Theta (fig1Dst e) := by
        fin_cases e <;> (try exact absurd rfl he4) <;> rfl
      rw [hend] at hc
      have hsrc0 := (fig1Theta_Ioo (fig1Src e)).1
      have hsrc1 := (fig1Theta_Ioo (fig1Src e)).2
      have hdst0 := (fig1Theta_Ioo (fig1Dst e)).1
      have hdst1 := (fig1Theta_Ioo (fig1Dst e)).2
      have hconv0 :
          0 ≤ (1 - (t : ℝ)) * fig1Theta (fig1Src e) + (t : ℝ) * fig1Theta (fig1Dst e) := by
        nlinarith
      have hconv1 :
          (1 - (t : ℝ)) * fig1Theta (fig1Src e) + (t : ℝ) * fig1Theta (fig1Dst e) < 1 := by
        nlinarith
      have hth := circleExp_injective_of_Ico_ex (fig1Theta_Ioo u).1.le (fig1Theta_Ioo u).2
        hconv0 hconv1 hc
      have hth100 : (fig1Theta100 u : ℝ) =
          (1 - (t : ℝ)) * (fig1Theta100 (fig1Src e) : ℝ) +
            (t : ℝ) * (fig1Theta100 (fig1Dst e) : ℝ) := by
        dsimp [fig1Theta] at hth; linarith
      have hz100 : (fig1Z100 u : ℝ) =
          (1 - (t : ℝ)) * (fig1Z100 (fig1Src e) : ℝ) +
            (t : ℝ) * (fig1Z100 (fig1Dst e) : ℝ) := by
        change (fig1Z100 u : ℝ) / 100 = _ at hz; dsimp only [fig1Z] at hz; linarith
      exact segPointDisjoint_of_Z _ _ _ _ _ _ (fig1_nonwrap_interior_disjoint e he4 u)
        (t : ℝ) ht0 ht1 hth100 hz100
  embedE_disjoint {e₁ e₂} hne t₁ t₂ ht₁0 ht₁1 ht₂0 ht₂1 heq := by
    have hc := congrArg Prod.fst heq
    have hz := congrArg (fun p ↦ (p.2 : ℝ)) heq
    simp only [straightCylinderArc_apply_fst] at hc
    simp only [straightCylinderArc_apply_snd] at hz
    by_cases h1_4 : e₁ = 4
    · subst h1_4
      have he₂ : e₂ ≠ 4 := Ne.symm hne
      have hend₂ : fig1EdgeThetaEnd e₂ = fig1Theta (fig1Dst e₂) := by
        fin_cases e₂ <;> simp at he₂ <;> rfl
      rw [hend₂] at hc
      have hc4 :
          Circle.exp ((1 - (t₁ : ℝ)) * (1 / 10) + (t₁ : ℝ) * (7 / 10 - 2 * Real.pi)) =
            Circle.exp ((1 - (t₂ : ℝ)) * fig1Theta (fig1Src e₂) +
              (t₂ : ℝ) * fig1Theta (fig1Dst e₂)) := by
        convert hc using 2
        norm_num [fig1EdgeThetaEnd, fig1Src, fig1Dst, fig1Theta, fig1Theta100]
      have hz4 :
          (1 - (t₁ : ℝ)) * (1 / 5) + (t₁ : ℝ) * (7 / 20) =
            (1 - (t₂ : ℝ)) * fig1Z (fig1Src e₂) + (t₂ : ℝ) * fig1Z (fig1Dst e₂) := by
        have hs : fig1Z (fig1Src 4) = 1 / 5 := by norm_num [fig1Src, fig1Z, fig1Z100]
        have hd : fig1Z (fig1Dst 4) = 7 / 20 := by norm_num [fig1Dst, fig1Z, fig1Z100]
        rw [hs, hd] at hz
        exact hz
      exact fig1_edge4_disjoint_other e₂ he₂ t₁ t₂ ht₁0 ht₁1 ht₂0 ht₂1 hc4 hz4
    · by_cases h2_4 : e₂ = 4
      · subst h2_4
        have hend₁ : fig1EdgeThetaEnd e₁ = fig1Theta (fig1Dst e₁) := by
          fin_cases e₁ <;> simp at h1_4 <;> rfl
        rw [hend₁] at hc
        have hc4 :
            Circle.exp ((1 - (t₂ : ℝ)) * (1 / 10) + (t₂ : ℝ) * (7 / 10 - 2 * Real.pi)) =
              Circle.exp ((1 - (t₁ : ℝ)) * fig1Theta (fig1Src e₁) +
                (t₁ : ℝ) * fig1Theta (fig1Dst e₁)) := by
          convert hc.symm using 2
          norm_num [fig1EdgeThetaEnd, fig1Src, fig1Dst, fig1Theta, fig1Theta100]
        have hz4 :
            (1 - (t₂ : ℝ)) * (1 / 5) + (t₂ : ℝ) * (7 / 20) =
              (1 - (t₁ : ℝ)) * fig1Z (fig1Src e₁) + (t₁ : ℝ) * fig1Z (fig1Dst e₁) := by
          have hs : fig1Z (fig1Src 4) = 1 / 5 := by norm_num [fig1Src, fig1Z, fig1Z100]
          have hd : fig1Z (fig1Dst 4) = 7 / 20 := by norm_num [fig1Dst, fig1Z, fig1Z100]
          rw [hs, hd] at hz
          exact hz.symm
        exact fig1_edge4_disjoint_other e₁ h1_4 t₂ t₁ ht₂0 ht₂1 ht₁0 ht₁1 hc4 hz4
      · have hend₁ : fig1EdgeThetaEnd e₁ = fig1Theta (fig1Dst e₁) := by
          fin_cases e₁ <;> simp at h1_4 <;> rfl
        have hend₂ : fig1EdgeThetaEnd e₂ = fig1Theta (fig1Dst e₂) := by
          fin_cases e₂ <;> simp at h2_4 <;> rfl
        rw [hend₁, hend₂] at hc
        have ha₁ := fig1Theta_Ioo (fig1Src e₁)
        have hb₁ := fig1Theta_Ioo (fig1Dst e₁)
        have ha₂ := fig1Theta_Ioo (fig1Src e₂)
        have hb₂ := fig1Theta_Ioo (fig1Dst e₂)
        have hth :
            (1 - (t₁ : ℝ)) * fig1Theta (fig1Src e₁) + (t₁ : ℝ) * fig1Theta (fig1Dst e₁) =
            (1 - (t₂ : ℝ)) * fig1Theta (fig1Src e₂) + (t₂ : ℝ) * fig1Theta (fig1Dst e₂) :=
          circleExp_injective_of_Ico_ex
            (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) hc
        have hth100 :
            (1 - (t₁ : ℝ)) * (fig1Theta100 (fig1Src e₁) : ℝ) +
              (t₁ : ℝ) * (fig1Theta100 (fig1Dst e₁) : ℝ) =
            (1 - (t₂ : ℝ)) * (fig1Theta100 (fig1Src e₂) : ℝ) +
              (t₂ : ℝ) * (fig1Theta100 (fig1Dst e₂) : ℝ) := by
          dsimp [fig1Theta] at hth
          linarith
        have hz100 :
            (1 - (t₁ : ℝ)) * (fig1Z100 (fig1Src e₁) : ℝ) +
              (t₁ : ℝ) * (fig1Z100 (fig1Dst e₁) : ℝ) =
            (1 - (t₂ : ℝ)) * (fig1Z100 (fig1Src e₂) : ℝ) +
              (t₂ : ℝ) * (fig1Z100 (fig1Dst e₂) : ℝ) := by
          dsimp [fig1Z] at hz
          linarith
        exact segInteriorsDisjoint_of_Z
          (fig1Theta100 (fig1Src e₁)) (fig1Z100 (fig1Src e₁))
          (fig1Theta100 (fig1Dst e₁)) (fig1Z100 (fig1Dst e₁))
          (fig1Theta100 (fig1Src e₂)) (fig1Z100 (fig1Src e₂))
          (fig1Theta100 (fig1Dst e₂)) (fig1Z100 (fig1Dst e₂))
          (fig1_nonwrap_edges_disjoint e₁ e₂ h1_4 h2_4 hne)
          t₁ t₂ ht₁0 ht₁1 ht₂0 ht₂1 hth100 hz100
  embedE_strictMono e s₁ s₂ hlt := by
    simp only [straightCylinderArc_apply_snd]
    have h1 : (s₁ : ℝ) < (s₂ : ℝ) := hlt
    have h2 := fig1Edge_strict_z e
    nlinarith
  boundary_in v hv e := by
    fin_cases v <;> dsimp at hv <;> norm_num [fig1Z, fig1Z100] at hv <;> fin_cases e <;> decide
  boundary_out v hv e := by
    fin_cases v <;> dsimp at hv <;> norm_num [fig1Z, fig1Z100] at hv <;> fin_cases e <;> decide
  interior_in v hva hvb := by
    fin_cases v <;> dsimp at hva hvb <;>
      norm_num [fig1Z, fig1Z100] at hva <;>
      norm_num [fig1Z, fig1Z100] at hvb
    · exact ⟨0, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨8, rfl⟩
    · exact ⟨6, rfl⟩
    · exact ⟨11, rfl⟩
    · exact ⟨9, rfl⟩
  interior_out v hva hvb := by
    fin_cases v <;> dsimp at hva hvb <;>
      norm_num [fig1Z, fig1Z100] at hva <;>
      norm_num [fig1Z, fig1Z100] at hvb
    · exact ⟨3, rfl⟩
    · exact ⟨8, rfl⟩
    · exact ⟨7, rfl⟩
    · exact ⟨5, rfl⟩
    · exact ⟨10, rfl⟩
    · exact ⟨9, rfl⟩
    · exact ⟨14, rfl⟩
    · exact ⟨12, rfl⟩
  acyclic v p := by
    have hq_nil : ∀ {x y : Fin 14} (r : DirectedWalk fig1Src fig1Dst x y),
        r.length = 0 → x = y := by
      intro x y r hr
      cases r with
      | nil => rfl
      | cons _ _ => simp at hr
    have hinc : ∀ {u w : Fin 14} (q : DirectedWalk fig1Src fig1Dst u w),
        0 < q.length → fig1Z u < fig1Z w := by
      intro u w q hq
      induction q with
      | nil => simp at hq
      | cons e q ih =>
          rcases Nat.eq_zero_or_pos q.length with h0 | hpos
          · rw [← hq_nil q h0]
            exact fig1Edge_strict_z e
          · exact lt_trans (fig1Edge_strict_z e) (ih hpos)
    cases p with
    | nil => rfl
    | cons e q =>
        have hlt := hinc (.cons e q) (by simp)
        exact absurd hlt (lt_irrefl _)

/-- Coherent ordering of the `3` sources of `figure1Network`. -/
@[expose] def figure1Srcs : Fin 3 ↪ figure1Network.V :=
  ⟨fun i ↦ ⟨i.val, by omega⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩

/-- Coherent ordering of the `3` sinks of `figure1Network`. -/
@[expose] def figure1Snks : Fin 3 ↪ figure1Network.V :=
  ⟨fun i ↦ ⟨i.val + 11, by omega⟩, fun a b h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩

/-- `figure1Network` is a perfect cylindrical network (`Definition 2.4`). -/
theorem figure1Network_isPerfect : figure1Network.IsPerfect := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    fin_cases v <;>
      dsimp [CylindricalNetwork.IsSource_def, figure1Network] at hv <;>
      norm_num [fig1Z, fig1Z100] at hv
    all_goals
      dsimp [CylindricalNetwork.degree_def, CylindricalNetwork.inDegree_def,
        CylindricalNetwork.outDegree_def, figure1Network]
      decide
  · intro v hv
    fin_cases v <;>
      dsimp [CylindricalNetwork.IsSink_def, figure1Network] at hv <;>
      norm_num [fig1Z, fig1Z100] at hv
    all_goals
      dsimp [CylindricalNetwork.degree_def, CylindricalNetwork.inDegree_def,
        CylindricalNetwork.outDegree_def, figure1Network]
      decide
  · intro v ⟨hva, hvb⟩
    change 0 < fig1Z v at hva
    change fig1Z v < 1 at hvb
    fin_cases v <;> norm_num [fig1Z, fig1Z100] at hva
    all_goals norm_num [fig1Z, fig1Z100] at hvb
    all_goals
      dsimp [CylindricalNetwork.degree_def, CylindricalNetwork.inDegree_def,
        CylindricalNetwork.outDegree_def, figure1Network]
      decide

/-- Edge arcs in `figure1Network` are strictly monotone in the axial coordinate. -/
theorem figure1Network_strictAxial (e : figure1Network.E) (s₁ s₂ : Set.Icc (0 : ℝ) 1)
    (hlt : s₁ < s₂) :
    ((figure1Network.embedE e s₁).2 : ℝ) < ((figure1Network.embedE e s₂).2 : ℝ) := by
  change (1 - (s₁ : ℝ)) * fig1Z (fig1Src e) + (s₁ : ℝ) * fig1Z (fig1Dst e) <
    (1 - (s₂ : ℝ)) * fig1Z (fig1Src e) + (s₂ : ℝ) * fig1Z (fig1Dst e)
  have h1 : (s₁ : ℝ) < (s₂ : ℝ) := hlt
  have h2 := fig1Edge_strict_z e
  nlinarith

private def fig1WalkCount : ℕ → Fin 14 → Fin 14 → ℕ
  | 0, u, v => if u = v then 1 else 0
  | k + 1, u, v =>
      ∑ e : Fin 15, if fig1Src e = u then fig1WalkCount k (fig1Dst e) v else 0

private lemma fig1_walkWeightSum_eq :
    ∀ (k : ℕ) (u v : Fin 14),
      figure1Network.walkWeightSumOfLen k u v = (fig1WalkCount k u v : ℝ)
  | 0, u, v => by
      change (if (u : figure1Network.V) = v then (1 : ℝ) else 0) =
        ((if (u : Fin 14) = v then (1 : ℕ) else 0 : ℕ) : ℝ)
      by_cases h : (u : Fin 14) = v
      · have h' : (u : figure1Network.V) = v := h
        rw [ite_eq_left h', ite_eq_left h]
        norm_num
      · have h' : (u : figure1Network.V) ≠ v := h
        rw [ite_eq_right h', ite_eq_right h]
        norm_num
  | k + 1, u, v => by
      change (∑ e ∈ Finset.univ.filter (fun e : Fin 15 ↦ fig1Src e = u),
          (1 : ℝ) * figure1Network.walkWeightSumOfLen k (fig1Dst e) v) =
        ((∑ e : Fin 15, if fig1Src e = u then fig1WalkCount k (fig1Dst e) v else 0 : ℕ) : ℝ)
      simp [Finset.sum_filter, one_mul, fig1_walkWeightSum_eq k]

/-- Figure 1: `figure1Network` realizes the boundary measurement
matrix `B = !![1, 2, 1; 1, 2, 1; 0, 1, 1]`. -/
theorem figure1Network_isBoundaryMeasurementMatrix :
    IsBoundaryMeasurementMatrix (!![1, 2, 1; 1, 2, 1; 0, 1, 1] : Matrix (Fin 3) (Fin 3) ℝ) := by
  refine ⟨figure1Network, figure1Srcs, figure1Snks, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change (fig1Z100 0 : ℝ) / 100 = 0; norm_num [fig1Z100]
    · change (fig1Z100 1 : ℝ) / 100 = 0; norm_num [fig1Z100]
    · change (fig1Z100 2 : ℝ) / 100 = 0; norm_num [fig1Z100]
  · intro j
    fin_cases j
    · change (fig1Z100 11 : ℝ) / 100 = 1; norm_num [fig1Z100]
    · change (fig1Z100 12 : ℝ) / 100 = 1; norm_num [fig1Z100]
    · change (fig1Z100 13 : ℝ) / 100 = 1; norm_num [fig1Z100]
  · intro v hv
    fin_cases v <;>
      dsimp [CylindricalNetwork.IsSource_def, figure1Network] at hv <;>
      norm_num [fig1Z, fig1Z100] at hv
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · intro v hv
    fin_cases v <;>
      dsimp [CylindricalNetwork.IsSink_def, figure1Network] at hv <;>
      norm_num [fig1Z, fig1Z100] at hv
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · refine ⟨0, 0, Or.inl ?_⟩
    simp only [neg_zero, Circle.exp_zero, one_mul]
    refine ⟨fun i₁ i₂ hlt ↦ ?_, fun j₁ j₂ hlt ↦ ?_⟩
    · fin_cases i₁ <;> fin_cases i₂ <;> simp at hlt
      · change Complex.arg ((Circle.exp (fig1Theta 0) : Circle) : ℂ) <
          Complex.arg ((Circle.exp (fig1Theta 1) : Circle) : ℂ)
        rw [arg_circleExp_eq_of_Ico_ex (fig1Theta_Ioo 0).1.le (fig1Theta_Ioo 0).2,
          arg_circleExp_eq_of_Ico_ex (fig1Theta_Ioo 1).1.le (fig1Theta_Ioo 1).2]
        norm_num [fig1Theta, fig1Theta100]
      · change Complex.arg ((Circle.exp (fig1Theta 0) : Circle) : ℂ) <
          Complex.arg ((Circle.exp (fig1Theta 2) : Circle) : ℂ)
        rw [arg_circleExp_eq_of_Ico_ex (fig1Theta_Ioo 0).1.le (fig1Theta_Ioo 0).2,
          arg_circleExp_eq_of_Ico_ex (fig1Theta_Ioo 2).1.le (fig1Theta_Ioo 2).2]
        norm_num [fig1Theta, fig1Theta100]
      · change Complex.arg ((Circle.exp (fig1Theta 1) : Circle) : ℂ) <
          Complex.arg ((Circle.exp (fig1Theta 2) : Circle) : ℂ)
        rw [arg_circleExp_eq_of_Ico_ex (fig1Theta_Ioo 1).1.le (fig1Theta_Ioo 1).2,
          arg_circleExp_eq_of_Ico_ex (fig1Theta_Ioo 2).1.le (fig1Theta_Ioo 2).2]
        norm_num [fig1Theta, fig1Theta100]
    · fin_cases j₁ <;> fin_cases j₂ <;> simp at hlt
      · change Complex.arg ((Circle.exp (fig1Theta 11) : Circle) : ℂ) <
          Complex.arg ((Circle.exp (fig1Theta 12) : Circle) : ℂ)
        rw [arg_circleExp_eq_of_Ico_ex (fig1Theta_Ioo 11).1.le (fig1Theta_Ioo 11).2,
          arg_circleExp_eq_of_Ico_ex (fig1Theta_Ioo 12).1.le (fig1Theta_Ioo 12).2]
        norm_num [fig1Theta, fig1Theta100]
      · change Complex.arg ((Circle.exp (fig1Theta 11) : Circle) : ℂ) <
          Complex.arg ((Circle.exp (fig1Theta 13) : Circle) : ℂ)
        rw [arg_circleExp_eq_of_Ico_ex (fig1Theta_Ioo 11).1.le (fig1Theta_Ioo 11).2,
          arg_circleExp_eq_of_Ico_ex (fig1Theta_Ioo 13).1.le (fig1Theta_Ioo 13).2]
        norm_num [fig1Theta, fig1Theta100]
      · change Complex.arg ((Circle.exp (fig1Theta 12) : Circle) : ℂ) <
          Complex.arg ((Circle.exp (fig1Theta 13) : Circle) : ℂ)
        rw [arg_circleExp_eq_of_Ico_ex (fig1Theta_Ioo 12).1.le (fig1Theta_Ioo 12).2,
          arg_circleExp_eq_of_Ico_ex (fig1Theta_Ioo 13).1.le (fig1Theta_Ioo 13).2]
        norm_num [fig1Theta, fig1Theta100]
  · ext i j
    simp only [CylindricalNetwork.boundaryMatrix_apply, CylindricalNetwork.boundaryMeasurement_def]
    have hcard : Fintype.card figure1Network.V = 14 := rfl
    rw [hcard]
    fin_cases i <;> fin_cases j
    · change (1 : ℝ) =
        ∑ k ∈ Finset.range 14, figure1Network.walkWeightSumOfLen k (0 : Fin 14) (11 : Fin 14)
      simp only [fig1_walkWeightSum_eq, ← Nat.cast_sum]
      have hcnt : (∑ k ∈ Finset.range 14, fig1WalkCount k 0 11) = 1 := by decide
      simp [hcnt]
    · change (2 : ℝ) =
        ∑ k ∈ Finset.range 14, figure1Network.walkWeightSumOfLen k (0 : Fin 14) (12 : Fin 14)
      simp only [fig1_walkWeightSum_eq, ← Nat.cast_sum]
      have hcnt : (∑ k ∈ Finset.range 14, fig1WalkCount k 0 12) = 2 := by decide
      simp [hcnt]
    · change (1 : ℝ) =
        ∑ k ∈ Finset.range 14, figure1Network.walkWeightSumOfLen k (0 : Fin 14) (13 : Fin 14)
      simp only [fig1_walkWeightSum_eq, ← Nat.cast_sum]
      have hcnt : (∑ k ∈ Finset.range 14, fig1WalkCount k 0 13) = 1 := by decide
      simp [hcnt]
    · change (1 : ℝ) =
        ∑ k ∈ Finset.range 14, figure1Network.walkWeightSumOfLen k (1 : Fin 14) (11 : Fin 14)
      simp only [fig1_walkWeightSum_eq, ← Nat.cast_sum]
      have hcnt : (∑ k ∈ Finset.range 14, fig1WalkCount k 1 11) = 1 := by decide
      simp [hcnt]
    · change (2 : ℝ) =
        ∑ k ∈ Finset.range 14, figure1Network.walkWeightSumOfLen k (1 : Fin 14) (12 : Fin 14)
      simp only [fig1_walkWeightSum_eq, ← Nat.cast_sum]
      have hcnt : (∑ k ∈ Finset.range 14, fig1WalkCount k 1 12) = 2 := by decide
      simp [hcnt]
    · change (1 : ℝ) =
        ∑ k ∈ Finset.range 14, figure1Network.walkWeightSumOfLen k (1 : Fin 14) (13 : Fin 14)
      simp only [fig1_walkWeightSum_eq, ← Nat.cast_sum]
      have hcnt : (∑ k ∈ Finset.range 14, fig1WalkCount k 1 13) = 1 := by decide
      simp [hcnt]
    · change (0 : ℝ) =
        ∑ k ∈ Finset.range 14, figure1Network.walkWeightSumOfLen k (2 : Fin 14) (11 : Fin 14)
      simp only [fig1_walkWeightSum_eq, ← Nat.cast_sum]
      have hcnt : (∑ k ∈ Finset.range 14, fig1WalkCount k 2 11) = 0 := by decide
      simp [hcnt]
    · change (1 : ℝ) =
        ∑ k ∈ Finset.range 14, figure1Network.walkWeightSumOfLen k (2 : Fin 14) (12 : Fin 14)
      simp only [fig1_walkWeightSum_eq, ← Nat.cast_sum]
      have hcnt : (∑ k ∈ Finset.range 14, fig1WalkCount k 2 12) = 1 := by decide
      simp [hcnt]
    · change (1 : ℝ) =
        ∑ k ∈ Finset.range 14, figure1Network.walkWeightSumOfLen k (2 : Fin 14) (13 : Fin 14)
      simp only [fig1_walkWeightSum_eq, ← Nat.cast_sum]
      have hcnt : (∑ k ∈ Finset.range 14, fig1WalkCount k 2 13) = 1 := by decide
      simp [hcnt]

private def fig1CutWalkCount : ℕ → (Fin 14 ⊕ Fin 15) → (Fin 14 ⊕ Fin 15) → ℕ
  | 0, u, v => if u = v then 1 else 0
  | k + 1, u, v =>
      (∑ e : Fin 15,
        if fig1Z100 (fig1Dst e) < 60 ∧ Sum.inl (fig1Src e) = u then
          fig1CutWalkCount k (Sum.inl (fig1Dst e)) v
        else 0) +
      (∑ e : Fin 15,
        if (fig1Z100 (fig1Src e) < 60 ∧ 60 < fig1Z100 (fig1Dst e)) ∧
            Sum.inl (fig1Src e) = u then
          fig1CutWalkCount k (Sum.inr e) v
        else 0)

private lemma fig1CutWalkCount_eq_zero_of_ge5 :
    ∀ (k : ℕ) (u v : Fin 14 ⊕ Fin 15), fig1CutWalkCount (k + 5) u v = 0 := by
  have h5 : ∀ (u v : Fin 14 ⊕ Fin 15), fig1CutWalkCount 5 u v = 0 := by decide
  intro k
  induction k with
  | zero => exact h5
  | succ k ih =>
      intro u v
      rw [Nat.add_succ, fig1CutWalkCount]
      simp [ih]

/-- Figure 2: cutting `figure1Network` at height `t = 3 / 5` yields the
subnetwork `N_t` with `3` sources, `2` sinks (`v1 → v4` and `v5 → v7`), and boundary measurement
matrix `M_t = !![1, 1; 1, 1; 0, 1]`. -/
theorem figure1CutNetwork_isBoundaryMeasurementMatrix :
    IsBoundaryMeasurementMatrix (!![1, 1; 1, 1; 0, 1] : Matrix (Fin 3) (Fin 2) ℝ) := by
  let Nt := cutNetwork figure1Network (3 / 5 : ℝ)
    (by norm_num [figure1Network]) (by norm_num [figure1Network])
  let srcs : Fin 3 ↪ Nt.V :=
    ⟨fun i ↦ Sum.inl ⟨figure1Srcs i, by
       fin_cases i
       · change (fig1Z100 0 : ℝ) / 100 ≤ 3 / 5; norm_num [fig1Z100]
       · change (fig1Z100 1 : ℝ) / 100 ≤ 3 / 5; norm_num [fig1Z100]
       · change (fig1Z100 2 : ℝ) / 100 ≤ 3 / 5; norm_num [fig1Z100]⟩,
     fun a b h ↦ figure1Srcs.injective (Subtype.ext_iff.mp (Sum.inl.inj h))⟩
  let snks : Fin 2 ↪ Nt.V :=
    ⟨fun j ↦ match j with
       | 0 => Sum.inr ⟨(8 : Fin 15),
           by change fig1Z 4 < 3 / 5 ∧ 3 / 5 < fig1Z 7; norm_num [fig1Z, fig1Z100]⟩
       | 1 => Sum.inr ⟨(9 : Fin 15),
           by change fig1Z 8 < 3 / 5 ∧ 3 / 5 < fig1Z 10; norm_num [fig1Z, fig1Z100]⟩,
     by
      intro a b h
      fin_cases a <;> fin_cases b <;> first | rfl | cases h⟩
  refine ⟨Nt, srcs, snks, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · change (fig1Z100 0 : ℝ) / 100 = 0; norm_num [fig1Z100]
    · change (fig1Z100 1 : ℝ) / 100 = 0; norm_num [fig1Z100]
    · change (fig1Z100 2 : ℝ) / 100 = 0; norm_num [fig1Z100]
  · intro j
    fin_cases j <;> rfl
  · intro v hv
    rcases v with ⟨v, hv_lt⟩ | e
    · fin_cases v <;>
        dsimp [CylindricalNetwork.IsSource_def, Nt, cutNetwork, figure1Network] at hv <;>
        norm_num [fig1Z, fig1Z100] at hv
      · exact ⟨0, congrArg Sum.inl (Subtype.ext (Fin.ext rfl))⟩
      · exact ⟨1, congrArg Sum.inl (Subtype.ext (Fin.ext rfl))⟩
      · exact ⟨2, congrArg Sum.inl (Subtype.ext (Fin.ext rfl))⟩
    · dsimp [CylindricalNetwork.IsSource_def, Nt, cutNetwork, figure1Network] at hv
      norm_num at hv
  · intro v hv
    rcases v with ⟨v, hv_lt⟩ | ⟨⟨val, hlt_e⟩, he_cross⟩
    · dsimp [CylindricalNetwork.IsSink_def, Nt, cutNetwork, figure1Network] at hv
      fin_cases v <;> (change (fig1Z100 _ : ℝ) / 100 = 3 / 5 at hv; norm_num [fig1Z100] at hv)
    · change (fig1Z100 (fig1Src ⟨val, hlt_e⟩) : ℝ) / 100 < 3 / 5 ∧
          3 / 5 < (fig1Z100 (fig1Dst ⟨val, hlt_e⟩) : ℝ) / 100 at he_cross
      interval_cases val <;> norm_num [fig1Src, fig1Dst, fig1Z100] at he_cross
      · exact ⟨0, congrArg Sum.inr (Subtype.ext (Fin.ext rfl))⟩
      · exact ⟨1, congrArg Sum.inr (Subtype.ext (Fin.ext rfl))⟩
  · refine ⟨0, 0, Or.inl ?_⟩
    simp only [neg_zero, Circle.exp_zero, one_mul]
    refine ⟨fun i₁ i₂ hlt ↦ ?_, fun j₁ j₂ hlt ↦ ?_⟩
    · fin_cases i₁ <;> fin_cases i₂ <;> simp at hlt
      · change Complex.arg ((Circle.exp (fig1Theta 0) : Circle) : ℂ) <
          Complex.arg ((Circle.exp (fig1Theta 1) : Circle) : ℂ)
        rw [arg_circleExp_eq_of_Ico_ex (fig1Theta_Ioo 0).1.le (fig1Theta_Ioo 0).2,
          arg_circleExp_eq_of_Ico_ex (fig1Theta_Ioo 1).1.le (fig1Theta_Ioo 1).2]
        norm_num [fig1Theta, fig1Theta100]
      · change Complex.arg ((Circle.exp (fig1Theta 0) : Circle) : ℂ) <
          Complex.arg ((Circle.exp (fig1Theta 2) : Circle) : ℂ)
        rw [arg_circleExp_eq_of_Ico_ex (fig1Theta_Ioo 0).1.le (fig1Theta_Ioo 0).2,
          arg_circleExp_eq_of_Ico_ex (fig1Theta_Ioo 2).1.le (fig1Theta_Ioo 2).2]
        norm_num [fig1Theta, fig1Theta100]
      · change Complex.arg ((Circle.exp (fig1Theta 1) : Circle) : ℂ) <
          Complex.arg ((Circle.exp (fig1Theta 2) : Circle) : ℂ)
        rw [arg_circleExp_eq_of_Ico_ex (fig1Theta_Ioo 1).1.le (fig1Theta_Ioo 1).2,
          arg_circleExp_eq_of_Ico_ex (fig1Theta_Ioo 2).1.le (fig1Theta_Ioo 2).2]
        norm_num [fig1Theta, fig1Theta100]
    · fin_cases j₁ <;> fin_cases j₂ <;>
        simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, lt_self_iff_false, Fin.not_lt_zero] at hlt
      have h0_lt : Complex.arg ((Nt.embedV (snks 0)).1 : ℂ) < 2 / 5 := by
        obtain ⟨s, hc_eq, hz_eq⟩ :=
          cutNetwork_embedV_inr_exists figure1Network (3 / 5 : ℝ)
            (by norm_num [figure1Network]) (by norm_num [figure1Network])
            ⟨(8 : Fin 15), by change fig1Z 4 < 3 / 5 ∧ 3 / 5 < fig1Z 7; norm_num [fig1Z, fig1Z100]⟩
        change Complex.arg ((Nt.embedV (Sum.inr _)).1 : ℂ) < 2 / 5
        rw [← hc_eq]
        change Complex.arg
            ((Circle.exp ((1 - (s : ℝ)) * fig1Theta (fig1Src 8) +
              (s : ℝ) * fig1EdgeThetaEnd 8) : Circle) : ℂ) < 2 / 5
        have hth8 : (1 - (s : ℝ)) * fig1Theta (fig1Src 8) +
            (s : ℝ) * fig1EdgeThetaEnd 8 = (1 - (s : ℝ)) * (25 / 100) + (s : ℝ) * (20 / 100) := by
          norm_num [fig1Src, fig1Dst, fig1Theta, fig1Theta100, fig1EdgeThetaEnd]
        change (1 - (s : ℝ)) * fig1Z (fig1Src 8) + (s : ℝ) * fig1Z (fig1Dst 8) = 3 / 5 at hz_eq
        norm_num [fig1Src, fig1Dst, fig1Z, fig1Z100] at hz_eq
        rw [hth8, arg_circleExp_eq_of_Ico_ex (by have := s.2.1; have := s.2.2; nlinarith)
          (by have := s.2.1; have := s.2.2; nlinarith)]
        linarith
      have h1_gt : 3 / 5 < Complex.arg ((Nt.embedV (snks 1)).1 : ℂ) := by
        obtain ⟨s, hc_eq, hz_eq⟩ :=
          cutNetwork_embedV_inr_exists figure1Network (3 / 5 : ℝ)
            (by norm_num [figure1Network]) (by norm_num [figure1Network])
            ⟨(9 : Fin 15), by
              change fig1Z 8 < 3 / 5 ∧ 3 / 5 < fig1Z 10; norm_num [fig1Z, fig1Z100]⟩
        change 3 / 5 < Complex.arg ((Nt.embedV (Sum.inr _)).1 : ℂ)
        rw [← hc_eq]
        change Complex.arg
            ((Circle.exp ((1 - (s : ℝ)) * fig1Theta (fig1Src 9) +
              (s : ℝ) * fig1EdgeThetaEnd 9) : Circle) : ℂ) > 3 / 5
        have hth9 : (1 - (s : ℝ)) * fig1Theta (fig1Src 9) +
            (s : ℝ) * fig1EdgeThetaEnd 9 = (1 - (s : ℝ)) * (78 / 100) + (s : ℝ) * (80 / 100) := by
          norm_num [fig1Src, fig1Dst, fig1Theta, fig1Theta100, fig1EdgeThetaEnd]
        change (1 - (s : ℝ)) * fig1Z (fig1Src 9) + (s : ℝ) * fig1Z (fig1Dst 9) = 3 / 5 at hz_eq
        norm_num [fig1Src, fig1Dst, fig1Z, fig1Z100] at hz_eq
        rw [hth9, arg_circleExp_eq_of_Ico_ex (by have := s.2.1; have := s.2.2; nlinarith)
          (by have := s.2.1; have := s.2.2; nlinarith)]
        linarith
      have hs0 : (fun i : Fin 2 ↦ i) ⟨0, by omega⟩ = (0 : Fin 2) := rfl
      have hs1 : (fun i : Fin 2 ↦ i) ⟨1, by omega⟩ = (1 : Fin 2) := rfl
      rw [hs0, hs1]
      linarith
  · let toRaw : Nt.V ↪ Fin 14 ⊕ Fin 15 :=
      ⟨fun v ↦ match v with
        | Sum.inl u => Sum.inl u.1
        | Sum.inr e => Sum.inr e.1,
       by
        intro u v huv
        cases u with
        | inl u =>
            cases v with
            | inl v => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj huv))
            | inr f => nomatch huv
        | inr e =>
            cases v with
            | inl v => nomatch huv
            | inr f => exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj huv))⟩
    have hlt_iff : ∀ v : Fin 14, fig1Z v < (3 / 5 : ℝ) ↔ fig1Z100 v < 60 := by
      intro v
      dsimp [fig1Z]
      constructor
      · intro h; exact_mod_cast (by linarith : (fig1Z100 v : ℝ) < 60)
      · intro h
        have h1 : (fig1Z100 v : ℝ) < 60 := by exact_mod_cast h
        linarith
    have hle_iff : ∀ v : Fin 14, fig1Z v ≤ (3 / 5 : ℝ) ↔ fig1Z100 v < 60 := by
      intro v
      fin_cases v <;> norm_num [fig1Z, fig1Z100]
    have hgt_iff : ∀ v : Fin 14, (3 / 5 : ℝ) < fig1Z v ↔ 60 < fig1Z100 v := by
      intro v
      dsimp [fig1Z]
      constructor
      · intro h; exact_mod_cast (by linarith : (60 : ℝ) < (fig1Z100 v : ℝ))
      · intro h
        have h1 : (60 : ℝ) < (fig1Z100 v : ℝ) := by exact_mod_cast h
        linarith
    have hwalk_cut : ∀ (k : ℕ) (u v : Nt.V),
        Nt.walkWeightSumOfLen k u v = (fig1CutWalkCount k (toRaw u) (toRaw v) : ℝ) := by
      intro k
      induction k with
      | zero =>
          intro u v
          rw [CylindricalNetwork.walkWeightSumOfLen_zero]
          dsimp [fig1CutWalkCount]
          by_cases huv : u = v
          · subst huv; simp
          · have hraw : toRaw u ≠ toRaw v := fun h ↦ huv (toRaw.injective h)
            simp [huv, hraw]
      | succ k ih =>
          classical
          intro u v
          rw [cutNetwork_walkWeightSumOfLen_succ]
          dsimp [fig1CutWalkCount]
          simp only [Nat.cast_add, Nat.cast_sum]
          congr 1
          · let g₁ : figure1Network.E → ℝ := fun e ↦
              if Sum.inl (fig1Src e) = toRaw u then
                (fig1CutWalkCount k (Sum.inl (fig1Dst e)) (toRaw v) : ℝ)
              else 0
            let s₁ : Finset figure1Network.E :=
              Finset.univ.filter fun e : figure1Network.E ↦
                ((figure1Network.embedV (figure1Network.dst e)).2 : ℝ) ≤ 3 / 5
            have hstep1 :
                (∑ e : { e : figure1Network.E //
                    ((figure1Network.embedV (figure1Network.dst e)).2 : ℝ) ≤ 3 / 5 },
                  if u = Sum.inl ⟨figure1Network.src e.1,
                      cutNetwork_src_le figure1Network e.1 e.2⟩ then
                    (figure1Network.weight e.1 : ℝ) *
                      (cutNetwork figure1Network (3 / 5)
                        (by norm_num [figure1Network])
                        (by norm_num [figure1Network])).walkWeightSumOfLen k
                          (Sum.inl ⟨figure1Network.dst e.1, e.2⟩) v
                  else 0) =
                ∑ e : s₁, g₁ e.1 := by
              refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun e ↦ by simp [s₁]) _ _ fun e ↦ ?_
              change (if u = Sum.inl ⟨figure1Network.src e.1,
                    cutNetwork_src_le figure1Network e.1 e.2⟩ then
                  (figure1Network.weight e.1 : ℝ) *
                    (cutNetwork figure1Network (3 / 5)
                      (by norm_num [figure1Network])
                      (by norm_num [figure1Network])).walkWeightSumOfLen k
                        (Sum.inl ⟨figure1Network.dst e.1, e.2⟩) v
                else 0) = g₁ e.1
              have hw : (figure1Network.weight e.1 : ℝ) = 1 := rfl
              let w : Nt.V := Sum.inl ⟨figure1Network.dst e.1, e.2⟩
              have hih : (cutNetwork figure1Network (3 / 5)
                  (by norm_num [figure1Network])
                  (by norm_num [figure1Network])).walkWeightSumOfLen k
                    (Sum.inl ⟨figure1Network.dst e.1, e.2⟩) v =
                  (fig1CutWalkCount k (toRaw w) (toRaw v) : ℝ) := ih w v
              rw [hw, one_mul, hih]
              dsimp only [g₁, w]
              by_cases hu : u = Sum.inl ⟨figure1Network.src e.1,
                  cutNetwork_src_le figure1Network e.1 e.2⟩
              · have hu' : Sum.inl (fig1Src e.1) = toRaw u := by rw [hu]; rfl
                rw [ite_eq_left hu, ite_eq_left hu']
                rfl
              · have hu' : Sum.inl (fig1Src e.1) ≠ toRaw u := by
                  intro hsrc; apply hu
                  cases u with
                  | inl z => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj hsrc).symm)
                  | inr f => simp [toRaw] at hsrc
                rw [ite_eq_right hu, ite_eq_right hu']
            rw [hstep1, Finset.sum_coe_sort s₁ g₁, Finset.sum_filter]
            refine Finset.sum_congr rfl fun (e : Fin 15) _ ↦ ?_
            dsimp [g₁]
            by_cases h1 : fig1Z (fig1Dst e) ≤ 3 / 5
            · have h1' : fig1Z100 (fig1Dst e) < 60 := (hle_iff (fig1Dst e)).mp h1
              change ((figure1Network.embedV (figure1Network.dst e)).2 : ℝ) ≤ 3 / 5 at h1
              by_cases hu : Sum.inl (fig1Src e) = toRaw u
              · simp [h1, h1', hu]
              · simp [h1, h1', hu]
            · have h1' : ¬ fig1Z100 (fig1Dst e) < 60 :=
                fun h ↦ h1 ((hle_iff (fig1Dst e)).mpr h)
              change ¬ ((figure1Network.embedV (figure1Network.dst e)).2 : ℝ) ≤ 3 / 5 at h1
              simp [h1, h1']
          · let g₂ : figure1Network.E → ℝ := fun e ↦
              if Sum.inl (fig1Src e) = toRaw u then
                (fig1CutWalkCount k (Sum.inr e) (toRaw v) : ℝ)
              else 0
            let s₂ : Finset figure1Network.E :=
              Finset.univ.filter fun e : figure1Network.E ↦
                ((figure1Network.embedV (figure1Network.src e)).2 : ℝ) < 3 / 5 ∧
                  3 / 5 < ((figure1Network.embedV (figure1Network.dst e)).2 : ℝ)
            have hstep2 :
                (∑ e : { e : figure1Network.E //
                    ((figure1Network.embedV (figure1Network.src e)).2 : ℝ) < 3 / 5 ∧
                      3 / 5 < ((figure1Network.embedV (figure1Network.dst e)).2 : ℝ) },
                  if u = Sum.inl ⟨figure1Network.src e.1, e.2.1.le⟩ then
                    (figure1Network.weight e.1 : ℝ) *
                      (cutNetwork figure1Network (3 / 5)
                        (by norm_num [figure1Network])
                        (by norm_num [figure1Network])).walkWeightSumOfLen k (Sum.inr e) v
                  else 0) =
                ∑ e : s₂, g₂ e.1 := by
              refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun e ↦ by simp [s₂]) _ _ fun e ↦ ?_
              change (if u = Sum.inl ⟨figure1Network.src e.1, e.2.1.le⟩ then
                  (figure1Network.weight e.1 : ℝ) *
                    (cutNetwork figure1Network (3 / 5)
                      (by norm_num [figure1Network])
                      (by norm_num [figure1Network])).walkWeightSumOfLen k (Sum.inr e) v
                else 0) = g₂ e.1
              have hw : (figure1Network.weight e.1 : ℝ) = 1 := rfl
              let w : Nt.V := Sum.inr e
              have hih : (cutNetwork figure1Network (3 / 5)
                  (by norm_num [figure1Network])
                  (by norm_num [figure1Network])).walkWeightSumOfLen k (Sum.inr e) v =
                  (fig1CutWalkCount k (toRaw w) (toRaw v) : ℝ) := ih w v
              rw [hw, one_mul, hih]
              dsimp only [g₂, w]
              by_cases hu : u = Sum.inl ⟨figure1Network.src e.1, e.2.1.le⟩
              · have hu' : Sum.inl (fig1Src e.1) = toRaw u := by rw [hu]; rfl
                rw [ite_eq_left hu, ite_eq_left hu']
                rfl
              · have hu' : Sum.inl (fig1Src e.1) ≠ toRaw u := by
                  intro hsrc; apply hu
                  cases u with
                  | inl z => exact congrArg Sum.inl (Subtype.ext (Sum.inl.inj hsrc).symm)
                  | inr f => simp [toRaw] at hsrc
                rw [ite_eq_right hu, ite_eq_right hu']
            rw [hstep2, Finset.sum_coe_sort s₂ g₂, Finset.sum_filter]
            refine Finset.sum_congr rfl fun (e : Fin 15) _ ↦ ?_
            dsimp [g₂]
            by_cases h1 : fig1Z (fig1Src e) < 3 / 5 ∧ 3 / 5 < fig1Z (fig1Dst e)
            · have h1' : fig1Z100 (fig1Src e) < 60 ∧ 60 < fig1Z100 (fig1Dst e) :=
                ⟨(hlt_iff (fig1Src e)).mp h1.1, (hgt_iff (fig1Dst e)).mp h1.2⟩
              change ((figure1Network.embedV (figure1Network.src e)).2 : ℝ) < 3 / 5 ∧
                3 / 5 < ((figure1Network.embedV (figure1Network.dst e)).2 : ℝ) at h1
              by_cases hu : Sum.inl (fig1Src e) = toRaw u
              · simp [h1, h1', hu]
              · simp [h1, h1', hu]
            · have h1' : ¬ (fig1Z100 (fig1Src e) < 60 ∧ 60 < fig1Z100 (fig1Dst e)) :=
                fun h ↦ h1 ⟨(hlt_iff (fig1Src e)).mpr h.1, (hgt_iff (fig1Dst e)).mpr h.2⟩
              change ¬ (((figure1Network.embedV (figure1Network.src e)).2 : ℝ) < 3 / 5 ∧
                3 / 5 < ((figure1Network.embedV (figure1Network.dst e)).2 : ℝ)) at h1
              simp [h1, h1']
    have hcard_ge5 : 5 ≤ Fintype.card Nt.V := by
      let f : Fin 5 → Nt.V := ![srcs 0, srcs 1, srcs 2, snks 0, snks 1]
      have hinj : Function.Injective f := by
        intro a b hab
        fin_cases a <;> fin_cases b <;>
          dsimp [f, srcs, snks, figure1Srcs] at hab <;>
          simp [Fin.ext_iff] at hab ⊢
      simpa using Fintype.card_le_of_injective f hinj
    ext i j
    simp only [CylindricalNetwork.boundaryMatrix_apply, CylindricalNetwork.boundaryMeasurement_def,
      hwalk_cut, ← Nat.cast_sum]
    have hsplit :
        (∑ k ∈ Finset.range (Fintype.card Nt.V),
          fig1CutWalkCount k (toRaw (srcs i)) (toRaw (snks j))) =
        ∑ k ∈ Finset.range 5,
          fig1CutWalkCount k (toRaw (srcs i)) (toRaw (snks j)) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hcard_ge5
      rw [hd, Finset.sum_range_add]
      have hzero : ∑ x ∈ Finset.range d,
          fig1CutWalkCount (5 + x) (toRaw (srcs i)) (toRaw (snks j)) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [Nat.add_comm 5 x]
        exact fig1CutWalkCount_eq_zero_of_ge5 x _ _
      rw [hzero, add_zero]
    rw [hsplit]
    fin_cases i <;> fin_cases j
    · change (1 : ℝ) = ↑(∑ k ∈ Finset.range 5, fig1CutWalkCount k (Sum.inl 0) (Sum.inr 8))
      rw [show ∑ k ∈ Finset.range 5, fig1CutWalkCount k (Sum.inl 0) (Sum.inr 8) = 1 by decide]
      simp
    · change (1 : ℝ) = ↑(∑ k ∈ Finset.range 5, fig1CutWalkCount k (Sum.inl 0) (Sum.inr 9))
      rw [show ∑ k ∈ Finset.range 5, fig1CutWalkCount k (Sum.inl 0) (Sum.inr 9) = 1 by decide]
      simp
    · change (1 : ℝ) = ↑(∑ k ∈ Finset.range 5, fig1CutWalkCount k (Sum.inl 1) (Sum.inr 8))
      rw [show ∑ k ∈ Finset.range 5, fig1CutWalkCount k (Sum.inl 1) (Sum.inr 8) = 1 by decide]
      simp
    · change (1 : ℝ) = ↑(∑ k ∈ Finset.range 5, fig1CutWalkCount k (Sum.inl 1) (Sum.inr 9))
      rw [show ∑ k ∈ Finset.range 5, fig1CutWalkCount k (Sum.inl 1) (Sum.inr 9) = 1 by decide]
      simp
    · change (0 : ℝ) = ↑(∑ k ∈ Finset.range 5, fig1CutWalkCount k (Sum.inl 2) (Sum.inr 8))
      rw [show ∑ k ∈ Finset.range 5, fig1CutWalkCount k (Sum.inl 2) (Sum.inr 8) = 0 by decide]
      simp
    · change (1 : ℝ) = ↑(∑ k ∈ Finset.range 5, fig1CutWalkCount k (Sum.inl 2) (Sum.inr 9))
      rw [show ∑ k ∈ Finset.range 5, fig1CutWalkCount k (Sum.inl 2) (Sum.inr 9) = 1 by decide]
      simp

end Papers.arxiv_2503_19275
