module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Barbieri, Nicanor
   Carrasco-Vargas, Paola Rivera-Burgos, "The automorphism group of a strongly irreducible
   subshift on a group", arXiv:2501.14463, https://arxiv.org/abs/2501.14463. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14463.Automorphisms
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.OrderOfElement

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Examples of Strongly Irreducible Subshifts, Rigid Cones on `F₂`, and Property `(♡)`

Formalizes Sections 2.3, 2.4, 5, and 7 examples and property `(♡)` of Barbieri, Carrasco-Vargas,
and Rivera-Burgos (`arXiv:2501.14463v2`, `main.tex`), under standard Lean axioms:
* Example 2.9 (`main.tex:386–391`): `torsionFixSubshift`, strong
  irreducibility with `{1} × F`, `fixSubgroup = {1} × F`, and non-faithfulness.
* Example 2.16 (`main.tex:477–592`): `rawConeSubshift` (`478`,
  admitting `edgeSinkConfig t` so non-minimal with nontrivial `Aut`) and its boundary-ray SFT
  repair `coneSubshift` (cone rigidity, uncountability, minimality, trivial `AutSubshift`).
* Example 5.2 (`main.tex:1360–1365`): `finiteRyanSubshift G` on finite groups `G`, SFT, strong
  irreducibility, faithfulness, `Aut(X) ≃* G × ZMod 2`, and `Z(Aut(X)) ≃* Z(G) × ZMod 2`.
* Section 7 property `(♡)` (`2009–2011`): `HasPropertyHeartWith`, `HasPropertyHeart`, and `M = 1`
  iff `G` has an element of infinite order.
-/

public section
namespace Papers.arxiv_2501_14463
open Function Set SymbolicDynamics.FullShift
open scoped Pointwise

/-! ### 1. Non-faithful strongly irreducible subshift with torsion -/

section TorsionFixExample
/-- Binary subshift on `Multiplicative ℤ × F` invariant under left shifts by `{1} × F`. -/
@[nolint defsWithUnderscore]
def torsionFixSubshift (F : Type*) [Group F] : MulSubshift Bool (Multiplicative ℤ × F) where
  carrier := {x | ∀ t : F, leftShift ((1 : Multiplicative ℤ), t) x = x}
  isClosed := by
    have h : {x : Multiplicative ℤ × F → Bool |
        ∀ t : F, leftShift ((1 : Multiplicative ℤ), t) x = x} =
        ⋂ t : F, {x | leftShift ((1 : Multiplicative ℤ), t) x = x} := by ext; simp
    exact h ▸ isClosed_iInter fun t ↦ isClosed_eq (continuous_leftShift (1, t)) continuous_id
  mapsTo g x hx t := by
    simp only [Set.mem_ofPred_eq] at hx ⊢; funext p
    simpa [mulShift, leftShift_apply, Prod.mul_def, mul_assoc] using
      congrFun (hx (g.2 * t * g.2⁻¹)) (g * p)
@[simp] theorem mem_torsionFixSubshift_iff {F : Type*} [Group F] {x : Multiplicative ℤ × F → Bool} :
    x ∈ torsionFixSubshift F ↔ ∀ t : F, leftShift ((1 : Multiplicative ℤ), t) x = x := Iff.rfl
/-- Coordinatewise characterization of `torsionFixSubshift F`. -/
theorem mem_torsionFixSubshift_iff_apply {F : Type*} [Group F] {x : Multiplicative ℤ × F → Bool} :
    x ∈ torsionFixSubshift F ↔ ∀ (n : Multiplicative ℤ) (t : F), x (n, t) = x (n, 1) :=
  ⟨fun hx n t ↦ by simpa [leftShift_apply, Prod.mul_def] using congrFun (hx t⁻¹) (n, 1),
    fun hx t ↦ funext fun ⟨n, s⟩ ↦ by
      simpa [leftShift_apply, Prod.mul_def] using (hx n (t⁻¹ * s)).trans (hx n s).symm⟩
/-- `torsionFixSubshift F` is non-trivial (`|X| > 1`) for every group `F`. -/
theorem isNonTrivialSubshift_torsionFixSubshift (F : Type*) [Group F] :
    IsNonTrivialSubshift (torsionFixSubshift F) :=
  isNonTrivialSubshift_iff.mpr ⟨fun _ ↦ false, mem_torsionFixSubshift_iff_apply.mpr fun _ _ ↦ rfl,
    fun _ ↦ true, mem_torsionFixSubshift_iff_apply.mpr fun _ _ ↦ rfl,
    fun h ↦ Bool.false_ne_true (congrFun h (1, 1))⟩
/-- For finite `F`, `torsionFixSubshift F` is strongly irreducible with `{1} ×ˢ Finset.univ`. -/
theorem isStronglyIrreducibleWith_torsionFixSubshift (F : Type*) [Group F] [Fintype F] :
    IsStronglyIrreducibleWith (torsionFixSubshift F)
      (({1} : Finset (Multiplicative ℤ)) ×ˢ (Finset.univ : Finset F)) := by
  classical
  rw [isStronglyIrreducibleWith_iff]; intro S T hdisj p hp q hq
  obtain ⟨x, hx, rfl⟩ := mem_lang_iff.mp hp; obtain ⟨y, hy, rfl⟩ := mem_lang_iff.mp hq
  refine ⟨fun r ↦ if ∃ a : F, (r.1, a) ∈ S then x (r.1, 1) else y (r.1, 1),
    mem_torsionFixSubshift_iff_apply.mpr fun _ _ ↦ rfl, funext fun u ↦ ?_, funext fun v ↦ ?_⟩
  · simpa [res_apply, show ∃ a : F, (u.1.1, a) ∈ S from ⟨u.1.2, u.2⟩] using
      (mem_torsionFixSubshift_iff_apply.mp hx u.1.1 u.1.2).symm
  · have hnot : ¬ ∃ a : F, (v.1.1, a) ∈ S := fun ⟨a, haS⟩ ↦ by
      have hmul : (v.1.1, a) * ((1 : Multiplicative ℤ), a⁻¹ * v.1.2) = v.1 :=
        Prod.ext (mul_one _) (mul_inv_cancel_left a v.1.2)
      exact hdisj (v.1.1, a) haS _ (Finset.mem_product.mpr ⟨Finset.mem_singleton_self 1,
        Finset.mem_univ _⟩) (hmul ▸ v.2)
    simpa [res_apply, hnot] using (mem_torsionFixSubshift_iff_apply.mp hy v.1.1 v.1.2).symm
/-- For any finite group `F`, `torsionFixSubshift F` is strongly irreducible. -/
theorem isStronglyIrreducible_torsionFixSubshift (F : Type*) [Group F] [Finite F] :
    IsStronglyIrreducible (torsionFixSubshift F) := by
  let _ : Fintype F := Fintype.ofFinite F
  exact isStronglyIrreducible_iff.mpr ⟨_, isStronglyIrreducibleWith_torsionFixSubshift F⟩
/-- The shift kernel `fixSubgroup (torsionFixSubshift F)` equals `{1} × F` (`Subgroup.prod ⊥ ⊤`). -/
theorem fixSubgroup_torsionFixSubshift (F : Type*) [Group F] :
    fixSubgroup (torsionFixSubshift F) = Subgroup.prod ⊥ ⊤ := by
  ext ⟨m, s⟩; simp only [mem_fixSubgroup_iff, Subgroup.mem_prod, Subgroup.mem_bot,
    Subgroup.mem_top, and_true]
  exact ⟨fun hfix ↦ by simpa [leftShift_apply] using (congrFun
    (hfix (fun p ↦ decide (p.1 = 1)) (mem_torsionFixSubshift_iff_apply.mpr fun _ _ ↦ rfl))
    (m, 1)).symm, fun hm x hx ↦ hm ▸ hx s⟩
/-- Whenever `F` is nontrivial, `torsionFixSubshift F` is not faithful. -/
theorem not_isFaithful_torsionFixSubshift (F : Type*) [Group F] [Nontrivial F] :
    ¬ IsFaithful (torsionFixSubshift F) := by
  rw [isFaithful_def, fixSubgroup_torsionFixSubshift]; intro hbot
  obtain ⟨t, ht⟩ := exists_ne (1 : F)
  have hmem : ((1 : Multiplicative ℤ), t) ∈ (⊥ : Subgroup (Multiplicative ℤ × F)) :=
    hbot ▸ Subgroup.mem_prod.mpr ⟨Subgroup.mem_bot.mpr rfl, Subgroup.mem_top t⟩
  exact ht (Prod.ext_iff.mp (Subgroup.mem_bot.mp hmem)).2
end TorsionFixExample

/-! ### 2. Rigid cone subshifts on `FreeGroup Bool` and triviality of `Aut(X)` -/

section FreeGroupCones
/-- Alphabet `{a, a⁻¹, b, b⁻¹}` of signed generators of `FreeGroup Bool`. -/
@[nolint defsWithUnderscore]
abbrev F2Step : Type := Bool × Bool
/-- Formal inverse `(i, !b)` of a signed generator `(i, b) : F2Step`. -/
@[nolint defsWithUnderscore]
def stepInv (s : F2Step) : F2Step := (s.1, !s.2)
@[simp] theorem stepInv_mk (i b : Bool) : stepInv (i, b) = (i, !b) := (rfl)
@[simp] theorem stepInv_stepInv (s : F2Step) : stepInv (stepInv s) = s := by cases s; simp
/-- `stepInv s` is never equal to `s`. -/
theorem stepInv_ne_self (s : F2Step) : stepInv s ≠ s := by rcases s with ⟨_ | _, _ | _⟩ <;> decide
/-- Evaluation of `s : F2Step` in `FreeGroup Bool`. -/
@[nolint defsWithUnderscore]
def stepToGroup (s : F2Step) : FreeGroup Bool := cond s.2 (FreeGroup.of s.1) (FreeGroup.of s.1)⁻¹
private theorem stepToGroup_eq_mk (s : F2Step) : stepToGroup s = FreeGroup.mk [s] := by
  rcases s with ⟨_, _ | _⟩ <;> rfl
@[simp] theorem toWord_stepToGroup (s : F2Step) : (stepToGroup s).toWord = [s] := by
  rw [stepToGroup_eq_mk]; rfl
@[simp] theorem stepToGroup_stepInv (s : F2Step) : stepToGroup (stepInv s) = (stepToGroup s)⁻¹ := by
  rcases s with ⟨_, _ | _⟩ <;> simp [stepToGroup]
private def mkStep (P : F2Step → F2Step → F2Step → Prop) :
    MulSubshift F2Step (FreeGroup Bool) where
  carrier := {x | ∀ (g : FreeGroup Bool) (s : F2Step), P (x g) s (x (g * stepToGroup s))}
  isClosed := by
    have h : {x : FreeGroup Bool → F2Step | ∀ g s, P (x g) s (x (g * stepToGroup s))} =
        ⋂ g, ⋂ s, (fun x : FreeGroup Bool → F2Step ↦ (x g, x (g * stepToGroup s))) ⁻¹'
          {p | P p.1 s p.2} := by ext; simp
    exact h ▸ isClosed_iInter fun g ↦ isClosed_iInter fun s ↦ (isClosed_discrete _).preimage
      ((continuous_apply g).prodMk (continuous_apply _))
  mapsTo h x hx g s := by
    simp only [Set.mem_ofPred_eq, mulShift_apply] at hx ⊢; rw [← mul_assoc]; exact hx (h * g) s
private theorem mkStep_isSFT (P : F2Step → F2Step → F2Step → Prop) : (mkStep P).IsOfFiniteType := by
  let W : Finset (FreeGroup Bool) := insert 1 (Finset.univ.image stepToGroup)
  have h1W : (1 : FreeGroup Bool) ∈ W := Finset.mem_insert_self _ _
  have hsW : ∀ s, stepToGroup s ∈ W := fun s ↦
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)
  refine MulSubshift.HasWindow.isOfFiniteType (W := W)
    ⟨{p | p.support = W ∧ ∃ s, ¬ P (p.config 1) s (p.config (stepToGroup s))}, fun _ h ↦ h.1.le, ?_⟩
  ext x; simp only [mkStep, Set.mem_ofPred_eq, MulSubshift.mem_ofForbidden_iff]
  refine ⟨fun hx p ⟨hpW, s, hbad⟩ g hoc ↦ ?_, fun hforb g s ↦ ?_⟩
  · have hc1 := Pattern.mulOccursInAt_iff.mp hoc 1 (hpW ▸ h1W); rw [mul_one] at hc1
    exact hbad (hc1 ▸ Pattern.mulOccursInAt_iff.mp hoc (stepToGroup s) (hpW ▸ hsW s) ▸ hx g s)
  · by_contra hbad; let p := Pattern.fromConfig (mulShift g x) W
    have hc1 : p.config 1 = x g := by
      simpa [p, mulShift] using Pattern.fromConfig_config_of_mem (mulShift g x) W h1W
    exact hforb p ⟨Pattern.fromConfig_support _ _, s, by
      rwa [hc1, Pattern.fromConfig_config_of_mem (mulShift g x) W (hsW s)]⟩ g
      (Pattern.fromConfig_mulShift_eq_iff_mulOccursInAt.mp rfl)
/-- Literal cone subshift `{x | ∀ g s, s ≠ x g → x (g * stepToGroup s) = stepInv s}`. -/
@[nolint defsWithUnderscore]
def rawConeSubshift : MulSubshift F2Step (FreeGroup Bool) :=
  mkStep fun t s v ↦ s ≠ t → v = stepInv s
@[simp] theorem mem_rawConeSubshift_iff {x : FreeGroup Bool → F2Step} :
    x ∈ rawConeSubshift ↔ ∀ g s, s ≠ x g → x (g * stepToGroup s) = stepInv s := Iff.rfl
/-- Boundary cone subshift `{x | ∀ g s, x (g * s) = s⁻¹ ↔ s ≠ x g}` on `FreeGroup Bool`. -/
@[nolint defsWithUnderscore]
def coneSubshift : MulSubshift F2Step (FreeGroup Bool) := mkStep fun t s v ↦ v = stepInv s ↔ s ≠ t
@[simp] theorem mem_coneSubshift_iff {x : FreeGroup Bool → F2Step} :
    x ∈ coneSubshift ↔ ∀ g s, x (g * stepToGroup s) = stepInv s ↔ s ≠ x g := Iff.rfl
/-- `rawConeSubshift` is a subshift of finite type on `FreeGroup Bool`. -/
theorem rawConeSubshift_isOfFiniteType : rawConeSubshift.IsOfFiniteType := mkStep_isSFT _
/-- `coneSubshift` is a subshift of finite type on `FreeGroup Bool`. -/
theorem coneSubshift_isOfFiniteType : coneSubshift.IsOfFiniteType := mkStep_isSFT _
private theorem eq_nil_or_snoc {α : Type*} (w : List α) : w = [] ∨ ∃ l u, w = l ++ [u] := by
  induction w using List.reverseRecOn with
  | nil => exact Or.inl rfl | append_singleton l u _ => exact Or.inr ⟨l, u, rfl⟩
private theorem ne_stepInv_of_isReduced_snoc {l : List F2Step} {v u : F2Step}
    (h : FreeGroup.IsReduced (l ++ [v] ++ [u])) : u ≠ stepInv v := fun heq ↦ by
  have hp : FreeGroup.IsReduced [v, u] := h.infix ⟨l, [], by simp⟩
  rw [heq, FreeGroup.isReduced_cons_cons] at hp; rcases v with ⟨_ | _, _ | _⟩ <;> simp at hp
private theorem toWord_mul_stepToGroup (g : FreeGroup Bool) (s : F2Step) :
    (g * stepToGroup s).toWord =
      if g.toWord.getLast? = some (stepInv s) then g.toWord.dropLast else g.toWord ++ [s] := by
  rcases s with ⟨_, _⟩; rw [stepToGroup_eq_mk, FreeGroup.toWord_mul_mk_eq, List.concat_eq_append]
  rfl
/-- Cone rigidity on `rawConeSubshift`: on a reduced word `s ... u` (`s ≠ x 1`), `x g = u⁻¹`. -/
theorem rawConeSubshift_eq_stepInv_of_mem_cone {x : FreeGroup Bool → F2Step}
    (hx : x ∈ rawConeSubshift) {g : FreeGroup Bool} {s u : F2Step}
    (hs : s ≠ x 1) (hhead : g.toWord.head? = some s) (hlast : g.toWord.getLast? = some u) :
    x g = stepInv u := by
  suffices hmk : ∀ (w : List F2Step) {s u : F2Step}, FreeGroup.IsReduced w →
      s ≠ x 1 → w.head? = some s → w.getLast? = some u → x (FreeGroup.mk w) = stepInv u by
    simpa [FreeGroup.mk_toWord] using hmk g.toWord FreeGroup.isReduced_toWord hs hhead hlast
  intro w; induction w using List.reverseRecOn with
  | nil => intro _ _ _ _ hh; simp at hh
  | append_singleton l a ih =>
    intro s u hred hs hh hl; simp only [List.getLast?_concat, Option.some.injEq] at hl; subst hl
    rcases eq_nil_or_snoc l with rfl | ⟨l', c, rfl⟩
    · simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hh; subst hh
      simpa [stepToGroup_eq_mk] using hx 1 a hs
    · have hv_head : (l' ++ [c]).head? = some s := by rcases l' with _ | ⟨_, _⟩ <;> simpa using hh
      have hxv := ih (hred.infix ⟨[], [a], rfl⟩) hs hv_head List.getLast?_concat
      rw [← FreeGroup.mul_mk, ← stepToGroup_eq_mk]
      exact hx (FreeGroup.mk (l' ++ [c])) a (hxv ▸ ne_stepInv_of_isReduced_snoc hred)
/-- Cone rigidity on `coneSubshift`: on a reduced word `s ... u` (`s ≠ x 1`), `x g = u⁻¹`. -/
theorem coneSubshift_eq_stepInv_of_mem_cone {x : FreeGroup Bool → F2Step} (hx : x ∈ coneSubshift)
    {g : FreeGroup Bool} {s u : F2Step} (hs : s ≠ x 1) (hhead : g.toWord.head? = some s)
    (hlast : g.toWord.getLast? = some u) : x g = stepInv u :=
  rawConeSubshift_eq_stepInv_of_mem_cone (fun k t ht ↦ (hx k t).mpr ht) hs hhead hlast
/-- Edge-sink configuration on `FreeGroup Bool` pointing to `t` at `1` and towards `1` elsewhere. -/
@[nolint defsWithUnderscore]
def edgeSinkConfig (t : F2Step) (g : FreeGroup Bool) : F2Step :=
  (g.toWord.getLast?.map stepInv).getD t
/-- Every `edgeSinkConfig t` belongs to `rawConeSubshift`. -/
theorem edgeSinkConfig_mem_rawConeSubshift (t : F2Step) : edgeSinkConfig t ∈ rawConeSubshift := by
  intro g s hs; unfold edgeSinkConfig at hs ⊢; rw [toWord_mul_stepToGroup]
  rcases eq_nil_or_snoc g.toWord with hgw | ⟨l, u, hgw⟩; · simp [hgw]
  simp only [hgw, List.getLast?_concat, Option.map_some, Option.getD_some] at hs ⊢
  simp [show u ≠ stepInv s from fun he ↦ hs (by simp [he])]
/-- Counterexample on `rawConeSubshift`: `rawConeSubshift` is not minimal. -/
theorem not_minimal_rawConeSubshift : ¬ ∀ x : rawConeSubshift,
    Dense (Set.range fun g : FreeGroup Bool ↦ restrictLeftShift rawConeSubshift g x) := by
  intro hmin
  let xa : rawConeSubshift := ⟨edgeSinkConfig (false, true), edgeSinkConfig_mem_rawConeSubshift _⟩
  let xb : rawConeSubshift := ⟨edgeSinkConfig (true, true), edgeSinkConfig_mem_rawConeSubshift _⟩
  let U : Set rawConeSubshift := (fun (y : rawConeSubshift) (o : Option F2Step) ↦
    y.1 (o.elim 1 stepToGroup)) ⁻¹' {f | f none = (true, true) ∧ ∀ s, f (some s) = stepInv s}
  have hU : IsOpen U := (isOpen_discrete _).preimage
    (continuous_pi fun _ ↦ (continuous_apply _).comp continuous_subtype_val)
  obtain ⟨_, ⟨h1, hsc⟩, g, rfl⟩ :=
    (hmin xa).inter_open_nonempty U hU ⟨xb, rfl, fun s ↦ by simp [xb, edgeSinkConfig]⟩
  simp only [Option.elim_none, Option.elim_some, coe_restrictLeftShift, leftShift_apply,
    mul_one] at h1 hsc
  rcases eq_nil_or_snoc (g⁻¹).toWord with hgw | ⟨l, u, hgw⟩
  · rw [FreeGroup.toWord_eq_nil_iff.mp hgw] at h1; simp [xa, edgeSinkConfig] at h1
  · simp only [xa, edgeSinkConfig, hgw, List.getLast?_concat] at h1
    have hu : u = (true, false) := stepInv_stepInv u ▸ (congrArg stepInv h1).trans rfl
    have hmw : (g⁻¹ * stepToGroup (true, true)).toWord = l := by
      simp [toWord_mul_stepToGroup, hgw, hu]
    have hback := hsc (true, true); rcases eq_nil_or_snoc l with rfl | ⟨l', v, rfl⟩
    · rw [FreeGroup.toWord_eq_nil_iff.mp hmw] at hback; simp [xa, edgeSinkConfig] at hback
    · simp only [xa, edgeSinkConfig, hmw, List.getLast?_concat] at hback
      have hv : v = (true, true) := stepInv_stepInv v ▸ (congrArg stepInv hback).trans rfl
      exact ne_stepInv_of_isReduced_snoc (hgw ▸ FreeGroup.isReduced_toWord) (by simp [hu, hv])
/-- Counterexample on `rawConeSubshift`: `AutSubshift rawConeSubshift` is nontrivial. -/
theorem nontrivial_autSubshift_rawConeSubshift : Nontrivial (AutSubshift rawConeSubshift) := by
  classical
  let rule : (Option F2Step → F2Step) → F2Step := fun f ↦
    if (∀ s, f (some s) = stepInv s) ∧ (f none).2 = true then (!(f none).1, true) else f none
  let P : (FreeGroup Bool → F2Step) → FreeGroup Bool → Prop :=
    fun x g ↦ (∀ s : F2Step, x (g * stepToGroup s) = stepInv s) ∧ (x g).2 = true
  let flip : (FreeGroup Bool → F2Step) → FreeGroup Bool → F2Step :=
    fun x g ↦ rule fun o ↦ x (o.elim g fun s ↦ g * stepToGroup s)
  have hflip : ∀ x g, flip x g = if P x g then (!(x g).1, true) else x g := fun _ _ ↦ rfl
  have hback : ∀ {x g} (s : F2Step), P x (g * stepToGroup s) → x g = s := fun s hgs ↦ by
    simpa [stepToGroup_stepInv, mul_inv_cancel_right] using hgs.1 (stepInv s)
  have hnot_adj : ∀ {x g} (s : F2Step), P x g → ¬ P x (g * stepToGroup s) := fun s hg hgs ↦ by
    have hs2 : s.2 = false := by have h := hgs.2; rw [hg.1 s] at h; simpa [stepInv] using h
    exact Bool.false_ne_true (hs2.symm.trans (hback s hgs ▸ hg.2))
  have hP_iff : ∀ x g, P (flip x) g ↔ P x g := fun x g ↦ ⟨fun hy ↦ by
      by_contra hng; have hxg2 : (x g).2 = true := by simpa [hflip, hng] using hy.2
      obtain ⟨s, hs⟩ := not_forall.mp fun ha ↦ hng ⟨ha, hxg2⟩
      have hgs : P x (g * stepToGroup s) :=
        of_not_not fun hn ↦ hs (by simpa [hflip, hn] using hy.1 s)
      have hs2 : s.2 = false := by
        have h : (flip x (g * stepToGroup s)).2 = true := by simp [hflip, hgs]
        rw [hy.1 s] at h; simpa [stepInv] using h
      exact Bool.false_ne_true (hs2.symm.trans (hback s hgs ▸ hxg2)),
    fun hg ↦ ⟨fun s ↦ by simp [hflip, hnot_adj s hg, hg.1 s], by simp [hflip, hg]⟩⟩
  have hinvol : ∀ x, flip (flip x) = x := fun x ↦ funext fun g ↦ by
    by_cases hg : P x g
    · simp only [hflip, (hP_iff x g).mpr hg, hg, ↓reduceIte, Bool.not_not]
      exact Prod.ext rfl hg.2.symm
    · simp [hflip, hg, mt (hP_iff x g).mp hg]
  have hmem : ∀ x ∈ rawConeSubshift, flip x ∈ rawConeSubshift := fun x hx g s hs ↦ by
    have hngs : ¬ P x (g * stepToGroup s) := fun hgs ↦ hs <| by
      have hng : ¬ P x g := by
        simpa [stepToGroup_stepInv, mul_inv_cancel_right] using hnot_adj (stepInv s) hgs
      simp [hflip, hng, hback s hgs]
    rw [show flip x (g * stepToGroup s) = x (g * stepToGroup s) by simp [hflip, hngs]]
    exact if hg : P x g then hg.1 s else hx g s (by simpa [hflip, hg] using hs)
  have hcont : Continuous (fun x : rawConeSubshift ↦
      (⟨flip x.1, hmem x.1 x.2⟩ : rawConeSubshift)) := by
    refine Continuous.subtype_mk (continuous_pi fun g ↦ ?_) _
    have h1 : Continuous (fun (x : rawConeSubshift) (o : Option F2Step) ↦
        x.1 (o.elim g fun s ↦ g * stepToGroup s)) :=
      continuous_pi fun o ↦ (continuous_apply _).comp continuous_subtype_val
    exact (continuous_of_discreteTopology (f := rule)).comp h1
  let aut : AutSubshift rawConeSubshift := AutSubshift.ofContinuousBijective
    (fun x ↦ ⟨flip x.1, hmem x.1 x.2⟩) hcont (fun g x ↦ Subtype.ext (funext fun h ↦ by
      simp [hflip, P, coe_restrictLeftShift, leftShift_apply, mul_assoc]))
    (Function.Involutive.bijective fun x ↦ Subtype.ext (hinvol x.1))
  refine ⟨1, aut, fun heq ↦ ?_⟩
  let x₀ : rawConeSubshift := ⟨edgeSinkConfig (false, true), edgeSinkConfig_mem_rawConeSubshift _⟩
  have hv := congrFun (congrArg Subtype.val
    (congrArg (fun e : AutSubshift rawConeSubshift ↦ e.1 x₀) heq)) 1
  have hp0 : P x₀.1 1 := ⟨fun s ↦ by simp [x₀, edgeSinkConfig], rfl⟩
  simp only [AutSubshift.one_apply, aut, AutSubshift.coe_ofContinuousBijective] at hv
  change x₀.1 1 = flip x₀.1 1 at hv; simp [hflip, hp0, x₀, edgeSinkConfig] at hv

private def rayWord (r : ℕ → F2Step) : ℕ → List F2Step | 0 => [] | n + 1 => rayWord r n ++ [r n]
@[simp] private theorem length_rayWord (r : ℕ → F2Step) : ∀ n, (rayWord r n).length = n
  | 0 => rfl | n + 1 => by simp [rayWord, length_rayWord r n]
private theorem rayWord_snoc_iff (r : ℕ → F2Step) (w : List F2Step) (s : F2Step) :
    w ++ [s] = rayWord r (w ++ [s]).length ↔ w = rayWord r w.length ∧ s = r w.length := by
  simp only [List.length_append, List.length_singleton, rayWord]
  exact ⟨fun h ↦ ⟨(List.append_inj h (length_rayWord r w.length).symm).1,
    List.singleton_inj.mp (List.append_inj h (length_rayWord r w.length).symm).2⟩,
    fun ⟨h1, h2⟩ ↦ by rw [← h1, h2]⟩
private def rayConfigAux (r : ℕ → F2Step) (w : List F2Step) : F2Step :=
  if w = rayWord r w.length then r w.length else (w.getLast?.map stepInv).getD (r 0)
private theorem rayConfigAux_of_eq {r : ℕ → F2Step} {w : List F2Step} (h : w = rayWord r w.length) :
    rayConfigAux r w = r w.length := ite_eq_left_iff.mpr fun hc ↦ (hc h).elim
private theorem rayConfigAux_of_ne {r : ℕ → F2Step} {w : List F2Step} (h : w ≠ rayWord r w.length) :
    rayConfigAux r w = (w.getLast?.map stepInv).getD (r 0) :=
  ite_eq_right_iff.mpr fun hc ↦ (h hc).elim

/-- Configuration in `coneSubshift` determined by an infinite ray `r : ℕ → F2Step`. -/
@[nolint defsWithUnderscore]
def rayConfig (r : ℕ → F2Step) (g : FreeGroup Bool) : F2Step := rayConfigAux r g.toWord
/-- If `∀ n, r (n + 1) ≠ stepInv (r n)`, then `rayConfig r` belongs to `coneSubshift`. -/
theorem rayConfig_mem_coneSubshift {r : ℕ → F2Step} (hr : ∀ n : ℕ, r (n + 1) ≠ stepInv (r n)) :
    rayConfig r ∈ coneSubshift := by
  intro g s; unfold rayConfig; have hmul := toWord_mul_stepToGroup g s
  by_cases hon : g.toWord = rayWord r g.toWord.length
  · rw [rayConfigAux_of_eq hon]; by_cases hlast : g.toWord.getLast? = some (stepInv s)
    · rcases hn : g.toWord.length with _ | k
      · rw [hn] at hon; simp [hon, rayWord] at hlast
      · rw [hn, rayWord] at hon; have hrk : r k = stepInv s := by simpa [hon] using hlast
        have hs : s ≠ r (k + 1) := fun he ↦ hr k (by rw [← he, hrk, stepInv_stepInv])
        rw [hlast] at hmul; rw [show (g * stepToGroup s).toWord = rayWord r k by
          simpa [hon] using hmul, rayConfigAux_of_eq (by simp), length_rayWord]
        exact ⟨fun _ ↦ hs, fun _ ↦ hrk⟩
    · rw [show (g * stepToGroup s).toWord = g.toWord ++ [s] by simpa [hlast] using hmul]
      by_cases hs : s = r g.toWord.length
      · rw [rayConfigAux_of_eq ((rayWord_snoc_iff r g.toWord s).mpr ⟨hon, hs⟩)]
        simp [hs, hr g.toWord.length]
      · rw [rayConfigAux_of_ne fun h ↦ hs ((rayWord_snoc_iff r g.toWord s).mp h).2]; simp [hs]
  · rcases eq_nil_or_snoc g.toWord with hgw | ⟨l, u, hgw⟩
    · exact (hon (by simp [hgw, rayWord])).elim
    · rw [rayConfigAux_of_ne hon]; simp only [hgw, List.getLast?_concat, Option.map_some,
        Option.getD_some]
      rw [hgw] at hmul hon; simp only [List.getLast?_concat, List.dropLast_concat] at hmul
      by_cases hs : s = stepInv u
      · subst hs; rw [show (g * stepToGroup (stepInv u)).toWord = l by simpa using hmul,
          stepInv_stepInv]
        suffices hne_u : rayConfigAux r l ≠ u by simp [hne_u]
        by_cases hon_l : l = rayWord r l.length
        · rw [rayConfigAux_of_eq hon_l]
          exact fun he ↦ hon ((rayWord_snoc_iff r l u).mpr ⟨hon_l, he.symm⟩)
        · rcases eq_nil_or_snoc l with rfl | ⟨l', v, rfl⟩; · exact (hon_l (by simp [rayWord])).elim
          rw [rayConfigAux_of_ne hon_l]; simp only [List.getLast?_concat, Option.map_some,
            Option.getD_some]
          exact fun he ↦ ne_stepInv_of_isReduced_snoc (hgw ▸ FreeGroup.isReduced_toWord) he.symm
      · have hsu : u ≠ stepInv s := fun he ↦ hs (by rw [he, stepInv_stepInv])
        rw [show (g * stepToGroup s).toWord = l ++ [u] ++ [s] by simpa [hsu] using hmul,
          rayConfigAux_of_ne fun h ↦ hon ((rayWord_snoc_iff r (l ++ [u]) s).mp h).1]; simp [hs]
private theorem isReduced_rayWord {r : ℕ → F2Step} (hr : ∀ n : ℕ, r (n + 1) ≠ stepInv (r n)) :
    ∀ n : ℕ, FreeGroup.IsReduced (rayWord r n)
  | 0 => FreeGroup.IsReduced.nil | 1 => FreeGroup.IsReduced.singleton
  | n + 2 => by
    have hpair : FreeGroup.IsReduced [r n, r (n + 1)] := by
      rw [FreeGroup.isReduced_cons_cons]; refine ⟨fun h1 ↦ ?_, FreeGroup.IsReduced.singleton⟩
      by_contra h2; apply hr n
      rcases h0 : r n with ⟨_, _ | _⟩ <;> rcases h1' : r (n + 1) with ⟨_, _ | _⟩ <;> simp_all
    simpa [rayWord] using (isReduced_rayWord hr (n + 1)).append_overlap hpair (List.cons_ne_nil _ _)
/-- `coneSubshift` is uncountable. -/
theorem not_countable_coneSubshift : ¬ Countable coneSubshift := by
  intro _; let posRay : (ℕ → Bool) → ℕ → F2Step := fun f n ↦ (f n, true)
  have hred : ∀ f n, posRay f (n + 1) ≠ stepInv (posRay f n) :=
    fun _ _ h ↦ Bool.noConfusion (congrArg Prod.snd h)
  have hinj : Injective (fun f : ℕ → Bool ↦
      (⟨rayConfig (posRay f), rayConfig_mem_coneSubshift (hred f)⟩ : coneSubshift)) := by
    intro f₁ f₂ heq
    have hcfg : rayConfig (posRay f₁) = rayConfig (posRay f₂) := congrArg Subtype.val heq
    refine funext fun k ↦ Nat.strongRecOn k fun k ih ↦ ?_
    let g := FreeGroup.mk (rayWord (posRay f₁) k)
    have hgw : g.toWord = rayWord (posRay f₁) k := (isReduced_rayWord (hred f₁) k).reduce_eq
    have hw_eq : ∀ m ≤ k, rayWord (posRay f₁) m = rayWord (posRay f₂) m := fun m hm ↦ by
      induction m with
      | zero => rfl | succ m ihm => simp [rayWord, posRay, ihm (by omega), ih m (by omega)]
    have hv := congrFun hcfg g; rw [rayConfig, rayConfig, hgw, rayConfigAux_of_eq (by simp)] at hv
    rw [hw_eq k le_rfl, rayConfigAux_of_eq (by simp)] at hv
    simpa [posRay] using congrArg Prod.fst hv
  have _ : Countable (ℕ → Bool) := Function.Injective.countable hinj
  obtain ⟨enum, henum⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n, hn⟩ := henum fun m ↦ !(enum m m); exact Bool.not_ne_self _ (congrFun hn n).symm
private def coneRayPath (y : FreeGroup Bool → F2Step) : ℕ → FreeGroup Bool
  | 0 => 1 | n + 1 => coneRayPath y n * stepToGroup (y (coneRayPath y n))
private theorem toWord_coneRayPath {y : FreeGroup Bool → F2Step} (hy : y ∈ coneSubshift) :
    ∀ n : ℕ, (coneRayPath y n).toWord = rayWord (fun i ↦ y (coneRayPath y i)) n
  | 0 => rfl
  | n + 1 => by
    rw [coneRayPath, toWord_mul_stepToGroup, toWord_coneRayPath hy n]
    rcases n with _ | k; · rfl
    have hne : some (y (coneRayPath y k)) ≠ some (stepInv (y (coneRayPath y (k + 1)))) := by
      rw [ne_eq, Option.some.injEq]; intro he
      exact ((hy (coneRayPath y k) (y (coneRayPath y k))).mp
        (by simpa [coneRayPath] using (congrArg stepInv he).symm)) rfl
    simp [rayWord, hne]
private theorem toWord_mul_head?_of_length_lt :
    ∀ (w : List F2Step) (a : FreeGroup Bool), w.length < a.toWord.length →
      (a * FreeGroup.mk w).toWord.head? = a.toWord.head?
  | [], a, _ => by simp [← FreeGroup.one_eq_mk]
  | s :: w', a, hlen => by
    have h2 : 2 ≤ a.toWord.length := by simp at hlen; omega
    rw [show FreeGroup.mk (s :: w') = stepToGroup s * FreeGroup.mk w' by
      rw [stepToGroup_eq_mk]; exact (FreeGroup.mul_mk (L₁ := [s]) (L₂ := w')).symm, ← mul_assoc]
    have ha' : w'.length < (a * stepToGroup s).toWord.length ∧
        (a * stepToGroup s).toWord.head? = a.toWord.head? := by
      rw [toWord_mul_stepToGroup]; rcases haw : a.toWord with _ | ⟨x₁, _ | ⟨x₂, tl⟩⟩
      · simp [haw] at h2
      · simp [haw] at h2
      · simp only [haw] at hlen ⊢; by_cases hc : (x₁ :: x₂ :: tl).getLast? = some (stepInv s)
        · refine ⟨by simp only [hc, ↓reduceIte, List.length_dropLast]; simp at hlen ⊢; omega, ?_⟩
          simp only [hc, ↓reduceIte]; cases tl <;> rfl
        · simp only [hc, ↓reduceIte, List.cons_append, List.head?_cons, and_true]
          simp at hlen ⊢; omega
    exact (toWord_mul_head?_of_length_lt w' (a * stepToGroup s) ha'.1).trans ha'.2
private theorem exists_cone_embed_coneSubshift {x y : FreeGroup Bool → F2Step}
    (hx : x ∈ coneSubshift) (hy : y ∈ coneSubshift) {s : F2Step} (hs : s ≠ x 1)
    (F : Finset (FreeGroup Bool)) :
    ∃ h : FreeGroup Bool, ∀ f ∈ F, (h * f).toWord.head? = some s ∧ x (h * f) = y f := by
  let N : ℕ := F.sup FreeGroup.norm; let gy := coneRayPath y (N + 1)
  let rN := y (coneRayPath y N); let m : F2Step := (!s.1, !rN.2)
  have hgy_len : gy⁻¹.toWord.length = N + 1 := by simp [gy, toWord_coneRayPath hy (N + 1)]
  have hgy_head : gy⁻¹.toWord.head? = some (stepInv rN) := by
    rw [FreeGroup.toWord_inv, FreeGroup.invRev, toWord_coneRayPath hy (N + 1), rayWord,
      List.head?_reverse, List.getLast?_map, List.getLast?_concat]; rfl
  refine ⟨stepToGroup s * (stepToGroup m * gy⁻¹), fun f hf ↦ ?_⟩; let z := gy⁻¹ * f
  have hz_head : z.toWord.head? = some (stepInv rN) := by
    have h := toWord_mul_head?_of_length_lt f.toWord gy⁻¹
      (hgy_len ▸ Nat.lt_succ_of_le (Finset.le_sup (f := FreeGroup.norm) hf))
    rwa [FreeGroup.mk_toWord, hgy_head] at h
  have hz_ne : z.toWord ≠ [] := fun h0 ↦ by simp [h0] at hz_head
  let uf := z.toWord.getLast hz_ne
  have hz_last : z.toWord.getLast? = some uf := List.getLast?_eq_some_getLast hz_ne
  have hyf : y f = stepInv uf := by
    have hy_step : stepInv rN ≠ y gy := fun he ↦ ((hy (coneRayPath y N) rN).mp he.symm) rfl
    exact (show gy * z = f by simp [z]) ▸ coneSubshift_eq_stepInv_of_mem_cone
      (coneSubshift.mapsTo gy hy) (by simpa [mulShift] using hy_step) hz_head hz_last
  have hprep : ∀ (p : F2Step) (q : FreeGroup Bool), q.toWord.head? ≠ some (stepInv p) →
      (stepToGroup p * q).toWord = p :: q.toWord := fun ⟨_, _⟩ q hne ↦ by
    rw [stepToGroup_eq_mk, FreeGroup.toWord_mk_mul_eq]
    exact ite_eq_right_iff.mpr fun hc ↦ (hne hc).elim
  have hmz : (stepToGroup m * z).toWord = m :: z.toWord := hprep m z <| by
    rw [hz_head, ne_eq, Option.some.injEq]
    exact fun he ↦ by simpa [m, stepInv] using congrArg Prod.snd he
  have hhf : (stepToGroup s * (stepToGroup m * z)).toWord = s :: m :: z.toWord := by
    rw [hprep s _ (by
      rw [hmz, List.head?_cons, ne_eq, Option.some.injEq]
      exact fun he ↦ by simpa [m, stepInv] using congrArg Prod.fst he), hmz]
  have hhf_last : (stepToGroup s * (stepToGroup m * z)).toWord.getLast? = some uf := by
    rw [hhf]; rcases hzw : z.toWord with _ | ⟨_, _⟩; · exact (hz_ne hzw).elim
    rw [hzw] at hz_last; exact hz_last
  rw [show stepToGroup s * (stepToGroup m * gy⁻¹) * f = stepToGroup s * (stepToGroup m * z) by
    simp [z, mul_assoc], hyf]
  exact ⟨by rw [hhf]; rfl, coneSubshift_eq_stepInv_of_mem_cone hx hs (by rw [hhf]; rfl) hhf_last⟩
/-- `coneSubshift` is minimal: every `FreeGroup Bool`-orbit in `coneSubshift` is dense. -/
theorem minimal_coneSubshift : ∀ x : coneSubshift,
    Dense (Set.range fun g : FreeGroup Bool ↦ restrictLeftShift coneSubshift g x) := by
  intro x; rw [dense_iff_inter_open]; rintro U hU ⟨y, hyU⟩
  obtain ⟨V, hVopen, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨F, u, hu, hpi⟩ := isOpen_pi_iff.mp hVopen y.1 hyU
  obtain ⟨h, hh⟩ := exists_cone_embed_coneSubshift x.2 y.2
    (s := (!(x.1 1).1, false)) (fun he ↦ by simpa using congrArg Prod.fst he) F
  refine ⟨restrictLeftShift coneSubshift h⁻¹ x, hpi fun f hf ↦ ?_, h⁻¹, rfl⟩
  simpa [coe_restrictLeftShift, leftShift_apply, (hh f (Finset.mem_coe.mp hf)).2] using (hu f hf).2
/-- The automorphism group `AutSubshift coneSubshift` is trivial. -/
theorem subsingleton_autSubshift_coneSubshift : Subsingleton (AutSubshift coneSubshift) := by
  refine Subsingleton.intro fun φ₁ φ₂ ↦ ?_
  suffices htriv : ∀ φ : AutSubshift coneSubshift, φ = 1 by rw [htriv φ₁, htriv φ₂]
  intro φ; let x₀ : coneSubshift := ⟨rayConfig (fun _ ↦ (false, true)),
    rayConfig_mem_coneSubshift fun _ h ↦ Bool.noConfusion (congrArg Prod.snd h)⟩
  obtain ⟨U, f, hf⟩ := (continuous_and_isMulShiftEquivariant_iff_of_nonempty ⟨x₀.1, x₀.2⟩
    (fun z : coneSubshift ↦ (φ.1 z).1)).mp ⟨continuous_subtype_val.comp φ.1.continuous,
      fun g z ↦ congrArg Subtype.val (φ.map_restrictShift g z)⟩
  let s : F2Step := (!(x₀.1 1).1, !((φ.1 x₀).1 1).2)
  have hs_x₀ : s ≠ x₀.1 1 := fun he ↦ by simpa [s] using congrArg Prod.fst he
  have hs_φx₀ : s ≠ (φ.1 x₀).1 1 := fun he ↦ by simpa [s] using congrArg Prod.snd he
  have h1_id : ∀ z : coneSubshift, (φ.1 z).1 1 = z.1 1 := fun z ↦ by
    obtain ⟨h, hh⟩ := exists_cone_embed_coneSubshift x₀.2 z.2 hs_x₀ (insert 1 U)
    have hh1 := hh 1 (Finset.mem_insert_self 1 U); rw [mul_one] at hh1
    have hh_ne : h.toWord ≠ [] := fun h0 ↦ by rw [h0] at hh1; simp at hh1
    have hh_last := List.getLast?_eq_some_getLast hh_ne
    have hφ_cone : (φ.1 x₀).1 h = x₀.1 h :=
      (coneSubshift_eq_stepInv_of_mem_cone (φ.1 x₀).2 hs_φx₀ hh1.1 hh_last).trans
        (coneSubshift_eq_stepInv_of_mem_cone x₀.2 hs_x₀ hh1.1 hh_last).symm
    have hblock : (fun u : U ↦ x₀.1 (h * u.1)) = (fun u : U ↦ z.1 u.1) :=
      funext fun u ↦ (hh u.1 (Finset.mem_insert_of_mem u.2)).2
    calc (φ.1 z).1 1 = f (fun u : U ↦ z.1 (1 * u.1)) := by simpa using congrFun (hf z) 1
      _ = f (fun u : U ↦ x₀.1 (h * u.1)) := by simp_rw [one_mul]; rw [hblock]
      _ = (φ.1 x₀).1 h := (congrFun (hf x₀) h).symm
      _ = z.1 1 := hφ_cone.trans hh1.2
  apply AutSubshift.ext; intro z; apply Subtype.ext; funext g
  have hz' := h1_id (restrictLeftShift coneSubshift g⁻¹ z)
  rw [φ.map_restrictLeftShift] at hz'; simpa [coe_restrictLeftShift, leftShift_apply] using hz'
end FreeGroupCones

/-! ### 3. Finite-group counterexample to Ryan's theorem -/

section FiniteRyanExample
/-- Over a finite group `G`, every `G`-subshift is strongly irreducible (`K = Finset.univ`). -/
theorem isStronglyIrreducible_of_finiteGroup {A G : Type*} [TopologicalSpace A] [Group G]
    [Finite G] (X : MulSubshift A G) : IsStronglyIrreducible X := by
  let _ : Fintype G := Fintype.ofFinite G
  refine isStronglyIrreducible_iff.mpr ⟨Finset.univ, isStronglyIrreducibleWith_iff.mpr ?_⟩
  intro S T hdisj p hp q hq; rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · obtain ⟨y, hy, rfl⟩ := mem_lang_iff.mp hq
    exact ⟨y, hy, funext fun u ↦ (Finset.notMem_empty u.1 u.2).elim, rfl⟩
  · rcases T.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
    · obtain ⟨x, hx, rfl⟩ := mem_lang_iff.mp hp
      exact ⟨x, hx, rfl, funext fun v ↦ (Finset.notMem_empty v.1 v.2).elim⟩
    · exact (hdisj s₀ hs₀ (s₀⁻¹ * t₀) (Finset.mem_univ _) (by simp [ht₀])).elim
/-- Over a finite group `G` and finite discrete alphabet `A`, every `G`-subshift is an SFT. -/
theorem isOfFiniteType_of_finiteGroup {A G : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [Finite A] [Inhabited A] [Group G] [Finite G] (X : MulSubshift A G) : X.IsOfFiniteType := by
  let _ : Fintype G := Fintype.ofFinite G
  refine MulSubshift.HasWindow.isOfFiniteType (W := Finset.univ)
    ⟨{p | p.support = Finset.univ ∧ p.config ∉ X}, fun _ hp ↦ hp.1.le, ?_⟩
  ext x; rw [MulSubshift.mem_ofForbidden_iff]
  refine ⟨fun hx p ⟨hpW, hnotX⟩ g hoc ↦ hnotX <|
    (funext fun h ↦ (Pattern.mulOccursInAt_iff.mp hoc h (hpW ▸ Finset.mem_univ h)).symm) ▸
      X.mapsTo g hx, fun hforb ↦ ?_⟩
  by_contra hxX; let p := Pattern.fromConfig x Finset.univ
  have hp_cfg : p.config = x := funext fun h ↦
    Pattern.fromConfig_config_of_mem x Finset.univ (Finset.mem_univ h)
  exact hforb p ⟨Pattern.fromConfig_support _ _, hp_cfg ▸ hxX⟩ 1
    (Pattern.mulOccursInAt_one_fromConfig x Finset.univ)
private theorem ryanPred_comp_equiv {G : Type*} (e : G ≃ G) {x : G → Bool}
    (hx : (∀ g, x g = false) ∨ (∀ g, x g = true) ∨ {g : G | x g = true}.ncard = 1) :
    (∀ g, x (e g) = false) ∨ (∀ g, x (e g) = true) ∨ {g : G | x (e g) = true}.ncard = 1 := by
  rcases hx with h0 | h1 | hsing
  · exact Or.inl fun g ↦ h0 (e g)
  · exact Or.inr (Or.inl fun g ↦ h1 (e g))
  · obtain ⟨g₀, hg₀⟩ := Set.ncard_eq_one.mp hsing; refine Or.inr (Or.inr ?_)
    have hset : {g : G | x (e g) = true} = {e.symm g₀} := by
      ext g; have hm := Set.ext_iff.mp hg₀ (e g)
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hm ⊢
      exact hm.trans ⟨fun h ↦ by rw [← h, e.symm_apply_apply],
        fun h ↦ by rw [h, e.apply_symm_apply]⟩
    rw [hset, Set.ncard_singleton]
/-- Finite-group subshift `X = {0^G, 1^G} ∪ {x ∈ {0, 1}^G | |x⁻¹(1)| = 1}`. -/
@[nolint defsWithUnderscore]
def finiteRyanSubshift (G : Type*) [Group G] [Finite G] : MulSubshift Bool G where
  carrier := {x | (∀ g, x g = false) ∨ (∀ g, x g = true) ∨ {g : G | x g = true}.ncard = 1}
  isClosed := (Set.toFinite _).isClosed
  mapsTo h _ hx := ryanPred_comp_equiv (Equiv.mulLeft h) hx
@[simp] theorem mem_finiteRyanSubshift_iff {G : Type*} [Group G] [Finite G] {x : G → Bool} :
    x ∈ finiteRyanSubshift G ↔
      (∀ g, x g = false) ∨ (∀ g, x g = true) ∨ {g : G | x g = true}.ncard = 1 := Iff.rfl
/-- `finiteRyanSubshift G` is strongly irreducible. -/
theorem isStronglyIrreducible_finiteRyanSubshift (G : Type*) [Group G] [Finite G] :
    IsStronglyIrreducible (finiteRyanSubshift G) :=
  isStronglyIrreducible_of_finiteGroup (finiteRyanSubshift G)
/-- `finiteRyanSubshift G` is a subshift of finite type. -/
theorem isOfFiniteType_finiteRyanSubshift (G : Type*) [Group G] [Finite G] :
    (finiteRyanSubshift G).IsOfFiniteType := isOfFiniteType_of_finiteGroup (finiteRyanSubshift G)
/-- The left shift action on `finiteRyanSubshift G` is faithful (`fixSubgroup = ⊥`). -/
theorem isFaithful_finiteRyanSubshift (G : Type*) [Group G] [Finite G] :
    IsFaithful (finiteRyanSubshift G) := by
  classical
  rw [isFaithful_iff]; intro g hfix; let x₁ : G → Bool := fun h ↦ decide (h = 1)
  have hx₁ : x₁ ∈ finiteRyanSubshift G := Or.inr (Or.inr (by
    rw [show {h : G | x₁ h = true} = {1} by ext h; simp [x₁], Set.ncard_singleton]))
  simpa [leftShift_apply, x₁] using (congrFun (hfix x₁ hx₁) g).symm
/-- Group isomorphism `AutSubshift (finiteRyanSubshift G) ≃* G × Multiplicative (ZMod 2)`. -/
@[nolint defsWithUnderscore]
noncomputable def finiteRyanAutMulEquiv (G : Type*) [Group G] [Finite G] :
    AutSubshift (finiteRyanSubshift G) ≃* G × Multiplicative (ZMod 2) := by
  let z2b : Multiplicative (ZMod 2) → Bool := fun ε ↦ decide (Multiplicative.toAdd ε = 1)
  have hz2b_mul : ∀ ε₁ ε₂, z2b (ε₁ * ε₂) = bne (z2b ε₁) (z2b ε₂) := fun ε₁ ε₂ ↦ by
    obtain ⟨a₁, rfl⟩ := Multiplicative.ofAdd.surjective ε₁
    obtain ⟨a₂, rfl⟩ := Multiplicative.ofAdd.surjective ε₂
    dsimp only [z2b]; rw [← ofAdd_add, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
    fin_cases a₁ <;> fin_cases a₂ <;> decide
  classical
  let c : Bool → finiteRyanSubshift G := fun b ↦
    ⟨fun _ ↦ b, Bool.rec (Or.inl fun _ ↦ rfl) (Or.inr (Or.inl fun _ ↦ rfl)) b⟩
  let ryanAct : G → Bool → (G → Bool) → G → Bool := fun g b x ↦
    if ∀ t, x t = x 1 then fun _ ↦ cond b (!(x 1)) (x 1) else rightShift g x
  have rc_pos : ∀ {g b} {x : G → Bool}, (∀ t, x t = x 1) →
      ryanAct g b x = fun _ ↦ cond b (!(x 1)) (x 1) :=
    fun hc ↦ ite_eq_left_iff.mpr fun h ↦ (h hc).elim
  have rc_neg : ∀ {g b} {x : G → Bool}, (¬ ∀ t, x t = x 1) → ryanAct g b x = rightShift g x :=
    fun hnc ↦ ite_eq_right_iff.mpr fun h ↦ (hnc h).elim
  have hfix_iff : ∀ x : finiteRyanSubshift G,
      (∀ h : G, restrictLeftShift (finiteRyanSubshift G) h x = x) ↔ ∀ t, x.1 t = x.1 1 :=
    fun x ↦ ⟨fun hfx t ↦ by
      simpa [coe_restrictLeftShift, leftShift_apply] using
        congrFun (congrArg Subtype.val (hfx t⁻¹)) 1,
      fun hc h ↦ Subtype.ext (funext fun t ↦ by
        rw [coe_restrictLeftShift, leftShift_apply]; exact (hc (h⁻¹ * t)).trans (hc t).symm)⟩
  have const_rs : ∀ (g : G) (x : G → Bool),
      (∀ t, rightShift g x t = rightShift g x 1) ↔ ∀ t, x t = x 1 := fun g x ↦
    ⟨fun h t ↦ by simpa [rightShift_apply] using (h (t * g⁻¹)).trans (h g⁻¹).symm,
      fun h t ↦ by simpa [rightShift_apply] using (h (t * g)).trans (h g).symm⟩
  have hmem (g) (b) (x : finiteRyanSubshift G) : ryanAct g b x.1 ∈ finiteRyanSubshift G := by
    by_cases hc : ∀ t, x.1 t = x.1 1
    · rw [rc_pos hc]; exact (c (cond b (!(x.1 1)) (x.1 1))).2
    · rw [rc_neg hc, rightShift_def]; exact ryanPred_comp_equiv (Equiv.mulRight g) x.2
  have hone : ∀ x : G → Bool, ryanAct 1 false x = x := fun x ↦ by
    by_cases hc : ∀ t, x t = x 1; · rw [rc_pos hc]; exact funext fun t ↦ (hc t).symm
    · rw [rc_neg hc, rightShift_one]
  have hmul : ∀ g₁ g₂ b₁ b₂ (x : G → Bool),
      ryanAct (g₁ * g₂) (bne b₁ b₂) x = ryanAct g₁ b₁ (ryanAct g₂ b₂ x) := fun g₁ g₂ b₁ b₂ x ↦ by
    by_cases hc : ∀ t, x t = x 1
    · rw [rc_pos hc, rc_pos hc, rc_pos (fun _ ↦ rfl)]; funext _
      cases b₁ <;> cases b₂ <;> cases x 1 <;> rfl
    · rw [rc_neg hc, rc_neg hc, rc_neg (mt (const_rs g₂ x).mp hc), rightShift_mul]
  have hsh : ∀ g b h (x : G → Bool),
      ryanAct g b (leftShift h x) = leftShift h (ryanAct g b x) := fun g b h x ↦ by
    have hlc : (∀ t, leftShift h x t = leftShift h x 1) ↔ ∀ t, x t = x 1 :=
      ⟨fun hl t ↦ by simpa [leftShift_apply] using (hl (h * t)).trans (hl h).symm,
        fun hc t ↦ by rw [leftShift_apply, leftShift_apply]; exact (hc _).trans (hc _).symm⟩
    by_cases hc : ∀ t, x t = x 1
    · rw [rc_pos (hlc.mpr hc), rc_pos hc]; funext _; simp [leftShift_apply, hc h⁻¹]
    · rw [rc_neg (mt hlc.mp hc), rc_neg hc, rightShift_leftShift]
  let act : G × Multiplicative (ZMod 2) → finiteRyanSubshift G → finiteRyanSubshift G :=
    fun p x ↦ ⟨ryanAct p.1 (z2b p.2) x.1, hmem p.1 (z2b p.2) x⟩
  have hact_one : ∀ x, act 1 x = x := fun x ↦ Subtype.ext (hone x.1)
  have hact_mul : ∀ p q x, act (p * q) x = act p (act q x) := fun p q x ↦
    Subtype.ext (by dsimp [act]; rw [hz2b_mul, hmul])
  let ψ : G × Multiplicative (ZMod 2) →* AutSubshift (finiteRyanSubshift G) :=
    { toFun := fun p ↦ AutSubshift.mkOfHomeomorph
        { toFun := act p, invFun := act p⁻¹
          left_inv := fun x ↦ by rw [← hact_mul, inv_mul_cancel, hact_one]
          right_inv := fun x ↦ by rw [← hact_mul, mul_inv_cancel, hact_one]
          continuous_toFun := continuous_of_discreteTopology
          continuous_invFun := continuous_of_discreteTopology }
        (fun h x ↦ Subtype.ext (by dsimp [act]; rw [coe_restrictLeftShift, coe_restrictLeftShift,
          hsh]))
      map_one' := AutSubshift.ext fun x ↦ by
        simp only [AutSubshift.coe_mkOfHomeomorph, AutSubshift.one_apply]; exact hact_one x
      map_mul' := fun p q ↦ AutSubshift.ext fun x ↦ by
        simp only [AutSubshift.coe_mkOfHomeomorph, AutSubshift.mul_apply]; exact hact_mul p q x }
  have hψ_val : ∀ p x, ((ψ p).1 x).1 = ryanAct p.1 (z2b p.2) x.1 := fun p x ↦ by
    dsimp only [ψ, MonoidHom.coe_mk, OneHom.coe_mk]; rw [AutSubshift.coe_mkOfHomeomorph]; rfl
  let ind : G → finiteRyanSubshift G := fun a ↦ ⟨fun t ↦ decide (t = a), Or.inr (Or.inr (by
    rw [show {t : G | decide (t = a) = true} = {a} by ext t; simp, Set.ncard_singleton]))⟩
  have hind_nc : ∀ [Nontrivial G] (a : G), ¬ ∀ t, (ind a).1 t = (ind a).1 1 := fun a ha ↦ by
    obtain ⟨t, ht⟩ := exists_ne a; exact ht (by simpa [ind] using (ha t).trans (ha a).symm)
  refine (MulEquiv.ofBijective ψ ⟨?_, fun φ ↦ ?_⟩).symm
  · rintro ⟨g₁, ε₁⟩ ⟨g₂, ε₂⟩ heq
    have hz : z2b ε₁ = z2b ε₂ := by
      have hv := congrFun (congrArg Subtype.val
        (congrArg (fun e : AutSubshift _ ↦ e.1 (c false)) heq)) 1
      rw [hψ_val, hψ_val, rc_pos (fun _ ↦ rfl), rc_pos (fun _ ↦ rfl)] at hv
      cases h1 : z2b ε₁ <;> cases h2 : z2b ε₂ <;> simp [c, h1, h2] at hv ⊢
    have hp2 : ε₁ = ε₂ := by
      obtain ⟨a₁, rfl⟩ := Multiplicative.ofAdd.surjective ε₁
      obtain ⟨a₂, rfl⟩ := Multiplicative.ofAdd.surjective ε₂
      dsimp only [z2b] at hz; rw [toAdd_ofAdd, toAdd_ofAdd] at hz
      congr 1; fin_cases a₁ <;> fin_cases a₂ <;> first | rfl | cases hz
    by_cases hnt : Nontrivial G
    · have hv := congrFun (congrArg Subtype.val
        (congrArg (fun e : AutSubshift _ ↦ e.1 (ind 1)) heq)) g₁⁻¹
      rw [hψ_val, hψ_val, rc_neg (hind_nc 1), rc_neg (hind_nc 1)] at hv
      simp only [rightShift_apply, ind, inv_mul_cancel, decide_true] at hv
      exact Prod.ext (eq_of_inv_mul_eq_one (of_decide_eq_true hv.symm)) hp2
    · exact Prod.ext ((not_nontrivial_iff_subsingleton.mp hnt).elim g₁ g₂) hp2
  · have hφ_const : ∀ b : Bool, ∀ t, (φ.1 (c b)).1 t = (φ.1 (c b)).1 1 := fun b ↦
      (hfix_iff _).mp fun h ↦ by
        rw [← φ.map_restrictLeftShift, (hfix_iff (c b)).mpr (fun _ ↦ rfl) h]
    obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Bool, (φ.1 (c false)).1 1 = b₀ := ⟨_, rfl⟩
    have hb₁ : (φ.1 (c true)).1 1 = !b₀ := by
      have hne : (φ.1 (c true)).1 1 ≠ b₀ := fun he ↦ Bool.false_ne_true <|
        congrFun (congrArg Subtype.val (φ.1.injective (Subtype.ext (funext fun t ↦
          (hφ_const false t).trans ((hb₀.trans he.symm).trans (hφ_const true t).symm))))) 1
      rcases b₀ with _ | _ <;> rcases hbt : (φ.1 (c true)).1 1 with _ | _ <;> simp [hbt] at hne ⊢
    let ε : Multiplicative (ZMod 2) := cond b₀ (Multiplicative.ofAdd 1) 1
    have hzε : z2b ε = b₀ := by cases b₀ <;> decide
    have hε_c : ∀ (g : G) (x : finiteRyanSubshift G), (∀ t, x.1 t = x.1 1) →
        (ψ (g, ε)).1 x = φ.1 x := fun g x hc ↦ by
      rw [show x = c (x.1 1) from Subtype.ext (funext hc)]; apply Subtype.ext; funext t
      rw [hψ_val, rc_pos (fun _ ↦ rfl), hφ_const (x.1 1) t, hzε]
      rcases x.1 1 with _ | _ <;> rcases b₀ with _ | _ <;> simp [c, hb₀, hb₁]
    by_cases hnt : Nontrivial G
    · have hex_ind (x : finiteRyanSubshift G) (hnc : ¬ ∀ t, x.1 t = x.1 1) : ∃ a, x = ind a := by
        rcases x.2 with h0 | h1 | hsing
        · exact (hnc fun t ↦ (h0 t).trans (h0 1).symm).elim
        · exact (hnc fun t ↦ (h1 t).trans (h1 1).symm).elim
        · obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hsing
          refine ⟨a, Subtype.ext (funext fun t ↦ Bool.eq_iff_iff.mpr ?_)⟩
          simpa [ind] using Set.ext_iff.mp ha t
      obtain ⟨a, ha⟩ := hex_ind (φ.1 (ind 1)) fun hc ↦ hind_nc 1 <|
        (hfix_iff _).mp fun h ↦ φ.1.injective (by
          rw [φ.map_restrictLeftShift, (hfix_iff _).mpr hc h])
      refine ⟨(a⁻¹, ε), AutSubshift.ext fun x ↦ ?_⟩
      by_cases hxc : ∀ t, x.1 t = x.1 1; · exact hε_c a⁻¹ x hxc
      obtain ⟨t, rfl⟩ := hex_ind x hxc
      have hsh_ind : restrictLeftShift _ t (ind 1) = ind t := Subtype.ext (funext fun s ↦ by
        simp [coe_restrictLeftShift, leftShift_apply, ind, inv_mul_eq_one, eq_comm])
      apply Subtype.ext; rw [hψ_val, rc_neg (hind_nc t), ← hsh_ind, φ.map_restrictLeftShift, ha]
      funext s; simp only [coe_restrictLeftShift, rightShift_apply, leftShift_apply, ind,
        ← mul_assoc, mul_inv_eq_one]
    · have _ : Subsingleton G := not_nontrivial_iff_subsingleton.mp hnt
      exact ⟨(1, ε), AutSubshift.ext fun x ↦
        hε_c 1 x fun t ↦ congrArg x.1 (Subsingleton.elim t 1)⟩
/-- `AutSubshift (finiteRyanSubshift G)` is isomorphic to `G × Multiplicative (ZMod 2)`. -/
theorem aut_finiteRyanSubshift_mulEquiv (G : Type*) [Group G] [Finite G] :
    Nonempty (AutSubshift (finiteRyanSubshift G) ≃* G × Multiplicative (ZMod 2)) :=
  ⟨finiteRyanAutMulEquiv G⟩
/-- `Z(AutSubshift (finiteRyanSubshift G))` is isomorphic to `Z(G) × Multiplicative (ZMod 2)`. -/
theorem center_aut_finiteRyanSubshift_mulEquiv (G : Type*) [Group G] [Finite G] :
    Nonempty (Subgroup.center (AutSubshift (finiteRyanSubshift G)) ≃*
      Subgroup.center G × Multiplicative (ZMod 2)) := by
  let e := finiteRyanAutMulEquiv G
  refine ⟨{
    toFun := fun z ↦ (⟨(e z.1).1, Subgroup.mem_center_iff.mpr fun g ↦ by
      have h := e.injective.eq_iff.mpr (Subgroup.mem_center_iff.mp z.2 (e.symm (g, 1)))
      rw [map_mul, map_mul, e.apply_symm_apply] at h; exact (Prod.ext_iff.mp h).1⟩, (e z.1).2)
    invFun := fun q ↦ ⟨e.symm (q.1.1, q.2), Subgroup.mem_center_iff.mpr fun φ ↦ e.injective (by
      rw [map_mul, map_mul, e.apply_symm_apply]
      exact Prod.ext (Subgroup.mem_center_iff.mp q.1.2 (e φ).1) (mul_comm (e φ).2 q.2))⟩
    left_inv := fun _ ↦ Subtype.ext (by simp), right_inv := fun _ ↦ by ext <;> simp
    map_mul' := fun _ _ ↦ by ext <;> simp [map_mul] }⟩
end FiniteRyanExample

/-! ### 4. Bounded-step disjoint translate property `(♡)` -/

section PropertyHeart
/-- A group `G` satisfies **property `(♡)` with constant `M`** if `1 ≤ M` and every `F : Finset G`
admits `S : Finset G` (`|S| ≤ M`) and `g : ℤ → G` with disjoint `g i • F` and steps in `S`. -/
@[nolint defsWithUnderscore]
def HasPropertyHeartWith (G : Type*) [Group G] (M : ℕ) : Prop :=
  1 ≤ M ∧ ∀ F : Finset G, ∃ (S : Finset G) (g : ℤ → G),
    S.card ≤ M ∧ Pairwise (fun i j : ℤ ↦ ∀ a ∈ F, ∀ b ∈ F, g i * a ≠ g j * b) ∧
    ∀ i : ℤ, (g i)⁻¹ * g (i + 1) ∈ S
@[simp] theorem hasPropertyHeartWith_iff {G : Type*} [Group G] {M : ℕ} :
    HasPropertyHeartWith G M ↔ 1 ≤ M ∧ ∀ F : Finset G, ∃ (S : Finset G) (g : ℤ → G),
      S.card ≤ M ∧ Pairwise (fun i j : ℤ ↦ ∀ a ∈ F, ∀ b ∈ F, g i * a ≠ g j * b) ∧
      ∀ i : ℤ, (g i)⁻¹ * g (i + 1) ∈ S := Iff.rfl
/-- Characterization of `HasPropertyHeartWith` via `Disjoint (g i • F) (g j • F)`. -/
theorem hasPropertyHeartWith_iff_disjoint_smul {G : Type*} [Group G] [DecidableEq G] {M : ℕ} :
    HasPropertyHeartWith G M ↔ 1 ≤ M ∧ ∀ F : Finset G, ∃ (S : Finset G) (g : ℤ → G),
      S.card ≤ M ∧ Pairwise (fun i j : ℤ ↦ Disjoint (g i • F) (g j • F)) ∧
      ∀ i : ℤ, (g i)⁻¹ * g (i + 1) ∈ S := by
  have hdisj : ∀ (F : Finset G) (x y : G),
      (∀ a ∈ F, ∀ b ∈ F, x * a ≠ y * b) ↔ Disjoint (x • F) (y • F) := fun F x y ↦ by
    rw [Finset.disjoint_left]; refine ⟨fun h t htx hty ↦ ?_, fun h a ha b hb heq ↦ ?_⟩
    · rcases Finset.mem_smul_finset.mp htx with ⟨a, ha, rfl⟩
      rcases Finset.mem_smul_finset.mp hty with ⟨b, hb, heq⟩; exact h a ha b hb heq.symm
    · have hma : x * a ∈ x • F := by simpa using Finset.smul_mem_smul_finset (a := x) ha
      have hmb : y * b ∈ y • F := by simpa using Finset.smul_mem_smul_finset (a := y) hb
      exact h hma (heq.symm ▸ hmb)
  simp only [HasPropertyHeartWith, Pairwise, hdisj]
/-- A group `G` satisfies **property `(♡)`** if `HasPropertyHeartWith G M` holds for some `M`. -/
@[nolint defsWithUnderscore]
def HasPropertyHeart (G : Type*) [Group G] : Prop := ∃ M : ℕ, HasPropertyHeartWith G M
@[simp] theorem hasPropertyHeart_iff {G : Type*} [Group G] :
    HasPropertyHeart G ↔ ∃ M : ℕ, HasPropertyHeartWith G M := Iff.rfl
/-- `HasPropertyHeartWith G 1` holds if and only if `G` has an element of infinite order. -/
theorem hasPropertyHeartWith_one_iff_exists_not_isOfFinOrder {G : Type*} [Group G] :
    HasPropertyHeartWith G 1 ↔ ∃ g : G, ¬ IsOfFinOrder g := by
  constructor
  · rintro ⟨_, hF⟩; obtain ⟨S, g, hScard, hdisj, hstep⟩ := hF {1}; let s : G := (g 0)⁻¹ * g 1
    have hrec : ∀ i : ℤ, g (i + 1) = g i * s := fun i ↦ by
      rw [← show (g i)⁻¹ * g (i + 1) = s from Finset.card_le_one.mp hScard _ (hstep i) _ (hstep 0)]
      group
    have hpow : ∀ n : ℕ, g (n : ℤ) = g 0 * s ^ n := fun n ↦ by
      induction n with | zero => simp | succ n ih => push_cast; rw [hrec, ih, pow_succ, mul_assoc]
    refine ⟨s, fun hfin ↦ ?_⟩; obtain ⟨n, hn_pos, hsn⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hgn := hdisj (by omega : (0 : ℤ) ≠ (n : ℤ)) 1 (Finset.mem_singleton_self 1) 1
      (Finset.mem_singleton_self 1)
    rw [mul_one, mul_one, hpow n, hsn, mul_one] at hgn; exact hgn rfl
  · rintro ⟨s, hs⟩
    classical
    have hinj : Injective (fun k : ℤ ↦ s ^ k) := fun k₁ k₂ heq ↦ by
      by_contra hne; exact hs (isOfFinOrder_iff_zpow_eq_one.mpr
        ⟨k₁ - k₂, sub_ne_zero.mpr hne, by dsimp at heq; rw [zpow_sub, heq, mul_inv_cancel]⟩)
    refine ⟨le_rfl, fun F ↦ ?_⟩; let D : Finset G := F * F⁻¹
    let bound : G → ℕ := fun d ↦ if h : ∃ k : ℤ, s ^ k = d then h.choose.natAbs else 0
    let N : ℕ := D.sup bound + 1
    refine ⟨{s ^ N}, fun i ↦ s ^ ((N : ℤ) * i), by simp, fun i j hij a ha b hb heq ↦ ?_, fun i ↦ ?_⟩
    · dsimp only at heq; let m : ℤ := (N : ℤ) * (i - j)
      have hsm : s ^ m = b * a⁻¹ := by
        rw [← (by dsimp [m]; ring : -((N : ℤ) * j) + (N : ℤ) * i = m), zpow_add, zpow_neg,
          eq_mul_inv_of_mul_eq heq]; group
      have hdD : b * a⁻¹ ∈ D := Finset.mul_mem_mul hb (Finset.mem_inv.mpr (by simpa using ha))
      have hex : ∃ k : ℤ, s ^ k = b * a⁻¹ := ⟨m, hsm⟩
      have hbd : m.natAbs ≤ D.sup bound := (show bound (b * a⁻¹) = m.natAbs by
        simp [bound, hex, hinj (hex.choose_spec.trans hsm.symm)]) ▸ Finset.le_sup hdD
      have hmul : m.natAbs = N * (i - j).natAbs := by simp [m, Int.natAbs_mul]
      have hge := Nat.le_mul_of_pos_right N (Int.natAbs_pos.mpr (sub_ne_zero.mpr hij)); omega
    · rw [Finset.mem_singleton, ← zpow_neg, ← zpow_add,
        (by ring : -((N : ℤ) * i) + (N : ℤ) * (i + 1) = (N : ℤ)), zpow_natCast]
end PropertyHeart

end Papers.arxiv_2501_14463
