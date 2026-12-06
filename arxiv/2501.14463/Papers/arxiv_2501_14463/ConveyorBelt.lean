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
public import TauCeti.GroupTheory.LocallyFinite

import PaperLib.GroupTheory.Growth.LinearGrowth
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Full-Shift Automorphism Embeddings and the Conveyor-Belt Toy Proposition

This module formalizes the opening results of Section 6 (lines 1440–1693)
of Barbieri, Carrasco-Vargas, and Rivera-Burgos (`arXiv:2501.14463v1`) under standard Lean axioms:
Observation 6.1 (`embedFullShiftAutOfGroupInj`, `embedFullShiftAutOfGroupInj_injective`,
`obs_trivial_embedding_when_group_and_alphabet_is_same`) and Proposition 6.2 (Figure 4:
`conveyorDecode`,
`ptrBack`, `ptrFwd`, `trkTop`, `trkBot`, `conveyorTrack`, `IsFwdConsistent`, `IsBwdConsistent`,
`conveyorEquiv`, `conveyorTape`, `conveyorPsi`, `conveyorTape_conveyorPsi`, `conveyorPsi_injective`,
`not_isLocallyFinite_of_infinite_closure`, `prop_embed_Z_easy`, `fullShiftAutMulEquiv`, and
`prop_embed_Z_easy_fullShiftAut`). Source discrepancies: none in lines 1440–1693.
-/

public section

namespace Papers.arxiv_2501_14463

open Function Set SymbolicDynamics.FullShift
open scoped Pointwise

private theorem perm_zpow_succ {α : Type*} (e : Equiv.Perm α) (n : ℕ) (p : α) :
    (e ^ ((n : ℤ) + 1)) p = e ((e ^ (n : ℤ)) p) := by
  rw [show e ^ ((n : ℤ) + 1) = e * e ^ (n : ℤ) by rw [add_comm, zpow_add, zpow_one],
    Equiv.Perm.mul_apply]

private theorem perm_zpow_pred {α : Type*} (e : Equiv.Perm α) (n : ℕ) (p : α) :
    (e ^ (-(n : ℤ) - 1)) p = e.symm ((e ^ (-(n : ℤ))) p) := by
  rw [show e ^ (-(n : ℤ) - 1) = e⁻¹ * e ^ (-(n : ℤ)) by
    rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by omega, zpow_add, zpow_neg_one],
    Equiv.Perm.mul_apply, Equiv.Perm.inv_def]

/-! ### 1. Full-shift automorphism embedding from a group monomorphism -/

section GroupEmbedding

variable {A H G : Type*} [TopologicalSpace A] [Group H] [Group G]

private def cosetAutRaw (ι : H →* G) (φ : AutSubshift (⊤ : MulSubshift A H)) (x : G → A) : G → A :=
  fun g ↦ ((φ.1 ⟨fun h : H ↦ x (g * ι h), MulSubshift.mem_top _⟩) : H → A) 1
private theorem cosetAutRaw_mul_map (ι : H →* G) (φ : AutSubshift (⊤ : MulSubshift A H))
    (x : G → A) (g : G) (h : H) : cosetAutRaw ι φ x (g * ι h) =
      ((φ.1 ⟨fun t : H ↦ x (g * ι t), MulSubshift.mem_top _⟩) : H → A) h := by
  have hshift : (⟨fun t : H ↦ x ((g * ι h) * ι t), MulSubshift.mem_top _⟩ : (⊤ : MulSubshift A H)) =
      restrictLeftShift ⊤ h⁻¹ ⟨fun t : H ↦ x (g * ι t), MulSubshift.mem_top _⟩ := by
    apply Subtype.ext; funext t; rw [coe_restrictLeftShift, leftShift_apply, inv_inv]
    dsimp only; rw [ι.map_mul, ← mul_assoc]
  dsimp only [cosetAutRaw]
  rw [hshift, φ.map_restrictLeftShift, coe_restrictLeftShift, leftShift_apply, inv_inv, mul_one]
private theorem continuous_cosetAutRaw (ι : H →* G) (φ : AutSubshift (⊤ : MulSubshift A H)) :
    Continuous (cosetAutRaw ι φ) :=
  continuous_pi fun g ↦ (continuous_apply (1 : H)).comp (continuous_subtype_val.comp
    (φ.1.continuous.comp ((continuous_pi fun h ↦ continuous_apply (g * ι h)).subtype_mk _)))
private theorem cosetAutRaw_one (ι : H →* G) (x : G → A) : cosetAutRaw ι 1 x = x := by
  funext g; simp [cosetAutRaw]
private theorem cosetAutRaw_mul (ι : H →* G) (φ₁ φ₂ : AutSubshift (⊤ : MulSubshift A H))
    (x : G → A) : cosetAutRaw ι (φ₁ * φ₂) x = cosetAutRaw ι φ₁ (cosetAutRaw ι φ₂ x) := by
  funext g; have hfun : (⟨fun h : H ↦ cosetAutRaw ι φ₂ x (g * ι h), MulSubshift.mem_top _⟩ :
      (⊤ : MulSubshift A H)) = φ₂.1 ⟨fun t : H ↦ x (g * ι t), MulSubshift.mem_top _⟩ :=
    Subtype.ext (funext fun h ↦ cosetAutRaw_mul_map ι φ₂ x g h)
  change (((φ₁ * φ₂).1 ⟨fun t : H ↦ x (g * ι t), MulSubshift.mem_top _⟩) : H → A) 1 =
    ((φ₁.1 ⟨fun h : H ↦ cosetAutRaw ι φ₂ x (g * ι h), MulSubshift.mem_top _⟩) : H → A) 1
  rw [hfun, AutSubshift.mul_apply]

/-- Group homomorphism `Aut(A^H) →* Aut(A^G)` induced by `ι : H →* G` along left cosets. -/
@[nolint defsWithUnderscore]
def embedFullShiftAutOfGroupInj (ι : H →* G) :
    AutSubshift (⊤ : MulSubshift A H) →* AutSubshift (⊤ : MulSubshift A G) where
  toFun φ := AutSubshift.mkOfHomeomorph
    { toFun := fun x ↦ ⟨cosetAutRaw ι φ x.1, MulSubshift.mem_top _⟩
      invFun := fun x ↦ ⟨cosetAutRaw ι φ⁻¹ x.1, MulSubshift.mem_top _⟩
      left_inv := fun _ ↦ Subtype.ext (by
        dsimp; rw [← cosetAutRaw_mul, inv_mul_cancel, cosetAutRaw_one])
      right_inv := fun _ ↦ Subtype.ext (by
        dsimp; rw [← cosetAutRaw_mul, mul_inv_cancel, cosetAutRaw_one])
      continuous_toFun := ((continuous_cosetAutRaw ι φ).comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((continuous_cosetAutRaw ι φ⁻¹).comp continuous_subtype_val).subtype_mk _ }
    (fun s x ↦ Subtype.ext (by
      change cosetAutRaw ι φ ((restrictLeftShift ⊤ s x : (⊤ : MulSubshift A G)) : G → A) =
        ((restrictLeftShift ⊤ s ⟨cosetAutRaw ι φ x.1, MulSubshift.mem_top _⟩ :
          (⊤ : MulSubshift A G)) : G → A)
      rw [coe_restrictLeftShift, coe_restrictLeftShift]; funext g; simp [cosetAutRaw, mul_assoc]))
  map_one' := AutSubshift.ext fun x ↦ by
    rw [AutSubshift.coe_mkOfHomeomorph]; exact Subtype.ext (cosetAutRaw_one ι x.1)
  map_mul' φ₁ φ₂ := AutSubshift.ext fun x ↦ by
    simp only [AutSubshift.mul_apply, AutSubshift.coe_mkOfHomeomorph]
    exact Subtype.ext (cosetAutRaw_mul ι φ₁ φ₂ x.1)

/-- Pointwise evaluation of `embedFullShiftAutOfGroupInj ι φ`. -/
@[simp] theorem coe_embedFullShiftAutOfGroupInj_apply (ι : H →* G)
    (φ : AutSubshift (⊤ : MulSubshift A H)) (x : (⊤ : MulSubshift A G)) (g : G) :
    (((embedFullShiftAutOfGroupInj ι φ).1 x : (⊤ : MulSubshift A G)) : G → A) g =
      ((φ.1 ⟨fun h : H ↦ x.1 (g * ι h), MulSubshift.mem_top _⟩ : (⊤ : MulSubshift A H)) :
        H → A) 1 := by
  dsimp only [embedFullShiftAutOfGroupInj, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [AutSubshift.coe_mkOfHomeomorph]; rfl

/-- Whenever `ι : H →* G` is injective, `embedFullShiftAutOfGroupInj ι` is injective. -/
theorem embedFullShiftAutOfGroupInj_injective (ι : H →* G) (hinj : Function.Injective ι) :
    Function.Injective (embedFullShiftAutOfGroupInj (A := A) ι) := by
  classical
  intro φ₁ φ₂ heq; refine AutSubshift.ext fun y ↦ Subtype.ext (funext fun h ↦ ?_)
  let x : G → A := fun g ↦ if hg : ∃ t : H, ι t = g then y.1 hg.choose else y.1 1
  have hx : (⟨fun t : H ↦ x (1 * ι t), MulSubshift.mem_top _⟩ : (⊤ : MulSubshift A H)) = y := by
    apply Subtype.ext; funext t; have hex : ∃ s : H, ι s = ι t := ⟨t, rfl⟩
    simp only [one_mul, x, hex, ↓reduceDIte]; exact congrArg y.1 (hinj hex.choose_spec)
  have heval : (((embedFullShiftAutOfGroupInj ι φ₁).1 ⟨x, MulSubshift.mem_top x⟩ :
      (⊤ : MulSubshift A G)) : G → A) (1 * ι h) = (((embedFullShiftAutOfGroupInj ι φ₂).1
      ⟨x, MulSubshift.mem_top x⟩ : (⊤ : MulSubshift A G)) : G → A) (1 * ι h) := by rw [heq]
  rw [coe_embedFullShiftAutOfGroupInj_apply, coe_embedFullShiftAutOfGroupInj_apply] at heval
  change cosetAutRaw ι φ₁ x (1 * ι h) = cosetAutRaw ι φ₂ x (1 * ι h) at heval
  rwa [cosetAutRaw_mul_map, cosetAutRaw_mul_map, hx] at heval

/-- If `H` embeds into `G`, then `Aut(A^H)` embeds into `Aut(A^G)` for every alphabet `A`. -/
theorem obs_trivial_embedding_when_group_and_alphabet_is_same
    (hGH : ∃ ι : H →* G, Function.Injective ι) :
    ∃ ψ : AutSubshift (⊤ : MulSubshift A H) →* AutSubshift (⊤ : MulSubshift A G),
      Function.Injective ψ :=
  let ⟨ι, hinj⟩ := hGH
  ⟨embedFullShiftAutOfGroupInj ι, embedFullShiftAutOfGroupInj_injective ι hinj⟩

end GroupEmbedding

/-! ### 2. Pointer-track decoding, consistency, and the conveyor-belt bijection -/

section ConveyorDecode

variable {G A B : Type*} {S : Finset G} (emb : (↥S × ↥S × A × A) ↪ B)

/-- Inverse decoding `Φ : B₀ → S × S × A × A` associated to `emb : (↥S × ↥S × A × A) ↪ B`. -/
@[nolint defsWithUnderscore]
noncomputable def conveyorDecode (c : B) (hc : c ∈ Set.range emb) : ↥S × ↥S × A × A := hc.choose
@[simp] theorem emb_conveyorDecode (c : B) (hc : c ∈ Set.range emb) :
    emb (conveyorDecode emb c hc) = c := hc.choose_spec
@[simp] theorem conveyorDecode_emb (tup : ↥S × ↥S × A × A) {hc : emb tup ∈ Set.range emb} :
    conveyorDecode emb (emb tup) hc = tup := emb.injective (emb_conveyorDecode emb (emb tup) hc)
/-- Backward pointer `𝔟(c) ∈ S` of `c ∈ Set.range emb`. -/
@[nolint defsWithUnderscore]
noncomputable def ptrBack (c : B) (hc : c ∈ Set.range emb) : ↥S := (conveyorDecode emb c hc).1
/-- Forward pointer `𝔣(c) ∈ S` of `c ∈ Set.range emb`. -/
@[nolint defsWithUnderscore]
noncomputable def ptrFwd (c : B) (hc : c ∈ Set.range emb) : ↥S := (conveyorDecode emb c hc).2.1
/-- Top-track symbol `⊤(c) ∈ A` of `c ∈ Set.range emb`. -/
@[nolint defsWithUnderscore]
noncomputable def trkTop (c : B) (hc : c ∈ Set.range emb) : A := (conveyorDecode emb c hc).2.2.1
/-- Bottom-track symbol `⊥(c) ∈ A` of `c ∈ Set.range emb`. -/
@[nolint defsWithUnderscore]
noncomputable def trkBot (c : B) (hc : c ∈ Set.range emb) : A := (conveyorDecode emb c hc).2.2.2
/-- Track symbol `⊤(c)` (`b = true`) or `⊥(c)` (`b = false`) of `c ∈ Set.range emb`. -/
@[nolint defsWithUnderscore]
noncomputable def conveyorTrack (c : B) (b : Bool) (hc : c ∈ Set.range emb) : A :=
  match b with | true => trkTop emb c hc | false => trkBot emb c hc
@[simp] theorem ptrBack_emb (sb sf : ↥S) (a₁ a₂ : A) {hc : emb (sb, sf, a₁, a₂) ∈ Set.range emb} :
    ptrBack emb (emb (sb, sf, a₁, a₂)) hc = sb := by simp [ptrBack]
@[simp] theorem ptrFwd_emb (sb sf : ↥S) (a₁ a₂ : A) {hc : emb (sb, sf, a₁, a₂) ∈ Set.range emb} :
    ptrFwd emb (emb (sb, sf, a₁, a₂)) hc = sf := by simp [ptrFwd]
@[simp] theorem trkTop_emb (sb sf : ↥S) (a₁ a₂ : A) {hc : emb (sb, sf, a₁, a₂) ∈ Set.range emb} :
    trkTop emb (emb (sb, sf, a₁, a₂)) hc = a₁ := by simp [trkTop]
@[simp] theorem trkBot_emb (sb sf : ↥S) (a₁ a₂ : A) {hc : emb (sb, sf, a₁, a₂) ∈ Set.range emb} :
    trkBot emb (emb (sb, sf, a₁, a₂)) hc = a₂ := by simp [trkBot]
@[simp] theorem conveyorTrack_true (c : B) (hc : c ∈ Set.range emb) :
    conveyorTrack emb c true hc = trkTop emb c hc := (rfl)
@[simp] theorem conveyorTrack_false (c : B) (hc : c ∈ Set.range emb) :
    conveyorTrack emb c false hc = trkBot emb c hc := (rfl)
@[simp] theorem emb_ptr_trk (c : B) (hc : c ∈ Set.range emb) :
    emb (ptrBack emb c hc, ptrFwd emb c hc, trkTop emb c hc, trkBot emb c hc) = c :=
  emb_conveyorDecode emb c hc
private noncomputable def ptrDir (c : B) (b : Bool) (hc : c ∈ Set.range emb) : ↥S :=
  match b with | true => ptrFwd emb c hc | false => ptrBack emb c hc
private theorem ptrDir_congr {a c : B} (h : a = c) (b : Bool) {ha : a ∈ Set.range emb}
    {hc : c ∈ Set.range emb} : ptrDir emb a b ha = ptrDir emb c b hc := by subst h; rfl
private theorem ptrBack_congr {a c : B} (h : a = c) {ha : a ∈ Set.range emb}
    {hc : c ∈ Set.range emb} : ptrBack emb a ha = ptrBack emb c hc := by subst h; rfl
private theorem ptrFwd_congr {a c : B} (h : a = c) {ha : a ∈ Set.range emb}
    {hc : c ∈ Set.range emb} : ptrFwd emb a ha = ptrFwd emb c hc := by subst h; rfl
private theorem conveyorTrack_congr {a c : B} {t₁ t₂ : Bool} (hac : a = c) (ht : t₁ = t₂)
    {ha : a ∈ Set.range emb} {hc : c ∈ Set.range emb} :
    conveyorTrack emb a t₁ ha = conveyorTrack emb c t₂ hc := by subst hac; subst ht; rfl
private noncomputable def ptrOption (c : B) (b : Bool) : Option ↥S :=
  @dite _ (c ∈ Set.range emb) (Classical.propDecidable _)
    (fun hc ↦ some (ptrDir emb c b hc)) (fun _ ↦ none)
private theorem ptrOption_of_mem {c : B} (b : Bool) (hc : c ∈ Set.range emb) :
    ptrOption emb c b = some (ptrDir emb c b hc) := by dsimp only [ptrOption]; split_ifs; rfl
private theorem ptrOption_eq_some_iff {c : B} {b : Bool} {s : ↥S} : ptrOption emb c b = some s ↔
    ∃ hc : c ∈ Set.range emb, ptrDir emb c b hc = s := by
  dsimp only [ptrOption]; split_ifs with hc <;> simp [hc]

end ConveyorDecode

section ConveyorDynamics

variable {G A B : Type*} [Group G] {S : Finset G}

private def IsConsistentDir (emb : (↥S × ↥S × A × A) ↪ B) (b : Bool) (x : G → B) (g : G) : Prop :=
  ∃ (hg : x g ∈ Set.range emb) (hg' : x (g * (ptrDir emb (x g) b hg).1) ∈ Set.range emb),
    ((ptrDir emb (x g) b hg).1)⁻¹ = (ptrDir emb (x (g * (ptrDir emb (x g) b hg).1)) (!b) hg').1
/-- Forward pointer consistency of `x : G → B` at `g : G`: `x g, x (g * 𝔣(x g)) ∈ B₀` and
`𝔣(x g)⁻¹ = 𝔟(x (g * 𝔣(x g)))`. -/
@[nolint defsWithUnderscore]
def IsFwdConsistent (emb : (↥S × ↥S × A × A) ↪ B) (x : G → B) (g : G) : Prop :=
  ∃ (hg : x g ∈ Set.range emb) (hg' : x (g * (ptrFwd emb (x g) hg).1) ∈ Set.range emb),
    ((ptrFwd emb (x g) hg).1)⁻¹ = (ptrBack emb (x (g * (ptrFwd emb (x g) hg).1)) hg').1
theorem isFwdConsistent_def (emb : (↥S × ↥S × A × A) ↪ B) (x : G → B) (g : G) :
    IsFwdConsistent emb x g = ∃ (hg : x g ∈ Set.range emb)
      (hg' : x (g * (ptrFwd emb (x g) hg).1) ∈ Set.range emb),
        ((ptrFwd emb (x g) hg).1)⁻¹ = (ptrBack emb (x (g * (ptrFwd emb (x g) hg).1)) hg').1 := (rfl)
/-- Backward pointer consistency of `x : G → B` at `g : G`: `x g, x (g * 𝔟(x g)) ∈ B₀` and
`𝔟(x g)⁻¹ = 𝔣(x (g * 𝔟(x g)))`. -/
@[nolint defsWithUnderscore]
def IsBwdConsistent (emb : (↥S × ↥S × A × A) ↪ B) (x : G → B) (g : G) : Prop :=
  ∃ (hg : x g ∈ Set.range emb) (hg' : x (g * (ptrBack emb (x g) hg).1) ∈ Set.range emb),
    ((ptrBack emb (x g) hg).1)⁻¹ = (ptrFwd emb (x (g * (ptrBack emb (x g) hg).1)) hg').1
theorem isBwdConsistent_def (emb : (↥S × ↥S × A × A) ↪ B) (x : G → B) (g : G) :
    IsBwdConsistent emb x g = ∃ (hg : x g ∈ Set.range emb)
      (hg' : x (g * (ptrBack emb (x g) hg).1) ∈ Set.range emb),
        ((ptrBack emb (x g) hg).1)⁻¹ =
          (ptrFwd emb (x (g * (ptrBack emb (x g) hg).1)) hg').1 := (rfl)
private theorem IsConsistentDir.step {emb : (↥S × ↥S × A × A) ↪ B} {b : Bool} {x : G → B} {g : G}
    (hc : IsConsistentDir emb b x g) {hg : x g ∈ Set.range emb} :
    IsConsistentDir emb (!b) x (g * (ptrDir emb (x g) b hg).1) ∧
      ∀ hg' : x (g * (ptrDir emb (x g) b hg).1) ∈ Set.range emb, (g * (ptrDir emb (x g) b hg).1) *
        (ptrDir emb (x (g * (ptrDir emb (x g) b hg).1)) (!b) hg').1 = g := by
  rcases hc with ⟨_, hg', hinv⟩
  have hret : ∀ h' : x (g * (ptrDir emb (x g) b hg).1) ∈ Set.range emb,
      (g * (ptrDir emb (x g) b hg).1) *
        (ptrDir emb (x (g * (ptrDir emb (x g) b hg).1)) (!b) h').1 = g :=
    fun _ ↦ by rw [← hinv, mul_inv_cancel_right]
  refine ⟨⟨hg', (hret hg').symm ▸ hg, ?_⟩, hret⟩
  have hrev : ((ptrDir emb (x (g * (ptrDir emb (x g) b hg).1)) (!b) hg').1)⁻¹ =
      (ptrDir emb (x g) b hg).1 := by rw [← hinv, inv_inv]
  rw [hrev, Bool.not_not]
  exact congrArg Subtype.val (ptrDir_congr emb (congrArg x (hret hg').symm) b)
/-- Forward consistency at `g` gives backward consistency at `g * 𝔣(x g)` and reciprocal return. -/
theorem IsFwdConsistent.isBwdConsistent_step {emb : (↥S × ↥S × A × A) ↪ B} {x : G → B} {g : G}
    (hf : IsFwdConsistent emb x g) {hg : x g ∈ Set.range emb} :
    IsBwdConsistent emb x (g * (ptrFwd emb (x g) hg).1) ∧
      ∀ hg' : x (g * (ptrFwd emb (x g) hg).1) ∈ Set.range emb,
        (g * (ptrFwd emb (x g) hg).1) * (ptrBack emb (x (g * (ptrFwd emb (x g) hg).1)) hg').1 =
          g := IsConsistentDir.step (b := true) hf
/-- Backward consistency at `g` gives forward consistency at `g * 𝔟(x g)` and reciprocal return. -/
theorem IsBwdConsistent.isFwdConsistent_step {emb : (↥S × ↥S × A × A) ↪ B} {x : G → B} {g : G}
    (hb : IsBwdConsistent emb x g) {hg : x g ∈ Set.range emb} :
    IsFwdConsistent emb x (g * (ptrBack emb (x g) hg).1) ∧
      ∀ hg' : x (g * (ptrBack emb (x g) hg).1) ∈ Set.range emb,
        (g * (ptrBack emb (x g) hg).1) * (ptrFwd emb (x (g * (ptrBack emb (x g) hg).1)) hg').1 =
          g := IsConsistentDir.step (b := false) hb

variable (emb : (↥S × ↥S × A × A) ↪ B)

private theorem isConsistentDir_iff_ptrOption (b : Bool) (x : G → B) (g : G) :
    IsConsistentDir emb b x g ↔ ∃ s t : ↥S,
      ptrOption emb (x g) b = some s ∧ ptrOption emb (x (g * s.1)) (!b) = some t ∧ s.1⁻¹ = t.1 := by
  simp only [ptrOption_eq_some_iff]
  refine ⟨fun ⟨hg, hg', hinv⟩ ↦ ⟨_, _, ⟨hg, rfl⟩, ⟨hg', rfl⟩, hinv⟩, ?_⟩
  rintro ⟨s, t, ⟨hg, rfl⟩, ⟨hg', rfl⟩, hinv⟩; exact ⟨hg, hg', hinv⟩
private noncomputable def conveyorStep (x : G → B) (p : G × Bool) : G × Bool :=
  @dite _ (IsConsistentDir emb p.2 x p.1) (Classical.propDecidable _)
    (fun hc ↦ (p.1 * (ptrDir emb (x p.1) p.2 hc.1).1, p.2)) (fun _ ↦ (p.1, !p.2))
private noncomputable def conveyorInvStep (x : G → B) (p : G × Bool) : G × Bool :=
  ((conveyorStep emb x (p.1, !p.2)).1, !(conveyorStep emb x (p.1, !p.2)).2)
private theorem conveyorInvStep_conveyorStep (x : G → B) (p : G × Bool) :
    conveyorInvStep emb x (conveyorStep emb x p) = p := by
  rcases p with ⟨g, b⟩
  have h1 : conveyorStep emb x (g, b) = @dite _ (IsConsistentDir emb b x g)
      (Classical.propDecidable _) (fun hc ↦ (g * (ptrDir emb (x g) b hc.1).1, b))
      (fun _ ↦ (g, !b)) := rfl
  rw [h1]; split_ifs with hc
  · obtain ⟨hc', hret⟩ := hc.step (hg := hc.1)
    dsimp only [conveyorInvStep, conveyorStep]; split_ifs; exact Prod.ext (hret _) (Bool.not_not b)
  · dsimp only [conveyorInvStep, conveyorStep]; rw [Bool.not_not]; split_ifs
    exact Prod.ext rfl (Bool.not_not b)

/-- Conveyor-belt permutation `f_x ∈ Sym(G × {⊤, ⊥})` (`true = ⊤`, `false = ⊥`). -/
@[nolint defsWithUnderscore]
noncomputable def conveyorEquiv (x : G → B) : Equiv.Perm (G × Bool) where
  toFun := conveyorStep emb x
  invFun := conveyorInvStep emb x
  left_inv := conveyorInvStep_conveyorStep emb x
  right_inv p := by
    have h := congrArg (fun u : G × Bool ↦ (u.1, !u.2))
      (conveyorInvStep_conveyorStep emb x (p.1, !p.2))
    dsimp only [conveyorInvStep] at h ⊢; simpa only [Bool.not_not, Prod.mk.eta] using h
@[simp] theorem conveyorEquiv_true_of_isFwdConsistent (x : G → B) {g : G}
    (hf : IsFwdConsistent emb x g) {hg : x g ∈ Set.range emb} :
    conveyorEquiv emb x (g, true) = (g * (ptrFwd emb (x g) hg).1, true) := by
  have hc : IsConsistentDir emb true x g := hf
  change conveyorStep emb x (g, true) = _; dsimp only [conveyorStep]; split_ifs; rfl
@[simp] theorem conveyorEquiv_true_of_not_isFwdConsistent (x : G → B) {g : G}
    (hf : ¬ IsFwdConsistent emb x g) : conveyorEquiv emb x (g, true) = (g, false) := by
  have hc : ¬ IsConsistentDir emb true x g := hf
  change conveyorStep emb x (g, true) = _; dsimp only [conveyorStep]; split_ifs; rfl
@[simp] theorem conveyorEquiv_false_of_isBwdConsistent (x : G → B) {g : G}
    (hb : IsBwdConsistent emb x g) {hg : x g ∈ Set.range emb} :
    conveyorEquiv emb x (g, false) = (g * (ptrBack emb (x g) hg).1, false) := by
  have hc : IsConsistentDir emb false x g := hb
  change conveyorStep emb x (g, false) = _; dsimp only [conveyorStep]; split_ifs; rfl
@[simp] theorem conveyorEquiv_false_of_not_isBwdConsistent (x : G → B) {g : G}
    (hb : ¬ IsBwdConsistent emb x g) : conveyorEquiv emb x (g, false) = (g, true) := by
  have hc : ¬ IsConsistentDir emb false x g := hb
  change conveyorStep emb x (g, false) = _; dsimp only [conveyorStep]; split_ifs; rfl
private theorem conveyorEquiv_symm_eq (x : G → B) (p : G × Bool) : (conveyorEquiv emb x).symm p =
    ((conveyorEquiv emb x (p.1, !p.2)).1, !(conveyorEquiv emb x (p.1, !p.2)).2) := rfl
private theorem mem_range_of_conveyorEquiv_apply {x : G → B} {p : G × Bool}
    (hp : x p.1 ∈ Set.range emb) : x (conveyorEquiv emb x p).1 ∈ Set.range emb := by
  change x (conveyorStep emb x p).1 ∈ Set.range emb; dsimp only [conveyorStep]
  split_ifs with hc
  · exact hc.2.1
  · exact hp
/-- Iterating `conveyorEquiv emb x` by `k : ℤ` preserves membership in `B₀ = Set.range emb`. -/
theorem mem_range_of_conveyorEquiv_zpow {x : G → B} {g : G} (hx : x g ∈ Set.range emb) (t : Bool)
    (k : ℤ) : x ((conveyorEquiv emb x ^ k) (g, t)).1 ∈ Set.range emb := by
  induction k using Int.induction_on with
  | zero => simpa using hx
  | succ n ih => rw [perm_zpow_succ]; exact mem_range_of_conveyorEquiv_apply emb ih
  | pred n ih =>
    rw [perm_zpow_pred, conveyorEquiv_symm_eq]; exact mem_range_of_conveyorEquiv_apply emb ih

/-- Tape configuration `c[x, g, t] : Multiplicative ℤ → A` read along `conveyorEquiv emb x`. -/
@[nolint defsWithUnderscore]
noncomputable def conveyorTape (x : G → B) (g : G) (t : Bool) (hx : x g ∈ Set.range emb) :
    Multiplicative ℤ → A := fun k ↦
  let p := (conveyorEquiv emb x ^ Multiplicative.toAdd k) (g, t)
  conveyorTrack emb (x p.1) p.2 (mem_range_of_conveyorEquiv_zpow emb hx t (Multiplicative.toAdd k))
theorem conveyorTape_def (x : G → B) (g : G) (t : Bool) (hx : x g ∈ Set.range emb)
    (k : Multiplicative ℤ) : conveyorTape emb x g t hx k =
      conveyorTrack emb (x ((conveyorEquiv emb x ^ Multiplicative.toAdd k) (g, t)).1)
        ((conveyorEquiv emb x ^ Multiplicative.toAdd k) (g, t)).2
        (mem_range_of_conveyorEquiv_zpow emb hx t (Multiplicative.toAdd k)) := (rfl)
private theorem conveyorTape_congr_cfg {y₁ y₂ : G → B} (h : y₁ = y₂) (g : G) (t : Bool)
    {h₁ : y₁ g ∈ Set.range emb} {h₂ : y₂ g ∈ Set.range emb} :
    conveyorTape emb y₁ g t h₁ = conveyorTape emb y₂ g t h₂ := by subst h; rfl
private theorem conveyorEquiv_leftShift_apply (x : G → B) (h : G) (p : G × Bool) :
    conveyorEquiv emb (leftShift h x) (h * p.1, p.2) =
      (h * (conveyorEquiv emb x p).1, (conveyorEquiv emb x p).2) := by
  rcases p with ⟨g, b⟩
  have hcd : IsConsistentDir emb b (leftShift h x) (h * g) ↔ IsConsistentDir emb b x g := by
    simp only [IsConsistentDir, leftShift_apply, mul_assoc, inv_mul_cancel_left]
  change conveyorStep emb (leftShift h x) (h * g, b) = (h * (conveyorStep emb x (g, b)).1,
    (conveyorStep emb x (g, b)).2)
  dsimp only [conveyorStep]; by_cases hc : IsConsistentDir emb b x g
  · have hc' := hcd.mpr hc; split_ifs; exact Prod.ext (by
      rw [ptrDir_congr emb (by simp [inv_mul_cancel_left] : leftShift h x (h * g) = x g) b,
        mul_assoc]) rfl
  · have hc' := mt hcd.mp hc; split_ifs; rfl
/-- Left-shift equivariance of the tape readout: `c[h x, g, t] = c[x, h⁻¹ * g, t]`. -/
theorem conveyorTape_leftShift (x : G → B) (h g : G) (t : Bool) (hx : x (h⁻¹ * g) ∈ Set.range emb) :
    conveyorTape emb (leftShift h x) g t (by rwa [leftShift_apply]) =
      conveyorTape emb x (h⁻¹ * g) t hx := by
  have hzpow : ∀ (p : G × Bool) (k : ℤ), (conveyorEquiv emb (leftShift h x) ^ k) (h * p.1, p.2) =
      (h * ((conveyorEquiv emb x ^ k) p).1, ((conveyorEquiv emb x ^ k) p).2) := fun p k ↦ by
    induction k using Int.induction_on with
    | zero => rfl
    | succ n ih => rw [perm_zpow_succ, perm_zpow_succ, ih, conveyorEquiv_leftShift_apply]
    | pred n ih =>
      let q := (conveyorEquiv emb x ^ (-(n : ℤ))) p
      rw [perm_zpow_pred, perm_zpow_pred, ih, conveyorEquiv_symm_eq, conveyorEquiv_symm_eq,
        conveyorEquiv_leftShift_apply emb x h (q.1, !q.2)]
  funext k; have hz := hzpow (h⁻¹ * g, t) (Multiplicative.toAdd k); rw [mul_inv_cancel_left] at hz
  refine conveyorTrack_congr emb ?_ (congrArg Prod.snd hz)
  rw [congrArg Prod.fst hz, leftShift_apply, inv_mul_cancel_left]
/-- Advancing along `(conveyorEquiv emb x ^ toAdd m) (g, t)` shifts `conveyorTape` by `m⁻¹`. -/
theorem conveyorTape_zpow (x : G → B) (g : G) (t : Bool) (hx : x g ∈ Set.range emb)
    (m : Multiplicative ℤ) :
    conveyorTape emb x ((conveyorEquiv emb x ^ Multiplicative.toAdd m) (g, t)).1
        ((conveyorEquiv emb x ^ Multiplicative.toAdd m) (g, t)).2
        (mem_range_of_conveyorEquiv_zpow emb hx t (Multiplicative.toAdd m)) =
      leftShift m⁻¹ (conveyorTape emb x g t hx) := by
  funext k; rw [leftShift_apply, inv_inv, conveyorTape_def, conveyorTape_def]
  have hz : (conveyorEquiv emb x ^ Multiplicative.toAdd k)
      ((conveyorEquiv emb x ^ Multiplicative.toAdd m) (g, t)) =
      (conveyorEquiv emb x ^ Multiplicative.toAdd (m * k)) (g, t) := by
    rw [toAdd_mul, add_comm (Multiplicative.toAdd m), zpow_add, Equiv.Perm.mul_apply]
  exact conveyorTrack_congr emb (congrArg (fun p ↦ x p.1) hz) (congrArg Prod.snd hz)
private theorem conveyorEquiv_eq_of_ptrOption {y x : G → B} (p : G × Bool)
    (h₀ : ptrOption emb (y p.1) p.2 = ptrOption emb (x p.1) p.2)
    (hS : ∀ s : ↥S, ptrOption emb (y (p.1 * s.1)) (!p.2) = ptrOption emb (x (p.1 * s.1)) (!p.2)) :
    conveyorEquiv emb y p = conveyorEquiv emb x p := by
  rcases p with ⟨g, b⟩
  have hcd : IsConsistentDir emb b y g ↔ IsConsistentDir emb b x g := by
    rw [isConsistentDir_iff_ptrOption, isConsistentDir_iff_ptrOption, h₀]
    exact exists_congr fun s ↦ by rw [hS s]
  change conveyorStep emb y (g, b) = conveyorStep emb x (g, b); dsimp only [conveyorStep]
  by_cases hc : IsConsistentDir emb b x g
  · have hcy := hcd.mpr hc; split_ifs
    rw [Option.some.inj ((ptrOption_of_mem emb b hcy.1).symm.trans
      (h₀.trans (ptrOption_of_mem emb b hc.1)))]
  · have hcy := mt hcd.mp hc; split_ifs; rfl
private theorem exists_finset_conveyorEquiv_zpow_eq (x₀ : G → B) (p : G × Bool) (k : ℤ) :
    ∃ W : Finset G, ∀ x : G → B, (∀ w ∈ W, x w = x₀ w) →
      (conveyorEquiv emb x ^ k) p = (conveyorEquiv emb x₀ ^ k) p := by
  classical
  have hstep : ∀ q : G × Bool, ∃ W : Finset G, ∀ x : G → B, (∀ w ∈ W, x w = x₀ w) →
      conveyorEquiv emb x q = conveyorEquiv emb x₀ q := fun q ↦
    ⟨insert q.1 (S.image (q.1 * ·)), fun x hx ↦ conveyorEquiv_eq_of_ptrOption emb q
      (congrArg (ptrOption emb · q.2) (hx q.1 (Finset.mem_insert_self _ _))) fun s ↦
      congrArg (ptrOption emb · (!q.2)) (hx (q.1 * s.1) (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ s.2)))⟩
  induction k using Int.induction_on with
  | zero => exact ⟨∅, fun _ _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨W₁, hW₁⟩ := ih; obtain ⟨W₂, hW₂⟩ := hstep ((conveyorEquiv emb x₀ ^ (n : ℤ)) p)
    refine ⟨W₁ ∪ W₂, fun x hx ↦ ?_⟩
    rw [perm_zpow_succ, perm_zpow_succ, hW₁ x fun w hw ↦ hx w (Finset.mem_union_left _ hw)]
    exact hW₂ x fun w hw ↦ hx w (Finset.mem_union_right _ hw)
  | pred n ih =>
    obtain ⟨W₁, hW₁⟩ := ih; let q₀ := (conveyorEquiv emb x₀ ^ (-(n : ℤ))) p
    obtain ⟨W₂, hW₂⟩ := hstep (q₀.1, !q₀.2); refine ⟨W₁ ∪ W₂, fun x hx ↦ ?_⟩
    rw [perm_zpow_pred, perm_zpow_pred, hW₁ x fun w hw ↦ hx w (Finset.mem_union_left _ hw),
      conveyorEquiv_symm_eq, conveyorEquiv_symm_eq,
      hW₂ x fun w hw ↦ hx w (Finset.mem_union_right _ hw)]

end ConveyorDynamics

/-! ### 3. The conveyor-belt automorphism homomorphism `conveyorPsi` -/

private abbrev AutZ (A : Type*) [TopologicalSpace A] :=
  AutSubshift (⊤ : MulSubshift A (Multiplicative ℤ))

section ConveyorHomPure

variable {G A B : Type*} [Group G] [TopologicalSpace A] {S : Finset G}
  (emb : (↥S × ↥S × A × A) ↪ B)

private noncomputable def evalAutTape (φ : AutZ A) (x : G → B) (g : G) (t : Bool)
    (hx : x g ∈ Set.range emb) : A :=
  ((φ.1 ⟨conveyorTape emb x g t hx, MulSubshift.mem_top _⟩) : Multiplicative ℤ → A) 1
private noncomputable def conveyorPsiRaw (φ : AutZ A) (x : G → B) : G → B :=
  fun g ↦ @dite _ (x g ∈ Set.range emb) (Classical.propDecidable _)
    (fun hx ↦ emb (ptrBack emb (x g) hx, ptrFwd emb (x g) hx,
      evalAutTape emb φ x g true hx, evalAutTape emb φ x g false hx)) (fun _ ↦ x g)
private theorem conveyorPsiRaw_of_mem (φ : AutZ A) (x : G → B) {g : G} (hx : x g ∈ Set.range emb) :
    conveyorPsiRaw emb φ x g = emb (ptrBack emb (x g) hx, ptrFwd emb (x g) hx,
      evalAutTape emb φ x g true hx, evalAutTape emb φ x g false hx) := by
  dsimp only [conveyorPsiRaw]; split_ifs; rfl
private theorem conveyorPsiRaw_of_notMem (φ : AutZ A) (x : G → B) {g : G}
    (hx : x g ∉ Set.range emb) : conveyorPsiRaw emb φ x g = x g := by
  dsimp only [conveyorPsiRaw]; split_ifs; rfl
private theorem mem_range_conveyorPsiRaw_iff (φ : AutZ A) (x : G → B) (g : G) :
    conveyorPsiRaw emb φ x g ∈ Set.range emb ↔ x g ∈ Set.range emb := by
  by_cases hx : x g ∈ Set.range emb
  · rw [conveyorPsiRaw_of_mem emb φ x hx]; exact ⟨fun _ ↦ hx, fun _ ↦ Set.mem_range_self _⟩
  · rw [conveyorPsiRaw_of_notMem emb φ x hx]
private theorem ptrOption_conveyorPsiRaw (φ : AutZ A) (x : G → B) (g : G) (b : Bool) :
    ptrOption emb (conveyorPsiRaw emb φ x g) b = ptrOption emb (x g) b := by
  by_cases hx : x g ∈ Set.range emb
  · have hy := (mem_range_conveyorPsiRaw_iff emb φ x g).mpr hx
    rw [ptrOption_of_mem emb b hy, ptrOption_of_mem emb b hx]; rcases b with _ | _
    · exact congrArg some ((ptrBack_congr emb (conveyorPsiRaw_of_mem emb φ x hx)
        (hc := Set.mem_range_self _)).trans (ptrBack_emb emb _ _ _ _))
    · exact congrArg some ((ptrFwd_congr emb (conveyorPsiRaw_of_mem emb φ x hx)
        (hc := Set.mem_range_self _)).trans (ptrFwd_emb emb _ _ _ _))
  · rw [conveyorPsiRaw_of_notMem emb φ x hx]
private theorem conveyorTape_conveyorPsiRaw (φ : AutZ A) (x : G → B) (g : G) (t : Bool)
    (hx : x g ∈ Set.range emb) (hy : conveyorPsiRaw emb φ x g ∈ Set.range emb) :
    conveyorTape emb (conveyorPsiRaw emb φ x) g t hy =
      ((φ.1 ⟨conveyorTape emb x g t hx, MulSubshift.mem_top _⟩) : Multiplicative ℤ → A) := by
  funext k; rw [conveyorTape_def]
  have heq_eqv : conveyorEquiv emb (conveyorPsiRaw emb φ x) = conveyorEquiv emb x :=
    Equiv.ext fun p ↦ conveyorEquiv_eq_of_ptrOption emb p
      (ptrOption_conveyorPsiRaw emb φ x p.1 p.2) fun s ↦
      ptrOption_conveyorPsiRaw emb φ x (p.1 * s.1) (!p.2)
  let p := (conveyorEquiv emb x ^ Multiplicative.toAdd k) (g, t)
  have hp_eq : (conveyorEquiv emb (conveyorPsiRaw emb φ x) ^ Multiplicative.toAdd k) (g, t) = p :=
    by rw [heq_eqv]
  have hxp := mem_range_of_conveyorEquiv_zpow emb hx t (Multiplicative.toAdd k)
  rw [conveyorTrack_congr emb ((congrArg (conveyorPsiRaw emb φ x) (congrArg Prod.fst hp_eq)).trans
    (conveyorPsiRaw_of_mem emb φ x hxp)) (congrArg Prod.snd hp_eq) (hc := Set.mem_range_self _)]
  have hshift : (⟨conveyorTape emb x p.1 p.2 hxp, MulSubshift.mem_top _⟩ :
      (⊤ : MulSubshift A (Multiplicative ℤ))) =
      restrictLeftShift ⊤ k⁻¹ ⟨conveyorTape emb x g t hx, MulSubshift.mem_top _⟩ := by
    apply Subtype.ext; rw [coe_restrictLeftShift]; exact conveyorTape_zpow emb x g t hx k
  have hval : evalAutTape emb φ x p.1 p.2 hxp =
      ((φ.1 ⟨conveyorTape emb x g t hx, MulSubshift.mem_top _⟩) : Multiplicative ℤ → A) k := by
    dsimp only [evalAutTape]
    rw [hshift, φ.map_restrictLeftShift, coe_restrictLeftShift, leftShift_apply, inv_inv, mul_one]
  rcases hp2 : p.2 with _ | _ <;> rw [hp2] at hval
  · rw [conveyorTrack_false, trkBot_emb, hval]
  · rw [conveyorTrack_true, trkTop_emb, hval]
private theorem conveyorPsiRaw_one (x : G → B) : conveyorPsiRaw emb 1 x = x := by
  funext g; by_cases hx : x g ∈ Set.range emb
  · rw [conveyorPsiRaw_of_mem emb 1 x hx]; simp [evalAutTape, conveyorTape]
  · exact conveyorPsiRaw_of_notMem emb 1 x hx
private theorem conveyorPsiRaw_mul (φ₁ φ₂ : AutZ A) (x : G → B) :
    conveyorPsiRaw emb (φ₁ * φ₂) x = conveyorPsiRaw emb φ₁ (conveyorPsiRaw emb φ₂ x) := by
  funext g; by_cases hx : x g ∈ Set.range emb
  · have hy := (mem_range_conveyorPsiRaw_iff emb φ₂ x g).mpr hx
    have hpb : ptrBack emb (conveyorPsiRaw emb φ₂ x g) hy = ptrBack emb (x g) hx := Option.some.inj
      ((ptrOption_of_mem emb false hy).symm.trans ((ptrOption_conveyorPsiRaw emb φ₂ x g false).trans
        (ptrOption_of_mem emb false hx)))
    have hpf : ptrFwd emb (conveyorPsiRaw emb φ₂ x g) hy = ptrFwd emb (x g) hx := Option.some.inj
      ((ptrOption_of_mem emb true hy).symm.trans ((ptrOption_conveyorPsiRaw emb φ₂ x g true).trans
        (ptrOption_of_mem emb true hx)))
    rw [conveyorPsiRaw_of_mem emb (φ₁ * φ₂) x hx,
      conveyorPsiRaw_of_mem emb φ₁ (conveyorPsiRaw emb φ₂ x) hy, hpb, hpf]; dsimp only [evalAutTape]
    rw [show (⟨conveyorTape emb (conveyorPsiRaw emb φ₂ x) g true hy, MulSubshift.mem_top _⟩ : _) =
        φ₂.1 ⟨conveyorTape emb x g true hx, MulSubshift.mem_top _⟩ from
        Subtype.ext (conveyorTape_conveyorPsiRaw emb φ₂ x g true hx hy),
      show (⟨conveyorTape emb (conveyorPsiRaw emb φ₂ x) g false hy, MulSubshift.mem_top _⟩ : _) =
        φ₂.1 ⟨conveyorTape emb x g false hx, MulSubshift.mem_top _⟩ from
        Subtype.ext (conveyorTape_conveyorPsiRaw emb φ₂ x g false hx hy),
      AutSubshift.mul_apply, AutSubshift.mul_apply]
  · have hy := mt (mem_range_conveyorPsiRaw_iff emb φ₂ x g).mp hx
    rw [conveyorPsiRaw_of_notMem emb (φ₁ * φ₂) x hx,
      conveyorPsiRaw_of_notMem emb φ₁ _ hy, conveyorPsiRaw_of_notMem emb φ₂ x hx]
private theorem conveyorPsiRaw_leftShift (φ : AutZ A) (h : G) (x : G → B) :
    conveyorPsiRaw emb φ (leftShift h x) = leftShift h (conveyorPsiRaw emb φ x) := by
  funext g; rw [leftShift_apply]; by_cases hx : x (h⁻¹ * g) ∈ Set.range emb
  · have hx' : leftShift h x g ∈ Set.range emb := by rwa [leftShift_apply]
    rw [conveyorPsiRaw_of_mem emb φ (leftShift h x) hx', conveyorPsiRaw_of_mem emb φ x hx,
      ptrBack_congr emb (leftShift_apply h x g) (ha := hx') (hc := hx),
      ptrFwd_congr emb (leftShift_apply h x g) (ha := hx') (hc := hx)]; dsimp only [evalAutTape]
    rw [conveyorTape_leftShift emb x h g true hx, conveyorTape_leftShift emb x h g false hx]
  · have hx' : leftShift h x g ∉ Set.range emb := by rwa [leftShift_apply]
    rw [conveyorPsiRaw_of_notMem emb φ (leftShift h x) hx',
      conveyorPsiRaw_of_notMem emb φ x hx, leftShift_apply]

end ConveyorHomPure

section ConveyorHom

variable {G A B : Type*} [Group G] [TopologicalSpace A] [DiscreteTopology A]
  [TopologicalSpace B] [DiscreteTopology B] {S : Finset G} (emb : (↥S × ↥S × A × A) ↪ B)

private theorem continuous_conveyorPsiRaw (φ : AutZ A) : Continuous (conveyorPsiRaw emb φ) := by
  by_cases hA : Nonempty A
  · obtain ⟨a₀⟩ := hA; refine continuous_pi fun g ↦ ?_
    let τ (t : Bool) (x : G → B) : (⊤ : MulSubshift A (Multiplicative ℤ)) :=
      ⟨fun k ↦ @dite _ (x g ∈ Set.range emb) (Classical.propDecidable _)
        (fun hx ↦ conveyorTape emb x g t hx k) (fun _ ↦ a₀), MulSubshift.mem_top _⟩
    have hτ : ∀ t : Bool, Continuous (τ t) := fun t ↦ by
      refine (continuous_pi fun k ↦ continuous_iff_continuousAt.mpr fun x₁ ↦ ?_).subtype_mk _
      obtain ⟨W, hW⟩ :=
        exists_finset_conveyorEquiv_zpow_eq emb x₁ (g, t) (Multiplicative.toAdd k)
      let p₁ := (conveyorEquiv emb x₁ ^ Multiplicative.toAdd k) (g, t)
      let W' : Finset G := by classical exact insert g (insert p₁.1 W)
      have hopen : IsOpen (⋂ w ∈ W', (fun x : G → B ↦ x w) ⁻¹' {x₁ w}) :=
        isOpen_biInter_finset fun w _ ↦ (isOpen_discrete {x₁ w}).preimage (continuous_apply w)
      refine tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem
        (hopen.mem_nhds (Set.mem_iInter₂.mpr fun _ _ ↦ Set.mem_singleton _)) fun x hx ↦ ?_)
      have hm : ∀ w ∈ W', x w = x₁ w := fun w hw ↦
        Set.mem_singleton_iff.mp (Set.mem_iInter₂.mp hx w hw)
      have hxg_eq : x g = x₁ g := hm g (by classical exact Finset.mem_insert_self _ _)
      by_cases hx₁ : x₁ g ∈ Set.range emb
      · have hxg : x g ∈ Set.range emb := hxg_eq.symm ▸ hx₁
        have hp : (conveyorEquiv emb x ^ Multiplicative.toAdd k) (g, t) = p₁ := hW x fun w hw ↦
          hm w (by classical exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
        have hv : x p₁.1 = x₁ p₁.1 := hm p₁.1
          (by classical exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        dsimp only [τ]; split_ifs
        exact (conveyorTrack_congr emb
          ((congrArg x (congrArg Prod.fst hp)).trans hv) (congrArg Prod.snd hp)).symm
      · have hnx : x g ∉ Set.range emb := hxg_eq.symm ▸ hx₁; dsimp only [τ]; split_ifs; rfl
    let combine : B × A × A → B := fun ⟨c, q₁, q₂⟩ ↦
      @dite _ (c ∈ Set.range emb) (Classical.propDecidable _)
        (fun hc ↦ emb (ptrBack emb c hc, ptrFwd emb c hc, q₁, q₂)) (fun _ ↦ c)
    have hfn : (fun x : G → B ↦ conveyorPsiRaw emb φ x g) = fun x ↦ combine (x g,
        ((φ.1 (τ true x)) : Multiplicative ℤ → A) 1,
        ((φ.1 (τ false x)) : Multiplicative ℤ → A) 1) := funext fun x ↦ by
      by_cases hx : x g ∈ Set.range emb
      · have hτ_eq : ∀ t, τ t x = ⟨conveyorTape emb x g t hx, MulSubshift.mem_top _⟩ :=
          fun t ↦ Subtype.ext (funext fun k ↦ by dsimp only [τ]; split_ifs; rfl)
        rw [conveyorPsiRaw_of_mem emb φ x hx]; dsimp only [evalAutTape, combine]
        rw [hτ_eq true, hτ_eq false]; split_ifs; rfl
      · rw [conveyorPsiRaw_of_notMem emb φ x hx]; dsimp only [combine]; split_ifs; rfl
    rw [hfn]; exact (continuous_of_discreteTopology (f := combine)).comp
      ((continuous_apply g).prodMk (((continuous_apply 1).comp
        (continuous_subtype_val.comp (φ.1.continuous.comp (hτ true)))).prodMk
        ((continuous_apply 1).comp (continuous_subtype_val.comp (φ.1.continuous.comp (hτ false))))))
  · have hE : IsEmpty A := not_nonempty_iff.mp hA
    have hid : conveyorPsiRaw emb φ = id := funext fun x ↦ funext fun g ↦
      conveyorPsiRaw_of_notMem emb φ x fun ⟨t, _⟩ ↦ @IsEmpty.false _ hE t.2.2.1
    rw [hid]; exact continuous_id

/-- Conveyor-belt group homomorphism `ψ : Aut(A^ℤ) →* Aut(B^G)` associated to `emb`. -/
@[nolint defsWithUnderscore]
noncomputable def conveyorPsi :
    AutSubshift (⊤ : MulSubshift A (Multiplicative ℤ)) →* AutSubshift (⊤ : MulSubshift B G) where
  toFun φ := AutSubshift.mkOfHomeomorph
    { toFun := fun x ↦ ⟨conveyorPsiRaw emb φ x.1, MulSubshift.mem_top _⟩
      invFun := fun x ↦ ⟨conveyorPsiRaw emb φ⁻¹ x.1, MulSubshift.mem_top _⟩
      left_inv := fun _ ↦ Subtype.ext (by
        dsimp; rw [← conveyorPsiRaw_mul, inv_mul_cancel, conveyorPsiRaw_one])
      right_inv := fun _ ↦ Subtype.ext (by
        dsimp; rw [← conveyorPsiRaw_mul, mul_inv_cancel, conveyorPsiRaw_one])
      continuous_toFun :=
        ((continuous_conveyorPsiRaw emb φ).comp continuous_subtype_val).subtype_mk _
      continuous_invFun :=
        ((continuous_conveyorPsiRaw emb φ⁻¹).comp continuous_subtype_val).subtype_mk _ }
    (fun h x ↦ Subtype.ext (by
      change conveyorPsiRaw emb φ ((restrictLeftShift ⊤ h x : (⊤ : MulSubshift B G)) : G → B) =
        ((restrictLeftShift ⊤ h ⟨conveyorPsiRaw emb φ x.1, MulSubshift.mem_top _⟩ :
          (⊤ : MulSubshift B G)) : G → B)
      rw [coe_restrictLeftShift, coe_restrictLeftShift]
      exact conveyorPsiRaw_leftShift emb φ h x.1))
  map_one' := AutSubshift.ext fun x ↦ by
    rw [AutSubshift.coe_mkOfHomeomorph]; exact Subtype.ext (conveyorPsiRaw_one emb x.1)
  map_mul' φ₁ φ₂ := AutSubshift.ext fun x ↦ by
    simp only [AutSubshift.mul_apply, AutSubshift.coe_mkOfHomeomorph]
    exact Subtype.ext (conveyorPsiRaw_mul emb φ₁ φ₂ x.1)
private theorem coe_conveyorPsi_eq_raw (φ : AutZ A) (x : (⊤ : MulSubshift B G)) :
    (((conveyorPsi emb φ).1 x : (⊤ : MulSubshift B G)) : G → B) = conveyorPsiRaw emb φ x.1 := by
  dsimp only [conveyorPsi, MonoidHom.coe_mk, OneHom.coe_mk]
  rw [AutSubshift.coe_mkOfHomeomorph]; rfl
@[simp] theorem coe_conveyorPsi_of_mem
    (φ : AutSubshift (⊤ : MulSubshift A (Multiplicative ℤ))) (x : (⊤ : MulSubshift B G))
    {g : G} (hx : x.1 g ∈ Set.range emb) :
    (((conveyorPsi emb φ).1 x : (⊤ : MulSubshift B G)) : G → B) g =
      emb (ptrBack emb (x.1 g) hx, ptrFwd emb (x.1 g) hx,
        ((φ.1 ⟨conveyorTape emb x.1 g true hx, MulSubshift.mem_top _⟩) : Multiplicative ℤ → A) 1,
        ((φ.1 ⟨conveyorTape emb x.1 g false hx, MulSubshift.mem_top _⟩) :
          Multiplicative ℤ → A) 1) := by
  rw [coe_conveyorPsi_eq_raw]; exact conveyorPsiRaw_of_mem emb φ x.1 hx
theorem mem_range_conveyorPsi_iff
    (φ : AutSubshift (⊤ : MulSubshift A (Multiplicative ℤ))) (x : (⊤ : MulSubshift B G)) (g : G) :
    (((conveyorPsi emb φ).1 x : (⊤ : MulSubshift B G)) : G → B) g ∈ Set.range emb ↔
      x.1 g ∈ Set.range emb := by
  rw [coe_conveyorPsi_eq_raw]; exact mem_range_conveyorPsiRaw_iff emb φ x.1 g
/-- Applying `conveyorPsi emb φ` acts on every `B₀`-anchored conveyor tape as `φ`:
`c[ψ(φ)(x), g, t] = φ(c[x, g, t])`. -/
theorem conveyorTape_conveyorPsi
    (φ : AutSubshift (⊤ : MulSubshift A (Multiplicative ℤ))) (x : (⊤ : MulSubshift B G))
    (g : G) (t : Bool) (hx : x.1 g ∈ Set.range emb) :
    conveyorTape emb (((conveyorPsi emb φ).1 x : (⊤ : MulSubshift B G)) : G → B) g t
        ((mem_range_conveyorPsi_iff emb φ x g).mpr hx) =
      ((φ.1 ⟨conveyorTape emb x.1 g t hx, MulSubshift.mem_top _⟩) : Multiplicative ℤ → A) := by
  have hy := (mem_range_conveyorPsiRaw_iff emb φ x.1 g).mpr hx
  exact (conveyorTape_congr_cfg emb (coe_conveyorPsi_eq_raw emb φ x) g t (h₂ := hy)).trans
    (conveyorTape_conveyorPsiRaw emb φ x.1 g t hx hy)

end ConveyorHom

/-! ### 4. Bi-infinite step sequence, injectivity of `conveyorPsi`, and additive `ℤ` form -/

section ConveyorEmbedding

/-- If `S : Finset G` generates an infinite subgroup of `G`, then `G` is not locally finite. -/
theorem not_isLocallyFinite_of_infinite_closure {G : Type*} [Group G] {S : Finset G}
    (hS_inf : Infinite (Subgroup.closure (S : Set G))) : ¬ TauCeti.Group.IsLocallyFinite G :=
  fun _ ↦ not_finite (Subgroup.closure (S : Set G))
private theorem exists_biInfinite_step_seq {G : Type*} [Group G] (S : Finset G)
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_inf : Infinite (Subgroup.closure (S : Set G))) :
    ∃ γ : ℤ → G, Function.Injective γ ∧ ∀ i : ℤ, (γ i)⁻¹ * γ (i + 1) ∈ S := by
  let H : Subgroup G := Subgroup.closure (S : Set G); have _ : Infinite H := hS_inf
  let SH : Finset H := S.attach.map ⟨fun s : ↥S ↦ (⟨s.1, Subgroup.subset_closure s.2⟩ : H),
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : H → G) h)⟩
  have hSH : Subgroup.closure (SH : Set H) = ⊤ := by
    have hle : H ≤ (Subgroup.closure (SH : Set H)).map H.subtype := by
      rw [Subgroup.closure_le]; intro s hs
      exact ⟨⟨s, Subgroup.subset_closure hs⟩, Subgroup.subset_closure (Finset.mem_coe.mpr
        (Finset.mem_map.mpr ⟨(⟨s, hs⟩ : ↥S), Finset.mem_attach _ _, rfl⟩)), rfl⟩
    rw [eq_top_iff]; intro x _; obtain ⟨y, hy, hyx⟩ := hle x.2; exact Subtype.ext hyx ▸ hy
  obtain ⟨γH, _, hgeo⟩ := Group.exists_biInfinite_geodesic_of_infinite SH hSH
  refine ⟨fun i ↦ (γH i).1, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · have hzero : Int.natAbs (i - j) = 0 := by
      rw [← hgeo i j, Subtype.ext hij, inv_mul_cancel, Group.wordLength_one]
    omega
  · let u : H := (γH i)⁻¹ * γH (i + 1)
    have hlen : Group.wordLength (SH : Set H) u = 1 := by simpa [u] using hgeo i (i + 1)
    have hmem : u ∈ Group.symmUnit (SH : Set H) := by
      have hp := Group.mem_symmUnit_pow_wordLength hSH u; rwa [hlen, pow_one] at hp
    rcases Group.mem_symmUnit_iff.mp hmem with hu | hu_inv | hu_one
    · obtain ⟨s, _, hs⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu)
      have hu_eq : (γH i).1⁻¹ * (γH (i + 1)).1 = s.1 := congrArg (Subtype.val : H → G) hs.symm
      exact hu_eq ▸ s.2
    · obtain ⟨s, _, hs⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hu_inv)
      have hu_eq : ((γH i).1⁻¹ * (γH (i + 1)).1)⁻¹ = s.1 := congrArg (Subtype.val : H → G) hs.symm
      have hinv_mem := hS_symm _ (hu_eq ▸ s.2); rwa [inv_inv] at hinv_mem
    · rw [hu_one, Group.wordLength_one] at hlen; omega

/-- Whenever `S : Finset G` is symmetric and generates an infinite subgroup of `G`, the
conveyor-belt homomorphism `conveyorPsi emb` is injective. -/
theorem conveyorPsi_injective {G A B : Type*} [Group G] [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B] {S : Finset G} (emb : (↥S × ↥S × A × A) ↪ B)
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_inf : Infinite (Subgroup.closure (S : Set G))) :
    Function.Injective (conveyorPsi emb) := by
  classical
  obtain ⟨γ, hγ_inj, hγ_step⟩ := exists_biInfinite_step_seq S hS_symm hS_inf
  have hγ_back : ∀ i : ℤ, (γ i)⁻¹ * γ (i - 1) ∈ S := fun i ↦ by
    have h1 : (γ (i - 1))⁻¹ * γ i ∈ S := by have h0 := hγ_step (i - 1); rwa [sub_add_cancel] at h0
    have h2 := hS_symm _ h1; rwa [mul_inv_rev, inv_inv] at h2
  let sf : ℤ → ↥S := fun i ↦ ⟨(γ i)⁻¹ * γ (i + 1), hγ_step i⟩
  let sb : ℤ → ↥S := fun i ↦ ⟨(γ i)⁻¹ * γ (i - 1), hγ_back i⟩
  intro φ₁ φ₂ heq; refine AutSubshift.ext fun z₀ ↦ Subtype.ext (funext fun k₀ ↦ ?_)
  let zSub : (⊤ : MulSubshift A (Multiplicative ℤ)) := restrictLeftShift ⊤ k₀⁻¹ z₀
  let xHat : G → B := fun g ↦ if hg : ∃ i : ℤ, γ i = g then
      emb (sb hg.choose, sf hg.choose, zSub.1 (Multiplicative.ofAdd hg.choose), zSub.1 1)
    else emb (sf 0, sf 0, zSub.1 1, zSub.1 1)
  have hxHat_γ : ∀ i : ℤ,
      xHat (γ i) = emb (sb i, sf i, zSub.1 (Multiplicative.ofAdd i), zSub.1 1) := fun i ↦ by
    have hex : ∃ j : ℤ, γ j = γ i := ⟨i, rfl⟩
    simp only [xHat, hex, ↓reduceDIte, hγ_inj hex.choose_spec]
  have hxHat_mem : ∀ i : ℤ, xHat (γ i) ∈ Set.range emb := fun i ↦ hxHat_γ i ▸ Set.mem_range_self _
  have hstep_true : ∀ i : ℤ, conveyorEquiv emb xHat (γ i, true) = (γ (i + 1), true) := fun i ↦ by
    have hpf : ptrFwd emb (xHat (γ i)) (hxHat_mem i) = sf i :=
      (ptrFwd_congr emb (hxHat_γ i) (hc := Set.mem_range_self _)).trans (ptrFwd_emb emb _ _ _ _)
    have hs : γ i * (ptrFwd emb (xHat (γ i)) (hxHat_mem i)).1 = γ (i + 1) := by
      rw [hpf]; exact mul_inv_cancel_left _ _
    have hg' : xHat (γ i * (ptrFwd emb (xHat (γ i)) (hxHat_mem i)).1) ∈ Set.range emb :=
      hs.symm ▸ hxHat_mem (i + 1)
    have hpb : ptrBack emb (xHat (γ i * (ptrFwd emb (xHat (γ i)) (hxHat_mem i)).1)) hg' =
        sb (i + 1) := (ptrBack_congr emb ((congrArg xHat hs).trans (hxHat_γ (i + 1)))
        (hc := Set.mem_range_self _)).trans (ptrBack_emb emb _ _ _ _)
    have hfwd : IsFwdConsistent emb xHat (γ i) := ⟨hxHat_mem i, hg', by
      rw [congrArg (fun s : ↥S ↦ (s.1)⁻¹) hpf, congrArg Subtype.val hpb]
      simp [sf, sb, mul_inv_rev]⟩
    rw [conveyorEquiv_true_of_isFwdConsistent emb xHat hfwd (hg := hxHat_mem i), hs]
  have hzpow_true : ∀ n : ℤ, (conveyorEquiv emb xHat ^ n) (γ 0, true) = (γ n, true) := fun n ↦ by
    induction n using Int.induction_on with
    | zero => rfl
    | succ m ih => rw [perm_zpow_succ, ih, hstep_true]
    | pred m ih =>
      rw [perm_zpow_pred, ih]; apply (conveyorEquiv emb xHat).injective
      rw [Equiv.apply_symm_apply, hstep_true, sub_add_cancel]
  have htape : conveyorTape emb xHat (γ 0) true (hxHat_mem 0) = zSub.1 := funext fun k ↦ by
    rw [conveyorTape_def]; have hz_eq := hzpow_true (Multiplicative.toAdd k)
    refine (conveyorTrack_congr emb
      ((congrArg xHat (congrArg Prod.fst hz_eq)).trans (hxHat_γ (Multiplicative.toAdd k)))
      (congrArg Prod.snd hz_eq) (hc := Set.mem_range_self _)).trans ?_; simp [ofAdd_toAdd]
  let xTop : (⊤ : MulSubshift B G) := ⟨xHat, MulSubshift.mem_top xHat⟩
  have hpsi_eq : (((conveyorPsi emb φ₁).1 xTop : (⊤ : MulSubshift B G)) : G → B) (γ 0) =
      (((conveyorPsi emb φ₂).1 xTop : (⊤ : MulSubshift B G)) : G → B) (γ 0) := by rw [heq]
  rw [coe_conveyorPsi_of_mem emb φ₁ xTop (hxHat_mem 0),
    coe_conveyorPsi_of_mem emb φ₂ xTop (hxHat_mem 0)] at hpsi_eq
  have htop_eq := congrArg (fun u ↦ u.2.2.1) (emb.injective hpsi_eq); dsimp only at htop_eq
  rw [show (⟨conveyorTape emb xHat (γ 0) true (hxHat_mem 0), MulSubshift.mem_top _⟩ : _) = zSub
    from Subtype.ext htape] at htop_eq
  simpa [zSub, φ₁.map_restrictLeftShift, φ₂.map_restrictLeftShift] using htop_eq

/-- For a group `G`, a finite symmetric subset `S : Finset G` generating an infinite subgroup of
`G`, and finite discrete alphabets `A` and `B` with `|A|^2 |S|^2 ≤ |B|`, `Aut(A^ℤ)`
(`AutSubshift (⊤ : MulSubshift A (Multiplicative ℤ))`) embeds into `Aut(B^G)`. -/
theorem prop_embed_Z_easy {G A B : Type*} [Group G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    (S : Finset G) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hS_inf : Infinite (Subgroup.closure (S : Set G)))
    (hcard : Nat.card A ^ 2 * S.card ^ 2 ≤ Nat.card B) :
    ∃ ψ : AutSubshift (⊤ : MulSubshift A (Multiplicative ℤ)) →*
        AutSubshift (⊤ : MulSubshift B G), Function.Injective ψ := by
  obtain ⟨m, ⟨eDom⟩⟩ := Finite.exists_equiv_fin (↥S × ↥S × A × A)
  obtain ⟨n, ⟨eCod⟩⟩ := Finite.exists_equiv_fin B
  have hm : m = Nat.card A ^ 2 * S.card ^ 2 := by
    have h₁ : Nat.card (↥S × ↥S × A × A) = m := by rw [Nat.card_congr eDom, Nat.card_fin]
    have hS_card : Nat.card ↥S = S.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [← h₁, Nat.card_prod, Nat.card_prod, Nat.card_prod, hS_card]; ring
  have hn : n = Nat.card B := by rw [Nat.card_congr eCod, Nat.card_fin]
  let emb : (↥S × ↥S × A × A) ↪ B := eDom.toEmbedding.trans
    ((Fin.castLEOrderEmb (by omega : m ≤ n)).toEmbedding.trans eCod.symm.toEmbedding)
  exact ⟨conveyorPsi emb, conveyorPsi_injective emb hS_symm hS_inf⟩

/-- Canonical group isomorphism between `FullShiftAut A Γ` and
`AutSubshift (⊤ : MulSubshift A (Multiplicative Γ))`. -/
@[nolint defsWithUnderscore]
def fullShiftAutMulEquiv {A Γ : Type*} [TopologicalSpace A] [AddGroup Γ] :
    FullShiftAut A Γ ≃* AutSubshift (⊤ : MulSubshift A (Multiplicative Γ)) :=
  let c : (Γ → A) ≃ₜ (Multiplicative Γ → A) :=
    { toFun := fun x m ↦ x (Multiplicative.toAdd m), invFun := fun y n ↦ y (Multiplicative.ofAdd n)
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_pi fun m ↦ continuous_apply (Multiplicative.toAdd m)
      continuous_invFun := continuous_pi fun n ↦ continuous_apply (Multiplicative.ofAdd n) }
  ({ toFun := fun e ↦ ⟨c.symm.trans (e.1.trans c), fun g y ↦ funext fun m ↦
       congrFun (e.map_shift (Multiplicative.toAdd g) (c.symm y)) (Multiplicative.toAdd m)⟩
     invFun := fun e ↦ ⟨c.trans (e.1.trans c.symm), fun g x ↦ funext fun n ↦
       congrFun (e.map_mulShift (Multiplicative.ofAdd g) (c x)) (Multiplicative.ofAdd n)⟩
     left_inv := fun _ ↦ FullShiftAut.ext fun _ ↦ rfl
     right_inv := fun _ ↦ MulFullShiftAut.ext fun _ ↦ rfl
     map_mul' := fun _ _ ↦ MulFullShiftAut.ext fun _ ↦ rfl } :
    FullShiftAut A Γ ≃* MulFullShiftAut A (Multiplicative Γ)).trans autFullShiftMulEquiv.symm

/-- Additive-`ℤ` formulation of the conveyor-belt embedding: `FullShiftAut A ℤ` embeds into
`AutSubshift (⊤ : MulSubshift B G)` whenever `|A|^2 |S|^2 ≤ |B|`. -/
theorem prop_embed_Z_easy_fullShiftAut {G A B : Type*} [Group G]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    (S : Finset G) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S)
    (hS_inf : Infinite (Subgroup.closure (S : Set G)))
    (hcard : Nat.card A ^ 2 * S.card ^ 2 ≤ Nat.card B) :
    ∃ ψ : FullShiftAut A ℤ →* AutSubshift (⊤ : MulSubshift B G), Function.Injective ψ := by
  obtain ⟨ψ₀, hψ₀⟩ := prop_embed_Z_easy (A := A) (B := B) S hS_symm hS_inf hcard
  exact ⟨ψ₀.comp fullShiftAutMulEquiv.toMonoidHom, hψ₀.comp fullShiftAutMulEquiv.injective⟩

end ConveyorEmbedding

end Papers.arxiv_2501_14463
