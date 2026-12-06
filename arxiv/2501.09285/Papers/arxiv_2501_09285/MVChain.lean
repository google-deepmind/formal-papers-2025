module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Yu Lin, "Graded Courrent PDL",
   arXiv:2501.09285, https://arxiv.org/abs/2501.09285. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Order
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.Hom.Basic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Łukasiewicz MV-Chains

This module formalizes Section 3 (`main.tex:195-211`) of *On Graded Concurrent PDL*
(`arXiv:2501.09285`): concrete finite Łukasiewicz chains `LukChain n` (representing
`{0/(n-1), 1/(n-1), ..., (n-1)/(n-1)}` for `n ≥ 2`), their complete linear order and MV-algebraic
operations (`odot`, `imp`, `neg`, `bimp`, and arbitrary-index t-norm products `tProd`), the exact
order- and operation-preserving embedding into `ℚ`, and the abstract `FiniteMVChain` structure
together with the representation theorem (Cignoli–D'Ottaviano–Mundici, Corollary 3.5.4) showing
every finite MV-chain of cardinality `n ≥ 2` is isomorphic to `LukChain n`.
-/

namespace Papers.arxiv_2501_09285

public section

/-- Concrete `n`-element Łukasiewicz MV-chain `𝐋_n`, whose element `⟨k⟩` represents
`k / (n - 1)` in `{0/(n-1), 1/(n-1), ..., (n-1)/(n-1)}` (`main.tex:209-211`). -/
@[ext]
structure LukChain (n : ℕ) where
  /-- Underlying index in `Fin n`. -/
  toFin : Fin n
  deriving DecidableEq, Repr

namespace LukChain

/-- Canonical equivalence between `LukChain n` and `Fin n`. -/
@[expose]
def equivFin (n : ℕ) : LukChain n ≃ Fin n where
  toFun := toFin
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype (n : ℕ) : Fintype (LukChain n) :=
  Fintype.ofEquiv (Fin n) (equivFin n).symm

theorem card (n : ℕ) : Fintype.card (LukChain n) = n := by
  rw [Fintype.card_congr (equivFin n), Fintype.card_fin]

theorem eq_iff_val {n : ℕ} (a b : LukChain n) : a = b ↔ a.toFin.val = b.toFin.val := by
  constructor
  · intro h; rw [h]
  · intro h; exact LukChain.ext (Fin.ext h)

/-- Łukasiewicz t-norm `a ⊙ b = max(0, a + b - 1)` on `𝐋_n` (`main.tex:210`). -/
def odot {n : ℕ} (a b : LukChain n) : LukChain n :=
  ⟨⟨a.toFin.val + b.toFin.val - (n - 1), by
    have ha := a.toFin.isLt
    have hb := b.toFin.isLt
    omega⟩⟩

theorem val_odot {n : ℕ} (a b : LukChain n) :
    (a.odot b).toFin.val = a.toFin.val + b.toFin.val - (n - 1) := by
  rfl

theorem odot_comm {n : ℕ} (a b : LukChain n) : a.odot b = b.odot a := by
  rw [eq_iff_val, val_odot, val_odot, Nat.add_comm]

theorem odot_assoc {n : ℕ} (a b c : LukChain n) : (a.odot b).odot c = a.odot (b.odot c) := by
  rw [eq_iff_val]
  simp only [val_odot]
  have ha := a.toFin.isLt
  have hb := b.toFin.isLt
  have hc := c.toFin.isLt
  omega

instance instStdAssocOdot {n : ℕ} : Std.Associative (LukChain.odot (n := n)) :=
  ⟨odot_assoc⟩

instance instStdCommOdot {n : ℕ} : Std.Commutative (LukChain.odot (n := n)) :=
  ⟨odot_comm⟩

/-- Exact rational coordinate `k / (n - 1)` of an element of `𝐋_n` (`main.tex:209`). -/
def toRat {n : ℕ} (a : LukChain n) : ℚ :=
  (a.toFin.val : ℚ) / (n - 1 : ℕ)

theorem toRat_nonneg {n : ℕ} (a : LukChain n) : 0 ≤ a.toRat := by
  unfold toRat
  positivity

theorem toRat_le_one {n : ℕ} (hn : 2 ≤ n) (a : LukChain n) : a.toRat ≤ 1 := by
  unfold toRat
  have hpos : (0 : ℚ) < (n - 1 : ℕ) := by
    exact_mod_cast (show 0 < n - 1 by omega)
  rw [div_le_one hpos]
  have ha := a.toFin.isLt
  exact_mod_cast (show a.toFin.val ≤ n - 1 by omega)

section Order

variable {n : ℕ} [NeZero n]

noncomputable instance instCompleteLinearOrder : CompleteLinearOrder (LukChain n) where
  le a b := a.toFin ≤ b.toFin
  lt a b := a.toFin < b.toFin
  le_refl a := le_refl a.toFin
  le_trans _ _ _ h₁ h₂ := le_trans h₁ h₂
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := LukChain.ext (le_antisymm h₁ h₂)
  le_total a b := le_total a.toFin b.toFin
  toDecidableLE a b := inferInstanceAs (Decidable (a.toFin ≤ b.toFin))
  toDecidableEq := inferInstance
  toDecidableLT a b := inferInstanceAs (Decidable (a.toFin < b.toFin))
  sup a b := ⟨a.toFin ⊔ b.toFin⟩
  le_sup_left a b := le_sup_left (a := a.toFin) (b := b.toFin)
  le_sup_right a b := le_sup_right (a := a.toFin) (b := b.toFin)
  sup_le _ _ _ h₁ h₂ := sup_le h₁ h₂
  inf a b := ⟨a.toFin ⊓ b.toFin⟩
  inf_le_left a b := inf_le_left (a := a.toFin) (b := b.toFin)
  inf_le_right a b := inf_le_right (a := a.toFin) (b := b.toFin)
  le_inf _ _ _ h₁ h₂ := le_inf h₁ h₂
  top := ⟨⊤⟩
  le_top a := le_top (a := a.toFin)
  bot := ⟨⊥⟩
  bot_le a := bot_le (a := a.toFin)
  sSup s := ⟨sSup (LukChain.toFin '' s)⟩
  isLUB_sSup s := by
    refine ⟨?_, ?_⟩
    · intro a ha
      exact le_sSup (Set.mem_image_of_mem LukChain.toFin ha)
    · intro b hb
      exact sSup_le (a := b.toFin) (s := LukChain.toFin '' s) fun x hx ↦ by
        rcases hx with ⟨a, ha, rfl⟩
        exact hb ha
  sInf s := ⟨sInf (LukChain.toFin '' s)⟩
  isGLB_sInf s := by
    refine ⟨?_, ?_⟩
    · intro a ha
      exact sInf_le (Set.mem_image_of_mem LukChain.toFin ha)
    · intro b hb
      exact le_sInf (a := b.toFin) (s := LukChain.toFin '' s) fun x hx ↦ by
        rcases hx with ⟨a, ha, rfl⟩
        exact hb ha
  himp a b := ⟨a.toFin ⇨ b.toFin⟩
  le_himp_iff a b c := le_himp_iff (a := a.toFin) (b := b.toFin) (c := c.toFin)
  compl a := ⟨a.toFinᶜ⟩
  himp_bot a := by
    apply LukChain.ext
    exact himp_bot (a := a.toFin)
  sdiff a b := ⟨a.toFin \ b.toFin⟩
  sdiff_le_iff a b c := sdiff_le_iff (a := a.toFin) (b := b.toFin) (c := c.toFin)
  hnot a := ⟨￢a.toFin⟩
  top_sdiff a := by
    apply LukChain.ext
    simp

end Order

/-- Order isomorphism between `LukChain n` and `Fin n`. -/
@[expose]
def toFinOrderIso (n : ℕ) [NeZero n] : LukChain n ≃o Fin n where
  toEquiv := equivFin n
  map_rel_iff' := Iff.rfl

section Order

variable {n : ℕ} [NeZero n]

@[simp]
theorem toFin_le_iff (a b : LukChain n) : a.toFin ≤ b.toFin ↔ a ≤ b := Iff.rfl

@[simp]
theorem toFin_lt_iff (a b : LukChain n) : a.toFin < b.toFin ↔ a < b := Iff.rfl

@[simp]
theorem toFin_bot : (⊥ : LukChain n).toFin = ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ := by
  ext
  change (⊥ : Fin n).val = 0
  rfl

@[simp]
theorem toFin_top :
    (⊤ : LukChain n).toFin =
      ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne n)) Nat.one_pos⟩ := by
  ext
  change (⊤ : Fin n).val = n - 1
  simp

theorem val_bot : (⊥ : LukChain n).toFin.val = 0 := by
  rw [toFin_bot]

theorem val_top : (⊤ : LukChain n).toFin.val = n - 1 := by
  rw [toFin_top]

@[simp]
theorem toFin_sup (a b : LukChain n) : (a ⊔ b).toFin = a.toFin ⊔ b.toFin := by rfl

@[simp]
theorem toFin_inf (a b : LukChain n) : (a ⊓ b).toFin = a.toFin ⊓ b.toFin := by rfl

theorem val_sup (a b : LukChain n) : (a ⊔ b).toFin.val = max a.toFin.val b.toFin.val := by rfl

theorem val_inf (a b : LukChain n) : (a ⊓ b).toFin.val = min a.toFin.val b.toFin.val := by rfl

theorem toFin_sSup (s : Set (LukChain n)) : (sSup s).toFin = sSup (LukChain.toFin '' s) := by rfl

theorem toFin_sInf (s : Set (LukChain n)) : (sInf s).toFin = sInf (LukChain.toFin '' s) := by rfl

theorem toFin_iSup {ι : Sort*} (f : ι → LukChain n) :
    (⨆ i, f i).toFin = ⨆ i, (f i).toFin :=
  (toFinOrderIso n).map_iSup f

theorem toFin_iInf {ι : Sort*} (f : ι → LukChain n) :
    (⨅ i, f i).toFin = ⨅ i, (f i).toFin :=
  (toFinOrderIso n).map_iInf f

theorem le_iff_val (a b : LukChain n) : a ≤ b ↔ a.toFin.val ≤ b.toFin.val := by rfl

theorem lt_iff_val (a b : LukChain n) : a < b ↔ a.toFin.val < b.toFin.val := by rfl

theorem bot_ne_top (hn : 2 ≤ n) : (⊥ : LukChain n) ≠ ⊤ := by
  intro h
  have hv := congrArg (fun x : LukChain n ↦ x.toFin.val) h
  rw [val_bot, val_top] at hv
  omega

theorem bot_lt_top (hn : 2 ≤ n) : (⊥ : LukChain n) < ⊤ :=
  lt_of_le_of_ne bot_le (bot_ne_top hn)

/-- Łukasiewicz residuated implication `a → b = min(1, 1 - a + b)` on `𝐋_n` (`main.tex:210`). -/
def imp (a b : LukChain n) : LukChain n :=
  ⟨⟨min (n - 1) ((n - 1) - a.toFin.val + b.toFin.val), by
    have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    omega⟩⟩

/-- Łukasiewicz negation `∼ a = 1 - a` on `𝐋_n` (`main.tex:210`). -/
def neg (a : LukChain n) : LukChain n :=
  ⟨⟨(n - 1) - a.toFin.val, by omega⟩⟩

/-- Łukasiewicz bi-implication `a ↔ b = (a → b) ∧ (b → a)` on `𝐋_n`. -/
def bimp (a b : LukChain n) : LukChain n :=
  ⟨min (a.imp b).toFin (b.imp a).toFin⟩

theorem val_imp (a b : LukChain n) :
    (a.imp b).toFin.val = min (n - 1) ((n - 1) - a.toFin.val + b.toFin.val) := by
  rfl

omit [NeZero n] in
theorem val_neg (a : LukChain n) :
    a.neg.toFin.val = (n - 1) - a.toFin.val := by
  rfl

theorem bimp_eq_inf (a b : LukChain n) : a.bimp b = a.imp b ⊓ b.imp a := by
  apply LukChain.ext
  rfl

theorem val_bimp (a b : LukChain n) :
    (a.bimp b).toFin.val = min (a.imp b).toFin.val (b.imp a).toFin.val := by
  rw [bimp_eq_inf, val_inf]

@[simp]
theorem odot_top (a : LukChain n) : a.odot ⊤ = a := by
  rw [eq_iff_val, val_odot, val_top]
  omega

@[simp]
theorem top_odot (a : LukChain n) : (⊤ : LukChain n).odot a = a := by
  rw [odot_comm, odot_top]

@[simp]
theorem odot_bot (a : LukChain n) : a.odot ⊥ = ⊥ := by
  rw [eq_iff_val, val_odot, val_bot]
  have ha := a.toFin.isLt
  omega

@[simp]
theorem bot_odot (a : LukChain n) : (⊥ : LukChain n).odot a = ⊥ := by
  rw [odot_comm, odot_bot]

theorem odot_le_left (a b : LukChain n) : a.odot b ≤ a := by
  rw [le_iff_val, val_odot]
  have hb := b.toFin.isLt
  omega

theorem odot_le_right (a b : LukChain n) : a.odot b ≤ b := by
  rw [odot_comm]
  exact odot_le_left b a

@[gcongr]
theorem odot_mono {a₁ a₂ b₁ b₂ : LukChain n} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₁.odot b₁ ≤ a₂.odot b₂ := by
  rw [le_iff_val] at ha hb ⊢
  simp only [val_odot]
  omega

/-- Residuation law for `(odot, imp)` (`main.tex:203`). -/
theorem odot_le_iff (a b c : LukChain n) : a.odot b ≤ c ↔ b ≤ a.imp c := by
  rw [le_iff_val, le_iff_val, val_odot, val_imp]
  have ha := a.toFin.isLt
  have hb := b.toFin.isLt
  omega

@[gcongr]
theorem imp_mono {a₁ a₂ b₁ b₂ : LukChain n} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    a₁.imp b₁ ≤ a₂.imp b₂ := by
  rw [le_iff_val] at ha hb ⊢
  simp only [val_imp]
  omega

theorem imp_eq_top_iff (a b : LukChain n) : a.imp b = ⊤ ↔ a ≤ b := by
  rw [eq_iff_val, le_iff_val, val_imp, val_top]
  have ha := a.toFin.isLt
  have hb := b.toFin.isLt
  omega

theorem bimp_eq_top_iff (a b : LukChain n) : a.bimp b = ⊤ ↔ a = b := by
  rw [bimp_eq_inf]
  constructor
  · intro h
    have h1 : a.imp b = ⊤ := eq_top_iff.mpr (le_trans (le_of_eq h.symm) inf_le_left)
    have h2 : b.imp a = ⊤ := eq_top_iff.mpr (le_trans (le_of_eq h.symm) inf_le_right)
    exact le_antisymm ((imp_eq_top_iff a b).mp h1) ((imp_eq_top_iff b a).mp h2)
  · rintro rfl
    rw [inf_idem, imp_eq_top_iff]

@[simp]
theorem imp_self (a : LukChain n) : a.imp a = ⊤ :=
  (imp_eq_top_iff a a).mpr le_rfl

@[simp]
theorem top_imp (a : LukChain n) : (⊤ : LukChain n).imp a = a := by
  rw [eq_iff_val, val_imp, val_top]
  have ha := a.toFin.isLt
  omega

@[simp]
theorem imp_top (a : LukChain n) : a.imp ⊤ = ⊤ :=
  (imp_eq_top_iff a ⊤).mpr le_top

@[simp]
theorem bot_imp (a : LukChain n) : (⊥ : LukChain n).imp a = ⊤ :=
  (imp_eq_top_iff ⊥ a).mpr bot_le

@[simp]
theorem imp_bot (a : LukChain n) : a.imp ⊥ = a.neg := by
  rw [eq_iff_val, val_imp, val_bot, val_neg]
  omega

omit [NeZero n] in
@[simp]
theorem neg_neg (a : LukChain n) : a.neg.neg = a := by
  rw [eq_iff_val, val_neg, val_neg]
  have ha := a.toFin.isLt
  omega

@[simp]
theorem neg_top : (⊤ : LukChain n).neg = ⊥ := by
  rw [eq_iff_val, val_neg, val_top, val_bot]
  omega

@[simp]
theorem neg_bot : (⊥ : LukChain n).neg = ⊤ := by
  rw [eq_iff_val, val_neg, val_bot, val_top]
  omega

theorem imp_neg_neg (a b : LukChain n) : b.neg.imp a.neg = a.imp b := by
  rw [eq_iff_val]
  simp only [val_imp, val_neg]
  have ha := a.toFin.isLt
  have hb := b.toFin.isLt
  omega

/-- Prelinearity axiom `(a → b) ∨ (b → a) = 1` (`main.tex:204`). -/
theorem prelinearity (a b : LukChain n) : a.imp b ⊔ b.imp a = ⊤ := by
  rcases le_total a b with h | h
  · rw [(imp_eq_top_iff a b).mpr h, top_sup_eq]
  · rw [(imp_eq_top_iff b a).mpr h, sup_top_eq]

/-- Divisibility identity `a ∧ b = a ⊙ (a → b)` (`main.tex:205, 211`). -/
theorem inf_eq_odot_imp (a b : LukChain n) : a ⊓ b = a.odot (a.imp b) := by
  rw [eq_iff_val, val_inf, val_odot, val_imp]
  have ha := a.toFin.isLt
  have hb := b.toFin.isLt
  omega

/-- Join-implication identity `a ∨ b = (a → b) → b` (`main.tex:211`). -/
theorem sup_eq_imp_imp (a b : LukChain n) : a ⊔ b = (a.imp b).imp b := by
  rw [eq_iff_val, val_sup, val_imp, val_imp]
  have ha := a.toFin.isLt
  have hb := b.toFin.isLt
  omega

theorem imp_odot (a b c : LukChain n) : (a.odot b).imp c = a.imp (b.imp c) := by
  apply le_antisymm
  · rw [← odot_le_iff, ← odot_le_iff]
    calc b.odot (a.odot ((a.odot b).imp c))
        = (a.odot b).odot ((a.odot b).imp c) := by
          rw [← odot_assoc, odot_comm b a]
      _ ≤ c := (odot_le_iff _ _ _).mpr le_rfl
  · rw [← odot_le_iff]
    have h1 : a.odot (a.imp (b.imp c)) ≤ b.imp c := (odot_le_iff _ _ _).mpr le_rfl
    have h2 : b.odot (a.odot (a.imp (b.imp c))) ≤ c := (odot_le_iff _ _ _).mpr h1
    calc (a.odot b).odot (a.imp (b.imp c))
        = b.odot (a.odot (a.imp (b.imp c))) := by
          rw [odot_comm a b, odot_assoc]
      _ ≤ c := h2

theorem imp_imp_comm (a b c : LukChain n) : a.imp (b.imp c) = b.imp (a.imp c) := by
  rw [← imp_odot, odot_comm, imp_odot]

theorem odot_iSup {ι : Sort*} (a : LukChain n) (f : ι → LukChain n) :
    a.odot (⨆ i, f i) = ⨆ i, a.odot (f i) := by
  apply le_antisymm
  · rw [odot_le_iff]
    refine iSup_le fun i ↦ ?_
    rw [← odot_le_iff]
    exact le_iSup (fun j ↦ a.odot (f j)) i
  · exact iSup_le fun i ↦ odot_mono le_rfl (le_iSup f i)

theorem iSup_odot {ι : Sort*} (f : ι → LukChain n) (a : LukChain n) :
    (⨆ i, f i).odot a = ⨆ i, (f i).odot a := by
  simp_rw [odot_comm _ a]
  exact odot_iSup a f

theorem odot_sup (a b c : LukChain n) : a.odot (b ⊔ c) = a.odot b ⊔ a.odot c := by
  apply le_antisymm
  · rw [odot_le_iff]
    exact sup_le ((odot_le_iff _ _ _).mp le_sup_left) ((odot_le_iff _ _ _).mp le_sup_right)
  · exact sup_le (odot_mono le_rfl le_sup_left) (odot_mono le_rfl le_sup_right)

theorem sup_odot (a b c : LukChain n) : (a ⊔ b).odot c = a.odot c ⊔ b.odot c := by
  rw [odot_comm, odot_sup, odot_comm c a, odot_comm c b]

theorem imp_iInf {ι : Sort*} (a : LukChain n) (f : ι → LukChain n) :
    a.imp (⨅ i, f i) = ⨅ i, a.imp (f i) := by
  apply le_antisymm
  · exact le_iInf fun i ↦ imp_mono le_rfl (iInf_le f i)
  · rw [← odot_le_iff]
    refine le_iInf fun i ↦ ?_
    rw [odot_le_iff]
    exact iInf_le (fun j ↦ a.imp (f j)) i

theorem iSup_imp {ι : Sort*} (f : ι → LukChain n) (a : LukChain n) :
    (⨆ i, f i).imp a = ⨅ i, (f i).imp a := by
  apply le_antisymm
  · exact le_iInf fun i ↦ imp_mono (le_iSup f i) le_rfl
  · rw [← odot_le_iff, iSup_odot]
    refine iSup_le fun i ↦ ?_
    rw [odot_le_iff]
    exact iInf_le (fun j ↦ (f j).imp a) i

theorem imp_inf (a b c : LukChain n) : a.imp (b ⊓ c) = a.imp b ⊓ a.imp c := by
  apply le_antisymm
  · exact le_inf (imp_mono le_rfl inf_le_left) (imp_mono le_rfl inf_le_right)
  · rw [← odot_le_iff]
    exact le_inf ((odot_le_iff _ _ _).mpr inf_le_left) ((odot_le_iff _ _ _).mpr inf_le_right)

theorem sup_imp (a b c : LukChain n) : (a ⊔ b).imp c = a.imp c ⊓ b.imp c := by
  apply le_antisymm
  · exact le_inf (imp_mono le_sup_left le_rfl) (imp_mono le_sup_right le_rfl)
  · rw [← odot_le_iff, sup_odot]
    exact sup_le ((odot_le_iff _ _ _).mpr inf_le_left) ((odot_le_iff _ _ _).mpr inf_le_right)

/-- Arbitrary-index Łukasiewicz t-norm product `⨀_{i} f i`, defined as the infimum of all
finite t-norm products `F.fold odot ⊤ f`. On finite index types this coincides with the
exact finite product; on infinite index types it equals `0` whenever infinitely many factors
are `< 1` (`main.tex:152`). -/
noncomputable def tProd {ι : Type*} (f : ι → LukChain n) : LukChain n :=
  ⨅ F : Finset ι, F.fold LukChain.odot ⊤ f

private theorem finset_fold_odot_union_disjoint {ι : Type*} [DecidableEq ι] (f : ι → LukChain n)
    {F G : Finset ι} (hdisj : Disjoint F G) :
    (F ∪ G).fold LukChain.odot ⊤ f =
      (F.fold LukChain.odot ⊤ f).odot (G.fold LukChain.odot ⊤ f) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj_s : Disjoint s G :=
      Finset.disjoint_of_subset_left (Finset.subset_insert a s) hdisj
    have haG : a ∉ G := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self a s)
    have ha_sG : a ∉ s ∪ G := by simp [ha, haG]
    rw [Finset.insert_union, Finset.fold_insert ha_sG, Finset.fold_insert ha, ih hdisj_s,
      odot_assoc]

private theorem finset_fold_odot_anti {ι : Type*} (f : ι → LukChain n) {F G : Finset ι}
    (hFG : F ⊆ G) : G.fold LukChain.odot ⊤ f ≤ F.fold LukChain.odot ⊤ f := by
  classical
  have hG : G = F ∪ (G \ F) := (Finset.union_sdiff_of_subset hFG).symm
  rw [hG, finset_fold_odot_union_disjoint f Finset.disjoint_sdiff]
  exact odot_le_left _ _

private theorem finset_fold_odot_mono {ι : Type*} {f g : ι → LukChain n} (h : ∀ i, f i ≤ g i)
    (F : Finset ι) : F.fold LukChain.odot ⊤ f ≤ F.fold LukChain.odot ⊤ g := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha, Finset.fold_insert ha]
    exact odot_mono (h a) ih

theorem tProd_le_finset {ι : Type*} (f : ι → LukChain n) (F : Finset ι) :
    tProd f ≤ F.fold LukChain.odot ⊤ f :=
  iInf_le (fun G : Finset ι ↦ G.fold LukChain.odot ⊤ f) F

theorem tProd_le_apply {ι : Type*} (f : ι → LukChain n) (i : ι) : tProd f ≤ f i := by
  have h := tProd_le_finset f {i}
  simpa using h

theorem tProd_mono {ι : Type*} {f g : ι → LukChain n} (h : ∀ i, f i ≤ g i) :
    tProd f ≤ tProd g :=
  iInf_mono fun F ↦ finset_fold_odot_mono h F

theorem tProd_eq_top_iff {ι : Type*} (f : ι → LukChain n) :
    tProd f = ⊤ ↔ ∀ i, f i = ⊤ := by
  constructor
  · intro h i
    exact eq_top_iff.mpr (h ▸ tProd_le_apply f i)
  · intro h
    refine eq_top_iff.mpr (le_iInf fun F ↦ ?_)
    classical
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.fold_insert ha, h a, top_odot]
      exact ih

theorem tProd_isEmpty {ι : Type*} [IsEmpty ι] (f : ι → LukChain n) : tProd f = ⊤ :=
  (tProd_eq_top_iff f).mpr fun i ↦ isEmptyElim i

theorem tProd_fintype_eq {ι : Type*} [Fintype ι] (f : ι → LukChain n) :
    tProd f = Finset.univ.fold LukChain.odot ⊤ f := by
  apply le_antisymm
  · exact tProd_le_finset f Finset.univ
  · exact le_iInf fun F ↦ finset_fold_odot_anti f (Finset.subset_univ F)

theorem exists_finset_tProd_eq {ι : Type*} (f : ι → LukChain n) :
    ∃ F : Finset ι, tProd f = F.fold LukChain.odot ⊤ f := by
  classical
  let S : Set (LukChain n) := Set.range (fun F : Finset ι ↦ F.fold LukChain.odot ⊤ f)
  have hne : S.Nonempty := ⟨⊤, ∅, by simp⟩
  let Sfin : Finset (LukChain n) := (Set.toFinite S).toFinset
  have hne' : Sfin.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, (Set.Finite.mem_toFinset _).mpr hx⟩
  let m := Sfin.min' hne'
  have hm_mem : m ∈ S := (Set.Finite.mem_toFinset _).mp (Finset.min'_mem Sfin hne')
  obtain ⟨F, hF⟩ := hm_mem
  have hF' : F.fold LukChain.odot ⊤ f = m := hF
  refine ⟨F, le_antisymm (tProd_le_finset f F) ?_⟩
  rw [hF']
  refine le_iInf fun G ↦ Finset.min'_le Sfin _ ?_
  exact (Set.Finite.mem_toFinset _).mpr ⟨G, rfl⟩

theorem tProd_eq_of_eq_top_of_ne {ι : Type*} (f : ι → LukChain n) (i₀ : ι)
    (h : ∀ i, i ≠ i₀ → f i = ⊤) : tProd f = f i₀ := by
  apply le_antisymm (tProd_le_apply f i₀)
  refine le_iInf fun F ↦ ?_
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.fold_insert ha]
    by_cases hai : a = i₀
    · subst hai
      have hs : ∀ G : Finset ι, a ∉ G → G.fold LukChain.odot ⊤ f = ⊤ := by
        intro G hGa
        induction G using Finset.induction_on with
        | empty => simp
        | @insert b t hb iht =>
          rw [Finset.fold_insert hb]
          have hne : b ≠ a := fun hba ↦ hGa (hba ▸ Finset.mem_insert_self b t)
          rw [h b hne, top_odot]
          exact iht (fun ha' ↦ hGa (Finset.mem_insert_of_mem ha'))
      rw [hs s ha, odot_top]
    · rw [h a hai, top_odot]
      exact ih

theorem odot_tProd {ι : Type*} (a : LukChain n) (f : ι → LukChain n) :
    a.odot (tProd f) = ⨅ F : Finset ι, a.odot (F.fold LukChain.odot ⊤ f) := by
  obtain ⟨F, hF⟩ := exists_finset_tProd_eq f
  apply le_antisymm
  · exact le_iInf fun G ↦ odot_mono le_rfl (tProd_le_finset f G)
  · rw [hF]
    exact iInf_le (fun G : Finset ι ↦ a.odot (G.fold LukChain.odot ⊤ f)) F

theorem tProd_pair {ι : Type*} (f : ι → LukChain n) (i j : ι) (hij : i ≠ j)
    (h : ∀ k, k ≠ i → k ≠ j → f k = ⊤) : tProd f = (f i).odot (f j) := by
  classical
  apply le_antisymm
  · have hle := tProd_le_finset f {i, j}
    rw [Finset.fold_insert (by simp [hij]), Finset.fold_singleton, odot_top] at hle
    exact hle
  · refine le_iInf fun F ↦ ?_
    have hsub : (F ∪ {i, j}).fold LukChain.odot ⊤ f ≤ F.fold LukChain.odot ⊤ f :=
      finset_fold_odot_anti f Finset.subset_union_left
    refine le_trans ?_ hsub
    have hrest : ∀ G : Finset ι, i ∉ G → j ∉ G → G.fold LukChain.odot ⊤ f = ⊤ := by
      intro G hi hj
      induction G using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.fold_insert ha]
        have hai : a ≠ i := fun h' ↦ hi (h' ▸ Finset.mem_insert_self a s)
        have haj : a ≠ j := fun h' ↦ hj (h' ▸ Finset.mem_insert_self a s)
        rw [h a hai haj, top_odot]
        exact ih (fun h' ↦ hi (Finset.mem_insert_of_mem h'))
          (fun h' ↦ hj (Finset.mem_insert_of_mem h'))
    have hsplit : F ∪ {i, j} = {i, j} ∪ ((F ∪ {i, j}) \ {i, j}) :=
      (Finset.union_sdiff_of_subset Finset.subset_union_right).symm
    have hi_not : i ∉ (F ∪ {i, j}) \ {i, j} := by simp
    have hj_not : j ∉ (F ∪ {i, j}) \ {i, j} := by simp
    rw [hsplit, finset_fold_odot_union_disjoint f Finset.disjoint_sdiff,
      hrest _ hi_not hj_not, odot_top, Finset.fold_insert (by simp [hij]),
      Finset.fold_singleton, odot_top]

theorem toRat_bot : (⊥ : LukChain n).toRat = 0 := by
  simp [toRat]

theorem toRat_top (hn : 2 ≤ n) : (⊤ : LukChain n).toRat = 1 := by
  unfold toRat
  rw [val_top]
  have hne : ((n - 1 : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast (show n - 1 ≠ 0 by omega)
  exact div_self hne

theorem toRat_le_iff (hn : 2 ≤ n) (a b : LukChain n) : a.toRat ≤ b.toRat ↔ a ≤ b := by
  unfold toRat
  have hpos : (0 : ℚ) < (n - 1 : ℕ) := by
    exact_mod_cast (show 0 < n - 1 by omega)
  rw [div_le_div_iff_of_pos_right hpos, le_iff_val]
  exact Nat.cast_le

theorem toRat_sup (hn : 2 ≤ n) (a b : LukChain n) :
    (a ⊔ b).toRat = max a.toRat b.toRat := by
  rcases le_total a b with h | h
  · rw [sup_eq_right.mpr h, max_eq_right ((toRat_le_iff hn a b).mpr h)]
  · rw [sup_eq_left.mpr h, max_eq_left ((toRat_le_iff hn b a).mpr h)]

theorem toRat_inf (hn : 2 ≤ n) (a b : LukChain n) :
    (a ⊓ b).toRat = min a.toRat b.toRat := by
  rcases le_total a b with h | h
  · rw [inf_eq_left.mpr h, min_eq_left ((toRat_le_iff hn a b).mpr h)]
  · rw [inf_eq_right.mpr h, min_eq_right ((toRat_le_iff hn b a).mpr h)]

omit [NeZero n] in
theorem toRat_odot (hn : 2 ≤ n) (a b : LukChain n) :
    (a.odot b).toRat = max 0 (a.toRat + b.toRat - 1) := by
  unfold toRat
  rw [val_odot]
  have hpos : (0 : ℚ) < (n - 1 : ℕ) := by
    exact_mod_cast (show 0 < n - 1 by omega)
  have hne : ((n - 1 : ℕ) : ℚ) ≠ 0 := ne_of_gt hpos
  by_cases h : n - 1 ≤ a.toFin.val + b.toFin.val
  · have hsub : ((a.toFin.val + b.toFin.val - (n - 1) : ℕ) : ℚ) =
        (a.toFin.val : ℚ) + (b.toFin.val : ℚ) - ((n - 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub h, Nat.cast_add]
    have hnonneg :
        0 ≤ (a.toFin.val : ℚ) / (n - 1 : ℕ) + (b.toFin.val : ℚ) / (n - 1 : ℕ) - 1 := by
      have h1 : ((n - 1 : ℕ) : ℚ) ≤ (a.toFin.val : ℚ) + (b.toFin.val : ℚ) := by
        exact_mod_cast h
      rw [sub_nonneg, ← add_div, le_div_iff₀ hpos, one_mul]
      exact h1
    rw [max_eq_right hnonneg, hsub]
    field_simp [hne]
  · have hzero : a.toFin.val + b.toFin.val - (n - 1) = 0 := by omega
    have hnonpos :
        (a.toFin.val : ℚ) / (n - 1 : ℕ) + (b.toFin.val : ℚ) / (n - 1 : ℕ) - 1 ≤ 0 := by
      have h1 : (a.toFin.val : ℚ) + (b.toFin.val : ℚ) ≤ ((n - 1 : ℕ) : ℚ) := by
        exact_mod_cast (show a.toFin.val + b.toFin.val ≤ n - 1 by omega)
      rw [sub_nonpos, ← add_div, div_le_iff₀ hpos, one_mul]
      exact h1
    rw [hzero, max_eq_left hnonpos, Nat.cast_zero, zero_div]

theorem toRat_imp (hn : 2 ≤ n) (a b : LukChain n) :
    (a.imp b).toRat = min 1 (1 - a.toRat + b.toRat) := by
  unfold toRat
  rw [val_imp]
  have hpos : (0 : ℚ) < (n - 1 : ℕ) := by
    exact_mod_cast (show 0 < n - 1 by omega)
  have hne : ((n - 1 : ℕ) : ℚ) ≠ 0 := ne_of_gt hpos
  have ha : a.toFin.val ≤ n - 1 := by have := a.toFin.isLt; omega
  by_cases h : a.toFin.val ≤ b.toFin.val
  · have hmin : min (n - 1) (n - 1 - a.toFin.val + b.toFin.val) = n - 1 := by omega
    have hge :
        1 ≤ 1 - (a.toFin.val : ℚ) / (n - 1 : ℕ) + (b.toFin.val : ℚ) / (n - 1 : ℕ) := by
      have h1 : (a.toFin.val : ℚ) ≤ (b.toFin.val : ℚ) := by exact_mod_cast h
      have hdiv : (a.toFin.val : ℚ) / (n - 1 : ℕ) ≤ (b.toFin.val : ℚ) / (n - 1 : ℕ) :=
        div_le_div_of_nonneg_right h1 (le_of_lt hpos)
      linarith
    rw [hmin, min_eq_left hge, div_self hne]
  · have hmin : min (n - 1) (n - 1 - a.toFin.val + b.toFin.val) =
        n - 1 - a.toFin.val + b.toFin.val := by omega
    have hle :
        1 - (a.toFin.val : ℚ) / (n - 1 : ℕ) + (b.toFin.val : ℚ) / (n - 1 : ℕ) ≤ 1 := by
      have h1 : (b.toFin.val : ℚ) ≤ (a.toFin.val : ℚ) := by
        exact_mod_cast (show b.toFin.val ≤ a.toFin.val by omega)
      have hdiv : (b.toFin.val : ℚ) / (n - 1 : ℕ) ≤ (a.toFin.val : ℚ) / (n - 1 : ℕ) :=
        div_le_div_of_nonneg_right h1 (le_of_lt hpos)
      linarith
    rw [hmin, min_eq_right hle, Nat.cast_add, Nat.cast_sub ha]
    field_simp [hne]

omit [NeZero n] in
theorem toRat_neg (hn : 2 ≤ n) (a : LukChain n) : a.neg.toRat = 1 - a.toRat := by
  unfold toRat
  rw [val_neg]
  have hpos : (0 : ℚ) < (n - 1 : ℕ) := by
    exact_mod_cast (show 0 < n - 1 by omega)
  have hne : ((n - 1 : ℕ) : ℚ) ≠ 0 := ne_of_gt hpos
  have ha : a.toFin.val ≤ n - 1 := by have := a.toFin.isLt; omega
  rw [Nat.cast_sub ha]
  field_simp [hne]

end Order

end LukChain

/-- Abstract finite MV-chain (`main.tex:197-207`), using the standard lattice order
`a ≤ b ↔ a ⊓ b = a ↔ a ⊔ b = b` (correcting the swapped order equality in `main.tex:202`). -/
@[ext]
structure FiniteMVChain (A : Type*) [Fintype A] where
  /-- Linear order of the finite MV-chain. -/
  linearOrder : LinearOrder A
  /-- Bounded order (`0 = ⊥`, `1 = ⊤`) of the finite MV-chain. -/
  boundedOrder : @BoundedOrder A linearOrder.toLE
  /-- Residuated monoid operation `⊙`. -/
  odot : A → A → A
  /-- Residuated implication `→`. -/
  imp : A → A → A
  /-- Commutativity of `⊙`. -/
  odot_comm : ∀ a b, odot a b = odot b a
  /-- Associativity of `⊙`. -/
  odot_assoc : ∀ a b c, odot (odot a b) c = odot a (odot b c)
  /-- Right identity `a ⊙ 1 = a`. -/
  odot_top : ∀ a, odot a boundedOrder.top = a
  /-- Residuation: `a ⊙ b ≤ c ↔ b ≤ a → c`. -/
  odot_le_iff : ∀ a b c,
    linearOrder.le (odot a b) c ↔ linearOrder.le b (imp a c)
  /-- Prelinearity: `(a → b) ∨ (b → a) = 1`. -/
  prelinearity : ∀ a b,
    linearOrder.max (imp a b) (imp b a) = boundedOrder.top
  /-- Divisibility: `a ∧ b = a ⊙ (a → b)`. -/
  inf_eq_odot_imp : ∀ a b,
    linearOrder.min a b = odot a (imp a b)
  /-- Involution of negation `¬a := a → 0`. -/
  neg_neg : ∀ a, imp (imp a boundedOrder.bot) boundedOrder.bot = a

/-- Isomorphism between an abstract `FiniteMVChain A` and the concrete MV-chain `LukChain n`. -/
@[ext]
structure MVChainIso {A : Type*} [Fintype A] (M : FiniteMVChain A) (n : ℕ) [NeZero n] where
  /-- Underlying bijection `A ≃ LukChain n`. -/
  toEquiv : A ≃ LukChain n
  /-- Preservation of the total order. -/
  map_le_iff : ∀ a b, toEquiv a ≤ toEquiv b ↔ M.linearOrder.le a b
  /-- Preservation of `⊙`. -/
  map_odot : ∀ a b, toEquiv (M.odot a b) = (toEquiv a).odot (toEquiv b)
  /-- Preservation of `→`. -/
  map_imp : ∀ a b, toEquiv (M.imp a b) = (toEquiv a).imp (toEquiv b)
  /-- Preservation of `0 = ⊥`. -/
  map_bot : toEquiv M.boundedOrder.bot = ⊥
  /-- Preservation of `1 = ⊤`. -/
  map_top : toEquiv M.boundedOrder.top = ⊤

/-- Representation theorem for finite MV-chains (Cignoli–D'Ottaviano–Mundici 2013, Corollary 3.5.4;
cited at `main.tex:208`): every finite MV-chain `M` of cardinality `n ≥ 1` is order- and
operation-isomorphic to the concrete Łukasiewicz chain `LukChain n`. -/
theorem finiteMVChain_iso_lukChain {A : Type*} [Fintype A] (M : FiniteMVChain A)
    {n : ℕ} [NeZero n] (hcard : Fintype.card A = n) :
    Nonempty (MVChainIso M n) := by
  let _ : LinearOrder A := M.linearOrder
  let _ : BoundedOrder A := M.boundedOrder
  have hpos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have himp_top_iff : ∀ a b : A, M.imp a b = ⊤ ↔ a ≤ b := fun a b ↦ by
    constructor
    · intro h
      have h1 : ⊤ ≤ M.imp a b := le_of_eq h.symm
      have h2 := (M.odot_le_iff a ⊤ b).mpr h1
      rwa [M.odot_top] at h2
    · intro h
      apply le_antisymm le_top
      rw [← M.odot_le_iff, M.odot_top]
      exact h
  have hodot_mono : ∀ {a₁ a₂ b₁ b₂ : A}, a₁ ≤ a₂ → b₁ ≤ b₂ → M.odot a₁ b₁ ≤ M.odot a₂ b₂ := by
    intro a₁ a₂ b₁ b₂ ha hb
    have h1 : M.odot a₁ b₁ ≤ M.odot a₁ b₂ := by
      rw [M.odot_le_iff]
      exact le_trans hb ((M.odot_le_iff a₁ b₂ (M.odot a₁ b₂)).mp le_rfl)
    have h2 : M.odot a₁ b₂ ≤ M.odot a₂ b₂ := by
      rw [M.odot_comm a₁ b₂, M.odot_comm a₂ b₂, M.odot_le_iff]
      exact le_trans ha ((M.odot_le_iff b₂ a₂ (M.odot b₂ a₂)).mp le_rfl)
    exact le_trans h1 h2
  have himp_mono_right : ∀ {a b₁ b₂ : A}, b₁ ≤ b₂ → M.imp a b₁ ≤ M.imp a b₂ := by
    intro a b₁ b₂ hb
    rw [← M.odot_le_iff]
    exact le_trans ((M.odot_le_iff a (M.imp a b₁) b₁).mpr le_rfl) hb
  have himp_anti_left : ∀ {a₁ a₂ b : A}, a₁ ≤ a₂ → M.imp a₂ b ≤ M.imp a₁ b := by
    intro a₁ a₂ b ha
    rw [← M.odot_le_iff]
    exact le_trans (hodot_mono ha le_rfl) ((M.odot_le_iff a₂ (M.imp a₂ b) b).mpr le_rfl)
  have hodot_le_left : ∀ a b : A, M.odot a b ≤ a := fun a b ↦ by
    calc M.odot a b ≤ M.odot a ⊤ := hodot_mono le_rfl le_top
      _ = a := M.odot_top a
  let neg : A → A := fun a ↦ M.imp a ⊥
  have hneg_neg : ∀ a : A, neg (neg a) = a := M.neg_neg
  have himp_odot : ∀ a b c : A, M.imp (M.odot a b) c = M.imp a (M.imp b c) := fun a b c ↦ by
    apply le_antisymm
    · rw [← M.odot_le_iff, ← M.odot_le_iff]
      calc M.odot b (M.odot a (M.imp (M.odot a b) c))
          = M.odot (M.odot a b) (M.imp (M.odot a b) c) := by
            rw [← M.odot_assoc, M.odot_comm b a]
        _ ≤ c := (M.odot_le_iff _ _ _).mpr le_rfl
    · rw [← M.odot_le_iff]
      have h1 : M.odot a (M.imp a (M.imp b c)) ≤ M.imp b c := (M.odot_le_iff _ _ _).mpr le_rfl
      have h2 : M.odot b (M.odot a (M.imp a (M.imp b c))) ≤ c := (M.odot_le_iff _ _ _).mpr h1
      calc M.odot (M.odot a b) (M.imp a (M.imp b c))
          = M.odot b (M.odot a (M.imp a (M.imp b c))) := by
            rw [M.odot_comm a b, M.odot_assoc]
        _ ≤ c := h2
  have hneg_odot : ∀ a b : A, neg (M.odot a b) = M.imp a (neg b) := fun a b ↦
    himp_odot a b ⊥
  have hodot_eq_neg : ∀ a b : A, M.odot a b = neg (M.imp a (neg b)) := fun a b ↦ by
    rw [← hneg_odot, hneg_neg]
  have hneg_le_iff : ∀ a b : A, neg b ≤ neg a ↔ a ≤ b := fun a b ↦ by
    constructor
    · intro h
      have h' := himp_anti_left (b := ⊥) h
      simpa [neg, hneg_neg] using h'
    · intro h
      exact himp_anti_left h
  let eFin : A ≃o Fin n := (Fintype.orderIsoFinOfCardEq A hcard).symm
  have htop_val : (eFin ⊤).val = n - 1 := by
    let lastFin : Fin n := ⟨n - 1, Nat.sub_lt hpos Nat.one_pos⟩
    have hle : lastFin ≤ eFin ⊤ := by
      rw [← eFin.apply_symm_apply lastFin, eFin.le_iff_le]
      exact le_top
    have hv : n - 1 ≤ (eFin ⊤).val := hle
    omega
  have hbot_val : (eFin ⊥).val = 0 := by
    let zeroFin : Fin n := ⟨0, hpos⟩
    have hle : eFin ⊥ ≤ zeroFin := by
      rw [← eFin.apply_symm_apply zeroFin, eFin.le_iff_le]
      exact bot_le
    exact Nat.eq_zero_of_le_zero hle
  have hneg_val : ∀ a : A, (eFin (neg a)).val = (n - 1) - (eFin a).val := by
    let revA : (Fin n)ᵒᵈ ≃o Fin n :=
      { toFun := fun i ↦ eFin (neg (eFin.symm (OrderDual.ofDual i)))
        invFun := fun j ↦ OrderDual.toDual (eFin (neg (eFin.symm j)))
        left_inv := fun i ↦ by
          change OrderDual.toDual (eFin (neg (eFin.symm (eFin (neg (eFin.symm _)))))) = i
          rw [eFin.symm_apply_apply, hneg_neg, eFin.apply_symm_apply]
          rfl
        right_inv := fun j ↦ by
          change eFin (neg (eFin.symm (eFin (neg (eFin.symm j))))) = j
          rw [eFin.symm_apply_apply, hneg_neg, eFin.apply_symm_apply]
        map_rel_iff' := by
          intro i j
          change eFin (neg (eFin.symm (OrderDual.ofDual i))) ≤
              eFin (neg (eFin.symm (OrderDual.ofDual j))) ↔
            OrderDual.ofDual j ≤ OrderDual.ofDual i
          rw [eFin.le_iff_le, hneg_le_iff, eFin.symm.le_iff_le] }
    let iso : Fin n ≃o Fin n := Fin.revOrderIso.symm.trans revA
    intro a
    have h1 := Fin.coe_orderIso_apply iso (Fin.rev (eFin a))
    have h2 : iso (Fin.rev (eFin a)) = eFin (neg a) := by
      change revA (Fin.revOrderIso.symm (Fin.rev (eFin a))) = eFin (neg a)
      have hrev : Fin.revOrderIso.symm (Fin.rev (eFin a)) = OrderDual.toDual (eFin a) := by
        apply Fin.revOrderIso.injective
        rw [OrderIso.apply_symm_apply]
        rfl
      rw [hrev]
      change eFin (neg (eFin.symm (eFin a))) = eFin (neg a)
      rw [eFin.symm_apply_apply]
    rw [h2] at h1
    have hrv : (Fin.rev (eFin a)).val = n - ((eFin a).val + 1) := Fin.val_rev (eFin a)
    omega
  have himp_val : ∀ a b : A,
      (eFin (M.imp a b)).val = min (n - 1) ((n - 1) - (eFin a).val + (eFin b).val) := by
    intro a b
    by_cases hab : a ≤ b
    · have htop : M.imp a b = ⊤ := (himp_top_iff a b).mpr hab
      have hab_val : (eFin a).val ≤ (eFin b).val := (eFin.le_iff_le).mpr hab
      rw [htop, htop_val]
      omega
    · have hba : b ≤ a := le_of_not_ge hab
      have hba_val : (eFin b).val ≤ (eFin a).val := (eFin.le_iff_le).mpr hba
      let m := (eFin a).val + 1
      have hm_le : m ≤ n := (eFin a).isLt
      have hneg_a_val : (eFin (neg a)).val = n - 1 - (eFin a).val := hneg_val a
      have hfwd_ge : ∀ k : Fin m, (n - 1) - (eFin a).val ≤
          (eFin (M.imp a (eFin.symm ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm_le⟩))).val := by
        intro k
        rw [← hneg_a_val]
        exact (eFin.le_iff_le).mpr (himp_mono_right bot_le)
      let fwd : Fin m → Fin m := fun k ↦
        ⟨(eFin (M.imp a (eFin.symm ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm_le⟩))).val -
          ((n - 1) - (eFin a).val), by
          have hlt :=
            (eFin (M.imp a (eFin.symm ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm_le⟩))).isLt
          have hge := hfwd_ge k
          omega⟩
      have hbwd_le : ∀ j : Fin m,
          (eFin (M.odot a (eFin.symm ⟨(n - 1) - (eFin a).val + j.val, by omega⟩))).val < m := by
        intro j
        have hle : M.odot a (eFin.symm ⟨(n - 1) - (eFin a).val + j.val, by omega⟩) ≤ a :=
          hodot_le_left _ _
        have hle' :
            (eFin (M.odot a (eFin.symm ⟨(n - 1) - (eFin a).val + j.val, by omega⟩))).val ≤
            (eFin a).val := (eFin.le_iff_le).mpr hle
        omega
      let bwd : Fin m → Fin m := fun j ↦
        ⟨(eFin (M.odot a (eFin.symm ⟨(n - 1) - (eFin a).val + j.val, by omega⟩))).val,
          hbwd_le j⟩
      have hleft : ∀ k : Fin m, bwd (fwd k) = k := by
        intro k
        ext
        have hge := hfwd_ge k
        have hidx : (⟨(n - 1) - (eFin a).val + (fwd k).val, by omega⟩ : Fin n) =
            eFin (M.imp a (eFin.symm ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm_le⟩)) := by
          ext
          change (n - 1) - (eFin a).val +
            ((eFin (M.imp a (eFin.symm ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm_le⟩))).val -
              ((n - 1) - (eFin a).val)) = _
          omega
        change (eFin (M.odot a (eFin.symm ⟨(n - 1) - (eFin a).val + (fwd k).val, _⟩))).val = k.val
        rw [hidx, eFin.symm_apply_apply]
        have hk_le_a : eFin.symm ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm_le⟩ ≤ a := by
          rw [← eFin.le_iff_le, eFin.apply_symm_apply]
          change k.val ≤ (eFin a).val
          omega
        have hdiv : M.odot a (M.imp a (eFin.symm ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm_le⟩)) =
            eFin.symm ⟨k.val, Nat.lt_of_lt_of_le k.isLt hm_le⟩ := by
          rw [← M.inf_eq_odot_imp, min_eq_right hk_le_a]
        rw [hdiv, eFin.apply_symm_apply]
      have hright : ∀ j : Fin m, fwd (bwd j) = j := by
        intro j
        ext
        let w : A := eFin.symm ⟨(n - 1) - (eFin a).val + j.val, by omega⟩
        have hneg_a_le_w : neg a ≤ w := by
          rw [← eFin.le_iff_le]
          change (eFin (neg a)).val ≤ (eFin w).val
          rw [hneg_a_val, eFin.apply_symm_apply]
          change n - 1 - (eFin a).val ≤ n - 1 - (eFin a).val + j.val
          omega
        have hneg_w_le_a : neg w ≤ a := by
          have h := (hneg_le_iff (neg w) a).mp
          rw [hneg_neg] at h
          exact h hneg_a_le_w
        have hdiv : M.imp a (M.odot a w) = w := by
          have h1 : neg w = M.odot a (neg (M.odot a w)) := by
            rw [hneg_odot, ← M.inf_eq_odot_imp, min_eq_right hneg_w_le_a]
          have h2 : M.imp a (M.odot a w) = neg (M.odot a (neg (M.odot a w))) := by
            rw [hneg_odot, hneg_neg]
          rw [h2, ← h1, hneg_neg]
        have hidx : (⟨(bwd j).val, Nat.lt_of_lt_of_le (bwd j).isLt hm_le⟩ : Fin n) =
            eFin (M.odot a w) := by
          ext; rfl
        change (eFin (M.imp a (eFin.symm ⟨(bwd j).val, _⟩))).val - ((n - 1) - (eFin a).val) = j.val
        rw [hidx, eFin.symm_apply_apply, hdiv, eFin.apply_symm_apply]
        change ((n - 1) - (eFin a).val + j.val) - ((n - 1) - (eFin a).val) = j.val
        omega
      let isoM : Fin m ≃o Fin m :=
        { toFun := fwd
          invFun := bwd
          left_inv := hleft
          right_inv := hright
          map_rel_iff' := by
            intro k₁ k₂
            constructor
            · intro h
              have hle :
                  (eFin (M.imp a (eFin.symm ⟨k₁.val, Nat.lt_of_lt_of_le k₁.isLt hm_le⟩))).val ≤
                  (eFin (M.imp a (eFin.symm ⟨k₂.val, Nat.lt_of_lt_of_le k₂.isLt hm_le⟩))).val := by
                have h1 := hfwd_ge k₁
                have h2 := hfwd_ge k₂
                have h' : (fwd k₁).val ≤ (fwd k₂).val := h
                change _ - _ ≤ _ - _ at h'
                omega
              have hleA : M.imp a (eFin.symm ⟨k₁.val, Nat.lt_of_lt_of_le k₁.isLt hm_le⟩) ≤
                  M.imp a (eFin.symm ⟨k₂.val, Nat.lt_of_lt_of_le k₂.isLt hm_le⟩) :=
                (eFin.le_iff_le).mp hle
              have hdiv₁ : M.odot a (M.imp a (eFin.symm ⟨k₁.val,
                  Nat.lt_of_lt_of_le k₁.isLt hm_le⟩)) =
                  eFin.symm ⟨k₁.val, Nat.lt_of_lt_of_le k₁.isLt hm_le⟩ := by
                rw [← M.inf_eq_odot_imp, min_eq_right]
                rw [← eFin.le_iff_le, eFin.apply_symm_apply]
                change k₁.val ≤ (eFin a).val; omega
              have hdiv₂ : M.odot a (M.imp a (eFin.symm ⟨k₂.val,
                  Nat.lt_of_lt_of_le k₂.isLt hm_le⟩)) =
                  eFin.symm ⟨k₂.val, Nat.lt_of_lt_of_le k₂.isLt hm_le⟩ := by
                rw [← M.inf_eq_odot_imp, min_eq_right]
                rw [← eFin.le_iff_le, eFin.apply_symm_apply]
                change k₂.val ≤ (eFin a).val; omega
              have hle' := hodot_mono (a₁ := a) (a₂ := a) le_rfl hleA
              rw [hdiv₁, hdiv₂] at hle'
              have hleFin := (eFin.le_iff_le).mpr hle'
              rw [eFin.apply_symm_apply, eFin.apply_symm_apply] at hleFin
              exact hleFin
            · intro h
              have hleA : eFin.symm ⟨k₁.val, Nat.lt_of_lt_of_le k₁.isLt hm_le⟩ ≤
                  eFin.symm ⟨k₂.val, Nat.lt_of_lt_of_le k₂.isLt hm_le⟩ := by
                rw [← eFin.le_iff_le, eFin.apply_symm_apply, eFin.apply_symm_apply]
                exact h
              have hle :
                  (eFin (M.imp a (eFin.symm ⟨k₁.val, Nat.lt_of_lt_of_le k₁.isLt hm_le⟩))).val ≤
                  (eFin (M.imp a (eFin.symm ⟨k₂.val, Nat.lt_of_lt_of_le k₂.isLt hm_le⟩))).val :=
                (eFin.le_iff_le).mpr (himp_mono_right hleA)
              change (fwd k₁).val ≤ (fwd k₂).val
              change _ - _ ≤ _ - _
              omega }
      let kb : Fin m := ⟨(eFin b).val, by omega⟩
      have hkb_eq := Fin.coe_orderIso_apply isoM kb
      have hidx_b : (⟨kb.val, Nat.lt_of_lt_of_le kb.isLt hm_le⟩ : Fin n) = eFin b := by
        ext; rfl
      have hge_b := hfwd_ge kb
      rw [hidx_b, eFin.symm_apply_apply] at hge_b
      have hval_b : (eFin (M.imp a b)).val - ((n - 1) - (eFin a).val) = (eFin b).val := by
        have h' : (fwd kb).val = kb.val := hkb_eq
        simpa [fwd, hidx_b] using h'
      omega
  let toLuk : A ≃ LukChain n := eFin.toEquiv.trans (LukChain.equivFin n).symm
  refine ⟨{
    toEquiv := toLuk
    map_le_iff := fun a b ↦ by
      change eFin a ≤ eFin b ↔ a ≤ b
      exact eFin.le_iff_le
    map_odot := fun a b ↦ by
      rw [LukChain.eq_iff_val, LukChain.val_odot]
      change (eFin (M.odot a b)).val = (eFin a).val + (eFin b).val - (n - 1)
      rw [hodot_eq_neg, hneg_val, himp_val, hneg_val]
      have ha := (eFin a).isLt
      have hb := (eFin b).isLt
      omega
    map_imp := fun a b ↦ by
      rw [LukChain.eq_iff_val, LukChain.val_imp]
      exact himp_val a b
    map_bot := by
      rw [LukChain.eq_iff_val, LukChain.val_bot]
      exact hbot_val
    map_top := by
      rw [LukChain.eq_iff_val, LukChain.val_top]
      exact htop_val }⟩

end

end Papers.arxiv_2501_09285
