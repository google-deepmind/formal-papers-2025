module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.LaplaceInversion

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.Ring

/-!
# Worked Spin-3 Effective Laplace Inversion Example (`\label{exlong}`)

Formalizes Example `\label{exlong}` (`gft2.tex:1271--1336`, $D = 6$, $\lambda = 2$, spin $3$)
of `arXiv:2504.05850v2` (`gft2.tex`), verifying the explicit component formulas
`exampleLongF3`, `exampleLongF2`, `exampleLongF1`, and the full spin-$3$ regular solution
`exampleLongRegSol` (`\label{eqresultlong}`) against `spinBox`.

## Main declarations

* `exampleLongF3`, `exampleLongF3_def`, `exampleLongF2`, `exampleLongF2_def`,
  `exampleLongF1`, `exampleLongF1_def`.
* `exampleLongRegSol`, `exampleLongRegSol_def`, `exampleLong_verify`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`),
Section 8.2 (`\label{exlong}`, `\label{eqresultlong}`, lines 1271--1336).

## Formalization notes

None.
-/

public section

noncomputable section

open scoped BigOperators
open Complex Finset

namespace Papers.arxiv_2504_05850

/-- Example `\label{exlong}` (`gft2.tex:1271--1336`, $D=6$, $\lambda=2$, spin $3$). -/
def exampleLongF3 (z : ℂ) : ℂ := -(6 : ℂ)⁻¹ * ((z - 1) * (starRingEnd ℂ z - 1)) ^ (-3 : ℤ)

theorem exampleLongF3_def :
    exampleLongF3 = fun z ↦ -(6 : ℂ)⁻¹ * ((z - 1) * (starRingEnd ℂ z - 1)) ^ (-3 : ℤ) := (rfl)

/-- Component $F_2(z) = \frac{1}{6} ((z-1)(\bar z - 1))^{-3}$ in `\label{exlong}`
(`gft2.tex:1331`). -/
def exampleLongF2 (z : ℂ) : ℂ := (6 : ℂ)⁻¹ * ((z - 1) * (starRingEnd ℂ z - 1)) ^ (-3 : ℤ)

theorem exampleLongF2_def :
    exampleLongF2 = fun z ↦ (6 : ℂ)⁻¹ * ((z - 1) * (starRingEnd ℂ z - 1)) ^ (-3 : ℤ) := (rfl)

/-- Component $F_1(z) = -\frac{1}{24} ((z-1)(\bar z - 1))^{-2}$ in `\label{exlong}`
(`gft2.tex:1333`). -/
def exampleLongF1 (z : ℂ) : ℂ := -(24 : ℂ)⁻¹ * ((z - 1) * (starRingEnd ℂ z - 1)) ^ (-2 : ℤ)

theorem exampleLongF1_def :
    exampleLongF1 = fun z ↦ -(24 : ℂ)⁻¹ * ((z - 1) * (starRingEnd ℂ z - 1)) ^ (-2 : ℤ) := (rfl)

/-- Regular solution coefficients of `\label{eqresultlong}` (`gft2.tex:1331--1333`). -/
def exampleLongRegSol (π : PairPartition2 (Fin 3)) (z : ℂ) : ℂ :=
  let u := ((z - 1) * (starRingEnd ℂ z - 1)) ^ (-3 : ℤ)
  let v := ((z - 1) * (starRingEnd ℂ z - 1)) ^ (-2 : ℤ)
  if π.pairCount = 0 then
    if π.slot1Count = 3 then -(6 : ℂ)⁻¹ * u else if π.slot1Count = 2 then (6 : ℂ)⁻¹ * u
    else if π.slot1Count = 1 then -(6 : ℂ)⁻¹ * u else (6 : ℂ)⁻¹ * u
  else if π.slot1Count = 1 then -(24 : ℂ)⁻¹ * v else (24 : ℂ)⁻¹ * v

theorem exampleLongRegSol_def (π : PairPartition2 (Fin 3)) (z : ℂ) :
    exampleLongRegSol π z = (if π.pairCount = 0 then
      (if π.slot1Count = 3 then -(6 : ℂ)⁻¹ else if π.slot1Count = 2 then (6 : ℂ)⁻¹
      else if π.slot1Count = 1 then -(6 : ℂ)⁻¹ else (6 : ℂ)⁻¹) *
        ((z - 1) * (starRingEnd ℂ z - 1)) ^ (-3 : ℤ)
      else (if π.slot1Count = 1 then -(24 : ℂ)⁻¹ else (24 : ℂ)⁻¹) *
        ((z - 1) * (starRingEnd ℂ z - 1)) ^ (-2 : ℤ)) := by
  unfold exampleLongRegSol; split_ifs <;> ring

private lemma nonreal_sub_one_ne_zero {z : ℂ} (hz : z.im ≠ 0) : z - 1 ≠ 0 := fun h ↦ by
  have him : (z - 1).im = 0 := by rw [h, Complex.zero_im]
  simp only [Complex.sub_im, Complex.one_im, sub_zero] at him; exact hz him

private lemma nonreal_conj_sub_one_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    starRingEnd ℂ z - 1 ≠ 0 := fun h ↦ by
  have him : (starRingEnd ℂ z - 1).im = 0 := by rw [h, Complex.zero_im]
  simp only [Complex.sub_im, Complex.conj_im, Complex.one_im, sub_zero, neg_eq_zero] at him
  exact hz him

private lemma diffAt_zpow_sub_one (n : ℤ) {z : ℂ} (hz : z.im ≠ 0) :
    DifferentiableAt ℝ (fun w ↦ (w - 1) ^ n) z :=
  ((show HasDerivAt (fun w : ℂ ↦ (w - 1) ^ n) ((n : ℂ) * (z - 1) ^ (n - 1) * 1) z from by
    simpa only [Function.comp_def, id_eq] using
      (hasDerivAt_zpow n (z - 1) (Or.inl (nonreal_sub_one_ne_zero hz))).comp z
        ((hasDerivAt_id z).sub_const (1 : ℂ))).differentiableAt).restrictScalars ℝ

private lemma diffAt_zpow_conj_sub_one (n : ℤ) {z : ℂ} (hz : z.im ≠ 0) :
    DifferentiableAt ℝ (fun w ↦ (starRingEnd ℂ w - 1) ^ n) z :=
  ((show HasDerivAt (fun w : ℂ ↦ (w - 1) ^ n)
      ((n : ℂ) * (starRingEnd ℂ z - 1) ^ (n - 1) * 1) (starRingEnd ℂ z) from by
    simpa only [Function.comp_def, id_eq] using
      (hasDerivAt_zpow n (starRingEnd ℂ z - 1)
        (Or.inl (nonreal_conj_sub_one_ne_zero hz))).comp (starRingEnd ℂ z)
        ((hasDerivAt_id (starRingEnd ℂ z)).sub_const (1 : ℂ))).differentiableAt.restrictScalars
    ℝ).comp z Complex.conjCLE.differentiableAt

private lemma scalarBox_inv3 (c lam : ℂ) (k : ℤ) {z : ℂ} (hz : z.im ≠ 0) :
    scalarBox lam (fun w ↦ c * ((w - 1) * (starRingEnd ℂ w - 1)) ^ k) z =
      c * (k : ℂ) * ((k : ℂ) + lam) * ((z - 1) * (starRingEnd ℂ z - 1)) ^ (k - 1) := by
  have h := scalarBox_invPair_zpow lam k (s := (1 : ℝ)) hz
  simp only [Complex.ofReal_one] at h; rw [scalarBox_const_mul, h]; ring

private lemma deltaOp_one_inv3 (c : ℂ) (k : ℤ) {z : ℂ} (hz : z.im ≠ 0) :
    deltaOp 1 (fun w ↦ c * ((w - 1) * (starRingEnd ℂ w - 1)) ^ k) z =
      -c * (k : ℂ) * ((z - 1) * (starRingEnd ℂ z - 1)) ^ (k - 1) := by
  have h := deltaOp_one_invPair_zpow k (s := (1 : ℝ)) hz
  simp only [Complex.ofReal_one] at h; rw [deltaOp_const_mul, h]; ring

private lemma exampleLong_fin3_counts (π : PairPartition2 (Fin 3)) :
    (π.pairCount = 0 ∧ π.slot0Count + π.slot1Count = 3) ∨
      (π.pairCount = 1 ∧ π.slot0Count + π.slot1Count = 1) := by
  have h := π.two_mul_pairCount_add_slot0Count_add_slot1Count; rw [Fintype.card_fin] at h; omega

private def slot0ToSlot1 {I : Type*} [DecidableEq I] (π : PairPartition2 I) (x : I)
    (hx : π.slot x = some 0) : PairPartition2 I where
  pair := π.pair; pair_involutive := π.pair_involutive; slot y := if y = x then some 1 else π.slot y
  slot_isSome_iff y := by
    by_cases hy : y = x <;> simp [hy, π.pair_eq_self_of_slot_eq_some hx, π.slot_isSome_iff y]

private lemma slot1ToSlot0_slot0ToSlot1 {I : Type*} [DecidableEq I] (π : PairPartition2 I) (x : I)
    (hx : π.slot x = some 0) :
    slot1ToSlot0 (slot0ToSlot1 π x hx) x (by simp [slot0ToSlot1]) = π :=
  PairPartition2.ext (by simp [slot0ToSlot1]) (funext fun y ↦ by
    by_cases hy : y = x
    · subst hy; simp [hx]
    · rw [slot1ToSlot0_slot_of_ne _ _ hy]; simp [slot0ToSlot1, hy])

private lemma slot1Filter_eq_empty_of_pairCount_ne {I : Type*} [Fintype I] [DecidableEq I]
    {ρ π : PairPartition2 I} (hne : ρ.pairCount ≠ π.pairCount) :
    (Finset.univ.filter fun x : I ↦ ∃ hx : ρ.slot x = some 1, slot1ToSlot0 ρ x hx = π) = ∅ := by
  rw [Finset.filter_eq_empty_iff]; intro x _ ⟨_, htr⟩
  exact hne (by
    rw [← htr, PairPartition2.pairCount_def, PairPartition2.pairCount_def, slot1ToSlot0_pair])

private lemma z1Contract_fin3_coeff (c : PairPartition2 (Fin 3) → ℂ)
    (hc : ∀ ρ₁ ρ₂ : PairPartition2 (Fin 3),
      ρ₁.pairCount = ρ₂.pairCount → ρ₁.slot1Count = ρ₂.slot1Count → c ρ₁ = c ρ₂)
    (π : PairPartition2 (Fin 3)) :
    (π.slot0Count = 0 → (∑ ρ : PairPartition2 (Fin 3), ((Finset.univ.filter fun x : Fin 3 ↦
      ∃ hx : ρ.slot x = some 1, slot1ToSlot0 ρ x hx = π).card : ℂ) * c ρ) = 0) ∧
    (∀ (x₀ : Fin 3) (hx₀ : π.slot x₀ = some 0), (∑ ρ : PairPartition2 (Fin 3),
      ((Finset.univ.filter fun x : Fin 3 ↦
        ∃ hx : ρ.slot x = some 1, slot1ToSlot0 ρ x hx = π).card : ℂ) * c ρ) =
      (π.slot0Count : ℂ) * c (slot0ToSlot1 π x₀ hx₀)) := by
  constructor
  · intro h0; refine Finset.sum_eq_zero fun ρ _ ↦ ?_
    have he : (Finset.univ.filter fun x : Fin 3 ↦
        ∃ hx : ρ.slot x = some 1, slot1ToSlot0 ρ x hx = π) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x _ ⟨hx1, htr⟩ ↦ by
        have hx0 : π.slot x = some 0 := by rw [← htr]; exact slot1ToSlot0_slot_self ρ x hx1
        have hpos : 0 < π.slot0Count := by
          rw [PairPartition2.slot0Count_def]; exact Finset.card_pos.mpr ⟨x, by simp [hx0]⟩
        omega
    simp [he]
  · intro x₀ hx₀; let ρ₀ := slot0ToSlot1 π x₀ hx₀
    have hswap : (∑ ρ : PairPartition2 (Fin 3), ((Finset.univ.filter fun x : Fin 3 ↦
        ∃ hx : ρ.slot x = some 1, slot1ToSlot0 ρ x hx = π).card : ℂ) * c ρ) =
        ∑ x : Fin 3, ∑ ρ : PairPartition2 (Fin 3),
          (if ∃ hx : ρ.slot x = some 1, slot1ToSlot0 ρ x hx = π then c ρ else 0 : ℂ) := by
      simp only [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    have hinner : ∀ x : Fin 3, (∑ ρ : PairPartition2 (Fin 3),
        (if ∃ hx : ρ.slot x = some 1, slot1ToSlot0 ρ x hx = π then c ρ else 0 : ℂ)) =
        if π.slot x = some 0 then c ρ₀ else 0 := fun x ↦ by
      by_cases hx : π.slot x = some 0
      · rw [ite_eq_left hx]; let ρx := slot0ToSlot1 π x hx
        have hback := slot1ToSlot0_slot0ToSlot1 π x hx
        have hsum_single : (∑ ρ : PairPartition2 (Fin 3),
            (if ∃ hx : ρ.slot x = some 1, slot1ToSlot0 ρ x hx = π then c ρ else 0 : ℂ)) =
            (if ∃ hx : ρx.slot x = some 1, slot1ToSlot0 ρx x hx = π then c ρx else 0) :=
          Finset.sum_eq_single ρx (fun ρ _ hne ↦ ite_eq_right_iff.mpr fun ⟨hx1, htr⟩ ↦ by
            refine False.elim (hne (PairPartition2.ext
              (show ρ.pair = ρx.pair by
                have hp := congrArg PairPartition2.pair htr
                simpa [ρx, slot0ToSlot1] using hp)
              (funext fun y ↦ ?_)))
            by_cases hy : y = x
            · subst hy; simp [ρx, slot0ToSlot1, hx1]
            · have hy0 := congrArg (fun σ : PairPartition2 (Fin 3) ↦ σ.slot y) htr
              rw [slot1ToSlot0_slot_of_ne ρ hx1 hy] at hy0
              simp [ρx, slot0ToSlot1, hy, hy0])
            (fun hn ↦ False.elim (hn (mem_univ _)))
        rw [hsum_single, ite_eq_left_iff.mpr fun hn ↦
          False.elim (hn ⟨by simp [ρx, slot0ToSlot1], hback⟩)]
        refine hc ρx ρ₀ (by simp [ρx, ρ₀, PairPartition2.pairCount_def, slot0ToSlot1]) ?_
        have h1 := slot1Count_slot1ToSlot0 ρx x (by simp [ρx, slot0ToSlot1])
        have h0 := slot1Count_slot1ToSlot0 ρ₀ x₀ (by simp [ρ₀, slot0ToSlot1])
        rw [hback] at h1; rw [slot1ToSlot0_slot0ToSlot1 π x₀ hx₀] at h0; omega
      · rw [ite_eq_right hx]
        refine Finset.sum_eq_zero fun ρ _ ↦ ite_eq_right_iff.mpr fun ⟨hx1, htr⟩ ↦
          False.elim (hx (htr ▸ slot1ToSlot0_slot_self ρ x hx1))
    rw [hswap]
    simp only [hinner, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      PairPartition2.slot0Count_def]
    rfl

private lemma slot1_ge_two_of_pairSlot1 {I : Type*} [Fintype I] {ρ : PairPartition2 I}
    {p : I × I} (hxy : p.1 ≠ p.2) (hx : ρ.slot p.1 = some 1) (hy : ρ.slot p.2 = some 1) :
    2 ≤ ρ.slot1Count := by
  classical
  rw [PairPartition2.slot1Count_def]
  refine (Finset.card_pair hxy).symm.le.trans (Finset.card_le_card fun w hw ↦ ?_)
  rcases Finset.mem_insert.mp hw with rfl | hw
  · simp [hx]
  · rw [Finset.mem_singleton.mp hw]; simp [hy]

private lemma z2Laplacian_pair1_fin3 (c : PairPartition2 (Fin 3) → ℂ)
    (π : PairPartition2 (Fin 3)) (hp : π.pairCount = 1) :
    ∃ ρ₀ : PairPartition2 (Fin 3), ρ₀.pairCount = 0 ∧ ρ₀.slot1Count = π.slot1Count + 2 ∧
      (∑ ρ : PairPartition2 (Fin 3), ((Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
        ∃ (hxy : p.1 ≠ p.2) (hx : ρ.slot p.1 = some 1) (hy : ρ.slot p.2 = some 1),
          pairSlot1Indices ρ p.1 p.2 hxy hx hy = π).card : ℂ) * c ρ) = 2 * c ρ₀ := by
  have h2 : (Finset.univ.filter fun x : Fin 3 ↦ π.pair x ≠ x).card = 2 := by
    have := two_mul_pairCount_eq_card_ne π.involutive
    rw [← PairPartition2.pairCount_def] at this; omega
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp h2
  have ha_ne : π.pair a ≠ a :=
    (Finset.mem_filter.mp (hset.symm ▸ Finset.mem_insert_self a {b} :
      a ∈ Finset.univ.filter fun x ↦ π.pair x ≠ x)).2
  have hpa_mem : π.pair a ∈ Finset.univ.filter (fun x : Fin 3 ↦ π.pair x ≠ x) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h ↦ ha_ne (π.pair.injective h)⟩
  rw [hset] at hpa_mem
  have hpa : π.pair a = b :=
    Finset.mem_singleton.mp ((Finset.mem_insert.mp hpa_mem).resolve_left ha_ne)
  have hpb : π.pair b = a := by rw [← hpa, π.apply_apply]
  have hfix : ∀ w : Fin 3, w ≠ a → w ≠ b → π.pair w = w := fun w hwa hwb ↦ by
    by_contra hwn
    have hm : w ∈ Finset.univ.filter fun x : Fin 3 ↦ π.pair x ≠ x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwn⟩
    rw [hset] at hm
    rcases Finset.mem_insert.mp hm with rfl | h
    · exact hwa rfl
    · exact hwb (Finset.mem_singleton.mp h)
  let ρ₀ : PairPartition2 (Fin 3) :=
    { pair := 1, pair_involutive := fun _ ↦ rfl
      slot := fun w ↦ if w = a ∨ w = b then some 1 else π.slot w
      slot_isSome_iff := fun w ↦ by
        by_cases hwa : w = a <;> by_cases hwb : w = b <;>
          simp [hwa, hwb, π.slot_isSome_iff w, hfix w] }
  have hπa : π.slot a = none := (π.slot_eq_none_iff a).mpr (by rw [hpa]; exact hab.symm)
  have hπb : π.slot b = none := (π.slot_eq_none_iff b).mpr (by rw [hpb]; exact hab)
  have hρ₀_slot1 : ρ₀.slot1Count = π.slot1Count + 2 := by
    have hfilt : (Finset.univ.filter fun w : Fin 3 ↦ ρ₀.slot w = some 1) =
        insert a (insert b (Finset.univ.filter fun w : Fin 3 ↦ π.slot w = some 1)) := by
      ext w; by_cases hwa : w = a <;> by_cases hwb : w = b <;> simp [ρ₀, hwa, hwb]
    rw [PairPartition2.slot1Count_def, PairPartition2.slot1Count_def, hfilt,
      Finset.card_insert_of_notMem (by simp [hab, hπa]),
      Finset.card_insert_of_notMem (by simp [hπb])]
  refine ⟨ρ₀, by rw [PairPartition2.pairCount_def, pairCount_def]; simp [ρ₀], hρ₀_slot1, ?_⟩
  have hcard : ∀ ρ : PairPartition2 (Fin 3), ((Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
      ∃ (hxy : p.1 ≠ p.2) (hx : ρ.slot p.1 = some 1) (hy : ρ.slot p.2 = some 1),
        pairSlot1Indices ρ p.1 p.2 hxy hx hy = π).card : ℂ) * c ρ =
      if ρ = ρ₀ then 2 * c ρ₀ else 0 := fun ρ ↦ by
    by_cases hρ : ρ = ρ₀
    · subst hρ
      have hfilt : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ ∃ (hxy : p.1 ≠ p.2)
          (hx : ρ₀.slot p.1 = some 1) (hy : ρ₀.slot p.2 = some 1),
          pairSlot1Indices ρ₀ p.1 p.2 hxy hx hy = π) = {(a, b), (b, a)} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]; constructor
        · rintro ⟨hxy, _, _, hpi⟩
          have hp_ab : ∀ q, (q = p.1 ∨ q = p.2) → q = a ∨ q = b := fun q hq ↦ by
            have hqn : π.slot q = none := by rw [← hpi]; simp [hq]
            by_contra hnot; push Not at hnot
            have hs : (π.slot q).isSome := (π.slot_isSome_iff q).mpr (hfix q hnot.1 hnot.2)
            simp [hqn] at hs
          rcases hp_ab p.1 (Or.inl rfl) with h1 | h1 <;>
            rcases hp_ab p.2 (Or.inr rfl) with h2 | h2
          · exact False.elim (hxy (h1.trans h2.symm))
          · exact Or.inl (Prod.ext h1 h2)
          · exact Or.inr (Prod.ext h1 h2)
          · exact False.elim (hxy (h1.trans h2.symm))
        · rintro (rfl | rfl) <;>
            · refine ⟨by first | exact hab | exact hab.symm, by simp [ρ₀], by simp [ρ₀],
                PairPartition2.ext (Equiv.Perm.ext fun x ↦ ?_) (funext fun x ↦ ?_)⟩ <;>
                (by_cases hxa : x = a <;> by_cases hxb : x = b <;>
                  simp [ρ₀, hxa, hxb, hpa, hpb, Equiv.swap_apply_of_ne_of_ne, hfix x, hπa, hπb])
      rw [ite_eq_left rfl, hfilt, Finset.card_pair (fun h ↦ hab (congrArg Prod.fst h))]; norm_num
    · rw [ite_eq_right hρ]
      have hempty : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ ∃ (hxy : p.1 ≠ p.2)
          (hx : ρ.slot p.1 = some 1) (hy : ρ.slot p.2 = some 1),
          pairSlot1Indices ρ p.1 p.2 hxy hx hy = π) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro p _ ⟨hxy, hx, hy, hpi⟩; apply hρ
        have hcnt := ρ.two_mul_pairCount_add_slot0Count_add_slot1Count
        rw [Fintype.card_fin] at hcnt
        have hslot_ge := slot1_ge_two_of_pairSlot1 hxy hx hy
        have hpair0 : ρ.pairCount = 0 := by omega
        have hperm1 : ρ.pair = 1 := Equiv.Perm.ext fun x ↦ by
          by_contra hwn
          have hpos : 0 < ρ.pairCount := by
            rw [PairPartition2.pairCount_def, pairCount_def]
            have hle2 : 2 ≤ (Finset.univ.filter fun y : Fin 3 ↦
                ρ.pair y ≠ y ∧ ρ.pair (ρ.pair y) = y).card :=
              (Finset.card_pair (Ne.symm hwn)).symm.le.trans (Finset.card_le_card fun y hy' ↦ by
                rcases Finset.mem_insert.mp hy' with rfl | hy'
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwn, ρ.apply_apply y⟩
                · rw [Finset.mem_singleton.mp hy']
                  exact Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, fun h ↦ hwn (ρ.pair.injective h), ρ.apply_apply _⟩)
            omega
          omega
        have hp_pair : Equiv.swap p.1 p.2 = π.pair := by
          simpa [hperm1] using congrArg PairPartition2.pair hpi
        have hp_ab : (p.1 = a ∨ p.1 = b) ∧ (p.2 = a ∨ p.2 = b) := by
          constructor <;> by_contra hn <;> push Not at hn
          · have h1 := hfix p.1 hn.1 hn.2; rw [← hp_pair, Equiv.swap_apply_left] at h1
            exact hxy h1.symm
          · have h2 := hfix p.2 hn.1 hn.2; rw [← hp_pair, Equiv.swap_apply_right] at h2
            exact hxy h2
        refine PairPartition2.ext (by simp [ρ₀, hperm1]) (funext fun x ↦ ?_)
        have hp_slot : (p.1 = a → p.2 = b) ∧ (p.1 = b → p.2 = a) := ⟨fun h1 ↦ by
          rcases hp_ab.2 with h2 | h2 <;> [exact absurd (h1.trans h2.symm) hxy; exact h2],
          fun h1 ↦ by
          rcases hp_ab.2 with h2 | h2 <;> [exact h2; exact absurd (h1.trans h2.symm) hxy]⟩
        by_cases hxa : x = a
        · subst hxa
          have hrx : ρ.slot x = some 1 :=
            hp_ab.1.elim (fun h1 ↦ h1 ▸ hx) (fun h1 ↦ (hp_slot.2 h1) ▸ hy)
          simp [ρ₀, hrx]
        · by_cases hxb : x = b
          · subst hxb
            have hrx : ρ.slot x = some 1 :=
              hp_ab.1.elim (fun h1 ↦ (hp_slot.1 h1) ▸ hy) (fun h1 ↦ h1 ▸ hx)
            simp [ρ₀, hrx]
          · have hx_ne : ¬(x = p.1 ∨ x = p.2) := by
              rintro (rfl | rfl) <;>
                [rcases hp_ab.1 with rfl | rfl; rcases hp_ab.2 with rfl | rfl] <;>
                [exact hxa rfl; exact hxb rfl; exact hxa rfl; exact hxb rfl]
            have hslot_eq : ρ.slot x = π.slot x := by rw [← hpi]; simp [hx_ne]
            simp [ρ₀, hxa, hxb, hslot_eq]
      rw [hempty]; simp
  rw [Finset.sum_congr rfl (fun ρ _ ↦ hcard ρ), Finset.sum_ite_eq', ite_eq_left (mem_univ ρ₀)]

private lemma slot0_witness {I : Type*} [Fintype I] (π : PairPartition2 I) (h : π.slot0Count ≠ 0) :
    ∃ x₀ : I, π.slot x₀ = some 0 := by
  have hpos : 0 < (Finset.univ.filter fun x : I ↦ π.slot x = some 0).card := by
    rw [← PairPartition2.slot0Count_def]; omega
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hpos; exact ⟨x₀, (Finset.mem_filter.mp hx₀).2⟩

/-- Complete verification of Example `\label{exlong}` (`gft2.tex:1271--1334`). -/
theorem exampleLong_verify {z : ℂ} (hz : z.im ≠ 0) :
    (scalarBox 5 exampleLongF3 z = ((z - 1) * (starRingEnd ℂ z - 1)) ^ (-4 : ℤ)) ∧
    (scalarBox 4 exampleLongF2 z + deltaOp 1 exampleLongF3 z =
      -((z - 1) * (starRingEnd ℂ z - 1)) ^ (-4 : ℤ)) ∧
    (scalarBox 3 exampleLongF1 z + (4 : ℂ)⁻¹ * (2 * exampleLongF3 z) = 0) ∧
    (∀ π : PairPartition2 (Fin 3), spinBox (2 : ℂ) exampleLongRegSol π z =
      if π.pairCount = 0 then
        (-1 : ℂ) ^ π.slot0Count * ((z - 1) * (starRingEnd ℂ z - 1)) ^ (-4 : ℤ)
      else 0) := by
  let u : ℂ → ℂ := fun w ↦ ((w - 1) * (starRingEnd ℂ w - 1)) ^ (-3 : ℤ)
  let v : ℂ → ℂ := fun w ↦ ((w - 1) * (starRingEnd ℂ w - 1)) ^ (-2 : ℤ)
  let w4 := ((z - 1) * (starRingEnd ℂ z - 1)) ^ (-4 : ℤ)
  have hf3 : scalarBox 5 exampleLongF3 z = w4 := by
    rw [exampleLongF3_def, scalarBox_inv3 (-(6 : ℂ)⁻¹) 5 (-3) hz]
    simp only [Int.reduceSub, Int.reduceNeg, Int.cast_neg, Int.cast_ofNat]
    rw [show (-(6 : ℂ)⁻¹ * -3 * (-3 + 5) : ℂ) = 1 from by norm_num, one_mul]
  have hf2 : scalarBox 4 exampleLongF2 z + deltaOp 1 exampleLongF3 z = -w4 := by
    rw [exampleLongF2_def, exampleLongF3_def, scalarBox_inv3 ((6 : ℂ)⁻¹) 4 (-3) hz,
      deltaOp_one_inv3 (-(6 : ℂ)⁻¹) (-3) hz]
    simp only [Int.reduceSub, Int.reduceNeg, Int.cast_neg, Int.cast_ofNat]
    rw [show (6 : ℂ)⁻¹ * -3 * (-3 + 4) * w4 + -(-(6 : ℂ)⁻¹) * -3 * w4 =
        ((6 : ℂ)⁻¹ * -3 * (-3 + 4) + -(-(6 : ℂ)⁻¹) * -3) * w4 by ring,
      show ((6 : ℂ)⁻¹ * -3 * (-3 + 4) + -(-(6 : ℂ)⁻¹) * -3 : ℂ) = -1 from by norm_num, neg_one_mul]
  have hf1 : scalarBox 3 exampleLongF1 z + (4 : ℂ)⁻¹ * (2 * exampleLongF3 z) = 0 := by
    rw [exampleLongF1_def, exampleLongF3_def, scalarBox_inv3 (-(24 : ℂ)⁻¹) 3 (-2) hz]
    simp only [Int.reduceSub, Int.reduceNeg, Int.cast_neg, Int.cast_ofNat]
    rw [show -(24 : ℂ)⁻¹ * -2 * (-2 + 3) * u z + (4 : ℂ)⁻¹ * (2 * (-(6 : ℂ)⁻¹ * u z)) =
        (-(24 : ℂ)⁻¹ * -2 * (-2 + 3) + (4 : ℂ)⁻¹ * (2 * -(6 : ℂ)⁻¹)) * u z by ring,
      show (-(24 : ℂ)⁻¹ * -2 * (-2 + 3) + (4 : ℂ)⁻¹ * (2 * -(6 : ℂ)⁻¹) : ℂ) = 0 from by norm_num,
      zero_mul]
  refine ⟨hf3, hf2, hf1, fun π ↦ ?_⟩
  let cu : PairPartition2 (Fin 3) → ℂ := fun ρ ↦ if ρ.pairCount = 0 then
    if ρ.slot1Count = 3 then -(6 : ℂ)⁻¹ else if ρ.slot1Count = 2 then (6 : ℂ)⁻¹
    else if ρ.slot1Count = 1 then -(6 : ℂ)⁻¹ else (6 : ℂ)⁻¹ else 0
  let cv : PairPartition2 (Fin 3) → ℂ := fun ρ ↦
    if ρ.pairCount = 0 then 0 else if ρ.slot1Count = 1 then -(24 : ℂ)⁻¹ else (24 : ℂ)⁻¹
  have hcu_eq : ∀ ρ₁ ρ₂ : PairPartition2 (Fin 3),
      ρ₁.pairCount = ρ₂.pairCount → ρ₁.slot1Count = ρ₂.slot1Count → cu ρ₁ = cu ρ₂ :=
    fun _ _ h1 h2 ↦ by simp [cu, h1, h2]
  have hcv_eq : ∀ ρ₁ ρ₂ : PairPartition2 (Fin 3),
      ρ₁.pairCount = ρ₂.pairCount → ρ₁.slot1Count = ρ₂.slot1Count → cv ρ₁ = cv ρ₂ :=
    fun _ _ h1 h2 ↦ by simp [cv, h1, h2]
  let a₁ (σ : PairPartition2 (Fin 3)) : ℂ := ∑ ρ : PairPartition2 (Fin 3),
    ((Finset.univ.filter fun x : Fin 3 ↦
      ∃ hx : ρ.slot x = some 1, slot1ToSlot0 ρ x hx = σ).card : ℂ) * cu ρ
  let b₁ (σ : PairPartition2 (Fin 3)) : ℂ := ∑ ρ : PairPartition2 (Fin 3),
    ((Finset.univ.filter fun x : Fin 3 ↦
      ∃ hx : ρ.slot x = some 1, slot1ToSlot0 ρ x hx = σ).card : ℂ) * cv ρ
  let a₂ (σ : PairPartition2 (Fin 3)) : ℂ := ∑ ρ : PairPartition2 (Fin 3),
    ((Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ ∃ (hxy : p.1 ≠ p.2) (hx : ρ.slot p.1 = some 1)
      (hy : ρ.slot p.2 = some 1), pairSlot1Indices ρ p.1 p.2 hxy hx hy = σ).card : ℂ) * cu ρ
  have hreg_decomp : ∀ ρ : PairPartition2 (Fin 3), ∀ w,
      exampleLongRegSol ρ w = cu ρ * u w + cv ρ * v w := fun ρ w ↦ by
    rcases exampleLong_fin3_counts ρ with ⟨hp, _⟩ | ⟨hp, _⟩
    · simp only [exampleLongRegSol_def, cu, cv, hp, ↓reduceIte, zero_mul, add_zero, u]
    · simp only [exampleLongRegSol_def, cu, cv, hp, one_ne_zero, ↓reduceIte, zero_mul, zero_add, v]
  have hz1_form : z1ContractZ2Deriv exampleLongRegSol π = fun w ↦ a₁ π * u w + b₁ π * v w := by
    ext w; rw [z1ContractZ2Deriv_def]; simp only [a₁, b₁, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ρ _ ↦ by rw [hreg_decomp]; ring
  have hz2_form : z2LaplacianSlot exampleLongRegSol π z = a₂ π * u z := by
    rw [z2LaplacianSlot_def]; simp only [a₂, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rcases exampleLong_fin3_counts ρ with ⟨hp, _⟩ | ⟨hp, _⟩
    · simp only [exampleLongRegSol_def, cu, hp, ↓reduceIte, u]; split_ifs <;> ring
    · have hc0 : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ ∃ (hxy : p.1 ≠ p.2)
          (hx : ρ.slot p.1 = some 1) (hy : ρ.slot p.2 = some 1),
          pairSlot1Indices ρ p.1 p.2 hxy hx hy = π).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ ⟨hxy, hx, hy, _⟩ ↦ by
          have := slot1_ge_two_of_pairSlot1 hxy hx hy; omega)
      simp [cu, hp, hc0]
  have hu_diff : DifferentiableAt ℝ u z :=
    ((diffAt_zpow_sub_one (-3) hz).mul
      (diffAt_zpow_conj_sub_one (-3) hz)).congr_of_eventuallyEq
      (.of_forall fun w ↦ by dsimp only [u, Pi.mul_apply]; rw [← mul_zpow])
  have hv_diff : DifferentiableAt ℝ v z :=
    ((diffAt_zpow_sub_one (-2) hz).mul
      (diffAt_zpow_conj_sub_one (-2) hz)).congr_of_eventuallyEq
      (.of_forall fun w ↦ by dsimp only [v, Pi.mul_apply]; rw [← mul_zpow])
  have hd_u := deltaOp_one_inv3 1 (-3) hz; have hd_v := deltaOp_one_inv3 1 (-2) hz
  simp only [one_mul, neg_mul] at hd_u hd_v
  have hnilp_eval : spinBoxNilp exampleLongRegSol π z =
      (3 * a₁ π) * w4 + (2 * b₁ π + (4 : ℂ)⁻¹ * a₂ π) * u z := by
    rw [spinBoxNilp_def, hz1_form, deltaOp_add (f := fun w ↦ a₁ π * u w) (g := fun w ↦ b₁ π * v w)
      ((differentiableAt_const _).mul hu_diff) ((differentiableAt_const _).mul hv_diff),
      deltaOp_const_mul, deltaOp_const_mul,
      show deltaOp 1 u z = 3 * w4 from by simpa [u, w4] using hd_u,
      show deltaOp 1 v z = 2 * u z from by simpa [u, v] using hd_v, hz2_form]
    ring
  have hdiag_eval : spinBoxDiag (2 : ℂ) exampleLongRegSol π z =
      if π.pairCount = 0 then cu π * (-3) * (-3 + (2 + (π.slot1Count : ℂ))) * w4
      else cv π * (-2) * (-2 + (2 + (π.slot1Count : ℂ))) * u z := by
    rw [spinBoxDiag_def]; rcases exampleLong_fin3_counts π with ⟨hp, _⟩ | ⟨hp, _⟩
    · have heq : exampleLongRegSol π = fun w ↦ cu π * u w :=
        funext fun w ↦ by rw [hreg_decomp]; simp [cv, hp]
      rw [heq, ite_eq_left hp, scalarBox_inv3 (cu π) (2 + (π.slot1Count : ℂ)) (-3) hz]; simp [w4]
    · have heq : exampleLongRegSol π = fun w ↦ cv π * v w :=
        funext fun w ↦ by rw [hreg_decomp]; simp [cu, hp]
      rw [heq, ite_eq_right (by omega), scalarBox_inv3 (cv π) (2 + (π.slot1Count : ℂ)) (-2) hz]
      simp [u]
  rcases exampleLong_fin3_counts π with ⟨hp, hs⟩ | ⟨hp, hs⟩
  · have ha2 : a₂ π = 0 := Finset.sum_eq_zero fun ρ _ ↦ by
      have he : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ ∃ (hxy : p.1 ≠ p.2)
          (hx : ρ.slot p.1 = some 1) (hy : ρ.slot p.2 = some 1),
          pairSlot1Indices ρ p.1 p.2 hxy hx hy = π) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun p _ ⟨hxy, hx, hy, hpi⟩ ↦ by
          have h1 := (pairSlot1Indices ρ p.1 p.2 hxy hx
            hy).two_mul_pairCount_add_slot0Count_add_slot1Count
          have h2 := ρ.two_mul_pairCount_add_slot0Count_add_slot1Count
          have h3 := slot1Count_pairSlot1Indices ρ hxy hx hy
          have hpair_ge : (pairSlot1Indices ρ p.1 p.2 hxy hx hy).pairCount = ρ.pairCount + 1 := by
            have h0c : (pairSlot1Indices ρ p.1 p.2 hxy hx hy).slot0Count = ρ.slot0Count := by
              rw [PairPartition2.slot0Count_def, PairPartition2.slot0Count_def]; congr 1; ext w
              by_cases hwx : w = p.1 <;> by_cases hwy : w = p.2 <;>
                simp [hwx, hwy, hx, hy]
            rw [Fintype.card_fin] at h1 h2; omega
          rw [hpi, hp] at hpair_ge; omega
      simp [he]
    have hb1 : b₁ π = 0 := Finset.sum_eq_zero fun ρ _ ↦ by
      rcases exampleLong_fin3_counts ρ with ⟨hpρ, _⟩ | ⟨hpρ, _⟩
      · simp [cv, hpρ]
      · simp [slot1Filter_eq_empty_of_pairCount_ne (by omega : ρ.pairCount ≠ π.pairCount)]
    rw [spinBox_def, hdiag_eval, hnilp_eval, ite_eq_left hp, ite_eq_left hp, ha2, hb1]
    by_cases h0 : π.slot0Count = 0
    · rw [show a₁ π = 0 from (z1Contract_fin3_coeff cu hcu_eq π).1 h0]
      simp only [cu, hp, ↓reduceIte, show π.slot1Count = 3 by omega, h0, pow_zero, one_mul,
        Nat.cast_ofNat, mul_zero, zero_mul, add_zero]
      rw [show (-(6 : ℂ)⁻¹) * (-3 : ℂ) * (-3 + (2 + 3)) = 1 from by norm_num, one_mul]
    · obtain ⟨x₀, hx₀⟩ := slot0_witness π h0
      have ha1 := (z1Contract_fin3_coeff cu hcu_eq π).2 x₀ hx₀
      have hcnt1 := slot1Count_slot1ToSlot0 (slot0ToSlot1 π x₀ hx₀) x₀ (by simp [slot0ToSlot1])
      rw [slot1ToSlot0_slot0ToSlot1 π x₀ hx₀] at hcnt1
      have hpair0 : (slot0ToSlot1 π x₀ hx₀).pairCount = 0 := by
        simpa [PairPartition2.pairCount_def, slot0ToSlot1] using hp
      dsimp only [a₁]; rw [ha1]
      rcases (by omega : π.slot1Count = 0 ∨ π.slot1Count = 1 ∨ π.slot1Count = 2) with
        hs1 | hs1 | hs1 <;>
        · have hs0 : π.slot0Count = 3 - π.slot1Count := by omega
          simp [cu, hp, hpair0, hs1, hs0, w4,
            show (slot0ToSlot1 π x₀ hx₀).slot1Count = π.slot1Count + 1 by omega]
          ring
  · have ha1 : a₁ π = 0 := Finset.sum_eq_zero fun ρ _ ↦ by
      rcases exampleLong_fin3_counts ρ with ⟨hpρ, _⟩ | ⟨hpρ, _⟩
      · simp [slot1Filter_eq_empty_of_pairCount_ne (by omega : ρ.pairCount ≠ π.pairCount)]
      · simp [cu, hpρ]
    obtain ⟨ρ₀, hρ₀p, hρ₀s, ha2_raw⟩ := z2Laplacian_pair1_fin3 cu π hp
    rw [spinBox_def, hdiag_eval, hnilp_eval, ite_eq_right (by omega), ite_eq_right (by omega), ha1,
      show a₂ π = 2 * cu ρ₀ from ha2_raw]
    by_cases h0 : π.slot0Count = 0
    · rw [show b₁ π = 0 from (z1Contract_fin3_coeff cv hcv_eq π).1 h0]
      simp [cv, cu, hp, hρ₀p, show π.slot1Count = 1 by omega, show ρ₀.slot1Count = 3 by omega]
      ring
    · obtain ⟨x₀, hx₀⟩ := slot0_witness π h0
      have hb1 := (z1Contract_fin3_coeff cv hcv_eq π).2 x₀ hx₀
      have hcnt1 := slot1Count_slot1ToSlot0 (slot0ToSlot1 π x₀ hx₀) x₀ (by simp [slot0ToSlot1])
      rw [slot1ToSlot0_slot0ToSlot1 π x₀ hx₀] at hcnt1
      have hpair1 : (slot0ToSlot1 π x₀ hx₀).pairCount = 1 := by
        simpa [PairPartition2.pairCount_def, slot0ToSlot1] using hp
      dsimp only [b₁]; rw [hb1]
      simp [cv, cu, hp, hρ₀p, hpair1, show π.slot0Count = 1 by omega,
        show π.slot1Count = 0 by omega,
        show (slot0ToSlot1 π x₀ hx₀).slot1Count = 1 by omega, show ρ₀.slot1Count = 2 by omega]
      norm_num

end Papers.arxiv_2504_05850
