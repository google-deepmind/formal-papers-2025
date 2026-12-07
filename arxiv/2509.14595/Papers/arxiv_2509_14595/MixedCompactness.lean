module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keane Maverick Irawan (Keane Maverick),
   "Monochromatic 4-AP avoidance in 2-colorings of Z/pZ for primes p >= 5 and a computation of
   W_c(4,2)", arXiv:2509.14595 (v2), https://arxiv.org/abs/2509.14595. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2509_14595.Defs

import Mathlib.Tactic.Abel
import Mathlib.Topology.Compactness.Compact

/-!
# Compactness Characterization of `W_{D_R, D_B}(2, 4)` and Symmetry Invariance

This module proves the basic properties of `IsMonoFourAP`, `AvoidsMixedFourAP`, Tychonoff
compactness for `mixedFourVanDerWaerden`, periodic residue representation
`periodic_eq_periodicColoring`, cardinality properties of `fourAPSet`, and invariance of
`AvoidsNonzeroFourAP` and `AvoidsNondegFourAP` under `DihedralGroup M` and
`DihedralGroup M × Equiv.Perm Bool`.

## Main declarations

- `isMonoFourAP_iff_forall_fin4`, `isMonoFourAP_neg_step`, `avoidsMonoFourAPNondiv_iff_pos_step`,
  `AvoidsMonoFourAPNondiv.avoidsMixedFourAP`: positive-step and mixed avoidance properties.
- `IsMixedFourAPRamsey.mono`, `mixedFourVanDerWaerden_eq_top_iff`,
  `mixedFourVanDerWaerden_ne_top_iff`: Tychonoff compactness equivalence `W_{D_R, D_B}(2, 4) = ∞`.
- `periodic_periodicColoring`, `periodic_eq_of_modEq`, `periodic_eq_periodicColoring`:
  representation of `T`-periodic integer colorings by words on `ZMod T`.
- `card_fourAPSet_eq_four_iff`, `card_fourAPSet_eq_card_zero`, `ne_zero_of_card_fourAPSet_eq_four`,
  `AvoidsNonzeroFourAP.avoidsNondegFourAP`: basic properties of residue `4`-AP windows.
- `swap_false_true_apply`, `zpowers_swap_false_true`, `avoidsNonzeroFourAP_smul_iff`,
  `avoidsNondegFourAP_smul_iff`, `avoidsNonzeroFourAP_prod_smul_iff`,
  `avoidsNondegFourAP_prod_smul_iff`, and scoped subtype `MulAction` instances.

## Source correspondence

- `\label{sec:setting}` & `\label{sec:defs}` (`main.tex`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_14595

open scoped Papers.arxiv_2509_14595

/-! ### 1. Integer `4`-AP reversal and mixed avoidance -/

section FourAPProps

variable {α : Type*}

theorem isMonoFourAP_iff_forall_fin4 {c : ℤ → α} {a d : ℤ} :
    IsMonoFourAP c a d ↔ ∀ u : Fin 4, c (a + (u.1 : ℤ) * d) = c a := by
  constructor
  · rintro ⟨h1, h2, h3⟩ u
    fin_cases u
    · simp
    · simpa using h1.symm
    · simpa using h2.symm
    · simpa using h3.symm
  · intro h
    exact ⟨by simpa using (h 1).symm, by simpa using (h 2).symm, by simpa using (h 3).symm⟩

theorem isMonoFourAP_zero_right (c : ℤ → α) (a : ℤ) : IsMonoFourAP c a 0 := by simp

theorem isMonoFourAP_neg_step {c : ℤ → α} {a d : ℤ} :
    IsMonoFourAP c (a + 3 * d) (-d) ↔ IsMonoFourAP c a d := by
  have h1 : a + 3 * d + -d = a + 2 * d := by ring
  have h2 : a + 3 * d + 2 * -d = a + d := by ring
  have h3 : a + 3 * d + 3 * -d = a := by ring
  rw [isMonoFourAP_iff, isMonoFourAP_iff, h1, h2, h3]
  exact ⟨fun ⟨ha2, ha1, ha0⟩ ↦ ⟨ha0.symm.trans ha1, ha0.symm.trans ha2, ha0.symm⟩,
    fun ⟨ha1, ha2, ha3⟩ ↦ ⟨ha3.symm.trans ha2, ha3.symm.trans ha1, ha3.symm⟩⟩

theorem avoidsMonoFourAPNondiv_iff_pos_step {p : ℕ} {c : ℤ → α} :
    AvoidsMonoFourAPNondiv p c ↔
      ∀ (a : ℤ) (d : ℕ), 1 ≤ d → ¬ p ∣ d → ¬ IsMonoFourAP c a (d : ℤ) := by
  constructor
  · intro h a d _ hndvd
    exact h a (d : ℤ) (by exact_mod_cast hndvd)
  · intro h a d hndvd hmono
    have hd0 : d ≠ 0 := by rintro rfl; exact hndvd (dvd_zero (p : ℤ))
    rcases lt_or_gt_of_ne hd0 with hneg | hpos
    · set m : ℕ := (-d).toNat
      have hm_cast : (m : ℤ) = -d := Int.toNat_of_nonneg (by omega)
      have hndvd_m : ¬ p ∣ m := fun hdvd ↦
        hndvd (dvd_neg.mp (hm_cast ▸ Int.natCast_dvd_natCast.mpr hdvd))
      exact h (a + 3 * d) m (by omega) hndvd_m (hm_cast.symm ▸ isMonoFourAP_neg_step.mpr hmono)
    · set m : ℕ := d.toNat
      have hm_cast : (m : ℤ) = d := Int.toNat_of_nonneg (by omega)
      have hndvd_m : ¬ p ∣ m := fun hdvd ↦ hndvd (hm_cast ▸ Int.natCast_dvd_natCast.mpr hdvd)
      exact h a m (by omega) hndvd_m (hm_cast.symm ▸ hmono)

theorem AvoidsMonoFourAPNondiv.avoidsMixedFourAP {p : ℕ} {c : ℤ → Bool}
    (hc : AvoidsMonoFourAPNondiv p c) {D_R D_B : Set ℕ}
    (hR : ∀ d ∈ D_R, 1 ≤ d → ¬ p ∣ d) (hB : ∀ d ∈ D_B, 1 ≤ d → ¬ p ∣ d) :
    AvoidsMixedFourAP D_R D_B c := by
  have hpos := avoidsMonoFourAPNondiv_iff_pos_step.mp hc
  exact ⟨fun a d hd hd1 ⟨_, hm⟩ ↦ hpos a d hd1 (hR d hd hd1) hm,
    fun a d hd hd1 ⟨_, hm⟩ ↦ hpos a d hd1 (hB d hd hd1) hm⟩

end FourAPProps

/-! ### 2. Tychonoff compactness for `mixedFourVanDerWaerden` -/

theorem IsMixedFourAPRamsey.mono {D_R D_B : Set ℕ} {M N : ℕ} (hMN : M ≤ N)
    (hM : IsMixedFourAPRamsey D_R D_B M) : IsMixedFourAPRamsey D_R D_B N := by
  refine ⟨le_trans hM.1 hMN, fun f ↦ ?_⟩
  rcases hM.2 (fun x ↦ f ⟨x.1, x.2.1, le_trans x.2.2 hMN⟩) with
    ⟨a, d, hd, hd1, hu⟩ | ⟨a, d, hd, hd1, hu⟩
  · exact Or.inl ⟨a, d, hd, hd1, fun u ↦
      let ⟨hmem, hfu⟩ := hu u; ⟨⟨hmem.1, le_trans hmem.2 hMN⟩, hfu⟩⟩
  · exact Or.inr ⟨a, d, hd, hd1, fun u ↦
      let ⟨hmem, hfu⟩ := hu u; ⟨⟨hmem.1, le_trans hmem.2 hMN⟩, hfu⟩⟩

private lemma isClosed_not_mono_window (a d : ℤ) (b : Bool) :
    IsClosed {c : ℤ → Bool | ¬ (c a = b ∧ IsMonoFourAP c a d)} := by
  have heq : {c : ℤ → Bool | c a = b ∧ IsMonoFourAP c a d} =
      ({c : ℤ → Bool | c a = b} ∩ {c : ℤ → Bool | c (a + d) = b}) ∩
        ({c : ℤ → Bool | c (a + 2 * d) = b} ∩ {c : ℤ → Bool | c (a + 3 * d) = b}) := by
    ext c
    simp only [isMonoFourAP_iff, Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨⟨h0, h1.symm.trans h0⟩, ⟨h2.symm.trans h0, h3.symm.trans h0⟩⟩,
      fun ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ ↦ ⟨h0, h0.trans h1.symm, h0.trans h2.symm, h0.trans h3.symm⟩⟩
  have coord_open (k : ℤ) : IsOpen {c : ℤ → Bool | c k = b} := by
    have hsingle : IsOpen ({b} : Set Bool) := isOpen_discrete _
    have hpre : IsOpen ((fun c : ℤ → Bool ↦ c k) ⁻¹' ({b} : Set Bool)) :=
      hsingle.preimage (continuous_apply k)
    simpa only [Set.preimage, Set.mem_singleton_iff] using hpre
  have hopen : IsOpen {c : ℤ → Bool | c a = b ∧ IsMonoFourAP c a d} := by
    rw [heq]
    exact ((coord_open a).inter (coord_open (a + d))).inter
      ((coord_open (a + 2 * d)).inter (coord_open (a + 3 * d)))
  exact hopen.isClosed_compl

private lemma shift_ap_bounds {m : ℕ} {a : ℤ} (ha : -(m : ℤ) ≤ a) {d : ℕ} (hd1 : 1 ≤ d)
    (hbd : a + 3 * (d : ℤ) ≤ (m : ℤ)) (u : Fin 4) :
    1 ≤ a + (u.1 : ℤ) * (d : ℤ) + (m + 1 : ℤ) ∧
      a + (u.1 : ℤ) * (d : ℤ) + (m + 1 : ℤ) ≤ (2 * m + 1 : ℤ) := by
  fin_cases u <;> simp <;> omega

/-- Compactness characterization of `W_{D_R, D_B}(2, 4) = ∞`: `mixedFourVanDerWaerden D_R D_B`
equals `⊤` if and only if there exists a global `2`-coloring `c : ℤ → Bool` avoiding red `4`-APs
with positive steps in `D_R` and blue `4`-APs with positive steps in `D_B`. -/
theorem mixedFourVanDerWaerden_eq_top_iff (D_R D_B : Set ℕ) :
    mixedFourVanDerWaerden D_R D_B = ⊤ ↔ ∃ c : ℤ → Bool, AvoidsMixedFourAP D_R D_B c := by
  rw [mixedFourVanDerWaerden_def, sInf_eq_top]
  constructor
  · intro hall
    have hnot : ∀ N : ℕ, ¬ IsMixedFourAPRamsey D_R D_B N :=
      fun N hN ↦ ENat.natCast_ne_top N (hall (N : ℕ∞) ⟨N, hN, rfl⟩)
    let S : ℕ → Set (ℤ → Bool) := fun m ↦
      {c : ℤ → Bool |
        (∀ a : ℤ, -(m : ℤ) ≤ a → ∀ d ∈ D_R, 1 ≤ d → a + 3 * (d : ℤ) ≤ (m : ℤ) →
          ¬ (c a = true ∧ IsMonoFourAP c a (d : ℤ))) ∧
        (∀ a : ℤ, -(m : ℤ) ≤ a → ∀ d ∈ D_B, 1 ≤ d → a + 3 * (d : ℤ) ≤ (m : ℤ) →
          ¬ (c a = false ∧ IsMonoFourAP c a (d : ℤ)))}
    have hS_antitone : ∀ m : ℕ, S (m + 1) ⊆ S m := fun m c hc ↦
      ⟨fun a ha d hd hd1 hbd ↦ hc.1 a (by omega) d hd hd1 (by omega),
        fun a ha d hd hd1 hbd ↦ hc.2 a (by omega) d hd hd1 (by omega)⟩
    have hS_closed : ∀ m : ℕ, IsClosed (S m) := by
      intro m
      simp only [S, Set.ofPred_and, Set.ofPred_forall]
      exact (isClosed_iInter fun (a : ℤ) ↦ isClosed_iInter fun _ ↦
        isClosed_iInter fun (d : ℕ) ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
          isClosed_iInter fun _ ↦ isClosed_not_mono_window a (d : ℤ) true).inter
        (isClosed_iInter fun (a : ℤ) ↦ isClosed_iInter fun _ ↦
          isClosed_iInter fun (d : ℕ) ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
            isClosed_iInter fun _ ↦ isClosed_not_mono_window a (d : ℤ) false)
    have hS_nonempty : ∀ m : ℕ, (S m).Nonempty := by
      intro m
      have hnotm := hnot (2 * m + 1)
      rw [isMixedFourAPRamsey_iff] at hnotm
      push Not at hnotm
      obtain ⟨f, hfR, hfB⟩ := hnotm (by omega)
      let shiftColor : ℤ → Bool := fun n ↦
        f ⟨min (max 1 (n + (m + 1 : ℤ)).toNat) (2 * m + 1), by omega, by omega⟩
      have hshift (b : Bool) {a : ℤ} (ha : -(m : ℤ) ≤ a) {d : ℕ} (hd1 : 1 ≤ d)
          (hbd : a + 3 * (d : ℤ) ≤ (m : ℤ))
          (hf_avoid : ∃ u : Fin 4, ∀ (h : 1 ≤ (a + (m + 1 : ℤ)).toNat + u.1 * d ∧
            (a + (m + 1 : ℤ)).toNat + u.1 * d ≤ 2 * m + 1),
            f ⟨(a + (m + 1 : ℤ)).toNat + u.1 * d, h⟩ ≠ b) :
          ¬ (shiftColor a = b ∧ IsMonoFourAP shiftColor a (d : ℤ)) := by
        rintro ⟨hc0, hm⟩
        have hmono := isMonoFourAP_iff_forall_fin4.mp hm
        obtain ⟨u, hu_ne⟩ := hf_avoid
        obtain ⟨hn_lo, hn_hi⟩ := shift_ap_bounds ha hd1 hbd u
        have hmem_nat : 1 ≤ (a + (m + 1 : ℤ)).toNat + u.1 * d ∧
            (a + (m + 1 : ℤ)).toNat + u.1 * d ≤ 2 * m + 1 := by omega
        have hval : shiftColor (a + (u.1 : ℤ) * (d : ℤ)) = b := (hmono u).trans hc0
        have hsub : (⟨min (max 1 (a + (u.1 : ℤ) * (d : ℤ) + (m + 1 : ℤ)).toNat) (2 * m + 1),
            by omega, by omega⟩ : {x : ℕ // 1 ≤ x ∧ x ≤ 2 * m + 1}) =
            ⟨(a + (m + 1 : ℤ)).toNat + u.1 * d, hmem_nat⟩ := by
          ext; simp only; omega
        exact hu_ne hmem_nat (by simpa only [shiftColor, hsub] using hval)
      exact ⟨shiftColor,
        fun a ha d hd hd1 hbd ↦ hshift true ha hd1 hbd (hfR _ d hd hd1),
        fun a ha d hd hd1 hbd ↦ hshift false ha hd1 hbd (hfB _ d hd hd1)⟩
    obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S
      hS_antitone hS_nonempty (hS_closed 0).isCompact hS_closed
    rw [Set.mem_iInter] at hc
    refine ⟨c, ?_, ?_⟩
    · intro a d hd hd1
      let m : ℕ := (-a).toNat + (a + 3 * (d : ℤ)).toNat
      exact (hc m).1 a (by omega) d hd hd1 (by omega)
    · intro a d hd hd1
      let m : ℕ := (-a).toNat + (a + 3 * (d : ℤ)).toNat
      exact (hc m).2 a (by omega) d hd hd1 (by omega)
  · rintro ⟨c, hcR, hcB⟩ x ⟨N, hN, rfl⟩
    exfalso
    have hpull (b : Bool) {a d : ℕ}
        (hu : ∀ u : Fin 4, ∃ h : 1 ≤ a + u.1 * d ∧ a + u.1 * d ≤ N,
          c ((⟨a + u.1 * d, h⟩ : {x : ℕ // 1 ≤ x ∧ x ≤ N}).1 : ℤ) = b) :
        c (a : ℤ) = b ∧ IsMonoFourAP c (a : ℤ) (d : ℤ) := by
      obtain ⟨_, h0⟩ := hu 0
      obtain ⟨_, h1⟩ := hu 1
      obtain ⟨_, h2⟩ := hu 2
      obtain ⟨_, h3⟩ := hu 3
      have hc0 : c (a : ℤ) = b := by simpa using h0
      refine ⟨hc0, isMonoFourAP_iff.mpr ⟨hc0.trans ?_, hc0.trans ?_, hc0.trans ?_⟩⟩
      · simpa using h1.symm
      · simpa [Nat.cast_add, Nat.cast_mul] using h2.symm
      · simpa [Nat.cast_add, Nat.cast_mul] using h3.symm
    rcases hN.2 (fun y ↦ c (y.1 : ℤ)) with ⟨a, d, hd, hd1, hu⟩ | ⟨a, d, hd, hd1, hu⟩
    · exact hcR (a : ℤ) d hd hd1 (hpull true hu)
    · exact hcB (a : ℤ) d hd hd1 (hpull false hu)

theorem mixedFourVanDerWaerden_ne_top_iff (D_R D_B : Set ℕ) :
    mixedFourVanDerWaerden D_R D_B ≠ ⊤ ↔ ∃ N : ℕ, IsMixedFourAPRamsey D_R D_B N := by
  rw [ne_eq, mixedFourVanDerWaerden_def, sInf_eq_top]
  push Not
  exact ⟨fun ⟨_, ⟨N, hN, rfl⟩, _⟩ ↦ ⟨N, hN⟩,
    fun ⟨N, hN⟩ ↦ ⟨(N : ℕ∞), ⟨N, hN, rfl⟩, ENat.natCast_ne_top N⟩⟩

/-! ### 3. Periodic colorings and residue `4`-AP window lemmas -/

theorem periodic_periodicColoring {T : ℕ} {α : Type*} (w : ZMod T → α) :
    Function.Periodic (periodicColoring w) (T : ℤ) := by
  intro n; simp [periodicColoring_apply]

theorem periodic_eq_of_modEq {α : Type*} {c : ℤ → α} {T : ℤ} (h : Function.Periodic c T)
    {x y : ℤ} (hxy : x ≡ y [ZMOD T]) : c x = c y := by
  obtain ⟨k, hk⟩ := hxy.symm.dvd
  have hx : x = y + k * T := by
    have hmul : T * k = k * T := Int.mul_comm T k
    omega
  rw [hx]
  exact h.int_mul k y

theorem periodic_eq_periodicColoring {T : ℕ} [NeZero T] {α : Type*} {c : ℤ → α}
    (h : Function.Periodic c (T : ℤ)) :
    c = periodicColoring (fun i : ZMod T ↦ c i.val) := by
  ext n
  rw [periodicColoring_apply]
  apply periodic_eq_of_modEq h
  rw [Int.modEq_iff_dvd, ← ZMod.intCast_eq_intCast_iff_dvd_sub]
  simp

section ResidueProps

variable {M : ℕ} {α : Type*}

theorem card_fourAPSet_le (i d : ZMod M) : (fourAPSet i d).card ≤ 4 := by
  rw [fourAPSet_def]
  simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin 4))) (f := fourAPTuple i d)

theorem card_fourAPSet_eq_four_iff {i d : ZMod M} :
    (fourAPSet i d).card = 4 ↔ Function.Injective (fourAPTuple i d) := by
  calc (fourAPSet i d).card = 4
      ↔ (Finset.univ.image (fourAPTuple i d)).card = (Finset.univ : Finset (Fin 4)).card := by
        rw [fourAPSet_def, Finset.card_univ, Fintype.card_fin]
    _ ↔ Set.InjOn (fourAPTuple i d) ↑(Finset.univ : Finset (Fin 4)) := Finset.card_image_iff
    _ ↔ Function.Injective (fourAPTuple i d) := by simp

theorem card_fourAPSet_eq_card_zero (i d : ZMod M) :
    (fourAPSet i d).card = (fourAPSet 0 d).card := by
  have heq : fourAPSet i d = (fourAPSet 0 d).image (fun x ↦ i + x) := by
    ext x
    simp only [mem_fourAPSet, Finset.mem_image]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨(u.1 : ℕ) • d, ⟨u, by simp⟩, by simpa using hu⟩,
      fun ⟨y, ⟨u, hy⟩, hyx⟩ ↦ ⟨u, by rw [← hyx, ← hy]; abel⟩⟩
  rw [heq, Finset.card_image_of_injective _ (add_right_injective i)]

@[simp] theorem fourAPSet_zero_right (i : ZMod M) : fourAPSet i 0 = {i} := by
  ext x; simp [mem_fourAPSet, eq_comm]

theorem ne_zero_of_card_fourAPSet_eq_four {i d : ZMod M} (h : (fourAPSet i d).card = 4) :
    d ≠ 0 := by rintro rfl; simp at h

theorem zmodIsMonoFourAP_iff_forall_fin4 {w : ZMod M → α} {i d : ZMod M} :
    ZModIsMonoFourAP w i d ↔ ∀ u : Fin 4, w (fourAPTuple i d u) = w i := by
  constructor
  · rintro ⟨h1, h2, h3⟩ u
    fin_cases u
    · simp
    · simpa using h1.symm
    · simpa using h2.symm
    · simpa using h3.symm
  · intro h
    exact ⟨by simpa using (h 1).symm, by simpa using (h 2).symm, by simpa using (h 3).symm⟩

theorem zmodIsMonoFourAP_neg_step {w : ZMod M → α} {i d : ZMod M} :
    ZModIsMonoFourAP w (i + 3 • d) (-d) ↔ ZModIsMonoFourAP w i d := by
  have h1 : i + 3 • d + -d = i + 2 • d := by abel
  have h2 : i + 3 • d + 2 • -d = i + d := by abel
  have h3 : i + 3 • d + 3 • -d = i := by abel
  rw [zmodIsMonoFourAP_iff, zmodIsMonoFourAP_iff, h1, h2, h3]
  exact ⟨fun ⟨ha2, ha1, ha0⟩ ↦ ⟨ha0.symm.trans ha1, ha0.symm.trans ha2, ha0.symm⟩,
    fun ⟨ha1, ha2, ha3⟩ ↦ ⟨ha3.symm.trans ha2, ha3.symm.trans ha1, ha3.symm⟩⟩

theorem AvoidsNonzeroFourAP.avoidsNondegFourAP {w : ZMod M → α} (hw : AvoidsNonzeroFourAP w) :
    AvoidsNondegFourAP w :=
  fun i d hcard ↦ hw i d (ne_zero_of_card_fourAPSet_eq_four hcard)

end ResidueProps

/-! ### 4. Dihedral and color-swap invariance -/

@[simp, grind =] theorem swap_false_true_apply (b : Bool) :
    (Equiv.swap false true : Equiv.Perm Bool) b = !b := by cases b <;> rfl

theorem zpowers_swap_false_true :
    Subgroup.zpowers (Equiv.swap false true) = (⊤ : Subgroup (Equiv.Perm Bool)) := by
  rw [Subgroup.eq_top_iff']
  intro σ
  cases hf : σ false <;> cases ht : σ true
  · exfalso
    exact Bool.false_ne_true (σ.injective (hf.trans ht.symm))
  · have hσ : σ = 1 := by ext b; cases b <;> simp [hf, ht]
    rw [hσ]
    exact Subgroup.one_mem _
  · have hσ : σ = Equiv.swap false true := by ext b; cases b <;> simp [hf, ht]
    rw [hσ]
    exact Subgroup.mem_zpowers _
  · exfalso
    exact Bool.false_ne_true (σ.injective (hf.trans ht.symm))

section Invariance

variable {M : ℕ} {α : Type*}

@[simp, grind =] theorem zmodIsMonoFourAP_rotWord_iff {k : ZMod M} {w : ZMod M → α} {i d : ZMod M} :
    ZModIsMonoFourAP (rotWord k w) i d ↔ ZModIsMonoFourAP w (i - k) d := by
  have h1 : i + d - k = i - k + d := by abel
  have h2 : i + 2 • d - k = i - k + 2 • d := by abel
  have h3 : i + 3 • d - k = i - k + 3 • d := by abel
  rw [zmodIsMonoFourAP_iff, zmodIsMonoFourAP_iff, rotWord_apply, rotWord_apply, rotWord_apply,
    rotWord_apply, h1, h2, h3]

@[simp, grind =] theorem zmodIsMonoFourAP_reflWord_iff {k : ZMod M} {w : ZMod M →
  α} {i d : ZMod M} :
    ZModIsMonoFourAP (reflWord k w) i d ↔ ZModIsMonoFourAP w (k - i) (-d) := by
  have h1 : k - (i + d) = k - i + -d := by abel
  have h2 : k - (i + 2 • d) = k - i + 2 • -d := by abel
  have h3 : k - (i + 3 • d) = k - i + 3 • -d := by abel
  rw [zmodIsMonoFourAP_iff, zmodIsMonoFourAP_iff, reflWord_apply, reflWord_apply, reflWord_apply,
    reflWord_apply, h1, h2, h3]

theorem zmodIsMonoFourAP_comp_injective {β : Type*} {f : α → β} (hf : Function.Injective f)
    {w : ZMod M → α} {i d : ZMod M} :
    ZModIsMonoFourAP (f ∘ w) i d ↔ ZModIsMonoFourAP w i d := by
  simp [zmodIsMonoFourAP_iff, hf.eq_iff]

@[simp, grind =] theorem zmodIsMonoFourAP_swapColorWord_iff {w : ZMod M → Bool} {i d : ZMod M} :
    ZModIsMonoFourAP (swapColorWord w) i d ↔ ZModIsMonoFourAP w i d :=
  zmodIsMonoFourAP_comp_injective Bool.involutive_not.injective

@[simp] theorem card_fourAPSet_neg_right (i d : ZMod M) :
    (fourAPSet i (-d)).card = (fourAPSet i d).card := by
  rw [card_fourAPSet_eq_card_zero i (-d), card_fourAPSet_eq_card_zero i d]
  have heq : fourAPSet 0 (-d) = (fourAPSet 0 d).image Neg.neg := by
    ext x
    simp only [mem_fourAPSet, Finset.mem_image]
    exact ⟨fun ⟨u, hu⟩ ↦ ⟨(u.1 : ℕ) • d, ⟨u, by simp⟩, by simpa [smul_neg] using hu⟩,
      fun ⟨y, ⟨u, hy⟩, hyx⟩ ↦ ⟨u, by rw [← hyx, ← hy]; simp [smul_neg]⟩⟩
  rw [heq, Finset.card_image_of_injective _ neg_injective]

@[simp, grind =] theorem avoidsNonzeroFourAP_rotWord_iff (k : ZMod M) (w : ZMod M → α) :
    AvoidsNonzeroFourAP (rotWord k w) ↔ AvoidsNonzeroFourAP w := by
  simp only [avoidsNonzeroFourAP_iff, zmodIsMonoFourAP_rotWord_iff]
  exact ⟨fun h i d hd ↦ by simpa using h (i + k) d hd, fun h i d hd ↦ h (i - k) d hd⟩

@[simp, grind =] theorem avoidsNonzeroFourAP_reflWord_iff (k : ZMod M) (w : ZMod M → α) :
    AvoidsNonzeroFourAP (reflWord k w) ↔ AvoidsNonzeroFourAP w := by
  simp only [avoidsNonzeroFourAP_iff, zmodIsMonoFourAP_reflWord_iff]
  refine ⟨fun h i d hd ↦ ?_, fun h i d hd ↦ h (k - i) (-d) (neg_ne_zero.mpr hd)⟩
  simpa using h (k - i) (-d) (neg_ne_zero.mpr hd)

@[simp, grind =] theorem avoidsNonzeroFourAP_swapColorWord_iff (w : ZMod M → Bool) :
    AvoidsNonzeroFourAP (swapColorWord w) ↔ AvoidsNonzeroFourAP w := by
  simp only [avoidsNonzeroFourAP_iff, zmodIsMonoFourAP_swapColorWord_iff]

@[simp, grind =] theorem avoidsNondegFourAP_rotWord_iff (k : ZMod M) (w : ZMod M → α) :
    AvoidsNondegFourAP (rotWord k w) ↔ AvoidsNondegFourAP w := by
  simp only [avoidsNondegFourAP_iff, zmodIsMonoFourAP_rotWord_iff]
  refine ⟨fun h i d hcard ↦ ?_, fun h i d hcard ↦ ?_⟩
  · have hcard' : (fourAPSet (i + k) d).card = 4 := by
      rwa [card_fourAPSet_eq_card_zero, ← card_fourAPSet_eq_card_zero i d]
    simpa using h (i + k) d hcard'
  · have hcard' : (fourAPSet (i - k) d).card = 4 := by
      rwa [card_fourAPSet_eq_card_zero, ← card_fourAPSet_eq_card_zero i d]
    exact h (i - k) d hcard'

@[simp, grind =] theorem avoidsNondegFourAP_reflWord_iff (k : ZMod M) (w : ZMod M → α) :
    AvoidsNondegFourAP (reflWord k w) ↔ AvoidsNondegFourAP w := by
  simp only [avoidsNondegFourAP_iff, zmodIsMonoFourAP_reflWord_iff]
  refine ⟨fun h i d hcard ↦ ?_, fun h i d hcard ↦ ?_⟩
  · have hcard' : (fourAPSet (k - i) (-d)).card = 4 := by
      rwa [card_fourAPSet_neg_right, card_fourAPSet_eq_card_zero,
        ← card_fourAPSet_eq_card_zero i d]
    simpa using h (k - i) (-d) hcard'
  · have hcard' : (fourAPSet (k - i) (-d)).card = 4 := by
      rwa [card_fourAPSet_neg_right, card_fourAPSet_eq_card_zero,
        ← card_fourAPSet_eq_card_zero i d]
    exact h (k - i) (-d) hcard'

@[simp, grind =] theorem avoidsNondegFourAP_swapColorWord_iff (w : ZMod M → Bool) :
    AvoidsNondegFourAP (swapColorWord w) ↔ AvoidsNondegFourAP w := by
  simp only [avoidsNondegFourAP_iff, zmodIsMonoFourAP_swapColorWord_iff]

@[simp, grind =] theorem avoidsNonzeroFourAP_smul_iff (g : DihedralGroup M) (w : ZMod M → Bool) :
    AvoidsNonzeroFourAP (g • w) ↔ AvoidsNonzeroFourAP w := by
  rcases g with k | k
  · exact avoidsNonzeroFourAP_rotWord_iff k w
  · exact avoidsNonzeroFourAP_reflWord_iff (-k) w

@[simp, grind =] theorem avoidsNondegFourAP_smul_iff (g : DihedralGroup M) (w : ZMod M → Bool) :
    AvoidsNondegFourAP (g • w) ↔ AvoidsNondegFourAP w := by
  rcases g with k | k
  · exact avoidsNondegFourAP_rotWord_iff k w
  · exact avoidsNondegFourAP_reflWord_iff (-k) w

@[simp, grind =] theorem avoidsNonzeroFourAP_prod_smul_iff
    (p : DihedralGroup M × Equiv.Perm Bool) (w : ZMod M → Bool) :
    AvoidsNonzeroFourAP (p • w) ↔ AvoidsNonzeroFourAP w := by
  have heq : p • w = ⇑p.2 ∘ (p.1 • w) := rfl
  rw [heq]
  have hcomp : AvoidsNonzeroFourAP (⇑p.2 ∘ (p.1 • w)) ↔ AvoidsNonzeroFourAP (p.1 • w) := by
    simp only [avoidsNonzeroFourAP_iff, zmodIsMonoFourAP_comp_injective p.2.injective]
  exact hcomp.trans (avoidsNonzeroFourAP_smul_iff p.1 w)

@[simp, grind =] theorem avoidsNondegFourAP_prod_smul_iff
    (p : DihedralGroup M × Equiv.Perm Bool) (w : ZMod M → Bool) :
    AvoidsNondegFourAP (p • w) ↔ AvoidsNondegFourAP w := by
  have heq : p • w = ⇑p.2 ∘ (p.1 • w) := rfl
  rw [heq]
  have hcomp : AvoidsNondegFourAP (⇑p.2 ∘ (p.1 • w)) ↔ AvoidsNondegFourAP (p.1 • w) := by
    simp only [avoidsNondegFourAP_iff, zmodIsMonoFourAP_comp_injective p.2.injective]
  exact hcomp.trans (avoidsNondegFourAP_smul_iff p.1 w)

/-- Induced scoped `MulAction` of `DihedralGroup M` on
`{w : ZMod M → Bool // AvoidsNonzeroFourAP w}`. -/
scoped instance instMulActionAvoidsNonzeroFourAP :
    MulAction (DihedralGroup M) {w : ZMod M → Bool // AvoidsNonzeroFourAP w} where
  smul g w := ⟨g • w.1, (avoidsNonzeroFourAP_smul_iff g w.1).mpr w.2⟩
  one_smul w := Subtype.ext (one_smul _ w.1)
  mul_smul g₁ g₂ w := Subtype.ext (mul_smul g₁ g₂ w.1)

@[simp, grind =] theorem coe_smul_avoidsNonzeroFourAP (g : DihedralGroup M)
    (w : {w : ZMod M → Bool // AvoidsNonzeroFourAP w}) :
    ((g • w : {w : ZMod M → Bool // AvoidsNonzeroFourAP w}) : ZMod M → Bool) = g • w.1 := rfl

/-- Induced scoped `MulAction` of `DihedralGroup M` on
`{w : ZMod M → Bool // AvoidsNondegFourAP w}`. -/
scoped instance instMulActionAvoidsNondegFourAP :
    MulAction (DihedralGroup M) {w : ZMod M → Bool // AvoidsNondegFourAP w} where
  smul g w := ⟨g • w.1, (avoidsNondegFourAP_smul_iff g w.1).mpr w.2⟩
  one_smul w := Subtype.ext (one_smul _ w.1)
  mul_smul g₁ g₂ w := Subtype.ext (mul_smul g₁ g₂ w.1)

@[simp, grind =] theorem coe_smul_avoidsNondegFourAP (g : DihedralGroup M)
    (w : {w : ZMod M → Bool // AvoidsNondegFourAP w}) :
    ((g • w : {w : ZMod M → Bool // AvoidsNondegFourAP w}) : ZMod M → Bool) = g • w.1 := rfl

/-- Induced scoped `MulAction` of `DihedralGroup M × Equiv.Perm Bool` on
`{w : ZMod M → Bool // AvoidsNonzeroFourAP w}`. -/
scoped instance instMulActionProdPermBoolAvoidsNonzeroFourAP :
    MulAction (DihedralGroup M × Equiv.Perm Bool)
      {w : ZMod M → Bool // AvoidsNonzeroFourAP w} where
  smul p w := ⟨p • w.1, (avoidsNonzeroFourAP_prod_smul_iff p w.1).mpr w.2⟩
  one_smul w := Subtype.ext (one_smul _ w.1)
  mul_smul p q w := Subtype.ext (mul_smul p q w.1)

@[simp, grind =] theorem coe_prod_smul_avoidsNonzeroFourAP (p : DihedralGroup M × Equiv.Perm Bool)
    (w : {w : ZMod M → Bool // AvoidsNonzeroFourAP w}) :
    ((p • w : {w : ZMod M → Bool // AvoidsNonzeroFourAP w}) : ZMod M → Bool) = p • w.1 := rfl

/-- Induced scoped `MulAction` of `DihedralGroup M × Equiv.Perm Bool` on
`{w : ZMod M → Bool // AvoidsNondegFourAP w}`. -/
scoped instance instMulActionProdPermBoolAvoidsNondegFourAP :
    MulAction (DihedralGroup M × Equiv.Perm Bool)
      {w : ZMod M → Bool // AvoidsNondegFourAP w} where
  smul p w := ⟨p • w.1, (avoidsNondegFourAP_prod_smul_iff p w.1).mpr w.2⟩
  one_smul w := Subtype.ext (one_smul _ w.1)
  mul_smul p q w := Subtype.ext (mul_smul p q w.1)

@[simp, grind =] theorem coe_prod_smul_avoidsNondegFourAP (p : DihedralGroup M × Equiv.Perm Bool)
    (w : {w : ZMod M → Bool // AvoidsNondegFourAP w}) :
    ((p • w : {w : ZMod M → Bool // AvoidsNondegFourAP w}) : ZMod M → Bool) = p • w.1 := rfl

end Invariance

end Papers.arxiv_2509_14595
