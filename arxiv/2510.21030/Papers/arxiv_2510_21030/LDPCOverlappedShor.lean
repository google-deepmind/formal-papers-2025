module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: En-Jui Chang, "Overlapped-repetition Shor
   codes achieving fourfold asymptotic rate", arXiv:2510.21030 (v2),
   https://arxiv.org/abs/2510.21030v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21030.CSSPrelims
public import Papers.arxiv_2510_21030.OverlappedRepetition

import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# LDPC-Outer Overlapped-Repetition Shor CSS Codes

This module formalizes Section IV.A (Eq. (11)) of En-Jui Chang, *"Overlapped-repetition Shor codes
achieving fourfold asymptotic rate"* (`arXiv:2510.21030v2`), on the canonical
`QuantumCoding.CSSCode` carrier under standard Lean axioms.

Replacing the outer overlapped-repetition layer by an arbitrary classical binary linear code
$C_{\mathrm{out}} = \ker H_{\mathrm{out}} \le \mathbb{F}_2^{n_{\mathrm{out}}}$ together with an
auxiliary $[d, 1, d]$ outer repetition code, concatenated with the $[k_i(d - \ell) + \ell, k_i, d]$
inner overlapped-repetition code ($k_i = n_{\mathrm{out}} + d - 1$), yields the commuting CSS code
`ldpcOverlappedShorCSS H_out d ℓ` with parameters $[[k_i(d - \ell) + \ell, k, d]]$ for any outer
parity-check matrix $H_{\mathrm{out}}$ (without requiring linearly independent rows).

Main results include `ldpcShorXMatrix`, `ldpcShorZMatrix`, `ldpcOverlappedShorCSS`,
`card_ldpcShorCoord`, `ldpcOverlappedShorCSS_commutes`, exact and upper-bound $X$-check weight
theorems (`ldpcOverlappedShorCSS_xCheckWeight_inl*`, `ldpcOverlappedShorCSS_xCheckWeight_inr*`),
`ldpcOverlappedShorCSS_logicalDim`, `ldpcOverlappedShorCSS_xDist`, `ldpcOverlappedShorCSS_zDist`,
`ldpcOverlappedShorCSS_dist`, `ldpcOverlappedShorCSS_pauliDistance`,
`exists_parityCheckMatrix_checkedBy`, `ldpcOverlappedShorCSS_of_isParityCheckMatrix`,
`exists_ldpcOverlappedShorCSS_of_linearCode`, `cssCodeRate_ldpcOverlappedShorCSS`,
`tendsto_ldpcOverlappedShorRate`, `ldpcOverlappedShorRate_limit_half_eq_two_div`,
`tendsto_ldpcOverlappedShorRate_half_of_even`, `shorRate_lt_outerRate_lt_ldpcOverlappedShorRate`,
and `shorRate_lt_outerHalfRate_lt_ldpcHalfRate`.
-/

public section

namespace Papers.arxiv_2510_21030

open Finset Matrix QuantumCoding TauCeti

/-! ### 1. Coordinate Carrier, Block-Level Lifting, and Auxiliary Repetition Generators -/

section CoordinatesAndLifting

/-- Number of unshared inner blocks $k_i = n_{\mathrm{out}} + d - 1$. -/
abbrev ldpcKi (n_out d : ℕ) : ℕ := n_out + d - 1

/-- Physical qubit coordinate type for the LDPC-outer overlapped-repetition Shor code. -/
abbrev LdpcShorCoord (n_out d ℓ : ℕ) : Type := OverlapCoord (ldpcKi n_out d) d ℓ

/-- The LDPC-outer overlapped-repetition Shor code has
$(n_{\mathrm{out}} + d - 1)(d - \ell) + \ell$ physical qubits. -/
theorem card_ldpcShorCoord (n_out d ℓ : ℕ) :
    Fintype.card (LdpcShorCoord n_out d ℓ) = (n_out + d - 1) * (d - ℓ) + ℓ :=
  card_overlapCoord (ldpcKi n_out d) d ℓ

private theorem lt_ldpcKi_of_lt {n_out d m : ℕ} (hm : m < n_out) (hd : 1 ≤ d) :
    m < ldpcKi n_out d := by
  dsimp [ldpcKi]; omega

/-- Any shifted auxiliary index $n_{\mathrm{out}} + m$ with $m < d - 1$ satisfies
$n_{\mathrm{out}} + m < k_i = n_{\mathrm{out}} + d - 1$. -/
theorem add_lt_ldpcKi {n_out d m : ℕ} (hm : m < d - 1) :
    n_out + m < ldpcKi n_out d := by
  dsimp [ldpcKi]; omega

/-- Block-level zero-extension linear map embedding `Fin n_out → ZMod 2` into the first `n_out`
coordinates of `Fin (ldpcKi n_out d) → ZMod 2`. -/
def extendOuterVector (n_out d : ℕ) :
    (Fin n_out → ZMod 2) →ₗ[ZMod 2] (Fin (ldpcKi n_out d) → ZMod 2) where
  toFun h B := if hB : B.val < n_out then h ⟨B.val, hB⟩ else 0
  map_add' _ _ := by ext B; dsimp; split_ifs <;> simp
  map_smul' _ _ := by ext B; dsimp; split_ifs <;> simp

/-- Coordinate evaluation of `extendOuterVector`. -/
@[simp]
theorem extendOuterVector_apply (n_out d : ℕ) (h : Fin n_out → ZMod 2)
    (B : Fin (ldpcKi n_out d)) :
    extendOuterVector n_out d h B = if hB : B.val < n_out then h ⟨B.val, hB⟩ else 0 := by rfl

private def restrictOuterVector (n_out d : ℕ) (hd : 1 ≤ d) :
    (Fin (ldpcKi n_out d) → ZMod 2) →ₗ[ZMod 2] (Fin n_out → ZMod 2) where
  toFun u i := u ⟨i.val, lt_ldpcKi_of_lt i.isLt hd⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem restrictOuterVector_extendOuterVector (n_out d : ℕ) (hd : 1 ≤ d)
    (h : Fin n_out → ZMod 2) :
    restrictOuterVector n_out d hd (extendOuterVector n_out d h) = h := by
  ext i; simp [restrictOuterVector, i.isLt]

private theorem extendOuterVector_injective {n_out d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (extendOuterVector n_out d) :=
  Function.LeftInverse.injective (restrictOuterVector_extendOuterVector n_out d hd)

private theorem sum_ite_lt_eq {M : Type*} [AddCommMonoid M] {n_out d : ℕ} (hd : 1 ≤ d)
    (f : Fin n_out → M) :
    (∑ B : Fin (ldpcKi n_out d), if hB : B.val < n_out then f ⟨B.val, hB⟩ else 0) =
      ∑ i : Fin n_out, f i := by
  have hfilter :
      (∑ B : Fin (ldpcKi n_out d), if hB : B.val < n_out then f ⟨B.val, hB⟩ else 0) =
        ∑ B ∈ Finset.univ.filter (fun B : Fin (ldpcKi n_out d) ↦ B.val < n_out),
          if hB : B.val < n_out then f ⟨B.val, hB⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    split_ifs <;> rfl
  rw [hfilter]
  symm
  refine Finset.sum_bij
    (fun (i : Fin n_out) _ ↦ (⟨i.val, lt_ldpcKi_of_lt i.isLt hd⟩ : Fin (ldpcKi n_out d)))
    (fun i _ ↦ by simp [i.isLt])
    (fun _ _ _ _ hEq ↦ Fin.ext (by simpa [Fin.ext_iff] using hEq))
    (fun B hB ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB
      exact ⟨⟨B.val, hB⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun i _ ↦ by simp [i.isLt])

private theorem sum_extendOuterVector {n_out d : ℕ} (hd : 1 ≤ d) (h : Fin n_out → ZMod 2) :
    (∑ B : Fin (ldpcKi n_out d), extendOuterVector n_out d h B) = ∑ i : Fin n_out, h i :=
  sum_ite_lt_eq hd h

private theorem hammingNorm_extendOuterVector {n_out d : ℕ} (hd : 1 ≤ d) (h : Fin n_out → ZMod 2) :
    hammingNorm (extendOuterVector n_out d h) = hammingNorm h := by
  simp only [hammingNorm, Finset.card_filter, extendOuterVector_apply]
  have hrew : ∀ B : Fin (ldpcKi n_out d),
      (if (if hB : B.val < n_out then h ⟨B.val, hB⟩ else 0) ≠ 0 then (1 : ℕ) else 0) =
        if hB : B.val < n_out then (if h ⟨B.val, hB⟩ ≠ 0 then 1 else 0) else 0 := by
    intro B; by_cases hB : B.val < n_out <;> simp [hB]
  simp_rw [hrew]
  exact sum_ite_lt_eq hd (fun i ↦ if h i ≠ 0 then (1 : ℕ) else 0)

/-- Linear map lifting an outer parity-check vector $h : \mathrm{Fin}\,n_{\mathrm{out}} \to
\mathbb{F}_2$ to `LdpcShorCoord n_out d ℓ` by repeating $h_B$ on unshared block
$B < n_{\mathrm{out}}$, placing $0$ on auxiliary blocks $B \ge n_{\mathrm{out}}$, and placing
$\sum_i h_i$ on the shared block. -/
def liftOuterLDPCVector (n_out d ℓ : ℕ) :
    (Fin n_out → ZMod 2) →ₗ[ZMod 2] (LdpcShorCoord n_out d ℓ → ZMod 2) where
  toFun h c :=
    match c with
    | .inl p => if hB : p.1.val < n_out then h ⟨p.1.val, hB⟩ else 0
    | .inr _ => ∑ i : Fin n_out, h i
  map_add' _ _ := by
    ext (p | s)
    · dsimp; split_ifs <;> simp
    · simp [Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext (p | s)
    · dsimp; split_ifs <;> simp
    · simp [Finset.mul_sum]

/-- Evaluation of `liftOuterLDPCVector` on an unshared inner coordinate `.inl p`. -/
@[simp]
theorem liftOuterLDPCVector_apply_inl (n_out d ℓ : ℕ) (h : Fin n_out → ZMod 2)
    (p : Fin (ldpcKi n_out d) × Fin (d - ℓ)) :
    liftOuterLDPCVector n_out d ℓ h (.inl p) =
      if hB : p.1.val < n_out then h ⟨p.1.val, hB⟩ else 0 := by rfl

/-- Evaluation of `liftOuterLDPCVector` on a shared inner coordinate `.inr s`. -/
@[simp]
theorem liftOuterLDPCVector_apply_inr (n_out d ℓ : ℕ) (h : Fin n_out → ZMod 2) (s : Fin ℓ) :
    liftOuterLDPCVector n_out d ℓ h (.inr s) = ∑ i : Fin n_out, h i := by rfl

/-- When $1 \le d$, `liftOuterLDPCVector` factors through `extendOuterVector` followed by
`overlapEncodeLinearMap`. -/
theorem liftOuterLDPCVector_eq_overlapEncodeLinearMap {n_out d ℓ : ℕ} (hd : 1 ≤ d)
    (h : Fin n_out → ZMod 2) :
    liftOuterLDPCVector n_out d ℓ h =
      overlapEncodeLinearMap (ldpcKi n_out d) d ℓ (extendOuterVector n_out d h) := by
  ext (p | s)
  · simp
  · rw [liftOuterLDPCVector_apply_inr, overlapEncodeLinearMap_apply_inr, sum_extendOuterVector hd]

/-- When $1 \le d$, every lifted outer parity-check vector lies in
`overlappedRepetitionCode (ldpcKi n_out d) d ℓ`. -/
theorem liftOuterLDPCVector_mem_overlappedRepetitionCode {n_out d ℓ : ℕ} (hd : 1 ≤ d)
    (h : Fin n_out → ZMod 2) :
    liftOuterLDPCVector n_out d ℓ h ∈ overlappedRepetitionCode (ldpcKi n_out d) d ℓ := by
  rw [liftOuterLDPCVector_eq_overlapEncodeLinearMap hd, mem_overlappedRepetitionCode_iff]
  exact ⟨extendOuterVector n_out d h, rfl⟩

private theorem sum_eq_natCast_hammingNorm {ι : Type*} [Fintype ι] (u : ι → ZMod 2) :
    ∑ i : ι, u i = (hammingNorm u : ZMod 2) := by
  simpa [dotProduct] using TauCeti.dotProduct_one_eq_hammingNorm u

/-- Exact Hamming weight formula for a lifted outer parity-check vector `liftOuterLDPCVector`. -/
theorem hammingNorm_liftOuterLDPCVector (n_out d ℓ : ℕ) (h : Fin n_out → ZMod 2) :
    hammingNorm (liftOuterLDPCVector n_out d ℓ h) =
      hammingNorm h * (d - ℓ) + (if (∑ i : Fin n_out, h i) ≠ 0 then ℓ else 0) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp only [Nat.zero_sub, mul_zero, zero_add, hammingNorm, Finset.card_filter]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hinl :
        (∑ B : Fin (ldpcKi n_out 0), ∑ j : Fin (0 - ℓ),
          if liftOuterLDPCVector n_out 0 ℓ h (.inl (B, j)) ≠ 0 then (1 : ℕ) else 0) = 0 := by
      simp
    rw [hinl, zero_add]
    simp only [liftOuterLDPCVector_apply_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    split_ifs <;> simp
  · rw [liftOuterLDPCVector_eq_overlapEncodeLinearMap hd, hammingNorm_overlapEncodeLinearMap,
      hammingNorm_extendOuterVector hd, sum_extendOuterVector hd]

/-- When an outer parity check $h$ has even Hamming weight, its lifted quantum $X$-stabilizer has
exact weight $\mathrm{wt}(h)(d - \ell)$. -/
theorem hammingNorm_liftOuterLDPCVector_of_even {n_out d ℓ : ℕ} {h : Fin n_out → ZMod 2}
    (h_even : Even (hammingNorm h)) :
    hammingNorm (liftOuterLDPCVector n_out d ℓ h) = hammingNorm h * (d - ℓ) := by
  rw [hammingNorm_liftOuterLDPCVector, sum_eq_natCast_hammingNorm,
    ZMod.natCast_eq_zero_iff_even.mpr h_even]
  simp

/-- When an outer parity check $h$ has odd Hamming weight, its lifted quantum $X$-stabilizer has
exact weight $\mathrm{wt}(h)(d - \ell) + \ell$. -/
theorem hammingNorm_liftOuterLDPCVector_of_odd {n_out d ℓ : ℕ} {h : Fin n_out → ZMod 2}
    (h_odd : Odd (hammingNorm h)) :
    hammingNorm (liftOuterLDPCVector n_out d ℓ h) = hammingNorm h * (d - ℓ) + ℓ := by
  rw [hammingNorm_liftOuterLDPCVector, sum_eq_natCast_hammingNorm]
  have hne : (hammingNorm h : ZMod 2) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff_even]; exact Nat.not_even_iff_odd.mpr h_odd
  simp [hne]

/-- The $r$-th block-level message generator ($0 \le r < d - 1$) of the auxiliary $[d, 1, d]$ outer
repetition code. -/
def ldpcAuxMessageGen (n_out d : ℕ) (r : Fin (d - 1)) : Fin (ldpcKi n_out d) → ZMod 2 :=
  if hr : r.val + 1 < d - 1 then
    Pi.single ⟨n_out + r.val, add_lt_ldpcKi r.isLt⟩ 1 +
      Pi.single ⟨n_out + (r.val + 1), add_lt_ldpcKi hr⟩ 1
  else
    Pi.single ⟨n_out + r.val, add_lt_ldpcKi r.isLt⟩ 1

/-- Definitional expansion of `ldpcAuxMessageGen`. -/
theorem ldpcAuxMessageGen_def (n_out d : ℕ) (r : Fin (d - 1)) :
    ldpcAuxMessageGen n_out d r =
      if hr : r.val + 1 < d - 1 then
        Pi.single ⟨n_out + r.val, add_lt_ldpcKi r.isLt⟩ 1 +
          Pi.single ⟨n_out + (r.val + 1), add_lt_ldpcKi hr⟩ 1
      else
        Pi.single ⟨n_out + r.val, add_lt_ldpcKi r.isLt⟩ 1 := by rfl

/-- The $r$-th physical $X$-stabilizer generator ($0 \le r < d - 1$) of the auxiliary $[d, 1, d]$
outer repetition code. -/
def ldpcAuxRepetitionXGen (n_out d ℓ : ℕ) (r : Fin (d - 1)) : LdpcShorCoord n_out d ℓ → ZMod 2 :=
  overlapEncodeLinearMap (ldpcKi n_out d) d ℓ (ldpcAuxMessageGen n_out d r)

/-- Definitional expansion of `ldpcAuxRepetitionXGen`. -/
theorem ldpcAuxRepetitionXGen_def (n_out d ℓ : ℕ) (r : Fin (d - 1)) :
    ldpcAuxRepetitionXGen n_out d ℓ r =
      overlapEncodeLinearMap (ldpcKi n_out d) d ℓ (ldpcAuxMessageGen n_out d r) := by rfl

/-- The auxiliary $[d, 1, d]$ outer repetition $X$-stabilizer subspace on `LdpcShorCoord n_out d ℓ`.
-/
def ldpcAuxRepetitionXSubmodule (n_out d ℓ : ℕ) :
    TauCeti.LinearCode (ZMod 2) (LdpcShorCoord n_out d ℓ) :=
  Submodule.span (ZMod 2) (Set.range (ldpcAuxRepetitionXGen n_out d ℓ))

/-- Definitional expansion of `ldpcAuxRepetitionXSubmodule`. -/
theorem ldpcAuxRepetitionXSubmodule_def (n_out d ℓ : ℕ) :
    ldpcAuxRepetitionXSubmodule n_out d ℓ =
      Submodule.span (ZMod 2) (Set.range (ldpcAuxRepetitionXGen n_out d ℓ)) := by rfl

private def ldpcAuxMessageSubmodule (n_out d : ℕ) :
    Submodule (ZMod 2) (Fin (ldpcKi n_out d) → ZMod 2) where
  carrier := {u | ∀ B : Fin (ldpcKi n_out d), B.val < n_out → u B = 0}
  add_mem' hu hv B hB := by simp [hu B hB, hv B hB]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hu B hB := by simp [hu B hB]

private theorem single_mem_span_ldpcAuxMessageGen (n_out d : ℕ) :
    ∀ k m (hm : m < d - 1), d - 1 - 1 - m = k →
      (Pi.single (⟨n_out + m, add_lt_ldpcKi hm⟩ : Fin (ldpcKi n_out d)) 1 :
        Fin (ldpcKi n_out d) → ZMod 2) ∈
        Submodule.span (ZMod 2) (Set.range (ldpcAuxMessageGen n_out d))
  | 0, m, hm, hk => by
    have hnot : ¬ (m + 1 < d - 1) := by omega
    have hgen : ldpcAuxMessageGen n_out d ⟨m, hm⟩ =
        Pi.single (⟨n_out + m, add_lt_ldpcKi hm⟩ : Fin (ldpcKi n_out d)) 1 := by
      rw [ldpcAuxMessageGen_def]; exact dite_eq_right_of_eq_false (eq_false hnot)
    rw [← hgen]; exact Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
  | k + 1, m, hm, hk => by
    have hlt : m + 1 < d - 1 := by omega
    have hgen : ldpcAuxMessageGen n_out d ⟨m, hm⟩ =
        Pi.single (⟨n_out + m, add_lt_ldpcKi hm⟩ : Fin (ldpcKi n_out d)) 1 +
          Pi.single (⟨n_out + (m + 1), add_lt_ldpcKi hlt⟩ : Fin (ldpcKi n_out d)) 1 := by
      rw [ldpcAuxMessageGen_def]; exact dite_eq_left_of_eq_true (eq_true hlt)
    have hnext := single_mem_span_ldpcAuxMessageGen n_out d k (m + 1) hlt (by omega)
    have hcur : ldpcAuxMessageGen n_out d ⟨m, hm⟩ ∈
        Submodule.span (ZMod 2) (Set.range (ldpcAuxMessageGen n_out d)) :=
      Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
    have hsum := Submodule.add_mem _ hcur hnext
    have hcancel : ldpcAuxMessageGen n_out d ⟨m, hm⟩ +
        Pi.single (⟨n_out + (m + 1), add_lt_ldpcKi hlt⟩ : Fin (ldpcKi n_out d)) 1 =
        Pi.single (⟨n_out + m, add_lt_ldpcKi hm⟩ : Fin (ldpcKi n_out d)) 1 := by
      rw [hgen]; ext B; simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rwa [hcancel] at hsum

private theorem span_ldpcAuxMessageGen_eq (n_out d : ℕ) :
    Submodule.span (ZMod 2) (Set.range (ldpcAuxMessageGen n_out d)) =
      ldpcAuxMessageSubmodule n_out d := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩ B hB
    rw [ldpcAuxMessageGen_def]
    have hne1 : B ≠ ⟨n_out + r.val, add_lt_ldpcKi r.isLt⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    split_ifs with hr
    · have hne2 : B ≠ ⟨n_out + (r.val + 1), add_lt_ldpcKi hr⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      simp [Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2]
    · simp [Pi.single_eq_of_ne hne1]
  · intro u hu
    rw [← Finset.univ_sum_single u]
    refine Submodule.sum_mem _ fun B _ ↦ ?_
    by_cases hB : B.val < n_out
    · rw [hu B hB, Pi.single_zero]; exact Submodule.zero_mem _
    · have hm : B.val - n_out < d - 1 := by have := B.isLt; dsimp [ldpcKi] at this; omega
      have hB_eq : B = ⟨n_out + (B.val - n_out), add_lt_ldpcKi hm⟩ := by ext; dsimp; omega
      have hsingle : Pi.single B (u B) = u B • Pi.single B (1 : ZMod 2) := by
        ext B'; simp [Pi.single_apply]
      rw [hsingle, hB_eq]
      exact Submodule.smul_mem _ (u _)
        (single_mem_span_ldpcAuxMessageGen n_out d (d - 1 - 1 - (B.val - n_out))
          (B.val - n_out) hm rfl)

private theorem ldpcAuxRepetitionXSubmodule_eq_map (n_out d ℓ : ℕ) :
    ldpcAuxRepetitionXSubmodule n_out d ℓ =
      (ldpcAuxMessageSubmodule n_out d).map (overlapEncodeLinearMap (ldpcKi n_out d) d ℓ) := by
  rw [ldpcAuxRepetitionXSubmodule_def, ← span_ldpcAuxMessageGen_eq, Submodule.map_span]
  congr 1; ext x; simp [ldpcAuxRepetitionXGen_def]

private def ldpcAuxMessageEquiv (n_out d : ℕ) :
    (Fin (d - 1) → ZMod 2) ≃ₗ[ZMod 2] ldpcAuxMessageSubmodule n_out d where
  toFun w :=
    ⟨fun B ↦ if hB : n_out ≤ B.val then
        w ⟨B.val - n_out, by have := B.isLt; dsimp [ldpcKi] at this; omega⟩ else 0,
      fun _ hB ↦ by simp [not_le_of_gt hB]⟩
  map_add' _ _ := by ext B; dsimp; split_ifs <;> simp
  map_smul' _ _ := by ext B; dsimp; split_ifs <;> simp
  invFun u r := u.1 ⟨n_out + r.val, add_lt_ldpcKi r.isLt⟩
  left_inv w := by ext r; simp
  right_inv u := by
    ext B; dsimp
    by_cases hB : n_out ≤ B.val
    · simp [hB]
    · simp [hB, (u.2 B (not_le.mp hB)).symm]

private theorem finrank_ldpcAuxMessageSubmodule (n_out d : ℕ) :
    Module.finrank (ZMod 2) (ldpcAuxMessageSubmodule n_out d) = d - 1 := by
  rw [← (ldpcAuxMessageEquiv n_out d).finrank_eq, Module.finrank_pi, Fintype.card_fin]

end CoordinatesAndLifting

/-! ### 2. Canonical CSS Code Construction, Commutativity, and Check Weights -/

section CSSConstruction

/-- $X$-stabilizer parity-check matrix of the LDPC-outer overlapped-repetition Shor CSS code:
row `.inl r` lifts row $r$ of `H_out`, and row `.inr r` is `ldpcAuxRepetitionXGen n_out d ℓ r`. -/
def ldpcShorXMatrix {m_out : Type*} {n_out : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (d ℓ : ℕ) :
    Matrix (m_out ⊕ Fin (d - 1)) (LdpcShorCoord n_out d ℓ) (ZMod 2) :=
  Matrix.of fun r c ↦
    match r with
    | .inl i => liftOuterLDPCVector n_out d ℓ (H_out.row i) c
    | .inr j => ldpcAuxRepetitionXGen n_out d ℓ j c

/-- Definitional expansion of `ldpcShorXMatrix`. -/
theorem ldpcShorXMatrix_def {m_out : Type*} {n_out : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (d ℓ : ℕ) :
    ldpcShorXMatrix H_out d ℓ =
      Matrix.of fun r c ↦
        match r with
        | .inl i => liftOuterLDPCVector n_out d ℓ (H_out.row i) c
        | .inr j => ldpcAuxRepetitionXGen n_out d ℓ j c := by rfl

/-- Entrywise evaluation of `ldpcShorXMatrix` on a lifted outer check row `.inl r`. -/
@[simp]
theorem ldpcShorXMatrix_apply_inl {m_out : Type*} {n_out : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (d ℓ : ℕ) (r : m_out)
    (c : LdpcShorCoord n_out d ℓ) :
    ldpcShorXMatrix H_out d ℓ (.inl r) c = liftOuterLDPCVector n_out d ℓ (H_out.row r) c := by rfl

/-- Entrywise evaluation of `ldpcShorXMatrix` on an auxiliary outer repetition row `.inr r`. -/
@[simp]
theorem ldpcShorXMatrix_apply_inr {m_out : Type*} {n_out : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (d ℓ : ℕ) (r : Fin (d - 1))
    (c : LdpcShorCoord n_out d ℓ) :
    ldpcShorXMatrix H_out d ℓ (.inr r) c = ldpcAuxRepetitionXGen n_out d ℓ r c := by rfl

/-- Row `.inl r` of `ldpcShorXMatrix` is `liftOuterLDPCVector n_out d ℓ (H_out.row r)`. -/
@[simp]
theorem row_ldpcShorXMatrix_inl {m_out : Type*} {n_out : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (d ℓ : ℕ) (r : m_out) :
    (ldpcShorXMatrix H_out d ℓ).row (.inl r) = liftOuterLDPCVector n_out d ℓ (H_out.row r) := by rfl

/-- Row `.inr r` of `ldpcShorXMatrix` is `ldpcAuxRepetitionXGen n_out d ℓ r`. -/
@[simp]
theorem row_ldpcShorXMatrix_inr {m_out : Type*} {n_out : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (d ℓ : ℕ) (r : Fin (d - 1)) :
    (ldpcShorXMatrix H_out d ℓ).row (.inr r) = ldpcAuxRepetitionXGen n_out d ℓ r := by rfl

/-- $Z$-stabilizer parity-check matrix of the LDPC-outer overlapped-repetition Shor CSS code. -/
def ldpcShorZMatrix (n_out d ℓ : ℕ) :
    Matrix (OverlapCheckIdx (ldpcKi n_out d) d ℓ) (LdpcShorCoord n_out d ℓ) (ZMod 2) :=
  overlapParityCheckMatrix (ldpcKi n_out d) d ℓ

/-- Definitional expansion of `ldpcShorZMatrix`. -/
theorem ldpcShorZMatrix_def (n_out d ℓ : ℕ) :
    ldpcShorZMatrix n_out d ℓ = overlapParityCheckMatrix (ldpcKi n_out d) d ℓ := by rfl

/-- Entrywise evaluation of `ldpcShorZMatrix`. -/
@[simp]
theorem ldpcShorZMatrix_apply (n_out d ℓ : ℕ) (r : OverlapCheckIdx (ldpcKi n_out d) d ℓ)
    (c : LdpcShorCoord n_out d ℓ) :
    ldpcShorZMatrix n_out d ℓ r c = overlapParityCheckMatrix (ldpcKi n_out d) d ℓ r c := by rfl

/-- The LDPC-outer overlapped-repetition Shor CSS code associated with an outer binary
parity-check matrix `H_out` and inner overlap parameters $d, \ell$. -/
def ldpcOverlappedShorCSS {m_out : Type*} {n_out : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (d ℓ : ℕ) :
    QuantumCoding.CSSCode (LdpcShorCoord n_out d ℓ) (m_out ⊕ Fin (d - 1))
      (OverlapCheckIdx (ldpcKi n_out d) d ℓ) :=
  ⟨ldpcShorXMatrix H_out d ℓ, ldpcShorZMatrix n_out d ℓ⟩

/-- Definitional expansion of `ldpcOverlappedShorCSS`. -/
theorem ldpcOverlappedShorCSS_def {m_out : Type*} {n_out : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (d ℓ : ℕ) :
    ldpcOverlappedShorCSS H_out d ℓ = ⟨ldpcShorXMatrix H_out d ℓ, ldpcShorZMatrix n_out d ℓ⟩ := by
  rfl

/-- The $X$-check matrix of `ldpcOverlappedShorCSS H_out d ℓ` is `ldpcShorXMatrix H_out d ℓ`. -/
@[simp]
theorem ldpcOverlappedShorCSS_hX {m_out : Type*} {n_out : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (d ℓ : ℕ) :
    (ldpcOverlappedShorCSS H_out d ℓ).hX = ldpcShorXMatrix H_out d ℓ := by rfl

/-- The $Z$-check matrix of `ldpcOverlappedShorCSS H_out d ℓ` is `ldpcShorZMatrix n_out d ℓ`. -/
@[simp]
theorem ldpcOverlappedShorCSS_hZ {m_out : Type*} {n_out : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (d ℓ : ℕ) :
    (ldpcOverlappedShorCSS H_out d ℓ).hZ = ldpcShorZMatrix n_out d ℓ := by rfl

/-- For $1 \le d - \ell$ and $1 \le \ell$, `ldpcOverlappedShorCSS H_out d ℓ` satisfies the CSS
commutativity condition $H_X H_Z^{\mathsf{T}} = 0$. -/
theorem ldpcOverlappedShorCSS_commutes {m_out : Type*} {n_out d ℓ : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (ldpcOverlappedShorCSS H_out d ℓ).Commutes := by
  have hd : 1 ≤ d := by omega
  refine cssCode_commutes_of_dotProduct fun j k ↦ ?_
  have hmem : (ldpcOverlappedShorCSS H_out d ℓ).hX.row j ∈
      overlappedRepetitionCode (ldpcKi n_out d) d ℓ := by
    rcases j with r | r
    · rw [ldpcOverlappedShorCSS_hX, row_ldpcShorXMatrix_inl]
      exact liftOuterLDPCVector_mem_overlappedRepetitionCode hd (H_out.row r)
    · rw [ldpcOverlappedShorCSS_hX, row_ldpcShorXMatrix_inr, mem_overlappedRepetitionCode_iff]
      exact ⟨ldpcAuxMessageGen n_out d r, (ldpcAuxRepetitionXGen_def n_out d ℓ r).symm⟩
  rw [← checkedBy_overlapParityCheckMatrix hdℓ hℓ, Matrix.mem_checkedBy_iff] at hmem
  have hk := congrFun hmem k
  rw [Pi.zero_apply, Matrix.mulVec] at hk
  rw [ldpcOverlappedShorCSS_hZ, ldpcShorZMatrix_def, dotProduct_comm]
  exact hk

/-- Exact weight of a lifted outer $X$-check `.inl r` in `ldpcOverlappedShorCSS H_out d ℓ`. -/
theorem ldpcOverlappedShorCSS_xCheckWeight_inl {m_out : Type*} {n_out : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (d ℓ : ℕ) (r : m_out) :
    (ldpcOverlappedShorCSS H_out d ℓ).xCheckWeight (.inl r) =
      hammingNorm (H_out.row r) * (d - ℓ) +
        (if (∑ i : Fin n_out, H_out.row r i) ≠ 0 then ℓ else 0) := by
  rw [CSSCode.xCheckWeight_eq_hammingNorm, ldpcOverlappedShorCSS_hX, row_ldpcShorXMatrix_inl,
    hammingNorm_liftOuterLDPCVector]

/-- Exact weight of a lifted outer $X$-check `.inl r` when row $r$ of `H_out` has even weight. -/
theorem ldpcOverlappedShorCSS_xCheckWeight_inl_of_even {m_out : Type*} {n_out d ℓ : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (r : m_out)
    (heven : Even (hammingNorm (H_out.row r))) :
    (ldpcOverlappedShorCSS H_out d ℓ).xCheckWeight (.inl r) =
      hammingNorm (H_out.row r) * (d - ℓ) := by
  rw [CSSCode.xCheckWeight_eq_hammingNorm, ldpcOverlappedShorCSS_hX, row_ldpcShorXMatrix_inl,
    hammingNorm_liftOuterLDPCVector_of_even heven]

/-- Exact weight of a lifted outer $X$-check `.inl r` when row $r$ of `H_out` has odd weight. -/
theorem ldpcOverlappedShorCSS_xCheckWeight_inl_of_odd {m_out : Type*} {n_out d ℓ : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (r : m_out)
    (hodd : Odd (hammingNorm (H_out.row r))) :
    (ldpcOverlappedShorCSS H_out d ℓ).xCheckWeight (.inl r) =
      hammingNorm (H_out.row r) * (d - ℓ) + ℓ := by
  rw [CSSCode.xCheckWeight_eq_hammingNorm, ldpcOverlappedShorCSS_hX, row_ldpcShorXMatrix_inl,
    hammingNorm_liftOuterLDPCVector_of_odd hodd]

/-- When $\ell \le d / 2$ and the outer maximum parity-check weight $w$ is even, every lifted outer
$X$-check whose underlying row has weight at most $w$ has quantum stabilizer weight at most
$w(d - \ell)$. -/
theorem ldpcOverlappedShorCSS_xCheckWeight_inl_le_of_even_max {m_out : Type*} {n_out d ℓ w : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (r : m_out) (hℓ : ℓ ≤ d / 2)
    (hw : hammingNorm (H_out.row r) ≤ w) (heven : Even w) :
    (ldpcOverlappedShorCSS H_out d ℓ).xCheckWeight (.inl r) ≤ w * (d - ℓ) := by
  rcases Nat.even_or_odd (hammingNorm (H_out.row r)) with hr_even | hr_odd
  · rw [ldpcOverlappedShorCSS_xCheckWeight_inl_of_even H_out r hr_even]
    exact Nat.mul_le_mul_right (d - ℓ) hw
  · rw [ldpcOverlappedShorCSS_xCheckWeight_inl_of_odd H_out r hr_odd]
    rcases heven with ⟨a, ha⟩
    rcases hr_odd with ⟨b, hb⟩
    have hsucc : hammingNorm (H_out.row r) + 1 ≤ w := by omega
    have hℓ_le : ℓ ≤ d - ℓ := by omega
    calc hammingNorm (H_out.row r) * (d - ℓ) + ℓ
        ≤ hammingNorm (H_out.row r) * (d - ℓ) + (d - ℓ) := Nat.add_le_add_left hℓ_le _
      _ = (hammingNorm (H_out.row r) + 1) * (d - ℓ) := by ring
      _ ≤ w * (d - ℓ) := Nat.mul_le_mul_right (d - ℓ) hsucc

/-- If row $r$ of `H_out` has weight at most $w$, then the lifted outer $X$-check `.inl r` has
quantum stabilizer weight at most $w(d - \ell) + \ell$. -/
theorem ldpcOverlappedShorCSS_xCheckWeight_inl_le {m_out : Type*} {n_out d ℓ w : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (r : m_out)
    (hw : hammingNorm (H_out.row r) ≤ w) :
    (ldpcOverlappedShorCSS H_out d ℓ).xCheckWeight (.inl r) ≤ w * (d - ℓ) + ℓ := by
  rw [ldpcOverlappedShorCSS_xCheckWeight_inl]
  have hmul : hammingNorm (H_out.row r) * (d - ℓ) ≤ w * (d - ℓ) := Nat.mul_le_mul_right (d - ℓ) hw
  split_ifs <;> omega

/-- Each of the first $d - 2$ auxiliary outer repetition $X$-checks `.inr r` ($r + 1 < d - 1$) has
weight $2(d - \ell)$. -/
theorem ldpcOverlappedShorCSS_xCheckWeight_inr_of_lt {m_out : Type*} {n_out d ℓ : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (r : Fin (d - 1)) (hr : r.val + 1 < d - 1) :
    (ldpcOverlappedShorCSS H_out d ℓ).xCheckWeight (.inr r) = 2 * (d - ℓ) := by
  rw [CSSCode.xCheckWeight_eq_hammingNorm, ldpcOverlappedShorCSS_hX, row_ldpcShorXMatrix_inr,
    ldpcAuxRepetitionXGen_def, ldpcAuxMessageGen_def]
  rw [dite_eq_left_of_eq_true (eq_true hr)]
  have hne : (⟨n_out + r.val, add_lt_ldpcKi r.isLt⟩ : Fin (ldpcKi n_out d)) ≠
      ⟨n_out + (r.val + 1), add_lt_ldpcKi hr⟩ := fun hEq ↦ by
    have hval := congrArg Fin.val hEq; dsimp at hval; omega
  exact hammingNorm_overlapEncodeLinearMap_pair_add hne

/-- The final auxiliary outer repetition $X$-check `.inr r` ($r + 1 = d - 1$) has weight $d$
whenever $\ell \le d$. -/
theorem ldpcOverlappedShorCSS_xCheckWeight_inr_of_last {m_out : Type*} {n_out d ℓ : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (r : Fin (d - 1))
    (hr : ¬ (r.val + 1 < d - 1)) (hℓ : ℓ ≤ d) :
    (ldpcOverlappedShorCSS H_out d ℓ).xCheckWeight (.inr r) = d := by
  rw [CSSCode.xCheckWeight_eq_hammingNorm, ldpcOverlappedShorCSS_hX, row_ldpcShorXMatrix_inr,
    ldpcAuxRepetitionXGen_def, ldpcAuxMessageGen_def]
  rw [dite_eq_right_of_eq_false (eq_false hr)]
  exact hammingNorm_overlapEncodeLinearMap_single (ldpcKi n_out d) hℓ
    ⟨n_out + r.val, add_lt_ldpcKi r.isLt⟩

end CSSConstruction

/-! ### 3. Stabilizer / Normalizer Subspaces and Logical Dimension -/

section SubspacesAndLogicalDim

private theorem sup_map_extendOuterVector_ldpcAuxMessageSubmodule {n_out d : ℕ}
    (C_out : TauCeti.LinearCode (ZMod 2) (Fin n_out)) (hd : 1 ≤ d) :
    C_out.euclideanDual.map (extendOuterVector n_out d) ⊔ ldpcAuxMessageSubmodule n_out d =
      C_out.euclideanDual.comap (restrictOuterVector n_out d hd) := by
  ext u
  rw [Submodule.mem_comap]
  constructor
  · intro hu
    rcases Submodule.mem_sup.mp hu with ⟨_, ⟨h, hh, rfl⟩, z, hz, rfl⟩
    rw [map_add, restrictOuterVector_extendOuterVector]
    have hz0 : restrictOuterVector n_out d hd z = 0 := by
      ext i; exact hz ⟨i.val, lt_ldpcKi_of_lt i.isLt hd⟩ i.isLt
    rwa [hz0, add_zero]
  · intro hu
    let h := restrictOuterVector n_out d hd u
    have hmem2 : u + extendOuterVector n_out d h ∈ ldpcAuxMessageSubmodule n_out d := by
      intro B hB; simp [h, restrictOuterVector, hB, CharTwo.add_self_eq_zero]
    have hdecomp : extendOuterVector n_out d h + (u + extendOuterVector n_out d h) = u := by
      ext B; simp only [Pi.add_apply]
      rw [add_comm (u B), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [← hdecomp]
    exact Submodule.add_mem_sup ⟨h, hu, rfl⟩ hmem2

/-- For any finite row-indexed outer parity-check matrix `H_out`, the $X$-stabilizer code of
`ldpcOverlappedShorCSS H_out d ℓ` is generated by the lifted Euclidean dual of `H_out.checkedBy`
together with `ldpcAuxRepetitionXSubmodule n_out d ℓ`. -/
theorem ldpcOverlappedShorCSS_xStabilizerCode {m_out : Type*} [Fintype m_out] {n_out d ℓ : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) :
    (ldpcOverlappedShorCSS H_out d ℓ).xStabilizerCode =
      H_out.checkedBy.euclideanDual.map (liftOuterLDPCVector n_out d ℓ) ⊔
        ldpcAuxRepetitionXSubmodule n_out d ℓ := by
  rw [CSSCode.xStabilizerCode_def, ldpcOverlappedShorCSS_hX, Matrix.generatedBy_eq_span_rows]
  have hrange : Set.range (ldpcShorXMatrix H_out d ℓ).row =
      Set.range (fun r : m_out ↦ liftOuterLDPCVector n_out d ℓ (H_out.row r)) ∪
        Set.range (ldpcAuxRepetitionXGen n_out d ℓ) := by
    ext x
    simp only [Set.mem_range, Set.mem_union, Sum.exists, row_ldpcShorXMatrix_inl,
      row_ldpcShorXMatrix_inr]
  rw [hrange, Submodule.span_union, ← ldpcAuxRepetitionXSubmodule_def]
  congr 1
  have himg : Set.range (fun r : m_out ↦ liftOuterLDPCVector n_out d ℓ (H_out.row r)) =
      liftOuterLDPCVector n_out d ℓ '' Set.range H_out.row := by ext x; simp
  rw [himg, ← Submodule.map_span, ← Matrix.generatedBy_eq_span_rows,
    Matrix.checkedBy_eq_euclideanDual_generatedBy, Submodule.euclideanDual_euclideanDual]

private theorem ldpcOverlappedShorCSS_xStabilizerCode_eq_map {m_out : Type*} [Fintype m_out]
    {n_out d ℓ : ℕ} (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (hd : 1 ≤ d) :
    (ldpcOverlappedShorCSS H_out d ℓ).xStabilizerCode =
      (H_out.checkedBy.euclideanDual.comap (restrictOuterVector n_out d hd)).map
        (overlapEncodeLinearMap (ldpcKi n_out d) d ℓ) := by
  rw [ldpcOverlappedShorCSS_xStabilizerCode,
    ← sup_map_extendOuterVector_ldpcAuxMessageSubmodule H_out.checkedBy hd, Submodule.map_sup,
    ← ldpcAuxRepetitionXSubmodule_eq_map]
  congr 1; ext x; simp [liftOuterLDPCVector_eq_overlapEncodeLinearMap hd]

/-- For $1 \le d - \ell$ and $1 \le \ell$, the $Z$-stabilizer code of
`ldpcOverlappedShorCSS H_out d ℓ` equals
`(overlappedRepetitionCode (ldpcKi n_out d) d ℓ).euclideanDual`. -/
theorem ldpcOverlappedShorCSS_zStabilizerCode {m_out : Type*} {n_out d ℓ : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (ldpcOverlappedShorCSS H_out d ℓ).zStabilizerCode =
      (overlappedRepetitionCode (ldpcKi n_out d) d ℓ).euclideanDual := by
  rw [CSSCode.zStabilizerCode_def, ldpcOverlappedShorCSS_hZ, ldpcShorZMatrix_def,
    generatedBy_overlapParityCheckMatrix hdℓ hℓ]

/-- For $1 \le d - \ell$ and $1 \le \ell$, the $X$-normalizer code of
`ldpcOverlappedShorCSS H_out d ℓ` is `overlappedRepetitionCode (ldpcKi n_out d) d ℓ`. -/
theorem ldpcOverlappedShorCSS_xNormalizerCode {m_out : Type*} {n_out d ℓ : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (ldpcOverlappedShorCSS H_out d ℓ).xNormalizerCode =
      overlappedRepetitionCode (ldpcKi n_out d) d ℓ := by
  rw [CSSCode.xNormalizerCode_def, ldpcOverlappedShorCSS_hZ, ldpcShorZMatrix_def,
    checkedBy_overlapParityCheckMatrix hdℓ hℓ]

private theorem finrank_ldpcOverlappedShorCSS_xStabilizerCode {m_out : Type*} [Fintype m_out]
    {n_out d ℓ : ℕ} (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (hdℓ : 1 ≤ d - ℓ) :
    Module.finrank (ZMod 2) (ldpcOverlappedShorCSS H_out d ℓ).xStabilizerCode =
      (n_out - Module.finrank (ZMod 2) H_out.checkedBy) + (d - 1) := by
  have hd : 1 ≤ d := by omega
  have hlt : ℓ < d := by omega
  rw [ldpcOverlappedShorCSS_xStabilizerCode_eq_map H_out hd,
    ← (Submodule.equivMapOfInjective _ (overlapEncodeLinearMap_injective hlt) _).finrank_eq,
    ← sup_map_extendOuterVector_ldpcAuxMessageSubmodule H_out.checkedBy hd]
  have hdisj :
      Disjoint (H_out.checkedBy.euclideanDual.map (extendOuterVector n_out d))
        (ldpcAuxMessageSubmodule n_out d) := by
    rw [Submodule.disjoint_def]
    rintro u ⟨h, _, rfl⟩ hu
    have hh0 : h = 0 := by
      ext i
      simpa [i.isLt] using hu ⟨i.val, lt_ldpcKi_of_lt i.isLt hd⟩ i.isLt
    simp [hh0]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (H_out.checkedBy.euclideanDual.map (extendOuterVector n_out d))
    (ldpcAuxMessageSubmodule n_out d)
  rw [hdisj.eq_bot, finrank_bot, add_zero,
    ← (Submodule.equivMapOfInjective _ (extendOuterVector_injective hd) _).finrank_eq,
    finrank_ldpcAuxMessageSubmodule] at hsup
  have hdual := Submodule.finrank_add_finrank_euclideanDual H_out.checkedBy
  rw [Fintype.card_fin] at hdual
  omega

private theorem finrank_ldpcOverlappedShorCSS_zStabilizerCode {m_out : Type*} {n_out d ℓ : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    Module.finrank (ZMod 2) (ldpcOverlappedShorCSS H_out d ℓ).zStabilizerCode =
      (n_out + d - 1) * (d - ℓ - 1) + ℓ := by
  rw [ldpcOverlappedShorCSS_zStabilizerCode H_out hdℓ hℓ]
  have hsum := Submodule.finrank_add_finrank_euclideanDual
    (overlappedRepetitionCode (ldpcKi n_out d) d ℓ)
  rw [finrank_overlappedRepetitionCode (by omega), card_overlapCoord] at hsum
  have hsub := card_overlapCheckIdx_eq_sub (k := ldpcKi n_out d) hdℓ hℓ
  rw [card_overlapCheckIdx hℓ] at hsub
  exact (Nat.eq_sub_of_add_eq' hsum).trans hsub.symm

/-- For any finite row-indexed outer parity-check matrix `H_out`, $1 \le d - \ell$, and
$1 \le \ell$, the logical dimension of `ldpcOverlappedShorCSS H_out d ℓ` equals
$\dim_{\mathbb{F}_2}(\ker H_{\mathrm{out}})$. -/
theorem ldpcOverlappedShorCSS_logicalDim {m_out : Type*} [Finite m_out] {n_out d ℓ : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    (ldpcOverlappedShorCSS H_out d ℓ).logicalDim = Module.finrank (ZMod 2) H_out.checkedBy := by
  have : Fintype m_out := Fintype.ofFinite m_out
  rw [CSSCode.logicalDim_def, card_ldpcShorCoord, ← Matrix.finrank_generatedBy,
    ← Matrix.finrank_generatedBy, ← CSSCode.xStabilizerCode_def, ← CSSCode.zStabilizerCode_def,
    finrank_ldpcOverlappedShorCSS_xStabilizerCode H_out hdℓ,
    finrank_ldpcOverlappedShorCSS_zStabilizerCode H_out hdℓ hℓ]
  have hle : Module.finrank (ZMod 2) H_out.checkedBy ≤ n_out := by
    have := H_out.checkedBy.finrank_le
    rw [Module.finrank_pi, Fintype.card_fin] at this
    exact this
  have hmul : (n_out + d - 1) * (d - ℓ) =
      (n_out + d - 1) * (d - ℓ - 1) + (n_out + d - 1) := by
    have : d - ℓ = (d - ℓ - 1) + 1 := by omega
    conv_lhs => rw [this]
    ring
  omega

end SubspacesAndLogicalDim

/-! ### 4. Quantum Distances ($d_X$, $d_Z$, $d$, and Pauli Distance) -/

section QuantumDistances

private theorem exists_xLogical_weight_d {m_out : Type*} [Fintype m_out] {n_out d ℓ : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (hd : 1 ≤ d) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ d / 2)
    (hC_ne_bot : H_out.checkedBy ≠ ⊥) :
    ∃ x ∈ (ldpcOverlappedShorCSS H_out d ℓ).xNormalizerCode,
      x ∉ (ldpcOverlappedShorCSS H_out d ℓ).xStabilizerCode ∧ hammingNorm x = d := by
  have hlt : ℓ < d := by omega
  have hdℓ : 1 ≤ d - ℓ := by omega
  have hex : ∃ i₀ : Fin n_out,
      (Pi.single i₀ 1 : Fin n_out → ZMod 2) ∉ H_out.checkedBy.euclideanDual := by
    by_contra h; push Not at h
    have htop : H_out.checkedBy.euclideanDual = ⊤ := eq_top_iff.mpr fun v _ ↦ by
      rw [← Finset.univ_sum_single v]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      have hs : Pi.single i (v i) = v i • Pi.single i (1 : ZMod 2) := by
        ext j; simp [Pi.single_apply]
      rw [hs]; exact Submodule.smul_mem _ (v i) (h i)
    have hdual := Submodule.finrank_add_finrank_euclideanDual H_out.checkedBy
    rw [htop, finrank_top, Module.finrank_pi, Fintype.card_fin] at hdual
    exact hC_ne_bot (Submodule.finrank_eq_zero.mp (by omega))
  rcases hex with ⟨i₀, hi₀⟩
  let B₀ : Fin (ldpcKi n_out d) := ⟨i₀.val, lt_ldpcKi_of_lt i₀.isLt hd⟩
  let x₀ := overlapEncodeLinearMap (ldpcKi n_out d) d ℓ (Pi.single B₀ 1)
  refine ⟨x₀, ?_, ?_, hammingNorm_overlapEncodeLinearMap_single (ldpcKi n_out d) hlt.le B₀⟩
  · rw [ldpcOverlappedShorCSS_xNormalizerCode H_out hdℓ hℓ1, mem_overlappedRepetitionCode_iff]
    exact ⟨Pi.single B₀ 1, rfl⟩
  · rw [ldpcOverlappedShorCSS_xStabilizerCode_eq_map H_out hd, Submodule.mem_map]
    rintro ⟨u, hu, hEq⟩
    have hu_eq : u = Pi.single B₀ 1 := overlapEncodeLinearMap_injective hlt hEq
    subst hu_eq
    rw [Submodule.mem_comap] at hu
    have hres : restrictOuterVector n_out d hd (Pi.single B₀ 1) = Pi.single i₀ 1 := by
      ext i; simp [restrictOuterVector, B₀, Pi.single_apply, Fin.ext_iff]
    rw [hres] at hu
    exact hi₀ hu

/-- For $1 \le d$, $1 \le \ell$, $\ell \le d / 2$, and $\ker H_{\mathrm{out}} \ne \bot$, the
$X$-distance of `ldpcOverlappedShorCSS H_out d ℓ` equals $d$. -/
theorem ldpcOverlappedShorCSS_xDist {m_out : Type*} [Fintype m_out] {n_out d ℓ : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (hd : 1 ≤ d) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ d / 2)
    (hC_ne_bot : H_out.checkedBy ≠ ⊥) :
    (ldpcOverlappedShorCSS H_out d ℓ).xDist = d := by
  have hdℓ : 1 ≤ d - ℓ := by omega
  refine xDist_eq_of_bounds ?_ (exists_xLogical_weight_d H_out hd hℓ1 hℓ2 hC_ne_bot)
  intro x hx_norm hx_not_stab
  rw [ldpcOverlappedShorCSS_xNormalizerCode H_out hdℓ hℓ1,
    mem_overlappedRepetitionCode_iff] at hx_norm
  rcases hx_norm with ⟨u, rfl⟩
  have hu_ne : u ≠ 0 := by
    rintro rfl; apply hx_not_stab; rw [map_zero]
    exact (ldpcOverlappedShorCSS H_out d ℓ).xStabilizerCode.zero_mem
  exact le_hammingNorm_overlapEncodeLinearMap hu_ne hℓ2

/-- Effective block-syndrome map associating to any physical $Z$-error vector its $k_i$ combined
unshared-plus-shared block parities. -/
def ldpcBlockSyndrome (n_out d ℓ : ℕ) (v : LdpcShorCoord n_out d ℓ → ZMod 2)
    (B : Fin (ldpcKi n_out d)) : ZMod 2 :=
  (∑ j : Fin (d - ℓ), v (.inl (B, j))) + (∑ s : Fin ℓ, v (.inr s))

/-- Coordinate evaluation of `ldpcBlockSyndrome`. -/
@[simp]
theorem ldpcBlockSyndrome_apply (n_out d ℓ : ℕ) (v : LdpcShorCoord n_out d ℓ → ZMod 2)
    (B : Fin (ldpcKi n_out d)) :
    ldpcBlockSyndrome n_out d ℓ v B =
      (∑ j : Fin (d - ℓ), v (.inl (B, j))) + (∑ s : Fin ℓ, v (.inr s)) := by rfl

/-- Adjointness identity between `overlapEncodeLinearMap` and `ldpcBlockSyndrome`. -/
theorem dotProduct_overlapEncodeLinearMap_eq_ldpcBlockSyndrome (n_out d ℓ : ℕ)
    (u : Fin (ldpcKi n_out d) → ZMod 2) (v : LdpcShorCoord n_out d ℓ → ZMod 2) :
    overlapEncodeLinearMap (ldpcKi n_out d) d ℓ u ⬝ᵥ v =
      u ⬝ᵥ ldpcBlockSyndrome n_out d ℓ v := by
  simp only [dotProduct, ldpcBlockSyndrome_apply]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [overlapEncodeLinearMap_apply_inl, overlapEncodeLinearMap_apply_inr, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  congr 1; exact Finset.sum_comm

/-- For $1 \le d - \ell$ and $1 \le \ell$, a physical vector $v$ lies in `zStabilizerCode` of
`ldpcOverlappedShorCSS H_out d ℓ` if and only if `ldpcBlockSyndrome n_out d ℓ v = 0`. -/
theorem mem_ldpcOverlappedShorCSS_zStabilizerCode_iff {m_out : Type*} {n_out d ℓ : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ)
    (v : LdpcShorCoord n_out d ℓ → ZMod 2) :
    v ∈ (ldpcOverlappedShorCSS H_out d ℓ).zStabilizerCode ↔
      ldpcBlockSyndrome n_out d ℓ v = 0 := by
  rw [ldpcOverlappedShorCSS_zStabilizerCode H_out hdℓ hℓ, Submodule.mem_euclideanDual]
  constructor
  · intro hv; ext B
    have hdot := hv (overlapEncodeLinearMap (ldpcKi n_out d) d ℓ (Pi.single B 1))
      (mem_overlappedRepetitionCode_iff.mpr ⟨Pi.single B 1, rfl⟩)
    rw [dotProduct_overlapEncodeLinearMap_eq_ldpcBlockSyndrome] at hdot
    simpa using hdot
  · intro h0 x hx
    rcases mem_overlappedRepetitionCode_iff.mp hx with ⟨u, rfl⟩
    rw [dotProduct_overlapEncodeLinearMap_eq_ldpcBlockSyndrome, h0, dotProduct_zero]

/-- When $1 \le d$, a physical vector $v$ lies in `zNormalizerCode` of
`ldpcOverlappedShorCSS H_out d ℓ` if and only if its effective block syndrome lies in
`H_out.checkedBy.map (extendOuterVector n_out d)`. -/
theorem mem_ldpcOverlappedShorCSS_zNormalizerCode_iff {m_out : Type*} [Finite m_out]
    {n_out d ℓ : ℕ} (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (hd : 1 ≤ d)
    (v : LdpcShorCoord n_out d ℓ → ZMod 2) :
    v ∈ (ldpcOverlappedShorCSS H_out d ℓ).zNormalizerCode ↔
      ldpcBlockSyndrome n_out d ℓ v ∈ H_out.checkedBy.map (extendOuterVector n_out d) := by
  have : Fintype m_out := Fintype.ofFinite m_out
  rw [CSSCode.zNormalizerCode_eq_euclideanDual_xStabilizerCode,
    ldpcOverlappedShorCSS_xStabilizerCode_eq_map H_out hd, Submodule.mem_euclideanDual]
  constructor
  · intro hv
    have haux : ∀ B : Fin (ldpcKi n_out d), n_out ≤ B.val →
        ldpcBlockSyndrome n_out d ℓ v B = 0 := by
      intro B hB
      have hmem : (Pi.single B 1 : Fin (ldpcKi n_out d) → ZMod 2) ∈
          H_out.checkedBy.euclideanDual.comap (restrictOuterVector n_out d hd) := by
        rw [Submodule.mem_comap]
        have hzero : restrictOuterVector n_out d hd (Pi.single B 1) = 0 := by
          ext i
          have hne : (⟨i.val, lt_ldpcKi_of_lt i.isLt hd⟩ : Fin (ldpcKi n_out d)) ≠ B := fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; have := i.isLt; omega
          simp [restrictOuterVector, Pi.single_eq_of_ne hne]
        rw [hzero]; exact H_out.checkedBy.euclideanDual.zero_mem
      have hdot := hv (overlapEncodeLinearMap (ldpcKi n_out d) d ℓ (Pi.single B 1))
        ⟨Pi.single B 1, hmem, rfl⟩
      rw [dotProduct_overlapEncodeLinearMap_eq_ldpcBlockSyndrome] at hdot
      simpa using hdot
    let c : Fin n_out → ZMod 2 := restrictOuterVector n_out d hd (ldpcBlockSyndrome n_out d ℓ v)
    have h_eq : extendOuterVector n_out d c = ldpcBlockSyndrome n_out d ℓ v := by
      ext B; simp only [extendOuterVector_apply]
      split_ifs with hB
      · rfl
      · exact (haux B (not_lt.mp hB)).symm
    have hc_mem : c ∈ H_out.checkedBy := by
      rw [← H_out.checkedBy.euclideanDual_euclideanDual, Submodule.mem_euclideanDual]
      intro h hh
      have hmem : extendOuterVector n_out d h ∈
          H_out.checkedBy.euclideanDual.comap (restrictOuterVector n_out d hd) := by
        rw [Submodule.mem_comap, restrictOuterVector_extendOuterVector]; exact hh
      have hdot := hv (overlapEncodeLinearMap (ldpcKi n_out d) d ℓ (extendOuterVector n_out d h))
        ⟨extendOuterVector n_out d h, hmem, rfl⟩
      rw [dotProduct_overlapEncodeLinearMap_eq_ldpcBlockSyndrome, ← h_eq] at hdot
      have hdot_eq : extendOuterVector n_out d h ⬝ᵥ extendOuterVector n_out d c = h ⬝ᵥ c := by
        simp only [dotProduct]
        rw [← sum_extendOuterVector hd (fun i ↦ h i * c i)]
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        by_cases hB : B.val < n_out <;> simp [hB]
      rwa [hdot_eq] at hdot
    exact ⟨c, hc_mem, h_eq⟩
  · rintro ⟨c, hc, h_eq⟩ _ ⟨u, hu, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap] at hu
    rw [dotProduct_overlapEncodeLinearMap_eq_ldpcBlockSyndrome, ← h_eq]
    have hdot_eq : u ⬝ᵥ extendOuterVector n_out d c =
        restrictOuterVector n_out d hd u ⬝ᵥ c := by
      simp only [dotProduct]
      rw [← sum_extendOuterVector hd (fun i ↦ restrictOuterVector n_out d hd u i * c i)]
      refine Finset.sum_congr rfl fun B _ ↦ ?_
      by_cases hB : B.val < n_out <;> simp [restrictOuterVector, hB]
    rw [hdot_eq, dotProduct_comm]
    exact Submodule.mem_euclideanDual.mp hu c hc

private theorem one_le_sum_ite_ne_zero_of_sum_ne_zero {ι : Type*} [Fintype ι]
    {f : ι → ZMod 2} (h : (∑ i : ι, f i) ≠ 0) :
    1 ≤ ∑ i : ι, if f i ≠ 0 then (1 : ℕ) else 0 := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine le_trans ?_ (Finset.single_le_sum (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  simp [hi₀]

/-- For $1 \le d$, $1 \le \ell$, $\ell \le d / 2$, $\ker H_{\mathrm{out}} \ne \bot$, and
$\mathrm{hammingMinDist}(\ker H_{\mathrm{out}}) = d$, the $Z$-distance of
`ldpcOverlappedShorCSS H_out d ℓ` equals $d$. -/
theorem ldpcOverlappedShorCSS_zDist {m_out : Type*} [Finite m_out] {n_out d ℓ : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (hd : 1 ≤ d) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ d / 2)
    (hC_ne_bot : H_out.checkedBy ≠ ⊥)
    (hdist : Set.hammingMinDist (H_out.checkedBy : Set (Fin n_out → ZMod 2)) = d) :
    (ldpcOverlappedShorCSS H_out d ℓ).zDist = d := by
  have : Fintype m_out := Fintype.ofFinite m_out
  have hdℓ : 1 ≤ d - ℓ := by omega
  refine zDist_eq_of_bounds ?_ ?_
  · intro v hv_norm hv_not_stab
    rw [mem_ldpcOverlappedShorCSS_zNormalizerCode_iff H_out hd] at hv_norm
    rw [mem_ldpcOverlappedShorCSS_zStabilizerCode_iff H_out hdℓ hℓ1] at hv_not_stab
    rcases hv_norm with ⟨c, hc_mem, hc_eq⟩
    have hc_ne : c ≠ 0 := fun h0 ↦ hv_not_stab (by rw [← hc_eq, h0, map_zero])
    have hc_wt : d ≤ hammingNorm c := by
      rw [← hdist]
      exact Set.hammingMinDist_le_hammingNorm H_out.checkedBy.zero_mem hc_mem hc_ne
    simp only [hammingNorm, Finset.card_filter]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    by_cases hS : (∑ s : Fin ℓ, v (.inr s)) = 0
    · have hle_inl : hammingNorm (extendOuterVector n_out d c) ≤
          ∑ B : Fin (ldpcKi n_out d), ∑ j : Fin (d - ℓ),
            if v (.inl (B, j)) ≠ 0 then (1 : ℕ) else 0 := by
        simp only [hammingNorm, Finset.card_filter]
        refine Finset.sum_le_sum fun B _ ↦ ?_
        by_cases hB : extendOuterVector n_out d c B = 0
        · simp [hB]
        · simp only [hB, Ne, not_false_eq_true, ↓reduceIte]
          have hsumB : (∑ j : Fin (d - ℓ), v (.inl (B, j))) ≠ 0 := by
            have hval := congrFun hc_eq B
            simp only [ldpcBlockSyndrome_apply, hS, add_zero] at hval
            rwa [hval] at hB
          exact one_le_sum_ite_ne_zero_of_sum_ne_zero hsumB
      rw [hammingNorm_extendOuterVector hd] at hle_inl; omega
    · have hS_wt : 1 ≤ ∑ s : Fin ℓ, if v (.inr s) ≠ 0 then (1 : ℕ) else 0 :=
        one_le_sum_ite_ne_zero_of_sum_ne_zero hS
      let emb : Fin (d - 1) ↪ Fin (ldpcKi n_out d) :=
        ⟨fun r ↦ ⟨n_out + r.val, add_lt_ldpcKi r.isLt⟩, fun _ _ hEq ↦ by
          have := congrArg Fin.val hEq; dsimp at this; exact Fin.ext (by omega)⟩
      have haux_wt : d - 1 ≤
          ∑ B : Fin (ldpcKi n_out d), ∑ j : Fin (d - ℓ),
            if v (.inl (B, j)) ≠ 0 then (1 : ℕ) else 0 := by
        calc d - 1 = ∑ _r : Fin (d - 1), (1 : ℕ) := by simp
          _ ≤ ∑ r : Fin (d - 1), ∑ j : Fin (d - ℓ),
                if v (.inl (emb r, j)) ≠ 0 then (1 : ℕ) else 0 := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              have hnot : ¬ (emb r).val < n_out := by change ¬ (n_out + r.val < n_out); omega
              have hB_syn : ldpcBlockSyndrome n_out d ℓ v (emb r) = 0 := by
                rw [← hc_eq, extendOuterVector_apply]; simp [hnot]
              have hsumB : (∑ j : Fin (d - ℓ), v (.inl (emb r, j))) ≠ 0 := fun h0 ↦ by
                simp only [ldpcBlockSyndrome_apply, h0, zero_add] at hB_syn; exact hS hB_syn
              exact one_le_sum_ite_ne_zero_of_sum_ne_zero hsumB
          _ = ∑ B ∈ Finset.univ.map emb, ∑ j : Fin (d - ℓ),
                if v (.inl (B, j)) ≠ 0 then (1 : ℕ) else 0 :=
              (Finset.sum_map Finset.univ emb
                (fun B ↦ ∑ j : Fin (d - ℓ), if v (.inl (B, j)) ≠ 0 then (1 : ℕ) else 0)).symm
          _ ≤ ∑ B : Fin (ldpcKi n_out d), ∑ j : Fin (d - ℓ),
                if v (.inl (B, j)) ≠ 0 then (1 : ℕ) else 0 :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      omega
  · have hE : H_out.checkedBy.toAddSubgroup ≠ ⊥ := fun hbot ↦
      hC_ne_bot (Submodule.toAddSubgroup_injective hbot)
    rcases Set.exists_hammingNorm_eq_hammingMinDist (E := H_out.checkedBy.toAddSubgroup) hE with
      ⟨c₀, hc₀_mem, hc₀_ne, hc₀_norm⟩
    rw [Submodule.coe_toAddSubgroup, hdist] at hc₀_norm
    let v₀ : LdpcShorCoord n_out d ℓ → ZMod 2 := fun c ↦
      match c with
      | .inl p => if p.2.val = 0 then extendOuterVector n_out d c₀ p.1 else 0
      | .inr _ => 0
    have hv₀_syn : ldpcBlockSyndrome n_out d ℓ v₀ = extendOuterVector n_out d c₀ := by
      ext B
      simp only [ldpcBlockSyndrome_apply, v₀, Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single ⟨0, hdℓ⟩]
      · simp
      · intro j _ hj; simp [show j.val ≠ 0 from fun h ↦ hj (Fin.ext h)]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    refine ⟨v₀, ?_, ?_, ?_⟩
    · rw [mem_ldpcOverlappedShorCSS_zNormalizerCode_iff H_out hd, hv₀_syn]
      exact ⟨c₀, hc₀_mem, rfl⟩
    · rw [mem_ldpcOverlappedShorCSS_zStabilizerCode_iff H_out hdℓ hℓ1, hv₀_syn]
      intro h0
      exact hc₀_ne (extendOuterVector_injective hd
        (h0.trans (extendOuterVector n_out d).map_zero.symm))
    · simp only [hammingNorm, Finset.card_filter]
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      have hinr : (∑ s : Fin ℓ, if v₀ (.inr s) ≠ 0 then (1 : ℕ) else 0) = 0 := by simp [v₀]
      have hinl : (∑ B : Fin (ldpcKi n_out d), ∑ j : Fin (d - ℓ),
          if v₀ (.inl (B, j)) ≠ 0 then (1 : ℕ) else 0) =
          hammingNorm (extendOuterVector n_out d c₀) := by
        simp only [hammingNorm, Finset.card_filter]
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        rw [Finset.sum_eq_single ⟨0, hdℓ⟩]
        · simp [v₀]
        · intro j _ hj; simp [v₀, show j.val ≠ 0 from fun h ↦ hj (Fin.ext h)]
        · intro habs; exact (habs (Finset.mem_univ _)).elim
      rw [hinr, add_zero, hinl, hammingNorm_extendOuterVector hd, hc₀_norm]

/-- For $1 \le d$, $1 \le \ell$, $\ell \le d / 2$, $\ker H_{\mathrm{out}} \ne \bot$, and
$\mathrm{hammingMinDist}(\ker H_{\mathrm{out}}) = d$, the CSS distance of
`ldpcOverlappedShorCSS H_out d ℓ` equals $d$. -/
theorem ldpcOverlappedShorCSS_dist {m_out : Type*} [Fintype m_out] {n_out d ℓ : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (hd : 1 ≤ d) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ d / 2)
    (hC_ne_bot : H_out.checkedBy ≠ ⊥)
    (hdist : Set.hammingMinDist (H_out.checkedBy : Set (Fin n_out → ZMod 2)) = d) :
    (ldpcOverlappedShorCSS H_out d ℓ).dist = d :=
  dist_eq_of_xDist_zDist (ldpcOverlappedShorCSS_xDist H_out hd hℓ1 hℓ2 hC_ne_bot)
    (ldpcOverlappedShorCSS_zDist H_out hd hℓ1 hℓ2 hC_ne_bot hdist)

/-- Under the same hypotheses, the minimum Pauli weight over all nontrivial undetectable Pauli
errors of `ldpcOverlappedShorCSS H_out d ℓ` equals $d$. -/
theorem ldpcOverlappedShorCSS_pauliDistance {m_out : Type*} [Fintype m_out] {n_out d ℓ : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (hd : 1 ≤ d) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ d / 2)
    (hC_ne_bot : H_out.checkedBy ≠ ⊥)
    (hdist : Set.hammingMinDist (H_out.checkedBy : Set (Fin n_out → ZMod 2)) = d) :
    cssPauliDistance (ldpcOverlappedShorCSS H_out d ℓ) = d := by
  have hdℓ : 1 ≤ d - ℓ := by omega
  have hk_pos : 0 < (ldpcOverlappedShorCSS H_out d ℓ).logicalDim := by
    rw [ldpcOverlappedShorCSS_logicalDim H_out hdℓ hℓ1]
    exact Nat.pos_of_ne_zero fun h0 ↦ hC_ne_bot (Submodule.finrank_eq_zero.mp h0)
  rw [cssPauliDistance_eq_dist hk_pos]
  exact ldpcOverlappedShorCSS_dist H_out hd hℓ1 hℓ2 hC_ne_bot hdist

/-- Every binary linear code $C_{\mathrm{out}} \le \mathbb{F}_2^{n_{\mathrm{out}}}$ admits a
parity-check matrix of size $(n_{\mathrm{out}} - \dim C_{\mathrm{out}}) \times n_{\mathrm{out}}$
whose kernel equals $C_{\mathrm{out}}$. -/
theorem exists_parityCheckMatrix_checkedBy {n_out : ℕ}
    (C_out : TauCeti.LinearCode (ZMod 2) (Fin n_out)) :
    ∃ H_out : Matrix (Fin (n_out - Module.finrank (ZMod 2) C_out)) (Fin n_out) (ZMod 2),
      H_out.checkedBy = C_out := by
  obtain ⟨H, hH, _⟩ := TauCeti.LinearCode.exists_isParityCheckMatrix C_out
  let e : Fin (n_out - Module.finrank (ZMod 2) C_out) ≃
      Fin (Fintype.card (Fin n_out) - Module.finrank (ZMod 2) C_out) :=
    finCongr (by rw [Fintype.card_fin])
  refine ⟨H.submatrix e id, ?_⟩
  have hsub : (H.submatrix e id).checkedBy = H.checkedBy := by
    ext x
    simp only [Matrix.mem_checkedBy_iff, funext_iff, Matrix.mulVec, Matrix.submatrix_apply,
      id_eq, Pi.zero_apply]
    exact e.forall_congr_left
  exact hsub.trans ((TauCeti.LinearCode.isParityCheckMatrix_def C_out H).mp hH)

/-- Direct code-level instantiation of the LDPC-outer overlapped-repetition Shor CSS
construction (Section IV.A, Eq. (11)): given an outer $[n_{\mathrm{out}}, k, d]_2$ binary
linear code $C_{\mathrm{out}}$ with $0 < k$ and a parity-check matrix `H_out` for
$C_{\mathrm{out}}$ whose rows have Hamming weight at most $w$, for any
$1 \le \ell \le \lfloor d / 2 \rfloor$, `ldpcOverlappedShorCSS H_out d ℓ` is a commuting
$[[(n_{\mathrm{out}} + d - 1)(d - \ell) + \ell, k, d]]$ quantum CSS code whose lifted outer
$X$-stabilizer checks have weight at most $w(d - \ell)$ when $w$ is even and at most
$w(d - \ell) + \ell$ in general. -/
theorem ldpcOverlappedShorCSS_of_isParityCheckMatrix
    {m_out : Type*} [Fintype m_out] {n_out k d ℓ w : ℕ}
    (C_out : TauCeti.LinearCode (ZMod 2) (Fin n_out))
    (H_out : Matrix m_out (Fin n_out) (ZMod 2))
    (hH : C_out.IsParityCheckMatrix H_out) (hk : 0 < k)
    (hdim : Module.finrank (ZMod 2) C_out = k)
    (hdist : Set.hammingMinDist (C_out : Set (Fin n_out → ZMod 2)) = d)
    (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ d / 2)
    (hw : ∀ r : m_out, hammingNorm (H_out.row r) ≤ w) :
    (ldpcOverlappedShorCSS H_out d ℓ).Commutes ∧
      Fintype.card (LdpcShorCoord n_out d ℓ) = (n_out + d - 1) * (d - ℓ) + ℓ ∧
      (ldpcOverlappedShorCSS H_out d ℓ).logicalDim = k ∧
      (ldpcOverlappedShorCSS H_out d ℓ).dist = d ∧
      cssPauliDistance (ldpcOverlappedShorCSS H_out d ℓ) = d ∧
      (Even w → ∀ r : m_out,
        (ldpcOverlappedShorCSS H_out d ℓ).xCheckWeight (.inl r) ≤ w * (d - ℓ)) ∧
      (∀ r : m_out,
        (ldpcOverlappedShorCSS H_out d ℓ).xCheckWeight (.inl r) ≤ w * (d - ℓ) + ℓ) := by
  have hchecked : H_out.checkedBy = C_out :=
    (TauCeti.LinearCode.isParityCheckMatrix_def C_out H_out).mp hH
  have hC_ne_bot : C_out ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  have hH_ne_bot : H_out.checkedBy ≠ ⊥ := by rwa [hchecked]
  have hdist_H : Set.hammingMinDist (H_out.checkedBy : Set (Fin n_out → ZMod 2)) = d := by
    rwa [hchecked]
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne_bot
  have hnt : (C_out : Set (Fin n_out → ZMod 2)).Nontrivial :=
    ⟨x, hx_mem, 0, C_out.zero_mem, hx_ne⟩
  have hd : 1 ≤ d := hdist ▸ Set.hammingMinDist_pos_iff.mpr hnt
  have hdℓ : 1 ≤ d - ℓ := by omega
  refine ⟨ldpcOverlappedShorCSS_commutes H_out hdℓ hℓ1, card_ldpcShorCoord n_out d ℓ, ?_,
    ldpcOverlappedShorCSS_dist H_out hd hℓ1 hℓ2 hH_ne_bot hdist_H,
    ldpcOverlappedShorCSS_pauliDistance H_out hd hℓ1 hℓ2 hH_ne_bot hdist_H, ?_, ?_⟩
  · rw [ldpcOverlappedShorCSS_logicalDim H_out hdℓ hℓ1, hchecked, hdim]
  · intro heven r
    exact ldpcOverlappedShorCSS_xCheckWeight_inl_le_of_even_max H_out r hℓ2 (hw r) heven
  · intro r
    exact ldpcOverlappedShorCSS_xCheckWeight_inl_le H_out r (hw r)

/-- Direct code-level existence corollary for Section IV.A (Eq. (11)): any binary linear code
$C_{\mathrm{out}} \le \mathbb{F}_2^{n_{\mathrm{out}}}$ of dimension $k > 0$ and minimum
Hamming distance $d$ admits an $(n_{\mathrm{out}} - k) \times n_{\mathrm{out}}$ parity-check
matrix `H_out` with maximum row weight $w$ such that for any
$1 \le \ell \le \lfloor d / 2 \rfloor$, `ldpcOverlappedShorCSS H_out d ℓ` is a commuting
$[[(n_{\mathrm{out}} + d - 1)(d - \ell) + \ell, k, d]]$ quantum CSS code whose lifted outer
$X$-stabilizer checks have weight at most $w(d - \ell)$ when $w$ is even and at most
$w(d - \ell) + \ell$ in general. -/
theorem exists_ldpcOverlappedShorCSS_of_linearCode {n_out k d ℓ : ℕ}
    (C_out : TauCeti.LinearCode (ZMod 2) (Fin n_out)) (hk : 0 < k)
    (hdim : Module.finrank (ZMod 2) C_out = k)
    (hdist : Set.hammingMinDist (C_out : Set (Fin n_out → ZMod 2)) = d)
    (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ d / 2) :
    ∃ (H_out : Matrix (Fin (n_out - k)) (Fin n_out) (ZMod 2)) (w : ℕ),
      C_out.IsParityCheckMatrix H_out ∧
        (∀ r : Fin (n_out - k), hammingNorm (H_out.row r) ≤ w) ∧
        (ldpcOverlappedShorCSS H_out d ℓ).Commutes ∧
        Fintype.card (LdpcShorCoord n_out d ℓ) = (n_out + d - 1) * (d - ℓ) + ℓ ∧
        (ldpcOverlappedShorCSS H_out d ℓ).logicalDim = k ∧
        (ldpcOverlappedShorCSS H_out d ℓ).dist = d ∧
        cssPauliDistance (ldpcOverlappedShorCSS H_out d ℓ) = d ∧
        (Even w → ∀ r : Fin (n_out - k),
          (ldpcOverlappedShorCSS H_out d ℓ).xCheckWeight (.inl r) ≤ w * (d - ℓ)) ∧
        (∀ r : Fin (n_out - k),
          (ldpcOverlappedShorCSS H_out d ℓ).xCheckWeight (.inl r) ≤ w * (d - ℓ) + ℓ) := by
  subst hdim
  obtain ⟨H_out, hH⟩ := exists_parityCheckMatrix_checkedBy C_out
  have hparity : C_out.IsParityCheckMatrix H_out :=
    (TauCeti.LinearCode.isParityCheckMatrix_def C_out H_out).mpr hH
  let w : ℕ := Finset.univ.sup fun r : Fin (n_out - Module.finrank (ZMod 2) C_out) ↦
    hammingNorm (H_out.row r)
  have hw : ∀ r, hammingNorm (H_out.row r) ≤ w := fun r ↦
    Finset.le_sup (f := fun r : Fin (n_out - Module.finrank (ZMod 2) C_out) ↦
      hammingNorm (H_out.row r)) (Finset.mem_univ r)
  exact ⟨H_out, w, hparity, hw,
    ldpcOverlappedShorCSS_of_isParityCheckMatrix C_out H_out hparity hk rfl hdist hℓ1 hℓ2 hw⟩

end QuantumDistances

/-! ### 5. Quantum Code Rate and Asymptotic Rate Limit -/

section AsymptoticRate

/-- Quantum code rate $k / ((n_{\mathrm{out}} + d - 1)(d - \ell) + \ell)$ of the LDPC-outer
overlapped-repetition Shor construction for an outer $[n_{\mathrm{out}}, k, d]$ code. -/
noncomputable def ldpcOverlappedShorRate (n_out k d ℓ : ℕ) : ℝ :=
  (k : ℝ) / (((n_out + d - 1) * (d - ℓ) + ℓ : ℕ) : ℝ)

/-- Definitional expansion of `ldpcOverlappedShorRate`. -/
theorem ldpcOverlappedShorRate_def (n_out k d ℓ : ℕ) :
    ldpcOverlappedShorRate n_out k d ℓ =
      (k : ℝ) / (((n_out + d - 1) * (d - ℓ) + ℓ : ℕ) : ℝ) := by rfl

/-- For $1 \le d - \ell$ and $1 \le \ell$, the rational CSS code rate of
`ldpcOverlappedShorCSS H_out d ℓ` equals
$\dim_{\mathbb{F}_2}(\ker H_{\mathrm{out}}) / ((n_{\mathrm{out}} + d - 1)(d - \ell) + \ell)$. -/
theorem cssCodeRate_ldpcOverlappedShorCSS {m_out : Type*} [Finite m_out] {n_out d ℓ : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    cssCodeRate (ldpcOverlappedShorCSS H_out d ℓ) =
      (Module.finrank (ZMod 2) H_out.checkedBy : ℚ) /
        (((n_out + d - 1) * (d - ℓ) + ℓ : ℕ) : ℚ) := by
  rw [cssCodeRate_def, ldpcOverlappedShorCSS_logicalDim H_out hdℓ hℓ, card_ldpcShorCoord]

/-- Real-valued compatibility between `cssCodeRate (ldpcOverlappedShorCSS H_out d ℓ)` and
`ldpcOverlappedShorRate`. -/
theorem ratCast_cssCodeRate_ldpcOverlappedShorCSS {m_out : Type*} [Finite m_out] {n_out d ℓ : ℕ}
    (H_out : Matrix m_out (Fin n_out) (ZMod 2)) (hdℓ : 1 ≤ d - ℓ) (hℓ : 1 ≤ ℓ) :
    ((cssCodeRate (ldpcOverlappedShorCSS H_out d ℓ) : ℚ) : ℝ) =
      ldpcOverlappedShorRate n_out (Module.finrank (ZMod 2) H_out.checkedBy) d ℓ := by
  rw [cssCodeRate_ldpcOverlappedShorCSS H_out hdℓ hℓ, ldpcOverlappedShorRate_def]
  push_cast; rfl

/-- **Asymptotic Quantum Rate Theorem for LDPC-Outer Overlapped-Repetition Shor Codes**:
if $n_m \to \infty$ and $k_m / n_m \to 1$, then for $\ell < d$ the quantum code rate
$k_m / ((n_m + d - 1)(d - \ell) + \ell)$ converges to $1 / (d - \ell)$. -/
theorem tendsto_ldpcOverlappedShorRate {n k : ℕ → ℕ} {d ℓ : ℕ} (h : ℓ < d)
    (hn : Filter.Tendsto (fun m ↦ (n m : ℝ)) Filter.atTop Filter.atTop)
    (hrate : Filter.Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun m ↦ ldpcOverlappedShorRate (n m) (k m) d ℓ)
      Filter.atTop (nhds (1 / ((d - ℓ : ℕ) : ℝ))) := by
  have hd : 1 ≤ d := by omega
  have hdℓ_ne : ((d - ℓ : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.sub_pos_of_lt h)).ne'
  let c : ℝ := (((d - 1 : ℕ) : ℝ) * ((d - ℓ : ℕ) : ℝ) + (ℓ : ℝ))
  have hdenom :
      Filter.Tendsto (fun m ↦ ((d - ℓ : ℕ) : ℝ) + c / (n m : ℝ))
        Filter.atTop (nhds (((d - ℓ : ℕ) : ℝ))) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hn)
  refine (hrate.div hdenom hdℓ_ne).congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with m hm
  have hnm_ne : (n m : ℝ) ≠ 0 := hm.ne'
  have hsplit : (n m + d - 1) * (d - ℓ) + ℓ = n m * (d - ℓ) + ((d - 1) * (d - ℓ) + ℓ) := by
    have : n m + d - 1 = n m + (d - 1) := by omega
    rw [this]; ring
  rw [ldpcOverlappedShorRate_def, hsplit]
  push_cast; dsimp [c]; field_simp

/-- For even $d > 0$ at maximal overlap $\ell = d / 2$, the asymptotic rate limit
$1 / (d - \lfloor d / 2 \rfloor)$ equals $2 / d$. -/
theorem ldpcOverlappedShorRate_limit_half_eq_two_div {d : ℕ} (hd : 0 < d) (heven : Even d) :
    (1 : ℝ) / ((d - d / 2 : ℕ) : ℝ) = 2 / (d : ℝ) := by
  obtain ⟨r, rfl⟩ := heven
  have hr : 0 < r := by omega
  have hsub : r + r - (r + r) / 2 = r := by omega
  rw [hsub]
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  push_cast; field_simp; ring

/-- At maximal overlap $\ell = d / 2$ for even $d > 0$, any classical code family with
$n_m \to \infty$ and $k_m / n_m \to 1$ yields asymptotic quantum rate $2 / d$. -/
theorem tendsto_ldpcOverlappedShorRate_half_of_even {n k : ℕ → ℕ} {d : ℕ}
    (hd : 0 < d) (heven : Even d)
    (hn : Filter.Tendsto (fun m ↦ (n m : ℝ)) Filter.atTop Filter.atTop)
    (hrate : Filter.Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun m ↦ ldpcOverlappedShorRate (n m) (k m) d (d / 2))
      Filter.atTop (nhds (2 / (d : ℝ))) := by
  have hlt : d / 2 < d := by omega
  have hlim := tendsto_ldpcOverlappedShorRate hlt hn hrate
  rwa [ldpcOverlappedShorRate_limit_half_eq_two_div hd heven] at hlim

/-- Rate scaling comparison (Section IV.A): for $d \ge 2$ and $0 < \ell \le \lfloor d / 2 \rfloor$,
the asymptotic LDPC-outer rate $1 / (d - \ell)$ strictly exceeds both the outer/inner
overlapped-repetition rate $1 / (d(d - \ell))$ and the standard $[[d^2, 1, d]]$ Shor code rate
$1 / d^2$: $1 / d^2 < 1 / (d(d - \ell)) < 1 / (d - \ell)$. -/
theorem shorRate_lt_outerRate_lt_ldpcOverlappedShorRate {d ℓ : ℕ}
    (hd : 2 ≤ d) (hℓ1 : 0 < ℓ) (hℓ2 : ℓ ≤ d / 2) :
    (1 : ℝ) / (d : ℝ) ^ 2 < 1 / ((d : ℝ) * ((d - ℓ : ℕ) : ℝ)) ∧
      1 / ((d : ℝ) * ((d - ℓ : ℕ) : ℝ)) < 1 / ((d - ℓ : ℕ) : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd_gt_one : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hdℓ_pos : (0 : ℝ) < ((d - ℓ : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < d - ℓ)
  have hdℓ_lt_d : ((d - ℓ : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : d - ℓ < d)
  refine ⟨?_, ?_⟩
  · have hprod_pos : (0 : ℝ) < (d : ℝ) * ((d - ℓ : ℕ) : ℝ) := mul_pos hd_pos hdℓ_pos
    have hprod_lt : (d : ℝ) * ((d - ℓ : ℕ) : ℝ) < (d : ℝ) ^ 2 := by
      rw [sq]; exact mul_lt_mul_of_pos_left hdℓ_lt_d hd_pos
    exact one_div_lt_one_div_of_lt hprod_pos hprod_lt
  · have hmul_lt : ((d - ℓ : ℕ) : ℝ) < (d : ℝ) * ((d - ℓ : ℕ) : ℝ) := by
      simpa using mul_lt_mul_of_pos_right hd_gt_one hdℓ_pos
    exact one_div_lt_one_div_of_lt hdℓ_pos hmul_lt

/-- Maximal-overlap rate comparison for even $d \ge 2$ (Section IV.A and Conclusion): at
$\ell = d / 2$, the asymptotic LDPC-outer rate $2 / d$ strictly exceeds both the maximal-overlap
outer/inner Shor rate $2 / d^2$ and the standard Shor rate $1 / d^2$:
$1 / d^2 < 2 / d^2 < 2 / d$. -/
theorem shorRate_lt_outerHalfRate_lt_ldpcHalfRate {d : ℕ}
    (hd : 2 ≤ d) (heven : Even d) :
    (1 : ℝ) / (d : ℝ) ^ 2 < 2 / (d : ℝ) ^ 2 ∧ 2 / (d : ℝ) ^ 2 < 2 / (d : ℝ) := by
  have hℓ1 : 0 < d / 2 := by omega
  have hcmp := shorRate_lt_outerRate_lt_ldpcOverlappedShorRate hd hℓ1 le_rfl
  obtain ⟨r, rfl⟩ := heven
  have hr : 0 < r := by omega
  have hsub : r + r - (r + r) / 2 = r := by omega
  rw [hsub] at hcmp
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  have h1 : (1 : ℝ) / (((r + r : ℕ) : ℝ) * (r : ℝ)) = 2 / ((r + r : ℕ) : ℝ) ^ 2 := by
    push_cast; field_simp; ring
  have h2 : (1 : ℝ) / (r : ℝ) = 2 / ((r + r : ℕ) : ℝ) := by
    push_cast; field_simp; ring
  rwa [h1, h2] at hcmp

end AsymptoticRate

end Papers.arxiv_2510_21030
