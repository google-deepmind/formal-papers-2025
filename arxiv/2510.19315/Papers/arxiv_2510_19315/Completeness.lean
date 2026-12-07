module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Ryan Cotterell, Anthony
   W. Lin, "Transformers are Inherently Succinct", arXiv:2510.19315 (v3),
   https://arxiv.org/abs/2510.19315. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19315.Defs
public import Papers.arxiv_2510_19315.UHATHardness
public import Papers.arxiv_2510_19315.BRASPHardness
public import Papers.arxiv_2510_19315.UHATToLTLExpTime
public import Papers.arxiv_2510_19315.BRASPToLTLExpTime
public import Papers.arxiv_2510_19315.LTLDecisionNP
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.EXPSPACE
public import CslibFrontier.Computability.Complexity.Reduction
import Papers.arxiv_2510_19315.UHATReversal
import Papers.arxiv_2510_19315.UHATToLTLPoly
import CslibFrontier.Computability.Complexity.Classes.Space.Quantitative
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCombinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# EXPSPACE and NEXP Completeness Results for UHATs and B-RASP

This module establishes the main complexity classification theorems of `arXiv:2510.19315v3`:
- **Theorem 5 (`thm:UHAT-emptiness`)**: `uhatNonEmpty_mem_EXPSPACE`,
  `uhatNonEmpty_expspaceComplete`, `braspNonEmpty_mem_EXPSPACE`, `braspNonEmpty_expspaceComplete`.
- **Corollary 13 (Section 4)**: `strictFutureLeftmostUHATNonEmpty_mem_NEXP`,
  `strictPastRightmostUHATNonEmpty_mem_NEXP`.
- **Theorem 18 (Section 6)**: `uhatEquiv_expspaceHard`, `uhatEquiv_mem_EXPSPACE`,
  `uhatEquiv_expspaceComplete`.
-/

public section

namespace Papers.arxiv_2510_19315

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### Exponential-Reduction Transfer Lemmas -/

private theorem pt_unary_pow {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ∀ k : ℕ, ComputableInPolyTime (fun a ↦ f a ^ k) enc encUnary
  | 0 => (ComputableInPolyTime.const (encOut := encUnary) 1).of_enc_eq fun _ ↦ by simp
  | k + 1 =>
    (pt_comp ComputableInPolyTime.unary_mul ((pt_unary_pow hf k).prod hf) fun _ ↦ rfl).of_enc_eq
      fun a ↦ by simp [Nat.pow_succ]

/-- Exponential-time/space reduction to a `PSPACE` language places the source language in
`EXPSPACE`. -/
theorem mem_EXPSPACE_of_expReduce_to_PSPACE {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} {f : α → β} {k : ℕ}
    (hf : ComputableInO f encA encB
      (fun a ↦ 2 ^ ((encA a).length + 1) ^ k) (fun a ↦ 2 ^ ((encA a).length + 1) ^ k))
    (hiff : ∀ a, a ∈ A ↔ f a ∈ B)
    (hB : B ∈ Cslib.Complexity.PSPACE encB) :
    A ∈ Cslib.Complexity.EXPSPACE encA := by
  rw [mem_PSPACE_iff_exists_mem_DSPACE] at hB
  obtain ⟨d, hBd⟩ := hB
  obtain ⟨TB, hB_O⟩ := computableInO_indicator_of_mem_DSPACE hBd
  have hcomp := hB_O.comp hf
  obtain ⟨c, hc⟩ := hf.length_le
  let E (L : ℕ) : ℕ := (d + 1) * ((L + 1) ^ k + c + 2) + 2
  have hE_poly : Cslib.PolynomiallyBounded E := by
    dsimp only [E]
    fun_prop
  have hset : A = { a | (indicator B ∘ f) a = true } := by
    ext a
    simp only [Set.mem_ofPred_eq, Function.comp_apply, indicator_eq_true_iff, hiff]
  rw [hset]
  refine DSPACE_two_pow_subset_EXPSPACE hE_poly
    (setOf_mem_DSPACE_of_computableInO (s := fun L ↦ 2 ^ E L) hcomp fun a ↦ ?_)
  set L := (encA a).length
  set P := (L + 1) ^ k
  have h1 : 2 ^ P + 1 ≤ 2 ^ (P + 1) := by
    have : 1 ≤ 2 ^ P := Nat.one_le_two_pow
    rw [Nat.pow_succ]; omega
  have hlenB : (encB (f a)).length ≤ 2 ^ (P + c + 1) := by
    calc (encB (f a)).length ≤ c * (2 ^ P + 1) := hc a
      _ ≤ 2 ^ c * 2 ^ (P + 1) := Nat.mul_le_mul Nat.lt_two_pow_self.le h1
      _ = 2 ^ (c + (P + 1)) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (P + c + 1) := by congr 1; omega
  have hpowB : (encB (f a)).length ^ d ≤ 2 ^ (d * (P + c + 1)) := by
    calc (encB (f a)).length ^ d ≤ (2 ^ (P + c + 1)) ^ d := Nat.pow_le_pow_left hlenB d
      _ = 2 ^ ((P + c + 1) * d) := (Nat.pow_mul 2 _ _).symm
      _ = 2 ^ (d * (P + c + 1)) := by rw [Nat.mul_comm]
  have hM1 : 2 ^ P ≤ 2 ^ ((d + 1) * (P + c + 2)) :=
    Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hM2 : (encB (f a)).length ^ d ≤ 2 ^ ((d + 1) * (P + c + 2)) :=
    hpowB.trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have hsum : 2 ^ P + (encB (f a)).length ^ d ≤ 2 ^ ((d + 1) * (P + c + 2) + 1) := by
    rw [Nat.pow_succ]; omega
  exact hsum.trans (Nat.pow_le_pow_right (by norm_num) (by dsimp only [E, P]; omega))

/-- Exponential-time/space reduction to an `NP` language places the source language in `NEXP`. -/
theorem mem_NEXP_of_expReduce_to_NP {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} {f : α → β} {k : ℕ}
    (hf : ComputableInO f encA encB
      (fun a ↦ 2 ^ ((encA a).length + 1) ^ k) (fun a ↦ 2 ^ ((encA a).length + 1) ^ k))
    (hiff : ∀ a, a ∈ A ↔ f a ∈ B)
    (hB : B ∈ Cslib.Complexity.NP encB) :
    A ∈ Cslib.Complexity.NEXP encA := by
  rw [mem_NP_iff_exists_mem_NTIME] at hB
  obtain ⟨d, hBd⟩ := hB
  obtain ⟨V, cV, hV_O, hV_iff⟩ := exists_verifier_of_mem_NTIME hBd
  obtain ⟨c, hc⟩ := hf.length_le
  let νL (L : ℕ) : ℕ := (d + 1) * ((L + 1) ^ k + c + cV + 2) + 2
  let ν (a : α) : ℕ := νL (encA a).length
  have hν_pt : ComputableInPolyTime ν encA encUnary := by
    have hL := polyTime_enc_length encA
    have hL1 := pt_comp ComputableInPolyTime.unary_add
      (hL.prod (ComputableInPolyTime.const 1)) fun _ ↦ rfl
    have hPow := pt_unary_pow hL1 k
    have hInner := pt_comp ComputableInPolyTime.unary_add
      (hPow.prod (ComputableInPolyTime.const (c + cV + 2))) fun _ ↦ rfl
    have hMul := pt_comp ComputableInPolyTime.unary_mul
      ((ComputableInPolyTime.const (d + 1)).prod hInner) fun _ ↦ rfl
    exact (pt_comp ComputableInPolyTime.unary_add
      (hMul.prod (ComputableInPolyTime.const 2)) fun _ ↦ rfl).of_enc_eq fun a ↦ by
        congr 1; dsimp only [ν, νL]; ring
  obtain ⟨Cℓ, hℓ_O⟩ := ComputableInPolyTime.exists_computableInO_unary_two_pow hν_pt
  have hpair_O := (hf.comp' (ComputableInO.fst encA encBits)).prod (ComputableInO.snd encA encBits)
  have hV'_O := hV_O.comp_linear hpair_O
  have hL_ge : ∀ a : α, cV * (encB (f a)).length ^ d + cV ≤ 2 ^ ν a := by
    intro a
    set L := (encA a).length
    set P := (L + 1) ^ k
    have h1 : 2 ^ P + 1 ≤ 2 ^ (P + 1) := by
      have : 1 ≤ 2 ^ P := Nat.one_le_two_pow
      rw [Nat.pow_succ]; omega
    have hlenB : (encB (f a)).length ≤ 2 ^ (P + c + 1) := by
      calc (encB (f a)).length ≤ c * (2 ^ P + 1) := hc a
        _ ≤ 2 ^ c * 2 ^ (P + 1) := Nat.mul_le_mul Nat.lt_two_pow_self.le h1
        _ = 2 ^ (c + (P + 1)) := (Nat.pow_add 2 _ _).symm
        _ = 2 ^ (P + c + 1) := by congr 1; omega
    have hpowB : (encB (f a)).length ^ d ≤ 2 ^ (d * (P + c + 1)) := by
      calc (encB (f a)).length ^ d ≤ (2 ^ (P + c + 1)) ^ d := Nat.pow_le_pow_left hlenB d
        _ = 2 ^ ((P + c + 1) * d) := (Nat.pow_mul 2 _ _).symm
        _ = 2 ^ (d * (P + c + 1)) := by rw [Nat.mul_comm]
    have ht1 : cV * (encB (f a)).length ^ d ≤ 2 ^ (cV + d * (P + c + 1)) := by
      calc cV * (encB (f a)).length ^ d
          ≤ 2 ^ cV * 2 ^ (d * (P + c + 1)) := Nat.mul_le_mul Nat.lt_two_pow_self.le hpowB
        _ = 2 ^ (cV + d * (P + c + 1)) := (Nat.pow_add 2 _ _).symm
    have hM1 : cV * (encB (f a)).length ^ d ≤ 2 ^ ((d + 1) * (P + c + cV + 2)) :=
      ht1.trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
    have hM2 : cV ≤ 2 ^ ((d + 1) * (P + c + cV + 2)) :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
    have hsum : cV * (encB (f a)).length ^ d + cV ≤ 2 ^ ((d + 1) * (P + c + cV + 2) + 1) := by
      rw [Nat.pow_succ]; omega
    exact hsum.trans (Nat.pow_le_pow_right (by norm_num) (by dsimp only [ν, νL, P, L]; omega))
  have hset : A = { a | ∃ w : List Bool, w.length = 2 ^ ν a ∧
      (V ∘ fun p : α × List Bool ↦ (f p.1, p.2)) (a, w) = true } := by
    ext a
    simp only [Set.mem_ofPred_eq, Function.comp_apply, hiff a, hV_iff (f a) (2 ^ ν a) (hL_ge a)]
  rw [hset]
  let E (L : ℕ) : ℕ := 2 * νL L + Cℓ + L + 8
  have hE_poly : Cslib.PolynomiallyBounded E := by
    dsimp only [E, νL]
    fun_prop
  refine NTIME_two_pow_subset_NEXP hE_poly
    (setOf_exists_mem_NTIME (t := fun L ↦ 2 ^ E L) (C := 1) hℓ_O hV'_O fun a w hw ↦ ?_)
  set L := (encA a).length
  have hν_eq : ν a = νL L := rfl
  have hpairLen : (encPair encA encBits (a, w)).length = 2 * L + 1 + 2 ^ νL L := by
    rw [length_encPair, encBits_apply, hw, hν_eq]
  have h4pow : 4 ^ ν a = 2 ^ (2 * νL L) := by
    rw [hν_eq]
    calc 4 ^ νL L = (2 ^ 2) ^ νL L := by norm_num
      _ = 2 ^ (2 * νL L) := (Nat.pow_mul 2 2 _).symm
  have hP_le : (L + 1) ^ k ≤ νL L := by
    have : 1 * (L + 1) ^ k ≤ (d + 1) * ((L + 1) ^ k + c + cV + 2) :=
      Nat.mul_le_mul (Nat.succ_pos d) (by omega)
    dsimp only [νL]; omega
  have hL_le : L ≤ 2 ^ (2 * νL L + Cℓ + L) :=
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hCℓ : Cℓ * 2 ^ L ≤ 2 ^ (2 * νL L + Cℓ + L) := by
    calc Cℓ * 2 ^ L ≤ 2 ^ Cℓ * 2 ^ L := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (Cℓ + L) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (2 * νL L + Cℓ + L) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4_le : 4 ^ ν a ≤ 2 ^ (2 * νL L + Cℓ + L) := by
    rw [h4pow]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2P_le : 2 ^ (L + 1) ^ k ≤ 2 ^ (2 * νL L + Cℓ + L) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2ν_le : 2 ^ νL L ≤ 2 ^ (2 * νL L + Cℓ + L) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1_le : 1 ≤ 2 ^ (2 * νL L + Cℓ + L) := Nat.one_le_two_pow
  have hbig : 16 * 2 ^ (2 * νL L + Cℓ + L) ≤ 2 ^ E L := by
    calc 16 * 2 ^ (2 * νL L + Cℓ + L) = 2 ^ 4 * 2 ^ (2 * νL L + Cℓ + L) := by norm_num
      _ = 2 ^ (4 + (2 * νL L + Cℓ + L)) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ E L := Nat.pow_le_pow_right (by norm_num) (by dsimp only [E]; omega)
  rw [hpairLen]
  omega

/-! ### Theorem 5 (`thm:UHAT-emptiness`): EXPSPACE-Completeness of UHAT and B-RASP Non-Emptiness -/

private theorem uhat_mem_nonempty_iff_ltl (T : UHAT) :
    T ∈ UHATNonEmpty ↔ uhatToLTL T ∈ LTLNonEmpty := by
  by_cases hWF : T.WellFormed
  · have hwfB : T.isWellFormed = true := T.isWellFormed_eq_true.mpr hWF
    have hα : (uhatToLTL T).alphSize = T.alphSize := uhatToLTL_alphSize T
    constructor
    · rintro ⟨_, w, hw⟩
      refine ⟨hα.symm ▸ hWF.1, w.map (Fin.cast hα.symm),
        (language_uhatToLTL T hWF w).mp hw⟩
    · rintro ⟨_, w, hw⟩
      refine ⟨hWF, w.map (Fin.cast hα), ?_⟩
      have hcast : (w.map (Fin.cast hα)).map (Fin.cast hα.symm) = w := by
        simp [List.map_map, Function.comp_def]
      exact (language_uhatToLTL T hWF _).mpr (hcast.symm ▸ hw)
  · have hwfB : T.isWellFormed = false := by
      rw [Bool.eq_false_iff]; intro h; exact hWF (T.isWellFormed_eq_true.mp h)
    constructor
    · rintro ⟨h, _⟩; exact absurd h hWF
    · rintro ⟨_, w, hw_pos, hw_eval⟩
      have hbot : (uhatToLTL T).formula = .bot := by rw [uhatToLTL_of_isWellFormed_false hwfB]
      rw [hbot, LTLFormula.eval_bot] at hw_eval
      exact absurd hw_eval (by decide)

private theorem brasp_mem_nonempty_iff_ltl (P : BRASPProgram) :
    P ∈ BRASPNonEmpty ↔ braspToLTL P ∈ LTLNonEmpty := by
  by_cases hWF : P.WellFormed
  · have hα : (braspToLTL P).alphSize = P.alphSize := braspToLTL_alphSize P
    constructor
    · rintro ⟨_, w, hw⟩
      refine ⟨hα.symm ▸ hWF.1, w.map (Fin.cast hα.symm),
        (language_braspToLTL P hWF w).mp hw⟩
    · rintro ⟨_, w, hw⟩
      refine ⟨hWF, w.map (Fin.cast hα), ?_⟩
      have hcast : (w.map (Fin.cast hα)).map (Fin.cast hα.symm) = w := by
        simp [List.map_map, Function.comp_def]
      exact (language_braspToLTL P hWF _).mpr (hcast.symm ▸ hw)
  · have hwfB : P.isWellFormed = false := by
      rw [Bool.eq_false_iff]; intro h; exact hWF (P.isWellFormed_eq_true.mp h)
    constructor
    · rintro ⟨h, _⟩; exact absurd h hWF
    · rintro ⟨_, w, hw_pos, hw_eval⟩
      have hbot : (braspToLTL P).formula = .bot := by rw [braspToLTL_of_isWellFormed_false hwfB]
      rw [hbot, LTLFormula.eval_bot] at hw_eval
      exact absurd hw_eval (by decide)

/-- Upper bound of **Theorem 5 (`thm:UHAT-emptiness`)**: non-emptiness for UHATs is in
`EXPSPACE`. -/
theorem uhatNonEmpty_mem_EXPSPACE : UHATNonEmpty ∈ Cslib.Complexity.EXPSPACE encUHAT := by
  obtain ⟨k, hk⟩ := exists_computableInO_uhatToLTL
  exact mem_EXPSPACE_of_expReduce_to_PSPACE hk uhat_mem_nonempty_iff_ltl ltlNonEmpty_mem_PSPACE

/-- **Theorem 5 (`thm:UHAT-emptiness`), UHAT case**: the non-emptiness problem for UHATs is
`EXPSPACE`-complete under polynomial-time many-one reductions. -/
theorem uhatNonEmpty_expspaceComplete :
    PolyTimeComplete @Cslib.Complexity.EXPSPACE encUHAT UHATNonEmpty :=
  ⟨uhatNonEmpty_mem_EXPSPACE, uhatNonEmpty_expspaceHard⟩

/-- Upper bound of **Theorem 5 (`thm:UHAT-emptiness`)**, B-RASP case: non-emptiness for B-RASP
programs is in `EXPSPACE`. -/
theorem braspNonEmpty_mem_EXPSPACE : BRASPNonEmpty ∈ Cslib.Complexity.EXPSPACE encBRASP := by
  obtain ⟨k, hk⟩ := exists_computableInO_braspToLTL
  exact mem_EXPSPACE_of_expReduce_to_PSPACE hk brasp_mem_nonempty_iff_ltl ltlNonEmpty_mem_PSPACE

/-- **Theorem 5 (`thm:UHAT-emptiness`), B-RASP case**: the non-emptiness problem for B-RASP
programs is `EXPSPACE`-complete under polynomial-time many-one reductions. -/
theorem braspNonEmpty_expspaceComplete :
    PolyTimeComplete @Cslib.Complexity.EXPSPACE encBRASP BRASPNonEmpty :=
  ⟨braspNonEmpty_mem_EXPSPACE, braspNonEmpty_expspaceHard⟩

/-! ### Corollary 13 (Section 4): NEXP Membership for Restricted UHATs -/

/-- Decidable check that every attention layer of `T` uses mask `m` and tie-breaking `τ`. -/
@[expose] def uhatUsesOnlyMaskTie (m : Mask) (τ : TieBreak) (T : UHAT) : Bool :=
  T.layers.all fun L ↦ match L with
    | .relu _ _ => true
    | .attn A => decide (A.mask = m) && decide (A.tieBreak = τ)

private theorem uhatUsesOnlyMaskTie_eq_true (m : Mask) (τ : TieBreak) (T : UHAT) :
    uhatUsesOnlyMaskTie m τ T = true ↔ T.UsesOnlyMaskTie m τ := by
  simp only [uhatUsesOnlyMaskTie, UHAT.usesOnlyMaskTie_iff, List.all_eq_true]
  constructor
  · intro h L hL A hA
    have := h L hL; rw [hA] at this
    simpa only [Bool.and_eq_true, decide_eq_true_eq] using this
  · intro h L hL
    cases L with
    | relu _ _ => rfl
    | attn A =>
      obtain ⟨hm, hτ⟩ := h (.attn A) hL A rfl
      simp [hm, hτ]

private theorem polyTime_uhat_unpack_local :
    ComputableInPolyTime
      (fun T : UHAT ↦ ((T.alphSize, T.embDim), (T.emb, (T.layers, (T.accept, T.outputPos)))))
      encUHAT
      (encPair (encPair encUnary encUnary)
        (encPair (encList (encList encRat))
          (encPair (encList encUHATLayer) (encPair (encList encRat) encOutputPos)))) :=
  ComputableInPolyTime.id'.of_enc_eq fun _ ↦ by rw [encUHAT_apply]

private theorem polyTime_uha_unpack_local :
    ComputableInPolyTime
      (fun A : UHALayer ↦
        ((A.inDim, A.outDim), ((A.query, A.key), (A.outMap, (A.mask, A.tieBreak)))))
      encUHALayer
      (encPair (encPair encUnary encUnary)
        (encPair (encPair encAffineMap encAffineMap)
          (encPair encAffineMap (encPair encMask encTieBreak)))) :=
  ComputableInPolyTime.id'.of_enc_eq fun _ ↦ by rw [encUHALayer_apply]

private theorem polyTime_uhatLayer_unpack_local :
    ComputableInPolyTime
      (fun L : UHATLayer ↦ match L with | .attn A => Sum.inl A | .relu d k => Sum.inr (d, k))
      encUHATLayer (encSum encUHALayer (encPair encUnary encUnary)) :=
  ComputableInPolyTime.id'.of_enc_eq fun L ↦ by cases L <;> simp

private theorem polyTime_uhatUsesOnlyMaskTie (m : Mask) (τ : TieBreak) :
    ComputableInPolyTime (uhatUsesOnlyMaskTie m τ) encUHAT encBool := by
  have hlayers := polyTime_uhat_unpack_local.snd'.snd'.fst'
  have hattn : ComputableInPolyTime
      (fun A : UHALayer ↦ decide (A.mask = m) && decide (A.tieBreak = τ)) encUHALayer encBool :=
    pt_and (pt_eq polyTime_uha_unpack_local.snd'.snd'.snd'.fst' (ComputableInPolyTime.const m))
      (pt_eq polyTime_uha_unpack_local.snd'.snd'.snd'.snd' (ComputableInPolyTime.const τ))
  have hlayer : ComputableInPolyTime
      (fun L : UHATLayer ↦ match L with
        | .relu _ _ => true
        | .attn A => decide (A.mask = m) && decide (A.tieBreak = τ))
      encUHATLayer encBool :=
    pt_comp (ComputableInPolyTime.sumElim hattn (ComputableInPolyTime.const true))
      polyTime_uhatLayer_unpack_local fun L ↦ by cases L <;> rfl
  exact (ComputableInPolyTime.allWithInput
    (test := fun (_ : UHAT) (L : UHATLayer) ↦ match L with
      | .relu _ _ => true
      | .attn A => decide (A.mask = m) && decide (A.tieBreak = τ))
    hlayers (pt_comp hlayer (ComputableInPolyTime.snd encUHAT encUHATLayer) fun _ ↦ rfl)).of_enc_eq
      fun _ ↦ rfl

private theorem exists_computableInO_uhatToLTLGuarded (m : Mask) (τ : TieBreak) :
    ∃ k : ℕ, ComputableInO
      (fun T : UHAT ↦
        if uhatUsesOnlyMaskTie m τ T then uhatToLTL T
        else { alphSize := 0, formula := .bot, outputPos := .first })
      encUHAT encLTL
      (fun T ↦ 2 ^ (uhatSize T + 1) ^ k) (fun T ↦ 2 ^ (uhatSize T + 1) ^ k) := by
  let fPad (p : UHAT × ℕ) : LTLRecognizer :=
    if uhatUsesOnlyMaskTie m τ p.1 then uhatToLTLPad p
    else { alphSize := 0, formula := .bot, outputPos := .first }
  have hfPad : ComputableInPolyTime fPad (encPair encUHAT encUnary) encLTL :=
    ComputableInPolyTime.ite'
      (pt_comp (polyTime_uhatUsesOnlyMaskTie m τ) (ComputableInPolyTime.fst encUHAT encUnary)
        fun _ ↦ rfl)
      polyTime_uhatToLTLPad
      (ComputableInPolyTime.const
        ({ alphSize := 0, formula := .bot, outputPos := .first } : LTLRecognizer))
  obtain ⟨C, D, hpad⟩ :=
    ComputableInPolyTime.exists_computableInO_pad hfPad polyTime_uhatLTLPadExp
  have heq : ComputableInO
      (fun T : UHAT ↦
        if uhatUsesOnlyMaskTie m τ T then uhatToLTL T
        else { alphSize := 0, formula := .bot, outputPos := .first })
      encUHAT encLTL
      (fun T ↦ C * 2 ^ (D * uhatLTLPadExp T) * (uhatSize T + 1) ^ D)
      (fun T ↦ C * 2 ^ (D * uhatLTLPadExp T) * (uhatSize T + 1) ^ D) :=
    hpad.of_enc_eq fun T ↦ by
      congr 1; dsimp only [fPad]; split_ifs <;> simp [uhatToLTLPad_eq_uhatToLTL]
  refine ⟨C + 32 * D + D + 6, heq.mono_le (fun T ↦ ?_) (fun T ↦ ?_)⟩ <;> {
    set S := uhatSize T
    change C * 2 ^ (D * (32 * (S + 1) ^ 4)) * (S + 1) ^ D ≤ _
    have hC : C ≤ 2 ^ C := Nat.lt_two_pow_self.le
    have hPowD : (S + 1) ^ D ≤ 2 ^ (D * (S + 1)) := by
      calc (S + 1) ^ D ≤ (2 ^ (S + 1)) ^ D := Nat.pow_le_pow_left Nat.lt_two_pow_self.le D
        _ = 2 ^ ((S + 1) * D) := (Nat.pow_mul 2 _ D).symm
        _ = 2 ^ (D * (S + 1)) := by rw [mul_comm]
    have hExp : C + D * (32 * (S + 1) ^ 4) + D * (S + 1) ≤ (S + 1) ^ (C + 32 * D + D + 6) := by
      have h2le : 2 ≤ S + 1 := by
        have hpos : 1 ≤ S := by
          change 1 ≤ (encPair _ _ _).length
          simp only [length_encPair]; omega
        omega
      have hbase : C + 32 * D + D + 1 ≤ (S + 1) ^ (C + 32 * D + D + 2) :=
        ((Nat.le_succ _).trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left h2le _)
      have hmul : (C + 32 * D + D + 1) * (S + 1) ^ 4 ≤ (S + 1) ^ (C + 32 * D + D + 6) := by
        calc (C + 32 * D + D + 1) * (S + 1) ^ 4
            ≤ (S + 1) ^ (C + 32 * D + D + 2) * (S + 1) ^ 4 := Nat.mul_le_mul_right _ hbase
          _ = (S + 1) ^ (C + 32 * D + D + 6) := by rw [← Nat.pow_add]
      have h1 : 1 ≤ (S + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos S)
      have h2 : S + 1 ≤ (S + 1) ^ 4 := Nat.le_self_pow (by norm_num) (S + 1)
      calc C + D * (32 * (S + 1) ^ 4) + D * (S + 1)
          ≤ C * (S + 1) ^ 4 + 32 * D * (S + 1) ^ 4 + D * (S + 1) ^ 4 := by
            have hC1 : C ≤ C * (S + 1) ^ 4 := Nat.le_mul_of_pos_right C h1
            have hD1 : D * (S + 1) ≤ D * (S + 1) ^ 4 := Nat.mul_le_mul_left D h2
            have h32 : D * (32 * (S + 1) ^ 4) = 32 * D * (S + 1) ^ 4 := by ring
            omega
        _ = (C + 32 * D + D) * (S + 1) ^ 4 := by ring
        _ ≤ (C + 32 * D + D + 1) * (S + 1) ^ 4 := Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ ≤ (S + 1) ^ (C + 32 * D + D + 6) := hmul
    calc C * 2 ^ (D * (32 * (S + 1) ^ 4)) * (S + 1) ^ D
        ≤ 2 ^ C * 2 ^ (D * (32 * (S + 1) ^ 4)) * 2 ^ (D * (S + 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hC) hPowD
      _ = 2 ^ (C + D * (32 * (S + 1) ^ 4) + D * (S + 1)) := by simp only [← Nat.pow_add]
      _ ≤ 2 ^ (S + 1) ^ (C + 32 * D + D + 6) := Nat.pow_le_pow_right (by norm_num) hExp
  }

/-- **Corollary 13 (Section 4), strict-future leftmost case**: non-emptiness for UHATs using only
strict future masking and leftmost tie-breaking is in `NEXP`. -/
theorem strictFutureLeftmostUHATNonEmpty_mem_NEXP :
    StrictFutureLeftmostUHATNonEmpty ∈ Cslib.Complexity.NEXP encUHAT := by
  obtain ⟨k, hk⟩ := exists_computableInO_uhatToLTLGuarded .strictFuture .leftmost
  refine mem_NEXP_of_expReduce_to_NP hk (fun T ↦ ?_) pastLTLNonEmpty_mem_NP
  by_cases hMT : T.UsesOnlyMaskTie .strictFuture .leftmost
  · have hMTb : uhatUsesOnlyMaskTie .strictFuture .leftmost T = true :=
      (uhatUsesOnlyMaskTie_eq_true _ _ T).mpr hMT
    simp only [hMTb, ↓reduceIte]
    constructor
    · rintro ⟨hWF, _, hne⟩
      have hLTL := (uhat_mem_nonempty_iff_ltl T).mp ⟨hWF, hne⟩
      exact ⟨hLTL.1, isPastOnly_uhatToLTL_of_strictFutureLeftmost T hMT, hLTL.2⟩
    · rintro ⟨hα, _, hne⟩
      have hU := (uhat_mem_nonempty_iff_ltl T).mpr ⟨hα, hne⟩
      exact ⟨hU.1, hMT, hU.2⟩
  · have hMTb : uhatUsesOnlyMaskTie .strictFuture .leftmost T = false := by
      rw [Bool.eq_false_iff]; intro h; exact hMT ((uhatUsesOnlyMaskTie_eq_true _ _ T).mp h)
    simp only [hMTb, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨_, h, _⟩; exact absurd h hMT
    · rintro ⟨hα, _, _⟩; exact absurd hα (by decide)

/-- **Corollary 13 (Section 4), strict-past rightmost case**: non-emptiness for UHATs using only
strict past masking and rightmost tie-breaking is in `NEXP`. -/
theorem strictPastRightmostUHATNonEmpty_mem_NEXP :
    StrictPastRightmostUHATNonEmpty ∈ Cslib.Complexity.NEXP encUHAT := by
  obtain ⟨k, hk⟩ := exists_computableInO_uhatToLTLGuarded .strictPast .rightmost
  refine mem_NEXP_of_expReduce_to_NP hk (fun T ↦ ?_) futureLTLNonEmpty_mem_NP
  by_cases hMT : T.UsesOnlyMaskTie .strictPast .rightmost
  · have hMTb : uhatUsesOnlyMaskTie .strictPast .rightmost T = true :=
      (uhatUsesOnlyMaskTie_eq_true _ _ T).mpr hMT
    simp only [hMTb, ↓reduceIte]
    constructor
    · rintro ⟨hWF, _, hne⟩
      have hLTL := (uhat_mem_nonempty_iff_ltl T).mp ⟨hWF, hne⟩
      exact ⟨hLTL.1, isFutureOnly_uhatToLTL_of_strictPastRightmost T hMT, hLTL.2⟩
    · rintro ⟨hα, _, hne⟩
      have hU := (uhat_mem_nonempty_iff_ltl T).mpr ⟨hα, hne⟩
      exact ⟨hU.1, hMT, hU.2⟩
  · have hMTb : uhatUsesOnlyMaskTie .strictPast .rightmost T = false := by
      rw [Bool.eq_false_iff]; intro h; exact hMT ((uhatUsesOnlyMaskTie_eq_true _ _ T).mp h)
    simp only [hMTb, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rintro ⟨_, h, _⟩; exact absurd h hMT
    · rintro ⟨hα, _, _⟩; exact absurd hα (by decide)

/-! ### Theorem 18 (Section 6): EXPSPACE-Completeness of UHAT Equivalence -/

private theorem polyTime_emptyUHAT : ComputableInPolyTime emptyUHAT encUnary encUHAT := by
  have hid := ComputableInPolyTime.id' (encIn := encUnary)
  have hemb : ComputableInPolyTime (fun n : ℕ ↦ List.replicate n ([0] : List ℚ))
      encUnary (encList (encList encRat)) :=
    ComputableInPolyTime.mapWithInput (f := fun _ _ ↦ ([0] : List ℚ))
      (pt_comp ComputableInPolyTime.range hid fun _ ↦ rfl)
      (ComputableInPolyTime.const ([0] : List ℚ))
      |>.of_enc_eq fun n ↦ by
        congr 1
        apply List.ext_getElem (by simp)
        intro i h1 _; simp
  exact ((hid.prod (ComputableInPolyTime.const (encOut := encUnary) 1)).prod
    (hemb.prod ((ComputableInPolyTime.const (encOut := encList encUHATLayer)
      ([] : List UHATLayer)).prod
      ((ComputableInPolyTime.const (encOut := encList encRat) ([0] : List ℚ)).prod
        (ComputableInPolyTime.const (encOut := encOutputPos) OutputPos.last))))).of_enc_eq
          fun _ ↦ by rw [encUHAT_apply]; simp

/-- Lower bound of **Theorem 18 (Section 6)**: equivalence of UHATs is `EXPSPACE`-hard. -/
theorem uhatEquiv_expspaceHard :
    PolyTimeHard @Cslib.Complexity.EXPSPACE (encPair encUHAT encUHAT) UHATEquiv := by
  have hComplHard : PolyTimeHard @Cslib.Complexity.EXPSPACE encExpTilingInstance
      ExpTilingProblemᶜ := by
    intro α encA A hA
    obtain ⟨f, hf, hred⟩ := expTilingProblem_expspaceHard encA Aᶜ (compl_mem_EXPSPACE hA)
    refine ⟨f, hf, fun a ↦ ?_⟩
    simpa only [Set.mem_compl_iff, not_not] using not_congr (hred a)
  have hRed : PolyTimeReducible encExpTilingInstance (encPair encUHAT encUHAT)
      ExpTilingProblemᶜ UHATEquiv := by
    let f (inst : ExpTilingInstance) : UHAT × UHAT :=
      let T := tilingToUHAT false inst
      (T, emptyUHAT T.alphSize)
    have hf : ComputableInPolyTime f encExpTilingInstance (encPair encUHAT encUHAT) :=
      (polyTime_tilingToUHAT false).prod
        (pt_comp polyTime_emptyUHAT
          (pt_comp polyTime_uhat_unpack_local.fst'.fst' (polyTime_tilingToUHAT false) fun _ ↦ rfl)
          fun _ ↦ rfl)
    refine ⟨f, hf, fun inst ↦ ?_⟩
    set T := tilingToUHAT false inst
    have hWF : T.WellFormed := wellFormed_tilingToUHAT false inst
    have hWFE : (emptyUHAT T.alphSize).WellFormed := wellFormed_emptyUHAT hWF.1
    change ¬HasExpTiling inst ↔ (T.WellFormed ∧ (emptyUHAT T.alphSize).WellFormed ∧
      ∃ h : T.alphSize = (emptyUHAT T.alphSize).alphSize,
        ∀ w : List (Fin T.alphSize),
          w ∈ T.language ↔ w.map (Fin.cast h) ∈ (emptyUHAT T.alphSize).language)
    rw [hasExpTiling_iff_tilingToUHAT_nonempty inst]
    constructor
    · intro hne
      refine ⟨hWF, hWFE, rfl, fun w ↦ ?_⟩
      rw [language_emptyUHAT]
      exact ⟨fun hw ↦ absurd ⟨w, hw⟩ hne, False.elim⟩
    · rintro ⟨_, _, hα, heq⟩ ⟨w, hw⟩
      have hw' := (heq w).mp hw
      rw [language_emptyUHAT] at hw'
      exact hw'
  exact hComplHard.trans hRed

/-- Rewrites an `LTLRecognizer` into an LTL formula evaluated at position `0` matching the
recognizer on every non-empty word. -/
@[expose] def ltlAtFirst (R : LTLRecognizer) : LTLFormula ℕ :=
  match R.outputPos with
  | .first => R.formula
  | .last =>
    let lastHere := LTLFormula.top.future.neg.and R.formula
    lastHere.or lastHere.future

private theorem ltlAtFirst_eval (R : LTLRecognizer) (w : List ℕ) (h : 0 < w.length) :
    (ltlAtFirst R).eval w ⟨0, h⟩ = R.formula.eval w (R.outputPos.index w.length h) := by
  cases hOp : R.outputPos with
  | first => simp [ltlAtFirst, hOp]
  | last =>
    simp only [ltlAtFirst, hOp, OutputPos.index_last]
    apply Bool.eq_iff_iff.mpr
    simp only [LTLFormula.eval_or, Bool.or_eq_true, LTLFormula.eval_and, Bool.and_eq_true,
      LTLFormula.eval_neg, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      LTLFormula.eval_future_eq_true, LTLFormula.eval_top, and_true]
    by_cases h1 : w.length = 1
    · constructor
      · rintro (⟨_, hφ⟩ | ⟨j, hj, _⟩)
        · have h0 : (⟨0, h⟩ : Fin w.length) = ⟨w.length - 1, Nat.sub_lt h Nat.one_pos⟩ :=
            Fin.ext (by simp; omega)
          rwa [← h0]
        · have hjlt := j.isLt; change 0 < j.val at hj; omega
      · intro hφ
        left
        refine ⟨fun ⟨j, hj⟩ ↦ by have hjlt := j.isLt; change 0 < j.val at hj; omega, ?_⟩
        have h0 : (⟨0, h⟩ : Fin w.length) = ⟨w.length - 1, Nat.sub_lt h Nat.one_pos⟩ :=
          Fin.ext (by simp; omega)
        rwa [h0]
    · have hgt : 0 < w.length - 1 := by omega
      constructor
      · rintro (⟨hno, _⟩ | ⟨j, _, hlast, hφ⟩)
        · exact absurd ⟨⟨w.length - 1, Nat.sub_lt h Nat.one_pos⟩, hgt⟩ hno
        · have hj_eq : j = ⟨w.length - 1, Nat.sub_lt h Nat.one_pos⟩ := by
            apply Fin.ext
            by_contra hne
            have hjlt := j.isLt
            dsimp only at hne
            have hlt : j.val + 1 < w.length := by omega
            exact hlast ⟨⟨j.val + 1, hlt⟩, Nat.lt_succ_self j.val⟩
          rwa [← hj_eq]
      · intro hφ
        right
        refine ⟨⟨w.length - 1, Nat.sub_lt h Nat.one_pos⟩, hgt, fun ⟨k, hk⟩ ↦ ?_, hφ⟩
        have hklt := k.isLt; change w.length - 1 < k.val at hk; omega

private theorem polyTime_uhat_isWellFormed_local :
    ComputableInPolyTime UHAT.isWellFormed encUHAT encBool := by
  have hAffUnp : ComputableInPolyTime
      (fun f : AffineMap ↦ ((f.inDim, f.outDim), (f.matrix, f.bias)))
      encAffineMap
      (encPair (encPair encUnary encUnary) (encPair (encList (encList encRat)) (encList encRat))) :=
    ComputableInPolyTime.id'.of_enc_eq fun _ ↦ by rw [encAffineMap_apply]
  have hAffWF : ComputableInPolyTime AffineMap.isWellFormed encAffineMap encBool := by
    have h1 := pt_lt (ComputableInPolyTime.const 0) hAffUnp.fst'.fst'
    have h2 := pt_lt (ComputableInPolyTime.const 0) hAffUnp.fst'.snd'
    have h3 := pt_eq (pt_comp (ComputableInPolyTime.length_list (encList encRat))
      hAffUnp.snd'.fst' fun _ ↦ rfl) hAffUnp.fst'.snd'
    have h4 := pt_eq (pt_comp (ComputableInPolyTime.length_list encRat)
      hAffUnp.snd'.snd' fun _ ↦ rfl) hAffUnp.fst'.snd'
    have hrow : ComputableInPolyTime
        (fun p : AffineMap × List ℚ ↦ decide (p.2.length = p.1.inDim))
        (encPair encAffineMap (encList encRat)) encBool :=
      pt_eq (pt_comp (ComputableInPolyTime.length_list encRat)
          (ComputableInPolyTime.snd encAffineMap (encList encRat)) fun _ ↦ rfl)
        (pt_comp hAffUnp.fst'.fst'
          (ComputableInPolyTime.fst encAffineMap (encList encRat)) fun _ ↦ rfl)
    have h5 := ComputableInPolyTime.allWithInput
      (test := fun (f : AffineMap) (r : List ℚ) ↦ decide (r.length = f.inDim))
      hAffUnp.snd'.fst' hrow
    exact (pt_and (pt_and (pt_and (pt_and h1 h2) h3) h5) h4).of_enc_eq fun _ ↦ rfl
  have hUhaWF : ComputableInPolyTime UHALayer.isWellFormed encUHALayer encBool := by
    have hin := polyTime_uha_unpack_local.fst'.fst'
    have hout := polyTime_uha_unpack_local.fst'.snd'
    have hq := polyTime_uha_unpack_local.snd'.fst'.fst'
    have hk := polyTime_uha_unpack_local.snd'.fst'.snd'
    have ho := polyTime_uha_unpack_local.snd'.snd'.fst'
    have h2in := pt_comp ComputableInPolyTime.unary_mul
      ((ComputableInPolyTime.const 2).prod hin) fun _ ↦ rfl
    have hq_in := pt_comp hAffUnp.fst'.fst' hq fun _ ↦ rfl
    have hq_out := pt_comp hAffUnp.fst'.snd' hq fun _ ↦ rfl
    have hk_in := pt_comp hAffUnp.fst'.fst' hk fun _ ↦ rfl
    have hk_out := pt_comp hAffUnp.fst'.snd' hk fun _ ↦ rfl
    have ho_in := pt_comp hAffUnp.fst'.fst' ho fun _ ↦ rfl
    have ho_out := pt_comp hAffUnp.fst'.snd' ho fun _ ↦ rfl
    have hall := pt_and (pt_and (pt_and (pt_and (pt_and (pt_and (pt_and (pt_and (pt_and (pt_and
      (pt_lt (ComputableInPolyTime.const 0) hin)
      (pt_lt (ComputableInPolyTime.const 0) hout))
      (pt_comp hAffWF hq fun _ ↦ rfl)) (pt_eq hq_in hin)) (pt_eq hq_out hin))
      (pt_comp hAffWF hk fun _ ↦ rfl)) (pt_eq hk_in hin)) (pt_eq hk_out hin))
      (pt_comp hAffWF ho fun _ ↦ rfl)) (pt_eq ho_in h2in)) (pt_eq ho_out hout)
    exact hall.of_enc_eq fun _ ↦ rfl
  have hLIn : ComputableInPolyTime UHATLayer.inDim encUHATLayer encUnary :=
    pt_comp (ComputableInPolyTime.sumElim polyTime_uha_unpack_local.fst'.fst'
      (ComputableInPolyTime.fst encUnary encUnary))
      polyTime_uhatLayer_unpack_local fun L ↦ by cases L <;> rfl
  have hLOut : ComputableInPolyTime UHATLayer.outDim encUHATLayer encUnary :=
    pt_comp (ComputableInPolyTime.sumElim polyTime_uha_unpack_local.fst'.snd'
      (ComputableInPolyTime.fst encUnary encUnary))
      polyTime_uhatLayer_unpack_local fun L ↦ by cases L <;> rfl
  have hLWF : ComputableInPolyTime UHATLayer.isWellFormed encUHATLayer encBool := by
    have hrelu := pt_and
      (pt_lt (ComputableInPolyTime.const 0) (ComputableInPolyTime.fst encUnary encUnary))
      (pt_lt (ComputableInPolyTime.snd encUnary encUnary)
        (ComputableInPolyTime.fst encUnary encUnary))
    exact pt_comp (ComputableInPolyTime.sumElim hUhaWF hrelu)
      polyTime_uhatLayer_unpack_local fun L ↦ by cases L <;> rfl
  have hOutFold : ComputableInPolyTime (fun p : ℕ × List UHATLayer ↦ layersOutDim p.1 p.2)
      (encPair encUnary (encList encUHATLayer)) encUnary := by
    have hfold : ComputableInPolyTime
        (fun p : ℕ × List UHATLayer ↦ p.2.foldl (fun (_ : ℕ) L ↦ L.outDim) p.1)
        (encPair encUnary (encList encUHATLayer)) encUnary := by
      refine ComputableInPolyTime.foldl'
        (ComputableInPolyTime.snd encUnary (encList encUHATLayer))
        (ComputableInPolyTime.fst encUnary (encList encUHATLayer))
        (pt_comp hLOut (ComputableInPolyTime.snd encUnary encUHATLayer) fun _ ↦ rfl)
        (B := fun p : ℕ × List UHATLayer ↦ (encPair encUnary (encList encUHATLayer) p).length)
        (PolyBounded.of_forall_le 1 1 fun p ↦ by simp) fun p i _ ↦ ?_
      have haux : ∀ (ls : List UHATLayer) (d : ℕ),
          ls.foldl (fun (_ : ℕ) L ↦ L.outDim) d ≤ d + (encList encUHATLayer ls).length := by
        intro ls d
        induction ls generalizing d with
        | nil => simp
        | cons L ls ih =>
          simp only [List.foldl_cons, encList_cons, List.length_append, length_frame]
          have h1 := ih L.outDim; have h2 := uhatLayer_outDim_le_enc L; omega
      have h1 := haux (p.2.take i) p.1
      have h2 := length_encList_take_le encUHATLayer p.2 i
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega
    exact hfold.of_enc_eq fun p ↦ by
      congr 1
      have : ∀ (ls : List UHATLayer) (d : ℕ),
          layersOutDim d ls = ls.foldl (fun (_ : ℕ) L ↦ L.outDim) d := by
        intro ls; induction ls with | nil => intro _; rfl | cons L ls ih => intro d; exact ih _
      exact this p.2 p.1
  have hLayersWF : ComputableInPolyTime
      (fun p : ℕ × List UHATLayer ↦ layersAreWellFormed p.1 p.2)
      (encPair encUnary (encList encUHATLayer)) encBool := by
    let step : (Bool × ℕ) → UHATLayer → (Bool × ℕ) :=
      fun st L ↦ (st.1 && L.isWellFormed && decide (L.inDim = st.2), L.outDim)
    have hstep : ComputableInPolyTime (fun q : (Bool × ℕ) × UHATLayer ↦ step q.1 q.2)
        (encPair (encPair encBool encUnary) encUHATLayer) (encPair encBool encUnary) := by
      have hid := ComputableInPolyTime.id'
        (encIn := encPair (encPair encBool encUnary) encUHATLayer)
      exact (pt_and (pt_and hid.fst'.fst' (pt_comp hLWF hid.snd' fun _ ↦ rfl))
        (pt_eq (pt_comp hLIn hid.snd' fun _ ↦ rfl) hid.fst'.snd')).prod
        (pt_comp hLOut hid.snd' fun _ ↦ rfl)
    have hfold : ComputableInPolyTime
        (fun p : ℕ × List UHATLayer ↦ p.2.foldl step (true, p.1))
        (encPair encUnary (encList encUHATLayer)) (encPair encBool encUnary) := by
      refine ComputableInPolyTime.foldl'
        (ComputableInPolyTime.snd encUnary (encList encUHATLayer))
        ((ComputableInPolyTime.const true).prod (ComputableInPolyTime.fst encUnary _))
        hstep
        (B := fun p : ℕ × List UHATLayer ↦
          4 + (encPair encUnary (encList encUHATLayer) p).length)
        (PolyBounded.of_forall_le 5 1 fun p ↦ by simp; omega) fun p i _ ↦ ?_
      have haux : ∀ (ls : List UHATLayer) (st : Bool × ℕ),
          (ls.foldl step st).2 ≤ st.2 + (encList encUHATLayer ls).length := by
        intro ls st
        induction ls generalizing st with
        | nil => simp
        | cons L ls ih =>
          simp only [List.foldl_cons, encList_cons, List.length_append, length_frame]
          have h1 := ih (step st L); have h2 := uhatLayer_outDim_le_enc L
          change (ls.foldl step (step st L)).2 ≤ L.outDim + (encList encUHATLayer ls).length at h1
          omega
      have h1 := haux (p.2.take i) (true, p.1)
      have h2 := length_encList_take_le encUHATLayer p.2 i
      have hblen : ∀ b : Bool, (encBool b).length = 1 := fun b ↦ by cases b <;> rfl
      simp only [length_encPair, encUnary_apply, List.length_replicate, hblen]; omega
    exact hfold.fst'.of_enc_eq fun p ↦ by
      congr 1
      have : ∀ (ls : List UHATLayer) (b : Bool) (d : ℕ),
          (ls.foldl step (b, d)).1 = (b && layersAreWellFormed d ls) := by
        intro ls
        induction ls with
        | nil => intro b d; simp
        | cons L ls ih =>
          intro b d
          simp only [List.foldl_cons]
          rw [show step (b, d) L = (b && L.isWellFormed && decide (L.inDim = d), L.outDim) from rfl,
            ih, layersAreWellFormed_cons]
          simp only [Bool.and_assoc]
      simpa using (this p.2 true p.1).symm
  have halph := polyTime_uhat_unpack_local.fst'.fst'
  have hembDim := polyTime_uhat_unpack_local.fst'.snd'
  have hemb := polyTime_uhat_unpack_local.snd'.fst'
  have hlayers := polyTime_uhat_unpack_local.snd'.snd'.fst'
  have hacc := polyTime_uhat_unpack_local.snd'.snd'.snd'.fst'
  have h1 := pt_lt (ComputableInPolyTime.const 0) halph
  have h2 := pt_lt (ComputableInPolyTime.const 0) hembDim
  have h3 := pt_eq (pt_comp (ComputableInPolyTime.length_list (encList encRat)) hemb fun _ ↦ rfl)
    halph
  have hrow : ComputableInPolyTime (fun p : UHAT × List ℚ ↦ decide (p.2.length = p.1.embDim))
      (encPair encUHAT (encList encRat)) encBool :=
    pt_eq (pt_comp (ComputableInPolyTime.length_list encRat)
        (ComputableInPolyTime.snd encUHAT (encList encRat)) fun _ ↦ rfl)
      (pt_comp hembDim (ComputableInPolyTime.fst encUHAT (encList encRat)) fun _ ↦ rfl)
  have h4 := ComputableInPolyTime.allWithInput
    (test := fun (T : UHAT) (v : List ℚ) ↦ decide (v.length = T.embDim)) hemb hrow
  have h5 := pt_comp hLayersWF (hembDim.prod hlayers) fun _ ↦ rfl
  have hout := pt_comp hOutFold (hembDim.prod hlayers) fun _ ↦ rfl
  have h6 := pt_eq (pt_comp (ComputableInPolyTime.length_list encRat) hacc fun _ ↦ rfl) hout
  exact (pt_and (pt_and (pt_and (pt_and (pt_and h1 h2) h3) h4) h5) h6).of_enc_eq fun _ ↦ rfl

private theorem polyTime_ltlAtFirst :
    ComputableInPolyTime ltlAtFirst encLTL encLTLFormula := by
  have hUnp : ComputableInPolyTime
      (fun R : LTLRecognizer ↦ (R.alphSize, (R.outputPos, R.formula)))
      encLTL (encPair encUnary (encPair encOutputPos encLTLFormula)) :=
    ComputableInPolyTime.id'.of_enc_eq fun _ ↦ by rw [encLTL_apply]
  have hpos := hUnp.snd'.fst'
  have hform := hUnp.snd'.snd'
  have hLastHere := pt_ltl_and
    (ComputableInPolyTime.const LTLFormula.top.future.neg) hform
  have hLast := pt_ltl_or hLastHere (pt_ltl_future hLastHere)
  exact (ComputableInPolyTime.ite'
    (pt_eq hpos (ComputableInPolyTime.const OutputPos.first)) hform hLast).of_enc_eq fun R ↦ by
      congr 1; unfold ltlAtFirst; cases R.outputPos <;> rfl

/-- Upper bound of **Theorem 18 (Section 6)**: equivalence of UHATs is in `EXPSPACE`. -/
theorem uhatEquiv_mem_EXPSPACE :
    UHATEquiv ∈ Cslib.Complexity.EXPSPACE (encPair encUHAT encUHAT) := by
  suffices hCompl : UHATEquivᶜ ∈ Cslib.Complexity.EXPSPACE (encPair encUHAT encUHAT) by
    simpa [compl_compl] using compl_mem_EXPSPACE hCompl
  let merge (q : (UHAT × UHAT) × (LTLRecognizer × LTLRecognizer)) : LTLRecognizer :=
    let T₁ := q.1.1; let T₂ := q.1.2; let R₁ := q.2.1; let R₂ := q.2.2
    if T₁.isWellFormed && T₂.isWellFormed && decide (T₁.alphSize = T₂.alphSize) then
      let φ₁ := ltlAtFirst R₁
      let φ₂ := ltlAtFirst R₂
      { alphSize := T₁.alphSize
        formula := (φ₁.and φ₂.neg).or (φ₁.neg.and φ₂)
        outputPos := .first }
    else
      { alphSize := 1, formula := .top, outputPos := .first }
  have hMergePT : ComputableInPolyTime merge
      (encPair (encPair encUHAT encUHAT) (encPair encLTL encLTL)) encLTL := by
    have hid := ComputableInPolyTime.id'
      (encIn := encPair (encPair encUHAT encUHAT) (encPair encLTL encLTL))
    have hT₁ := hid.fst'.fst'
    have hT₂ := hid.fst'.snd'
    have hR₁ := hid.snd'.fst'
    have hR₂ := hid.snd'.snd'
    have hA₁ := pt_comp polyTime_uhat_unpack_local.fst'.fst' hT₁ fun _ ↦ rfl
    have hA₂ := pt_comp polyTime_uhat_unpack_local.fst'.fst' hT₂ fun _ ↦ rfl
    have hcond := pt_and (pt_and
      (pt_comp polyTime_uhat_isWellFormed_local hT₁ fun _ ↦ rfl)
      (pt_comp polyTime_uhat_isWellFormed_local hT₂ fun _ ↦ rfl)) (pt_eq hA₁ hA₂)
    have hφ₁ := pt_comp polyTime_ltlAtFirst hR₁ fun _ ↦ rfl
    have hφ₂ := pt_comp polyTime_ltlAtFirst hR₂ fun _ ↦ rfl
    have hdiff := pt_ltl_or (pt_ltl_and hφ₁ (pt_ltl_neg hφ₂)) (pt_ltl_and (pt_ltl_neg hφ₁) hφ₂)
    have hgood := pt_comp polyTime_mkLTLRecognizer
      (hA₁.prod ((ComputableInPolyTime.const OutputPos.first).prod hdiff)) fun _ ↦ rfl
    have hbad := ComputableInPolyTime.const
      (encIn := encPair (encPair encUHAT encUHAT) (encPair encLTL encLTL)) (encOut := encLTL)
      ({ alphSize := 1, formula := .top, outputPos := .first } : LTLRecognizer)
    exact (ComputableInPolyTime.ite' hcond hgood hbad).of_enc_eq fun _ ↦ rfl
  obtain ⟨Tm, Sm, hTm, hSm, hmO⟩ := hMergePT.exists_computableInO
  obtain ⟨cm, dm, hcm⟩ := hTm.exists_le
  obtain ⟨csm, dsm, hcsm⟩ := hSm.exists_le
  obtain ⟨k, hk⟩ := exists_computableInO_uhatToLTL
  let prep (p : UHAT × UHAT) : (UHAT × UHAT) × (LTLRecognizer × LTLRecognizer) :=
    (p, (uhatToLTL p.1, uhatToLTL p.2))
  have hprepO : ComputableInO prep (encPair encUHAT encUHAT)
      (encPair (encPair encUHAT encUHAT) (encPair encLTL encLTL))
      (fun p ↦ (encPair encUHAT encUHAT p).length +
        (((encPair encUHAT encUHAT p).length + 2 ^ (uhatSize p.1 + 1) ^ k) +
         ((encPair encUHAT encUHAT p).length + 2 ^ (uhatSize p.2 + 1) ^ k)))
      (fun p ↦ (encPair encUHAT encUHAT p).length +
        (((encPair encUHAT encUHAT p).length + 2 ^ (uhatSize p.1 + 1) ^ k) +
         ((encPair encUHAT encUHAT p).length + 2 ^ (uhatSize p.2 + 1) ^ k))) :=
    (ComputableInO.of_eq (encIn := encPair encUHAT encUHAT) (encMid := encPair encUHAT encUHAT)
      (f := id) fun _ ↦ rfl).prod
      ((hk.comp' (ComputableInO.fst encUHAT encUHAT)).prod
       (hk.comp' (ComputableInO.snd encUHAT encUHAT)))
  obtain ⟨cp, hcp⟩ := hprepO.length_le
  have hcompO := hmO.comp hprepO
  let K : ℕ := k + dm + dsm + cm + csm + cp + 12
  have hbound : ∀ p : UHAT × UHAT,
      ((encPair encUHAT encUHAT p).length +
        (((encPair encUHAT encUHAT p).length + 2 ^ (uhatSize p.1 + 1) ^ k) +
         ((encPair encUHAT encUHAT p).length + 2 ^ (uhatSize p.2 + 1) ^ k))) +
        Tm (prep p) ≤ 2 ^ ((encPair encUHAT encUHAT p).length + 1) ^ K ∧
      ((encPair encUHAT encUHAT p).length +
        (((encPair encUHAT encUHAT p).length + 2 ^ (uhatSize p.1 + 1) ^ k) +
         ((encPair encUHAT encUHAT p).length + 2 ^ (uhatSize p.2 + 1) ^ k))) +
        Sm (prep p) ≤ 2 ^ ((encPair encUHAT encUHAT p).length + 1) ^ K := by
    intro p
    set L := (encPair encUHAT encUHAT p).length
    have hL1 : uhatSize p.1 ≤ L := by
      change (encUHAT p.1).length ≤ (encPair encUHAT encUHAT p).length
      simp only [length_encPair]; omega
    have hL2 : uhatSize p.2 ≤ L := by
      change (encUHAT p.2).length ≤ (encPair encUHAT encUHAT p).length
      simp only [length_encPair]; omega
    have hLpos : 1 ≤ L + 1 := Nat.succ_pos L
    have h2le : 2 ≤ L + 1 := by
      have : 1 ≤ L := by
        change 1 ≤ (encPair encUHAT encUHAT p).length
        simp only [length_encPair]; omega
      omega
    set P := (L + 1) ^ k
    have hP1 : (uhatSize p.1 + 1) ^ k ≤ P := Nat.pow_le_pow_left (by omega) k
    have hP2 : (uhatSize p.2 + 1) ^ k ≤ P := Nat.pow_le_pow_left (by omega) k
    have hprepLe : L + ((L + 2 ^ (uhatSize p.1 + 1) ^ k) + (L + 2 ^ (uhatSize p.2 + 1) ^ k)) ≤
        2 ^ (P + L + 3) := by
      have h1 : L ≤ 2 ^ (P + L) :=
        Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h2 : 2 ^ (uhatSize p.1 + 1) ^ k ≤ 2 ^ (P + L) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ (uhatSize p.2 + 1) ^ k ≤ 2 ^ (P + L) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      have h8 : 8 * 2 ^ (P + L) = 2 ^ (P + L + 3) := by
        rw [Nat.pow_add]; ring
      omega
    have hlenPrep :
        (encPair (encPair encUHAT encUHAT) (encPair encLTL encLTL) (prep p)).length + 1 ≤
        2 ^ (P + L + cp + 5) := by
      have h1 : (encPair (encPair encUHAT encUHAT) (encPair encLTL encLTL) (prep p)).length ≤
          cp * (L + ((L + 2 ^ (uhatSize p.1 + 1) ^ k) + (L + 2 ^ (uhatSize p.2 + 1) ^ k)) + 1) :=
        hcp p
      have h2 : (L + ((L + 2 ^ (uhatSize p.1 + 1) ^ k) + (L + 2 ^ (uhatSize p.2 + 1) ^ k))) + 1 ≤
          2 ^ (P + L + 4) := by
        have : 1 ≤ 2 ^ (P + L + 3) := Nat.one_le_two_pow
        rw [Nat.pow_succ]; omega
      have h3 : cp * ((L + ((L + 2 ^ (uhatSize p.1 + 1) ^ k) +
          (L + 2 ^ (uhatSize p.2 + 1) ^ k))) + 1) ≤ 2 ^ (cp + (P + L + 4)) := by
        calc _ ≤ 2 ^ cp * 2 ^ (P + L + 4) := Nat.mul_le_mul Nat.lt_two_pow_self.le h2
          _ = 2 ^ (cp + (P + L + 4)) := (Nat.pow_add 2 _ _).symm
      have h4 : 1 ≤ 2 ^ (cp + (P + L + 4)) := Nat.one_le_two_pow
      have h5 : 2 ^ (cp + (P + L + 4)) + 2 ^ (cp + (P + L + 4)) = 2 ^ (P + L + cp + 5) := by
        have : P + L + cp + 5 = (cp + (P + L + 4)) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
      omega
    have hExpBound : ∀ (c0 d0 : ℕ), c0 ≤ cm + csm → d0 ≤ dm + dsm →
        2 ^ (P + L + 3) + c0 * (2 ^ (P + L + cp + 5)) ^ d0 ≤ 2 ^ (L + 1) ^ K := by
      intro c0 d0 hc0 hd0
      set E0 := c0 + (d0 + 1) * (P + L + cp + 5)
      have ht2 : c0 * (2 ^ (P + L + cp + 5)) ^ d0 ≤ 2 ^ E0 := by
        calc c0 * (2 ^ (P + L + cp + 5)) ^ d0
            ≤ 2 ^ c0 * 2 ^ ((P + L + cp + 5) * d0) := by
              rw [← Nat.pow_mul]; exact Nat.mul_le_mul Nat.lt_two_pow_self.le le_rfl
          _ = 2 ^ (c0 + d0 * (P + L + cp + 5)) := by rw [← Nat.pow_add, Nat.mul_comm d0]
          _ ≤ 2 ^ E0 := Nat.pow_le_pow_right (by norm_num)
              (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ d0)) c0)
      have hA : 2 ^ (P + L + 3) ≤ 2 ^ E0 :=
        Nat.pow_le_pow_right (by norm_num) (by
          have : 1 * (P + L + cp + 5) ≤ (d0 + 1) * (P + L + cp + 5) :=
            Nat.mul_le_mul_right _ (Nat.succ_pos d0)
          dsimp only [E0]; omega)
      have hM : E0 + 1 ≤ (L + 1) ^ K := by
        have hP_ge : 1 ≤ P := Nat.one_le_pow _ _ hLpos
        have hL_le : L ≤ P * (L + 1) := by nlinarith
        have hbase : c0 + (d0 + 1) * (cp + 7) + 2 ≤ (L + 1) ^ (K - k - 1) := by
          have hKsub : dm + dsm + cm + csm + cp + 9 ≤ K - k - 1 := by dsimp only [K]; omega
          have hlin : c0 + (d0 + 1) * (cp + 7) + 2 ≤ 2 ^ (dm + dsm + cm + csm + cp + 9) := by
            have h1 : (d0 + 1) * (cp + 7) ≤ 2 ^ (d0 + 1) * 2 ^ (cp + 7) :=
              Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
            have h2 : 2 ^ (d0 + 1) * 2 ^ (cp + 7) = 2 ^ (d0 + cp + 8) := by
              rw [← Nat.pow_add]; congr 1; omega
            have h3 : c0 + 2 ≤ 2 ^ (c0 + 2) := Nat.lt_two_pow_self.le
            have h4 : 2 ^ (c0 + 2) ≤ 2 ^ (dm + dsm + cm + csm + cp + 8) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            have h3' : c0 + 2 ≤ 2 ^ (dm + dsm + cm + csm + cp + 8) := h3.trans h4
            have h5 : 2 ^ (d0 + cp + 8) ≤ 2 ^ (dm + dsm + cm + csm + cp + 8) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
            have h1' : (d0 + 1) * (cp + 7) ≤ 2 ^ (dm + dsm + cm + csm + cp + 8) :=
              h1.trans (h2.symm ▸ h5)
            have h6 : 2 ^ (dm + dsm + cm + csm + cp + 8) + 2 ^ (dm + dsm + cm + csm + cp + 8) =
                2 ^ (dm + dsm + cm + csm + cp + 9) := by
              conv_rhs =>
                rw [show dm + dsm + cm + csm + cp + 9 = (dm + dsm + cm + csm + cp + 8) + 1 by omega,
                  Nat.pow_succ]
              omega
            omega
          exact hlin.trans ((Nat.pow_le_pow_right (by norm_num) hKsub).trans
            (Nat.pow_le_pow_left h2le _))
        have hmul : (c0 + (d0 + 1) * (cp + 7) + 2) * (P * (L + 1)) ≤ (L + 1) ^ K := by
          calc _ ≤ (L + 1) ^ (K - k - 1) * ((L + 1) ^ k * (L + 1)) :=
                Nat.mul_le_mul_right _ hbase
            _ = (L + 1) ^ (K - k - 1 + k + 1) := by
                rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_succ]
            _ = (L + 1) ^ K := by congr 1; dsimp only [K]; omega
        have hPL : P + L + cp + 5 ≤ (cp + 7) * (P * (L + 1)) := by
          have hM1 : 1 ≤ P * (L + 1) := by clear * - hP_ge; nlinarith
          have hPM : P ≤ P * (L + 1) := by clear * - hP_ge; nlinarith
          have hcpM : cp ≤ cp * (P * (L + 1)) := Nat.le_mul_of_pos_right cp hM1
          have hexp : (cp + 7) * (P * (L + 1)) = cp * (P * (L + 1)) + 7 * (P * (L + 1)) := by ring
          omega
        have hmul1 : (d0 + 1) * (P + L + cp + 5) ≤ (d0 + 1) * ((cp + 7) * (P * (L + 1))) :=
          Nat.mul_le_mul_left (d0 + 1) hPL
        have hP1 : 1 ≤ P * (L + 1) := by clear * - hP_ge; nlinarith
        have hc01 : c0 + 1 ≤ (c0 + 2) * (P * (L + 1)) := by clear * - hP1; nlinarith
        have hE_le : E0 + 1 ≤ (c0 + (d0 + 1) * (cp + 7) + 2) * (P * (L + 1)) := by
          dsimp only [E0]
          have : (c0 + (d0 + 1) * (cp + 7) + 2) * (P * (L + 1)) =
              (c0 + 2) * (P * (L + 1)) + (d0 + 1) * ((cp + 7) * (P * (L + 1))) := by ring
          omega
        exact hE_le.trans hmul
      have h2E : 2 ^ E0 + 2 ^ E0 = 2 ^ (E0 + 1) := by rw [Nat.pow_succ]; omega
      have hsum : 2 ^ (P + L + 3) + c0 * (2 ^ (P + L + cp + 5)) ^ d0 ≤ 2 ^ (E0 + 1) := by omega
      exact hsum.trans (Nat.pow_le_pow_right (by norm_num) hM)
    exact ⟨(Nat.add_le_add hprepLe ((hcm _).trans
        (Nat.mul_le_mul_left cm (Nat.pow_le_pow_left hlenPrep dm)))).trans
        (hExpBound cm dm (by omega) (by omega)),
      (Nat.add_le_add hprepLe ((hcsm _).trans
        (Nat.mul_le_mul_left csm (Nat.pow_le_pow_left hlenPrep dsm)))).trans
        (hExpBound csm dsm (by omega) (by omega))⟩
  have hDiffO : ComputableInO (merge ∘ prep) (encPair encUHAT encUHAT) encLTL
      (fun p ↦ 2 ^ ((encPair encUHAT encUHAT p).length + 1) ^ K)
      (fun p ↦ 2 ^ ((encPair encUHAT encUHAT p).length + 1) ^ K) :=
    hcompO.mono_le (fun p ↦ (hbound p).1) (fun p ↦ (hbound p).2)
  refine mem_EXPSPACE_of_expReduce_to_PSPACE hDiffO (fun p ↦ ?_) ltlNonEmpty_mem_PSPACE
  rcases p with ⟨T₁, T₂⟩
  by_cases hOk : T₁.WellFormed ∧ T₂.WellFormed ∧ T₁.alphSize = T₂.alphSize
  · obtain ⟨hWF₁, hWF₂, hα⟩ := hOk
    have hcond : (T₁.isWellFormed && T₂.isWellFormed && decide (T₁.alphSize = T₂.alphSize)) =
        true := by
      simp [T₁.isWellFormed_eq_true.mpr hWF₁, T₂.isWellFormed_eq_true.mpr hWF₂, hα]
    have hmerge : (merge ∘ prep) (T₁, T₂) =
        { alphSize := T₁.alphSize
          formula := (ltlAtFirst (uhatToLTL T₁) |>.and (ltlAtFirst (uhatToLTL T₂)).neg).or
            ((ltlAtFirst (uhatToLTL T₁)).neg.and (ltlAtFirst (uhatToLTL T₂)))
          outputPos := .first } := by
      dsimp only [Function.comp_apply, merge, prep]; rw [hcond]; rfl
    rw [hmerge]
    have hlang1 : ∀ (w : List (Fin T₁.alphSize)) (hw : 0 < w.length),
        w ∈ T₁.language ↔
          (ltlAtFirst (uhatToLTL T₁)).eval (w.map Fin.val) ⟨0, by simpa using hw⟩ = true := by
      intro w hw
      rw [language_uhatToLTL T₁ hWF₁ w]
      have hα₁ : (uhatToLTL T₁).alphSize = T₁.alphSize := uhatToLTL_alphSize T₁
      have hmap : (w.map (Fin.cast hα₁.symm)).map Fin.val = w.map Fin.val := by
        simp [List.map_map, Function.comp_def]
      rw [ltlAtFirst_eval (uhatToLTL T₁) (w.map Fin.val) (by simpa using hw)]
      change (∃ h : 0 < (w.map (Fin.cast hα₁.symm)).length,
          (uhatToLTL T₁).formula.eval ((w.map (Fin.cast hα₁.symm)).map Fin.val)
            (((uhatToLTL T₁).outputPos.index _ h).cast (List.length_map _).symm) = true) ↔ _
      constructor
      · rintro ⟨h, hev⟩
        have hcongr : ∀ {l₁ l₂ : List ℕ} (hl : l₁ = l₂) (a : Fin l₁.length) (b : Fin l₂.length),
            a.val = b.val →
            (uhatToLTL T₁).formula.eval l₁ a = (uhatToLTL T₁).formula.eval l₂ b := by
          rintro l₁ _ rfl a b hab; congr 1; exact Fin.ext hab
        rw [← hcongr hmap
          (((uhatToLTL T₁).outputPos.index _ h).cast (List.length_map _).symm)
          ((uhatToLTL T₁).outputPos.index (w.map Fin.val).length (by simpa using hw))
          (by cases (uhatToLTL T₁).outputPos <;> simp [List.length_map])]
        exact hev
      · intro hev
        refine ⟨by simpa using hw, ?_⟩
        have hcongr : ∀ {l₁ l₂ : List ℕ} (hl : l₁ = l₂) (a : Fin l₁.length) (b : Fin l₂.length),
            a.val = b.val →
            (uhatToLTL T₁).formula.eval l₁ a = (uhatToLTL T₁).formula.eval l₂ b := by
          rintro l₁ _ rfl a b hab; congr 1; exact Fin.ext hab
        rw [hcongr hmap
          (((uhatToLTL T₁).outputPos.index _ (by simpa using hw)).cast (List.length_map _).symm)
          ((uhatToLTL T₁).outputPos.index (w.map Fin.val).length (by simpa using hw))
          (by cases (uhatToLTL T₁).outputPos <;> simp [List.length_map])]
        exact hev
    have hlang2 : ∀ (w : List (Fin T₁.alphSize)) (hw : 0 < w.length),
        w.map (Fin.cast hα) ∈ T₂.language ↔
          (ltlAtFirst (uhatToLTL T₂)).eval (w.map Fin.val) ⟨0, by simpa using hw⟩ = true := by
      intro w hw
      rw [language_uhatToLTL T₂ hWF₂ (w.map (Fin.cast hα))]
      have hα₂ : (uhatToLTL T₂).alphSize = T₂.alphSize := uhatToLTL_alphSize T₂
      have hmap : ((w.map (Fin.cast hα)).map (Fin.cast hα₂.symm)).map Fin.val = w.map Fin.val := by
        simp [List.map_map, Function.comp_def]
      rw [ltlAtFirst_eval (uhatToLTL T₂) (w.map Fin.val) (by simpa using hw)]
      change (∃ h : 0 < ((w.map (Fin.cast hα)).map (Fin.cast hα₂.symm)).length,
          (uhatToLTL T₂).formula.eval (((w.map (Fin.cast hα)).map (Fin.cast hα₂.symm)).map Fin.val)
            (((uhatToLTL T₂).outputPos.index _ h).cast (List.length_map _).symm) = true) ↔ _
      constructor
      · rintro ⟨h, hev⟩
        have hcongr : ∀ {l₁ l₂ : List ℕ} (hl : l₁ = l₂) (a : Fin l₁.length) (b : Fin l₂.length),
            a.val = b.val →
            (uhatToLTL T₂).formula.eval l₁ a = (uhatToLTL T₂).formula.eval l₂ b := by
          rintro l₁ _ rfl a b hab; congr 1; exact Fin.ext hab
        rw [← hcongr hmap
          (((uhatToLTL T₂).outputPos.index _ h).cast (List.length_map _).symm)
          ((uhatToLTL T₂).outputPos.index (w.map Fin.val).length (by simpa using hw))
          (by cases (uhatToLTL T₂).outputPos <;> simp [List.length_map])]
        exact hev
      · intro hev
        refine ⟨by simpa using hw, ?_⟩
        have hcongr : ∀ {l₁ l₂ : List ℕ} (hl : l₁ = l₂) (a : Fin l₁.length) (b : Fin l₂.length),
            a.val = b.val →
            (uhatToLTL T₂).formula.eval l₁ a = (uhatToLTL T₂).formula.eval l₂ b := by
          rintro l₁ _ rfl a b hab; congr 1; exact Fin.ext hab
        rw [hcongr hmap
          (((uhatToLTL T₂).outputPos.index _ (by simpa using hw)).cast (List.length_map _).symm)
          ((uhatToLTL T₂).outputPos.index (w.map Fin.val).length (by simpa using hw))
          (by cases (uhatToLTL T₂).outputPos <;> simp [List.length_map])]
        exact hev
    change ¬(T₁.WellFormed ∧ T₂.WellFormed ∧ ∃ h : T₁.alphSize = T₂.alphSize,
      ∀ w : List (Fin T₁.alphSize), w ∈ T₁.language ↔ w.map (Fin.cast h) ∈ T₂.language) ↔
      0 < T₁.alphSize ∧ ∃ w : List (Fin T₁.alphSize), ∃ hw : 0 < w.length,
        ((ltlAtFirst (uhatToLTL T₁) |>.and (ltlAtFirst (uhatToLTL T₂)).neg).or
          ((ltlAtFirst (uhatToLTL T₁)).neg.and (ltlAtFirst (uhatToLTL T₂)))).eval
            (w.map Fin.val) ((OutputPos.first.index w.length hw).cast (List.length_map _).symm) =
          true
    constructor
    · intro hne
      have hex : ∃ w : List (Fin T₁.alphSize),
          ¬(w ∈ T₁.language ↔ w.map (Fin.cast hα) ∈ T₂.language) := by
        by_contra hall
        push Not at hall
        exact hne ⟨hWF₁, hWF₂, hα, hall⟩
      obtain ⟨w, hw_ne⟩ := hex
      have hw_pos : 0 < w.length := by
        by_contra h0
        have hw_nil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hw_nil
        apply hw_ne
        exact ⟨fun ⟨h, _⟩ ↦ absurd h (by simp), fun ⟨h, _⟩ ↦ absurd h (by simp)⟩
      refine ⟨hWF₁.1, w, hw_pos, ?_⟩
      simp only [OutputPos.index_first, LTLFormula.eval_or, LTLFormula.eval_and,
        LTLFormula.eval_neg, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        Bool.eq_false_iff, ne_eq]
      rw [hlang1 w hw_pos, hlang2 w hw_pos] at hw_ne
      cases h1 : (ltlAtFirst (uhatToLTL T₁)).eval (w.map Fin.val) ⟨0, by simpa using hw_pos⟩ <;>
        cases h2 : (ltlAtFirst (uhatToLTL T₂)).eval (w.map Fin.val) ⟨0, by simpa using hw_pos⟩ <;>
        simp_all
    · rintro ⟨_, w, hw_pos, hev⟩ ⟨_, _, hα', hall⟩
      simp only [OutputPos.index_first, LTLFormula.eval_or, LTLFormula.eval_and,
        LTLFormula.eval_neg, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
        Bool.eq_false_iff, ne_eq] at hev
      have hsame := hall w
      rw [hlang1 w hw_pos, hlang2 w hw_pos] at hsame
      rcases hev with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (hsame.mp h1)
      · exact h1 (hsame.mpr h2)
  · have hcond : (T₁.isWellFormed && T₂.isWellFormed && decide (T₁.alphSize = T₂.alphSize)) =
        false := by
      rw [Bool.eq_false_iff]; intro h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact hOk ⟨T₁.isWellFormed_eq_true.mp h.1.1, T₂.isWellFormed_eq_true.mp h.1.2, h.2⟩
    have hmerge : (merge ∘ prep) (T₁, T₂) =
        { alphSize := 1, formula := .top, outputPos := .first } := by
      dsimp only [Function.comp_apply, merge, prep]; rw [hcond]; rfl
    rw [hmerge]
    constructor
    · intro _
      refine ⟨Nat.one_pos, [⟨0, Nat.one_pos⟩], Nat.one_pos, ?_⟩
      simp [LTLFormula.eval_top]
    · intro _ ⟨h1, h2, h3, _⟩
      exact hOk ⟨h1, h2, h3⟩

/-- **Theorem 18 (Section 6)**: the equivalence problem for UHATs is `EXPSPACE`-complete under
polynomial-time many-one reductions. -/
theorem uhatEquiv_expspaceComplete :
    PolyTimeComplete @Cslib.Complexity.EXPSPACE (encPair encUHAT encUHAT) UHATEquiv :=
  ⟨uhatEquiv_mem_EXPSPACE, uhatEquiv_expspaceHard⟩

end Papers.arxiv_2510_19315
