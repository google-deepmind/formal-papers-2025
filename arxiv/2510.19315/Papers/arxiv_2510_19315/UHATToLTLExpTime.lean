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

public import Papers.arxiv_2510_19315.UHATToLTLPoly
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exponential-Time UHAT-to-LTL Translation (Proposition 12)

This module proves that the encoding-length caps in `uhatToLTLPad` never trigger at
`N = 2 ^ uhatLTLPadExp T` (`uhatToLTLPad_eq_uhatToLTL`), yielding:

* `exists_computableInO_uhatToLTL`: `uhatToLTL` is computable in exponential time and space
  `O(2 ^ ((uhatSize T + 1) ^ k))`.
* `uhat_to_ltl_expTime`: **Proposition 12 (`prop:UHAT-LTL`)** of `arXiv:2510.19315v3`.
-/

public section

namespace Papers.arxiv_2510_19315

open Turing Turing.MultiTapeTM

/-! ### Encoding-Length Bounds Showing Caps Never Trigger at `N = 2 ^ uhatLTLPadExp T` -/

private theorem uhatSize_pos (T : UHAT) : 0 < uhatSize T := by
  change 0 < (encPair (encPair encUnary encUnary)
    (encPair (encList (encList encRat))
      (encPair (encList encUHATLayer) (encPair (encList encRat) encOutputPos)))
    ((T.alphSize, T.embDim), (T.emb, (T.layers, (T.accept, T.outputPos))))).length
  simp only [length_encPair]; omega

private theorem uhat_dims_le_uhatSize (T : UHAT) :
    T.alphSize ≤ uhatSize T ∧ T.embDim ≤ uhatSize T ∧
    T.layers.length ≤ uhatSize T ∧ ∀ L ∈ T.layers, L.outDim ≤ uhatSize T := by
  have hS : uhatSize T =
      (encPair (encPair encUnary encUnary)
        (encPair (encList (encList encRat))
          (encPair (encList encUHATLayer) (encPair (encList encRat) encOutputPos)))
        ((T.alphSize, T.embDim), (T.emb, (T.layers, (T.accept, T.outputPos))))).length := rfl
  rw [hS]
  simp only [length_encPair, encUnary_apply, List.length_replicate]
  refine ⟨by omega, by omega, ?_, fun L hL ↦ ?_⟩
  · have := length_le_length_encList encUHATLayer T.layers; omega
  · have h1 := uhatLayer_outDim_le_enc L
    have h2 := length_le_encList_of_mem encUHATLayer hL
    omega

private theorem length_encRat_grid_elem (T : UHAT) {q : ℚ} (hq : q ∈ uhatValueGrid T) :
    (encRat q).length ≤ 10 * (uhatSize T + 1) ^ 2 := by
  obtain ⟨S, hS⟩ : ∃ S, S = uhatSize T := ⟨_, rfl⟩
  have hBpow : uhatNumBound T < 2 ^ (2 * S ^ 2 + 3 * S + 1) :=
    hS ▸ uhatNumBound_lt_two_pow T
  have hDpos : 0 < uhatCommonDen T := uhatCommonDen_pos T
  have hDle : uhatCommonDen T ≤ 2 ^ S := hS ▸ uhatCommonDen_le_two_pow T
  rw [← hS]
  obtain ⟨z, hzabs, rfl⟩ := (mem_uhatValueGrid_iff T q).mp hq
  have hqmul : (z : ℚ) * ((Rat.divInt z (uhatCommonDen T : ℤ)).den : ℚ) =
      ((Rat.divInt z (uhatCommonDen T : ℤ)).num : ℚ) * (uhatCommonDen T : ℚ) := by
    have hD0 : (uhatCommonDen T : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
    have hm := Rat.mul_den_eq_num (Rat.divInt z (uhatCommonDen T : ℤ))
    have hdiv : (Rat.divInt z (uhatCommonDen T : ℤ)) = (z : ℚ) / (uhatCommonDen T : ℚ) := by
      rw [Rat.divInt_eq_div, Int.cast_natCast]
    calc (z : ℚ) * ((Rat.divInt z (uhatCommonDen T : ℤ)).den : ℚ)
        = ((z : ℚ) / (uhatCommonDen T : ℚ) * ((Rat.divInt z (uhatCommonDen T : ℤ)).den : ℚ)) *
            (uhatCommonDen T : ℚ) := by rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hD0]
      _ = ((Rat.divInt z (uhatCommonDen T : ℤ)).num : ℚ) * (uhatCommonDen T : ℚ) := by
          rw [← hdiv, hm]
  have hint : z * ((Rat.divInt z (uhatCommonDen T : ℤ)).den : ℤ) =
      (Rat.divInt z (uhatCommonDen T : ℤ)).num * (uhatCommonDen T : ℤ) := by
    exact_mod_cast hqmul
  have hnat : z.natAbs * (Rat.divInt z (uhatCommonDen T : ℤ)).den =
      (Rat.divInt z (uhatCommonDen T : ℤ)).num.natAbs * uhatCommonDen T := by
    have h1 := congrArg Int.natAbs hint
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h1
  have hdenLe : (Rat.divInt z (uhatCommonDen T : ℤ)).den ≤ uhatCommonDen T := by
    have hdv : (Rat.divInt z (uhatCommonDen T : ℤ)).den ∣
        (Rat.divInt z (uhatCommonDen T : ℤ)).num.natAbs * uhatCommonDen T :=
      ⟨z.natAbs, by rw [← hnat, mul_comm]⟩
    exact Nat.le_of_dvd hDpos
      ((Rat.divInt z (uhatCommonDen T : ℤ)).reduced.symm.dvd_of_dvd_mul_left hdv)
  have hnumLe : (Rat.divInt z (uhatCommonDen T : ℤ)).num.natAbs ≤ uhatNumBound T := by
    have hle : (Rat.divInt z (uhatCommonDen T : ℤ)).num.natAbs * uhatCommonDen T ≤
        uhatNumBound T * uhatCommonDen T := by
      rw [← hnat]; exact Nat.mul_le_mul hzabs hdenLe
    exact Nat.le_of_mul_le_mul_right hle hDpos
  rw [length_encRat]
  have hns : (Rat.divInt z (uhatCommonDen T : ℤ)).num.natAbs.size ≤ 2 * S ^ 2 + 3 * S + 1 := by
    apply Nat.size_le.mpr
    exact hnumLe.trans_lt hBpow
  have hds : (Rat.divInt z (uhatCommonDen T : ℤ)).den.size ≤ S + 1 := by
    apply Nat.size_le.mpr
    exact (hdenLe.trans hDle).trans_lt (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
  nlinarith

private theorem nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n :=
  Nat.le_of_lt n.lt_two_pow_self

private theorem uhatValueGridCap_eq (T : UHAT) {N : ℕ}
    (hN : 2 ^ (2 * (uhatSize T) ^ 2 + 3 * uhatSize T + 2) ≤ N) :
    uhatValueGridCap T N = uhatValueGrid T :=
  uhatValueGridCap_eq_uhatValueGrid
    ((length_uhatValueGrid T ▸ length_uhatValueGrid_le T).trans hN)

private theorem length_encVec_of_mem_vecGrid (T : UHAT) {d : ℕ} (hd : d ≤ uhatSize T)
    {v : List ℚ} (hv : v ∈ vecGrid (uhatValueGrid T) d) :
    (encList encRat v).length ≤ 25 * (uhatSize T + 1) ^ 3 := by
  obtain ⟨hvLen, hvMem⟩ := (mem_vecGrid_iff _ _ _).mp hv
  have h1 := length_encList_le encRat v (b := 10 * (uhatSize T + 1) ^ 2)
    fun q hq ↦ length_encRat_grid_elem T (hvMem q hq)
  rw [hvLen] at h1
  obtain ⟨S, hS⟩ : ∃ S, S = uhatSize T := ⟨_, rfl⟩
  rw [← hS] at hd h1 ⊢
  nlinarith [Nat.mul_le_mul_right (2 * (10 * (S + 1) ^ 2) + 1) hd]

private theorem length_encVecGrid_le (T : UHAT) {d : ℕ} (hd : d ≤ uhatSize T) :
    (encList (encList encRat) (vecGrid (uhatValueGrid T) d)).length ≤
      2 ^ (3 * (uhatSize T + 1) ^ 3) := by
  obtain ⟨S, hS⟩ : ∃ S, S = uhatSize T := ⟨_, rfl⟩
  have h1 := length_encList_le (encList encRat) (vecGrid (uhatValueGrid T) d)
    (b := 25 * (uhatSize T + 1) ^ 3) fun v hv ↦ length_encVec_of_mem_vecGrid T hd hv
  rw [length_vecGrid] at h1
  have hF := length_uhatValueGrid_le T
  rw [← hS] at hd h1 hF ⊢
  have hFpos : 1 ≤ (uhatValueGrid T).length := by rw [length_uhatValueGrid]; omega
  have hpow : (uhatValueGrid T).length ^ d ≤ 2 ^ (2 * S ^ 3 + 3 * S ^ 2 + 2 * S) := by
    calc (uhatValueGrid T).length ^ d
        ≤ (uhatValueGrid T).length ^ S := Nat.pow_le_pow_right hFpos hd
      _ ≤ (2 ^ (2 * S ^ 2 + 3 * S + 2)) ^ S := Nat.pow_le_pow_left hF S
      _ = 2 ^ ((2 * S ^ 2 + 3 * S + 2) * S) := (Nat.pow_mul 2 _ S).symm
      _ = 2 ^ (2 * S ^ 3 + 3 * S ^ 2 + 2 * S) := by congr 1; ring
  have hcoeff : 2 * (25 * (S + 1) ^ 3) + 1 ≤ 2 ^ ((S + 1) ^ 3 + 6) := by
    have h6 : 51 ≤ 2 ^ 6 := by norm_num
    have hpowS : (S + 1) ^ 3 ≤ 2 ^ ((S + 1) ^ 3) := nat_le_two_pow _
    have h1le : 1 ≤ (S + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos S)
    calc 2 * (25 * (S + 1) ^ 3) + 1 ≤ 51 * (S + 1) ^ 3 := by omega
      _ ≤ 2 ^ 6 * 2 ^ ((S + 1) ^ 3) := Nat.mul_le_mul h6 hpowS
      _ = 2 ^ ((S + 1) ^ 3 + 6) := by rw [← Nat.pow_add]; ring_nf
  have hexp : (2 * S ^ 3 + 3 * S ^ 2 + 2 * S) + ((S + 1) ^ 3 + 6) ≤ 3 * (S + 1) ^ 3 := by
    have hSpos : 1 ≤ S := hS ▸ uhatSize_pos T
    nlinarith [sq_nonneg S]
  calc (encList (encList encRat) (vecGrid (uhatValueGrid T) d)).length
      ≤ (uhatValueGrid T).length ^ d * (2 * (25 * (S + 1) ^ 3) + 1) := h1
    _ ≤ 2 ^ (2 * S ^ 3 + 3 * S ^ 2 + 2 * S) * 2 ^ ((S + 1) ^ 3 + 6) := Nat.mul_le_mul hpow hcoeff
    _ = 2 ^ ((2 * S ^ 3 + 3 * S ^ 2 + 2 * S) + ((S + 1) ^ 3 + 6)) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ (3 * (S + 1) ^ 3) := Nat.pow_le_pow_right (by norm_num) hexp

private theorem vecGridCap_eq_vecGrid (T : UHAT) {d N : ℕ} (hd : d ≤ uhatSize T)
    (hN : 2 ^ (3 * (uhatSize T + 1) ^ 3) ≤ N) :
    vecGridCap (uhatValueGrid T) d N = vecGrid (uhatValueGrid T) d := by
  induction d with
  | zero => exact vecGridCap_zero _ _
  | succ d ih =>
    exact vecGridCap_succ_of_le (ih (by omega)) ((length_encVecGrid_le T hd).trans hN)

private theorem nodeCount_bigOr_le {fs : List (LTLFormula ℕ)} {M : ℕ} (hM : 1 ≤ M)
    (hfs : ∀ φ ∈ fs, φ.nodeCount ≤ M) :
    (LTLFormula.bigOr fs).nodeCount ≤ 2 * fs.length * M + 1 := by
  rw [LTLFormula.nodeCount_bigOr]
  have hsum : (fs.map LTLFormula.nodeCount).sum ≤ fs.length * M := by
    have := List.sum_le_length_nsmul (fs.map LTLFormula.nodeCount) M (fun x hx ↦ by
      obtain ⟨φ, hφ, rfl⟩ := List.mem_map.mp hx; exact hfs φ hφ)
    simpa using this
  nlinarith

private theorem tokens_bigOr_bound {fs : List (LTLFormula ℕ)} {B : ℕ}
    (hfs : ∀ φ ∈ fs, ∀ t ∈ φ.tokens, t.2 ≤ B) :
    ∀ t ∈ (LTLFormula.bigOr fs).tokens, t.2 ≤ B := by
  intro t ht
  rw [LTLFormula.tokens_bigOr] at ht
  simp only [List.mem_append, List.mem_replicate, List.mem_singleton, List.mem_flatMap] at ht
  rcases ht with ((⟨_, rfl⟩ | rfl) | ⟨φ, hφ, htφ⟩)
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact hfs φ hφ t htφ

private theorem length_encLTLFormula_of_tokens_le {φ : LTLFormula ℕ} {B : ℕ}
    (hB : ∀ t ∈ φ.tokens, t.2 ≤ B) :
    (encLTLFormula φ).length ≤ φ.nodeCount * (2 * B + 33) := by
  change (encList encLTLToken φ.tokens).length ≤ _
  have htok : ∀ t ∈ φ.tokens, (encLTLToken t).length ≤ B + 16 := fun t ht ↦ by
    have hk : t.1.toNat ≤ 7 := by cases t.1 <;> decide
    have hn : (encNat t.2).length ≤ t.2 + 1 := by
      have hlt : t.2 < 2 ^ (t.2 + 1) :=
        t.2.lt_two_pow_self.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))
      have := Nat.size_le.mpr hlt
      simpa [encNat_apply, Nat.size_eq_bits_len] using this
    have htB := hB t ht
    change (encPair encLTLKind encNat t).length ≤ B + 16
    simp only [length_encPair, encLTLKind_apply, encUnary_apply,
      List.length_replicate]
    omega
  have h1 := length_encList_le encLTLToken φ.tokens (b := B + 16) htok
  rw [LTLFormula.length_tokens] at h1
  exact h1.trans (by nlinarith)

private theorem uhatAttnFormula_bounds {prev : List (List ℚ × LTLFormula ℕ)} {M B : ℕ}
    (hM : 1 ≤ M) (hprevN : ∀ p ∈ prev, p.2.nodeCount ≤ M)
    (hprevT : ∀ p ∈ prev, ∀ t ∈ p.2.tokens, t.2 ≤ B)
    (A : UHALayer) (v : List ℚ) :
    (uhatAttnFormula prev A v).nodeCount ≤ 200 * (prev.length + 1) ^ 3 * M ∧
    ∀ t ∈ (uhatAttnFormula prev A v).tokens, t.2 ≤ B := by
  have hD : ∀ (f : (List ℚ × LTLFormula ℕ) → Bool),
      (LTLFormula.bigOr ((prev.filter f).map Prod.snd)).nodeCount ≤ 2 * prev.length * M + 1 ∧
      ∀ t ∈ (LTLFormula.bigOr ((prev.filter f).map Prod.snd)).tokens, t.2 ≤ B := fun f ↦ by
    refine ⟨?_, tokens_bigOr_bound fun φ hφ ↦ ?_⟩
    · have hle := nodeCount_bigOr_le hM (fs := (prev.filter f).map Prod.snd) fun φ hφ ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hφ
        exact hprevN p (List.mem_filter.mp hp).1
      have hflen : ((prev.filter f).map Prod.snd).length ≤ prev.length := by
        rw [List.length_map]; exact List.length_filter_le _ _
      nlinarith
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hφ
      exact hprevT p (List.mem_filter.mp hp).1
  have hltB : ∀ u a, (disjScoreLt prev A u a).nodeCount ≤ 2 * prev.length * M + 1 ∧
      ∀ t ∈ (disjScoreLt prev A u a).tokens, t.2 ≤ B :=
    fun u a ↦ hD (fun p ↦ decide (A.score u p.1 < A.score u a))
  have hgtB : ∀ u a, (disjScoreGt prev A u a).nodeCount ≤ 2 * prev.length * M + 1 ∧
      ∀ t ∈ (disjScoreGt prev A u a).tokens, t.2 ≤ B :=
    fun u a ↦ hD (fun p ↦ decide (A.score u a < A.score u p.1))
  have hgeB : ∀ u a, (disjScoreGe prev A u a).nodeCount ≤ 2 * prev.length * M + 1 ∧
      ∀ t ∈ (disjScoreGe prev A u a).tokens, t.2 ≤ B :=
    fun u a ↦ hD (fun p ↦ decide (A.score u a ≤ A.score u p.1))
  have hBigFlat : ∀ (pred : (List ℚ × LTLFormula ℕ) → (List ℚ × LTLFormula ℕ) → Bool)
      (body : (List ℚ × LTLFormula ℕ) → (List ℚ × LTLFormula ℕ) → LTLFormula ℕ),
      (∀ p ∈ prev, ∀ q ∈ prev,
        (body p q).nodeCount ≤ 25 * (prev.length + 1) * M ∧
        ∀ t ∈ (body p q).tokens, t.2 ≤ B) →
      (LTLFormula.bigOr (prev.flatMap fun p ↦ (prev.filter (pred p)).map (body p))).nodeCount ≤
        52 * (prev.length + 1) ^ 3 * M ∧
      ∀ t ∈ (LTLFormula.bigOr (prev.flatMap fun p ↦ (prev.filter (pred p)).map (body p))).tokens,
        t.2 ≤ B := fun pred body hbody ↦ by
    set fs := prev.flatMap fun p ↦ (prev.filter (pred p)).map (body p)
    have hlen : fs.length ≤ prev.length * prev.length := by
      rw [List.length_flatMap]
      have := List.sum_le_length_nsmul
        (prev.map fun p ↦ ((prev.filter (pred p)).map (body p)).length) prev.length
        (fun x hx ↦ by
          obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
          rw [List.length_map]; exact List.length_filter_le _ _)
      simpa using this
    have hM' : 1 ≤ 25 * (prev.length + 1) * M := by nlinarith
    have hnc := nodeCount_bigOr_le hM' (fs := fs) fun φ hφ ↦ by
      simp only [fs, List.mem_flatMap, List.mem_map, List.mem_filter] at hφ
      obtain ⟨p, hp, q, ⟨hq, _⟩, rfl⟩ := hφ
      exact (hbody p hp q hq).1
    refine ⟨?_, tokens_bigOr_bound fun φ hφ ↦ ?_⟩
    · have hsq : prev.length * prev.length ≤ (prev.length + 1) ^ 2 := by nlinarith
      have h1 : fs.length * (25 * (prev.length + 1) * M) ≤
          (prev.length + 1) ^ 2 * (25 * (prev.length + 1) * M) :=
        Nat.mul_le_mul_right _ (hlen.trans hsq)
      have h2 : 1 ≤ (prev.length + 1) ^ 3 * M := by nlinarith
      nlinarith
    · simp only [fs, List.mem_flatMap, List.mem_map, List.mem_filter] at hφ
      obtain ⟨p, hp, q, ⟨hq, _⟩, rfl⟩ := hφ
      exact (hbody p hp q hq).2
  have hBigSingle : ∀ (pred : (List ℚ × LTLFormula ℕ) → Bool)
      (body : (List ℚ × LTLFormula ℕ) → LTLFormula ℕ),
      (∀ p ∈ prev, (body p).nodeCount ≤ 25 * (prev.length + 1) * M ∧
        ∀ t ∈ (body p).tokens, t.2 ≤ B) →
      (LTLFormula.bigOr ((prev.filter pred).map body)).nodeCount ≤
        52 * (prev.length + 1) ^ 3 * M ∧
      ∀ t ∈ (LTLFormula.bigOr ((prev.filter pred).map body)).tokens, t.2 ≤ B :=
    fun pred body hbody ↦ by
    set fs := (prev.filter pred).map body
    have hlen : fs.length ≤ prev.length := by rw [List.length_map]; exact List.length_filter_le _ _
    have hM' : 1 ≤ 25 * (prev.length + 1) * M := by nlinarith
    have hnc := nodeCount_bigOr_le hM' (fs := fs) fun φ hφ ↦ by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hφ
      exact (hbody p (List.mem_filter.mp hp).1).1
    refine ⟨?_, tokens_bigOr_bound fun φ hφ ↦ ?_⟩
    · have h1 : fs.length * (25 * (prev.length + 1) * M) ≤
          (prev.length + 1) ^ 2 * (25 * (prev.length + 1) * M) :=
        Nat.mul_le_mul_right _ (by nlinarith)
      have h2 : 1 ≤ (prev.length + 1) ^ 3 * M := by nlinarith
      nlinarith
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hφ
      exact (hbody p (List.mem_filter.mp hp).1).2
  have hTokStep : ∀ {φ ψ : LTLFormula ℕ},
      (∀ t ∈ φ.tokens, t.2 ≤ B) → (∀ t ∈ ψ.tokens, t.2 ≤ B) →
      (∀ t ∈ (φ.and ψ).tokens, t.2 ≤ B) ∧ (∀ t ∈ (φ.or ψ).tokens, t.2 ≤ B) ∧
      (∀ t ∈ (φ.since ψ).tokens, t.2 ≤ B) ∧ (∀ t ∈ (φ.untilOp ψ).tokens, t.2 ≤ B) := by
    intro φ ψ hφ hψ
    have hgo : ∀ (k : LTLFormula.Kind) (t : LTLFormula.Kind × ℕ),
        t ∈ (k, 0) :: (φ.tokens ++ ψ.tokens) → t.2 ≤ B := fun k t ht ↦ by
      simp only [List.mem_cons, List.mem_append] at ht
      rcases ht with rfl | h1 | h2
      · exact Nat.zero_le _
      · exact hφ t h1
      · exact hψ t h2
    exact ⟨hgo .and, hgo .or, hgo .since, hgo .untilOp⟩
  have hTokUn : ∀ {φ : LTLFormula ℕ}, (∀ t ∈ φ.tokens, t.2 ≤ B) →
      (∀ t ∈ φ.neg.tokens, t.2 ≤ B) ∧ (∀ t ∈ φ.past.tokens, t.2 ≤ B) ∧
      (∀ t ∈ φ.future.tokens, t.2 ≤ B) := by
    intro φ hφ
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rcases List.mem_cons.mp ht with rfl | h1
      · exact Nat.zero_le _
      · exact hφ t h1
    · simp only [LTLFormula.tokens_past, List.mem_cons] at ht
      rcases ht with rfl | rfl | h1
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact hφ t h1
    · simp only [LTLFormula.tokens_future, List.mem_cons] at ht
      rcases ht with rfl | rfl | h1
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      · exact hφ t h1
  have hTop : ∀ t ∈ (LTLFormula.top : LTLFormula ℕ).tokens, t.2 ≤ B := by simp
  have hPow1 : 1 ≤ (prev.length + 1) ^ 3 * M := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) hM
  have hPowL : prev.length + 1 ≤ (prev.length + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have hOr3 : ∀ {a b c : LTLFormula ℕ},
      (a.nodeCount ≤ 52 * (prev.length + 1) ^ 3 * M ∧ ∀ t ∈ a.tokens, t.2 ≤ B) →
      (b.nodeCount ≤ 52 * (prev.length + 1) ^ 3 * M ∧ ∀ t ∈ b.tokens, t.2 ≤ B) →
      (c.nodeCount ≤ 52 * (prev.length + 1) ^ 3 * M ∧ ∀ t ∈ c.tokens, t.2 ≤ B) →
      (a.or (b.or c)).nodeCount ≤ 200 * (prev.length + 1) ^ 3 * M ∧
      ∀ t ∈ (a.or (b.or c)).tokens, t.2 ≤ B := fun ha hb hc ↦
    ⟨by simp only [LTLFormula.nodeCount_or]; nlinarith [ha.1, hb.1, hc.1, hPow1],
      (hTokStep ha.2 (hTokStep hb.2 hc.2).2.1).2.1⟩
  have hOr2 : ∀ {a b : LTLFormula ℕ},
      (a.nodeCount ≤ 52 * (prev.length + 1) ^ 3 * M ∧ ∀ t ∈ a.tokens, t.2 ≤ B) →
      (b.nodeCount ≤ 52 * (prev.length + 1) ^ 3 * M ∧ ∀ t ∈ b.tokens, t.2 ≤ B) →
      (a.or b).nodeCount ≤ 200 * (prev.length + 1) ^ 3 * M ∧
      ∀ t ∈ (a.or b).tokens, t.2 ≤ B := fun ha hb ↦
    ⟨by simp only [LTLFormula.nodeCount_or]; nlinarith [ha.1, hb.1, hPow1],
      (hTokStep ha.2 hb.2).2.1⟩
  have hEmptyPast :
      (LTLFormula.top.past.neg.and (LTLFormula.bigOr
        ((prev.filter fun p ↦ decide (A.outMap.eval (p.1 ++ List.replicate A.inDim 0) = v)).map
          Prod.snd))).nodeCount ≤ 52 * (prev.length + 1) ^ 3 * M ∧
      ∀ t ∈ (LTLFormula.top.past.neg.and (LTLFormula.bigOr
        ((prev.filter fun p ↦ decide (A.outMap.eval (p.1 ++ List.replicate A.inDim 0) = v)).map
          Prod.snd))).tokens, t.2 ≤ B := by
    have he := hD (fun p ↦ decide (A.outMap.eval (p.1 ++ List.replicate A.inDim 0) = v))
    refine ⟨by simp only [LTLFormula.nodeCount_and, LTLFormula.nodeCount_neg,
                 LTLFormula.nodeCount_past, LTLFormula.nodeCount_top]
               nlinarith [he.1, hPow1, hPowL],
      (hTokStep (hTokUn (hTokUn hTop).2.1).1 he.2).1⟩
  have hEmptyFut :
      (LTLFormula.top.future.neg.and (LTLFormula.bigOr
        ((prev.filter fun p ↦ decide (A.outMap.eval (p.1 ++ List.replicate A.inDim 0) = v)).map
          Prod.snd))).nodeCount ≤ 52 * (prev.length + 1) ^ 3 * M ∧
      ∀ t ∈ (LTLFormula.top.future.neg.and (LTLFormula.bigOr
        ((prev.filter fun p ↦ decide (A.outMap.eval (p.1 ++ List.replicate A.inDim 0) = v)).map
          Prod.snd))).tokens, t.2 ≤ B := by
    have he := hD (fun p ↦ decide (A.outMap.eval (p.1 ++ List.replicate A.inDim 0) = v))
    refine ⟨by simp only [LTLFormula.nodeCount_and, LTLFormula.nodeCount_neg,
                 LTLFormula.nodeCount_future, LTLFormula.nodeCount_top]
               nlinarith [he.1, hPow1, hPowL],
      (hTokStep (hTokUn (hTokUn hTop).2.2).1 he.2).1⟩
  cases hm : A.mask <;> cases ht : A.tieBreak
  · -- `none, leftmost`
    rw [uhatAttnFormula_none_leftmost prev A v hm ht]
    refine hOr3
      (hBigSingle _ _ fun p hp ↦ ⟨by
        have h1 := (hgeB p.1 p.1).1; have h2 := (hgtB p.1 p.1).1; have h3 := hprevN p hp
        simp; nlinarith,
        (hTokStep (hprevT p hp)
          ((hTokStep (hTokUn (hTokUn (hgeB p.1 p.1).2).2.1).1
            (hTokUn (hTokUn (hgtB p.1 p.1).2).2.2).1).1)).1⟩)
      (hBigFlat _ _ fun p hp q hq ↦ ⟨by
        have h1 := (hgtB p.1 q.1).1; have h2 := (hgeB p.1 q.1).1
        have h3 := hprevN p hp; have h4 := hprevN q hq
        simp; nlinarith,
        (hTokStep (hprevT p hp)
          (hTokStep (hTokUn (hTokUn (hgtB p.1 q.1).2).2.2).1
            (hTokStep (hTokUn (hTokStep (hprevT q hq)
              (hTokUn (hTokUn (hgeB p.1 q.1).2).2.1).1).1).2.1
              (hTokUn (hTokUn (hgtB p.1 q.1).2).2.1).1).1).1).1⟩)
      (hBigFlat _ _ fun p hp q hq ↦ ⟨by
        have h1 := (hgeB p.1 q.1).1; have h2 := (hltB p.1 q.1).1; have h3 := (hgtB p.1 q.1).1
        have h4 := hprevN p hp; have h5 := hprevN q hq
        simp; nlinarith,
        (hTokStep (hprevT p hp)
          (hTokStep (hTokUn (hTokUn (hgeB p.1 q.1).2).2.1).1
            (hTokStep (hltB p.1 q.1).2
              (hTokStep (hprevT q hq) (hTokUn (hTokUn (hgtB p.1 q.1).2).2.2).1).1).2.2.2).1).1⟩)
  · -- `none, rightmost`
    rw [uhatAttnFormula_none_rightmost prev A v hm ht]
    refine hOr3
      (hBigSingle _ _ fun p hp ↦ ⟨by
        have h1 := (hgtB p.1 p.1).1; have h2 := (hgeB p.1 p.1).1; have h3 := hprevN p hp
        simp; nlinarith,
        (hTokStep (hprevT p hp)
          ((hTokStep (hTokUn (hTokUn (hgtB p.1 p.1).2).2.1).1
            (hTokUn (hTokUn (hgeB p.1 p.1).2).2.2).1).1)).1⟩)
      (hBigFlat _ _ fun p hp q hq ↦ ⟨by
        have h1 := (hgeB p.1 q.1).1; have h2 := (hltB p.1 q.1).1; have h3 := (hgtB p.1 q.1).1
        have h4 := hprevN p hp; have h5 := hprevN q hq
        simp; nlinarith,
        (hTokStep (hprevT p hp)
          (hTokStep (hTokUn (hTokUn (hgeB p.1 q.1).2).2.2).1
            (hTokStep (hltB p.1 q.1).2
              (hTokStep (hprevT q hq) (hTokUn (hTokUn (hgtB p.1 q.1).2).2.1).1).1).2.2.1).1).1⟩)
      (hBigFlat _ _ fun p hp q hq ↦ ⟨by
        have h1 := (hgtB p.1 q.1).1; have h2 := (hgeB p.1 q.1).1
        have h3 := hprevN p hp; have h4 := hprevN q hq
        simp; nlinarith,
        (hTokStep (hprevT p hp)
          (hTokStep (hTokUn (hTokUn (hgtB p.1 q.1).2).2.1).1
            (hTokStep (hTokUn (hTokStep (hprevT q hq)
              (hTokUn (hTokUn (hgeB p.1 q.1).2).2.2).1).1).2.2
              (hTokUn (hTokUn (hgtB p.1 q.1).2).2.2).1).1).1).1⟩)
  · -- `strictFuture, leftmost`
    rw [uhatAttnFormula_strictFuture_leftmost prev A v hm ht]
    refine hOr2 hEmptyPast
      (hBigFlat _ _ fun p hp q hq ↦ ⟨by
        have h1 := (hgeB p.1 q.1).1; have h2 := (hgtB p.1 q.1).1
        have h3 := hprevN p hp; have h4 := hprevN q hq
        simp; nlinarith,
        (hTokStep (hprevT p hp)
          (hTokStep (hTokUn (hTokStep (hprevT q hq)
            (hTokUn (hTokUn (hgeB p.1 q.1).2).2.1).1).1).2.1
            (hTokUn (hTokUn (hgtB p.1 q.1).2).2.1).1).1).1⟩)
  · -- `strictFuture, rightmost`
    rw [uhatAttnFormula_strictFuture_rightmost prev A v hm ht]
    refine hOr2 hEmptyPast
      (hBigFlat _ _ fun p hp q hq ↦ ⟨by
        have h1 := (hltB p.1 q.1).1; have h2 := (hgtB p.1 q.1).1
        have h3 := hprevN p hp; have h4 := hprevN q hq
        simp; nlinarith,
        (hTokStep (hprevT p hp)
          (hTokStep (hltB p.1 q.1).2
            (hTokStep (hprevT q hq) (hTokUn (hTokUn (hgtB p.1 q.1).2).2.1).1).1).2.2.1).1⟩)
  · -- `strictPast, leftmost`
    rw [uhatAttnFormula_strictPast_leftmost prev A v hm ht]
    refine hOr2 hEmptyFut
      (hBigFlat _ _ fun p hp q hq ↦ ⟨by
        have h1 := (hltB p.1 q.1).1; have h2 := (hgtB p.1 q.1).1
        have h3 := hprevN p hp; have h4 := hprevN q hq
        simp; nlinarith,
        (hTokStep (hprevT p hp)
          (hTokStep (hltB p.1 q.1).2
            (hTokStep (hprevT q hq) (hTokUn (hTokUn (hgtB p.1 q.1).2).2.2).1).1).2.2.2).1⟩)
  · -- `strictPast, rightmost`
    rw [uhatAttnFormula_strictPast_rightmost prev A v hm ht]
    refine hOr2 hEmptyFut
      (hBigFlat _ _ fun p hp q hq ↦ ⟨by
        have h1 := (hgeB p.1 q.1).1; have h2 := (hgtB p.1 q.1).1
        have h3 := hprevN p hp; have h4 := hprevN q hq
        simp; nlinarith,
        (hTokStep (hprevT p hp)
          (hTokStep (hTokUn (hTokStep (hprevT q hq)
            (hTokUn (hTokUn (hgeB p.1 q.1).2).2.2).1).1).2.2
            (hTokUn (hTokUn (hgtB p.1 q.1).2).2.2).1).1).1⟩)

private theorem uhatTable_enc_length_and_cap (T : UHAT) (ℓ : ℕ) (hℓ : ℓ ≤ T.layers.length) :
    let F := uhatValueGrid T
    let N := 2 ^ uhatLTLPadExp T
    let tbl := (T.layers.take ℓ).foldl (uhatLayerStep F) (uhatInitTable T F)
    let K := 2 ^ (18 * (uhatSize T + 1) ^ 3)
    (T.layers.take ℓ).foldl (uhatLayerStepCap F N) (uhatInitTableCap T F N) = tbl ∧
    tbl.length ≤ 2 ^ (2 * (uhatSize T + 1) ^ 3) ∧
    (∀ p ∈ tbl, (encList encRat p.1).length ≤ 25 * (uhatSize T + 1) ^ 3 ∧
      p.2.nodeCount ≤ K ^ (ℓ + 1) ∧ ∀ t ∈ p.2.tokens, t.2 ≤ uhatSize T) := by
  obtain ⟨S, hS⟩ : ∃ S, S = uhatSize T := ⟨_, rfl⟩
  have hSpos : 1 ≤ S := hS ▸ uhatSize_pos T
  have hS3 : S + 1 ≤ (S + 1) ^ 3 := Nat.le_self_pow (by norm_num) (S + 1)
  have hS4 : (S + 1) ^ 3 ≤ (S + 1) ^ 4 := Nat.pow_le_pow_right (Nat.succ_pos S) (by norm_num)
  have hS3ge8 : 8 ≤ (S + 1) ^ 3 := by
    have : 2 ≤ S + 1 := by omega
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (S + 1) ^ 3 := Nat.pow_le_pow_left this 3
  have hDims := uhat_dims_le_uhatSize T
  rw [← hS] at hDims
  set F := uhatValueGrid T
  set N := 2 ^ uhatLTLPadExp T
  set K := 2 ^ (18 * (S + 1) ^ 3)
  have hNval : N = 2 ^ (32 * (S + 1) ^ 4) := by simp [N, hS]
  have hNvec : 2 ^ (3 * (uhatSize T + 1) ^ 3) ≤ N := by
    rw [hNval, ← hS]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith [sq_nonneg S])
  have hVle : ∀ d ≤ S, (vecGrid F d).length ≤ 2 ^ (2 * (S + 1) ^ 3) := fun d hd ↦ by
    rw [length_vecGrid]
    have hF := length_uhatValueGrid_le T
    rw [← hS] at hF
    have hFpos : 1 ≤ F.length := by rw [length_uhatValueGrid]; omega
    calc F.length ^ d ≤ F.length ^ S := Nat.pow_le_pow_right hFpos hd
      _ ≤ (2 ^ (2 * S ^ 2 + 3 * S + 2)) ^ S := Nat.pow_le_pow_left hF S
      _ = 2 ^ ((2 * S ^ 2 + 3 * S + 2) * S) := (Nat.pow_mul 2 _ S).symm
      _ ≤ 2 ^ (2 * (S + 1) ^ 3) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hTableEncLe : ∀ (tbl : List (List ℚ × LTLFormula ℕ)) (j : ℕ), j ≤ S →
      tbl.length ≤ 2 ^ (2 * (S + 1) ^ 3) →
      (∀ p ∈ tbl, (encList encRat p.1).length ≤ 25 * (S + 1) ^ 3 ∧
        p.2.nodeCount ≤ K ^ (j + 1) ∧ ∀ t ∈ p.2.tokens, t.2 ≤ S) →
      (encList (encPair (encList encRat) encLTLFormula) tbl).length ≤ N := by
    intro tbl j hj hlen hp
    have hKp : K ^ (j + 1) ≤ 2 ^ (18 * (S + 1) ^ 4) := by
      have : K ^ (j + 1) = 2 ^ (18 * (S + 1) ^ 3 * (j + 1)) := by
        simp only [K, ← Nat.pow_mul]
      rw [this]
      exact Nat.pow_le_pow_right (by norm_num)
        (by nlinarith [Nat.mul_le_mul_left (18 * (S + 1) ^ 3) (Nat.succ_le_succ hj)])
    have hEntry : ∀ p ∈ tbl,
        (encPair (encList encRat) encLTLFormula p).length ≤ 2 ^ (22 * (S + 1) ^ 4) := by
      intro p hpm
      obtain ⟨hv, hnc, htok⟩ := hp p hpm
      have hφ := length_encLTLFormula_of_tokens_le htok
      have h1 : p.2.nodeCount ≤ 2 ^ (18 * (S + 1) ^ 4) := hnc.trans hKp
      have h2 : 2 * S + 33 ≤ 2 ^ (S + 6) := by
        have h35 : 35 ≤ 2 ^ 6 := by norm_num
        have h2s : S + 1 ≤ 2 ^ S := by
          have := Nat.lt_two_pow_self (n := S); omega
        calc 2 * S + 33 ≤ 35 * (S + 1) := by omega
          _ ≤ 2 ^ 6 * 2 ^ S := Nat.mul_le_mul h35 h2s
          _ = 2 ^ (S + 6) := by rw [← Nat.pow_add]; ring_nf
      have hφle : (encLTLFormula p.2).length ≤ 2 ^ (18 * (S + 1) ^ 4 + S + 6) := by
        calc (encLTLFormula p.2).length ≤ p.2.nodeCount * (2 * S + 33) := hφ
          _ ≤ 2 ^ (18 * (S + 1) ^ 4) * 2 ^ (S + 6) := Nat.mul_le_mul h1 h2
          _ = 2 ^ (18 * (S + 1) ^ 4 + S + 6) := by rw [← Nat.pow_add]; ring_nf
      have hvle : 2 * (25 * (S + 1) ^ 3) + 1 ≤ 2 ^ (18 * (S + 1) ^ 4 + S + 6) := by
        have h51 : 2 * (25 * (S + 1) ^ 3) + 1 ≤ 51 * (S + 1) ^ 3 := by
          have : 1 ≤ (S + 1) ^ 3 := Nat.one_le_pow _ _ (Nat.succ_pos S); omega
        have h6 : 51 ≤ 2 ^ 6 := by norm_num
        have hp3 : (S + 1) ^ 3 ≤ 2 ^ ((S + 1) ^ 3) := nat_le_two_pow _
        calc 2 * (25 * (S + 1) ^ 3) + 1 ≤ 51 * (S + 1) ^ 3 := h51
          _ ≤ 2 ^ 6 * 2 ^ ((S + 1) ^ 3) := Nat.mul_le_mul h6 hp3
          _ = 2 ^ ((S + 1) ^ 3 + 6) := by rw [← Nat.pow_add]; ring_nf
          _ ≤ 2 ^ (18 * (S + 1) ^ 4 + S + 6) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
      simp only [length_encPair]
      calc 2 * (encList encRat p.1).length + 1 + (encLTLFormula p.2).length
          ≤ 2 * (25 * (S + 1) ^ 3) + 1 + (encLTLFormula p.2).length := by omega
        _ ≤ 2 ^ (18 * (S + 1) ^ 4 + S + 6) + 2 ^ (18 * (S + 1) ^ 4 + S + 6) :=
            Nat.add_le_add hvle hφle
        _ = 2 ^ (18 * (S + 1) ^ 4 + S + 7) := by rw [Nat.pow_succ]; ring
        _ ≤ 2 ^ (22 * (S + 1) ^ 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hL := length_encList_le (encPair (encList encRat) encLTLFormula) tbl hEntry
    have hbound : 2 ^ (2 * (S + 1) ^ 3) * (2 * 2 ^ (22 * (S + 1) ^ 4) + 1) ≤ N := by
      rw [hNval]
      have h3 : 2 * 2 ^ (22 * (S + 1) ^ 4) + 1 ≤ 2 ^ (22 * (S + 1) ^ 4 + 2) := by
        have : 1 ≤ 2 ^ (22 * (S + 1) ^ 4) := Nat.one_le_two_pow
        rw [Nat.pow_add]; omega
      calc 2 ^ (2 * (S + 1) ^ 3) * (2 * 2 ^ (22 * (S + 1) ^ 4) + 1)
          ≤ 2 ^ (2 * (S + 1) ^ 3) * 2 ^ (22 * (S + 1) ^ 4 + 2) := Nat.mul_le_mul_left _ h3
        _ = 2 ^ (2 * (S + 1) ^ 3 + (22 * (S + 1) ^ 4 + 2)) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ (32 * (S + 1) ^ 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact hL.trans ((Nat.mul_le_mul_right _ hlen).trans hbound)
  dsimp only
  rw [← hS]
  induction ℓ with
  | zero =>
    simp only [List.take_zero, List.foldl_nil]
    have hlen : (uhatInitTable T F).length ≤ 2 ^ (2 * (S + 1) ^ 3) := by
      rw [length_uhatInitTable]; exact hVle T.embDim hDims.2.1
    have hp : ∀ p ∈ uhatInitTable T F,
        (encList encRat p.1).length ≤ 25 * (S + 1) ^ 3 ∧
        p.2.nodeCount ≤ K ^ 1 ∧ ∀ t ∈ p.2.tokens, t.2 ≤ S := by
      intro p hp
      obtain ⟨v, hv, rfl⟩ := (mem_uhatInitTable_iff T F p).mp hp
      refine ⟨hS ▸ length_encVec_of_mem_vecGrid T (hS ▸ hDims.2.1) hv, ?_, ?_⟩
      · have hnc := nodeCount_bigOr_le (M := 1) le_rfl (fs := ((List.range T.alphSize).filter
            fun a ↦ decide (T.emb.getD a (List.replicate T.embDim 0) = v)).map LTLFormula.atom)
            fun φ hφ ↦ by obtain ⟨a, _, rfl⟩ := List.mem_map.mp hφ; simp
        have hfl : (((List.range T.alphSize).filter fun a ↦
            decide (T.emb.getD a (List.replicate T.embDim 0) = v)).map LTLFormula.atom).length ≤
            S := by
          rw [List.length_map]
          exact (List.length_filter_le _ _).trans (by simp [hDims.1])
        have h2S : 2 * S + 1 ≤ K ^ 1 := by
          simp only [pow_one, K]
          exact (show 2 * S + 1 ≤ 18 * (S + 1) ^ 3 by omega).trans (nat_le_two_pow _)
        dsimp only
        omega
      · exact tokens_bigOr_bound fun φ hφ t ht ↦ by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hφ
          have ha' := List.mem_range.mp (List.mem_filter.mp ha).1
          simp only [LTLFormula.tokens_atom, List.mem_singleton] at ht
          rw [ht]; exact Nat.le_of_lt (ha'.trans_le hDims.1)
    have hcap : uhatInitTableCap T F N = uhatInitTable T F :=
      uhatInitTableCap_eq_uhatInitTable
        (vecGridCap_eq_vecGrid T (hS ▸ hDims.2.1) hNvec)
        (hTableEncLe _ 0 (Nat.zero_le S) hlen hp)
    exact ⟨hcap, hlen, hp⟩
  | succ ℓ ih =>
    have hlt : ℓ < T.layers.length := by omega
    obtain ⟨hcapPrev, hlenPrev, hpPrev⟩ := ih (by omega)
    rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil, hcapPrev]
    set prev := (T.layers.take ℓ).foldl (uhatLayerStep F) (uhatInitTable T F)
    set L := T.layers[ℓ]'hlt
    have hLdim : L.outDim ≤ S := hDims.2.2.2 L (List.getElem_mem hlt)
    have hKpos : 1 ≤ K ^ (ℓ + 1) := Nat.one_le_pow _ _ Nat.one_le_two_pow
    have h200 : 200 * (prev.length + 1) ^ 3 ≤ K := by
      have hpl : prev.length + 1 ≤ 2 ^ (3 * (S + 1) ^ 3) := by
        have h1 : 1 ≤ 2 ^ (2 * (S + 1) ^ 3) := Nat.one_le_two_pow
        have h2 : 2 * 2 ^ (2 * (S + 1) ^ 3) = 2 ^ (2 * (S + 1) ^ 3 + 1) := by
          rw [Nat.pow_succ]; ring
        have h3 : 2 * (S + 1) ^ 3 + 1 ≤ 3 * (S + 1) ^ 3 := by omega
        exact (Nat.succ_le_succ hlenPrev).trans ((by omega :
          2 ^ (2 * (S + 1) ^ 3) + 1 ≤ 2 * 2 ^ (2 * (S + 1) ^ 3)).trans
          (h2 ▸ Nat.pow_le_pow_right (by norm_num) h3))
      have h200le : 200 ≤ 2 ^ 8 := by norm_num
      calc 200 * (prev.length + 1) ^ 3
          ≤ 2 ^ 8 * (2 ^ (3 * (S + 1) ^ 3)) ^ 3 :=
            Nat.mul_le_mul h200le (Nat.pow_le_pow_left hpl 3)
        _ = 2 ^ (8 + 3 * (S + 1) ^ 3 * 3) := by rw [← Nat.pow_mul, ← Nat.pow_add]
        _ ≤ 2 ^ (18 * (S + 1) ^ 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hNextLen : (uhatLayerStep F prev L).length ≤ 2 ^ (2 * (S + 1) ^ 3) := by
      cases hL : L with
      | relu d k =>
        rw [hL] at hLdim; simp only [uhatLayerStep_relu, List.length_map]
        exact hVle d hLdim
      | attn A =>
        rw [hL] at hLdim; simp only [uhatLayerStep_attn, List.length_map]
        exact hVle A.outDim hLdim
    have hNextP : ∀ p ∈ uhatLayerStep F prev L,
        (encList encRat p.1).length ≤ 25 * (S + 1) ^ 3 ∧
        p.2.nodeCount ≤ K ^ (ℓ + 2) ∧ ∀ t ∈ p.2.tokens, t.2 ≤ S := by
      cases hL : L with
      | relu d k =>
        rw [hL] at hLdim
        intro p hp
        simp only [uhatLayerStep_relu, List.mem_map] at hp
        obtain ⟨v, hv, rfl⟩ := hp
        refine ⟨hS ▸ length_encVec_of_mem_vecGrid T (hS ▸ hLdim) hv, ?_, ?_⟩
        · have hnc := nodeCount_bigOr_le hKpos
            (fs := (prev.filter fun q ↦ decide (applyReLUAt k q.1 = v)).map Prod.snd)
            fun φ hφ ↦ by
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hφ
              exact (hpPrev q (List.mem_filter.mp hq).1).2.1
          have hfl : ((prev.filter fun q ↦ decide (applyReLUAt k q.1 = v)).map Prod.snd).length ≤
              prev.length := by rw [List.length_map]; exact List.length_filter_le _ _
          have hstep : 2 * prev.length * K ^ (ℓ + 1) + 1 ≤
              200 * (prev.length + 1) ^ 3 * K ^ (ℓ + 1) := by
            have hP3 : prev.length + 1 ≤ (prev.length + 1) ^ 3 :=
              Nat.le_self_pow (by norm_num) _
            have h1 : 1 ≤ (prev.length + 1) ^ 3 * K ^ (ℓ + 1) := Nat.mul_pos (by omega) hKpos
            nlinarith
          calc _ ≤ 2 * prev.length * K ^ (ℓ + 1) + 1 := by nlinarith
            _ ≤ 200 * (prev.length + 1) ^ 3 * K ^ (ℓ + 1) := hstep
            _ ≤ K * K ^ (ℓ + 1) := Nat.mul_le_mul_right _ h200
            _ = K ^ (ℓ + 2) := by ring
        · exact tokens_bigOr_bound fun φ hφ ↦ by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hφ
            exact (hpPrev q (List.mem_filter.mp hq).1).2.2
      | attn A =>
        rw [hL] at hLdim
        intro p hp
        simp only [uhatLayerStep_attn, List.mem_map] at hp
        obtain ⟨v, hv, rfl⟩ := hp
        have hab := uhatAttnFormula_bounds hKpos
          (fun q hq ↦ (hpPrev q hq).2.1) (fun q hq ↦ (hpPrev q hq).2.2) A v
        refine ⟨hS ▸ length_encVec_of_mem_vecGrid T (hS ▸ hLdim) hv, ?_, hab.2⟩
        calc (uhatAttnFormula prev A v).nodeCount
            ≤ 200 * (prev.length + 1) ^ 3 * K ^ (ℓ + 1) := hab.1
          _ ≤ K * K ^ (ℓ + 1) := Nat.mul_le_mul_right _ h200
          _ = K ^ (ℓ + 2) := by ring
    have hNextCap : uhatLayerStepCap F N prev L = uhatLayerStep F prev L :=
      uhatLayerStepCap_eq_uhatLayerStep
        (vecGridCap_eq_vecGrid T (hS ▸ hLdim) hNvec)
        (hTableEncLe _ (ℓ + 1) (hℓ.trans hDims.2.2.1) hNextLen hNextP)
    exact ⟨hNextCap, hNextLen, hNextP⟩

/-- At the exponential budget `2 ^ uhatLTLPadExp T`, the padded translation agrees identically with
`uhatToLTL T`. -/
theorem uhatToLTLPad_eq_uhatToLTL (T : UHAT) :
    uhatToLTLPad (T, 2 ^ uhatLTLPadExp T) = uhatToLTL T := by
  cases hwf : T.isWellFormed with
  | true =>
    rw [uhatToLTLPad_of_isWellFormed hwf, uhatToLTL_of_isWellFormed hwf]
    have hSpos : 1 ≤ uhatSize T := uhatSize_pos T
    have hgrid : uhatValueGridCap T (2 ^ uhatLTLPadExp T) = uhatValueGrid T :=
      uhatValueGridCap_eq T (Nat.pow_le_pow_right (by norm_num) (by
        nlinarith [sq_nonneg (uhatSize T)]))
    dsimp only
    rw [hgrid]
    have htbl := (uhatTable_enc_length_and_cap T T.layers.length le_rfl).1
    rw [List.take_length] at htbl
    rw [htbl]
  | false =>
    rw [uhatToLTLPad_of_isWellFormed_false hwf, uhatToLTL_of_isWellFormed_false hwf]

/-! ### Proposition 12 (`prop:UHAT-LTL`) -/

/-- `uhatToLTL` is computable in exponential time and space `O(2 ^ ((uhatSize T + 1) ^ k))`. -/
theorem exists_computableInO_uhatToLTL :
    ∃ k : ℕ, ComputableInO uhatToLTL encUHAT encLTL
      (fun T ↦ 2 ^ (uhatSize T + 1) ^ k) (fun T ↦ 2 ^ (uhatSize T + 1) ^ k) := by
  obtain ⟨C, D, hpad⟩ :=
    ComputableInPolyTime.exists_computableInO_pad polyTime_uhatToLTLPad polyTime_uhatLTLPadExp
  have heq : ComputableInO uhatToLTL encUHAT encLTL
      (fun T ↦ C * 2 ^ (D * uhatLTLPadExp T) * (uhatSize T + 1) ^ D)
      (fun T ↦ C * 2 ^ (D * uhatLTLPadExp T) * (uhatSize T + 1) ^ D) :=
    hpad.of_enc_eq fun T ↦ congrArg encLTL (uhatToLTLPad_eq_uhatToLTL T).symm
  refine ⟨C + 32 * D + D + 6, heq.mono_le (fun T ↦ ?_) (fun T ↦ ?_)⟩ <;> {
    obtain ⟨S, hS⟩ : ∃ S, S = uhatSize T := ⟨_, rfl⟩
    have hSpos : 1 ≤ S := hS ▸ uhatSize_pos T
    change C * 2 ^ (D * (32 * (uhatSize T + 1) ^ 4)) * (uhatSize T + 1) ^ D ≤ _
    rw [← hS]
    have hC : C ≤ 2 ^ C := nat_le_two_pow C
    have hPowD : (S + 1) ^ D ≤ 2 ^ (D * (S + 1)) := by
      calc (S + 1) ^ D ≤ (2 ^ (S + 1)) ^ D := Nat.pow_le_pow_left (nat_le_two_pow _) D
        _ = 2 ^ ((S + 1) * D) := (Nat.pow_mul 2 _ D).symm
        _ = 2 ^ (D * (S + 1)) := by rw [mul_comm]
    have hExp : C + D * (32 * (S + 1) ^ 4) + D * (S + 1) ≤
        (S + 1) ^ (C + 32 * D + D + 6) := by
      have h2le : 2 ≤ S + 1 := by omega
      have hbase : C + 32 * D + D + 1 ≤ (S + 1) ^ (C + 32 * D + D + 2) := by
        calc C + 32 * D + D + 1
            ≤ 2 ^ (C + 32 * D + D + 2) :=
              (Nat.le_succ _).trans (nat_le_two_pow _)
          _ ≤ (S + 1) ^ (C + 32 * D + D + 2) := Nat.pow_le_pow_left h2le _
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
      _ = 2 ^ (C + D * (32 * (S + 1) ^ 4) + D * (S + 1)) := by
          simp only [← Nat.pow_add]
      _ ≤ 2 ^ (S + 1) ^ (C + 32 * D + D + 6) := Nat.pow_le_pow_right (by norm_num) hExp
  }

/-- **Proposition 12 (`prop:UHAT-LTL`)**: given a UHAT `T`, one can construct in exponential time
an LTL recognizer `uhatToLTL T` recognizing the exact same language as `T`. -/
theorem uhat_to_ltl_expTime :
    ∃ (f : UHAT → LTLRecognizer) (k : ℕ),
      ComputableInO f encUHAT encLTL
        (fun T ↦ 2 ^ (uhatSize T + 1) ^ k) (fun T ↦ 2 ^ (uhatSize T + 1) ^ k) ∧
      (∀ T : UHAT, ∃ hα : T.alphSize = (f T).alphSize,
        T.WellFormed →
          ∀ w : List (Fin T.alphSize), w ∈ T.language ↔ w.map (Fin.cast hα) ∈ (f T).language) := by
  obtain ⟨k, hk⟩ := exists_computableInO_uhatToLTL
  exact ⟨uhatToLTL, k, hk, fun T ↦ ⟨(uhatToLTL_alphSize T).symm, fun hT ↦ language_uhatToLTL T hT⟩⟩

end Papers.arxiv_2510_19315
