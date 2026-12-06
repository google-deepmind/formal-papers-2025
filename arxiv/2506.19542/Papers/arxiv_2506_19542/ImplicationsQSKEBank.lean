module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomoyuki Morimae, Yuki Shirakawa, Takashi
   Yamakawa, "From Worst-Case Hardness of $\mathsf{NP}$ to Quantum Cryptography via Quantum
   Indistinguishability Obfuscation", arXiv:2506.19542, https://arxiv.org/abs/2506.19542, DOI:
   https://doi.org/10.4230/LIPIcs.ICALP.2026.143. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_19542.ImplicationsQSKEHelpers

/-!
# Disjoint Ancilla-Bank Swapping Helpers for `QSKE` Encryption

This module provides density-matrix tracing lemmas used by `ImplicationsQSKE.lean` when
parallel-packing obfuscated quantum states into disjoint output slots using fresh disjoint
ancilla banks for each call to `O.program`.

## Main results

* `pmf_map_congr_support`: congruence of `PMF.map` on support.
* `traceSuffix_traceSuffix`: composition of nested `QuantumState.traceSuffix` calls.
* `disjoint_bank_swap_spec`: exact marginal and zero-wire preservation after executing a quantum
  subroutine on a disjoint fresh ancilla bank `[off, off + wS)` and swapping its prefix
  `[off, off + w)` into empty slot wires `[q, q + w)`.
-/

public section

namespace Papers.arxiv_2506_19542

open Cslib.Quantum

/-- Congruence of `PMF.map` for functions agreeing on the support of `p`. -/
theorem pmf_map_congr_support {α β : Type*} (p : PMF α) (f g : α → β)
    (h : ∀ a ∈ p.support, f a = g a) : p.map f = p.map g := by
  ext b
  rw [PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · simp [(PMF.apply_eq_zero_iff p a).mpr ha]

/-- Composing two nested `QuantumState.traceSuffix` operations equals a single trace. -/
theorem traceSuffix_traceSuffix {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (ρ : QuantumState c) :
    (ρ.traceSuffix hbc).traceSuffix hab = ρ.traceSuffix (le_trans hab hbc) := by
  ext u v
  simp only [QuantumState.traceSuffix_density, partialTraceRight_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply]
  let e : (Fin (b - a) → Bool) × (Fin (c - b) → Bool) ≃ (Fin (c - a) → Bool) :=
    { toFun := fun p i =>
        if h : i.val < b - a then p.1 ⟨i.val, h⟩ else p.2 ⟨i.val - (b - a), by omega⟩
      invFun := fun z =>
        (fun i => z ⟨i.val, by omega⟩, fun j => z ⟨(b - a) + j.val, by omega⟩)
      left_inv := fun ⟨p1, p2⟩ => by
        refine Prod.ext (funext fun i => by simp [i.isLt]) (funext fun j => ?_)
        have hn : ¬ ((b - a) + j.val < b - a) := by omega
        simp only [hn, ↓reduceDIte]; exact congrArg p2 (Fin.ext (by dsimp; omega))
      right_inv := fun z => by
        funext i
        by_cases h : i.val < b - a
        · simp [h]
        · simp only [h, ↓reduceDIte]; exact congrArg z (Fin.ext (by dsimp; omega)) }
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1 <;> (
    funext i
    simp only [QuantumState.splitPrefix_symm_apply,
      Equiv.coe_fn_mk, e]
    by_cases h1 : i.val < a
    · have h2 : i.val < b := by omega
      simp [h1, h2]
    · by_cases h2 : i.val < b
      · have h3 : i.val - a < b - a := by omega
        simp only [h1, h2, h3, ↓reduceDIte]
      · have h3 : ¬ (i.val - a < b - a) := by omega
        simp only [h1, h2, h3, ↓reduceDIte]
        exact congrArg p.2 (Fin.ext (by dsimp; omega)))

/-- Swapping empty slot wires `[q, q + w)` with `[off, off + w)` inside
`productDevice (off := off) hM s_dev (ρ.embedPrefix _)` (where `ρ : QuantumState off` has zero
wires on `[q, outW)` and `ρ.traceSuffix = τ.embedPrefix`) keeps all wires `≥ off + W_obf` in `|0⟩`,
preserves zero wires on `[q + w, outW)`, and updates the `[0, outW)` marginal to
`(τ.tensor σ).embedPrefix`. -/
theorem disjoint_bank_swap_spec {q w outW off wS W_obf M : ℕ}
    (hqw : q + w ≤ outW) (hout : outW ≤ off) (hw : w ≤ wS) (hwS : wS ≤ W_obf)
    (hM : off + W_obf ≤ M) (ρ : QuantumState off) (τ : QuantumState q)
    (htrace : ρ.traceSuffix hout = τ.embedPrefix (by omega : q ≤ outW))
    (hzero : ∀ u v, (∃ j : Fin off, q ≤ j.val ∧ j.val < outW ∧ (u j = true ∨ v j = true)) →
      ρ.density u v = 0)
    (s_dev : DeviceState wS Unit Unit) :
    let e := blockSwapEquiv (m := M) q off w (by omega) (by omega) (Or.inl (by omega))
    let s' := permDevice e
      (productDevice (off := off) (by omega : off + wS ≤ M) s_dev
        (ρ.embedPrefix (by omega : off ≤ M - wS)))
    let ρ' : QuantumState (off + W_obf) := (deviceToQuantumState s').traceSuffix hM
    s' = ρ'.toDevice hM ∧
    ρ'.traceSuffix (by omega : outW ≤ off + W_obf) =
      (τ.tensor ((deviceToQuantumState s_dev).traceSuffix hw)).embedPrefix hqw ∧
    (∀ u v, (∃ j : Fin (off + W_obf), q + w ≤ j.val ∧ j.val < outW ∧ (u j = true ∨ v j = true)) →
      ρ'.density u v = 0) := by
  intro e s' ρ'
  have hM_wS : off + wS ≤ M := by omega
  have hs'_zero_tail : ∀ (a b : (Fin M → Bool) × Unit),
      (∃ j : Fin M, off + W_obf ≤ j.val ∧ (a.1 j = true ∨ b.1 j = true)) →
      s'.density a b = 0 := by
    intro a b ⟨j, hj, hjab⟩
    dsimp only [s']
    rw [permDevice_density, productDevice_density, QuantumState.embedPrefix_density]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, QuantumState.zero_density, pureState_apply, ket_apply]
    have hsplit (x : Fin M → Bool) (hx : x j = true) :
        (QuantumState.splitPrefix (by omega : off ≤ M - wS)
          (splitBlock hM_wS (x ∘ e)).2).2 ≠ (fun _ => false) := by
      intro h0
      have := congrFun h0 ⟨j.val - wS - off, by omega⟩
      have h1 : ¬ (off + (j.val - wS - off) < off) := by omega
      have h2 : ¬ (q ≤ off + (j.val - wS - off) + wS ∧ off + (j.val - wS - off) + wS < q + w) :=
        by omega
      have h3 : ¬ (off ≤ off + (j.val - wS - off) + wS ∧
        off + (j.val - wS - off) + wS < off + w) := by omega
      simp only [QuantumState.splitPrefix_apply, splitBlock_apply, Function.comp_apply,
        e,
        blockSwapEquiv_apply, h1, ↓reduceIte, h2, h3, ↓reduceDIte] at this
      have hidx : (⟨off + (j.val - wS - off) + wS, by omega⟩ : Fin M) = j :=
        Fin.ext (by dsimp; omega)
      rw [hidx, hx] at this; exact Bool.noConfusion this
    rcases hjab with hja | hjb
    · simp [hsplit a.1 hja]
    · simp [hsplit b.1 hjb]
  have hs'_eq : s' = ρ'.toDevice hM := by
    apply DeviceState.ext
    · ext p r
      rw [QuantumState.toDevice_density, QuantumState.embedPrefix_density]
      simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply, QuantumState.zero_density, pureState_apply, ket_apply,
        ρ', QuantumState.traceSuffix_density, partialTraceRight_apply, deviceToQuantumState_density]
      by_cases hp : (QuantumState.splitPrefix hM p.1).2 = (fun _ => false)
      · by_cases hr : (QuantumState.splitPrefix hM r.1).2 = (fun _ => false)
        · simp only [hp, hr, ↓reduceIte, star_one, mul_one]
          rw [Finset.sum_eq_single (fun _ : Fin (M - (off + W_obf)) => false)]
          · have hpe : (QuantumState.splitPrefix hM).symm
                ((QuantumState.splitPrefix hM p.1).1, fun _ => false) = p.1 := by
              rw [← hp, Equiv.symm_apply_apply]
            have hre : (QuantumState.splitPrefix hM).symm
                ((QuantumState.splitPrefix hM r.1).1, fun _ => false) = r.1 := by
              rw [← hr, Equiv.symm_apply_apply]
            rw [hpe, hre]
          · intro z _ hz
            have hex : ∃ i : Fin (M - (off + W_obf)), z i = true := by
              by_contra hall; push Not at hall
              exact hz (funext fun i => Bool.eq_false_iff.mpr (hall i))
            obtain ⟨i, hi⟩ := hex
            refine hs'_zero_tail _ _ ⟨⟨off + W_obf + i.val, by omega⟩, by dsimp; omega, Or.inl ?_⟩
            simp only [QuantumState.splitPrefix_symm_apply,
              show ¬ (off + W_obf + i.val < off + W_obf) by omega, ↓reduceDIte]
            exact Eq.trans (congrArg z (Fin.ext (by dsimp; omega))) hi
          · intro h; exact absurd (Finset.mem_univ _) h
        · simp only [hp, hr, ↓reduceIte, star_zero, mul_zero]
          have hex :
              ∃ i : Fin (M - (off + W_obf)), (QuantumState.splitPrefix hM r.1).2 i = true := by
            by_contra hall; push Not at hall
            exact hr (funext fun i => Bool.eq_false_iff.mpr (hall i))
          obtain ⟨i, hi⟩ := hex
          exact hs'_zero_tail p r ⟨⟨off + W_obf + i.val, by omega⟩, by dsimp; omega, Or.inr hi⟩
      · simp only [hp, ↓reduceIte, zero_mul, mul_zero]
        have hex :
            ∃ i : Fin (M - (off + W_obf)), (QuantumState.splitPrefix hM p.1).2 i = true := by
          by_contra hall; push Not at hall
          exact hp (funext fun i => Bool.eq_false_iff.mpr (hall i))
        obtain ⟨i, hi⟩ := hex
        exact hs'_zero_tail p r ⟨⟨off + W_obf + i.val, by omega⟩, by dsimp; omega, Or.inl hi⟩
    · exact Subsingleton.elim _ _
  have hzero' : ∀ u v, (∃ j : Fin (off + W_obf), q + w ≤ j.val ∧ j.val < outW ∧
      (u j = true ∨ v j = true)) → ρ'.density u v = 0 := by
    intro u v ⟨j, hj1, hj2, hjuv⟩
    dsimp only [ρ']
    rw [QuantumState.traceSuffix_density, partialTraceRight_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, deviceToQuantumState_density]
    dsimp only [s']
    rw [permDevice_density, productDevice_density, QuantumState.embedPrefix_density]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply]
    have hρ0 : ρ.density
        (QuantumState.splitPrefix (by omega : off ≤ M - wS)
          (splitBlock hM_wS (((QuantumState.splitPrefix hM).symm (u, z)) ∘ e)).2).1
        (QuantumState.splitPrefix (by omega : off ≤ M - wS)
          (splitBlock hM_wS (((QuantumState.splitPrefix hM).symm (v, z)) ∘ e)).2).1 = 0 := by
      refine hzero _ _ ⟨⟨j.val, by omega⟩, by dsimp; omega, by dsimp; omega, ?_⟩
      have hcoord (x : Fin (off + W_obf) → Bool) :
          (QuantumState.splitPrefix (by omega : off ≤ M - wS)
            (splitBlock hM_wS (((QuantumState.splitPrefix hM).symm (x, z)) ∘ e)).2).1
            ⟨j.val, by omega⟩ = x j := by
        have hlt_off : j.val < off := by omega
        have h1 : ¬ (q ≤ j.val ∧ j.val < q + w) := by omega
        have h2 : ¬ (off ≤ j.val ∧ j.val < off + w) := by omega
        have h3 : j.val < off + W_obf := by omega
        simp only [QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
          splitBlock_apply, Function.comp_apply,
          e, blockSwapEquiv_apply, Fin.val_castLE, hlt_off, ↓reduceIte, h1,
          h2, h3, ↓reduceDIte]
      rw [hcoord u, hcoord v]; exact hjuv
    rw [hρ0, zero_mul, mul_zero]
  have htrace' : ρ'.traceSuffix (by omega : outW ≤ off + W_obf) =
      (τ.tensor ((deviceToQuantumState s_dev).traceSuffix hw)).embedPrefix hqw := by
    rw [show ρ'.traceSuffix (by omega : outW ≤ off + W_obf) =
        (deviceToQuantumState s').traceSuffix (by omega : outW ≤ M) from
      traceSuffix_traceSuffix (by omega) hM (deviceToQuantumState s')]
    ext u v
    rw [QuantumState.traceSuffix_density, partialTraceRight_apply, QuantumState.embedPrefix_density]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      deviceToQuantumState_density, s', permDevice_density, productDevice_density,
      QuantumState.embedPrefix_density, QuantumState.tensor_density,
      QuantumState.traceSuffix_density,
      partialTraceRight_apply, Matrix.kroneckerMap_apply, QuantumState.zero_density,
      pureState_apply, ket_apply]
    let eZ : (Fin (M - outW) → Bool) ≃
        (Fin (off - outW) → Bool) × (Fin w → Bool) × (Fin (wS - w) → Bool) ×
          (Fin (M - wS - off) → Bool) :=
      { toFun := fun z =>
          (fun d => z ⟨d.val, by omega⟩,
           fun a => z ⟨(off - outW) + a.val, by omega⟩,
           fun b => z ⟨(off - outW) + w + b.val, by omega⟩,
           fun c => z ⟨(off - outW) + wS + c.val, by omega⟩)
        invFun := fun dabc i =>
          if h1 : i.val < off - outW then dabc.1 ⟨i.val, h1⟩
          else if h2 : i.val < (off - outW) + w then dabc.2.1 ⟨i.val - (off - outW), by omega⟩
          else if h3 : i.val < (off - outW) + wS then
            dabc.2.2.1 ⟨i.val - (off - outW) - w, by omega⟩
          else dabc.2.2.2 ⟨i.val - (off - outW) - wS, by omega⟩
        left_inv := fun z => by
          funext i
          by_cases h1 : i.val < off - outW
          · simp [h1]
          · by_cases h2 : i.val < (off - outW) + w
            · simp only [h1, h2, ↓reduceDIte]; exact congrArg z (Fin.ext (by dsimp; omega))
            · by_cases h3 : i.val < (off - outW) + wS
              · simp only [h1, h2, h3, ↓reduceDIte]; exact congrArg z (Fin.ext (by dsimp; omega))
              · simp only [h1, h2, h3, ↓reduceDIte]; exact congrArg z (Fin.ext (by dsimp; omega))
        right_inv := fun ⟨d, a, b, c⟩ => by
          refine Prod.ext (funext fun i => by simp [i.isLt])
            (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))
          · have h1 : ¬ ((off - outW) + i.val < off - outW) := by omega
            have h2 : (off - outW) + i.val < (off - outW) + w := by omega
            simp only [h1, h2, ↓reduceDIte]; exact congrArg a (Fin.ext (by dsimp; omega))
          · have h1 : ¬ ((off - outW) + w + i.val < off - outW) := by omega
            have h2 : ¬ ((off - outW) + w + i.val < (off - outW) + w) := by omega
            have h3 : (off - outW) + w + i.val < (off - outW) + wS := by omega
            simp only [h1, h2, h3, ↓reduceDIte]; exact congrArg b (Fin.ext (by dsimp; omega))
          · have h1 : ¬ ((off - outW) + wS + i.val < off - outW) := by omega
            have h2 : ¬ ((off - outW) + wS + i.val < (off - outW) + w) := by omega
            have h3 : ¬ ((off - outW) + wS + i.val < (off - outW) + wS) := by omega
            simp only [h1, h2, h3, ↓reduceDIte]; exact congrArg c (Fin.ext (by dsimp; omega)) }
    rw [← Equiv.sum_comp eZ.symm, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    let zSlot (x : Fin outW → Bool) (i : Fin outW) : Bool :=
      if q ≤ i.val ∧ i.val < q + w then false else x i
    have hs1 (x : Fin outW → Bool) (d : Fin (off - outW) → Bool) (a : Fin w → Bool)
        (b : Fin (wS - w) → Bool) (c : Fin (M - wS - off) → Bool) :
        (splitBlock hM_wS (((QuantumState.splitPrefix (by omega : outW ≤ M)).symm
          (x, eZ.symm (d, a, b, c))) ∘ e)).1 =
        (QuantumState.splitPrefix hw).symm
          ((QuantumState.splitAdd q w (QuantumState.splitPrefix hqw x).1).2, b) := by
      funext i
      simp only [Function.comp_apply, splitBlock_apply,
        QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
        QuantumState.splitAdd_apply,
        Equiv.coe_fn_symm_mk, e, blockSwapEquiv_apply, eZ]
      by_cases hi : i.val < w
      · have h1 : ¬ (q ≤ off + i.val ∧ off + i.val < q + w) := by omega
        have h2 : off ≤ off + i.val ∧ off + i.val < off + w := by omega
        have h3 : q + (off + i.val - off) < outW := by omega
        simp only [h1, h2, and_self, hi, h3, ↓reduceDIte]
        exact congrArg x (Fin.ext (by simp))
      · have h1 : ¬ (q ≤ off + i.val ∧ off + i.val < q + w) := by omega
        have h2 : ¬ (off ≤ off + i.val ∧ off + i.val < off + w) := by omega
        have h3 : ¬ (off + i.val < outW) := by omega
        have h4 : ¬ (off + i.val - outW < off - outW) := by omega
        have h5 : ¬ (off + i.val - outW < (off - outW) + w) := by omega
        have h6 : off + i.val - outW < (off - outW) + wS := by omega
        simp only [h1, h2, hi, h3, h4, h5, h6, ↓reduceDIte]
        exact congrArg b (Fin.ext (by dsimp; omega))
    have hs2_tail (x : Fin outW → Bool) (d : Fin (off - outW) → Bool) (a : Fin w → Bool)
        (b : Fin (wS - w) → Bool) (c : Fin (M - wS - off) → Bool) :
        (QuantumState.splitPrefix (by omega : off ≤ M - wS)
          (splitBlock hM_wS (((QuantumState.splitPrefix (by omega : outW ≤ M)).symm
            (x, eZ.symm (d, a, b, c))) ∘ e)).2).2 = c := by
      funext i
      have h1 : ¬ (off + i.val < off) := by omega
      have h2 : ¬ (q ≤ off + i.val + wS ∧ off + i.val + wS < q + w) := by omega
      have h3 : ¬ (off ≤ off + i.val + wS ∧ off + i.val + wS < off + w) := by omega
      have h4 : ¬ (off + i.val + wS < outW) := by omega
      have h5 : ¬ (off + i.val + wS - outW < off - outW) := by omega
      have h6 : ¬ (off + i.val + wS - outW < (off - outW) + w) := by omega
      have h7 : ¬ (off + i.val + wS - outW < (off - outW) + wS) := by omega
      simp only [QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
        splitBlock_apply, Function.comp_apply,
        Equiv.coe_fn_symm_mk, e, blockSwapEquiv_apply, eZ, h1, ↓reduceIte, h2, h3, h4, h5, h6, h7,
        ↓reduceDIte]
      exact congrArg c (Fin.ext (by dsimp; omega))
    have hs2_head (x : Fin outW → Bool) (d : Fin (off - outW) → Bool) (a : Fin w → Bool)
        (b : Fin (wS - w) → Bool) (c : Fin (M - wS - off) → Bool) :
        (QuantumState.splitPrefix (by omega : off ≤ M - wS)
          (splitBlock hM_wS (((QuantumState.splitPrefix (by omega : outW ≤ M)).symm
            (x, eZ.symm (d, a, b, c))) ∘ e)).2).1 =
        (QuantumState.splitPrefix hout).symm
          (fun i => if hq : q ≤ i.val ∧
            i.val < q + w then a ⟨i.val - q, by omega⟩ else x i, d) := by
      funext i
      have hlt : i.val < off := i.isLt
      simp only [QuantumState.splitPrefix_apply, QuantumState.splitPrefix_symm_apply,
        splitBlock_apply, Function.comp_apply,
        Equiv.coe_fn_symm_mk, e, blockSwapEquiv_apply, eZ, Fin.val_castLE, hlt, ↓reduceIte]
      by_cases hi : i.val < outW
      · by_cases hq : q ≤ i.val ∧ i.val < q + w
        · have h1 : ¬ (off + (i.val - q) < outW) := by omega
          have h2 : ¬ (off + (i.val - q) - outW < off - outW) := by omega
          have h3 : off + (i.val - q) - outW < (off - outW) + w := by omega
          simp only [hi, hq, and_self, h1, h2, h3, ↓reduceDIte]
          exact congrArg a (Fin.ext (by dsimp; omega))
        · have h2 : ¬ (off ≤ i.val ∧ i.val < off + w) := by omega
          simp only [hi, hq, h2, ↓reduceDIte]
      · have h1 : ¬ (q ≤ i.val ∧ i.val < q + w) := by omega
        have h2 : ¬ (off ≤ i.val ∧ i.val < off + w) := by omega
        have h3 : i.val - outW < off - outW := by omega
        simp only [hi, h1, h2, h3, ↓reduceDIte]
    simp_rw [hs1, hs2_tail, hs2_head]
    have hsum_d (d : Fin (off - outW) → Bool) :
        (∑ a : Fin w → Bool, ∑ b : Fin (wS - w) → Bool, ∑ c : Fin (M - wS - off) → Bool,
          s_dev.density ((QuantumState.splitPrefix hw).symm
            ((QuantumState.splitAdd q w (QuantumState.splitPrefix hqw u).1).2, b), ())
            ((QuantumState.splitPrefix hw).symm
            ((QuantumState.splitAdd q w (QuantumState.splitPrefix hqw v).1).2, b), ()) *
          (ρ.density ((QuantumState.splitPrefix hout).symm
            (fun i => if hq : q ≤ i.val ∧ i.val < q + w then a ⟨i.val - q, by omega⟩ else u i, d))
            ((QuantumState.splitPrefix hout).symm
            (fun i => if hq : q ≤ i.val ∧ i.val < q + w then a ⟨i.val - q, by omega⟩ else v i, d)) *
            ((if c = fun _ => false then (1 : ℂ) else 0) *
              star (if c = fun _ => false then (1 : ℂ) else 0)))) =
        ρ.density ((QuantumState.splitPrefix hout).symm (zSlot u, d))
          ((QuantumState.splitPrefix hout).symm (zSlot v, d)) *
          ∑ b : Fin (wS - w) → Bool, s_dev.density ((QuantumState.splitPrefix hw).symm
            ((QuantumState.splitAdd q w (QuantumState.splitPrefix hqw u).1).2, b), ())
            ((QuantumState.splitPrefix hw).symm
            ((QuantumState.splitAdd q w (QuantumState.splitPrefix hqw v).1).2, b), ()) := by
      rw [Finset.sum_eq_single (fun _ : Fin w => false)]
      · have hslot (x : Fin outW → Bool) :
            (fun i : Fin outW => if hq : q ≤ i.val ∧ i.val < q + w then
              (fun _ : Fin w => false) ⟨i.val - q, by omega⟩ else x i) = zSlot x := by
          funext i; dsimp only [zSlot]; split_ifs <;> rfl
        simp_rw [hslot]
        have hsum_c (b : Fin (wS - w) → Bool) :
            (∑ c : Fin (M - wS - off) → Bool,
              s_dev.density ((QuantumState.splitPrefix hw).symm
                ((QuantumState.splitAdd q w (QuantumState.splitPrefix hqw u).1).2, b), ())
                ((QuantumState.splitPrefix hw).symm
                ((QuantumState.splitAdd q w (QuantumState.splitPrefix hqw v).1).2, b), ()) *
              (ρ.density ((QuantumState.splitPrefix hout).symm (zSlot u, d))
                ((QuantumState.splitPrefix hout).symm (zSlot v, d)) *
                ((if c = fun _ => false then (1 : ℂ) else 0) *
                  star (if c = fun _ => false then (1 : ℂ) else 0)))) =
            ρ.density ((QuantumState.splitPrefix hout).symm (zSlot u, d))
              ((QuantumState.splitPrefix hout).symm (zSlot v, d)) *
            s_dev.density ((QuantumState.splitPrefix hw).symm
              ((QuantumState.splitAdd q w (QuantumState.splitPrefix hqw u).1).2, b), ())
              ((QuantumState.splitPrefix hw).symm
              ((QuantumState.splitAdd q w (QuantumState.splitPrefix hqw v).1).2, b), ()) := by
          rw [Finset.sum_eq_single (fun _ : Fin (M - wS - off) => false)]
          · simp [mul_comm]
          · intro c _ hc; simp [hc]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp_rw [hsum_c, ← Finset.mul_sum]
      · intro a _ ha
        have hex : ∃ i : Fin w, a i = true := by
          by_contra hall; push Not at hall
          exact ha (funext fun i => Bool.eq_false_iff.mpr (hall i))
        obtain ⟨i, hi⟩ := hex
        have hρ0 : ρ.density ((QuantumState.splitPrefix hout).symm
            (fun j => if hq : q ≤ j.val ∧ j.val < q + w then a ⟨j.val - q, by omega⟩ else u j, d))
            ((QuantumState.splitPrefix hout).symm
            (fun j => if hq : q ≤ j.val ∧ j.val < q + w then a ⟨j.val - q, by omega⟩ else v j, d)) =
            0 := by
          refine hzero _ _ ⟨⟨q + i.val, by omega⟩, by dsimp; omega, by dsimp; omega, Or.inl ?_⟩
          have h1 : q + i.val < outW := by omega
          have h2 : q ≤ q + i.val ∧ q + i.val < q + w := by omega
          simp only [QuantumState.splitPrefix_symm_apply, h1, h2, and_self,
            ↓reduceDIte]
          exact Eq.trans (congrArg a (Fin.ext (by dsimp; omega))) hi
        simp [hρ0]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hsum_d, ← Finset.sum_mul]
    have htr_eq : (∑ d : Fin (off - outW) → Bool,
        ρ.density ((QuantumState.splitPrefix hout).symm (zSlot u, d))
          ((QuantumState.splitPrefix hout).symm (zSlot v, d))) =
        (τ.embedPrefix (by omega : q ≤ outW)).density (zSlot u) (zSlot v) := by
      have := congrArg (fun (ψ : QuantumState outW) => ψ.density (zSlot u) (zSlot v)) htrace
      simpa only [QuantumState.traceSuffix_density, partialTraceRight_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply] using this
    rw [htr_eq, QuantumState.embedPrefix_density]
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, QuantumState.zero_density, pureState_apply, ket_apply]
    have hz1 (x : Fin outW → Bool) :
        (QuantumState.splitPrefix (by omega : q ≤ outW) (zSlot x)).1 =
        (QuantumState.splitAdd q w (QuantumState.splitPrefix hqw x).1).1 := by
      funext i
      have h1 : ¬ (q ≤ i.val ∧ i.val < q + w) := by omega
      simp only [QuantumState.splitPrefix_apply,
        QuantumState.splitAdd_apply, zSlot,
        Fin.val_castLE, h1, ↓reduceIte]
      exact congrArg x (Fin.ext rfl)
    have hz2 (x : Fin outW → Bool) :
        (QuantumState.splitPrefix (by omega : q ≤ outW) (zSlot x)).2 = (fun _ => false) ↔
        (QuantumState.splitPrefix hqw x).2 = (fun _ => false) := by
      constructor
      · intro h; funext i
        have := congrFun h ⟨w + i.val, by omega⟩
        have h1 : ¬ (q ≤ q + (w + i.val) ∧ q + (w + i.val) < q + w) := by omega
        simp only [QuantumState.splitPrefix_apply, zSlot, h1, ↓reduceIte] at this
        exact Eq.trans (congrArg x (Fin.ext (by dsimp; omega))) this
      · intro h; funext i
        simp only [QuantumState.splitPrefix_apply, zSlot]
        by_cases h1 : q ≤ q + i.val ∧ q + i.val < q + w
        · simp [h1]
        · simp only [h1, ↓reduceIte]
          have := congrFun h ⟨i.val - w, by omega⟩
          exact Eq.trans (congrArg x (Fin.ext (by dsimp; omega))) this
    simp_rw [hz1, hz2]
    by_cases hu : (QuantumState.splitPrefix hqw u).2 = fun _ => false <;>
      by_cases hv : (QuantumState.splitPrefix hqw v).2 = fun _ => false <;>
      simp [hu, hv]
  exact ⟨hs'_eq, htrace', hzero'⟩

end Papers.arxiv_2506_19542
