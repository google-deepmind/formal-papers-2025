module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Rahimi, Babak H. Khalaj, Mohammad Ali
   Maddah-Ali, "\texttt{Range-Arithmetic}: Verifiable Deep Learning Inference on an Untrusted
   Party", arXiv:2505.17623, https://arxiv.org/abs/2505.17623. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17623.ProtocolRefutationsBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Probability-1 Zero-DLog Forgeries Against Verbatim Protocols in `arXiv:2505.17623`

This module formalizes concrete, explicit **probability-1 zero-DLog forgeries** against the
verbatim protocols of `arXiv:2505.17623` (Algorithms 2, 6, 1, 8, and multi-layer
`FixedPointNetwork`):

* **Root flaw**: Algorithms 2 (`main.tex:615-629`), 6 (`main.tex:719-746`), 1 (`main.tex:412-459`),
  and 8 (`main.tex:796-825`) share the same generators `(g, h, u)` across subprotocols without
  enforcing that prover-sent commitments lie in `span(g)` (zero `h`-component).
* **Zero-DLog instantiations (`G = Fin D → ZMod 65537`)**: using disjoint standard-basis vectors
  (respecting the paper's exact shared-generator specifications `rpE.hM = rpC'.hM` and
  `hY = rpY.hM ∘ finToClog`), **zero** non-trivial discrete-log relations exist anywhere
  (`NoNonTrivialDLogRel`), and even `NonCompressingInjective` holds information-theoretically.
* **Refuted protocol claims**:
  - `alg2_zero_dlog_forgery_prob1`: Algorithm 2 accepts a commitment `P₁ ∉ span(g)` with prob `1`.
  - `alg6_zero_dlog_forgery_prob1`: Algorithm 6 accepts `P = (-1) • g 0 + (-1) • h 0 ∉ span(g)`
    with probability `1`, directly refuting its `\Ensure` postcondition (`main.tex:729`).
  - `alg1_layer_zero_dlog_forgery_prob1` / `alg1_zero_dlog_forgery_prob1`: Algorithm 1 on the
    `2 × 2` witness matrices outputs a forged `out.pC' ≠ g^(R(W * X_in))` with prob `1`.
  - `alg8_layer_zero_dlog_forgery_prob1` / `alg8_zero_dlog_forgery_prob1`: Algorithm 8 on the
    `2 × 2` ReLU layer outputs a forged `out.pB ≠ g^(ReLU A)` with probability `1`.
  - `network_zero_dlog_forgery_prob1`: the 2-layer `FixedPointNetwork` outputs a forged final
    commitment `P_out ≠ g_out^(evalNetwork net X_in)` with probability `1`.

See `PureIpaAndRepairedPrimitives.lean`, `RepairedLayerProtocols.lean`, and
`RepairedNetworkProtocol.lean` for the repaired protocols that enforce `P ∈ span(g)` via
pure-`g` folding proofs and restore unconditional soundness.
-/

public section

namespace Papers.arxiv_2505_17623

open MvPolynomial Cslib.BitString Cslib.Interactive Cslib.Probability Cslib.OracleSpec
open scoped ENNReal Cslib

/-! ### Refutation 1: Algorithm 2 Zero-DLog Forgery (`P₁ ∉ span(g)`) -/

/-- **Algorithm 2 probability-1 zero-DLog forgery**: in `G = Fin 5 → ZMod 65537` where
`NoNonTrivialDLogRel g h u` and `pedersenVecCommit g h` is injective, a prover on
`P₁ = (-1) • g 0 + (-1) • h 0 ∉ span(g)` convinces `polyCommitOpenReduction` with probability `1`
for every evaluation point `z`. -/
theorem alg2_zero_dlog_forgery_prob1 :
    ∃ (_ : Fact (Nat.Prime 65537)) (e : (Fin 1 → Bool) ≃ Fin (2 ^ 1))
      (g h : Fin (2 ^ 1) → (Fin 5 → ZMod 65537)) (u P₁ : Fin 5 → ZMod 65537),
      NoNonTrivialDLogRel (ZMod 65537) g h u ∧
      Function.Injective (Function.uncurry (pedersenVecCommit (F := ZMod 65537) g h)) ∧
      (∀ a : (Fin 1 → Bool) → ZMod 65537, P₁ ≠ vectorCommit g (a ∘ e.symm)) ∧
      ∀ z : Fin 1 → ZMod 65537,
        ∃ (α : Type) (P_adv : Cslib.ProbOracleComp Cslib.OracleSpec.empty
          (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
            (polyCommitSpec (ZMod 65537) (Fin 5 → ZMod 65537) 1) α)),
        (World.plain.eval ((polyCommitOpenReduction (F := ZMod 65537) e g h u).verifier.execute
          ⟨P₁, z⟩ P_adv)).toOuterMeasure
            {r | ∃ out, r.output = some (out, ()) ∧ out.P₁ = P₁ ∧
              ∀ a : (Fin 1 → Bool) → ZMod 65537, out.P₁ ≠ vectorCommit g (a ∘ e.symm)} = 1 := by
  have hp : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  let e : (Fin 1 → Bool) ≃ Fin (2 ^ 1) :=
    ⟨fun f => ⟨if f 0 then 1 else 0, by split_ifs <;> decide⟩,
     fun i => fun _ => decide (i.val = 1),
     fun f => by funext k; fin_cases k; by_cases h : f 0 <;> simp [h],
     fun i => by fin_cases i <;> decide⟩
  let g : Fin 2 → Fin 5 → ZMod 65537 := basisSlice (ZMod 65537) 0 2 (by decide)
  let h : Fin 2 → Fin 5 → ZMod 65537 := basisSlice (ZMod 65537) 2 2 (by decide)
  let u : Fin 5 → ZMod 65537 := Pi.single ⟨4, by decide⟩ 1
  let P₁ : Fin 5 → ZMod 65537 := (-1 : ZMod 65537) • g 0 + (-1 : ZMod 65537) • h 0
  have hP₁_nospan : ∀ a : (Fin 1 → Bool) → ZMod 65537, P₁ ≠ vectorCommit g (a ∘ e.symm) := by
    intro a
    exact not_in_span_of_basis_add_single 0 2 2 (by decide) (by decide) (Or.inr (by decide))
      ((-1 : ZMod 65537) • g 0)
      (fun j hj => by
        have : j = ⟨2, by decide⟩ := Fin.ext hj.symm
        subst this; rfl)
      (-1 : ZMod 65537) (by norm_num) (a ∘ e.symm)
  refine ⟨hp, e, g, h, u, P₁,
    noNonTrivialDLogRel_basisSlice 0 2 2 4 (by decide) (by decide) (by decide)
      (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide)),
    pedersen_basisSlice_injective 0 2 2 (by decide) (by decide) (Or.inl (by decide)),
    hP₁_nospan, fun z => ?_⟩
  let a_adv : (Fin 1 → ZMod 65537) → Fin 2 → ZMod 65537 := fun _ => Pi.single 0 (-1)
  let b_adv : (Fin 1 → ZMod 65537) → Fin 2 → ZMod 65537 :=
    fun z' i => mleBasisVec z' (e.symm i) - (if i = 0 then 1 else 0)
  let valFn : (Fin 1 → ZMod 65537) → ZMod 65537 := fun z' => -(mleBasisVec z' (e.symm 0) - 1)
  let R_adv := polyCommitOpenAdv e g h u valFn a_adv b_adv
  have hcomp : R_adv.Complete World.plain (fun st _ => st.P₁ = P₁ ∧ st.z = z)
      (fun out _ => out.1.P₁ = P₁ ∧ out.1.z = z ∧ out.1.val = valFn z) 0 := by
    refine polyCommitOpenAdv_complete_at e g h u valFn a_adv b_adv P₁ z fun z' => ⟨?_, ?_⟩
    · rw [polyCommitOpenP_def, pedersenVecCommit_def]
      have hg : (-1 : ZMod 65537) • g 0 = vectorCommit g (a_adv z') := by
        rw [vectorCommit_def]
        simp only [a_adv, Pi.single_apply]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro i _ hi; simp [hi]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      have hh : (-1 : ZMod 65537) • h 0 + vectorCommit h (mleBasisVec z' ∘ e.symm) =
          vectorCommit h (b_adv z') := by
        have hsub : ∑ i : Fin 2, (if i = 0 then (1 : ZMod 65537) else 0) • h i = h 0 := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro i _ hi; simp [hi]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        rw [vectorCommit_def, vectorCommit_def]
        simp only [b_adv, Function.comp_apply, sub_smul, Finset.sum_sub_distrib, hsub]
        ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [← hg, ← hh]
      ext k; simp only [P₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [vecInner_def, a_adv, b_adv, valFn]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi; simp [hi]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
  refine ⟨_, R_adv.prover ⟨P₁, z⟩ (fun _ => 0), ?_⟩
  have h1 := toOuterMeasure_eq_one_of_complete_zero R_adv (fun st _ => st.P₁ = P₁ ∧ st.z = z)
    (fun out _ => out.1.P₁ = P₁ ∧ out.1.z = z ∧ out.1.val = valFn z) hcomp
    (polyCommitOpenReduction e g h u).verifier
    (polyCommitOpenAdv_verifier_eq e g h u valFn a_adv b_adv)
    ⟨P₁, z⟩ (fun _ => 0) ⟨rfl, rfl⟩
    (fun out => out.1.P₁ = P₁ ∧ ∀ a, out.1.P₁ ≠ vectorCommit g (a ∘ e.symm))
    fun out _ ⟨hP, _, _⟩ => ⟨hP, fun a heq => hP₁_nospan a (hP ▸ heq)⟩
  convert h1 using 2
  ext r
  exact ⟨fun ⟨out, ho⟩ => ⟨(out, ()), ho⟩, fun ⟨⟨out, u⟩, ho⟩ => by cases u; exact ⟨out, ho⟩⟩

/-! ### Refutation 2: Algorithm 6 `\Ensure` Postcondition & Zero-DLog Forgery -/

/-- **Algorithm 6 probability-1 zero-DLog forgery (refuting `\Ensure` at `main.tex:729`)**:
for `m = 4, n = 8` in `G = Fin 73 → ZMod 65537` where `NoNonTrivialDLogRel` holds on both
`(gM, hM, u)` and `(gMN, hMN, u)` and `prm.NonCompressingInjective` holds, a prover on
`P = (-1) • prm.gM 0 + (-1) • prm.hM 0 ∉ span(prm.gM)` convinces `rangeProofReduction` with
**probability `1`** (`toOuterMeasure {r | r.output = some ()} = 1`). -/
theorem alg6_zero_dlog_forgery_prob1 :
    ∃ (_ : Fact (Nat.Prime 65537))
      (prm : RangeProofParams 4 8 (Fin 73 → ZMod 65537)) (P : Fin 73 → ZMod 65537),
      NoNonTrivialDLogRel (ZMod 65537) prm.gM prm.hM prm.u ∧
      NoNonTrivialDLogRel (ZMod 65537) prm.gMN prm.hMN prm.u ∧
      prm.NonCompressingInjective (ZMod 65537) ∧
      (∀ v : Fin 4 → ZMod 65537, P ≠ vectorCommit (prm.gM ∘ finToClog) v) ∧
      ∃ (α : Type) (P_adv : Cslib.ProbOracleComp Cslib.OracleSpec.empty
        (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
          (rangeProofSpec (ZMod 65537) (Fin 73 → ZMod 65537) 4 8) α)),
      (World.plain.eval ((rangeProofReduction (F := ZMod 65537) prm).verifier.execute
        P P_adv)).toOuterMeasure {r | r.output = some ()} = 1 := by
  have hp : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  let gM : Fin (2 ^ Nat.clog 2 4) → Fin 73 → ZMod 65537 := basisSlice (ZMod 65537) 0 4 (by decide)
  let hM : Fin (2 ^ Nat.clog 2 4) → Fin 73 → ZMod 65537 := basisSlice (ZMod 65537) 4 4 (by decide)
  let gMN : Fin (2 ^ Nat.clog 2 (4 * 8)) → Fin 73 → ZMod 65537 :=
    basisSlice (ZMod 65537) 8 32 (by decide)
  let hMN : Fin (2 ^ Nat.clog 2 (4 * 8)) → Fin 73 → ZMod 65537 :=
    basisSlice (ZMod 65537) 40 32 (by decide)
  let u : Fin 73 → ZMod 65537 := Pi.single ⟨72, by decide⟩ 1
  let prm : RangeProofParams 4 8 (Fin 73 → ZMod 65537) := ⟨gM, hM, gMN, hMN, u⟩
  let P : Fin 73 → ZMod 65537 := (-1 : ZMod 65537) • gM 0 + (-1 : ZMod 65537) • hM 0
  have hP_nospan : ∀ v : Fin 4 → ZMod 65537, P ≠ vectorCommit (prm.gM ∘ finToClog) v := by
    intro v
    have hcomp : prm.gM ∘ finToClog = basisSlice (ZMod 65537) 0 4 (by decide) := by
      funext i; rfl
    rw [hcomp]
    exact not_in_span_of_basis_add_single 0 4 4 (by decide) (by decide) (Or.inr (by decide))
      ((-1 : ZMod 65537) • gM 0)
      (fun j hj => by
        have : j = ⟨4, by decide⟩ := Fin.ext hj.symm
        subst this; rfl)
      (-1 : ZMod 65537) (by norm_num) v
  let a1 : ZMod 65537 → Fin (2 ^ Nat.clog 2 4) → ZMod 65537 := fun _ => Pi.single 0 (-1)
  let b1 : ZMod 65537 → Fin (2 ^ Nat.clog 2 4) → ZMod 65537 :=
    fun z j => if j = 0 then 0 else zPowVec z j
  let R_adv := rangeProofAdv prm 0 a1 b1
  have hcomp : R_adv.Complete World.plain (fun P' _ => P' = P) Accept 0 := by
    refine rangeProofAdv_complete prm 0 (fun _ => by simp) a1 b1 P fun z => ⟨?_, ?_⟩
    · have hc : prm.hM ∘ finToClog = hM := by funext i; rfl
      rw [hc, pedersenVecCommit_def]
      have hg : (-1 : ZMod 65537) • gM 0 = vectorCommit gM (a1 z) := by
        rw [vectorCommit_def]
        simp only [a1, Pi.single_apply]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro i _ hi; simp [hi]
        · intro hm; exact False.elim (hm (Finset.mem_univ _))
      have hh : (-1 : ZMod 65537) • hM 0 + vectorCommit hM (zPowVec z) =
          vectorCommit hM (b1 z) := by
        have h0 : zPowVec z (0 : Fin (2 ^ Nat.clog 2 4)) = 1 := by
          rw [show zPowVec z (0 : Fin (2 ^ Nat.clog 2 4)) = z ^ 0 from rfl, pow_zero]
        rw [vectorCommit_def,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (2 ^ Nat.clog 2 4))),
          h0, one_smul]
        have h00 : (-1 : ZMod 65537) • hM 0 + hM 0 = 0 := by ext k; simp
        rw [← add_assoc, h00, zero_add, vectorCommit_def,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (2 ^ Nat.clog 2 4)))]
        simp only [b1, ↓reduceIte, zero_smul, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp [(Finset.mem_erase.mp hj).1]
      dsimp only [prm] at hg hh ⊢
      rw [← hg, ← hh]
      dsimp only [P]
      rw [add_assoc]
      rfl
    · simp only [rangeQ_def, vecInner_def, Pi.zero_apply, Nat.cast_zero, mul_zero,
        Finset.sum_const_zero, a1, b1]
      symm
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi; simp [hi]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
  refine ⟨hp, prm, P,
    noNonTrivialDLogRel_basisSlice 0 4 4 72 (by decide) (by decide) (by decide)
      (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide)),
    noNonTrivialDLogRel_basisSlice 8 40 32 72 (by decide) (by decide) (by decide)
      (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide)),
    pedersen_basisSlice_injective 8 40 32 (by decide) (by decide) (Or.inl (by decide)),
    hP_nospan, _, R_adv.prover P 0, ?_⟩
  have h1 := toOuterMeasure_eq_one_of_complete_zero R_adv (fun P' _ => P' = P) Accept hcomp
    (rangeProofReduction prm).verifier (rangeProofAdv_verifier_eq prm 0 a1 b1)
    P 0 rfl (fun _ => True) (fun _ _ _ => trivial)
  convert h1 using 2
  ext r
  exact ⟨fun h => ⟨(), h, trivial⟩, fun ⟨_, h, _⟩ => h⟩

/-! ### Refutation 3: Algorithm 1 Probability-1 Zero-DLog Forgery (`out.pC' ∉ span(prm.gC)`) -/

private noncomputable def alg1CE_prm : Alg1Params 1 1 1 8 6 (Fin 157 → ZMod 65537) :=
  let gA : Fin 4 → Fin 157 → ZMod 65537 := basisSlice (ZMod 65537) 0 4 (by decide)
  let hA : Fin 4 → Fin 157 → ZMod 65537 := basisSlice (ZMod 65537) 4 4 (by decide)
  let gB : Fin 4 → Fin 157 → ZMod 65537 := basisSlice (ZMod 65537) 8 4 (by decide)
  let hB : Fin 4 → Fin 157 → ZMod 65537 := basisSlice (ZMod 65537) 12 4 (by decide)
  let gC : Fin 4 → Fin 157 → ZMod 65537 := basisSlice (ZMod 65537) 16 4 (by decide)
  let hC : Fin 4 → Fin 157 → ZMod 65537 := basisSlice (ZMod 65537) 20 4 (by decide)
  let hM : Fin (2 ^ Nat.clog 2 4) → Fin 157 → ZMod 65537 :=
    basisSlice (ZMod 65537) 24 4 (by decide)
  let gMNE : Fin (2 ^ Nat.clog 2 (4 * 8)) → Fin 157 → ZMod 65537 :=
    basisSlice (ZMod 65537) 28 32 (by decide)
  let hMNE : Fin (2 ^ Nat.clog 2 (4 * 8)) → Fin 157 → ZMod 65537 :=
    basisSlice (ZMod 65537) 60 32 (by decide)
  let gMNC' : Fin (2 ^ Nat.clog 2 (4 * 8)) → Fin 157 → ZMod 65537 :=
    basisSlice (ZMod 65537) 92 32 (by decide)
  let hMNC' : Fin (2 ^ Nat.clog 2 (4 * 8)) → Fin 157 → ZMod 65537 :=
    basisSlice (ZMod 65537) 124 32 (by decide)
  let u : Fin 157 → ZMod 65537 := Pi.single ⟨156, by decide⟩ 1
  ⟨gA, hA, gB, hB, hC, u, ⟨gC, hM, gMNE, hMNE, u⟩, ⟨gC, hM, gMNC', hMNC', u⟩, rfl⟩

private def alg1CE_wit : Alg1Wit 1 1 1 :=
  ⟨!![150, -50; 25, -100], !![20, -10; 30, 40]⟩

private noncomputable def alg1CE_δh : ZMod 65537 := (42 : ZMod 65537) * (34396 : ZMod 65537)⁻¹

private noncomputable def alg1CE_δg : ZMod 65537 :=
  -(134 : ZMod 65537) * alg1CE_δh * (1 + alg1CE_δh)⁻¹

private noncomputable def alg1CE_valsE : Fin (2 ^ (1 + 1)) → ℕ := fun j =>
  (@matrixFlatFun 1 1 ℤ
    (Matrix.of fun i k => roundErr 8 ((alg1CE_wit.aInt * alg1CE_wit.bInt) i k)) j +
    (2 : ℤ) ^ (8 - 1)).toNat

private noncomputable def alg1CE_valsC' : Fin (2 ^ (1 + 1)) → ℕ := fun j =>
  (@matrixFlatFun 1 1 ℤ (matrixRoundOp 8 (alg1CE_wit.aInt * alg1CE_wit.bInt)) j +
    (2 : ℤ) ^ (6 + 1)).toNat

private def clogToFin (j : Fin (2 ^ Nat.clog 2 (2 ^ (1 + 1)))) : Fin (2 ^ (1 + 1)) :=
  ⟨j.val, j.isLt⟩

private theorem clogToFin_finToClog (i : Fin (2 ^ (1 + 1))) :
    clogToFin (finToClog i) = i := Fin.ext rfl

private noncomputable def alg1CE_aE :
    ZMod 65537 → Fin (2 ^ Nat.clog 2 (2 ^ (1 + 1))) → ZMod 65537 := fun _ j =>
  if j = 0 then (alg1CE_valsE 0 : ZMod 65537) - (256 : ZMod 65537) * alg1CE_δg
  else (alg1CE_valsE (clogToFin j) : ZMod 65537)

private noncomputable def alg1CE_bE :
    ZMod 65537 → Fin (2 ^ Nat.clog 2 (2 ^ (1 + 1))) → ZMod 65537 := fun z j =>
  if j = 0 then 1 - (256 : ZMod 65537) * alg1CE_δh else zPowVec z (clogToFin j)

private noncomputable def alg1CE_aC' :
    ZMod 65537 → Fin (2 ^ Nat.clog 2 (2 ^ (1 + 1))) → ZMod 65537 := fun _ j =>
  if j = 0 then (alg1CE_valsC' 0 : ZMod 65537) + alg1CE_δg
  else (alg1CE_valsC' (clogToFin j) : ZMod 65537)

private noncomputable def alg1CE_bC' :
    ZMod 65537 → Fin (2 ^ Nat.clog 2 (2 ^ (1 + 1))) → ZMod 65537 := fun z j =>
  if j = 0 then 1 + alg1CE_δh else zPowVec z (clogToFin j)

private theorem sum_pow2_four {M : Type*} [AddCommMonoid M]
    (f : Fin (2 ^ (1 + 1)) → M) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 :=
  Fin.sum_univ_four f

private theorem sum_clog4 {M : Type*} [AddCommMonoid M]
    (f : Fin (2 ^ Nat.clog 2 (2 ^ (1 + 1))) → M) :
    (∑ i, f i) =
      f (finToClog (0 : Fin (2 ^ (1 + 1)))) + f (finToClog (1 : Fin (2 ^ (1 + 1)))) +
        f (finToClog (2 : Fin (2 ^ (1 + 1)))) + f (finToClog (3 : Fin (2 ^ (1 + 1)))) := by
  have h : 2 ^ Nat.clog 2 (2 ^ (1 + 1)) = 4 := by decide
  refine (Fintype.sum_equiv (Fin.castOrderIso h).toEquiv f
    (fun j : Fin 4 => f ((Fin.castOrderIso h).symm j)) (fun i => by simp)).trans ?_
  rw [Fin.sum_univ_four]
  rfl

private theorem alg1CE_layer_complete (hp : Fact (Nat.Prime 65537)) :
    (alg1LayerAdv 65537 alg1CE_prm alg1CE_δg alg1CE_δh alg1CE_valsE alg1CE_valsC'
      alg1CE_aE alg1CE_bE alg1CE_aC' alg1CE_bC').Complete World.plain
      (fun st w => alg1LayerInRel 65537 alg1CE_prm st w ∧ w = alg1CE_wit)
      (fun out _ => out.pC' =
        matrixCommit alg1CE_prm.gC
          (matrixIntCast 65537 (matrixRoundOp 8 (alg1CE_wit.aInt * alg1CE_wit.bInt))) +
          alg1CE_δg • alg1CE_prm.gC 0 + alg1CE_δh • alg1CE_prm.rpC'.hM 0) 0 := by
  have h34396 : (34396 : ZMod 65537) ≠ 0 := by
    change ((34396 : ℕ) : ZMod 65537) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]; decide
  have h34438 : (34438 : ZMod 65537) ≠ 0 := by
    change ((34438 : ℕ) : ZMod 65537) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]; decide
  have : Fact (Nat.Prime 65537) := hp
  have h1dh_eq : 1 + alg1CE_δh = (34438 : ZMod 65537) * (34396 : ZMod 65537)⁻¹ := by
    dsimp only [alg1CE_δh]; field_simp [h34396]; norm_num
  have h1dh_ne : 1 + alg1CE_δh ≠ 0 := by
    rw [h1dh_eq]; exact mul_ne_zero h34438 (inv_ne_zero h34396)
  have hidC' : (134 + alg1CE_δg) * (1 + alg1CE_δh) = 134 := by
    dsimp only [alg1CE_δg]; field_simp [h1dh_ne]; ring
  have hidE : (92 - 256 * alg1CE_δg) * (1 - 256 * alg1CE_δh) = 92 := by
    dsimp only [alg1CE_δg]; rw [h1dh_eq]; dsimp only [alg1CE_δh]
    field_simp [h34396, h34438]; norm_num
  have hE0 : alg1CE_valsE 0 = 92 := by decide
  have hC'0 : alg1CE_valsC' 0 = 134 := by decide
  have hvalsE : ∀ j, alg1CE_valsE j < 2 ^ 8 := fun j => by fin_cases j <;> decide
  have hvalsC' : ∀ j, alg1CE_valsC' j < 2 ^ 8 := fun j => by fin_cases j <;> decide
  have hf0 : finToClog (0 : Fin (2 ^ (1 + 1))) = 0 := Fin.ext rfl
  have hf1 : finToClog (1 : Fin (2 ^ (1 + 1))) ≠ 0 := by decide
  have hf2 : finToClog (2 : Fin (2 ^ (1 + 1))) ≠ 0 := by decide
  have hf3 : finToClog (3 : Fin (2 ^ (1 + 1))) ≠ 0 := by decide
  have h0z : ∀ z : ZMod 65537, zPowVec z (0 : Fin (2 ^ (1 + 1))) = 1 := fun z => by
    rw [show zPowVec z (0 : Fin (2 ^ (1 + 1))) = z ^ 0 from rfl, pow_zero]
  refine alg1LayerAdv_complete 65537 (by decide) alg1CE_prm alg1CE_wit alg1CE_δg alg1CE_δh
    rfl hvalsE hvalsC' alg1CE_aE alg1CE_bE alg1CE_aC' alg1CE_bC'
    (fun z => ⟨?_, ?_⟩) (fun z => ⟨?_, ?_⟩)
  · change (vectorCommit alg1CE_prm.gC (fun j => (alg1CE_valsE j : ZMod 65537)) -
          ((2 : ZMod 65537) ^ 8) • (alg1CE_δg • alg1CE_prm.gC 0 +
            alg1CE_δh • alg1CE_prm.rpC'.hM 0)) +
          vectorCommit (alg1CE_prm.rpE.hM ∘ finToClog) (zPowVec z) =
        pedersenVecCommit alg1CE_prm.rpE.gM alg1CE_prm.rpE.hM (alg1CE_aE z) (alg1CE_bE z)
    rw [pedersenVecCommit_def, vectorCommit_def, vectorCommit_def,
      vectorCommit_def, vectorCommit_def]
    rw [sum_pow2_four, sum_pow2_four, sum_clog4, sum_clog4]
    simp only [Function.comp_apply, clogToFin_finToClog, hf0, hf1, hf2, hf3,
      alg1CE_aE, alg1CE_bE, ↓reduceIte, h0z, one_smul]
    ext k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      show alg1CE_prm.rpC'.hM 0 = alg1CE_prm.rpE.hM 0 from rfl,
      show alg1CE_prm.rpE.gM 0 = alg1CE_prm.gC 0 from rfl,
      show alg1CE_prm.rpE.gM (finToClog 1) = alg1CE_prm.gC 1 from rfl,
      show alg1CE_prm.rpE.gM (finToClog 2) = alg1CE_prm.gC 2 from rfl,
      show alg1CE_prm.rpE.gM (finToClog 3) = alg1CE_prm.gC 3 from rfl]
    norm_num; ring
  · change rangeQ z (fun j => (alg1CE_valsE j : ZMod 65537)) =
        vecInner (alg1CE_aE z) (alg1CE_bE z)
    simp only [rangeQ_def, vecInner_def]
    rw [sum_pow2_four, sum_clog4]
    simp only [clogToFin_finToClog, hf0, hf1, hf2, hf3, alg1CE_aE, alg1CE_bE, ↓reduceIte, h0z,
      one_mul, hE0]
    norm_num [hidE]; ring
  · change (vectorCommit alg1CE_prm.gC (fun j => (alg1CE_valsC' j : ZMod 65537)) +
          (alg1CE_δg • alg1CE_prm.gC 0 + alg1CE_δh • alg1CE_prm.rpC'.hM 0)) +
          vectorCommit (alg1CE_prm.rpC'.hM ∘ finToClog) (zPowVec z) =
        pedersenVecCommit alg1CE_prm.rpC'.gM alg1CE_prm.rpC'.hM (alg1CE_aC' z) (alg1CE_bC' z)
    rw [pedersenVecCommit_def, vectorCommit_def, vectorCommit_def,
      vectorCommit_def, vectorCommit_def]
    rw [sum_pow2_four, sum_pow2_four, sum_clog4, sum_clog4]
    simp only [Function.comp_apply, clogToFin_finToClog, hf0, hf1, hf2, hf3,
      alg1CE_aC', alg1CE_bC', ↓reduceIte, h0z, one_smul]
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      show alg1CE_prm.rpC'.gM 0 = alg1CE_prm.gC 0 from rfl,
      show alg1CE_prm.rpC'.gM (finToClog 1) = alg1CE_prm.gC 1 from rfl,
      show alg1CE_prm.rpC'.gM (finToClog 2) = alg1CE_prm.gC 2 from rfl,
      show alg1CE_prm.rpC'.gM (finToClog 3) = alg1CE_prm.gC 3 from rfl]
    ring
  · change rangeQ z (fun j => (alg1CE_valsC' j : ZMod 65537)) =
        vecInner (alg1CE_aC' z) (alg1CE_bC' z)
    simp only [rangeQ_def, vecInner_def]
    rw [sum_pow2_four, sum_clog4]
    simp only [clogToFin_finToClog, hf0, hf1, hf2, hf3, alg1CE_aC', alg1CE_bC', ↓reduceIte, h0z,
      one_mul, hC'0]
    norm_num [hidC']; ring

private theorem alg1CE_nospan :
    let P_target := matrixCommit alg1CE_prm.gC
      (matrixIntCast 65537 (matrixRoundOp 8 (alg1CE_wit.aInt * alg1CE_wit.bInt))) +
      alg1CE_δg • alg1CE_prm.gC 0 + alg1CE_δh • alg1CE_prm.rpC'.hM 0
    ∀ c' : Fin 4 → ZMod 65537, P_target ≠ vectorCommit alg1CE_prm.gC c' := by
  have h42 : (42 : ZMod 65537) ≠ 0 := by
    change ((42 : ℕ) : ZMod 65537) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]; decide
  have h34396 : (34396 : ZMod 65537) ≠ 0 := by
    change ((34396 : ℕ) : ZMod 65537) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]; decide
  have : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  intro P_target c'
  have hδh_ne : alg1CE_δh ≠ 0 := by
    dsimp only [alg1CE_δh]; exact mul_ne_zero h42 (inv_ne_zero h34396)
  have hgc : alg1CE_prm.gC = basisSlice (ZMod 65537) 16 4 (by decide) := by funext i; rfl
  have hhm0 : alg1CE_prm.rpC'.hM 0 = Pi.single ⟨24, by decide⟩ (1 : ZMod 65537) := rfl
  dsimp only [P_target]
  rw [hgc, hhm0]
  exact not_in_span_of_basis_add_single 16 4 24 (by decide) (by decide) (Or.inr (by decide))
    (matrixCommit alg1CE_prm.gC
      (matrixIntCast 65537 (matrixRoundOp 8 (alg1CE_wit.aInt * alg1CE_wit.bInt))) +
      alg1CE_δg • alg1CE_prm.gC 0)
    (fun j hj => by
      rw [matrixCommit_def, vectorCommit_def]
      have hzero : vectorCommit (basisSlice (ZMod 65537) 16 4 (by decide))
          (matrixFlatFun (matrixIntCast 65537
            (matrixRoundOp 8 (alg1CE_wit.aInt * alg1CE_wit.bInt)))) j = 0 :=
        vectorCommit_basisSlice_out 16 4 (by decide) _ j (Or.inr (by omega))
      have hne0 : j ≠ ⟨16, by decide⟩ := fun h => by
        have hv := congrArg Fin.val h; dsimp only at hv; omega
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change (vectorCommit (basisSlice (ZMod 65537) 16 4 (by decide)) _ j) +
        alg1CE_δg * alg1CE_prm.gC 0 j = 0
      rw [hzero, zero_add]
      have hg0 : alg1CE_prm.gC 0 = Pi.single ⟨16, by decide⟩ (1 : ZMod 65537) := rfl
      rw [hg0, Pi.single_apply, ite_eq_right_iff.mpr (fun h => absurd h hne0), mul_zero])
    alg1CE_δh hδh_ne c'

private theorem alg1BasisDLog01 {D : ℕ} (hd : 157 ≤ D) :
    NoNonTrivialDLogRel (ZMod 65537)
      (basisSlice (D := D) (ZMod 65537) 0 4 (by omega))
      (basisSlice (D := D) (ZMod 65537) 4 4 (by omega))
      (Pi.single ⟨156, by omega⟩ (1 : ZMod 65537)) :=
  noNonTrivialDLogRel_basisSlice 0 4 4 156 (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega))

private theorem alg1BasisDLog23 {D : ℕ} (hd : 157 ≤ D) :
    NoNonTrivialDLogRel (ZMod 65537)
      (basisSlice (D := D) (ZMod 65537) 8 4 (by omega))
      (basisSlice (D := D) (ZMod 65537) 12 4 (by omega))
      (Pi.single ⟨156, by omega⟩ (1 : ZMod 65537)) :=
  noNonTrivialDLogRel_basisSlice 8 12 4 156 (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega))

private theorem alg1BasisDLog45 {D : ℕ} (hd : 157 ≤ D) :
    NoNonTrivialDLogRel (ZMod 65537)
      (basisSlice (D := D) (ZMod 65537) 16 4 (by omega))
      (basisSlice (D := D) (ZMod 65537) 20 4 (by omega))
      (Pi.single ⟨156, by omega⟩ (1 : ZMod 65537)) :=
  noNonTrivialDLogRel_basisSlice 16 20 4 156 (by omega) (by omega) (by omega)
    (Or.inl (by omega)) (Or.inr (by omega)) (Or.inr (by omega))

private theorem alg1CE_dlog_and_inj :
    NoNonTrivialDLogRel (ZMod 65537) alg1CE_prm.gA alg1CE_prm.hA alg1CE_prm.u ∧
    NoNonTrivialDLogRel (ZMod 65537) alg1CE_prm.gB alg1CE_prm.hB alg1CE_prm.u ∧
    NoNonTrivialDLogRel (ZMod 65537) alg1CE_prm.gC alg1CE_prm.hC alg1CE_prm.u ∧
    NoNonTrivialDLogRel (ZMod 65537) alg1CE_prm.rpE.gM alg1CE_prm.rpE.hM alg1CE_prm.rpE.u ∧
    NoNonTrivialDLogRel (ZMod 65537) alg1CE_prm.rpE.gMN alg1CE_prm.rpE.hMN alg1CE_prm.rpE.u ∧
    NoNonTrivialDLogRel (ZMod 65537) alg1CE_prm.rpC'.gM alg1CE_prm.rpC'.hM alg1CE_prm.rpC'.u ∧
    NoNonTrivialDLogRel (ZMod 65537) alg1CE_prm.rpC'.gMN alg1CE_prm.rpC'.hMN alg1CE_prm.rpC'.u ∧
    alg1CE_prm.NonCompressingInjective 65537 :=
  ⟨alg1BasisDLog01 le_rfl, alg1BasisDLog23 le_rfl, alg1BasisDLog45 le_rfl,
    noNonTrivialDLogRel_basisSlice 16 24 4 156 (by decide) (by decide) (by decide)
      (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide)),
    noNonTrivialDLogRel_basisSlice 28 60 32 156 (by decide) (by decide) (by decide)
      (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide)),
    noNonTrivialDLogRel_basisSlice 16 24 4 156 (by decide) (by decide) (by decide)
      (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide)),
    noNonTrivialDLogRel_basisSlice 92 124 32 156 (by decide) (by decide) (by decide)
      (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide)),
    ⟨basisSlice_injective 16 4 (by decide),
      pedersen_basisSlice_injective 28 60 32 (by decide) (by decide) (Or.inl (by decide)),
      pedersen_basisSlice_injective 92 124 32 (by decide) (by decide) (Or.inl (by decide))⟩⟩

/-- **Algorithm 1 layer probability-1 zero-DLog forgery**: on `G = Fin 157 → ZMod 65537`
satisfying `NoNonTrivialDLogRel` on every component generator family and
`prm.NonCompressingInjective 65537`, an explicit adversarial prover on `(P_A, P_B)` convinces
`alg1LayerReduction` with **probability `1`** to output `out.pC' ∉ span(prm.gC)`. -/
theorem alg1_layer_zero_dlog_forgery_prob1 :
    ∃ (_ : Fact (Nat.Prime 65537)) (prm : Alg1Params 1 1 1 8 6 (Fin 157 → ZMod 65537))
      (wit : Alg1Wit 1 1 1) (P_A P_B : Fin 157 → ZMod 65537),
      NoNonTrivialDLogRel (ZMod 65537) prm.gA prm.hA prm.u ∧
      NoNonTrivialDLogRel (ZMod 65537) prm.gB prm.hB prm.u ∧
      NoNonTrivialDLogRel (ZMod 65537) prm.gC prm.hC prm.u ∧
      NoNonTrivialDLogRel (ZMod 65537) prm.rpE.gM prm.rpE.hM prm.rpE.u ∧
      NoNonTrivialDLogRel (ZMod 65537) prm.rpE.gMN prm.rpE.hMN prm.rpE.u ∧
      NoNonTrivialDLogRel (ZMod 65537) prm.rpC'.gM prm.rpC'.hM prm.rpC'.u ∧
      NoNonTrivialDLogRel (ZMod 65537) prm.rpC'.gMN prm.rpC'.hMN prm.rpC'.u ∧
      prm.NonCompressingInjective 65537 ∧
      alg1LayerInRel 65537 prm (P_A, P_B) wit ∧
      ∃ (α : Type) (P_adv : Cslib.ProbOracleComp Cslib.OracleSpec.empty
        (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
          (alg1LayerSpec 1 1 1 8 6 65537 (Fin 157 → ZMod 65537)) α)),
      (World.plain.eval ((alg1LayerReduction 65537 prm).verifier.execute
        (P_A, P_B) P_adv)).toOuterMeasure
          {r | ∃ out, r.output = some out ∧
            out.pC' ≠ matrixCommit prm.gC
              (matrixIntCast 65537 (matrixRoundOp 8 (wit.aInt * wit.bInt))) ∧
            ∀ c' : Fin 4 → ZMod 65537, out.pC' ≠ vectorCommit prm.gC c'} = 1 := by
  have hp : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  let P_A := matrixCommit alg1CE_prm.gA (matrixIntCast 65537 alg1CE_wit.aInt)
  let P_B := matrixCommit alg1CE_prm.gB (matrixIntCast 65537 alg1CE_wit.bInt)
  have hfp : ∀ i j, IsFixedPoint 6 8 ((alg1CE_wit.aInt * alg1CE_wit.bInt) i j) := by
    intro i j; rw [isFixedPoint_iff]; fin_cases i <;> fin_cases j <;> decide
  let R_adv := alg1LayerAdv 65537 alg1CE_prm alg1CE_δg alg1CE_δh alg1CE_valsE alg1CE_valsC'
    alg1CE_aE alg1CE_bE alg1CE_aC' alg1CE_bC'
  have hdl := alg1CE_dlog_and_inj
  refine ⟨hp, alg1CE_prm, alg1CE_wit, P_A, P_B,
    hdl.1, hdl.2.1, hdl.2.2.1, hdl.2.2.2.1, hdl.2.2.2.2.1, hdl.2.2.2.2.2.1, hdl.2.2.2.2.2.2.1,
    hdl.2.2.2.2.2.2.2, ⟨rfl, rfl, hfp⟩, _, R_adv.prover (P_A, P_B) alg1CE_wit, ?_⟩
  exact toOuterMeasure_eq_one_of_complete_zero R_adv
    (fun st w => alg1LayerInRel 65537 alg1CE_prm st w ∧ w = alg1CE_wit) _
    (alg1CE_layer_complete hp) (alg1LayerReduction 65537 alg1CE_prm).verifier
    (alg1LayerAdv_verifier_eq 65537 alg1CE_prm alg1CE_δg alg1CE_δh alg1CE_valsE alg1CE_valsC'
      alg1CE_aE alg1CE_bE alg1CE_aC' alg1CE_bC')
    (P_A, P_B) alg1CE_wit ⟨⟨rfl, rfl, hfp⟩, rfl⟩ _
    fun out _ h => ⟨fun heq => alg1CE_nospan _ (h.symm.trans heq),
      fun c' heq => alg1CE_nospan c' (h.symm.trans heq)⟩

/-- **Full Algorithm 1 probability-1 zero-DLog forgery**: prepending honest `alg1InitSend`
to `alg1_layer_zero_dlog_forgery_prob1` yields a forged `out.pC' ∉ span(prm.gC)` with
probability `1`. -/
theorem alg1_zero_dlog_forgery_prob1 :
    ∃ (_ : Fact (Nat.Prime 65537)) (prm : Alg1Params 1 1 1 8 6 (Fin 157 → ZMod 65537))
      (wit : Alg1Wit 1 1 1),
      NoNonTrivialDLogRel (ZMod 65537) prm.gA prm.hA prm.u ∧
      NoNonTrivialDLogRel (ZMod 65537) prm.gB prm.hB prm.u ∧
      NoNonTrivialDLogRel (ZMod 65537) prm.gC prm.hC prm.u ∧
      NoNonTrivialDLogRel (ZMod 65537) prm.rpE.gM prm.rpE.hM prm.rpE.u ∧
      NoNonTrivialDLogRel (ZMod 65537) prm.rpE.gMN prm.rpE.hMN prm.rpE.u ∧
      NoNonTrivialDLogRel (ZMod 65537) prm.rpC'.gM prm.rpC'.hM prm.rpC'.u ∧
      NoNonTrivialDLogRel (ZMod 65537) prm.rpC'.gMN prm.rpC'.hMN prm.rpC'.u ∧
      prm.NonCompressingInjective 65537 ∧
      (∀ i j, IsFixedPoint 6 8 ((wit.aInt * wit.bInt) i j)) ∧
      ∃ (α : Type) (P_adv : Cslib.ProbOracleComp Cslib.OracleSpec.empty
        (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
          (algorithm1Spec 1 1 1 8 6 65537 (Fin 157 → ZMod 65537)) α)),
      (World.plain.eval ((algorithm1Reduction 65537 prm).verifier.execute
        () P_adv)).toOuterMeasure
          {r | ∃ out, r.output = some out ∧
            out.pC' ≠ matrixCommit prm.gC
              (matrixIntCast 65537 (matrixRoundOp 8 (wit.aInt * wit.bInt))) ∧
            ∀ c' : Fin 4 → ZMod 65537, out.pC' ≠ vectorCommit prm.gC c'} = 1 := by
  have hp : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  have hfp : ∀ i j, IsFixedPoint 6 8 ((alg1CE_wit.aInt * alg1CE_wit.bInt) i j) := by
    intro i j; rw [isFixedPoint_iff]; fin_cases i <;> fin_cases j <;> decide
  let R_full := alg1FullAdv 65537 alg1CE_prm alg1CE_δg alg1CE_δh alg1CE_valsE alg1CE_valsC'
    alg1CE_aE alg1CE_bE alg1CE_aC' alg1CE_bC'
  have hinit := alg1InitSend_complete_fixed 65537 alg1CE_prm alg1CE_wit
  have hcomp : R_full.Complete World.plain
      (fun _ wit => (∀ i j, IsFixedPoint 6 8 ((wit.aInt * wit.bInt) i j)) ∧ wit = alg1CE_wit)
      (fun out _ => out.pC' =
        matrixCommit alg1CE_prm.gC
          (matrixIntCast 65537 (matrixRoundOp 8 (alg1CE_wit.aInt * alg1CE_wit.bInt))) +
          alg1CE_δg • alg1CE_prm.gC 0 + alg1CE_δh • alg1CE_prm.rpC'.hM 0) 0 := by
    dsimp only [R_full]; rw [alg1FullAdv_def]
    simpa only [zero_add] using (hinit.append (alg1CE_layer_complete hp))
  have hdl := alg1CE_dlog_and_inj
  refine ⟨hp, alg1CE_prm, alg1CE_wit,
    hdl.1, hdl.2.1, hdl.2.2.1, hdl.2.2.2.1, hdl.2.2.2.2.1, hdl.2.2.2.2.2.1, hdl.2.2.2.2.2.2.1,
    hdl.2.2.2.2.2.2.2, hfp, _, R_full.prover () alg1CE_wit, ?_⟩
  exact toOuterMeasure_eq_one_of_complete_zero R_full
    (fun _ wit => (∀ i j, IsFixedPoint 6 8 ((wit.aInt * wit.bInt) i j)) ∧ wit = alg1CE_wit) _
    hcomp (algorithm1Reduction 65537 alg1CE_prm).verifier
    (alg1FullAdv_verifier_eq 65537 alg1CE_prm alg1CE_δg alg1CE_δh alg1CE_valsE alg1CE_valsC'
      alg1CE_aE alg1CE_bE alg1CE_aC' alg1CE_bC')
    () alg1CE_wit ⟨hfp, rfl⟩ _
    fun out _ h => ⟨fun heq => alg1CE_nospan _ (h.symm.trans heq),
      fun c' heq => alg1CE_nospan c' (h.symm.trans heq)⟩

/-! ### Refutation 4: Algorithm 8 Probability-1 Zero-DLog Forgery (`out.pB ∉ span(prm.g)`) -/

private theorem two_pow_clog_two_pow (k : ℕ) : 2 ^ Nat.clog 2 (2 ^ k) = 2 ^ k :=
  congrArg (2 ^ ·) (Nat.clog_pow 2 k (by decide))

private def finClogPow (k : ℕ) (j : Fin (2 ^ Nat.clog 2 (2 ^ k))) : Fin (2 ^ k) :=
  Fin.cast (two_pow_clog_two_pow k) j

private theorem finClogPow_finToClog {k : ℕ} (i : Fin (2 ^ k)) :
    finClogPow k (finToClog i) = i := Fin.ext rfl

private theorem finClogPow_zero (k : ℕ) : finClogPow k 0 = 0 := Fin.ext rfl

private noncomputable def alg8CE_valsY {ℓn ℓm : ℕ}
    (A₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) ℤ) : Fin (2 ^ (ℓn + ℓm)) → ℕ := fun j =>
  (@matrixFlatFun ℓn ℓm ℤ (Matrix.of fun i k => |A₀ i k|) j).toNat

private noncomputable def alg8CE_a₁ {ℓn ℓm : ℕ}
    (A₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) ℤ) :
    ZMod 65537 → Fin (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓm))) → ZMod 65537 := fun _ j =>
  (alg8CE_valsY A₀ (finClogPow (ℓn + ℓm) j) : ZMod 65537)

private noncomputable def alg8CE_b₁ (ℓn ℓm : ℕ) :
    ZMod 65537 → Fin (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓm))) → ZMod 65537 := fun z j =>
  if j = 0 then 1 + 2 else zPowVec z (finClogPow (ℓn + ℓm) j)

private noncomputable def alg8CE_y₀ {ℓn ℓm : ℕ}
    (A₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) ℤ) : (Fin (ℓn + ℓm) → Bool) → ZMod 65537 :=
  matrixVecFunc (ℓn := ℓn) (ℓm := ℓm) (matrixIntCast 65537 (Matrix.of fun i j => |A₀ i j|))

private noncomputable def alg8CE_a₂ {ℓn ℓm : ℕ}
    (A₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) ℤ) :
    (Fin (ℓn + ℓm) → ZMod 65537) → Fin (2 ^ (ℓn + ℓm)) → ZMod 65537 := fun _ j =>
  (alg8CE_y₀ A₀ ∘ (matrixBoolEquiv ℓn ℓm).symm) j

private noncomputable def alg8CE_b₂ (ℓn ℓm : ℕ) :
    (Fin (ℓn + ℓm) → ZMod 65537) → Fin (2 ^ (ℓn + ℓm)) → ZMod 65537 := fun z j =>
  let e := matrixBoolEquiv ℓn ℓm
  if j = 0 then mleBasisVec z (e.symm 0) + 2 else mleBasisVec z (e.symm j)

private theorem alg8_shared_layerAdv_complete {D ℓn ℓm : ℕ} (hℓn : ℓn = 1) (hℓm : ℓm = 1)
    (hp : Fact (Nat.Prime 65537)) (prm : Alg8Params ℓn ℓm 14 (Fin D → ZMod 65537))
    (hshared : ∀ i, prm.hY i = prm.rpY.hM (finToClog i))
    (A₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓm)) ℤ) (hA00 : A₀ 0 0 = 0)
    (hAlt : ∀ i j, |A₀ i j| < (2 : ℤ) ^ 14) :
    (alg8LayerAdv 65537 prm 2 1 (alg8CE_valsY A₀) (alg8CE_a₁ A₀) (alg8CE_b₁ ℓn ℓm)
      (alg8CE_y₀ A₀) (alg8CE_a₂ A₀) (alg8CE_b₂ ℓn ℓm)).Complete World.plain
      (fun P_A A_int => alg8LayerInRel 65537 prm P_A A_int ∧ A_int = A₀)
      (fun out wit => wit.aInt = A₀ ∧
        out.pB = matrixCommit prm.g (matrixIntCast 65537 (matrixReLU A₀)) +
          (1 : ZMod 65537) • prm.hY 0) 0 := by
  subst hℓn hℓm
  let Y₀ : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℤ := Matrix.of fun i j => |A₀ i j|
  have hY00 : (matrixFlatFun Y₀ 0).toNat = 0 := by
    have hidx : (matrixSumBoolEquiv 1 1).symm 0 = fun _ => false := by decide
    simp only [Y₀, matrixFlatFun_apply, Matrix.of_apply, hidx]
    change (|A₀ 0 0|).toNat = 0
    simp [hA00]
  have hy0_zero : (alg8CE_y₀ A₀ ∘ (matrixBoolEquiv 1 1).symm) 0 = 0 := by
    rw [Function.comp_apply]
    change matrixFlatFun (matrixIntCast 65537 Y₀) 0 = 0
    rw [matrixFlatFun_intCast, matrixFlatFun_apply]
    have hidx : (matrixSumBoolEquiv 1 1).symm 0 = fun _ => false := by decide
    simp only [Y₀, Matrix.of_apply, hidx]
    change ((|A₀ 0 0| : ℤ) : ZMod 65537) = 0
    simp [hA00]
  have hvalsY_lt : ∀ j, alg8CE_valsY A₀ j < 2 ^ 14 := fun j => by
    have hnn : 0 ≤ matrixFlatFun Y₀ j := by
      simp only [Y₀, matrixFlatFun_apply, Matrix.of_apply]; exact abs_nonneg _
    have hlt := hAlt
      (bitsToFin 1 ((matrixSumBoolEquiv 1 1).symm j ∘ Sum.inl))
      (bitsToFin 1 ((matrixSumBoolEquiv 1 1).symm j ∘ Sum.inr))
    have hcast : ((matrixFlatFun Y₀ j).toNat : ℤ) < (2 : ℤ) ^ 14 := by
      rw [Int.toNat_of_nonneg hnn]
      simpa only [Y₀, matrixFlatFun_apply, Matrix.of_apply] using hlt
    exact_mod_cast hcast
  have hf0 : finToClog (0 : Fin (2 ^ (1 + 1))) = 0 := Fin.ext rfl
  have hf1 : finToClog (1 : Fin (2 ^ (1 + 1))) ≠ 0 := by decide
  have hf2 : finToClog (2 : Fin (2 ^ (1 + 1))) ≠ 0 := by decide
  have hf3 : finToClog (3 : Fin (2 ^ (1 + 1))) ≠ 0 := by decide
  have h10 : (1 : Fin (2 ^ (1 + 1))) ≠ 0 := by decide
  have h20 : (2 : Fin (2 ^ (1 + 1))) ≠ 0 := by decide
  have h30 : (3 : Fin (2 ^ (1 + 1))) ≠ 0 := by decide
  have h0z : ∀ z : ZMod 65537, zPowVec z (0 : Fin (2 ^ (1 + 1))) = 1 := fun z => by
    rw [show zPowVec z (0 : Fin (2 ^ (1 + 1))) = z ^ 0 from rfl, pow_zero]
  refine alg8LayerAdv_complete 65537 prm A₀ 2 1 (by norm_num) (alg8CE_valsY A₀) rfl hvalsY_lt
    (alg8CE_a₁ A₀) (alg8CE_b₁ 1 1) (alg8CE_a₂ A₀) (alg8CE_b₂ 1 1)
    (fun z => ⟨?_, ?_⟩) (fun z => ⟨?_, ?_⟩)
  · have hflat : matrixFlatFun (matrixIntCast 65537 Y₀) =
        fun j => (alg8CE_valsY A₀ j : ZMod 65537) := by
      funext j
      simp only [alg8CE_valsY, Y₀, matrixFlatFun_apply, matrixIntCast_entry, Matrix.of_apply]
      rw [← Int.cast_natCast (R := ZMod 65537), Int.toNat_of_nonneg (abs_nonneg _)]
    have hflat' : matrixFlatFun (matrixIntCast 65537 (Matrix.of fun i j => |A₀ i j|)) =
        fun j => (alg8CE_valsY A₀ j : ZMod 65537) := hflat
    have ha0 : (alg8CE_valsY A₀ 0 : ZMod 65537) = 0 := by
      dsimp only [alg8CE_valsY]
      rw [show (Matrix.of fun i k => |A₀ i k|) = Y₀ from rfl, hY00, Nat.cast_zero]
    rw [matrixCommit_def, hflat', pedersenVecCommit_def, vectorCommit_def, vectorCommit_def,
      vectorCommit_def, vectorCommit_def]
    rw [sum_pow2_four, sum_pow2_four, sum_clog4, sum_clog4]
    simp only [Function.comp_apply, finClogPow_finToClog, finClogPow_zero, hf0, hf1, hf2, hf3,
      alg8CE_a₁, alg8CE_b₁, ↓reduceIte, h0z, ha0, zero_smul, zero_add]
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      show prm.rpY.hM 0 = prm.hY 0 from by simpa only [hf0] using (hshared 0).symm,
      show prm.rpY.hM (finToClog 1) = prm.hY 1 from (hshared 1).symm,
      show prm.rpY.hM (finToClog 2) = prm.hY 2 from (hshared 2).symm,
      show prm.rpY.hM (finToClog 3) = prm.hY 3 from (hshared 3).symm,
      show prm.rpY.gM (finToClog 1) = prm.g 1 from rfl,
      show prm.rpY.gM (finToClog 2) = prm.g 2 from rfl,
      show prm.rpY.gM (finToClog 3) = prm.g 3 from rfl]
    ring
  · simp only [rangeQ_def, vecInner_def]
    rw [sum_pow2_four, sum_clog4]
    have ha0 : (alg8CE_valsY A₀ 0 : ZMod 65537) = 0 := by
      dsimp only [alg8CE_valsY]
      rw [show (Matrix.of fun i k => |A₀ i k|) = Y₀ from rfl, hY00, Nat.cast_zero]
    simp only [finClogPow_finToClog, finClogPow_zero, hf0, hf1, hf2, hf3, alg8CE_a₁, alg8CE_b₁,
      ↓reduceIte, h0z, ha0, zero_add, one_mul]
    ring
  · have hy_eq : matrixFlatFun (matrixIntCast 65537 Y₀) =
        alg8CE_y₀ A₀ ∘ (matrixBoolEquiv 1 1).symm :=
      (matrixVecFunc_comp_symm (matrixIntCast 65537 Y₀)).symm
    change (polyCommitOpenP (matrixCommit prm.g (matrixIntCast 65537 Y₀) +
        (2 : ZMod 65537) • prm.hY 0) prm.hY (mleBasisVec z ∘ (matrixBoolEquiv 1 1).symm)) =
      pedersenVecCommit prm.toReLU.gY prm.toReLU.hY (alg8CE_a₂ A₀ z) (alg8CE_b₂ 1 1 z)
    rw [polyCommitOpenP_def, pedersenVecCommit_def, Alg8Params.toReLU_def, matrixCommit_def,
      hy_eq, vectorCommit_def, vectorCommit_def, vectorCommit_def, vectorCommit_def]
    rw [sum_pow2_four, sum_pow2_four, sum_pow2_four, sum_pow2_four]
    simp only [Function.comp_apply, alg8CE_a₂, alg8CE_b₂, h10, h20, h30, ↓reduceIte]
    have hy0 : (alg8CE_y₀ A₀ ∘ (matrixBoolEquiv 1 1).symm) 0 = 0 := hy0_zero
    simp only [Function.comp_apply] at hy0
    rw [hy0, zero_smul, zero_add]
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · rw [polyCommit_eval_eq_inner]
    change vecInner (alg8CE_y₀ A₀) (mleBasisVec z) = vecInner (alg8CE_a₂ A₀ z) (alg8CE_b₂ 1 1 z)
    rw [← vecInner_equiv (matrixBoolEquiv 1 1).symm]
    simp only [vecInner_def]
    rw [sum_pow2_four, sum_pow2_four]
    simp only [Function.comp_apply, alg8CE_a₂, alg8CE_b₂, h10, h20, h30, ↓reduceIte]
    have hy0 : (alg8CE_y₀ A₀ ∘ (matrixBoolEquiv 1 1).symm) 0 = 0 := hy0_zero
    simp only [Function.comp_apply] at hy0
    rw [hy0, zero_mul, zero_add, zero_mul, zero_add]

private noncomputable def alg8CE_prm : Alg8Params 1 1 14 (Fin 141 → ZMod 65537) :=
  let gM : Fin (2 ^ Nat.clog 2 4) → Fin 141 → ZMod 65537 := basisSlice (ZMod 65537) 0 4 (by decide)
  let hA : Fin 4 → Fin 141 → ZMod 65537 := basisSlice (ZMod 65537) 4 4 (by decide)
  let hY : Fin (2 ^ Nat.clog 2 4) → Fin 141 → ZMod 65537 := basisSlice (ZMod 65537) 8 4 (by decide)
  let gMN : Fin (2 ^ Nat.clog 2 (4 * 14)) → Fin 141 → ZMod 65537 :=
    basisSlice (ZMod 65537) 12 64 (by decide)
  let hMN : Fin (2 ^ Nat.clog 2 (4 * 14)) → Fin 141 → ZMod 65537 :=
    basisSlice (ZMod 65537) 76 64 (by decide)
  let u : Fin 141 → ZMod 65537 := Pi.single ⟨140, by decide⟩ 1
  ⟨hA, hY, u, ⟨gM, hY, gMN, hMN, u⟩⟩

private def alg8CE_A : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℤ := !![0, -10; 5, -3]

private theorem alg8CE_nospan :
    let P_target := matrixCommit alg8CE_prm.g (matrixIntCast 65537 (matrixReLU alg8CE_A)) +
      (1 : ZMod 65537) • alg8CE_prm.hY 0
    ∀ b' : Fin 4 → ZMod 65537, P_target ≠ vectorCommit alg8CE_prm.g b' := by
  have : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  intro P_target b'
  have hg : alg8CE_prm.g = basisSlice (ZMod 65537) 0 4 (by decide) := by funext i; rfl
  have hhy0 : alg8CE_prm.hY 0 = Pi.single ⟨8, by decide⟩ (1 : ZMod 65537) := rfl
  dsimp only [P_target]
  rw [hg, hhy0]
  exact not_in_span_of_basis_add_single 0 4 8 (by decide) (by decide) (Or.inr (by decide))
    (matrixCommit alg8CE_prm.g (matrixIntCast 65537 (matrixReLU alg8CE_A)))
    (fun j hj => by
      rw [matrixCommit_def, vectorCommit_def]
      exact vectorCommit_basisSlice_out 0 4 (by decide) _ j (Or.inr (by omega)))
    1 one_ne_zero b'

private theorem alg8CE_dlog_and_inj :
    NoNonTrivialDLogRel (ZMod 65537) alg8CE_prm.g alg8CE_prm.hA alg8CE_prm.u ∧
    NoNonTrivialDLogRel (ZMod 65537) alg8CE_prm.g alg8CE_prm.hY alg8CE_prm.u ∧
    NoNonTrivialDLogRel (ZMod 65537) alg8CE_prm.rpY.gM alg8CE_prm.rpY.hM alg8CE_prm.rpY.u ∧
    NoNonTrivialDLogRel (ZMod 65537) alg8CE_prm.rpY.gMN alg8CE_prm.rpY.hMN alg8CE_prm.rpY.u ∧
    alg8CE_prm.NonCompressingInjective 65537 :=
  ⟨noNonTrivialDLogRel_basisSlice 0 4 4 140 (by decide) (by decide) (by decide)
      (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide)),
    noNonTrivialDLogRel_basisSlice 0 8 4 140 (by decide) (by decide) (by decide)
      (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide)),
    noNonTrivialDLogRel_basisSlice 0 8 4 140 (by decide) (by decide) (by decide)
      (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide)),
    noNonTrivialDLogRel_basisSlice 12 76 64 140 (by decide) (by decide) (by decide)
      (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide)),
    ⟨basisSlice_injective 0 4 (by decide),
      pedersen_basisSlice_injective 12 76 64 (by decide) (by decide) (Or.inl (by decide))⟩⟩

/-- **Algorithm 8 layer probability-1 zero-DLog forgery**: on `G = Fin 141 → ZMod 65537`
satisfying `NoNonTrivialDLogRel` on every component generator family and
`prm.NonCompressingInjective 65537` (with shared `hY = rpY.hM ∘ finToClog`), an adversarial
prover on `P_A` convinces `alg8LayerReduction` with **probability `1`** to output
`out.pB ∉ span(prm.g)`. -/
theorem alg8_layer_zero_dlog_forgery_prob1 :
    ∃ (_ : Fact (Nat.Prime 65537)) (prm : Alg8Params 1 1 14 (Fin 141 → ZMod 65537))
      (A_int : Matrix (Fin 2) (Fin 2) ℤ) (P_A : Fin 141 → ZMod 65537),
      NoNonTrivialDLogRel (ZMod 65537) prm.g prm.hA prm.u ∧
      NoNonTrivialDLogRel (ZMod 65537) prm.g prm.hY prm.u ∧
      NoNonTrivialDLogRel (ZMod 65537) prm.rpY.gM prm.rpY.hM prm.rpY.u ∧
      NoNonTrivialDLogRel (ZMod 65537) prm.rpY.gMN prm.rpY.hMN prm.rpY.u ∧
      prm.NonCompressingInjective 65537 ∧
      alg8LayerInRel 65537 prm P_A A_int ∧
      ∃ (α : Type) (P_adv : Cslib.ProbOracleComp Cslib.OracleSpec.empty
        (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
          (alg8LayerSpec 1 1 14 65537 (Fin 141 → ZMod 65537)) α)),
      (World.plain.eval ((alg8LayerReduction 65537 prm).verifier.execute
        P_A P_adv)).toOuterMeasure
          {r | ∃ out, r.output = some out ∧
            out.pB ≠ matrixCommit prm.g (matrixIntCast 65537 (matrixReLU A_int)) ∧
            ∀ b' : Fin 4 → ZMod 65537, out.pB ≠ vectorCommit prm.g b'} = 1 := by
  have hp : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  let P_A := matrixCommit alg8CE_prm.g (matrixIntCast 65537 alg8CE_A)
  have hsym : ∀ i j, alg8CE_A i j ∈ symmetricResidueSet 65537 := fun i j => by
    rw [mem_symmetricResidueSet_iff]; fin_cases i <;> fin_cases j <;> decide
  have hlt : ∀ i j, |alg8CE_A i j| < (2 : ℤ) ^ 14 := fun i j => by
    fin_cases i <;> fin_cases j <;> decide
  let R_adv := alg8LayerAdv 65537 alg8CE_prm 2 1 (alg8CE_valsY alg8CE_A) (alg8CE_a₁ alg8CE_A)
    (alg8CE_b₁ 1 1) (alg8CE_y₀ alg8CE_A) (alg8CE_a₂ alg8CE_A) (alg8CE_b₂ 1 1)
  have hcomp := alg8_shared_layerAdv_complete rfl rfl hp alg8CE_prm (fun _ => rfl) alg8CE_A
    (by decide) hlt
  have hdl := alg8CE_dlog_and_inj
  refine ⟨hp, alg8CE_prm, alg8CE_A, P_A,
    hdl.1, hdl.2.1, hdl.2.2.1, hdl.2.2.2.1, hdl.2.2.2.2,
    ⟨rfl, hsym, hlt⟩, _, R_adv.prover P_A alg8CE_A, ?_⟩
  exact toOuterMeasure_eq_one_of_complete_zero R_adv
    (fun P_A' A' => alg8LayerInRel 65537 alg8CE_prm P_A' A' ∧ A' = alg8CE_A) _
    hcomp (alg8LayerReduction 65537 alg8CE_prm).verifier
    (alg8LayerAdv_verifier_eq 65537 alg8CE_prm 2 1 (alg8CE_valsY alg8CE_A) (alg8CE_a₁ alg8CE_A)
      (alg8CE_b₁ 1 1) (alg8CE_y₀ alg8CE_A) (alg8CE_a₂ alg8CE_A) (alg8CE_b₂ 1 1))
    P_A alg8CE_A ⟨⟨rfl, hsym, hlt⟩, rfl⟩ _
    fun out _ ⟨_, hPB⟩ => ⟨fun heq => alg8CE_nospan _ (hPB.symm.trans heq),
      fun b' heq => alg8CE_nospan b' (hPB.symm.trans heq)⟩

/-- **Full Algorithm 8 probability-1 zero-DLog forgery**: prepending honest `alg8InitSend`
to `alg8_layer_zero_dlog_forgery_prob1` yields a forged `out.pB ∉ span(prm.g)` with
probability `1`. -/
theorem alg8_zero_dlog_forgery_prob1 :
    ∃ (_ : Fact (Nat.Prime 65537)) (prm : Alg8Params 1 1 14 (Fin 141 → ZMod 65537))
      (A_int : Matrix (Fin 2) (Fin 2) ℤ),
      NoNonTrivialDLogRel (ZMod 65537) prm.g prm.hA prm.u ∧
      NoNonTrivialDLogRel (ZMod 65537) prm.g prm.hY prm.u ∧
      NoNonTrivialDLogRel (ZMod 65537) prm.rpY.gM prm.rpY.hM prm.rpY.u ∧
      NoNonTrivialDLogRel (ZMod 65537) prm.rpY.gMN prm.rpY.hMN prm.rpY.u ∧
      prm.NonCompressingInjective 65537 ∧
      (∀ i j, A_int i j ∈ symmetricResidueSet 65537) ∧
      (∀ i j, |A_int i j| < (2 : ℤ) ^ 14) ∧
      ∃ (α : Type) (P_adv : Cslib.ProbOracleComp Cslib.OracleSpec.empty
        (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
          (algorithm8Spec 1 1 14 65537 (Fin 141 → ZMod 65537)) α)),
      (World.plain.eval ((algorithm8Reduction 65537 prm).verifier.execute
        () P_adv)).toOuterMeasure
          {r | ∃ out, r.output = some out ∧
            out.pB ≠ matrixCommit prm.g (matrixIntCast 65537 (matrixReLU A_int)) ∧
            ∀ b' : Fin 4 → ZMod 65537, out.pB ≠ vectorCommit prm.g b'} = 1 := by
  have hp : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  have hsym : ∀ i j, alg8CE_A i j ∈ symmetricResidueSet 65537 := fun i j => by
    rw [mem_symmetricResidueSet_iff]; fin_cases i <;> fin_cases j <;> decide
  have hlt : ∀ i j, |alg8CE_A i j| < (2 : ℤ) ^ 14 := fun i j => by
    fin_cases i <;> fin_cases j <;> decide
  let R_full := alg8FullAdv 65537 alg8CE_prm 2 1 (alg8CE_valsY alg8CE_A) (alg8CE_a₁ alg8CE_A)
    (alg8CE_b₁ 1 1) (alg8CE_y₀ alg8CE_A) (alg8CE_a₂ alg8CE_A) (alg8CE_b₂ 1 1)
  have hinit := alg8InitSend_complete_fixed 65537 alg8CE_prm alg8CE_A
  have hlayer := alg8_shared_layerAdv_complete rfl rfl hp alg8CE_prm (fun _ => rfl) alg8CE_A
    (by decide) hlt
  have hcomp : R_full.Complete World.plain
      (fun _ A => ((∀ i j, A i j ∈ symmetricResidueSet 65537) ∧
        (∀ i j, |A i j| < (2 : ℤ) ^ 14)) ∧ A = alg8CE_A)
      (fun out wit => wit.aInt = alg8CE_A ∧
        out.pB = matrixCommit alg8CE_prm.g (matrixIntCast 65537 (matrixReLU alg8CE_A)) +
          (1 : ZMod 65537) • alg8CE_prm.hY 0) 0 := by
    dsimp only [R_full]; rw [alg8FullAdv_def]
    simpa only [zero_add] using (hinit.append hlayer)
  have hdl := alg8CE_dlog_and_inj
  refine ⟨hp, alg8CE_prm, alg8CE_A,
    hdl.1, hdl.2.1, hdl.2.2.1, hdl.2.2.2.1, hdl.2.2.2.2,
    hsym, hlt, _, R_full.prover () alg8CE_A, ?_⟩
  exact toOuterMeasure_eq_one_of_complete_zero R_full _ _ hcomp
    (algorithm8Reduction 65537 alg8CE_prm).verifier
    (alg8FullAdv_verifier_eq 65537 alg8CE_prm 2 1 (alg8CE_valsY alg8CE_A) (alg8CE_a₁ alg8CE_A)
      (alg8CE_b₁ 1 1) (alg8CE_y₀ alg8CE_A) (alg8CE_a₂ alg8CE_A) (alg8CE_b₂ 1 1))
    () alg8CE_A ⟨⟨hsym, hlt⟩, rfl⟩ _
    fun out _ ⟨_, hPB⟩ => ⟨fun heq => alg8CE_nospan _ (hPB.symm.trans heq),
      fun b' heq => alg8CE_nospan b' (hPB.symm.trans heq)⟩

/-! ### Refutation 5: FixedPointNetwork Probability-1 Zero-DLog Forgery -/

/-- Every layer parameter tuple inside a `NetworkParams` satisfies `NoNonTrivialDLogRel`
for all of its internal Pedersen generator families. -/
@[expose] def NetworkParams.DLogRelFree {t s r batch : ℕ} (p : ℕ) {G : Type}
    [AddCommGroup G] [Module (ZMod p) G] :
    ∀ {d_in d_out : ℕ} {net : FixedPointNetwork t s batch d_in d_out}
      {g_in : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → G}
      {g_out : Fin (2 ^ (Nat.clog 2 d_out + Nat.clog 2 batch)) → G},
      NetworkParams t s r batch net g_in g_out → Prop
  | _, _, _, _, _, .nil _ => True
  | _, _, _, _, _, .consMatMul prm restPrms =>
      NoNonTrivialDLogRel (ZMod p) prm.gA prm.hA prm.u ∧
      NoNonTrivialDLogRel (ZMod p) prm.gB prm.hB prm.u ∧
      NoNonTrivialDLogRel (ZMod p) prm.gC prm.hC prm.u ∧
      NoNonTrivialDLogRel (ZMod p) prm.rpE.gM prm.rpE.hM prm.rpE.u ∧
      NoNonTrivialDLogRel (ZMod p) prm.rpE.gMN prm.rpE.hMN prm.rpE.u ∧
      NoNonTrivialDLogRel (ZMod p) prm.rpC'.gM prm.rpC'.hM prm.rpC'.u ∧
      NoNonTrivialDLogRel (ZMod p) prm.rpC'.gMN prm.rpC'.hMN prm.rpC'.u ∧
      restPrms.DLogRelFree p
  | _, _, _, _, _, .consReLU prm restPrms =>
      NoNonTrivialDLogRel (ZMod p) prm.g prm.hA prm.u ∧
      NoNonTrivialDLogRel (ZMod p) prm.g prm.hY prm.u ∧
      NoNonTrivialDLogRel (ZMod p) prm.rpY.gM prm.rpY.hM prm.rpY.u ∧
      NoNonTrivialDLogRel (ZMod p) prm.rpY.gMN prm.rpY.hMN prm.rpY.u ∧
      restPrms.DLogRelFree p

private noncomputable def netCE_prm1 :
    Alg1Params (Nat.clog 2 2) (Nat.clog 2 2) (Nat.clog 2 2) 8 6 (Fin 294 → ZMod 65537) :=
  let gA : Fin 4 → Fin 294 → ZMod 65537 := basisSlice (ZMod 65537) 0 4 (by decide)
  let hA : Fin 4 → Fin 294 → ZMod 65537 := basisSlice (ZMod 65537) 4 4 (by decide)
  let gB : Fin 4 → Fin 294 → ZMod 65537 := basisSlice (ZMod 65537) 8 4 (by decide)
  let hB : Fin 4 → Fin 294 → ZMod 65537 := basisSlice (ZMod 65537) 12 4 (by decide)
  let gC : Fin 4 → Fin 294 → ZMod 65537 := basisSlice (ZMod 65537) 16 4 (by decide)
  let hC : Fin 4 → Fin 294 → ZMod 65537 := basisSlice (ZMod 65537) 20 4 (by decide)
  let hM : Fin (2 ^ Nat.clog 2 4) → Fin 294 → ZMod 65537 :=
    basisSlice (ZMod 65537) 24 4 (by decide)
  let gMNE : Fin (2 ^ Nat.clog 2 (4 * 8)) → Fin 294 → ZMod 65537 :=
    basisSlice (ZMod 65537) 28 32 (by decide)
  let hMNE : Fin (2 ^ Nat.clog 2 (4 * 8)) → Fin 294 → ZMod 65537 :=
    basisSlice (ZMod 65537) 60 32 (by decide)
  let gMNC' : Fin (2 ^ Nat.clog 2 (4 * 8)) → Fin 294 → ZMod 65537 :=
    basisSlice (ZMod 65537) 92 32 (by decide)
  let hMNC' : Fin (2 ^ Nat.clog 2 (4 * 8)) → Fin 294 → ZMod 65537 :=
    basisSlice (ZMod 65537) 124 32 (by decide)
  let u₁ : Fin 294 → ZMod 65537 := Pi.single ⟨156, by decide⟩ 1
  ⟨gA, hA, gB, hB, hC, u₁, ⟨gC, hM, gMNE, hMNE, u₁⟩, ⟨gC, hM, gMNC', hMNC', u₁⟩, rfl⟩

private def netCE_W : Matrix (Fin 2) (Fin 2) ℤ := !![50, -50; 25, -100]

private def netCE_X : Matrix (Fin 2) (Fin 2) ℤ := !![20, -10; 20, 40]

/-- **Modular `FixedPointNetwork` probability-1 zero-DLog forgery**: for the 2-layer network
`net = .consMatMul W (.consReLU .nil)` (`W = !![50, -50; 25, -100]`,
`X_in = !![20, -10; 20, 40]`) over `G = Fin 294 → ZMod 65537` satisfying
`prms.DLogRelFree` (zero DLog relations across all layer parameters),
`prms.NonCompressingInjective 65537`, and `HonestNetworkInRange 6 8 65537 14 2 net X_in`, an
explicit adversarial prover convinces `networkReduction` with **probability `1`** to output a
forged final commitment `P_out ∉ span(g_out)`. -/
theorem network_zero_dlog_forgery_prob1 :
    ∃ (_ : Fact (Nat.Prime 65537))
      (W X_in : Matrix (Fin 2) (Fin 2) ℤ)
      (g_in g_out : Fin (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) → Fin 294 → ZMod 65537)
      (prms : NetworkParams 6 8 14 2
        (.consMatMul (t := 6) (s := 8) W (.consReLU .nil)) g_in g_out),
      let net : FixedPointNetwork 6 8 2 2 2 := .consMatMul W (.consReLU .nil)
      prms.DLogRelFree 65537 ∧
      prms.NonCompressingInjective 65537 ∧
      HonestNetworkInRange 6 8 65537 14 2 net X_in ∧
      ∃ (α : Type) (P_adv : Cslib.ProbOracleComp Cslib.OracleSpec.empty
        (ProverStrategy (Cslib.ProbOracleComp Cslib.OracleSpec.empty)
          (networkSpec 6 8 65537 14 2 net (G := Fin 294 → ZMod 65537)) α)),
      (World.plain.eval ((networkReduction (p := 65537) prms).verifier.execute
        () P_adv)).toOuterMeasure
          {r | ∃ P_out, r.output = some P_out ∧
            P_out ≠ matrixCommit g_out
              (matrixIntCast 65537 (padMatrix (evalNetwork net X_in))) ∧
            ∀ y' : Fin (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) → ZMod 65537,
              P_out ≠ vectorCommit g_out y'} = 1 := by
  have hp : Fact (Nat.Prime 65537) := ⟨by norm_num⟩
  let hA₂ : Fin (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) → Fin 294 → ZMod 65537 :=
    basisSlice (ZMod 65537) 157 4 (by decide)
  let hY₂ : Fin (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) → Fin 294 → ZMod 65537 :=
    basisSlice (ZMod 65537) 161 4 (by decide)
  let rpY_hM : Fin (2 ^ Nat.clog 2 (2 ^ (Nat.clog 2 2 + Nat.clog 2 2))) →
      Fin 294 → ZMod 65537 := hY₂
  let rpY_gMN : Fin (2 ^ Nat.clog 2 (2 ^ (Nat.clog 2 2 + Nat.clog 2 2) * 14)) →
      Fin 294 → ZMod 65537 :=
    basisSlice (ZMod 65537) 165 64 (by decide)
  let rpY_hMN : Fin (2 ^ Nat.clog 2 (2 ^ (Nat.clog 2 2 + Nat.clog 2 2) * 14)) →
      Fin 294 → ZMod 65537 :=
    basisSlice (ZMod 65537) 229 64 (by decide)
  let u₂ : Fin 294 → ZMod 65537 := Pi.single ⟨293, by decide⟩ 1
  let prm₂ : Alg8Params (Nat.clog 2 2) (Nat.clog 2 2) 14 (Fin 294 → ZMod 65537) :=
    ⟨hA₂, hY₂, u₂, ⟨netCE_prm1.rpE.gM, rpY_hM, rpY_gMN, rpY_hMN, u₂⟩⟩
  let prms : NetworkParams 6 8 14 2 (.consMatMul netCE_W (.consReLU .nil))
      netCE_prm1.gB netCE_prm1.gC :=
    NetworkParams.consMatMul netCE_prm1 (NetworkParams.consReLU prm₂ (.nil prm₂.g))
  have hfp : ∀ i j, IsFixedPoint 6 8 ((netCE_W * netCE_X) i j) := fun i j => by
    rw [isFixedPoint_iff]; fin_cases i <;> fin_cases j <;> decide
  let A_mid : Matrix (Fin 2) (Fin 2) ℤ := matrixRoundOp 8 (netCE_W * netCE_X)
  let A_mid_pad : Matrix (Fin (2 ^ Nat.clog 2 2)) (Fin (2 ^ Nat.clog 2 2)) ℤ := padMatrix A_mid
  have hsym : ∀ i j, A_mid i j ∈ symmetricResidueSet 65537 := fun i j => by
    rw [mem_symmetricResidueSet_iff]; fin_cases i <;> fin_cases j <;> decide
  have hlt : ∀ i j, |A_mid i j| < (2 : ℤ) ^ 14 := fun i j => by
    fin_cases i <;> fin_cases j <;> decide
  have hsym_pad : ∀ i j, A_mid_pad i j ∈ symmetricResidueSet 65537 :=
    padMatrix_mem_symmetricResidueSet hsym
  have hlt_pad : ∀ i j, |A_mid_pad i j| < (2 : ℤ) ^ 14 := padMatrix_abs_lt hlt
  have hA00 : A_mid_pad 0 0 = 0 := by decide
  let netCE : FixedPointNetwork 6 8 2 2 2 := .consMatMul netCE_W (.consReLU .nil)
  have hhon : HonestNetworkInRange 6 8 65537 14 2 netCE netCE_X :=
    ⟨hfp, hsym, hlt, trivial⟩
  let R_adv := networkTwoLayerAdv (t := 6) (s := 8) (p := 65537) (r := 14) (batch := 2)
    netCE_W netCE_prm1 hA₂ hY₂ u₂ rpY_hM rpY_gMN rpY_hMN 2 1 (alg8CE_valsY A_mid_pad)
    (alg8CE_a₁ A_mid_pad) (alg8CE_b₁ (Nat.clog 2 2) (Nat.clog 2 2)) (alg8CE_y₀ A_mid_pad)
    (alg8CE_a₂ A_mid_pad) (alg8CE_b₂ (Nat.clog 2 2) (Nat.clog 2 2))
  have hinit := networkInitSend_complete_fixed (batch := 2) (d_in := 2) 65537 netCE_prm1.gB netCE_X
  have hmat : (matMulStepReduction (s := 8) (t := 6) (batch := 2)
      65537 netCE_W netCE_prm1).Complete World.plain
      (fun P_in X_pad =>
        P_in = matrixCommit netCE_prm1.gB (matrixIntCast 65537 (padMatrix netCE_X)) ∧
        X_pad = padMatrix netCE_X)
      (fun P_mid X_mid_pad =>
        P_mid = matrixCommit prm₂.g (matrixIntCast 65537 (padMatrix A_mid)) ∧
        X_mid_pad = padMatrix A_mid) 0 := by
    refine netMapIO_complete ?_ ?_
      (alg1LayerReduction_complete_fixed 65537 (by decide) netCE_prm1
        ⟨padMatrix netCE_W, padMatrix netCE_X⟩)
    · intro P_in X_pad ⟨hP, hX⟩
      refine ⟨⟨rfl, by rw [← hX] at hP; exact hP, ?_⟩,
        congrArg (Alg1Wit.mk (padMatrix netCE_W)) hX⟩
      rw [hX, ← padMatrix_mul]; exact isFixedPoint_padMatrix hfp
    · intro out wit ⟨hout, hA, hB⟩
      dsimp only at hA hB
      have hpadM : padMatrix (netCE_W * netCE_X) = padMatrix netCE_W * padMatrix netCE_X :=
        padMatrix_mul netCE_W netCE_X
      have hpadR : padMatrix A_mid = matrixRoundOp 8 (padMatrix (netCE_W * netCE_X)) :=
        padMatrix_roundOp (by decide) (netCE_W * netCE_X)
      refine ⟨?_, ?_⟩
      · rw [hout.2.2.2.1, hout.2.2.2.2.1, hA, hB, ← hpadM, ← hpadR]; rfl
      · rw [hout.2.2.2.2.1, hA, hB, ← hpadM, ← hpadR]
  have hrelu_layer := alg8_shared_layerAdv_complete (ℓn := Nat.clog 2 2) (ℓm := Nat.clog 2 2)
    (by decide) (by decide) hp prm₂ (fun _ => rfl) A_mid_pad hA00 hlt_pad
  have hrelu : (reluStepAdv (batch := 2) 65537 prm₂ 2 1 (alg8CE_valsY A_mid_pad)
      (alg8CE_a₁ A_mid_pad) (alg8CE_b₁ (Nat.clog 2 2) (Nat.clog 2 2)) (alg8CE_y₀ A_mid_pad)
      (alg8CE_a₂ A_mid_pad) (alg8CE_b₂ (Nat.clog 2 2) (Nat.clog 2 2))).Complete World.plain
      (fun P_mid X_mid_pad =>
        P_mid = matrixCommit prm₂.g (matrixIntCast 65537 (padMatrix A_mid)) ∧
        X_mid_pad = padMatrix A_mid)
      (fun P_out _ =>
        P_out = matrixCommit netCE_prm1.gC
          (matrixIntCast 65537 (padMatrix (evalNetwork netCE netCE_X))) +
          (1 : ZMod 65537) • prm₂.hY 0) 0 := by
    refine netMapIO_complete ?_ ?_ hrelu_layer
    · intro P_mid X_mid ⟨hP, hX⟩
      dsimp only [id_eq]
      subst hX
      exact ⟨⟨hP, hsym_pad, hlt_pad⟩, rfl⟩
    · intro out wit ⟨_, hPB⟩
      dsimp only [netCE]
      rw [evalNetwork_consMatMul, evalNetwork_consReLU, evalNetwork_nil]
      dsimp only [A_mid_pad, A_mid] at hPB
      rw [padMatrix_relu]
      simpa only [show netCE_prm1.gC = prm₂.g from rfl] using hPB
  have hnil : (pureCheckReduction (id : (Fin 294 → ZMod 65537) → _)
      (id : Matrix (Fin (2 ^ Nat.clog 2 2)) (Fin (2 ^ Nat.clog 2 2)) ℤ → _)
      (fun _ => true)).Complete World.plain
      (fun P_out _ =>
        P_out = matrixCommit netCE_prm1.gC
          (matrixIntCast 65537 (padMatrix (evalNetwork netCE netCE_X))) +
          (1 : ZMod 65537) • prm₂.hY 0)
      (fun P_out _ =>
        P_out = matrixCommit netCE_prm1.gC
          (matrixIntCast 65537 (padMatrix (evalNetwork netCE netCE_X))) +
          (1 : ZMod 65537) • prm₂.hY 0) 0 :=
    pureCheckReduction_complete fun _ _ h => ⟨rfl, h⟩
  have hcomp : R_adv.Complete World.plain (fun _ X => X = netCE_X)
      (fun P_out _ =>
        P_out = matrixCommit netCE_prm1.gC
          (matrixIntCast 65537 (padMatrix (evalNetwork netCE netCE_X))) +
          (1 : ZMod 65537) • prm₂.hY 0) 0 := by
    dsimp only [R_adv]
    dsimp only [prm₂] at hrelu
    rw [networkTwoLayerAdv_def]
    simpa only [zero_add] using (hinit.append (hmat.append (hrelu.append hnil)))
  have hP_nospan : ∀ y' : Fin (2 ^ (Nat.clog 2 2 + Nat.clog 2 2)) → ZMod 65537,
      matrixCommit netCE_prm1.gC
        (matrixIntCast 65537 (padMatrix (evalNetwork netCE netCE_X))) +
        (1 : ZMod 65537) • prm₂.hY 0 ≠ vectorCommit netCE_prm1.gC y' := by
    intro y' heq
    have hc := congrArg (fun v : Fin 294 → ZMod 65537 => v ⟨161, by decide⟩) heq
    have hgc0 : ∀ i, netCE_prm1.gC i ⟨161, by decide⟩ = 0 := fun i => by
      fin_cases i <;> rfl
    have hhy0 : prm₂.hY 0 ⟨161, by decide⟩ = 1 := rfl
    simp only [matrixCommit_def, vectorCommit_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, hgc0, mul_zero, Finset.sum_const_zero, zero_add, hhy0, mul_one] at hc
    exact one_ne_zero hc
  have hdl : prms.DLogRelFree 65537 := by
    refine ⟨alg1BasisDLog01 (by decide), alg1BasisDLog23 (by decide), alg1BasisDLog45 (by decide),
      noNonTrivialDLogRel_basisSlice 16 24 4 156 (by decide) (by decide) (by decide)
        (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide)),
      noNonTrivialDLogRel_basisSlice 28 60 32 156 (by decide) (by decide) (by decide)
        (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide)),
      noNonTrivialDLogRel_basisSlice 16 24 4 156 (by decide) (by decide) (by decide)
        (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide)),
      noNonTrivialDLogRel_basisSlice 92 124 32 156 (by decide) (by decide) (by decide)
        (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide)),
      noNonTrivialDLogRel_basisSlice 16 157 4 293 (by decide) (by decide) (by decide)
        (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide)),
      noNonTrivialDLogRel_basisSlice 16 161 4 293 (by decide) (by decide) (by decide)
        (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide)),
      noNonTrivialDLogRel_basisSlice 16 161 4 293 (by decide) (by decide) (by decide)
        (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide)),
      noNonTrivialDLogRel_basisSlice 165 229 64 293 (by decide) (by decide) (by decide)
        (Or.inl (by decide)) (Or.inr (by decide)) (Or.inr (by decide)),
      trivial⟩
  refine ⟨hp, netCE_W, netCE_X, netCE_prm1.gB, netCE_prm1.gC, prms, hdl,
    ⟨⟨basisSlice_injective 16 4 (by decide),
        pedersen_basisSlice_injective 28 60 32 (by decide) (by decide) (Or.inl (by decide)),
        pedersen_basisSlice_injective 92 124 32 (by decide) (by decide) (Or.inl (by decide))⟩,
      ⟨basisSlice_injective 16 4 (by decide),
        pedersen_basisSlice_injective 165 229 64 (by decide) (by decide) (Or.inl (by decide))⟩,
      trivial⟩,
    hhon, _, R_adv.prover () netCE_X, ?_⟩
  exact toOuterMeasure_eq_one_of_complete_zero R_adv (fun _ X => X = netCE_X) _ hcomp
    (networkReduction (p := 65537) prms).verifier
    (networkTwoLayerAdv_verifier_eq netCE_W netCE_prm1 hA₂ hY₂ u₂ rpY_hM rpY_gMN rpY_hMN
      2 1 (alg8CE_valsY A_mid_pad) (alg8CE_a₁ A_mid_pad)
      (alg8CE_b₁ (Nat.clog 2 2) (Nat.clog 2 2)) (alg8CE_y₀ A_mid_pad)
      (alg8CE_a₂ A_mid_pad) (alg8CE_b₂ (Nat.clog 2 2) (Nat.clog 2 2)))
    () netCE_X rfl _
    fun P_out _ h => ⟨fun heq => hP_nospan _ (h.symm.trans heq),
      fun y' heq => hP_nospan y' (h.symm.trans heq)⟩

end Papers.arxiv_2505_17623
