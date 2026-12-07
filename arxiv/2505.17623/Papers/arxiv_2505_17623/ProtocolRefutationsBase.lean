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

public import Papers.arxiv_2505_17623.NonCompressingNetworkIdealization
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Zero-DLog Infrastructure and Adversarial Reductions for Protocol Refutations

Provides reusable zero-discrete-log basis-slice infrastructure (`NoNonTrivialDLogRel`,
`basisSlice`, `noNonTrivialDLogRel_basisSlice`, `not_in_span_of_basis_add_single`), probability-1
completeness-to-outer-measure bridge (`toOuterMeasure_eq_one_of_complete_zero`), and adversarial
`Reduction` strategies sharing the exact verifiers of Algorithms 2, 6, 1, 8, and
`FixedPointNetwork`. The headline probability-1 forgery theorems live in
`ProtocolRefutations.lean`.
-/

public section

namespace Papers.arxiv_2505_17623

open MvPolynomial Cslib.BitString Cslib.Interactive Cslib.Probability Cslib.OracleSpec
open scoped ENNReal Cslib

/-! ### Zero-DLog & Basis-Slice Infrastructure -/

/-- No non-trivial discrete-logarithm relation exists among `(g, h, u)` over scalar field `F`. -/
@[expose] def NoNonTrivialDLogRel {ι G : Type*} (F : Type*) [Fintype ι] [CommRing F]
    [AddCommGroup G] [Module F G] (g h : ι → G) (u : G) : Prop :=
  ∀ (α β : ι → F) (γ : F), ¬ IsNonTrivialDLogRel g h u α β γ

/-- A slice of `k` consecutive standard-basis vectors in `Fin D → F` starting at `off`. -/
@[expose] def basisSlice {D : ℕ} (F : Type*) [Semiring F] (off k : ℕ) (hk : off + k ≤ D) :
    Fin k → (Fin D → F) :=
  fun i => Pi.single ⟨off + i.val, by omega⟩ (1 : F)

/-- Coordinate evaluation inside a `basisSlice` recovers the committed vector entry. -/
theorem vectorCommit_basisSlice_in {D : ℕ} {F : Type*} [Semiring F]
    (off k : ℕ) (hk : off + k ≤ D) (a : Fin k → F) (i : Fin k) :
    vectorCommit (basisSlice F off k hk) a ⟨off + i.val, by omega⟩ = a i := by
  rw [vectorCommit_def]
  simp only [basisSlice, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    have hne : (⟨off + i.val, by omega⟩ : Fin D) ≠ ⟨off + i'.val, by omega⟩ := by
      intro h; apply hi'; apply Fin.ext
      have hv := congrArg Fin.val h
      dsimp only at hv
      omega
    simp [hne]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Coordinate evaluation outside a `basisSlice` vanishes identically. -/
theorem vectorCommit_basisSlice_out {D : ℕ} {F : Type*} [Semiring F]
    (off k : ℕ) (hk : off + k ≤ D) (a : Fin k → F) (j : Fin D)
    (hj : j.val < off ∨ off + k ≤ j.val) :
    vectorCommit (basisSlice F off k hk) a j = 0 := by
  rw [vectorCommit_def]
  simp only [basisSlice, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hne : j ≠ ⟨off + i.val, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
  simp [hne]

/-- `vectorCommit` on any `basisSlice` is information-theoretically injective. -/
theorem basisSlice_injective {D : ℕ} {F : Type*} [CommRing F]
    (off k : ℕ) (hk : off + k ≤ D) :
    Function.Injective (vectorCommit (F := F) (basisSlice F off k hk)) := by
  intro a b hab
  funext i
  have hj := congrFun hab ⟨off + i.val, by omega⟩
  rw [vectorCommit_basisSlice_in, vectorCommit_basisSlice_in] at hj
  exact hj

/-- `pedersenVecCommit` on disjoint `basisSlice`s is information-theoretically injective. -/
theorem pedersen_basisSlice_injective {D : ℕ} {F : Type*} [CommRing F]
    (off₁ off₂ k : ℕ) (h₁ : off₁ + k ≤ D) (h₂ : off₂ + k ≤ D)
    (hdisj : off₁ + k ≤ off₂ ∨ off₂ + k ≤ off₁) :
    Function.Injective
      (Function.uncurry (pedersenVecCommit (F := F) (basisSlice F off₁ k h₁)
        (basisSlice F off₂ k h₂))) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hab
  have ha : a₁ = a₂ := by
    funext i
    have hj := congrFun hab ⟨off₁ + i.val, by omega⟩
    simp only [Function.uncurry_apply_pair, pedersenVecCommit_def, Pi.add_apply] at hj
    rw [vectorCommit_basisSlice_in, vectorCommit_basisSlice_in,
      vectorCommit_basisSlice_out off₂ k h₂ b₁ _ (by simp; omega),
      vectorCommit_basisSlice_out off₂ k h₂ b₂ _ (by simp; omega),
      add_zero, add_zero] at hj
    exact hj
  have hb : b₁ = b₂ := by
    funext i
    have hj := congrFun hab ⟨off₂ + i.val, by omega⟩
    simp only [Function.uncurry_apply_pair, pedersenVecCommit_def, Pi.add_apply] at hj
    rw [vectorCommit_basisSlice_out off₁ k h₁ a₁ _ (by simp; omega),
      vectorCommit_basisSlice_out off₁ k h₁ a₂ _ (by simp; omega),
      vectorCommit_basisSlice_in, vectorCommit_basisSlice_in,
      zero_add, zero_add] at hj
    exact hj
  cases ha; cases hb; rfl

/-- Disjoint `basisSlice`s plus a disjoint unit coordinate satisfy `NoNonTrivialDLogRel`. -/
theorem noNonTrivialDLogRel_basisSlice {D : ℕ} {F : Type*} [CommRing F]
    (off₁ off₂ k offU : ℕ) (h₁ : off₁ + k ≤ D) (h₂ : off₂ + k ≤ D) (hu : offU < D)
    (h12 : off₁ + k ≤ off₂ ∨ off₂ + k ≤ off₁)
    (h1u : offU < off₁ ∨ off₁ + k ≤ offU)
    (h2u : offU < off₂ ∨ off₂ + k ≤ offU) :
    NoNonTrivialDLogRel F (basisSlice F off₁ k h₁) (basisSlice F off₂ k h₂)
      (Pi.single ⟨offU, hu⟩ (1 : F)) := by
  intro α β γ ⟨hne, heq⟩
  have hα : α = 0 := by
    funext i
    have hj := congrFun heq ⟨off₁ + i.val, by omega⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      pedersenVecCommit_def, Pi.zero_apply] at hj
    rw [vectorCommit_basisSlice_in,
      vectorCommit_basisSlice_out off₂ k h₂ β _ (by simp; omega), add_zero] at hj
    have hneU : (⟨off₁ + i.val, by omega⟩ : Fin D) ≠ ⟨offU, hu⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    simp only [hneU, ↓reduceIte, mul_zero, add_zero] at hj
    exact hj
  have hβ : β = 0 := by
    funext i
    have hj := congrFun heq ⟨off₂ + i.val, by omega⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      pedersenVecCommit_def, Pi.zero_apply] at hj
    rw [vectorCommit_basisSlice_out off₁ k h₁ α _ (by simp; omega),
      vectorCommit_basisSlice_in, zero_add] at hj
    have hneU : (⟨off₂ + i.val, by omega⟩ : Fin D) ≠ ⟨offU, hu⟩ := by
      intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega
    simp only [hneU, ↓reduceIte, mul_zero, add_zero] at hj
    exact hj
  have hγ : γ = 0 := by
    have hj := congrFun heq ⟨offU, hu⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte,
      pedersenVecCommit_def, Pi.zero_apply] at hj
    rw [vectorCommit_basisSlice_out off₁ k h₁ α _ h1u,
      vectorCommit_basisSlice_out off₂ k h₂ β _ h2u] at hj
    simpa using hj
  rcases hne with hne | hne | hne
  · exact hne hα
  · exact hne hβ
  · exact hne hγ

/-- Adding a non-zero multiple of a disjoint coordinate guarantees non-membership in
`span(basisSlice)`. -/
theorem not_in_span_of_basis_add_single {D : ℕ} {F : Type*} [CommRing F]
    (off₁ k₁ idxH : ℕ) (h₁ : off₁ + k₁ ≤ D) (hh : idxH < D)
    (hdisj : idxH < off₁ ∨ off₁ + k₁ ≤ idxH)
    (P₀ : Fin D → F) (hP₀ : ∀ j : Fin D, idxH = j.val → P₀ j = 0)
    (c : F) (hc : c ≠ 0) :
    ∀ a : Fin k₁ → F, P₀ + c • Pi.single ⟨idxH, hh⟩ (1 : F) ≠
      vectorCommit (basisSlice F off₁ k₁ h₁) a := by
  intro a heq
  have hj := congrFun heq ⟨idxH, hh⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ↓reduceIte,
    hP₀ ⟨idxH, hh⟩ rfl, zero_add, mul_one] at hj
  rw [vectorCommit_basisSlice_out off₁ k₁ h₁ a _ hdisj] at hj
  exact hc hj

/-- Any reduction sharing `V` whose completeness error is `0` yields verifier acceptance
probability `1` on all inputs satisfying `R_in`. -/
theorem toOuterMeasure_eq_one_of_complete_zero {s : Spec} {S₁ W₁ S₂ W₂ : Type}
    (R_adv : Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty s S₁ W₁ S₂ W₂)
    (R_in : S₁ → W₁ → Prop) (R_out : S₂ → W₂ → Prop)
    (hcomp : R_adv.Complete World.plain R_in R_out 0)
    (V : Verifier Cslib.OracleSpec.empty s S₁ S₂) (hV : V = R_adv.verifier)
    (x : S₁) (w : W₁) (hx : R_in x w)
    (P : S₂ → Prop) (hP : ∀ y w', R_out y w' → P y) :
    (World.plain.eval (V.execute x (R_adv.prover x w))).toOuterMeasure
      {r | ∃ y, r.output = some y ∧ P y} = 1 := by
  subst hV
  have h0 := hcomp x w hx
  rw [Reduction.run] at h0
  rw [PMF.toOuterMeasure_apply_eq_one_iff]
  intro r hr
  by_contra hbad
  have hzero : (World.plain.eval (R_adv.verifier.execute x (R_adv.prover x w))).toOuterMeasure
      {r | ¬ (r.output = some r.result.1 ∧ R_out r.result.1 r.result.2)} = 0 :=
    le_antisymm h0 zero_le
  have hr_in : r ∈ {r | ¬ (r.output = some r.result.1 ∧ R_out r.result.1 r.result.2)} := by
    intro ⟨ho, hro⟩
    exact hbad ⟨r.result.1, ho, hP _ _ hro⟩
  have hne0 : (World.plain.eval (R_adv.verifier.execute x (R_adv.prover x w))) r ≠ 0 :=
    (PMF.mem_support_iff _ _).mp hr
  have hle := MeasureTheory.measure_mono
    (μ := (World.plain.eval (R_adv.verifier.execute x (R_adv.prover x w))).toOuterMeasure)
    (Set.singleton_subset_iff.mpr hr_in)
  rw [hzero, PMF.toOuterMeasure_apply_singleton] at hle
  exact hne0 (le_antisymm hle zero_le)

/-! ### Reusable Adversarial Reductions for Algorithms 2 & 6 -/

/-- Adversarial initial phase of Algorithm 2 substituting custom opening `(a_adv, b_adv)` and
claimed evaluation `valFn`. -/
@[expose] noncomputable def polyCommitClaimAdv {v : ℕ} {F G : Type} [CommRing F] [AddCommGroup G]
    [Module F G] (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (g h : Fin (2 ^ v) → G) (u : G)
    (valFn : (Fin v → F) → F) (a_adv b_adv : (Fin v → F) → Fin (2 ^ v) → F) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty [.prover F (OracleInterface.full F)]
      (PolyCommitStmt v F G) ((Fin v → Bool) → F)
      (PolyCommitOut v F G × IpaClaim F G v) (((Fin v → Bool) → F) × IpaWit F v) where
  prover st _ :=
    let val := valFn st.z
    let b := mleBasisVec st.z ∘ e.symm
    let P := polyCommitOpenP st.P₁ h b
    pure (show Cslib.ProbOracleComp Cslib.OracleSpec.empty _ from
      pure (val, ((⟨st.P₁, st.z, val⟩, ⟨g, h, u, P, val⟩),
        (a_adv st.z ∘ e, ⟨a_adv st.z, b_adv st.z⟩))))
  verifier := (polyCommitClaimReduction e g h u).verifier

/-- Adversarial Algorithm 2 reduction matching `(polyCommitOpenReduction e g h u).verifier`. -/
@[expose] noncomputable def polyCommitOpenAdv {v : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (g h : Fin (2 ^ v) → G) (u : G)
    (valFn : (Fin v → F) → F) (a_adv b_adv : (Fin v → F) → Fin (2 ^ v) → F) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (polyCommitSpec F G v)
      (PolyCommitStmt v F G) ((Fin v → Bool) → F)
      (PolyCommitOut v F G × Unit) (((Fin v → Bool) → F) × Unit) :=
  (polyCommitClaimAdv e g h u valFn a_adv b_adv).append
    (Reduction.frame (WCtx := (Fin v → Bool) → F) (Ctx := PolyCommitOut v F G) (ipaReduction v))

/-- Verifier identity between `polyCommitOpenReduction` and `polyCommitOpenAdv`. -/
theorem polyCommitOpenAdv_verifier_eq {v : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (g h : Fin (2 ^ v) → G) (u : G)
    (valFn : (Fin v → F) → F) (a_adv b_adv : (Fin v → F) → Fin (2 ^ v) → F) :
    (polyCommitOpenReduction e g h u).verifier =
      (polyCommitOpenAdv e g h u valFn a_adv b_adv).verifier := rfl

/-- Completeness of `polyCommitOpenAdv` at a fixed evaluation point `z₀`. -/
theorem polyCommitOpenAdv_complete_at {v : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (g h : Fin (2 ^ v) → G) (u : G)
    (valFn : (Fin v → F) → F) (a_adv b_adv : (Fin v → F) → Fin (2 ^ v) → F)
    (P₁ : G) (z₀ : Fin v → F)
    (hmatch : ∀ z : Fin v → F,
      polyCommitOpenP P₁ h (mleBasisVec z ∘ e.symm) =
        pedersenVecCommit g h (a_adv z) (b_adv z) ∧
      valFn z = vecInner (a_adv z) (b_adv z)) :
    (polyCommitOpenAdv e g h u valFn a_adv b_adv).Complete World.plain
      (fun st _ => st.P₁ = P₁ ∧ st.z = z₀)
      (fun out _ => out.1.P₁ = P₁ ∧ out.1.z = z₀ ∧ out.1.val = valFn z₀) 0 := by
  have h1 : (polyCommitClaimAdv e g h u valFn a_adv b_adv).Complete World.plain
      (fun st _ => st.P₁ = P₁ ∧ st.z = z₀)
      (fun (out, claim) (_, wit) =>
        (out.P₁ = P₁ ∧ out.z = z₀ ∧ out.val = valFn z₀) ∧ ipaRel v claim wit) 0 := by
    rintro st _ ⟨rfl, rfl⟩
    rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
    have hv : (polyCommitClaimAdv e g h u valFn a_adv b_adv).verifier =
        { samplers := ()
          decide := fun st _ => do
            let val ← Cslib.OracleComp.query
              (spec := Cslib.OracleSpec.empty ⊕ₒ
                Spec.msgSpec [.prover F (OracleInterface.full F)])
              (.inr (.inl ()))
            let P := polyCommitOpenP st.P₁ h (mleBasisVec st.z ∘ e.symm)
            return some (⟨st.P₁, st.z, val⟩, ⟨g, h, u, P, val⟩) } := rfl
    rw [hv]
    simp only [polyCommitClaimAdv, runStrategy, plainLaw_bind,
      plainLaw_pure, _root_.PMF.pure_bind, Verifier.outputOn]
    refine le_of_eq ((PMF.toOuterMeasure_pure_apply _ _).trans (ite_eq_right fun h => h ?_))
    exact ⟨rfl, ⟨rfl, rfl, rfl⟩, (hmatch st.z).1, (hmatch st.z).2⟩
  have h2 := Reduction.Complete.frame (Ctx := PolyCommitOut v F G) (WCtx := (Fin v → Bool) → F)
    (fun out _ => out.P₁ = P₁ ∧ out.z = z₀ ∧ out.val = valFn z₀)
    (ipaReduction_complete (F := F) (G := G) v)
  have hall := h1.append h2
  dsimp only [polyCommitOpenAdv]
  rw [zero_add] at hall
  intro st w hst
  exact (hall st w hst).trans' (MeasureTheory.measure_mono fun r hr ⟨ho, hro⟩ => hr ⟨ho, hro.1⟩)

/-- Framed completeness of `polyCommitOpenAdv` preserving `relCtx` and `out.1.z = zOf c`. -/
theorem polyCommitOpenAdv_frame_complete {v : ℕ} {F G Ctx WCtx : Type} [Field F]
    [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (g h : Fin (2 ^ v) → G) (u : G)
    (valFn : (Fin v → F) → F) (a_adv b_adv : (Fin v → F) → Fin (2 ^ v) → F)
    (P₁ : G)
    (hmatch : ∀ z : Fin v → F,
      polyCommitOpenP P₁ h (mleBasisVec z ∘ e.symm) =
        pedersenVecCommit g h (a_adv z) (b_adv z) ∧
      valFn z = vecInner (a_adv z) (b_adv z))
    (relCtx : Ctx → WCtx → Prop) (zOf : Ctx → Fin v → F) :
    (Reduction.frame (Ctx := Ctx) (WCtx := WCtx)
        (polyCommitOpenAdv e g h u valFn a_adv b_adv)).Complete World.plain
      (fun (c, st) (wc, _) => relCtx c wc ∧ st.P₁ = P₁ ∧ st.z = zOf c)
      (fun (c, out) (wc, _) =>
        relCtx c wc ∧ out.1.P₁ = P₁ ∧ out.1.z = zOf c ∧ out.1.val = valFn (zOf c)) 0 := by
  rintro ⟨c, st⟩ ⟨wc, w⟩ ⟨hc, hP₁, hz⟩
  have hfr := Reduction.Complete.frame (Ctx := Ctx) (WCtx := WCtx)
    (fun c' wc' => c' = c ∧ wc' = wc ∧ relCtx c wc)
    (polyCommitOpenAdv_complete_at e g h u valFn a_adv b_adv P₁ (zOf c) hmatch)
    (c, st) (wc, w) ⟨⟨rfl, rfl, hc⟩, hP₁, hz⟩
  refine le_trans (MeasureTheory.measure_mono fun r hr => ?_) hfr
  intro ⟨hout, ⟨rfl, rfl, hctx⟩, hP_out, hz_out, hval_out⟩
  exact hr ⟨hout, hctx, hP_out, hz_out, hval_out⟩

/-- Adversarial phase 1 of Algorithm 6 substituting `(a₁_adv, b₁_adv)` on `claim1`. -/
@[expose] noncomputable def rangeProofPhase1Adv {m n : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G] (prm : RangeProofParams m n G)
    (vals : Fin m → ℕ) (a₁_adv b₁_adv : F → Fin (2 ^ Nat.clog 2 m) → F) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      [.prover G (OracleInterface.full G), .verifier (Fˣ × F), .prover F (OracleInterface.full F)]
      G (Fin m → ℕ)
      ((RangeProofCtx m n F G × IpaClaim F G (Nat.clog 2 (m * n))) × IpaClaim F G (Nat.clog 2 m))
      ((IpaWit F (Nat.clog 2 (m * n))) × IpaWit F (Nat.clog 2 m)) where
  prover P _ :=
    let aL : Fin m × Fin n → F := aggBitVec vals
    let aR : Fin m × Fin n → F := aggBitComplement aL
    let v : Fin m → F := fun j => (vals j : F)
    let A := pedersenVecCommit (prm.gMN ∘ finToClog) (prm.hMN ∘ finToClog)
      (aL ∘ finProdFinEquiv.symm) (aR ∘ finProdFinEquiv.symm)
    pure (show Cslib.ProbOracleComp Cslib.OracleSpec.empty _ from
      pure (A, fun (y, z) =>
        let q := rangeQ z v
        let P' := vectorCommit (prm.hM ∘ finToClog) (zPowVec z)
        let claim1 : IpaClaim F G (Nat.clog 2 m) := ⟨prm.gM, prm.hM, prm.u, P + P', q⟩
        let wit1 : IpaWit F (Nat.clog 2 m) := ⟨a₁_adv z, b₁_adv z⟩
        let h' : Fin (2 ^ Nat.clog 2 (m * n)) → G :=
          fun i => ((y : F)⁻¹) ^ i.val • prm.hMN i
        let t := rangeT n (y : F) z v
        let P'' := rangePPrime A (prm.gMN ∘ finToClog ∘ finProdFinEquiv)
          (prm.hMN ∘ finToClog ∘ finProdFinEquiv) (y : F) z
        let claim2 : IpaClaim F G (Nat.clog 2 (m * n)) := ⟨prm.gMN, h', prm.u, P'', t⟩
        let wit2 : IpaWit F (Nat.clog 2 (m * n)) :=
          ⟨padPow2 0 (rangeL aL z ∘ finProdFinEquiv.symm),
            padPow2 0 (rangeR aR (y : F) z ∘ finProdFinEquiv.symm)⟩
        pure (show Cslib.ProbOracleComp Cslib.OracleSpec.empty _ from
          pure (q, (((⟨P, A, y, z, q⟩, claim2), claim1), (wit2, wit1))))))
  verifier := (rangeProofPhase1 prm).verifier

/-- Adversarial Algorithm 6 reduction matching `(rangeProofReduction prm).verifier`. -/
@[expose] noncomputable def rangeProofAdv {m n : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G] (prm : RangeProofParams m n G)
    (vals : Fin m → ℕ) (a₁_adv b₁_adv : F → Fin (2 ^ Nat.clog 2 m) → F) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (rangeProofSpec F G m n)
      G (Fin m → ℕ) Unit Unit :=
  ((rangeProofPhase1Adv prm vals a₁_adv b₁_adv).append
    (Reduction.frame
      (Ctx := RangeProofCtx m n F G × IpaClaim F G (Nat.clog 2 (m * n)))
      (WCtx := IpaWit F (Nat.clog 2 (m * n)))
      (ipaReduction (F := F) (G := G) (Nat.clog 2 m)))).append
    ((pureCheckReduction (fun x => x.1.2) (fun w => w.1) (fun _ => true)).append
      (ipaReduction (F := F) (G := G) (Nat.clog 2 (m * n))))

/-- Verifier identity between `rangeProofReduction` and `rangeProofAdv`. -/
theorem rangeProofAdv_verifier_eq {m n : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G] (prm : RangeProofParams m n G)
    (vals : Fin m → ℕ) (a₁_adv b₁_adv : F → Fin (2 ^ Nat.clog 2 m) → F) :
    (rangeProofReduction (F := F) prm).verifier =
      (rangeProofAdv prm vals a₁_adv b₁_adv).verifier := rfl

/-- Zero-error completeness of `rangeProofAdv` whenever `(a₁_adv, b₁_adv)` open `P_target`. -/
theorem rangeProofAdv_complete {m n : ℕ} {F G : Type} [Field F] [Fintype F]
    [DecidableEq F] [AddCommGroup G] [Module F G] (prm : RangeProofParams m n G)
    (vals : Fin m → ℕ) (hvals : ∀ j, vals j < 2 ^ n)
    (a₁_adv b₁_adv : F → Fin (2 ^ Nat.clog 2 m) → F)
    (P_target : G)
    (hmatch : ∀ z : F,
      P_target + vectorCommit (prm.hM ∘ finToClog) (zPowVec z) =
        pedersenVecCommit prm.gM prm.hM (a₁_adv z) (b₁_adv z) ∧
      rangeQ z (fun j => (vals j : F)) = vecInner (a₁_adv z) (b₁_adv z)) :
    (rangeProofAdv prm vals a₁_adv b₁_adv).Complete World.plain
      (fun P _ => P = P_target) Accept 0 := by
  have hp1 : (rangeProofPhase1Adv prm vals a₁_adv b₁_adv).Complete World.plain
      (fun P _ => P = P_target)
      (fun ((_, claim2), claim1) (wit2, wit1) =>
        ipaRel (F := F) (Nat.clog 2 (m * n)) claim2 wit2 ∧
          ipaRel (F := F) (Nat.clog 2 m) claim1 wit1) 0 := by
    intro P _ hP; subst hP
    rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
    have hv : (rangeProofPhase1Adv prm vals a₁_adv b₁_adv).verifier =
        { samplers := (Cslib.ProbComp.uniform (Fˣ × F), ())
          decide := fun P yz => do
            let A : G ← Cslib.OracleComp.query
              (spec := Cslib.OracleSpec.empty ⊕ₒ Spec.msgSpec
                [.prover G (OracleInterface.full G), .verifier (Fˣ × F),
                  .prover F (OracleInterface.full F)])
              (.inr (.inl ()))
            let q : F ← Cslib.OracleComp.query
              (spec := Cslib.OracleSpec.empty ⊕ₒ Spec.msgSpec
                [.prover G (OracleInterface.full G), .verifier (Fˣ × F),
                  .prover F (OracleInterface.full F)])
              (.inr (.inr (.inl ())))
            let y := yz.1.1
            let z := yz.1.2
            let P' := vectorCommit (prm.hM ∘ finToClog) (zPowVec z)
            let claim1 : IpaClaim F G (Nat.clog 2 m) := ⟨prm.gM, prm.hM, prm.u, P + P', q⟩
            let h' : Fin (2 ^ Nat.clog 2 (m * n)) → G :=
              fun i => ((y : F)⁻¹) ^ i.val • prm.hMN i
            let t := rangeDelta m n (y : F) z + z ^ 2 * q
            let P'' := rangePPrime A (prm.gMN ∘ finToClog ∘ finProdFinEquiv)
              (prm.hMN ∘ finToClog ∘ finProdFinEquiv) (y : F) z
            let claim2 : IpaClaim F G (Nat.clog 2 (m * n)) := ⟨prm.gMN, h', prm.u, P'', t⟩
            return some ((⟨P, A, y, z, q⟩, claim2), claim1) } := rfl
    rw [hv]
    simp only [rangeProofPhase1Adv, runStrategy, plainLaw_bind,
      plainLaw_pure, plainLaw_sample, _root_.PMF.pure_bind, _root_.PMF.bind_bind,
      PMF.toOuterMeasure_bind_apply]
    refine Cslib.Probability.PMF.tsum_mul_le_of_forall_le _ fun (y, z) => le_of_eq <|
      (PMF.toOuterMeasure_pure_apply _ _).trans <| ite_eq_right fun h => h ⟨rfl, ?_, ?_⟩
    · let aL : Fin m × Fin n → F := aggBitVec vals
      let aR : Fin m × Fin n → F := aggBitComplement aL
      let g_idx := prm.gMN ∘ finToClog ∘ finProdFinEquiv
      let h_idx := prm.hMN ∘ finToClog ∘ finProdFinEquiv
      let A := pedersenVecCommit (prm.gMN ∘ finToClog) (prm.hMN ∘ finToClog)
        (aL ∘ finProdFinEquiv.symm) (aR ∘ finProdFinEquiv.symm)
      have hA_idx : A = pedersenVecCommit g_idx h_idx aL aR := by
        dsimp only [A, g_idx, h_idx]
        rw [pedersenVecCommit_def, pedersenVecCommit_def,
          ← vectorCommit_equiv finProdFinEquiv.symm g_idx aL,
          ← vectorCommit_equiv finProdFinEquiv.symm h_idx aR]
        congr 1 <;> congr 1 <;> funext i <;>
          exact congrArg (_ ∘ finToClog) (finProdFinEquiv.apply_symm_apply i).symm
      have hcomm := rangeProof_commit_eq g_idx h_idx A aL aR y.ne_zero z hA_idx
      have hinn := rangeProof_inner_eq (F := F) vals hvals (y : F) z
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [pedersenVecCommit_padPow2]
        refine hcomm.trans ?_
        rw [pedersenVecCommit_def, pedersenVecCommit_def,
          ← vectorCommit_equiv finProdFinEquiv.symm g_idx (rangeL aL z),
          ← vectorCommit_equiv finProdFinEquiv.symm (rangeHPrime h_idx (y : F))
            (rangeR aR (y : F) z)]
        congr 1
        · congr 1; funext i
          exact congrArg (prm.gMN ∘ finToClog) (finProdFinEquiv.apply_symm_apply i)
        · congr 1; funext i
          have hi : finProdFinEquiv (finProdFinEquiv.symm i) = i :=
            finProdFinEquiv.apply_symm_apply i
          dsimp only [Function.comp_apply]
          rw [rangeHPrime_apply]
          dsimp only [h_idx, Function.comp_apply]
          rw [hi, finToClog_val]
      · dsimp only at hinn ⊢
        rw [← hinn, vecInner_padPow2, vecInner_equiv]
    · exact ⟨(hmatch z).1, (hmatch z).2⟩
  have h2 := Reduction.Complete.frame
    (fun (p : RangeProofCtx m n F G × IpaClaim F G (Nat.clog 2 (m * n)))
         (w : IpaWit F (Nat.clog 2 (m * n))) =>
      ipaRel (Nat.clog 2 (m * n)) p.2 w)
    (ipaReduction_complete (F := F) (G := G) (Nat.clog 2 m))
  have hchk :
      (pureCheckReduction
        (S₁ := (RangeProofCtx m n F G × IpaClaim F G (Nat.clog 2 (m * n))) × Unit)
        (W₁ := IpaWit F (Nat.clog 2 (m * n)) × Unit)
        (fun x => x.1.2) (fun w => w.1) (fun _ => true)).Complete World.plain
        (fun x w => ipaRel (Nat.clog 2 (m * n)) x.1.2 w.1 ∧ Accept x.2 w.2)
        (ipaRel (Nat.clog 2 (m * n))) 0 :=
    pureCheckReduction_complete fun _ _ h => ⟨rfl, h.1⟩
  have h3 := hchk.append (ipaReduction_complete (F := F) (G := G) (Nat.clog 2 (m * n)))
  simpa only [rangeProofAdv, zero_add] using ((hp1.append h2).append h3)

/-! ### Reusable Adversarial Reductions for Algorithm 1 -/

/-- Adversarial rounding send step for Algorithm 1 adding `δ_g • gC 0 + δ_h • rpC'.hM 0`
to `P_C'`. -/
@[expose] noncomputable def alg1RoundSendAdv {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G)
    (δ_g δ_h : ZMod p) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty [.prover G (OracleInterface.full G)]
      (Alg1MidStmt G) (Alg1Wit ℓn ℓm ℓk) ((Alg1OutStmt G × G) × G)
      ((Alg1OutWit ℓn ℓm ℓk × (Fin (2 ^ (ℓn + ℓk)) → ℕ)) × (Fin (2 ^ (ℓn + ℓk)) → ℕ)) where
  prover mid wit :=
    let prod := wit.aInt * wit.bInt
    let C'_int := matrixRoundOp s prod
    let E_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ := Matrix.of fun i j => roundErr s (prod i j)
    let P_C' := matrixCommit prm.gC (matrixIntCast p C'_int) +
      δ_g • prm.gC 0 + δ_h • prm.rpC'.hM 0
    let valsE : Fin (2 ^ (ℓn + ℓk)) → ℕ :=
      fun j => (matrixFlatFun E_int j + (2 : ℤ) ^ (s - 1)).toNat
    let valsC' : Fin (2 ^ (ℓn + ℓk)) → ℕ :=
      fun j => (matrixFlatFun C'_int j + (2 : ℤ) ^ (t + 1)).toNat
    let P_E_sh := mid.pC - ((2 : ZMod p) ^ s) • P_C' +
      vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (s - 1))
    let P_C'_sh := P_C' + vectorCommit prm.gC (fun _ => (2 : ZMod p) ^ (t + 1))
    pure (show Cslib.ProbOracleComp Cslib.OracleSpec.empty _ from
      pure (P_C', (((⟨mid.pA, mid.pB, mid.pC, P_C'⟩, P_C'_sh), P_E_sh),
        ((⟨wit.aInt, wit.bInt, C'_int⟩, valsC'), valsE))))
  verifier := (alg1RoundSend p prm).verifier

/-- Adversarial rounding stage of Algorithm 1. -/
@[expose] noncomputable def alg1RoundStageAdv {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G)
    (δ_g δ_h : ZMod p) (valsE valsC' : Fin (2 ^ (ℓn + ℓk)) → ℕ)
    (aE bE aC' bC' : ZMod p → Fin (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk))) → ZMod p) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (alg1RoundStageSpec ℓn ℓk s t p G)
      (Alg1MidStmt G) (Alg1Wit ℓn ℓm ℓk) (Alg1OutStmt G) (Alg1OutWit ℓn ℓm ℓk) :=
  (((alg1RoundSendAdv p prm δ_g δ_h).append
    (Reduction.frame
      (Ctx := Alg1OutStmt G × G)
      (WCtx := Alg1OutWit ℓn ℓm ℓk × (Fin (2 ^ (ℓn + ℓk)) → ℕ))
      (rangeProofAdv (F := ZMod p) (G := G) prm.rpE valsE aE bE))).append
    ((pureCheckReduction
      (fun (x : (Alg1OutStmt G × G) × Unit) => x.1)
      (fun (w : (Alg1OutWit ℓn ℓm ℓk × (Fin (2 ^ (ℓn + ℓk)) → ℕ)) × Unit) => w.1)
      (fun _ => true)).append
      (Reduction.frame
        (Ctx := Alg1OutStmt G) (WCtx := Alg1OutWit ℓn ℓm ℓk)
        (rangeProofAdv (F := ZMod p) (G := G) prm.rpC' valsC' aC' bC')))).append
    (pureCheckReduction
      (fun (x : Alg1OutStmt G × Unit) => x.1)
      (fun (w : Alg1OutWit ℓn ℓm ℓk × Unit) => w.1)
      (fun _ => true))

/-- Adversarial `alg1LayerReduction` strategy. -/
@[expose] noncomputable def alg1LayerAdv {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G)
    (δ_g δ_h : ZMod p) (valsE valsC' : Fin (2 ^ (ℓn + ℓk)) → ℕ)
    (aE bE aC' bC' : ZMod p → Fin (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk))) → ZMod p) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (alg1LayerSpec ℓn ℓm ℓk s t p G)
      (G × G) (Alg1Wit ℓn ℓm ℓk) (Alg1OutStmt G) (Alg1OutWit ℓn ℓm ℓk) :=
  (alg1MatMulStage p prm).append (alg1RoundStageAdv p prm δ_g δ_h valsE valsC' aE bE aC' bC')

/-- Adversarial full `algorithm1Reduction` strategy. -/
@[expose] noncomputable def alg1FullAdv {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G)
    (δ_g δ_h : ZMod p) (valsE valsC' : Fin (2 ^ (ℓn + ℓk)) → ℕ)
    (aE bE aC' bC' : ZMod p → Fin (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk))) → ZMod p) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (algorithm1Spec ℓn ℓm ℓk s t p G)
      Unit (Alg1Wit ℓn ℓm ℓk) (Alg1OutStmt G) (Alg1OutWit ℓn ℓm ℓk) :=
  (alg1InitSend p prm).append (alg1LayerAdv p prm δ_g δ_h valsE valsC' aE bE aC' bC')

/-- Definitional unfolding of `alg1FullAdv`. -/
theorem alg1FullAdv_def {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G)
    (δ_g δ_h : ZMod p) (valsE valsC' : Fin (2 ^ (ℓn + ℓk)) → ℕ)
    (aE bE aC' bC' : ZMod p → Fin (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk))) → ZMod p) :
    alg1FullAdv p prm δ_g δ_h valsE valsC' aE bE aC' bC' =
      (alg1InitSend p prm).append (alg1LayerAdv p prm δ_g δ_h valsE valsC' aE bE aC' bC') :=
  rfl

private theorem verifier_append_congr {s₁ s₂ : Spec} {S₁ W₁ S₂ W₂ S₃ W₃ : Type}
    {R₁ R₁' : Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty s₁ S₁ W₁ S₂ W₂}
    {R₂ R₂' : Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty s₂ S₂ W₂ S₃ W₃}
    (h1 : R₁.verifier = R₁'.verifier) (h2 : R₂.verifier = R₂'.verifier) :
    (R₁.append R₂).verifier = (R₁'.append R₂').verifier := by
  obtain ⟨_, v₁⟩ := R₁; obtain ⟨_, v₁'⟩ := R₁'
  obtain ⟨_, v₂⟩ := R₂; obtain ⟨_, v₂'⟩ := R₂'
  dsimp only at h1 h2; subst h1 h2; rfl

private theorem verifier_frame_congr {s : Spec} {Ctx WCtx S₁ W₁ S₂ W₂ : Type}
    {R₁ R₂ : Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty s S₁ W₁ S₂ W₂}
    (h : R₁.verifier = R₂.verifier) :
    (Reduction.frame (Ctx := Ctx) (WCtx := WCtx) R₁).verifier =
      (Reduction.frame (Ctx := Ctx) (WCtx := WCtx) R₂).verifier := by
  obtain ⟨_, v₁⟩ := R₁; obtain ⟨_, v₂⟩ := R₂
  dsimp only at h; subst h; rfl

/-- Verifier identity between `alg1LayerReduction` and `alg1LayerAdv`. -/
theorem alg1LayerAdv_verifier_eq {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G)
    (δ_g δ_h : ZMod p) (valsE valsC' : Fin (2 ^ (ℓn + ℓk)) → ℕ)
    (aE bE aC' bC' : ZMod p → Fin (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk))) → ZMod p) :
    (alg1LayerReduction p prm).verifier =
      (alg1LayerAdv p prm δ_g δ_h valsE valsC' aE bE aC' bC').verifier := by
  rw [alg1LayerReduction_def, alg1RoundStage_def]
  unfold alg1LayerAdv alg1RoundStageAdv
  refine verifier_append_congr rfl (verifier_append_congr (verifier_append_congr
    (verifier_append_congr rfl (verifier_frame_congr (rangeProofAdv_verifier_eq _ _ _ _)))
    (verifier_append_congr rfl (verifier_frame_congr (rangeProofAdv_verifier_eq _ _ _ _)))) rfl)

/-- Verifier identity between `algorithm1Reduction` and `alg1FullAdv`. -/
theorem alg1FullAdv_verifier_eq {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg1Params ℓn ℓm ℓk s t G)
    (δ_g δ_h : ZMod p) (valsE valsC' : Fin (2 ^ (ℓn + ℓk)) → ℕ)
    (aE bE aC' bC' : ZMod p → Fin (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk))) → ZMod p) :
    (algorithm1Reduction p prm).verifier =
      (alg1FullAdv p prm δ_g δ_h valsE valsC' aE bE aC' bC').verifier :=
  verifier_append_congr rfl (alg1LayerAdv_verifier_eq p prm δ_g δ_h valsE valsC' aE bE aC' bC')

/-- Zero-error completeness of `alg1LayerAdv` outputting a forged commitment `out.pC'`. -/
theorem alg1LayerAdv_complete {ℓn ℓm ℓk s t : ℕ} (p : ℕ) [hp : Fact p.Prime]
    (hs : 1 ≤ s) {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg1Params ℓn ℓm ℓk s t G) (wit₀ : Alg1Wit ℓn ℓm ℓk)
    (δ_g δ_h : ZMod p) (hh_eq : prm.rpE.hM = prm.rpC'.hM)
    (hvalsE : ∀ j, (fun j => (matrixFlatFun (Matrix.of fun i k =>
        roundErr s ((wit₀.aInt * wit₀.bInt) i k)) j + (2 : ℤ) ^ (s - 1)).toNat) j < 2 ^ s)
    (hvalsC' : ∀ j, (fun j => (matrixFlatFun (matrixRoundOp s (wit₀.aInt * wit₀.bInt)) j +
        (2 : ℤ) ^ (t + 1)).toNat) j < 2 ^ (t + 2))
    (aE bE aC' bC' : ZMod p → Fin (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk))) → ZMod p)
    (hmatchE : ∀ z : ZMod p,
      let valsE := fun j => (matrixFlatFun (Matrix.of fun i k =>
        roundErr s ((wit₀.aInt * wit₀.bInt) i k)) j + (2 : ℤ) ^ (s - 1)).toNat
      (vectorCommit prm.gC (fun j => (valsE j : ZMod p)) -
        ((2 : ZMod p) ^ s) • (δ_g • prm.gC 0 + δ_h • prm.rpC'.hM 0)) +
        vectorCommit (prm.rpE.hM ∘ finToClog) (zPowVec z) =
          pedersenVecCommit prm.rpE.gM prm.rpE.hM (aE z) (bE z) ∧
      rangeQ z (fun j => (valsE j : ZMod p)) = vecInner (aE z) (bE z))
    (hmatchC' : ∀ z : ZMod p,
      let valsC' := fun j => (matrixFlatFun (matrixRoundOp s (wit₀.aInt * wit₀.bInt)) j +
        (2 : ℤ) ^ (t + 1)).toNat
      (vectorCommit prm.gC (fun j => (valsC' j : ZMod p)) +
        (δ_g • prm.gC 0 + δ_h • prm.rpC'.hM 0)) +
        vectorCommit (prm.rpC'.hM ∘ finToClog) (zPowVec z) =
          pedersenVecCommit prm.rpC'.gM prm.rpC'.hM (aC' z) (bC' z) ∧
      rangeQ z (fun j => (valsC' j : ZMod p)) = vecInner (aC' z) (bC' z)) :
    let valsE := fun j => (matrixFlatFun (Matrix.of fun i k =>
      roundErr s ((wit₀.aInt * wit₀.bInt) i k)) j + (2 : ℤ) ^ (s - 1)).toNat
    let valsC' := fun j => (matrixFlatFun (matrixRoundOp s (wit₀.aInt * wit₀.bInt)) j +
      (2 : ℤ) ^ (t + 1)).toNat
    (alg1LayerAdv p prm δ_g δ_h valsE valsC' aE bE aC' bC').Complete World.plain
      (fun st w => alg1LayerInRel p prm st w ∧ w = wit₀)
      (fun out _ => out.pC' =
        matrixCommit prm.gC (matrixIntCast p (matrixRoundOp s (wit₀.aInt * wit₀.bInt))) +
          δ_g • prm.gC 0 + δ_h • prm.rpC'.hM 0) 0 := by
  intro valsE valsC'
  have _ := hh_eq
  let C'_int := matrixRoundOp s (wit₀.aInt * wit₀.bInt)
  let P_C'_target : G := matrixCommit prm.gC (matrixIntCast p C'_int) +
    δ_g • prm.gC 0 + δ_h • prm.rpC'.hM 0
  let P_C'_sh_target : G := vectorCommit prm.gC (fun j => (valsC' j : ZMod p)) +
    (δ_g • prm.gC 0 + δ_h • prm.rpC'.hM 0)
  let P_E_sh_target : G := vectorCommit prm.gC (fun j => (valsE j : ZMod p)) -
    ((2 : ZMod p) ^ s) • (δ_g • prm.gC 0 + δ_h • prm.rpC'.hM 0)
  let relOutCtx : Alg1OutStmt G → Alg1OutWit ℓn ℓm ℓk → Prop :=
    fun out _ => out.pC' = P_C'_target
  have h1 : (alg1RoundSendAdv p prm δ_g δ_h).Complete World.plain
      (fun mid wit => alg1LayerInRel p prm (mid.pA, mid.pB) wit ∧ wit = wit₀ ∧
        mid.pC = matrixCommit prm.gC (matrixIntCast p (wit.aInt * wit.bInt)))
      (fun ((out, P_C'_sh), P_E_sh) ((wit, _), _) =>
        (relOutCtx out wit ∧ P_C'_sh = P_C'_sh_target) ∧ P_E_sh = P_E_sh_target) 0 := by
    intro mid wit ⟨hrel, hwit, hPC⟩; rw [hwit] at hrel hPC ⊢
    rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
    simp only [alg1RoundSendAdv, runStrategy, plainLaw_bind, plainLaw_pure, _root_.PMF.pure_bind,
      Verifier.outputOn]
    refine le_of_eq ((PMF.toOuterMeasure_pure_apply _ _).trans (ite_eq_right fun h => h ?_))
    have hC'_bnds : ∀ i j, -(2 : ℤ) ^ (t + 1) ≤ C'_int i j ∧ C'_int i j < (2 : ℤ) ^ (t + 1) :=
      fun i j => roundOp_bounds_of_isFixedPoint hs (hrel.2.2 i j)
    have hE_flat : ∀ j, 0 ≤ matrixFlatFun (Matrix.of fun i k =>
        roundErr s ((wit₀.aInt * wit₀.bInt) i k)) j + (2 : ℤ) ^ (s - 1) ∧
        matrixFlatFun (Matrix.of fun i k =>
          roundErr s ((wit₀.aInt * wit₀.bInt) i k)) j + (2 : ℤ) ^ (s - 1) < (2 : ℤ) ^ s := by
      intro j
      rw [matrixFlatFun_apply, Matrix.of_apply]
      have hb := roundErr_bounds hs ((wit₀.aInt * wit₀.bInt)
        (bitsToFin ℓn ((matrixSumBoolEquiv ℓn ℓk).symm j ∘ Sum.inl))
        (bitsToFin ℓk ((matrixSumBoolEquiv ℓn ℓk).symm j ∘ Sum.inr)))
      have hpow : (2 : ℤ) ^ (s - 1 + 1) = (2 : ℤ) ^ s := by congr 1; omega
      rw [← hpow]; exact (range_shift_iff (s - 1) _).mp hb
    have hflatC' : (fun j => (valsC' j : ZMod p)) = fun j =>
        matrixFlatFun (matrixIntCast p C'_int) j + (2 : ZMod p) ^ (t + 1) := funext fun j => by
      have hlo := (range_shift_iff (t + 1) (matrixFlatFun C'_int j)).mp (hC'_bnds _ _)
      dsimp only [valsC', C'_int]
      rw [← Int.cast_natCast (R := ZMod p), Int.toNat_of_nonneg hlo.1]; push_cast; rfl
    have hflatE : (fun j => (valsE j : ZMod p)) = fun j =>
        matrixFlatFun (matrixIntCast p (wit₀.aInt * wit₀.bInt)) j -
          (2 : ZMod p) ^ s * matrixFlatFun (matrixIntCast p C'_int) j +
          (2 : ZMod p) ^ (s - 1) := funext fun j => by
      dsimp only [valsE]
      rw [← Int.cast_natCast (R := ZMod p), Int.toNat_of_nonneg (hE_flat j).1]
      have hE_eq : matrixFlatFun (Matrix.of fun i k =>
          roundErr s ((wit₀.aInt * wit₀.bInt) i k)) j =
          matrixFlatFun (wit₀.aInt * wit₀.bInt) j - (2 : ℤ) ^ s * matrixFlatFun C'_int j := by
        rw [matrixFlatFun_apply, matrixFlatFun_apply, matrixFlatFun_apply, Matrix.of_apply]
        dsimp only [C'_int]; rw [matrixRoundOp_entry]
        linarith [roundOp_decomp s ((wit₀.aInt * wit₀.bInt)
          (bitsToFin ℓn ((matrixSumBoolEquiv ℓn ℓk).symm j ∘ Sum.inl))
          (bitsToFin ℓk ((matrixSumBoolEquiv ℓn ℓk).symm j ∘ Sum.inr)))]
      rw [hE_eq]; simp only [matrixFlatFun_intCast]; push_cast; ring
    refine ⟨rfl, ⟨rfl, ?_⟩, ?_⟩
    · dsimp only [P_C'_sh_target]
      rw [hflatC', matrixCommit_def, vectorCommit_add]
      abel
    · dsimp only [P_E_sh_target]
      rw [hflatE, hPC, matrixCommit_def, matrixCommit_def,
        vectorCommit_add, vectorCommit_sub, vectorCommit_smul]
      simp only [smul_add]
      abel
  have h2 := Reduction.Complete.frame
    (fun (x : Alg1OutStmt G × G) (w : Alg1OutWit ℓn ℓm ℓk × (Fin (2 ^ (ℓn + ℓk)) → ℕ)) =>
      relOutCtx x.1 w.1 ∧ x.2 = P_C'_sh_target)
    (rangeProofAdv_complete prm.rpE valsE hvalsE aE bE P_E_sh_target hmatchE)
  have hchkMid : (pureCheckReduction (S₁ := (Alg1OutStmt G × G) × Unit)
      (W₁ := (Alg1OutWit ℓn ℓm ℓk × (Fin (2 ^ (ℓn + ℓk)) → ℕ)) × Unit)
      (fun x => x.1) (fun w => w.1) (fun _ => true)).Complete World.plain
      (fun (x, _) (w, _) => (relOutCtx x.1 w.1 ∧ x.2 = P_C'_sh_target) ∧ Accept () ())
      (fun x w => relOutCtx x.1 w.1 ∧ x.2 = P_C'_sh_target) 0 :=
    pureCheckReduction_complete fun _ _ h => ⟨rfl, h.1⟩
  have h3 := Reduction.Complete.frame relOutCtx
    (rangeProofAdv_complete prm.rpC' valsC' hvalsC' aC' bC' P_C'_sh_target hmatchC')
  have hchkEnd : (pureCheckReduction (S₁ := Alg1OutStmt G × Unit) (W₁ := Alg1OutWit ℓn ℓm ℓk × Unit)
      (fun x => x.1) (fun w => w.1) (fun _ => true)).Complete World.plain
      (fun (out, _) (wit, _) => relOutCtx out wit ∧ Accept () ()) relOutCtx 0 :=
    pureCheckReduction_complete fun _ _ h => ⟨rfl, h.1⟩
  have hround : (alg1RoundStageAdv p prm δ_g δ_h valsE valsC' aE bE aC' bC').Complete World.plain
      (fun mid wit => alg1LayerInRel p prm (mid.pA, mid.pB) wit ∧ wit = wit₀ ∧
        mid.pC = matrixCommit prm.gC (matrixIntCast p (wit.aInt * wit.bInt)))
      relOutCtx 0 := by
    have hall := ((h1.append h2).append (hchkMid.append h3)).append hchkEnd
    dsimp only [alg1RoundStageAdv]; simpa only [zero_add] using hall
  have hmm := alg1MatMulStage_complete p prm wit₀
  simpa only [alg1LayerAdv, zero_add] using (hmm.append hround)

/-! ### Reusable Adversarial Reductions for Algorithm 8 and FixedPointNetwork -/

/-- Adversarial `alg8SendY` adding `cY • prm.hY 0` to `P_Y`. -/
@[expose] noncomputable def alg8SendYAdv {ℓn ℓk r : ℕ} (p : ℕ) {G : Type}
    [AddCommMonoid G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G) (cY : ZMod p) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty [.prover G (OracleInterface.full G)]
      G (Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
      ((G × G) × G) (Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ × (Fin (2 ^ (ℓn + ℓk)) → ℕ)) where
  prover P_A A_int :=
    let Y_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ := Matrix.of fun i j => |A_int i j|
    let P_Y := matrixCommit prm.g (matrixIntCast p Y_int) + cY • prm.hY 0
    let valsY : Fin (2 ^ (ℓn + ℓk)) → ℕ := fun j => (matrixFlatFun Y_int j).toNat
    pure (show Cslib.ProbOracleComp Cslib.OracleSpec.empty _ from
      pure (P_Y, ((P_A, P_Y), P_Y), (A_int, valsY)))
  verifier := (alg8SendY p prm).verifier

/-- Adversarial `alg8SendBSample` adding `cB • prm.hY 0` to `P_B`. -/
@[expose] noncomputable def alg8SendBSampleAdv {ℓn ℓk r : ℕ} (p : ℕ) [Fact p.Prime] {G : Type}
    [AddCommMonoid G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G) (cB : ZMod p) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      [.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)]
      ((G × G) × Unit) (Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ × Unit)
      (Alg8OutStmt G × ReLUSumcheckStmt (ℓn + ℓk) (ZMod p) G)
      (Alg8OutWit ℓn ℓk × ReLUSumcheckWit (ℓn + ℓk) (ZMod p)) where
  prover x w :=
    let A_int := w.1
    let Y_int : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ := Matrix.of fun i j => |A_int i j|
    let B_int := matrixReLU A_int
    let P_B := matrixCommit prm.g (matrixIntCast p B_int) + cB • prm.hY 0
    let out : Alg8OutStmt G := ⟨x.1.1, x.1.2, P_B⟩
    let relWit : ReLUSumcheckWit (ℓn + ℓk) (ZMod p) :=
      ⟨matrixVecFunc (matrixIntCast p A_int), matrixVecFunc (matrixIntCast p Y_int)⟩
    pure (show Cslib.ProbOracleComp Cslib.OracleSpec.empty _ from
      pure (P_B, fun s => pure ((out, ⟨x.1.1, x.1.2, s⟩), (⟨A_int, B_int⟩, relWit))))
  verifier := (alg8SendBSample p prm).verifier

/-- Adversarial opening phase of Algorithm 7 using `polyCommitOpenAdv` on `P_Y`. -/
@[expose] noncomputable def reluSumcheckOpenPhaseAdv {v : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (prm : ReLUSumcheckParams v G)
    (y_adv : (Fin v → Bool) → F)
    (a_adv b_adv : (Fin v → F) → Fin (2 ^ v) → F) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (reluSumcheckOpenSpec v F G)
      (ReLUSumcheckStmt v F G × Sumcheck.Claim F v) (ReLUSumcheckWit v F)
      (ReLUSumcheckStmt v F G) (ReLUSumcheckWit v F) :=
  let stepA :=
    (pureCheckReduction
      (fun (x : ReLUSumcheckStmt v F G × Sumcheck.Claim F v) =>
        (x, (⟨x.1.pA, x.2.challenges⟩ : PolyCommitStmt v F G)))
      (fun (wit : ReLUSumcheckWit v F) => (wit, wit.a)) (fun _ => true)).append
      (Reduction.frame
        (Ctx := ReLUSumcheckStmt v F G × Sumcheck.Claim F v) (WCtx := ReLUSumcheckWit v F)
        (polyCommitOpenReduction e prm.gA prm.hA prm.u))
  let stepY :=
    ((pureCheckReduction
      (fun (x : (ReLUSumcheckStmt v F G × Sumcheck.Claim F v) × (PolyCommitOut v F G × Unit)) =>
        ((x.1, x.2.1.val), (⟨x.1.1.pY, x.1.2.challenges⟩ : PolyCommitStmt v F G)))
      (fun (w : ReLUSumcheckWit v F × (((Fin v → Bool) → F) × Unit)) => (w.1, w.1.y))
      (fun _ => true)).append
      (Reduction.frame
        (Ctx := (ReLUSumcheckStmt v F G × Sumcheck.Claim F v) × F) (WCtx := ReLUSumcheckWit v F)
        (polyCommitOpenAdv e prm.gY prm.hY prm.u
          (fun r => MvPolynomial.eval r (mle y_adv)) a_adv b_adv))).append
      (pureCheckReduction
        (fun (x : ((ReLUSumcheckStmt v F G × Sumcheck.Claim F v) × F) ×
            (PolyCommitOut v F G × Unit)) => x.1.1.1)
        (fun (w : ReLUSumcheckWit v F × (((Fin v → Bool) → F) × Unit)) => w.1)
        (fun (x : ((ReLUSumcheckStmt v F G × Sumcheck.Claim F v) × F) ×
            (PolyCommitOut v F G × Unit)) =>
          let idVal := ∏ i : Fin v,
            (x.1.1.1.s i * x.1.1.2.challenges i +
              (1 - x.1.1.1.s i) * (1 - x.1.1.2.challenges i))
          decide (x.1.1.2.value = idVal * (x.1.2 ^ 2 - x.2.1.val ^ 2))))
  stepA.append stepY

/-- Adversarial `reluDualSumcheckReduction` strategy. -/
@[expose] noncomputable def reluDualSumcheckAdv {v : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (prm : ReLUSumcheckParams v G)
    (y_adv : (Fin v → Bool) → F) (a_adv b_adv : (Fin v → F) → Fin (2 ^ v) → F) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (reluSumcheckSpec v F G)
      (ReLUSumcheckStmt v F G) (ReLUSumcheckWit v F)
      (ReLUSumcheckStmt v F G) (ReLUSumcheckWit v F) :=
  reluSumcheckRoundsPhase.append (reluSumcheckOpenPhaseAdv e prm y_adv a_adv b_adv)

/-- Zero-error completeness of `reluDualSumcheckAdv` when `P_Y_target` admits an adversarial
opening `(a_adv, b_adv)` evaluating to `mle wit₀.y`. -/
theorem reluDualSumcheckAdv_complete {v : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (prm : ReLUSumcheckParams v G)
    (P_Y_target : G) (wit₀ : ReLUSumcheckWit v F)
    (a_adv b_adv : (Fin v → F) → Fin (2 ^ v) → F)
    (hmatch : ∀ z : Fin v → F,
      polyCommitOpenP P_Y_target prm.hY (mleBasisVec z ∘ e.symm) =
        pedersenVecCommit prm.gY prm.hY (a_adv z) (b_adv z) ∧
      MvPolynomial.eval z (mle wit₀.y) = vecInner (a_adv z) (b_adv z)) :
    (reluDualSumcheckAdv (F := F) (G := G) e prm wit₀.y a_adv b_adv).Complete World.plain
      (fun st w => st.pA = vectorCommit prm.gA (w.a ∘ e.symm) ∧ st.pY = P_Y_target ∧
        (∀ b, w.a b ^ 2 = w.y b ^ 2) ∧ w = wit₀)
      (fun out w => out.pA = vectorCommit prm.gA (w.a ∘ e.symm) ∧ out.pY = P_Y_target ∧
        (∀ b, w.a b ^ 2 = w.y b ^ 2) ∧ w = wit₀) 0 := by
  let inv : ReLUSumcheckStmt v F G → ReLUSumcheckWit v F → Prop := fun st w =>
    st.pA = vectorCommit prm.gA (w.a ∘ e.symm) ∧ st.pY = P_Y_target ∧
    (∀ b, w.a b ^ 2 = w.y b ^ 2) ∧ w = wit₀
  have h1 := reluSumcheckClaimPhase_complete_of inv (fun _ _ h => h.2.2.1)
  have h2 := framedSumcheckRoundsReduction_complete (F := F) 3 v
    (fun (st : ReLUSumcheckStmt v F G) (wit : ReLUSumcheckWit v F) =>
      reluSumcheckPoly wit.a wit.y st.s)
    inv (fun st wit _ j => degreeOf_reluSumcheckPoly_le wit.a wit.y st.s j)
  have h12 := h1.append h2
  have hchkA :
      (pureCheckReduction
        (fun (x : ReLUSumcheckStmt v F G × Sumcheck.Claim F v) =>
          (x, (⟨x.1.pA, x.2.challenges⟩ : PolyCommitStmt v F G)))
        (fun (wit : ReLUSumcheckWit v F) => (wit, wit.a)) (fun _ => true)).Complete World.plain
        (fun (st, c_v) wit => inv st wit ∧
          MvPolynomial.eval c_v.challenges (reluSumcheckPoly wit.a wit.y st.s) = c_v.value)
        (fun (x, stA) (wit, fA) =>
          (inv x.1 wit ∧
            MvPolynomial.eval x.2.challenges (reluSumcheckPoly wit.a wit.y x.1.s) = x.2.value) ∧
          (fA = wit₀.a ∧ (x, stA).2.z = x.2.challenges ∧ polyCommitInRel e prm.gA stA fA)) 0 := by
    refine pureCheckReduction_complete fun ⟨st, c_v⟩ wit ⟨hst, hev⟩ => ?_
    have hw := hst.2.2.2; subst hw
    exact ⟨rfl, ⟨hst, hev⟩, rfl, rfl, hst.1⟩
  have hstepA := hchkA.append (polyCommitOpenReduction_frame_complete e prm.gA prm.hA prm.u
    (fun (x : ReLUSumcheckStmt v F G × Sumcheck.Claim F v) (wit : ReLUSumcheckWit v F) =>
      inv x.1 wit ∧
        MvPolynomial.eval x.2.challenges (reluSumcheckPoly wit.a wit.y x.1.s) = x.2.value)
    (fun _ => wit₀.a) (fun x => x.2.challenges))
  have hchkY :
      (pureCheckReduction
        (fun (x : (ReLUSumcheckStmt v F G × Sumcheck.Claim F v) ×
            (PolyCommitOut v F G × Unit)) =>
          ((x.1, x.2.1.val), (⟨x.1.1.pY, x.1.2.challenges⟩ : PolyCommitStmt v F G)))
        (fun (w : ReLUSumcheckWit v F × (((Fin v → Bool) → F) × Unit)) => (w.1, w.1.y))
        (fun _ => true)).Complete World.plain
        (fun (x, outA) (wit, fA) =>
          (inv x.1 wit ∧
            MvPolynomial.eval x.2.challenges (reluSumcheckPoly wit.a wit.y x.1.s) = x.2.value) ∧
          (fA.1 = wit₀.a ∧ outA.1.z = x.2.challenges ∧ polyCommitOutRel e prm.gA outA.1 fA.1))
        (fun ((x, va), stY) (wit, _) =>
          (inv x.1 wit ∧
            x.2.value = MvPolynomial.eval (Sum.elim x.1.s x.2.challenges) (idMatrixMLE v) *
              (va ^ 2 - MvPolynomial.eval x.2.challenges (mle wit.y) ^ 2)) ∧
          stY.P₁ = P_Y_target ∧ stY.z = x.2.challenges) 0 := by
    refine pureCheckReduction_complete fun ⟨⟨st, c_v⟩, ⟨outA, _⟩⟩ ⟨wit, ⟨fA, _⟩⟩
        ⟨⟨hst, hev⟩, ⟨hfA, hzA, _, hvalA⟩⟩ => ?_
    have hw := hst.2.2.2; subst hw
    dsimp only at hfA hzA hvalA
    rw [hfA, hzA] at hvalA
    rw [eval_reluSumcheckPoly] at hev
    refine ⟨rfl, ⟨hst, ?_⟩, hst.2.1, rfl⟩
    rw [← hev, hvalA]
  have hpcY := polyCommitOpenAdv_frame_complete e prm.gY prm.hY prm.u
    (fun r => MvPolynomial.eval r (mle wit₀.y)) a_adv b_adv P_Y_target hmatch
    (fun (x : (ReLUSumcheckStmt v F G × Sumcheck.Claim F v) × F) (wit : ReLUSumcheckWit v F) =>
      inv x.1.1 wit ∧
        x.1.2.value = MvPolynomial.eval (Sum.elim x.1.1.s x.1.2.challenges) (idMatrixMLE v) *
          (x.2 ^ 2 - MvPolynomial.eval x.1.2.challenges (mle wit.y) ^ 2))
    (fun x => x.1.2.challenges)
  have hstepY := hchkY.append hpcY
  have hchkFinal :
      (pureCheckReduction
        (fun (x : ((ReLUSumcheckStmt v F G × Sumcheck.Claim F v) × F) ×
            (PolyCommitOut v F G × Unit)) => x.1.1.1)
        (fun (w : ReLUSumcheckWit v F × (((Fin v → Bool) → F) × Unit)) => w.1)
        (fun (x : ((ReLUSumcheckStmt v F G × Sumcheck.Claim F v) × F) ×
            (PolyCommitOut v F G × Unit)) =>
          let idVal := ∏ i : Fin v,
            (x.1.1.1.s i * x.1.1.2.challenges i +
              (1 - x.1.1.1.s i) * (1 - x.1.1.2.challenges i))
          decide (x.1.1.2.value = idVal * (x.1.2 ^ 2 - x.2.1.val ^ 2)))).Complete World.plain
        (fun ((x, va), outY) (wit, _) =>
          (inv x.1 wit ∧
            x.2.value = MvPolynomial.eval (Sum.elim x.1.s x.2.challenges) (idMatrixMLE v) *
              (va ^ 2 - MvPolynomial.eval x.2.challenges (mle wit.y) ^ 2)) ∧
          outY.1.P₁ = P_Y_target ∧ outY.1.z = x.2.challenges ∧
            outY.1.val = MvPolynomial.eval x.2.challenges (mle wit₀.y))
        inv 0 := by
    refine pureCheckReduction_complete fun ⟨⟨⟨st, c_v⟩, va⟩, ⟨outY, _⟩⟩ ⟨wit, _⟩
        ⟨⟨hst, hval⟩, _, _, hvalY⟩ => ?_
    have hw := hst.2.2.2; subst hw
    dsimp only at hvalY hval
    have hdecide : c_v.value =
        (∏ i : Fin v, (st.s i * c_v.challenges i + (1 - st.s i) * (1 - c_v.challenges i))) *
          (va ^ 2 - outY.val ^ 2) := by
      rw [hval, hvalY, eval_idMatrixMLE]
    exact ⟨by simp [hdecide], hst⟩
  have hopen := hstepA.append (hstepY.append hchkFinal)
  rw [← reluSumcheckRoundsPhase_def] at h12
  have hall := h12.append hopen
  unfold reluDualSumcheckAdv reluSumcheckOpenPhaseAdv
  simpa only [zero_add] using hall

/-- Adversarial range-proof stage of Algorithm 8. -/
@[expose] noncomputable def alg8Stage1Adv {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G)
    (cY : ZMod p) (valsY : Fin (2 ^ (ℓn + ℓk)) → ℕ)
    (a₁ b₁ : ZMod p → Fin (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk))) → ZMod p) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (alg8RangeStageSpec ℓn ℓk r p G)
      G (Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
      ((G × G) × Unit) (Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ × Unit) :=
  (alg8SendYAdv p prm cY).append (Reduction.frame
    (Ctx := G × G) (WCtx := Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
    (rangeProofAdv (F := ZMod p) (G := G) prm.rpY valsY a₁ b₁))

/-- Adversarial sum-check stage of Algorithm 8. -/
@[expose] noncomputable def alg8Stage2Adv {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G)
    (cB : ZMod p) (y_adv : (Fin (ℓn + ℓk) → Bool) → ZMod p)
    (a₂ b₂ : (Fin (ℓn + ℓk) → ZMod p) → Fin (2 ^ (ℓn + ℓk)) → ZMod p) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      ([.prover G (OracleInterface.full G), .verifier (Fin (ℓn + ℓk) → ZMod p)] ++
        reluSumcheckSpec (ℓn + ℓk) (ZMod p) G)
      ((G × G) × Unit) (Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ × Unit)
      (Alg8OutStmt G × ReLUSumcheckStmt (ℓn + ℓk) (ZMod p) G)
      (Alg8OutWit ℓn ℓk × ReLUSumcheckWit (ℓn + ℓk) (ZMod p)) :=
  (alg8SendBSampleAdv p prm cB).append (Reduction.frame
    (Ctx := Alg8OutStmt G) (WCtx := Alg8OutWit ℓn ℓk)
    (reluDualSumcheckAdv (matrixBoolEquiv ℓn ℓk) prm.toReLU y_adv a₂ b₂))

/-- Adversarial `alg8LayerReduction` strategy. -/
@[expose] noncomputable def alg8LayerAdv {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G)
    (cY cB : ZMod p) (valsY : Fin (2 ^ (ℓn + ℓk)) → ℕ)
    (a₁ b₁ : ZMod p → Fin (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk))) → ZMod p)
    (y_adv : (Fin (ℓn + ℓk) → Bool) → ZMod p)
    (a₂ b₂ : (Fin (ℓn + ℓk) → ZMod p) → Fin (2 ^ (ℓn + ℓk)) → ZMod p) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (alg8LayerSpec ℓn ℓk r p G)
      G (Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
      (Alg8OutStmt G) (Alg8OutWit ℓn ℓk) :=
  ((alg8Stage1Adv p prm cY valsY a₁ b₁).append (alg8Stage2Adv p prm cB y_adv a₂ b₂)).append
    (pureCheckReduction
      (fun (x : Alg8OutStmt G × ReLUSumcheckStmt (ℓn + ℓk) (ZMod p) G) => x.1)
      (fun (w : Alg8OutWit ℓn ℓk × ReLUSumcheckWit (ℓn + ℓk) (ZMod p)) => w.1)
      (fun (x : Alg8OutStmt G × ReLUSumcheckStmt (ℓn + ℓk) (ZMod p) G) => by
        classical
        exact decide ((2 : ZMod p) • x.1.pB = x.1.pA + x.1.pY)))

/-- Adversarial full `algorithm8Reduction` strategy. -/
@[expose] noncomputable def alg8FullAdv {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G)
    (cY cB : ZMod p) (valsY : Fin (2 ^ (ℓn + ℓk)) → ℕ)
    (a₁ b₁ : ZMod p → Fin (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk))) → ZMod p)
    (y_adv : (Fin (ℓn + ℓk) → Bool) → ZMod p)
    (a₂ b₂ : (Fin (ℓn + ℓk) → ZMod p) → Fin (2 ^ (ℓn + ℓk)) → ZMod p) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty (algorithm8Spec ℓn ℓk r p G)
      Unit (Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ)
      (Alg8OutStmt G) (Alg8OutWit ℓn ℓk) :=
  (alg8InitSend p prm).append (alg8LayerAdv p prm cY cB valsY a₁ b₁ y_adv a₂ b₂)

/-- Definitional unfolding of `alg8FullAdv`. -/
theorem alg8FullAdv_def {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G)
    (cY cB : ZMod p) (valsY : Fin (2 ^ (ℓn + ℓk)) → ℕ)
    (a₁ b₁ : ZMod p → Fin (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk))) → ZMod p)
    (y_adv : (Fin (ℓn + ℓk) → Bool) → ZMod p)
    (a₂ b₂ : (Fin (ℓn + ℓk) → ZMod p) → Fin (2 ^ (ℓn + ℓk)) → ZMod p) :
    alg8FullAdv p prm cY cB valsY a₁ b₁ y_adv a₂ b₂ =
      (alg8InitSend p prm).append (alg8LayerAdv p prm cY cB valsY a₁ b₁ y_adv a₂ b₂) := rfl

private theorem reluDualSumcheckAdv_verifier_eq {v : ℕ} {F G : Type}
    [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (prm : ReLUSumcheckParams v G)
    (y_adv : (Fin v → Bool) → F) (a_adv b_adv : (Fin v → F) → Fin (2 ^ v) → F) :
    (reluDualSumcheckReduction e prm).verifier =
      (reluDualSumcheckAdv e prm y_adv a_adv b_adv).verifier := by
  rw [reluDualSumcheckReduction_def, reluSumcheckOpenPhase_def]
  unfold reluDualSumcheckAdv reluSumcheckOpenPhaseAdv
  refine verifier_append_congr rfl (verifier_append_congr rfl (verifier_append_congr
    (verifier_append_congr rfl (verifier_frame_congr
      (polyCommitOpenAdv_verifier_eq _ _ _ _ _ _ _))) rfl))

/-- Verifier identity between `alg8LayerReduction` and `alg8LayerAdv`. -/
theorem alg8LayerAdv_verifier_eq {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G)
    (cY cB : ZMod p) (valsY : Fin (2 ^ (ℓn + ℓk)) → ℕ)
    (a₁ b₁ : ZMod p → Fin (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk))) → ZMod p)
    (y_adv : (Fin (ℓn + ℓk) → Bool) → ZMod p)
    (a₂ b₂ : (Fin (ℓn + ℓk) → ZMod p) → Fin (2 ^ (ℓn + ℓk)) → ZMod p) :
    (alg8LayerReduction p prm).verifier =
      (alg8LayerAdv p prm cY cB valsY a₁ b₁ y_adv a₂ b₂).verifier := by
  rw [alg8LayerReduction_def, alg8Stage1_def, alg8Stage2_def]
  unfold alg8LayerAdv alg8Stage1Adv alg8Stage2Adv
  refine verifier_append_congr (verifier_append_congr
    (verifier_append_congr rfl (verifier_frame_congr (rangeProofAdv_verifier_eq _ _ _ _)))
    (verifier_append_congr rfl (verifier_frame_congr
      (reluDualSumcheckAdv_verifier_eq _ _ _ _ _)))) rfl

/-- Verifier identity between `algorithm8Reduction` and `alg8FullAdv`. -/
theorem alg8FullAdv_verifier_eq {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G)
    (cY cB : ZMod p) (valsY : Fin (2 ^ (ℓn + ℓk)) → ℕ)
    (a₁ b₁ : ZMod p → Fin (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk))) → ZMod p)
    (y_adv : (Fin (ℓn + ℓk) → Bool) → ZMod p)
    (a₂ b₂ : (Fin (ℓn + ℓk) → ZMod p) → Fin (2 ^ (ℓn + ℓk)) → ZMod p) :
    (algorithm8Reduction p prm).verifier =
      (alg8FullAdv p prm cY cB valsY a₁ b₁ y_adv a₂ b₂).verifier :=
  verifier_append_congr rfl (alg8LayerAdv_verifier_eq p prm cY cB valsY a₁ b₁ y_adv a₂ b₂)

/-- Zero-error completeness of `alg8LayerAdv` outputting a forged `out.pB` outside `span(prm.g)`. -/
theorem alg8LayerAdv_complete {ℓn ℓk r : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G] (prm : Alg8Params ℓn ℓk r G)
    (A₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ) (cY cB : ZMod p)
    (hc : (2 : ZMod p) * cB = cY)
    (valsY : Fin (2 ^ (ℓn + ℓk)) → ℕ)
    (hvalsY_eq : valsY = fun j =>
      (matrixFlatFun (Matrix.of fun i k => |A₀ i k|) j).toNat)
    (hvalsY_lt : ∀ j, valsY j < 2 ^ r)
    (a₁ b₁ : ZMod p → Fin (2 ^ Nat.clog 2 (2 ^ (ℓn + ℓk))) → ZMod p)
    (a₂ b₂ : (Fin (ℓn + ℓk) → ZMod p) → Fin (2 ^ (ℓn + ℓk)) → ZMod p)
    (hmatch1 : ∀ z : ZMod p,
      let P_Y_target := matrixCommit prm.g (matrixIntCast p (Matrix.of fun i j => |A₀ i j|)) +
        cY • prm.hY 0
      P_Y_target + vectorCommit (prm.rpY.hM ∘ finToClog) (zPowVec z) =
        pedersenVecCommit prm.rpY.gM prm.rpY.hM (a₁ z) (b₁ z) ∧
      rangeQ z (fun j => (valsY j : ZMod p)) = vecInner (a₁ z) (b₁ z))
    (hmatch2 : ∀ z : Fin (ℓn + ℓk) → ZMod p,
      let P_Y_target := matrixCommit prm.g (matrixIntCast p (Matrix.of fun i j => |A₀ i j|)) +
        cY • prm.hY 0
      let y₀ := matrixVecFunc (matrixIntCast p (Matrix.of fun i j => |A₀ i j|))
      polyCommitOpenP P_Y_target prm.hY (mleBasisVec z ∘ (matrixBoolEquiv ℓn ℓk).symm) =
        pedersenVecCommit prm.toReLU.gY prm.toReLU.hY (a₂ z) (b₂ z) ∧
      MvPolynomial.eval z (mle y₀) = vecInner (a₂ z) (b₂ z)) :
    let y₀ := matrixVecFunc (matrixIntCast p (Matrix.of fun i j => |A₀ i j|))
    (alg8LayerAdv p prm cY cB valsY a₁ b₁ y₀ a₂ b₂).Complete World.plain
      (fun P_A A_int => alg8LayerInRel p prm P_A A_int ∧ A_int = A₀)
      (fun out wit => wit.aInt = A₀ ∧
        out.pB = matrixCommit prm.g (matrixIntCast p (matrixReLU A₀)) + cB • prm.hY 0) 0 := by
  subst hvalsY_eq
  let Y₀ : Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ := Matrix.of fun i j => |A₀ i j|
  let P_Y_target : G := matrixCommit prm.g (matrixIntCast p Y₀) + cY • prm.hY 0
  let wit₀ : ReLUSumcheckWit (ℓn + ℓk) (ZMod p) :=
    ⟨matrixVecFunc (matrixIntCast p A₀), matrixVecFunc (matrixIntCast p Y₀)⟩
  let ctxRel : G × G → Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ → Prop := fun (P_A, P_Y) A_int =>
    alg8LayerInRel p prm P_A A_int ∧ A_int = A₀ ∧ P_Y = P_Y_target
  have h1a : (alg8SendYAdv p prm cY).Complete World.plain
      (fun P_A A_int => alg8LayerInRel p prm P_A A_int ∧ A_int = A₀)
      (fun (P_AY, P_Y) (A_int, _) => ctxRel P_AY A_int ∧ P_Y = P_Y_target) 0 := by
    intro P_A A_int ⟨hrel, hA₀⟩
    subst A_int
    rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
    simp only [alg8SendYAdv, runStrategy, plainLaw_bind, plainLaw_pure, _root_.PMF.pure_bind,
      Verifier.outputOn]
    exact le_of_eq ((PMF.toOuterMeasure_pure_apply _ _).trans
      (ite_eq_right fun h => h ⟨rfl, ⟨hrel, rfl, rfl⟩, rfl⟩))
  have h1b := Reduction.Complete.frame (Ctx := G × G)
    (WCtx := Matrix (Fin (2 ^ ℓn)) (Fin (2 ^ ℓk)) ℤ) ctxRel
    (rangeProofAdv_complete prm.rpY
      (fun j => (matrixFlatFun (Matrix.of fun i k => |A₀ i k|) j).toNat)
      hvalsY_lt a₁ b₁ P_Y_target hmatch1)
  have h1 := h1a.append h1b
  let relOutMid : Alg8OutStmt G → Alg8OutWit ℓn ℓk → Prop := fun out wit =>
    wit.aInt = A₀ ∧
      out.pB = matrixCommit prm.g (matrixIntCast p (matrixReLU A₀)) + cB • prm.hY 0 ∧
      (2 : ZMod p) • out.pB = out.pA + out.pY
  have h2a : (alg8SendBSampleAdv p prm cB).Complete World.plain
      (fun (P_AY, _) (A_int, _) => ctxRel P_AY A_int ∧ True)
      (fun (out, rsSt) (wit, rsWit) =>
        relOutMid out wit ∧
          (rsSt.pA = vectorCommit prm.toReLU.gA (rsWit.a ∘ (matrixBoolEquiv ℓn ℓk).symm) ∧
            rsSt.pY = P_Y_target ∧ (∀ b, rsWit.a b ^ 2 = rsWit.y b ^ 2) ∧ rsWit = wit₀)) 0 := by
    rintro ⟨⟨P_A, P_Y⟩, ⟨⟩⟩ ⟨A_int, ⟨⟩⟩ ⟨⟨hrel, hA₀, hPY⟩, _⟩
    subst A_int
    rw [Reduction.run, World.plain_eval_execute, PMF.toOuterMeasure_map_apply]
    simp only [alg8SendBSampleAdv, runStrategy, plainLaw_bind, plainLaw_pure, plainLaw_sample,
      _root_.PMF.pure_bind, _root_.PMF.bind_bind, PMF.toOuterMeasure_bind_apply]
    refine Cslib.Probability.PMF.tsum_mul_le_of_forall_le _ fun s => le_of_eq <|
      (PMF.toOuterMeasure_pure_apply _ _).trans <| ite_eq_right fun h => h ?_
    refine ⟨rfl, ⟨rfl, rfl, ?_⟩, ?_, hPY, ?_, rfl⟩
    · have hhon : (2 : ZMod p) • matrixCommit prm.g (matrixIntCast p (matrixReLU A₀)) =
          matrixCommit prm.g (matrixIntCast p A₀) + matrixCommit prm.g (matrixIntCast p Y₀) := by
        rw [matrixCommit_def, matrixCommit_def, matrixCommit_def]
        refine algorithm8_relu_commit_eq prm.g _ _ _ fun j => ?_
        have h2 := two_mul_intReLU (matrixFlatFun A₀ j)
        have h2_z : ((2 * intReLU (matrixFlatFun A₀ j) : ℤ) : ZMod p) =
            ((matrixFlatFun A₀ j + |matrixFlatFun A₀ j| : ℤ) : ZMod p) :=
          congrArg Int.cast h2
        simpa only [matrixFlatFun_intCast, matrixFlatFun_apply, matrixReLU_apply,
          matrixIntCast_entry, Y₀, Matrix.of_apply, Int.cast_mul, Int.cast_ofNat, Int.cast_add]
          using h2_z
      rw [smul_add, smul_smul, hc, hrel.1, hPY, hhon, add_assoc]
    · rw [Alg8Params.toReLU_def]
      rw [matrixVecFunc_comp_symm]
      exact hrel.1
    · intro b
      simp only [matrixVecFunc_apply, matrixFunc_apply]
      have hsq_z : ((A₀ (bitsToFin ℓn ((b ∘ finSumFinEquiv) ∘ Sum.inl))
          (bitsToFin ℓk ((b ∘ finSumFinEquiv) ∘ Sum.inr)) ^ 2 : ℤ) : ZMod p) =
          ((|A₀ (bitsToFin ℓn ((b ∘ finSumFinEquiv) ∘ Sum.inl))
            (bitsToFin ℓk ((b ∘ finSumFinEquiv) ∘ Sum.inr))| ^ 2 : ℤ) : ZMod p) :=
        congrArg Int.cast (sq_abs _).symm
      simpa only [Y₀, matrixIntCast_entry, Matrix.of_apply, Int.cast_pow] using hsq_z
  have h2b := Reduction.Complete.frame (Ctx := Alg8OutStmt G) (WCtx := Alg8OutWit ℓn ℓk)
    relOutMid (reluDualSumcheckAdv_complete (matrixBoolEquiv ℓn ℓk) prm.toReLU P_Y_target wit₀
      a₂ b₂ hmatch2)
  have h2 := h2a.append h2b
  have h12 := h1.append h2
  have hchk :
      (pureCheckReduction
        (fun (x : Alg8OutStmt G × ReLUSumcheckStmt (ℓn + ℓk) (ZMod p) G) => x.1)
        (fun (w : Alg8OutWit ℓn ℓk × ReLUSumcheckWit (ℓn + ℓk) (ZMod p)) => w.1)
        (fun (x : Alg8OutStmt G × ReLUSumcheckStmt (ℓn + ℓk) (ZMod p) G) => by
          classical
          exact decide ((2 : ZMod p) • x.1.pB = x.1.pA + x.1.pY))).Complete World.plain
        (fun (out, rsSt) (wit, rsWit) =>
          relOutMid out wit ∧
            (rsSt.pA = vectorCommit prm.toReLU.gA (rsWit.a ∘ (matrixBoolEquiv ℓn ℓk).symm) ∧
              rsSt.pY = P_Y_target ∧ (∀ b, rsWit.a b ^ 2 = rsWit.y b ^ 2) ∧ rsWit = wit₀))
        (fun out wit => wit.aInt = A₀ ∧
          out.pB = matrixCommit prm.g (matrixIntCast p (matrixReLU A₀)) + cB • prm.hY 0) 0 := by
    refine pureCheckReduction_complete fun ⟨out, _⟩ ⟨wit, _⟩ ⟨⟨hA, hPB, h2P⟩, _⟩ => ?_
    refine ⟨?_, hA, hPB⟩
    classical
    simp [h2P]
  have hall := h12.append hchk
  dsimp only [alg8LayerAdv, alg8Stage1Adv, alg8Stage2Adv]
  simpa only [zero_add] using hall

/-- Adversarial wrapper around `alg8LayerAdv` matching `reluStepReduction`. -/
@[expose] noncomputable def reluStepAdv {d_in r batch : ℕ} (p : ℕ) [hp : Fact p.Prime]
    {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (prm : Alg8Params (Nat.clog 2 d_in) (Nat.clog 2 batch) r G)
    (cY cB : ZMod p) (valsY : Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → ℕ)
    (a₁ b₁ : ZMod p → Fin (2 ^ Nat.clog 2 (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch))) → ZMod p)
    (y_adv : (Fin (Nat.clog 2 d_in + Nat.clog 2 batch) → Bool) → ZMod p)
    (a₂ b₂ : (Fin (Nat.clog 2 d_in + Nat.clog 2 batch) → ZMod p) →
      Fin (2 ^ (Nat.clog 2 d_in + Nat.clog 2 batch)) → ZMod p) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      (alg8LayerSpec (Nat.clog 2 d_in) (Nat.clog 2 batch) r p G)
      G (Matrix (Fin (2 ^ Nat.clog 2 d_in)) (Fin (2 ^ Nat.clog 2 batch)) ℤ)
      G (Matrix (Fin (2 ^ Nat.clog 2 d_in)) (Fin (2 ^ Nat.clog 2 batch)) ℤ) :=
  netMapIO id id (fun out => out.pB) (fun wit => wit.bInt)
    (alg8LayerAdv p prm cY cB valsY a₁ b₁ y_adv a₂ b₂)

/-- Adversarial 2-layer `FixedPointNetwork` reduction (`consMatMul` followed by `consReLU`) sharing
`prm₂.rpY.gM = prm₁.rpE.gM` so `prm₂.g = prm₁.gC` definitionally. -/
@[expose] noncomputable def networkTwoLayerAdv {t s p r batch d_in d_mid : ℕ}
    [hp : Fact p.Prime] {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (W : Matrix (Fin d_mid) (Fin d_in) ℤ)
    (prm₁ : Alg1Params (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t G)
    (hA₂ hY₂ : Fin (2 ^ (Nat.clog 2 d_mid + Nat.clog 2 batch)) → G) (u₂ : G)
    (rpY_hM : Fin (2 ^ Nat.clog 2 (2 ^ (Nat.clog 2 d_mid + Nat.clog 2 batch))) → G)
    (rpY_gMN rpY_hMN :
      Fin (2 ^ Nat.clog 2 (2 ^ (Nat.clog 2 d_mid + Nat.clog 2 batch) * r)) → G)
    (cY cB : ZMod p) (valsY : Fin (2 ^ (Nat.clog 2 d_mid + Nat.clog 2 batch)) → ℕ)
    (a₁ b₁ : ZMod p → Fin (2 ^ Nat.clog 2 (2 ^ (Nat.clog 2 d_mid + Nat.clog 2 batch))) → ZMod p)
    (y_adv : (Fin (Nat.clog 2 d_mid + Nat.clog 2 batch) → Bool) → ZMod p)
    (a₂ b₂ : (Fin (Nat.clog 2 d_mid + Nat.clog 2 batch) → ZMod p) →
      Fin (2 ^ (Nat.clog 2 d_mid + Nat.clog 2 batch)) → ZMod p) :
    Reduction Cslib.OracleSpec.empty Cslib.OracleSpec.empty
      (networkSpec t s p r batch (FixedPointNetwork.consMatMul W (.consReLU .nil)) (G := G))
      Unit (Matrix (Fin d_in) (Fin batch) ℤ)
      G (Matrix (Fin (2 ^ Nat.clog 2 d_mid)) (Fin (2 ^ Nat.clog 2 batch)) ℤ) :=
  let prm₂ : Alg8Params (Nat.clog 2 d_mid) (Nat.clog 2 batch) r G :=
    ⟨hA₂, hY₂, u₂, ⟨prm₁.rpE.gM, rpY_hM, rpY_gMN, rpY_hMN, u₂⟩⟩
  (networkInitSend p prm₁.gB).append
    ((matMulStepReduction p W prm₁).append
      ((reluStepAdv p prm₂ cY cB valsY a₁ b₁ y_adv a₂ b₂).append
        (pureCheckReduction id id (fun _ => true))))

/-- Definitional unfolding of `networkTwoLayerAdv`. -/
theorem networkTwoLayerAdv_def {t s p r batch d_in d_mid : ℕ}
    [hp : Fact p.Prime] {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (W : Matrix (Fin d_mid) (Fin d_in) ℤ)
    (prm₁ : Alg1Params (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t G)
    (hA₂ hY₂ : Fin (2 ^ (Nat.clog 2 d_mid + Nat.clog 2 batch)) → G) (u₂ : G)
    (rpY_hM : Fin (2 ^ Nat.clog 2 (2 ^ (Nat.clog 2 d_mid + Nat.clog 2 batch))) → G)
    (rpY_gMN rpY_hMN :
      Fin (2 ^ Nat.clog 2 (2 ^ (Nat.clog 2 d_mid + Nat.clog 2 batch) * r)) → G)
    (cY cB : ZMod p) (valsY : Fin (2 ^ (Nat.clog 2 d_mid + Nat.clog 2 batch)) → ℕ)
    (a₁ b₁ : ZMod p → Fin (2 ^ Nat.clog 2 (2 ^ (Nat.clog 2 d_mid + Nat.clog 2 batch))) → ZMod p)
    (y_adv : (Fin (Nat.clog 2 d_mid + Nat.clog 2 batch) → Bool) → ZMod p)
    (a₂ b₂ : (Fin (Nat.clog 2 d_mid + Nat.clog 2 batch) → ZMod p) →
      Fin (2 ^ (Nat.clog 2 d_mid + Nat.clog 2 batch)) → ZMod p) :
    let prm₂ : Alg8Params (Nat.clog 2 d_mid) (Nat.clog 2 batch) r G :=
      ⟨hA₂, hY₂, u₂, ⟨prm₁.rpE.gM, rpY_hM, rpY_gMN, rpY_hMN, u₂⟩⟩
    networkTwoLayerAdv W prm₁ hA₂ hY₂ u₂ rpY_hM rpY_gMN rpY_hMN
      cY cB valsY a₁ b₁ y_adv a₂ b₂ =
      (networkInitSend p prm₁.gB).append
        ((matMulStepReduction p W prm₁).append
          ((reluStepAdv p prm₂ cY cB valsY a₁ b₁ y_adv a₂ b₂).append
            (pureCheckReduction id id (fun _ => true)))) := rfl

/-- Verifier identity between `networkReduction` on `consMatMul W (consReLU nil)` and
`networkTwoLayerAdv`. -/
theorem networkTwoLayerAdv_verifier_eq {t s p r batch d_in d_mid : ℕ}
    [hp : Fact p.Prime] {G : Type} [AddCommGroup G] [Module (ZMod p) G]
    (W : Matrix (Fin d_mid) (Fin d_in) ℤ)
    (prm₁ : Alg1Params (Nat.clog 2 d_mid) (Nat.clog 2 d_in) (Nat.clog 2 batch) s t G)
    (hA₂ hY₂ : Fin (2 ^ (Nat.clog 2 d_mid + Nat.clog 2 batch)) → G) (u₂ : G)
    (rpY_hM : Fin (2 ^ Nat.clog 2 (2 ^ (Nat.clog 2 d_mid + Nat.clog 2 batch))) → G)
    (rpY_gMN rpY_hMN :
      Fin (2 ^ Nat.clog 2 (2 ^ (Nat.clog 2 d_mid + Nat.clog 2 batch) * r)) → G)
    (cY cB : ZMod p) (valsY : Fin (2 ^ (Nat.clog 2 d_mid + Nat.clog 2 batch)) → ℕ)
    (a₁ b₁ : ZMod p → Fin (2 ^ Nat.clog 2 (2 ^ (Nat.clog 2 d_mid + Nat.clog 2 batch))) → ZMod p)
    (y_adv : (Fin (Nat.clog 2 d_mid + Nat.clog 2 batch) → Bool) → ZMod p)
    (a₂ b₂ : (Fin (Nat.clog 2 d_mid + Nat.clog 2 batch) → ZMod p) →
      Fin (2 ^ (Nat.clog 2 d_mid + Nat.clog 2 batch)) → ZMod p) :
    let prm₂ : Alg8Params (Nat.clog 2 d_mid) (Nat.clog 2 batch) r G :=
      ⟨hA₂, hY₂, u₂, ⟨prm₁.rpE.gM, rpY_hM, rpY_gMN, rpY_hMN, u₂⟩⟩
    (networkReduction (t := t) (s := s) (p := p) (r := r) (batch := batch)
      (NetworkParams.consMatMul (W := W) prm₁
        (NetworkParams.consReLU prm₂ (.nil prm₂.g)))).verifier =
      (networkTwoLayerAdv W prm₁ hA₂ hY₂ u₂ rpY_hM rpY_gMN rpY_hMN
        cY cB valsY a₁ b₁ y_adv a₂ b₂).verifier := by
  intro prm₂
  have hstep : (reluStepReduction p prm₂).verifier =
      (reluStepAdv p prm₂ cY cB valsY a₁ b₁ y_adv a₂ b₂).verifier := by
    rw [reluStepReduction_def]
    unfold reluStepAdv
    rw [netMapIO_verifier_eq, netMapIO_verifier_eq,
      alg8LayerAdv_verifier_eq p prm₂ cY cB valsY a₁ b₁ y_adv a₂ b₂]
  have h0 : networkReduction (t := t) (s := s) (p := p) (r := r) (batch := batch)
      (NetworkParams.consMatMul (W := W) prm₁ (NetworkParams.consReLU prm₂ (.nil prm₂.g))) =
      (networkInitSend p prm₁.gB).append
        ((matMulStepReduction p W prm₁).append
          ((reluStepReduction p prm₂).append (pureCheckReduction id id (fun _ => true)))) := by
    rw [networkReduction_def]
    congr 1
  rw [h0, networkTwoLayerAdv_def]
  exact verifier_append_congr rfl (verifier_append_congr rfl (verifier_append_congr hstep rfl))

end Papers.arxiv_2505_17623
