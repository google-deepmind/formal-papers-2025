module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjam Garg, Sam Gunn, Mingyuan Wang,
   "Black-Box Crypto is Useless for Pseudorandom Codes", arXiv:2506.01854,
   https://arxiv.org/abs/2506.01854. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Cslib.Foundations.Data.BitString
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Oracle
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Probability.IID
public import Papers.arxiv_2506_01854.Hypercontractivity
import CslibFrontier.Computability.Probabilistic.QueryBounds
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Linarith

/-!
# Pseudorandom Codes and Crypto Oracles

Formalizes Section 3.3 and Section 3.4 (`03-prelims.tex`, `arXiv:2506.01854`) of Garg, Gunn, and
Wang:

- **Definition 1 (`03-prelims.tex:84-111`)**: `PrivateKeyPRC`, a private-key
  `(δ, ε, μ)` pseudorandom error-correcting code over an alphabet `Σ` and channel `E`, together
  with the zero-bit binary specialization `StandardZeroBitPRC` (and its local-state encoder
  generalization `LocalStateZeroBitPRC`) and the reduction `PrivateKeyPRC.toStandardZeroBit`.
- **Random-oracle zero-bit PRCs**: `ROZeroBitPRC` and `QueryFreeKeyGenROPRC` over `ProbOracleComp`,
  with completeness, soundness, and secret-RO `m`-sample statistical pseudorandomness.
- **Definition 2 (`03-prelims.tex:218-220`)**: `CryptoOracle`, a stateless polynomial-time
  deterministic Turing machine with oracle access to a secret random function `R : {0,1}^* → {0,1}`,
  backed by `Cslib.Probability.IsOraclePPTOn`, together with injective length-bounded padding
  `padWord` and PRCs relative to a crypto oracle (and optional deterministic auxiliary oracle such
  as `PSPACE`).
-/

public section

namespace Papers.arxiv_2506_01854

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal

/-! ### Private-key pseudorandom codes (Definition 1) -/

/-- **Definition 1 (`03-prelims.tex:84-111`)**: A private-key pseudorandom
error-correcting code over finite alphabet `Alph` and channel `channel`, parameterized by security
parameter `lam : ℕ`. -/
structure PrivateKeyPRC (Alph : Type) [Fintype Alph] [DecidableEq Alph] [Nonempty Alph] where
  /-- Key length `ℓ(λ)`. -/
  keyLen : ℕ → ℕ
  /-- Message length `k(λ)`. -/
  msgLen : ℕ → ℕ
  /-- Codeword length `n(λ)`. -/
  codeLen : ℕ → ℕ
  /-- Key generation algorithm `KeyGen(1^λ)` sampling a secret key in `{0,1}^{ℓ(λ)}`. -/
  keyGen : ∀ lam, PMF (BitString (keyLen lam))
  /-- Encoding algorithm `Enc(sk, m)` mapping a key and message in `Alph^{k(λ)}` to
  `Alph^{n(λ)}`. -/
  enc : ∀ lam, BitString (keyLen lam) → (Fin (msgLen lam) → Alph) → PMF (Fin (codeLen lam) → Alph)
  /-- Decoding algorithm `Dec(sk, c)` returning either a message in `Alph^{k(λ)}` or `none`
  (`⊥`). -/
  dec : ∀ lam, BitString (keyLen lam) → (Fin (codeLen lam) → Alph) →
    PMF (Option (Fin (msgLen lam) → Alph))

namespace PrivateKeyPRC

variable {Alph : Type} [Fintype Alph] [DecidableEq Alph] [Nonempty Alph]

/-- Completeness probability of a `PrivateKeyPRC` at security parameter `lam` and message `m`
under channel `channel`. -/
@[expose] noncomputable def completenessProb (C : PrivateKeyPRC Alph)
    (channel : ∀ lam, (Fin (C.codeLen lam) → Alph) → PMF (Fin (C.codeLen lam) → Alph))
    (lam : ℕ) (m : Fin (C.msgLen lam) → Alph) : ℝ :=
  (((C.keyGen lam).bind fun sk =>
    (C.enc lam sk m).bind fun c =>
    (channel lam c).bind fun ctilde =>
    (C.dec lam sk ctilde).map fun out => decide (out = some m)) true).toReal

/-- `δ`-completeness (robustness) at security parameter `lam`: for every message `m`, decoding a
channel-corrupted encoding recovers `m` with probability at least `1 - δ`. -/
@[expose] def IsComplete (C : PrivateKeyPRC Alph)
    (channel : ∀ lam, (Fin (C.codeLen lam) → Alph) → PMF (Fin (C.codeLen lam) → Alph))
    (lam : ℕ) (δ : ℝ) : Prop :=
  ∀ m : Fin (C.msgLen lam) → Alph, 1 - δ ≤ C.completenessProb channel lam m

/-- Soundness probability of a `PrivateKeyPRC` at security parameter `lam` and fixed string `c*`:
probability that `Dec(sk, c*) = ⊥`. -/
@[expose] noncomputable def soundnessProb (C : PrivateKeyPRC Alph)
    (lam : ℕ) (cStar : Fin (C.codeLen lam) → Alph) : ℝ :=
  (((C.keyGen lam).bind fun sk =>
    (C.dec lam sk cStar).map fun out => decide (out = none)) true).toReal

/-- `μ`-soundness at security parameter `lam`: for every fixed `c*`, `Dec(sk, c*) = ⊥` with
probability at least `1 - μ`. -/
@[expose] def IsSound (C : PrivateKeyPRC Alph) (lam : ℕ) (μ : ℝ) : Prop :=
  ∀ cStar : Fin (C.codeLen lam) → Alph, 1 - μ ≤ C.soundnessProb lam cStar

/-- `q`-query statistical `ε`-pseudorandomness at security parameter `lam`: for any `q` messages
`ms`, the joint distribution of `q` fresh encodings under a shared key is `ε`-close to uniform. -/
@[expose] def IsStatisticallyPseudorandom (C : PrivateKeyPRC Alph) (lam q : ℕ) (ε : ℝ) : Prop :=
  ∀ ms : Fin q → (Fin (C.msgLen lam) → Alph),
    dist ((C.keyGen lam).bind fun sk => PMF.piFin fun i => C.enc lam sk (ms i))
      (PMF.uniformOfFintype (Fin q → (Fin (C.codeLen lam) → Alph))) ≤ ε

end PrivateKeyPRC

/-! ### Zero-bit binary PRCs in the standard model -/

/-- A fixed-parameter zero-bit binary PRC in the standard model with key length `ℓ` and codeword
length `n`. The decoder outputs `true` (`1`, accept) or `false` (`⊥`, reject). -/
structure StandardZeroBitPRC (ℓ n : ℕ) where
  /-- Key generation sampling an `ℓ`-bit secret key. -/
  keyGen : PMF (BitString ℓ)
  /-- Encoding algorithm producing an `n`-bit codeword. -/
  enc : BitString ℓ → PMF (BitString n)
  /-- Decoding algorithm returning `true` (`1`) or `false` (`⊥`). -/
  dec : BitString ℓ → BitString n → PMF Bool

namespace StandardZeroBitPRC

/-- Completeness probability of a standard-model zero-bit PRC under `N_ρ`. -/
@[expose] noncomputable def completenessProb {ℓ n : ℕ} (C : StandardZeroBitPRC ℓ n)
    (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) : ℝ :=
  ((C.keyGen.bind fun sk =>
    (C.enc sk).bind fun c =>
    (bscChannel ρ hρ0 hρ1 c).bind fun ctilde =>
    C.dec sk ctilde) true).toReal

/-- Soundness probability at a fixed string `c*`: `Pr[Dec(sk, c*) = false]`. -/
@[expose] noncomputable def soundnessProb {ℓ n : ℕ} (C : StandardZeroBitPRC ℓ n)
    (cStar : BitString n) : ℝ :=
  ((C.keyGen.bind fun sk => C.dec sk cStar) false).toReal

/-- Joint distribution of `m` independent encodings under a shared key. -/
@[expose] noncomputable def multiEncDist {ℓ n : ℕ} (C : StandardZeroBitPRC ℓ n) (m : ℕ) :
    PMF (Fin m → BitString n) :=
  C.keyGen.bind fun sk => PMF.iid (C.enc sk) m

/-- Characterization of `StandardZeroBitPRC.completenessProb` as a bind probability. -/
theorem completenessProb_eq_bind_apply {ℓ n : ℕ} (C : StandardZeroBitPRC ℓ n)
    (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) :
    C.completenessProb ρ hρ0 hρ1 =
      ((C.keyGen.bind fun sk =>
        (C.enc sk).bind fun c =>
        (bscChannel ρ hρ0 hρ1 c).bind fun ctilde =>
        C.dec sk ctilde) true).toReal := rfl

/-- Characterization of `StandardZeroBitPRC.soundnessProb` as a bind probability. -/
theorem soundnessProb_eq_bind_apply {ℓ n : ℕ} (C : StandardZeroBitPRC ℓ n)
    (cStar : BitString n) :
    C.soundnessProb cStar = ((C.keyGen.bind fun sk => C.dec sk cStar) false).toReal := rfl

/-- Characterization of `StandardZeroBitPRC.multiEncDist` as a keyed i.i.d. bind. -/
theorem multiEncDist_eq_bind {ℓ n : ℕ} (C : StandardZeroBitPRC ℓ n) (m : ℕ) :
    C.multiEncDist m = C.keyGen.bind fun sk => PMF.iid (C.enc sk) m := rfl

end StandardZeroBitPRC

/-- A fixed-parameter zero-bit binary PRC in the standard model whose encoder may hold local
private state `EncState` across multiple encoding calls (initialized from the shared `ℓ`-bit key
`sk`), while sharing only `sk` with the decoder. When `EncState = Unit` and `initEnc _ = pure ()`,
this reduces to a stateless `StandardZeroBitPRC`. -/
structure LocalStateZeroBitPRC (ℓ n : ℕ) where
  /-- Encoder-local state type (not shared with the decoder). -/
  EncState : Type
  /-- Key generation sampling the shared `ℓ`-bit secret key. -/
  keyGen : PMF (BitString ℓ)
  /-- Local initialization of encoder state given the shared key. -/
  initEnc : BitString ℓ → PMF EncState
  /-- Single encoding step using the shared key and encoder-local state. -/
  encStep : BitString ℓ → EncState → PMF (BitString n)
  /-- Decoding algorithm using only the shared key `sk`. -/
  dec : BitString ℓ → BitString n → PMF Bool

namespace LocalStateZeroBitPRC

/-- Marginal single-codeword encoder obtained by initializing local state once. -/
@[expose] noncomputable def singleEnc {ℓ n : ℕ} (C : LocalStateZeroBitPRC ℓ n)
    (sk : BitString ℓ) : PMF (BitString n) :=
  (C.initEnc sk).bind (C.encStep sk)

/-- Forget encoder-local state to view `C` as a `StandardZeroBitPRC` for single-codeword
completeness and soundness. -/
@[expose, simps] noncomputable def toStandard {ℓ n : ℕ} (C : LocalStateZeroBitPRC ℓ n) :
    StandardZeroBitPRC ℓ n where
  keyGen := C.keyGen
  enc := C.singleEnc
  dec := C.dec

/-- Completeness probability under `N_ρ`. -/
@[expose] noncomputable def completenessProb {ℓ n : ℕ} (C : LocalStateZeroBitPRC ℓ n)
    (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) : ℝ :=
  C.toStandard.completenessProb ρ hρ0 hρ1

/-- Soundness probability at a fixed string `c*`. -/
@[expose] noncomputable def soundnessProb {ℓ n : ℕ} (C : LocalStateZeroBitPRC ℓ n)
    (cStar : BitString n) : ℝ :=
  C.toStandard.soundnessProb cStar

/-- Joint distribution of `m` encodings under one shared key and one encoder-local state. -/
@[expose] noncomputable def multiEncDist {ℓ n : ℕ} (C : LocalStateZeroBitPRC ℓ n) (m : ℕ) :
    PMF (Fin m → BitString n) :=
  C.keyGen.bind fun sk => (C.initEnc sk).bind fun st => PMF.iid (C.encStep sk st) m

/-- Characterization of `LocalStateZeroBitPRC.singleEnc` as `initEnc` followed by `encStep`. -/
theorem singleEnc_eq_bind {ℓ n : ℕ} (C : LocalStateZeroBitPRC ℓ n) (sk : BitString ℓ) :
    C.singleEnc sk = (C.initEnc sk).bind (C.encStep sk) := rfl

/-- Completeness of a local-state PRC equals that of its forgotten-state standard PRC. -/
theorem completenessProb_eq_toStandard {ℓ n : ℕ} (C : LocalStateZeroBitPRC ℓ n)
    (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) :
    C.completenessProb ρ hρ0 hρ1 = C.toStandard.completenessProb ρ hρ0 hρ1 := rfl

/-- Soundness of a local-state PRC equals that of its forgotten-state standard PRC. -/
theorem soundnessProb_eq_toStandard {ℓ n : ℕ} (C : LocalStateZeroBitPRC ℓ n)
    (cStar : BitString n) :
    C.soundnessProb cStar = C.toStandard.soundnessProb cStar := rfl

/-- Characterization of `LocalStateZeroBitPRC.multiEncDist` as a bind over key and local state. -/
theorem multiEncDist_eq_bind {ℓ n : ℕ} (C : LocalStateZeroBitPRC ℓ n) (m : ℕ) :
    C.multiEncDist m =
      C.keyGen.bind fun sk => (C.initEnc sk).bind fun st => PMF.iid (C.encStep sk st) m := rfl

end LocalStateZeroBitPRC

/-- Convert a binary `PrivateKeyPRC` at security parameter `lam` into a `StandardZeroBitPRC` by
fixing the all-`false` message (`03-prelims.tex:115-119`, `04-prc-ro.tex:192`). -/
@[expose] noncomputable def PrivateKeyPRC.toStandardZeroBit (C : PrivateKeyPRC Bool) (lam : ℕ) :
    StandardZeroBitPRC (C.keyLen lam) (C.codeLen lam) where
  keyGen := C.keyGen lam
  enc sk := C.enc lam sk (fun _ => false)
  dec sk x := (C.dec lam sk x).map fun out => decide (out = some (fun _ => false))

/-- Converting a binary `PrivateKeyPRC` to zero-bit preserves completeness under `N_ρ`. -/
theorem PrivateKeyPRC.toStandardZeroBit_completeness (C : PrivateKeyPRC Bool) (lam : ℕ)
    (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (C.toStandardZeroBit lam).completenessProb ρ hρ0 hρ1 =
      C.completenessProb (fun k => bscChannel ρ hρ0 hρ1 (n := C.codeLen k)) lam
        (fun _ => false) := by
  rfl

/-- Converting a binary `PrivateKeyPRC` to zero-bit preserves or improves soundness: every `none`
output maps to `false`. -/
theorem PrivateKeyPRC.toStandardZeroBit_soundness (C : PrivateKeyPRC Bool) (lam : ℕ)
    (cStar : BitString (C.codeLen lam)) :
    C.soundnessProb lam cStar ≤ (C.toStandardZeroBit lam).soundnessProb cStar := by
  unfold PrivateKeyPRC.soundnessProb StandardZeroBitPRC.soundnessProb
    PrivateKeyPRC.toStandardZeroBit
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  simp only [PMF.bind_apply]
  refine tsum_le_tsum fun sk => mul_le_mul_right ?_ _
  simp only [PMF.map_apply]
  refine tsum_le_tsum fun out => ?_
  cases out with
  | none => simp
  | some m => simp

/-- Converting a binary `PrivateKeyPRC` to zero-bit preserves `m`-sample pseudorandomness. -/
theorem PrivateKeyPRC.toStandardZeroBit_pseudorandom (C : PrivateKeyPRC Bool) (lam m : ℕ)
    {ε : ℝ} (hε : C.IsStatisticallyPseudorandom lam m ε) :
    dist ((C.toStandardZeroBit lam).multiEncDist m)
      (PMF.uniformOfFintype (Fin m → BitString (C.codeLen lam))) ≤ ε := by
  have h := hε (fun _ _ => false)
  simpa only [StandardZeroBitPRC.multiEncDist, PrivateKeyPRC.toStandardZeroBit,
    ← PMF.piFin_const] using h

/-! ### Random-oracle zero-bit PRCs -/

/-- Probabilistic oracle program with access to a random oracle `R : {0,1}^{qLen} → {0,1}`. -/
abbrev ROComp (qLen : ℕ) (α : Type) : Type := ProbOracleComp (fun _ : BitString qLen => Bool) α

/-- Evaluate an `ROComp` program against a fixed Boolean function `F : BitString qLen → Bool`. -/
@[expose] noncomputable def evalRO {qLen : ℕ} {α : Type} (F : BitString qLen → Bool)
    (program : ROComp qLen α) : PMF α :=
  OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (F q)))
    program

/-- Characterization of `evalRO` as `OracleComp.interpret` with uniform coins and oracle `F`. -/
theorem evalRO_eq_interpret {qLen : ℕ} {α : Type} (F : BitString qLen → Bool)
    (program : ROComp qLen α) :
    evalRO F program =
      OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle (fun q => PMF.pure (F q)))
        program := rfl

/-- A zero-bit binary PRC in the random oracle model whose `KeyGen` makes no oracle queries
(`04-prc-ro.tex:9-25`, used in Lemma 3). -/
structure QueryFreeKeyGenROPRC (qLen ℓ n : ℕ) where
  /-- Oracle-free key generation algorithm sampling `sk ∈ {0,1}^ℓ`. -/
  keyGen : PMF (BitString ℓ)
  /-- Oracle-aided encoder `Enc^R(sk)`. -/
  enc : BitString ℓ → ROComp qLen (BitString n)
  /-- Oracle-aided decoder `Dec^R(sk, x)`. -/
  dec : BitString ℓ → BitString n → ROComp qLen Bool

namespace QueryFreeKeyGenROPRC

/-- Completeness probability under `N_ρ` in the random oracle model. -/
@[expose] noncomputable def completenessProb {qLen ℓ n : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) : ℝ :=
  (((PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F =>
    C.keyGen.bind fun sk =>
    (evalRO F (C.enc sk)).bind fun c =>
    (bscChannel ρ hρ0 hρ1 c).bind fun ctilde =>
    evalRO F (C.dec sk ctilde)) true).toReal

/-- Soundness probability at a fixed string `c*` in the random oracle model. -/
@[expose] noncomputable def soundnessProb {qLen ℓ n : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (cStar : BitString n) : ℝ :=
  (((PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F =>
    C.keyGen.bind fun sk =>
    evalRO F (C.dec sk cStar)) false).toReal

/-- Joint distribution of `m` encodings under a shared `(F, sk)` (secret random oracle). -/
@[expose] noncomputable def multiEncDist {qLen ℓ n : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (m : ℕ) : PMF (Fin m → BitString n) :=
  (PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F =>
    C.keyGen.bind fun sk => PMF.iid (evalRO F (C.enc sk)) m

/-- Characterization of `QueryFreeKeyGenROPRC.completenessProb` as a bind probability. -/
theorem completenessProb_eq_bind_apply {qLen ℓ n : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) :
    C.completenessProb ρ hρ0 hρ1 =
      (((PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F =>
        C.keyGen.bind fun sk =>
        (evalRO F (C.enc sk)).bind fun c =>
        (bscChannel ρ hρ0 hρ1 c).bind fun ctilde =>
        evalRO F (C.dec sk ctilde)) true).toReal := rfl

/-- Characterization of `QueryFreeKeyGenROPRC.soundnessProb` as a bind probability. -/
theorem soundnessProb_eq_bind_apply {qLen ℓ n : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n)
    (cStar : BitString n) :
    C.soundnessProb cStar =
      (((PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F =>
        C.keyGen.bind fun sk =>
        evalRO F (C.dec sk cStar)) false).toReal := rfl

/-- Characterization of `QueryFreeKeyGenROPRC.multiEncDist` as a bind over `(F, sk)`. -/
theorem multiEncDist_eq_bind {qLen ℓ n : ℕ} (C : QueryFreeKeyGenROPRC qLen ℓ n) (m : ℕ) :
    C.multiEncDist m =
      (PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F =>
        C.keyGen.bind fun sk => PMF.iid (evalRO F (C.enc sk)) m := rfl

end QueryFreeKeyGenROPRC

/-- A general zero-bit binary PRC in the random oracle model where `KeyGen^R`, `Enc^R`, and
`Dec^R` may all query the random oracle `R : {0,1}^{qLen} → {0,1}` (`04-prc-ro.tex:162-170`). -/
structure ROZeroBitPRC (qLen ℓ n : ℕ) where
  /-- Oracle-aided key generation `KeyGen^R`. -/
  keyGen : ROComp qLen (BitString ℓ)
  /-- Oracle-aided encoder `Enc^R(sk)`. -/
  enc : BitString ℓ → ROComp qLen (BitString n)
  /-- Oracle-aided decoder `Dec^R(sk, x)`. -/
  dec : BitString ℓ → BitString n → ROComp qLen Bool

namespace ROZeroBitPRC

/-- Completeness probability under `N_ρ` in the random oracle model. -/
@[expose] noncomputable def completenessProb {qLen ℓ n : ℕ} (C : ROZeroBitPRC qLen ℓ n)
    (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) : ℝ :=
  (((PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F =>
    (evalRO F C.keyGen).bind fun sk =>
    (evalRO F (C.enc sk)).bind fun c =>
    (bscChannel ρ hρ0 hρ1 c).bind fun ctilde =>
    evalRO F (C.dec sk ctilde)) true).toReal

/-- Soundness probability at a fixed string `c*` in the random oracle model. -/
@[expose] noncomputable def soundnessProb {qLen ℓ n : ℕ} (C : ROZeroBitPRC qLen ℓ n)
    (cStar : BitString n) : ℝ :=
  (((PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F =>
    (evalRO F C.keyGen).bind fun sk =>
    evalRO F (C.dec sk cStar)) false).toReal

/-- Joint distribution of `m` encodings under a shared `(F, sk)` (secret random oracle). -/
@[expose] noncomputable def multiEncDist {qLen ℓ n : ℕ} (C : ROZeroBitPRC qLen ℓ n) (m : ℕ) :
    PMF (Fin m → BitString n) :=
  (PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F =>
    (evalRO F C.keyGen).bind fun sk => PMF.iid (evalRO F (C.enc sk)) m

/-- Characterization of `ROZeroBitPRC.completenessProb` as a bind probability. -/
theorem completenessProb_eq_bind_apply {qLen ℓ n : ℕ} (C : ROZeroBitPRC qLen ℓ n)
    (ρ : ℝ) (hρ0 : -1 ≤ ρ) (hρ1 : ρ ≤ 1) :
    C.completenessProb ρ hρ0 hρ1 =
      (((PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F =>
        (evalRO F C.keyGen).bind fun sk =>
        (evalRO F (C.enc sk)).bind fun c =>
        (bscChannel ρ hρ0 hρ1 c).bind fun ctilde =>
        evalRO F (C.dec sk ctilde)) true).toReal := rfl

/-- Characterization of `ROZeroBitPRC.soundnessProb` as a bind probability. -/
theorem soundnessProb_eq_bind_apply {qLen ℓ n : ℕ} (C : ROZeroBitPRC qLen ℓ n)
    (cStar : BitString n) :
    C.soundnessProb cStar =
      (((PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F =>
        (evalRO F C.keyGen).bind fun sk =>
        evalRO F (C.dec sk cStar)) false).toReal := rfl

/-- Characterization of `ROZeroBitPRC.multiEncDist` as a bind over `(F, sk)`. -/
theorem multiEncDist_eq_bind {qLen ℓ n : ℕ} (C : ROZeroBitPRC qLen ℓ n) (m : ℕ) :
    C.multiEncDist m =
      (PMF.uniformOfFintype (BitString qLen → Bool)).bind fun F =>
        (evalRO F C.keyGen).bind fun sk => PMF.iid (evalRO F (C.enc sk)) m := rfl

end ROZeroBitPRC

/-- An asymptotic family of zero-bit binary PRCs in the (secret) random oracle model, with
query-bounded algorithms. -/
structure ROZeroBitPRCFamily where
  /-- Random oracle input length `qLen(λ)` (equals `λ` in the standard ROM). -/
  qLen : ℕ → ℕ
  /-- Secret key length `ℓ(λ)`. -/
  keyLen : ℕ → ℕ
  /-- Codeword length `n(λ)`. -/
  codeLen : ℕ → ℕ
  /-- Query bound `Q(λ)` per execution of `KeyGen`, `Enc`, and `Dec`. -/
  queryBound : ℕ → ℕ
  /-- The PRC construction at each security parameter `λ`. -/
  scheme : ∀ lam, ROZeroBitPRC (qLen lam) (keyLen lam) (codeLen lam)
  /-- `KeyGen` makes at most `Q(λ)` queries. -/
  keyGen_bounded : ∀ lam, (scheme lam).keyGen.IsQueryBounded (queryBound lam)
  /-- `Enc` makes at most `Q(λ)` queries. -/
  enc_bounded : ∀ lam sk, ((scheme lam).enc sk).IsQueryBounded (queryBound lam)
  /-- `Dec` makes at most `Q(λ)` queries. -/
  dec_bounded : ∀ lam sk x, ((scheme lam).dec sk x).IsQueryBounded (queryBound lam)

/-- A `ROZeroBitPRCFamily` is statistically secure for a constant-rate noise channel `N_ρ` if its
parameters are polynomially bounded, its completeness and soundness errors are negligible, and
for every polynomially bounded sample count `m(λ)` the `m(λ)`-sample encoding distribution is
negligibly close to uniform (even in the weaker secret random oracle model). -/
structure IsStatisticallySecureROPRC (F : ROZeroBitPRCFamily) (ρ : ℕ → ℝ) : Prop where
  /-- Constant noise rate: `0 ≤ ρ(λ) ≤ 1 - γ` for a constant `γ > 0`. -/
  constant_rate : ∃ γ : ℝ, 0 < γ ∧ ∀ lam, 0 ≤ ρ lam ∧ ρ lam ≤ 1 - γ
  /-- Polynomial oracle input length. -/
  qLen_poly : PolynomiallyBounded F.qLen
  /-- Polynomial key length. -/
  keyLen_poly : PolynomiallyBounded F.keyLen
  /-- Polynomial codeword length. -/
  codeLen_poly : PolynomiallyBounded F.codeLen
  /-- Polynomial query bound. -/
  queryBound_poly : PolynomiallyBounded F.queryBound
  /-- Negligible completeness error `δ(λ)`. -/
  completeness : ∃ δ : ℕ → ℝ≥0, Negligible δ ∧
    ∀ lam (hρ0 : -1 ≤ ρ lam) (hρ1 : ρ lam ≤ 1),
      1 - (δ lam : ℝ) ≤ (F.scheme lam).completenessProb (ρ lam) hρ0 hρ1
  /-- Negligible soundness error `μ(λ)`. -/
  soundness : ∃ μ : ℕ → ℝ≥0, Negligible μ ∧
    ∀ lam (cStar : BitString (F.codeLen lam)),
      1 - (μ lam : ℝ) ≤ (F.scheme lam).soundnessProb cStar
  /-- Polynomial-query statistical pseudorandomness against adversaries without access to `R`. -/
  pseudorandom : ∀ m : ℕ → ℕ, PolynomiallyBounded m →
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
      ∀ lam, dist ((F.scheme lam).multiEncDist (m lam))
        (PMF.uniformOfFintype (Fin (m lam) → BitString (F.codeLen lam))) ≤ ε lam

/-! ### Crypto oracles (Definition 2, [LMW25]) -/

/-- **Definition 2 (Crypto oracle, [LMW25], `03-prelims.tex:218-220`)**: A stateless,
polynomial-time, deterministic Turing machine `B` with oracle access to a secret random function
`R : {0,1}^* → {0,1}`, formalized via `Cslib.Complexity.WordQueryComp` and
`Cslib.Probability.IsOraclePPTOn`. -/
structure CryptoOracle where
  /-- Deterministic oracle program computing `B^R(w)` for any input bitstring `w`. -/
  program : List Bool → Complexity.WordQueryComp Unit (List Bool)
  /-- Uniform strict polynomial-time oracle Turing machine realization of `B`. -/
  polyTime : IsOraclePPTOn Turing.MultiTapeTM.encBits Turing.MultiTapeTM.encBits
    (fun w => OracleComp.interpret ProbOracleComp.query (program w))

namespace CryptoOracle

/-- Evaluate a crypto oracle `B` against a concrete secret function `R : List Bool → Bool`. -/
@[expose] def eval (B : CryptoOracle) (R : List Bool → Bool) (w : List Bool) : List Bool :=
  OracleComp.interpret (m := Id) (fun q => [R q.2]) (B.program w)

/-- Lifting a deterministic `OracleComp` into `ProbOracleComp` preserves query bounds. -/
private theorem isQueryBounded_of_interpret_query {Query : Type} {spec : Query → Type}
    {α : Type} :
    ∀ {program : OracleComp spec α} {n : ℕ},
      (OracleComp.interpret ProbOracleComp.query program).IsQueryBounded n →
      program.IsQueryBounded n
  | .pure _, _, _ => OracleComp.IsCostBounded.pure _ _
  | .liftBind q cont, n, h => by
    change OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
      (PFunctor.FreeM.liftBind (Sum.inr q) fun r =>
        OracleComp.interpret ProbOracleComp.query (cont r)) n at h
    rw [OracleComp.IsCostBounded.liftBind_iff] at h
    change OracleComp.IsCostBounded (fun _ => 1) (PFunctor.FreeM.liftBind q cont) n
    rw [OracleComp.IsCostBounded.liftBind_iff]
    exact ⟨h.1, fun r => isQueryBounded_of_interpret_query (h.2 r)⟩

/-- Lifting a deterministic `OracleComp` into `ProbOracleComp` reflects query predicates. -/
private theorem queriesSatisfy_of_interpret_query {Query : Type} {spec : Query → Type}
    {α : Type} {p : Query → Prop} :
    ∀ {program : OracleComp spec α},
      (OracleComp.interpret ProbOracleComp.query program).QueriesSatisfy p →
      program.QueriesSatisfy p
  | .pure _, _ => OracleComp.QueriesSatisfy.pure _
  | .liftBind q cont, h => by
    change OracleComp.QueriesSatisfy (Sum.elim (fun _ => True) p)
      (PFunctor.FreeM.liftBind (Sum.inr q) fun r =>
        OracleComp.interpret ProbOracleComp.query (cont r)) at h
    rw [OracleComp.QueriesSatisfy.liftBind_iff] at h
    rw [OracleComp.QueriesSatisfy.liftBind_iff]
    exact ⟨h.1, fun r => queriesSatisfy_of_interpret_query (h.2 r)⟩

/-- Every crypto oracle has a single polynomial bounding both the number of queries to `R` and
the length of every query to `R` on any input `w`. -/
theorem query_bounds (B : CryptoOracle) :
    ∃ c d : ℕ, ∀ w : List Bool,
      (B.program w).IsQueryBounded (c * (w.length + 1) ^ d) ∧
      (B.program w).QueriesSatisfy fun req => req.2.length ≤ c * (w.length + 1) ^ d := by
  obtain ⟨c, d, h⟩ := B.polyTime.query_bounds
  refine ⟨c, d, fun w => ?_⟩
  obtain ⟨hb, hs⟩ := h w
  exact ⟨isQueryBounded_of_interpret_query hb, queriesSatisfy_of_interpret_query hs⟩

end CryptoOracle

/-- Injective prefix-free padding of any bitstring `w` of length at most `M` into `BitString (M+1)`:
writes `w` followed by a sentinel `true` bit and trailing `false` bits. -/
@[expose] def padWord (M : ℕ) (w : List Bool) : BitString (M + 1) :=
  fun i =>
    if h : i.val < w.length then w[i.val]
    else decide (i.val = w.length)

/-- `padWord M` is injective on bitstrings of length at most `M`. -/
theorem padWord_injective (M : ℕ) {w₁ w₂ : List Bool}
    (h₁ : w₁.length ≤ M) (h₂ : w₂.length ≤ M)
    (heq : padWord M w₁ = padWord M w₂) : w₁ = w₂ := by
  have hlen : w₁.length = w₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := congrFun heq ⟨w₁.length, Nat.lt_succ_of_le h₁⟩
      simp only [padWord, lt_irrefl, ↓reduceDIte, decide_true] at h1
      have h2 : w₁.length < w₂.length := hlt
      simp only [h2, ↓reduceDIte] at h1
      have h3 := congrFun heq ⟨w₂.length, Nat.lt_succ_of_le h₂⟩
      have hnot : ¬ w₂.length < w₁.length := by omega
      simp only [padWord, hnot, lt_irrefl, ↓reduceDIte, decide_true] at h3
      have hne' : w₂.length ≠ w₁.length := by omega
      simp [hne'] at h3
    · have h3 := congrFun heq ⟨w₁.length, Nat.lt_succ_of_le h₁⟩
      have hnot : ¬ w₁.length < w₂.length := by omega
      simp only [padWord, lt_irrefl, hnot, ↓reduceDIte, decide_true] at h3
      have hne' : w₁.length ≠ w₂.length := by omega
      simp [hne'] at h3
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have h := congrFun heq ⟨i, Nat.lt_succ_of_lt (lt_of_lt_of_le hi₁ h₁)⟩
  simpa only [padWord, hi₁, hi₂, ↓reduceDIte] using h

/-- A zero-bit binary PRC family relative to a crypto oracle `B` and an arbitrary deterministic
auxiliary oracle `A : Set (List Bool)` (such as a `PSPACE` oracle, `01-intro.tex:60-66`; taking
`A = ∅` gives the pure crypto-oracle model of `04-prc-ro.tex:187-201`). Channel `false` queries
`B^R` and channel `true` queries `A`. -/
structure CryptoAuxOraclePRCFamily where
  /-- Secret key length `ℓ(λ)`. -/
  keyLen : ℕ → ℕ
  /-- Codeword length `n(λ)`. -/
  codeLen : ℕ → ℕ
  /-- Upper bound `Q(λ)` on the number of queries made to `(B^R, A)` per execution. -/
  queryBound : ℕ → ℕ
  /-- Upper bound `L(λ)` on the length of each query made to `B^R`. -/
  queryLenBound : ℕ → ℕ
  /-- Oracle-aided key generation. -/
  keyGen : ∀ lam, WordOracleComp Bool (BitString (keyLen lam))
  /-- Oracle-aided encoder. -/
  enc : ∀ lam, BitString (keyLen lam) → WordOracleComp Bool (BitString (codeLen lam))
  /-- Oracle-aided decoder. -/
  dec : ∀ lam, BitString (keyLen lam) → BitString (codeLen lam) → WordOracleComp Bool Bool
  /-- Query count bound for `KeyGen`. -/
  keyGen_bounded : ∀ lam, (keyGen lam).IsQueryBounded (queryBound lam)
  /-- Query count bound for `Enc`. -/
  enc_bounded : ∀ lam sk, (enc lam sk).IsQueryBounded (queryBound lam)
  /-- Query count bound for `Dec`. -/
  dec_bounded : ∀ lam sk x, (dec lam sk x).IsQueryBounded (queryBound lam)
  /-- Query length bound for `KeyGen`. -/
  keyGen_len : ∀ lam, (keyGen lam).QueriesSatisfy fun req =>
    req.1 = false → req.2.length ≤ queryLenBound lam
  /-- Query length bound for `Enc`. -/
  enc_len : ∀ lam sk, (enc lam sk).QueriesSatisfy fun req =>
    req.1 = false → req.2.length ≤ queryLenBound lam
  /-- Query length bound for `Dec`. -/
  dec_len : ∀ lam sk x, (dec lam sk x).QueriesSatisfy fun req =>
    req.1 = false → req.2.length ≤ queryLenBound lam

/-- Evaluate a `WordOracleComp Bool` program against a crypto oracle `B` backed by a finite random
oracle `F : BitString (M + 1) → Bool` (on channel `false`) and a deterministic auxiliary oracle
`A : Set (List Bool)` (on channel `true`). -/
@[expose] noncomputable def evalWithCryptoAux {M : ℕ} {α : Type}
    (B : CryptoOracle) (A : Set (List Bool)) (F : BitString (M + 1) → Bool)
    (program : WordOracleComp Bool α) : PMF α :=
  let := Classical.decPred (· ∈ A)
  OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle fun req =>
      PMF.pure <|
        if req.1 then [decide (req.2 ∈ A)]
        else B.eval (fun u => F (padWord M u)) req.2)
    program

/-- Characterization of `evalWithCryptoAux` as `OracleComp.interpret`. -/
theorem evalWithCryptoAux_eq_interpret {M : ℕ} {α : Type}
    (B : CryptoOracle) (A : Set (List Bool)) (F : BitString (M + 1) → Bool)
    (program : WordOracleComp Bool α) :
    evalWithCryptoAux B A F program =
      let := Classical.decPred (· ∈ A)
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun req =>
          PMF.pure <|
            if req.1 then [decide (req.2 ∈ A)]
            else B.eval (fun u => F (padWord M u)) req.2)
        program := rfl

/-- Statistical security of a `CryptoAuxOraclePRCFamily` relative to a crypto oracle `B` and
deterministic auxiliary oracle `A` for a constant-rate noise channel `N_ρ`. For each `lam`, the
secret random function `R` is sampled uniformly on all bitstrings queried by `B` (embedded into
`BitString (M + 1)` for any `M` exceeding the polynomial query-length bound of `B`). -/
structure IsStatisticallySecureCryptoAuxPRC (C : CryptoAuxOraclePRCFamily)
    (B : CryptoOracle) (A : Set (List Bool)) (ρ : ℕ → ℝ) : Prop where
  /-- Constant noise rate: `0 ≤ ρ(λ) ≤ 1 - γ` for a constant `γ > 0`. -/
  constant_rate : ∃ γ : ℝ, 0 < γ ∧ ∀ lam, 0 ≤ ρ lam ∧ ρ lam ≤ 1 - γ
  /-- Polynomial key length. -/
  keyLen_poly : PolynomiallyBounded C.keyLen
  /-- Polynomial codeword length. -/
  codeLen_poly : PolynomiallyBounded C.codeLen
  /-- Polynomial query count bound. -/
  queryBound_poly : PolynomiallyBounded C.queryBound
  /-- Polynomial query length bound. -/
  queryLenBound_poly : PolynomiallyBounded C.queryLenBound
  /-- Negligible completeness error `δ(λ)` against any sufficiently large table cutoff `M`. -/
  completeness : ∃ δ : ℕ → ℝ≥0, Negligible δ ∧
    ∀ lam M, (∀ w : List Bool, w.length ≤ C.queryLenBound lam →
        (B.program w).QueriesSatisfy fun req => req.2.length ≤ M) →
      ∀ (hρ0 : -1 ≤ ρ lam) (hρ1 : ρ lam ≤ 1),
      1 - (δ lam : ℝ) ≤
        (((PMF.uniformOfFintype (BitString (M + 1) → Bool)).bind fun F =>
          (evalWithCryptoAux B A F (C.keyGen lam)).bind fun sk =>
          (evalWithCryptoAux B A F (C.enc lam sk)).bind fun c =>
          (bscChannel (ρ lam) hρ0 hρ1 c).bind fun ctilde =>
          evalWithCryptoAux B A F (C.dec lam sk ctilde)) true).toReal
  /-- Negligible soundness error `μ(λ)` against any sufficiently large table cutoff `M`. -/
  soundness : ∃ μ : ℕ → ℝ≥0, Negligible μ ∧
    ∀ lam M, (∀ w : List Bool, w.length ≤ C.queryLenBound lam →
        (B.program w).QueriesSatisfy fun req => req.2.length ≤ M) →
      ∀ (cStar : BitString (C.codeLen lam)),
      1 - (μ lam : ℝ) ≤
        (((PMF.uniformOfFintype (BitString (M + 1) → Bool)).bind fun F =>
          (evalWithCryptoAux B A F (C.keyGen lam)).bind fun sk =>
          evalWithCryptoAux B A F (C.dec lam sk cStar)) false).toReal
  /-- Polynomial-query statistical pseudorandomness (even against adversaries without oracle
  access). -/
  pseudorandom : ∀ m : ℕ → ℕ, PolynomiallyBounded m →
    ∃ ε : ℕ → ℝ≥0, Negligible ε ∧
      ∀ lam M, (∀ w : List Bool, w.length ≤ C.queryLenBound lam →
          (B.program w).QueriesSatisfy fun req => req.2.length ≤ M) →
        dist ((PMF.uniformOfFintype (BitString (M + 1) → Bool)).bind fun F =>
          (evalWithCryptoAux B A F (C.keyGen lam)).bind fun sk =>
          PMF.iid (evalWithCryptoAux B A F (C.enc lam sk)) (m lam))
          (PMF.uniformOfFintype (Fin (m lam) → BitString (C.codeLen lam))) ≤ ε lam

end Papers.arxiv_2506_01854
