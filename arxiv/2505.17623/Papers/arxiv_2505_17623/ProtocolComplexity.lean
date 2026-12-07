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

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2505_17623.MatMulProtocol
public import Papers.arxiv_2505_17623.RangeProofProtocol
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Complexity Bounds and Finite-Index Extraction Helpers for Algorithms 1 and 8

Formalizes:
* Finite-index computable enumeration and power-of-two `finToClog` alignment helpers shared by
  `Algorithm1Protocol.lean`, `ReLUProtocol.lean`, and `NetworkProtocol.lean`;
* **Interactive `Spec` round counts (`specProverRounds`, `specVerifierRounds`)**: structural
  prover-message and verifier-challenge counts directly on `Cslib.Interactive.Spec`, linked
  to `ipaSpec`, `polyCommitSpec`, `rangeProofSpec`, and `matMulSumcheckSpec`;
* **Table 1 & Section 3.1 complexity bounds (`main.tex:150-177, 334`)** for Algorithm 1
  (`alg1LayerCommElems` for `alg1LayerSpec`, `alg1CommElems` for `algorithm1Spec`,
  `alg1ProverOps_*`, `alg1VerifierOps_*`), including square bounds (`O(log n)`, `O(n^3)`,
  `O(n^2)`), general rectangular bounds (`O(nmk)`, `O(nm + mk + nk)`), conditional `O(nm + mk)`
  verifier bound (`min n k ≤ c · m`), and the explicit rectangular counterexample
  (`alg1VerifierOps_rect_counterexample`);
* **Algorithm 8 complexity bounds (`main.tex:793-827`)** (`alg8LayerCommElems` for `alg8LayerSpec`
  with `P_Y, P_B`, `alg8CommElems` for `algorithm8Spec` with `P_A, P_Y, P_B`, `alg8ProverOps`,
  `alg8VerifierOps`).
-/

public section

namespace Papers.arxiv_2505_17623

/-! ### Finite-Index Helpers and Power-of-Two `finToClog` Equivalences -/

theorem padPow2_finToClog_pow2 {v : ℕ} {F : Type*} [Zero F]
    (yFlat : Fin (2 ^ Nat.clog 2 (2 ^ v)) → F) :
    padPow2 0 (yFlat ∘ finToClog : Fin (2 ^ v) → F) = yFlat := by
  funext i
  have hi : i.val < 2 ^ v :=
    lt_of_lt_of_eq i.isLt (congrArg (2 ^ ·) (Nat.clog_pow 2 v (by decide)))
  rw [padPow2_of_lt 0 _ hi]
  exact congrArg yFlat (Fin.ext (finToClog_val ⟨i.val, hi⟩))

theorem finToClog_pow2_comp_ne_zero {v : ℕ} {F : Type*} [Zero F]
    {δ : Fin (2 ^ Nat.clog 2 (2 ^ v)) → F} (hδ : δ ≠ 0) :
    (δ ∘ finToClog : Fin (2 ^ v) → F) ≠ 0 := by
  intro hz
  apply hδ
  have h1 : padPow2 0 (δ ∘ finToClog : Fin (2 ^ v) → F) = padPow2 0 (0 : Fin (2 ^ v) → F) := by
    rw [hz]
  rw [padPow2_finToClog_pow2] at h1
  funext i
  rw [h1]
  have hi : i.val < 2 ^ v :=
    lt_of_lt_of_eq i.isLt (congrArg (2 ^ ·) (Nat.clog_pow 2 v (by decide)))
  rw [padPow2_of_lt 0 _ hi]
  rfl

/-- Computable list of all elements of `Fin n`. -/
@[expose] def listFin : ∀ (n : ℕ), List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (listFin n).map Fin.succ

theorem mem_listFin : ∀ {n : ℕ} (i : Fin n), i ∈ listFin n
  | _ + 1, i => by
    refine Fin.cases ?_ ?_ i
    · simp [listFin]
    · intro j; simp [listFin, mem_listFin j]

/-- Computable list of all functions `Fin k → Fin m`. -/
@[expose] def listFinFun (m : ℕ) : ∀ (k : ℕ), List (Fin k → Fin m)
  | 0 => [Fin.elim0]
  | k + 1 => (listFin m).flatMap fun i => (listFinFun m k).map (Fin.cons i)

theorem mem_listFinFun (m : ℕ) : ∀ {k : ℕ} (f : Fin k → Fin m), f ∈ listFinFun m k
  | 0, f => by
    have hf : f = Fin.elim0 := funext fun i => Fin.elim0 i
    simp [listFinFun, hf]
  | k + 1, f => by
    simp only [listFinFun, List.mem_flatMap, List.mem_map]
    refine ⟨f 0, mem_listFin _, Fin.tail f, mem_listFinFun m _, ?_⟩
    exact Fin.cons_self_tail f

/-- Computable search over `Fin a ⊕ Fin b → Fin m`. -/
@[expose] def findSomeFinFunSum {α : Type*} (m : ℕ) {a b : ℕ}
    (f : (Fin a ⊕ Fin b → Fin m) → Option α) : Option α :=
  findSomeFinFun m (k := a + b) fun g => f (g ∘ finSumFinEquiv)

theorem findSomeFinFunSum_eq_none {α : Type*} {m a b : ℕ}
    (f : (Fin a ⊕ Fin b → Fin m) → Option α) :
    findSomeFinFunSum m f = none ↔ ∀ σ, f σ = none := by
  dsimp only [findSomeFinFunSum]
  rw [findSomeFinFun_eq_none]
  refine ⟨fun h σ => ?_, fun h g => h (g ∘ finSumFinEquiv)⟩
  have h1 := h (σ ∘ finSumFinEquiv.symm)
  simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using h1

theorem findSomeFinFunSum_eq_some {α : Type*} {m a b : ℕ}
    (f : (Fin a ⊕ Fin b → Fin m) → Option α) (x : α) :
    findSomeFinFunSum m f = some x → ∃ σ, f σ = some x := by
  intro h
  obtain ⟨g, hg⟩ := findSomeFinFun_eq_some _ x h
  exact ⟨g ∘ finSumFinEquiv, hg⟩

/-- Computable list of all functions `Fin a ⊕ Fin b → Fin m`. -/
@[expose] def listFinFunSum (m a b : ℕ) : List (Fin a ⊕ Fin b → Fin m) :=
  (listFinFun m (a + b)).map (· ∘ finSumFinEquiv)

theorem mem_listFinFunSum {m a b : ℕ} (σ : Fin a ⊕ Fin b → Fin m) :
    σ ∈ listFinFunSum m a b := by
  simp only [listFinFunSum, List.mem_map]
  refine ⟨σ ∘ finSumFinEquiv.symm, mem_listFinFun m _, ?_⟩
  ext x; simp

/-! ### Structural Round Counts Directly on `Cslib.Interactive.Spec` -/

/-- Number of prover message rounds in an interactive `Cslib.Interactive.Spec`. -/
@[expose] def specProverRounds : Cslib.Interactive.Spec → ℕ
  | [] => 0
  | .prover _ _ :: s => 1 + specProverRounds s
  | .verifier _ :: s => specProverRounds s

/-- Number of verifier challenge rounds in an interactive `Cslib.Interactive.Spec`. -/
@[expose] def specVerifierRounds : Cslib.Interactive.Spec → ℕ
  | [] => 0
  | .prover _ _ :: s => specVerifierRounds s
  | .verifier _ :: s => 1 + specVerifierRounds s

theorem specProverRounds_nil : specProverRounds [] = 0 := rfl

theorem specProverRounds_cons_prover {M : Type} (I : Cslib.Interactive.OracleInterface M)
    (s : Cslib.Interactive.Spec) :
    specProverRounds (.prover M I :: s) = 1 + specProverRounds s := rfl

theorem specProverRounds_cons_verifier (C : Type) (s : Cslib.Interactive.Spec) :
    specProverRounds (.verifier C :: s) = specProverRounds s := rfl

theorem specVerifierRounds_nil : specVerifierRounds [] = 0 := rfl

theorem specVerifierRounds_cons_prover {M : Type} (I : Cslib.Interactive.OracleInterface M)
    (s : Cslib.Interactive.Spec) :
    specVerifierRounds (.prover M I :: s) = specVerifierRounds s := rfl

theorem specVerifierRounds_cons_verifier (C : Type) (s : Cslib.Interactive.Spec) :
    specVerifierRounds (.verifier C :: s) = 1 + specVerifierRounds s := rfl

theorem specProverRounds_append (s₁ s₂ : Cslib.Interactive.Spec) :
    specProverRounds (s₁ ++ s₂) = specProverRounds s₁ + specProverRounds s₂ := by
  induction s₁ with
  | nil => simp [specProverRounds]
  | cons r s₁ ih => cases r <;> simp [specProverRounds, ih, Nat.add_assoc]

theorem specVerifierRounds_append (s₁ s₂ : Cslib.Interactive.Spec) :
    specVerifierRounds (s₁ ++ s₂) = specVerifierRounds s₁ + specVerifierRounds s₂ := by
  induction s₁ with
  | nil => simp [specVerifierRounds]
  | cons r s₁ ih => cases r <;> simp [specVerifierRounds, ih, Nat.add_assoc]

theorem specProverRounds_iterSpec (f : ℕ → Cslib.Interactive.Spec) (k : ℕ) :
    specProverRounds (Cslib.Interactive.iterSpec f k) =
      ∑ i ∈ Finset.range k, specProverRounds (f i) := by
  induction k with
  | zero => simp [Cslib.Interactive.iterSpec, specProverRounds]
  | succ k ih =>
    simp [Cslib.Interactive.iterSpec, specProverRounds_append, ih, Finset.sum_range_succ]

theorem specVerifierRounds_iterSpec (f : ℕ → Cslib.Interactive.Spec) (k : ℕ) :
    specVerifierRounds (Cslib.Interactive.iterSpec f k) =
      ∑ i ∈ Finset.range k, specVerifierRounds (f i) := by
  induction k with
  | zero => simp [Cslib.Interactive.iterSpec, specVerifierRounds]
  | succ k ih =>
    simp [Cslib.Interactive.iterSpec, specVerifierRounds_append, ih, Finset.sum_range_succ]

theorem specProverRounds_ipaBodySpec (F G : Type) [Monoid F] : ∀ k : ℕ,
    specProverRounds (ipaBodySpec F G k) = k + 1
  | 0 => rfl
  | k + 1 => by
    change specProverRounds (ipaRoundSpec F G ++ ipaBodySpec F G k) = k + 2
    rw [specProverRounds_append, specProverRounds_ipaBodySpec F G k]
    simp [specProverRounds]; omega

theorem specVerifierRounds_ipaBodySpec (F G : Type) [Monoid F] : ∀ k : ℕ,
    specVerifierRounds (ipaBodySpec F G k) = k
  | 0 => rfl
  | k + 1 => by
    change specVerifierRounds (ipaRoundSpec F G ++ ipaBodySpec F G k) = k + 1
    rw [specVerifierRounds_append, specVerifierRounds_ipaBodySpec F G k]
    simp [specVerifierRounds]; omega

theorem specProverRounds_ipaSpec (F G : Type) [Monoid F] (k : ℕ) :
    specProverRounds (ipaSpec F G k) = k + 1 := by
  change specProverRounds ([.verifier Fˣ] ++ ipaBodySpec F G k) = k + 1
  rw [specProverRounds_append, specProverRounds_ipaBodySpec]
  simp [specProverRounds]

theorem specVerifierRounds_ipaSpec (F G : Type) [Monoid F] (k : ℕ) :
    specVerifierRounds (ipaSpec F G k) = k + 1 := by
  change specVerifierRounds ([.verifier Fˣ] ++ ipaBodySpec F G k) = k + 1
  rw [specVerifierRounds_append, specVerifierRounds_ipaBodySpec]
  simp [specVerifierRounds]; omega

theorem specProverRounds_polyCommitSpec (F G : Type) [Monoid F] (v : ℕ) :
    specProverRounds (polyCommitSpec F G v) = v + 2 := by
  change specProverRounds ([.prover F _] ++ ipaSpec F G v) = v + 2
  rw [specProverRounds_append, specProverRounds_ipaSpec]
  simp [specProverRounds]; omega

theorem specVerifierRounds_polyCommitSpec (F G : Type) [Monoid F] (v : ℕ) :
    specVerifierRounds (polyCommitSpec F G v) = v + 1 := by
  change specVerifierRounds ([.prover F _] ++ ipaSpec F G v) = v + 1
  rw [specVerifierRounds_append, specVerifierRounds_ipaSpec]
  simp [specVerifierRounds]

theorem specProverRounds_rangeProofSpec (F G : Type) [Monoid F] (m n : ℕ) :
    specProverRounds (rangeProofSpec F G m n) = Nat.clog 2 m + Nat.clog 2 (m * n) + 4 := by
  have hdef : rangeProofSpec F G m n =
      ([.prover G (Cslib.Interactive.OracleInterface.full G), .verifier (Fˣ × F),
          .prover F (Cslib.Interactive.OracleInterface.full F)] ++
        ipaSpec F G (Nat.clog 2 m)) ++ ([] ++ ipaSpec F G (Nat.clog 2 (m * n))) := rfl
  rw [hdef, List.nil_append, specProverRounds_append, specProverRounds_append,
    specProverRounds_ipaSpec, specProverRounds_ipaSpec, specProverRounds_cons_prover,
    specProverRounds_cons_verifier, specProverRounds_cons_prover, specProverRounds_nil]
  omega

theorem specVerifierRounds_rangeProofSpec (F G : Type) [Monoid F] (m n : ℕ) :
    specVerifierRounds (rangeProofSpec F G m n) = Nat.clog 2 m + Nat.clog 2 (m * n) + 3 := by
  have hdef : rangeProofSpec F G m n =
      ([.prover G (Cslib.Interactive.OracleInterface.full G), .verifier (Fˣ × F),
          .prover F (Cslib.Interactive.OracleInterface.full F)] ++
        ipaSpec F G (Nat.clog 2 m)) ++ ([] ++ ipaSpec F G (Nat.clog 2 (m * n))) := rfl
  rw [hdef, List.nil_append, specVerifierRounds_append, specVerifierRounds_append,
    specVerifierRounds_ipaSpec, specVerifierRounds_ipaSpec, specVerifierRounds_cons_prover,
    specVerifierRounds_cons_verifier, specVerifierRounds_cons_prover, specVerifierRounds_nil]
  omega

theorem specProverRounds_matMulSumcheckSpec (ℓn ℓm ℓk : ℕ) (F G : Type) [Semiring F] :
    specProverRounds (matMulSumcheckSpec ℓn ℓm ℓk F G) =
      ℓn + 3 * ℓm + ℓk + 5 := by
  have hdef : matMulSumcheckSpec ℓn ℓm ℓk F G =
      ([.prover F (Cslib.Interactive.OracleInterface.full F)] ++
        Cslib.Interactive.iterSpec (fun _ => Cslib.Interactive.Sumcheck.roundSpec F) ℓm) ++
        (([] ++ polyCommitSpec F G (ℓn + ℓm)) ++
          (([] ++ polyCommitSpec F G (ℓm + ℓk)) ++ [])) := rfl
  rw [hdef, List.nil_append, List.nil_append, List.append_nil, specProverRounds_append,
    specProverRounds_append, specProverRounds_append, specProverRounds_iterSpec,
    specProverRounds_polyCommitSpec, specProverRounds_polyCommitSpec,
    specProverRounds_cons_prover, specProverRounds_nil]
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul,
    show specProverRounds (Cslib.Interactive.Sumcheck.roundSpec F) = 1 from rfl, mul_one]
  omega

theorem ipaCommElems_le_two_mul_specProverRounds (F G : Type) [Monoid F] (k : ℕ) :
    ipaCommElems k ≤ 2 * specProverRounds (ipaSpec F G k) := by
  rw [ipaCommElems_def, specProverRounds_ipaSpec]; omega

theorem rangeProofCommElems_le_two_mul_specProverRounds (F G : Type) [Monoid F] (m n : ℕ) :
    rangeProofCommElems m n ≤ 2 * specProverRounds (rangeProofSpec F G m n) := by
  rw [rangeProofCommElems_eq, specProverRounds_rangeProofSpec]; omega

/-! ### Table 1 & Section 3.1 Complexity Bounds (Algorithm 1) -/

/-- Communication elements (group + field) of `alg1LayerSpec` (sending `P_C, P_C'` plus
Algorithm 5, Algorithm 2 for `P_C`, and two Algorithm 6 range proofs). -/
@[expose] def alg1LayerCommElems (n m k s t : ℕ) : ℕ :=
  let ℓn := Nat.clog 2 n; let ℓm := Nat.clog 2 m; let ℓk := Nat.clog 2 k
  2 + (1 + 3 * ℓm + polyCommitCommElems (ℓn + ℓm) + polyCommitCommElems (ℓm + ℓk)) +
    polyCommitCommElems (ℓn + ℓk) +
    rangeProofCommElems (2 ^ (ℓn + ℓk)) s + rangeProofCommElems (2 ^ (ℓn + ℓk)) (t + 2)

/-- Communication elements (group + field) of full Algorithm 1 (`algorithm1Spec`) for `(n × m)`
by `(m × k)` matrices with rounding format `(s, t)`: `4` matrix commitments (`P_A, P_B, P_C, P_C'`)
plus Algorithm 5, Algorithm 2 (`P_C`), and two Algorithm 6 range proofs
(`O(log n + log m + log k + log s + log(t+2))`). -/
@[expose] def alg1CommElems (n m k s t : ℕ) : ℕ :=
  2 + alg1LayerCommElems n m k s t

theorem alg1CommElems_eq (n m k s t : ℕ) :
    alg1CommElems n m k s t =
      let ℓn := Nat.clog 2 n; let ℓm := Nat.clog 2 m; let ℓk := Nat.clog 2 k
      4 + (1 + 3 * ℓm + polyCommitCommElems (ℓn + ℓm) + polyCommitCommElems (ℓm + ℓk)) +
        polyCommitCommElems (ℓn + ℓk) +
        rangeProofCommElems (2 ^ (ℓn + ℓk)) s + rangeProofCommElems (2 ^ (ℓn + ℓk)) (t + 2) := by
  simp only [alg1CommElems, alg1LayerCommElems]; omega

/-- Prover operations of Algorithm 1 (`O(n * m * k)` for fixed `s, t`). -/
@[expose] def alg1ProverOps (n m k s t : ℕ) : ℕ :=
  let ℓn := Nat.clog 2 n; let ℓm := Nat.clog 2 m; let ℓk := Nat.clog 2 k
  2 ^ (ℓn + ℓm + ℓk) * 4 +
    polyCommitProverOps (ℓn + ℓm) + polyCommitProverOps (ℓm + ℓk) + polyCommitProverOps (ℓn + ℓk) +
    rangeProofProverOps (2 ^ (ℓn + ℓk)) s + rangeProofProverOps (2 ^ (ℓn + ℓk)) (t + 2)

/-- Verifier operations of Algorithm 1 (`O(nm + mk + nk)` unconditionally, `O(n^2)` for `n × n`). -/
@[expose] def alg1VerifierOps (n m k s t : ℕ) : ℕ :=
  let ℓn := Nat.clog 2 n; let ℓm := Nat.clog 2 m; let ℓk := Nat.clog 2 k
  (ℓn + ℓk) + 3 * ℓm +
    polyCommitVerifierOps (ℓn + ℓm) + polyCommitVerifierOps (ℓm + ℓk) +
    polyCommitVerifierOps (ℓn + ℓk) +
    rangeProofVerifierOps (2 ^ (ℓn + ℓk)) s + rangeProofVerifierOps (2 ^ (ℓn + ℓk)) (t + 2)

private theorem alg1CommElems_le_of_clog {n m k s t L : ℕ}
    (hn : Nat.clog 2 n ≤ L) (hm : Nat.clog 2 m ≤ L) (hk : Nat.clog 2 k ≤ L) :
    alg1CommElems n m k s t ≤
      31 * L + 2 * Nat.clog 2 s + 2 * Nat.clog 2 (t + 2) + 26 := by
  rw [alg1CommElems_eq]; simp only [polyCommitCommElems_eq, rangeProofCommElems_eq]
  have hc1 := Nat.clog_pow 2 (Nat.clog 2 n + Nat.clog 2 k) (by decide)
  have hc_mul : ∀ b, Nat.clog 2 (2 ^ (Nat.clog 2 n + Nat.clog 2 k) * b) ≤
      Nat.clog 2 n + Nat.clog 2 k + Nat.clog 2 b := fun b =>
    (Nat.clog_mono_right 2 ((pow_add 2 (Nat.clog 2 n + Nat.clog 2 k) (Nat.clog 2 b)).symm ▸
      Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) b))).trans_eq
      (Nat.clog_pow _ _ (by decide))
  have hc2 := hc_mul s; have hc3 := hc_mul (t + 2); omega

/-- **Section 3.1 Communication Complexity (`main.tex:334`)**: for general `(n × m)` by
`(m × k)` matrices (`n, m, k ≥ 1`) and `s ≥ 1`, Algorithm 1 communication is `O(log(n * m * k))`
(plus `O(log s + log(t + 2))` for the range bit-widths). -/
theorem alg1CommElems_rect_le {n m k s t : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (_hs : 1 ≤ s) :
    alg1CommElems n m k s t ≤
      31 * Nat.clog 2 (n * m * k) + 2 * Nat.clog 2 s + 2 * Nat.clog 2 (t + 2) + 26 :=
  alg1CommElems_le_of_clog
    (Nat.clog_mono_right 2 ((Nat.le_mul_of_pos_right n hm).trans (Nat.le_mul_of_pos_right _ hk)))
    (Nat.clog_mono_right 2 ((Nat.le_mul_of_pos_left m hn).trans (Nat.le_mul_of_pos_right _ hk)))
    (Nat.clog_mono_right 2 (Nat.le_mul_of_pos_left k (Nat.mul_pos hn hm)))

/-- **Table 1 Communication Complexity (`main.tex:170`)**: for `n × n` matrices and fixed `(s, t)`,
Algorithm 1 communication is `O(log n)`
(`≤ 31 * Nat.clog 2 n + 2 * Nat.clog 2 s + 2 * Nat.clog 2 (t + 2) + 26`). -/
theorem alg1CommElems_square_le {n s t : ℕ} (_hn : 1 ≤ n) (_hs : 1 ≤ s) :
    alg1CommElems n n n s t ≤ 31 * Nat.clog 2 n + 2 * Nat.clog 2 s + 2 * Nat.clog 2 (t + 2) + 26 :=
  alg1CommElems_le_of_clog le_rfl le_rfl le_rfl

private lemma pow_clog_two_add_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    2 ^ (Nat.clog 2 a + Nat.clog 2 b) ≤ 4 * (a * b) := by
  rw [pow_add]
  nlinarith [mul_le_mul (pow_clog_two_le ha) (pow_clog_two_le hb) (Nat.zero_le _) (Nat.zero_le _)]

/-- **Table 1 Prover Complexity (`main.tex:170`)**: for general `(n, m, k)` (`≥ 1`) and `s ≥ 1`,
prover work is `O(n * m * k * (s + t + 2))` (`O(n^3)` for `n × n` matrices with fixed `s, t`). -/
theorem alg1ProverOps_rect_le {n m k s t : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k) (hs : 1 ≤ s) :
    alg1ProverOps n m k s t ≤ (620 + 216 * (s + t)) * (n * m * k) := by
  unfold alg1ProverOps; dsimp only
  have hnm_2 := pow_clog_two_add_le hn hm
  have hmk_2 := pow_clog_two_add_le hm hk; have hnk_2 := pow_clog_two_add_le hn hk
  let hp := fun x y (h : 2 ^ x ≤ y) => (polyCommitProverOps_le x).trans (Nat.mul_le_mul_left 13 h)
  have hp_nm := hp _ _ hnm_2; have hp_mk := hp _ _ hmk_2; have hp_nk := hp _ _ hnk_2
  have hrp_E := (rangeProofProverOps_le (Nat.one_le_pow _ _ (by decide)) hs).trans
    (Nat.mul_le_mul_left 54 (Nat.mul_le_mul_right s hnk_2))
  have hrp_C' := (rangeProofProverOps_le (Nat.one_le_pow _ _ (by decide))
    (by omega : 1 ≤ t + 2)).trans (Nat.mul_le_mul_left 54 (Nat.mul_le_mul_right (t + 2) hnk_2))
  have hnm := Nat.le_mul_of_pos_right (n * m) hk
  have hmk : m * k ≤ n * m * k := (by nlinarith); have hnk : n * k ≤ n * m * k := by nlinarith
  have htri : 2 ^ (Nat.clog 2 n + Nat.clog 2 m + Nat.clog 2 k) ≤ 8 * (n * m * k) := by
    rw [pow_add]; nlinarith [mul_le_mul hnm_2 (pow_clog_two_le hk) (Nat.zero_le _) (Nat.zero_le _)]
  nlinarith

/-- Square-matrix corollary matching **Table 1 (`main.tex:170`)**: `O(n^3)` prover operations for
`n × n` matrices with fixed `(s, t)`. -/
theorem alg1ProverOps_square_le {n s t : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    alg1ProverOps n n n s t ≤ (620 + 216 * (s + t)) * n ^ 3 :=
  (alg1ProverOps_rect_le hn hn hn hs (t := t)).trans_eq (by ring)

/-- **Unconditional Rectangular Verifier Complexity**: for arbitrary `(n, m, k)` (`≥ 1`),
verifier work is `O(nm + mk + nk * (s + t + 2))` (`O(n^2)` for `n × n` matrices in Table 1). -/
theorem alg1VerifierOps_rect_le {n m k s t : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hs : 1 ≤ s) :
    alg1VerifierOps n m k s t ≤
      42 * (n * m) + 42 * (m * k) + (176 * (s + t) + 394) * (n * k) := by
  unfold alg1VerifierOps; dsimp only
  have hnm_2 := pow_clog_two_add_le hn hm
  have hmk_2 := pow_clog_two_add_le hm hk; have hnk_2 := pow_clog_two_add_le hn hk
  have hlog : ∀ x, Nat.clog 2 x ≤ x := fun x =>
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_pow_self (a := 2) (by decide)).le
  have hlog_n := hlog n; have hlog_m := hlog m; have hlog_k := hlog k
  let hv := fun x y (h : 2 ^ x ≤ y) =>
    (polyCommitVerifierOps_le x).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 9 h) 3)
  have hv_nm := hv _ _ hnm_2; have hv_mk := hv _ _ hmk_2; have hv_nk := hv _ _ hnk_2
  have hrp_E := (rangeProofVerifierOps_le (Nat.one_le_pow _ _ (by decide)) hs).trans
    (Nat.mul_le_mul_left 44 (Nat.mul_le_mul_right s hnk_2))
  have hrp_C' := (rangeProofVerifierOps_le (Nat.one_le_pow _ _ (by decide))
    (by omega : 1 ≤ t + 2)).trans (Nat.mul_le_mul_left 44 (Nat.mul_le_mul_right (t + 2) hnk_2))
  have hnm1 := Nat.le_mul_of_pos_right n hm; have hnm_pos := Nat.mul_pos hn hm
  have hmk1 := Nat.le_mul_of_pos_left k hm; have hmk2 := Nat.le_mul_of_pos_right m hk
  have hnk1 := Nat.mul_pos hn hk; nlinarith

/-- Square-matrix corollary matching **Table 1 (`main.tex:170`)**: `O(n^2)` verifier operations for
`n × n` matrices with fixed `(s, t)`. -/
theorem alg1VerifierOps_square_le {n s t : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    alg1VerifierOps n n n s t ≤ (176 * (s + t) + 478) * n ^ 2 :=
  (alg1VerifierOps_rect_le hn hn hn hs (t := t)).trans_eq (by ring)

/-- Conditional `O(n * m + m * k)` verifier bound (`main.tex:334`) whenever `min n k ≤ c * m`. -/
theorem alg1VerifierOps_cond_rect_le {n m k s t c : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hk : 1 ≤ k)
    (hs : 1 ≤ s) (hbal : min n k ≤ c * m) :
    alg1VerifierOps n m k s t ≤ (42 + c * (176 * (s + t) + 394)) * (n * m + m * k) := by
  have hrect := alg1VerifierOps_rect_le hn hm hk hs (t := t)
  have hnk : n * k ≤ c * (n * m + m * k) := by
    rcases le_total n k with hle | hle
    · have : n ≤ c * m := by simpa [min_eq_left hle] using hbal
      nlinarith
    · have : k ≤ c * m := by simpa [min_eq_right hle] using hbal
      nlinarith
  nlinarith

/-- Counterexample showing that for general rectangular matrices (`m = 1`, `n = k`),
`alg1VerifierOps n 1 n s t` grows as `Ω(n^2)` and therefore cannot be bounded by
`C * (n * 1 + 1 * n)` as claimed in `main.tex:334` without a dimension-balance condition. -/
theorem alg1VerifierOps_rect_counterexample (s t C : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ C * (n * 1 + 1 * n) < alg1VerifierOps n 1 n s t := by
  refine ⟨2 * C + 1, by omega, ?_⟩
  set n := 2 * C + 1
  have hle := Nat.le_pow_clog (by decide : 1 < 2) n
  have hp : n * n ≤ 2 ^ (Nat.clog 2 n + Nat.clog 2 n) :=
    (pow_add 2 _ _).symm ▸ Nat.mul_le_mul hle hle
  have hlow : n * n ≤ alg1VerifierOps n 1 n s t :=
    (hp.trans ((Nat.le_mul_of_pos_right (2 ^ (Nat.clog 2 n + Nat.clog 2 n))
        (Nat.succ_pos (t + 1))).trans
      (rangeProofVerifierOps_ge_mul _ (t + 2)))).trans
      (by unfold alg1VerifierOps; dsimp only; omega)
  nlinarith [show n = 2 * C + 1 from rfl]

/-! ### Algorithm 8 Complexity Bounds -/

/-- Communication elements (group + field) of `alg8LayerSpec` for an `(n × k)` matrix with `r`-bit
non-negativity range proof: `P_Y, P_B` (`2` commitments), Algorithm 6 (`2^(clog 2 n + clog 2 k)`,
`r`), and Algorithm 7 (`1 + 4 * v + 2 * polyCommitCommElems v` elements). -/
@[expose] def alg8LayerCommElems (n k r : ℕ) : ℕ :=
  let v := Nat.clog 2 n + Nat.clog 2 k
  2 + rangeProofCommElems (2 ^ v) r + (1 + 4 * v + 2 * polyCommitCommElems v)

/-- Communication elements (group + field) of full Algorithm 8 (`algorithm8Spec`,
`main.tex:799-824`) for an `(n × k)` matrix with `r`-bit non-negativity range proof: `P_A, P_Y, P_B`
(`3` commitments), Algorithm 6 (`2^(clog 2 n + clog 2 k)`, `r`), and Algorithm 7
(`O(log(nk) + log r)`). -/
@[expose] def alg8CommElems (n k r : ℕ) : ℕ :=
  1 + alg8LayerCommElems n k r

theorem alg8CommElems_eq (n k r : ℕ) :
    alg8CommElems n k r =
      let v := Nat.clog 2 n + Nat.clog 2 k
      3 + rangeProofCommElems (2 ^ v) r + (1 + 4 * v + 2 * polyCommitCommElems v) := by
  simp only [alg8CommElems, alg8LayerCommElems]; omega

/-- Prover operations of Algorithm 8 (`O(n * k * r)`). -/
@[expose] def alg8ProverOps (n k r : ℕ) : ℕ :=
  let v := Nat.clog 2 n + Nat.clog 2 k
  2 * 2 ^ v + rangeProofProverOps (2 ^ v) r + 6 * 2 ^ v + 2 * polyCommitProverOps v

/-- Verifier operations of Algorithm 8 (`O(n * k * r)`). -/
@[expose] def alg8VerifierOps (n k r : ℕ) : ℕ :=
  let v := Nat.clog 2 n + Nat.clog 2 k
  rangeProofVerifierOps (2 ^ v) r + 5 * v + 2 * polyCommitVerifierOps v + 3

/-- Communication complexity of `alg8LayerSpec`: `O(log n + log k + log r)`. -/
theorem alg8LayerCommElems_le {n k r : ℕ} (_hr : 1 ≤ r) :
    alg8LayerCommElems n k r ≤ 12 * (Nat.clog 2 n + Nat.clog 2 k) + 2 * Nat.clog 2 r + 15 := by
  unfold alg8LayerCommElems; simp only [rangeProofCommElems_eq, polyCommitCommElems_eq]
  have hc1 := Nat.clog_pow 2 (Nat.clog 2 n + Nat.clog 2 k) (by decide)
  have hc2 : Nat.clog 2 (2 ^ (Nat.clog 2 n + Nat.clog 2 k) * r) ≤
      (Nat.clog 2 n + Nat.clog 2 k) + Nat.clog 2 r := by
    have hpow : 2 ^ (Nat.clog 2 n + Nat.clog 2 k) * r ≤
        2 ^ (Nat.clog 2 n + Nat.clog 2 k + Nat.clog 2 r) := by
      rw [pow_add (a := 2) (m := Nat.clog 2 n + Nat.clog 2 k)]
      exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide : 1 < 2) r)
    exact (Nat.clog_mono_right 2 hpow).trans (Nat.clog_pow _ _ (by decide : 1 < 2)).le
  omega

/-- Communication complexity of full Algorithm 8 (`algorithm8Spec`, `main.tex:793-827`):
`O(log n + log k + log r)`. -/
theorem alg8CommElems_le {n k r : ℕ} (hr : 1 ≤ r) :
    alg8CommElems n k r ≤ 12 * (Nat.clog 2 n + Nat.clog 2 k) + 2 * Nat.clog 2 r + 16 := by
  rw [alg8CommElems]; linarith [alg8LayerCommElems_le (n := n) (k := k) hr]

/-- Prover complexity of Algorithm 8 (`O(n * k * r)`: `≤ (136 + 216 * r) * (n * k)` for
`1 ≤ n, k, r`). -/
theorem alg8ProverOps_le {n k r : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    alg8ProverOps n k r ≤ (136 + 216 * r) * (n * k) := by
  unfold alg8ProverOps
  have h2v : 2 ^ (Nat.clog 2 n + Nat.clog 2 k) ≤ 4 * (n * k) := by
    rw [pow_add]
    nlinarith [mul_le_mul (pow_clog_two_le hn) (pow_clog_two_le hk) (Nat.zero_le _) (Nat.zero_le _)]
  have hrp := (rangeProofProverOps_le (Nat.one_le_pow _ _ (by decide)) hr).trans
    (by nlinarith [h2v] : 54 * (2 ^ (Nat.clog 2 n + Nat.clog 2 k) * r) ≤ 216 * r * (n * k))
  have hpc := (polyCommitProverOps_le _).trans
    (by nlinarith [h2v] : 13 * 2 ^ (Nat.clog 2 n + Nat.clog 2 k) ≤ 52 * (n * k))
  nlinarith [h2v, hrp, hpc]

/-- Verifier complexity of Algorithm 8: `O(n * k * r)` (`≤ (176 * r + 92) * (n * k) + 9` for
`1 ≤ n, k, r`). -/
theorem alg8VerifierOps_le {n k r : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    alg8VerifierOps n k r ≤ (176 * r + 92) * (n * k) + 9 := by
  unfold alg8VerifierOps
  have h2v : 2 ^ (Nat.clog 2 n + Nat.clog 2 k) ≤ 4 * (n * k) := by
    rw [pow_add]
    nlinarith [mul_le_mul (pow_clog_two_le hn) (pow_clog_two_le hk) (Nat.zero_le _) (Nat.zero_le _)]
  have hlog : Nat.clog 2 n + Nat.clog 2 k ≤ 2 * (n * k) := by
    have hn_l : Nat.clog 2 n ≤ n :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_pow_self (a := 2) (by decide)).le
    have hk_l : Nat.clog 2 k ≤ k :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_pow_self (a := 2) (by decide)).le
    nlinarith [hn, hk]
  have hrp := (rangeProofVerifierOps_le (Nat.one_le_pow _ _ (by decide)) hr).trans
    (by nlinarith [h2v] : 44 * (2 ^ (Nat.clog 2 n + Nat.clog 2 k) * r) ≤ 176 * r * (n * k))
  have hpc := (polyCommitVerifierOps_le _).trans
    (by nlinarith [h2v] : 9 * 2 ^ (Nat.clog 2 n + Nat.clog 2 k) + 3 ≤ 36 * (n * k) + 3)
  nlinarith [hlog, hrp, hpc]

end Papers.arxiv_2505_17623
