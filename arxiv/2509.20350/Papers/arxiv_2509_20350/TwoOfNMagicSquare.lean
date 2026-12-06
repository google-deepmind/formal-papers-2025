module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghao Fu, Minglong Qin, Haochen Xu,
   Penghui Yao, "Nonlocal Games in the High-Noise Regime: Optimal Quantum Values and Rigidity",
   arXiv:2509.20350, https://arxiv.org/abs/2509.20350. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2509_20350.MagicSquareSelfTest
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2-out-of-`n` Magic Square Game Under Noise (`arXiv:2509.20350`, §4.2)

This module formalizes Section 4.2 of Fu, Qin, Xu, and Yao (`arXiv:2509.20350`):

* `thm_two_of_n_mgs_value_upper_bound`: value upper bound
  `S.winProb φ ≤ (1 + ρ) / 2 + ε_tr² / (4 ρ)` on `(Δ_ρ^{(16)}(Φ^{⊗ 2}))^{⊗ n'}`.
* `lem_two_of_n_mgs_induced_win`: conditioning on any distinct pair `(i, j)` and line `y` yields
  an induced single-index Magic Square strategy winning with probability
  `≥ (1 + ρ) / 2 - (12 n² ε_win + 3 n² ε_tr² / ρ)`.
* `lem_two_of_n_mgs_cross_comm` (`eq:2n-ms-cross-comm`): observables of distinct indices
  approximately commute, `‖[Q_{i,z₁}, Q_{j,z₂}]‖_2 ≤ 5088 n √ε`.
* `lem_comm_all_canonical_zero`: any `4 × 4` traceless matrix commuting within `δ` with the four
  canonical two-qubit Pauli generators `{X⊗I, Z⊗I, I⊗X, I⊗Z}` has `‖M‖_2 ≤ δ`.
* `thm_two_of_n_mgs_rigidity` (`2-of-n-thm-rigidity`, Theorem IV.11): full parallel rigidity
  theorem (pairwise distinct registers, single-register concentration, and local unitary alignment
  to `msCanonicalTable`).
-/

public section

namespace Papers.arxiv_2509_20350

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Induced single-index strategies and value upper bound -/

section TwoOfNMagicSquareValue

/-- Induced single-index Alice strategy for index `i` obtained by fixing companion index `j ≠ i`
and companion line `y : MSLine` in a 2-out-of-`n` Magic Square strategy. -/
noncomputable def msAliceInduced {n n' : ℕ} (S : TwoOfNMagicSquareStrategy n n')
    (i j : Fin n) (hij : i ≠ j) (y : MSLine) :
    MSLine → POVM (Fin 3 → Bool) (Fin n' → Fin 2 × Fin 2) :=
  fun x => msPairFirstPOVM (S.alicePair i j hij x y)

/-- Induced single-index Bob strategy for index `i` obtained by fixing companion index `j ≠ i`
and companion line `y : MSLine`. -/
noncomputable def msBobInduced {n n' : ℕ} (S : TwoOfNMagicSquareStrategy n n')
    (i j : Fin n) (hij : i ≠ j) (y : MSLine) :
    MSLine → POVM (Fin 3 → Bool) (Fin n' → Fin 2 × Fin 2) :=
  fun x => msPairFirstPOVM (S.bobPair i j hij x y)

private theorem msAliceInduced_eq {n n' : ℕ} (S : TwoOfNMagicSquareStrategy n n')
    (i j : Fin n) (hij : i ≠ j) (y : MSLine) :
    msAliceInduced S i j hij y = fun x => msPairFirstPOVM (S.alicePair i j hij x y) := rfl

private theorem msBobInduced_eq {n n' : ℕ} (S : TwoOfNMagicSquareStrategy n n')
    (i j : Fin n) (hij : i ≠ j) (y : MSLine) :
    msBobInduced S i j hij y = fun x => msPairFirstPOVM (S.bobPair i j hij x y) := rfl

private theorem msLineObs_msPairFirstPOVM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : MSLine → POVM ((Fin 3 → Bool) × (Fin 3 → Bool)) ι) (x : MSLine) (pos : Fin 3) :
    msLineObs (fun x' => msPairFirstPOVM (f x')) x pos = msPairFirstObs (f x) pos := by
  rw [msLineObs_eq, msPairFirstObs_eq]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [msPairFirstPOVM_effect, Finset.smul_sum]

private theorem msPairSecondObs_alicePair {n n' : ℕ} (S : TwoOfNMagicSquareStrategy n n')
    (i j : Fin n) (hij : i ≠ j) (x y : MSLine) (pos : Fin 3) :
    msPairSecondObs (S.alicePair i j hij x y) pos =
      msLineObs (msAliceInduced S j i hij.symm x) y pos := by
  rw [msAliceInduced_eq, msLineObs_msPairFirstPOVM, msPairSecondObs_eq, msPairFirstObs_eq,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [S.alicePair_symm]

private theorem msTraceError_aliceInduced_le {n n' : ℕ} {ε_tr : ℝ}
    {S : TwoOfNMagicSquareStrategy n n'} (htr : S.HasTraceBound ε_tr)
    (i j : Fin n) (hij : i ≠ j) (y : MSLine) :
    msTraceError (msAliceInduced S i j hij y) (S.bobSingle i) ≤ ε_tr := by
  rw [msTraceError_le_iff]
  intro r c
  have hrow : msRowObs (msAliceInduced S i j hij y) r c =
      msPairFirstObs (S.alicePair i j hij (Sum.inl r) y) c := by
    rw [← msLineObs_inl, msAliceInduced_eq, msLineObs_msPairFirstPOVM]
  have hcol : msColObs (msAliceInduced S i j hij y) r c =
      msPairFirstObs (S.alicePair i j hij (Sum.inr c) y) r := by
    rw [← msLineObs_inr, msAliceInduced_eq, msLineObs_msPairFirstPOVM]
  rw [hrow, hcol]
  exact ⟨⟨htr.aliceFirst_le i j hij (Sum.inl r) y c,
    htr.aliceFirst_le i j hij (Sum.inr c) y r⟩, htr.bobSingle_le i (r, c)⟩

private theorem msTraceError_bobInduced_le {n n' : ℕ} {ε_tr : ℝ}
    {S : TwoOfNMagicSquareStrategy n n'} (htr : S.HasTraceBound ε_tr)
    (i j : Fin n) (hij : i ≠ j) (y : MSLine) :
    msTraceError (msBobInduced S i j hij y) (S.aliceSingle i) ≤ ε_tr := by
  rw [msTraceError_le_iff]
  intro r c
  have hrow : msRowObs (msBobInduced S i j hij y) r c =
      msPairFirstObs (S.bobPair i j hij (Sum.inl r) y) c := by
    rw [← msLineObs_inl, msBobInduced_eq, msLineObs_msPairFirstPOVM]
  have hcol : msColObs (msBobInduced S i j hij y) r c =
      msPairFirstObs (S.bobPair i j hij (Sum.inr c) y) r := by
    rw [← msLineObs_inr, msBobInduced_eq, msLineObs_msPairFirstPOVM]
  rw [hrow, hcol]
  exact ⟨⟨htr.bobFirst_le i j hij (Sum.inl r) y c,
    htr.bobFirst_le i j hij (Sum.inr c) y r⟩, htr.aliceSingle_le i (r, c)⟩

/-- Helper: `(Δ_ρ^{(16)}(Φ^{⊗ 2}))^{⊗ n'}` is symmetric under swapping Alice and Bob. -/
private theorem trace_kronecker_depolarizedTwoEpr_swap {n' : ℕ} (ρ : ℝ)
    {A B : Matrix (Fin n' → Fin 2 × Fin 2) (Fin n' → Fin 2 × Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (((A ⊗ₖ B) * bipartiteTensorPower n' (depolarizedTwoEpr ρ)).trace).re =
      (((B ⊗ₖ A) * bipartiteTensorPower n' (depolarizedTwoEpr ρ)).trace).re := by
  rw [(trace_kronecker_depolarizedTwoEpr_eq_noisyObs (n := n') ρ hA hB).1,
    (trace_kronecker_depolarizedTwoEpr_eq_noisyObs (n := n') ρ hB hA).2]
  have htr : normTrace (twoQubitPauliBasis.noisyObs (msDepolWeights ρ) B * Aᵀ) =
      normTrace (A * twoQubitPauliBasis.noisyObs (msDepolWeights ρ) Bᵀ) := by
    calc normTrace (twoQubitPauliBasis.noisyObs (msDepolWeights ρ) B * Aᵀ)
        = normTrace ((twoQubitPauliBasis.noisyObs (msDepolWeights ρ) B * Aᵀ)ᵀ) :=
          (normTrace_transpose _).symm
      _ = normTrace (A * (twoQubitPauliBasis.noisyObs (msDepolWeights ρ) B)ᵀ) := by
          rw [transpose_mul, transpose_transpose]
      _ = normTrace (A * twoQubitPauliBasis.noisyObs (msDepolWeights ρ) Bᵀ) := by
          rw [twoQubitPauliBasis_noisyObs_transpose]
  rw [htr]

/-- Helper: PSD pairing nonnegativity `0 ≤ Re(Tr((E ⊗ F) φ))` on `depolarizedTwoEpr`. -/
private theorem trace_kronecker_posSemidef_nonneg {n' : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {E F : Matrix (Fin n' → Fin 2 × Fin 2) (Fin n' → Fin 2 × Fin 2) ℂ}
    (hE : E.PosSemidef) (hF : F.PosSemidef) :
    0 ≤ (((E ⊗ₖ F) * bipartiteTensorPower n' (depolarizedTwoEpr ρ)).trace).re := by
  have hφ : (bipartiteTensorPower n' (depolarizedTwoEpr ρ)).PosSemidef :=
    (isDensityMatrix_bipartiteTensorPower (isDensityMatrix_depolarizedTwoEpr hρ0 hρ1)).posSemidef
  have hnn := normTrace_mul_nonneg_of_posSemidef (hE.kronecker hF) hφ
  rw [normTrace_eq, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul] at hnn
  have hpos : (0 : ℝ) < (Fintype.card
      ((Fin n' → Fin 2 × Fin 2) × (Fin n' → Fin 2 × Fin 2)) : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  exact nonneg_of_mul_nonneg_right hnn hpos

private theorem alicePair_branch_le_msWinProb {n n' : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (S : TwoOfNMagicSquareStrategy n n') (i j : Fin n) (hij : i ≠ j) (y : MSLine) :
    let φ := bipartiteTensorPower n' (depolarizedTwoEpr ρ)
    (1 / 18 : ℝ) * ∑ x : MSLine, ∑ pos : Fin 3,
      (∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Bool,
        if msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c then
          (((S.alicePair i j hij x y).effect (a, b) ⊗ₖ
            (S.bobSingle i (msLineCell x pos)).effect c) * φ).trace.re
        else 0) ≤
      msWinProb φ (msAliceInduced S i j hij y) (S.bobSingle i) := by
  intro φ
  rw [msWinProb_eq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun pos _ =>
    Finset.sum_le_sum fun a _ => ?_) (by norm_num)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun c _ => ?_
  by_cases hac : msTripleXor a = msParityTarget x ∧ a pos = c
  · rcases hac with ⟨ha, hc⟩
    simp only [ha, hc, true_and, and_true, ite_true]
    have hsum_eff : ((msAliceInduced S i j hij y x).effect a ⊗ₖ
        (S.bobSingle i (msLineCell x pos)).effect c) * φ =
        ∑ b : Fin 3 → Bool,
          (((S.alicePair i j hij x y).effect (a, b) ⊗ₖ
            (S.bobSingle i (msLineCell x pos)).effect c) * φ) := by
      have hk : (msAliceInduced S i j hij y x).effect a ⊗ₖ
          (S.bobSingle i (msLineCell x pos)).effect c =
          ∑ b : Fin 3 → Bool,
            ((S.alicePair i j hij x y).effect (a, b) ⊗ₖ
              (S.bobSingle i (msLineCell x pos)).effect c) := by
        rw [msAliceInduced_eq, msPairFirstPOVM_effect]
        ext ⟨p, q⟩ ⟨r, s⟩; simp [kroneckerMap_apply, Finset.sum_mul]
      rw [hk, Finset.sum_mul]
    rw [hsum_eff, trace_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    split_ifs
    · exact le_rfl
    · exact trace_kronecker_posSemidef_nonneg hρ0 hρ1
        ((S.alicePair i j hij x y).posSemidef (a, b))
        ((S.bobSingle i (msLineCell x pos)).posSemidef c)
  · have h0 : ∀ b : Fin 3 → Bool,
        ¬(msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c) :=
      fun b h => hac ⟨h.1, h.2.2⟩
    simp [hac, h0]

private theorem bobPair_branch_le_msWinProb {n n' : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (S : TwoOfNMagicSquareStrategy n n') (i j : Fin n) (hij : i ≠ j) (y : MSLine) :
    let φ := bipartiteTensorPower n' (depolarizedTwoEpr ρ)
    (1 / 18 : ℝ) * ∑ x : MSLine, ∑ pos : Fin 3,
      (∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Bool,
        if msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c then
          (((S.aliceSingle i (msLineCell x pos)).effect c ⊗ₖ
            (S.bobPair i j hij x y).effect (a, b)) * φ).trace.re
        else 0) ≤
      msWinProb φ (msBobInduced S i j hij y) (S.aliceSingle i) := by
  intro φ
  rw [msWinProb_eq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun pos _ =>
    Finset.sum_le_sum fun a _ => ?_) (by norm_num)
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun c _ => ?_
  by_cases hac : msTripleXor a = msParityTarget x ∧ a pos = c
  · rcases hac with ⟨ha, hc⟩
    simp only [ha, hc, true_and, and_true, ite_true]
    have hsum_eff : ((msBobInduced S i j hij y x).effect a ⊗ₖ
        (S.aliceSingle i (msLineCell x pos)).effect c) * φ =
        ∑ b : Fin 3 → Bool,
          (((S.bobPair i j hij x y).effect (a, b) ⊗ₖ
            (S.aliceSingle i (msLineCell x pos)).effect c) * φ) := by
      have hk : (msBobInduced S i j hij y x).effect a ⊗ₖ
          (S.aliceSingle i (msLineCell x pos)).effect c =
          ∑ b : Fin 3 → Bool,
            ((S.bobPair i j hij x y).effect (a, b) ⊗ₖ
              (S.aliceSingle i (msLineCell x pos)).effect c) := by
        rw [msBobInduced_eq, msPairFirstPOVM_effect]
        ext ⟨p, q⟩ ⟨r, s⟩; simp [kroneckerMap_apply, Finset.sum_mul]
      rw [hk, Finset.sum_mul]
    rw [hsum_eff, trace_sum, Complex.re_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    split_ifs
    · rw [trace_kronecker_depolarizedTwoEpr_swap ρ
        ((S.aliceSingle i (msLineCell x pos)).posSemidef c).isHermitian
        ((S.bobPair i j hij x y).posSemidef (a, b)).isHermitian]
    · exact trace_kronecker_posSemidef_nonneg hρ0 hρ1
        ((S.bobPair i j hij x y).posSemidef (a, b))
        ((S.aliceSingle i (msLineCell x pos)).posSemidef c)
  · have h0 : ∀ b : Fin 3 → Bool,
        ¬(msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c) :=
      fun b h => hac ⟨h.1, h.2.2⟩
    simp [hac, h0]

private theorem pairs_card_eq {n : ℕ} :
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).card = n * (n - 1) := by
  have hcompl : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).card +
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2).card = n * n := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun p : Fin n × Fin n => p.1 = p.2)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h1
    change (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2).card +
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).card = n * n at h1
    omega
  have hdiag : (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2).card = n := by
    have heq : (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2) =
        Finset.univ.image (fun i : Fin n => (i, i)) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [heq, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  cases n with
  | zero => simp
  | succ m =>
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub]
    have hmul : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    omega

private noncomputable def twoOfNMgsValA {n n' : ℕ} (ρ : ℝ) (S : TwoOfNMagicSquareStrategy n n')
    (p : Fin n × Fin n) (y : MSLine) : ℝ :=
  if h : p.1 ≠ p.2 then
    (1 / 18 : ℝ) * ∑ x : MSLine, ∑ pos : Fin 3,
      ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Bool,
        if msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c then
          (((S.alicePair p.1 p.2 h x y).effect (a, b) ⊗ₖ
            (S.bobSingle p.1 (msLineCell x pos)).effect c) *
            bipartiteTensorPower n' (depolarizedTwoEpr ρ)).trace.re
        else 0
  else 0

private noncomputable def twoOfNMgsValB {n n' : ℕ} (ρ : ℝ) (S : TwoOfNMagicSquareStrategy n n')
    (p : Fin n × Fin n) (y : MSLine) : ℝ :=
  if h : p.1 ≠ p.2 then
    (1 / 18 : ℝ) * ∑ x : MSLine, ∑ pos : Fin 3,
      ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Bool,
        if msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c then
          (((S.aliceSingle p.1 (msLineCell x pos)).effect c ⊗ₖ
            (S.bobPair p.1 p.2 h x y).effect (a, b)) *
            bipartiteTensorPower n' (depolarizedTwoEpr ρ)).trace.re
        else 0
  else 0

private theorem twoOfNMgsValA_le {n n' : ℕ} {ρ ε_tr : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (S : TwoOfNMagicSquareStrategy n n') (htr : S.HasTraceBound ε_tr)
    {p : Fin n × Fin n} (h : p.1 ≠ p.2) (y : MSLine) :
    twoOfNMgsValA ρ S p y ≤ (1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ) := by
  simp only [twoOfNMgsValA]
  split_ifs
  exact (alicePair_branch_le_msWinProb hρ.le hρ1.le S p.1 p.2 h y).trans
    (thm_mgs_winning_rate_upper_bound hρ hρ1 (msAliceInduced S p.1 p.2 h y)
      (S.bobSingle p.1) (msTraceError_aliceInduced_le htr p.1 p.2 h y)).2.2.1

private theorem twoOfNMgsValB_le {n n' : ℕ} {ρ ε_tr : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1)
    (S : TwoOfNMagicSquareStrategy n n') (htr : S.HasTraceBound ε_tr)
    {p : Fin n × Fin n} (h : p.1 ≠ p.2) (y : MSLine) :
    twoOfNMgsValB ρ S p y ≤ (1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ) := by
  simp only [twoOfNMgsValB]
  split_ifs
  exact (bobPair_branch_le_msWinProb hρ.le hρ1.le S p.1 p.2 h y).trans
    (thm_mgs_winning_rate_upper_bound hρ hρ1 (msBobInduced S p.1 p.2 h y)
      (S.aliceSingle p.1) (msTraceError_bobInduced_le htr p.1 p.2 h y)).2.2.1

private theorem twoOfNMgs_winProb_eq_sum {n n' : ℕ} (hn : 2 ≤ n) (ρ : ℝ)
    (S : TwoOfNMagicSquareStrategy n n') :
    S.winProb (bipartiteTensorPower n' (depolarizedTwoEpr ρ)) =
      (1 / (12 * ((Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).card : ℝ))) *
        ∑ p ∈ Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2,
          ∑ y : MSLine, (twoOfNMgsValA ρ S p y + twoOfNMgsValB ρ S p y) := by
  set pairs := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2
  have hp_pos : (0 : ℝ) < (pairs.card : ℝ) := by
    rw [pairs_card_eq]
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  rw [TwoOfNMagicSquareStrategy.winProb_eq]
  dsimp only
  have hinner (p : Fin n × Fin n) (hp : p ∈ pairs) :
      ∑ x : MSLine, ∑ y : MSLine, ∑ pos : Fin 3,
        (if h : p.1 ≠ p.2 then
          (∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Bool,
            if msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c
            then (((S.alicePair p.1 p.2 h x y).effect (a, b) ⊗ₖ
              (S.bobSingle p.1 (msLineCell x pos)).effect c) *
              bipartiteTensorPower n' (depolarizedTwoEpr ρ)).trace.re else 0) +
          (∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Bool,
            if msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c
            then (((S.aliceSingle p.1 (msLineCell x pos)).effect c ⊗ₖ
              (S.bobPair p.1 p.2 h x y).effect (a, b)) *
              bipartiteTensorPower n' (depolarizedTwoEpr ρ)).trace.re else 0)
        else 0) =
      18 * ∑ y : MSLine, (twoOfNMgsValA ρ S p y + twoOfNMgsValB ρ S p y) := by
    have h : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [twoOfNMgsValA, twoOfNMgsValB]
    have hdrop : ∑ x : MSLine, ∑ pos : Fin 3,
        (if h' : p.1 ≠ p.2 then
          (∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Bool,
            if msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c
            then (((S.alicePair p.1 p.2 h' x y).effect (a, b) ⊗ₖ
              (S.bobSingle p.1 (msLineCell x pos)).effect c) *
              bipartiteTensorPower n' (depolarizedTwoEpr ρ)).trace.re else 0) +
          (∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Bool,
            if msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c
            then (((S.aliceSingle p.1 (msLineCell x pos)).effect c ⊗ₖ
              (S.bobPair p.1 p.2 h' x y).effect (a, b)) *
              bipartiteTensorPower n' (depolarizedTwoEpr ρ)).trace.re else 0)
        else 0) =
        (∑ x : MSLine, ∑ pos : Fin 3,
          ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Bool,
            if msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c
            then (((S.alicePair p.1 p.2 h x y).effect (a, b) ⊗ₖ
              (S.bobSingle p.1 (msLineCell x pos)).effect c) *
              bipartiteTensorPower n' (depolarizedTwoEpr ρ)).trace.re else 0) +
        (∑ x : MSLine, ∑ pos : Fin 3,
          ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, ∑ c : Bool,
            if msTripleXor a = msParityTarget x ∧ msTripleXor b = msParityTarget y ∧ a pos = c
            then (((S.aliceSingle p.1 (msLineCell x pos)).effect c ⊗ₖ
              (S.bobPair p.1 p.2 h x y).effect (a, b)) *
              bipartiteTensorPower n' (depolarizedTwoEpr ρ)).trace.re else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun pos _ => by split_ifs; rfl
    rw [hdrop]
    split_ifs
    ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  change (1 / (2 * (pairs.card : ℝ) * 6 * 6 * 3)) *
      (18 * ∑ p ∈ pairs, ∑ y : MSLine, (twoOfNMgsValA ρ S p y + twoOfNMgsValB ρ S p y)) =
      (1 / (12 * (pairs.card : ℝ))) *
        ∑ p ∈ pairs, ∑ y : MSLine, (twoOfNMgsValA ρ S p y + twoOfNMgsValB ρ S p y)
  field_simp [hp_pos.ne']
  ring

/-- **2-out-of-`n` Magic Square value upper bound**: on `(Δ_ρ^{(16)}(Φ^{⊗ 2}))^{⊗ n'}` (`2 ≤ n`,
`0 < ρ < 1`), every strategy with trace bound `ε_tr` wins with probability at most
`(1 + ρ) / 2 + ε_tr² / (4 ρ)`. -/
theorem thm_two_of_n_mgs_value_upper_bound {n n' : ℕ} (hn : 2 ≤ n) {ρ ε_tr : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (S : TwoOfNMagicSquareStrategy n n')
    (htr : S.HasTraceBound ε_tr) :
    S.winProb (bipartiteTensorPower n' (depolarizedTwoEpr ρ)) ≤
      (1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ) := by
  set pairs := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2
  have hp_pos : (0 : ℝ) < (pairs.card : ℝ) := by
    rw [pairs_card_eq]
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  set U : ℝ := (1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ)
  rw [twoOfNMgs_winProb_eq_sum hn]
  have hsum_le : ∑ p ∈ pairs, ∑ y : MSLine, (twoOfNMgsValA ρ S p y + twoOfNMgsValB ρ S p y) ≤
      12 * (pairs.card : ℝ) * U := by
    calc ∑ p ∈ pairs, ∑ y : MSLine, (twoOfNMgsValA ρ S p y + twoOfNMgsValB ρ S p y)
        ≤ ∑ _p ∈ pairs, ∑ _y : MSLine, (2 * U) :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun y _ => by
            have h := (Finset.mem_filter.mp hp).2
            simp only [U]
            linarith [twoOfNMgsValA_le hρ hρ1 S htr h y, twoOfNMgsValB_le hρ hρ1 S htr h y]
      _ = 12 * (pairs.card : ℝ) * U := by
          simp [Finset.sum_const, Fintype.card_sum, Fintype.card_fin]; ring
  have hm := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (12 * (pairs.card : ℝ)))
  have hrhs : 1 / (12 * (pairs.card : ℝ)) * (12 * (pairs.card : ℝ) * U) = U := by
    field_simp [hp_pos.ne']
  linarith

/-- **Induced single-index Magic Square win lower bound**: if a 2-out-of-`n` Magic Square strategy
wins with probability at least `(1 + ρ) / 2 - ε_win` (`0 ≤ ε_win`, `2 ≤ n`), then for every
distinct pair `(i, j)` and every companion line `y : MSLine`, the induced Alice-pair vs.
Bob-single strategy has `msTraceError ≤ ε_tr` and wins the single-index Magic Square game with
probability at least `(1 + ρ) / 2 - (12 n² ε_win + 3 n² ε_tr² / ρ)`. -/
theorem lem_two_of_n_mgs_induced_win {n n' : ℕ} (hn : 2 ≤ n) {ρ ε_win ε_tr : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hε_win : 0 ≤ ε_win)
    (S : TwoOfNMagicSquareStrategy n n') (htr : S.HasTraceBound ε_tr)
    (hwin : (1 + ρ) / 2 - ε_win ≤ S.winProb (bipartiteTensorPower n' (depolarizedTwoEpr ρ)))
    (i j : Fin n) (hij : i ≠ j) (y : MSLine) :
    msTraceError (msAliceInduced S i j hij y) (S.bobSingle i) ≤ ε_tr ∧
    (1 + ρ) / 2 - (12 * (n : ℝ) ^ 2 * ε_win + 3 * (n : ℝ) ^ 2 * ε_tr ^ 2 / ρ) ≤
      msWinProb (bipartiteTensorPower n' (depolarizedTwoEpr ρ))
        (msAliceInduced S i j hij y) (S.bobSingle i) := by
  refine ⟨msTraceError_aliceInduced_le htr i j hij y, ?_⟩
  set φ := bipartiteTensorPower n' (depolarizedTwoEpr ρ)
  set pairs := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2
  have hp_mem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  have hp_card : pairs.card = n * (n - 1) := pairs_card_eq
  have hp_pos : (0 : ℝ) < (pairs.card : ℝ) := by
    rw [hp_card]; exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hp_le : (pairs.card : ℝ) ≤ (n : ℝ) ^ 2 := by
    rw [hp_card]
    have hnat : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have hcast : ((n * (n - 1) : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := Nat.cast_le.mpr hnat
    simpa [sq] using hcast
  set U : ℝ := (1 + ρ) / 2 + ε_tr ^ 2 / (4 * ρ)
  rw [twoOfNMgs_winProb_eq_sum hn] at hwin
  have hall : (12 * (pairs.card : ℝ)) * ((1 + ρ) / 2 - ε_win) ≤
      ∑ p ∈ pairs, ∑ y' : MSLine, (twoOfNMgsValA ρ S p y' + twoOfNMgsValB ρ S p y') := by
    have hm := mul_le_mul_of_nonneg_left hwin (by positivity : 0 ≤ 12 * (pairs.card : ℝ))
    have hc : (12 * (pairs.card : ℝ)) * ((1 / (12 * (pairs.card : ℝ))) *
        ∑ p ∈ pairs, ∑ y' : MSLine, (twoOfNMgsValA ρ S p y' + twoOfNMgsValB ρ S p y')) =
        ∑ p ∈ pairs, ∑ y' : MSLine, (twoOfNMgsValA ρ S p y' + twoOfNMgsValB ρ S p y') := by
      field_simp [hp_pos.ne']
    linarith
  have hsumB : ∑ p ∈ pairs, ∑ y' : MSLine, twoOfNMgsValB ρ S p y' ≤ 6 * (pairs.card : ℝ) * U := by
    calc ∑ p ∈ pairs, ∑ y' : MSLine, twoOfNMgsValB ρ S p y'
        ≤ ∑ _p ∈ pairs, ∑ _y' : MSLine, U :=
          Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun y' _ =>
            twoOfNMgsValB_le hρ hρ1 S htr (Finset.mem_filter.mp hp).2 y'
      _ = 6 * (pairs.card : ℝ) * U := by
          simp [Finset.sum_const, Fintype.card_sum, Fintype.card_fin]; ring
  have hsumA_rest : ∑ p ∈ pairs, ∑ y' : MSLine, twoOfNMgsValA ρ S p y' ≤
      twoOfNMgsValA ρ S (i, j) y + (6 * (pairs.card : ℝ) - 1) * U := by
    rw [← Finset.add_sum_erase _ _ hp_mem]
    have hother_p : ∑ p ∈ pairs.erase (i, j), ∑ y' : MSLine, twoOfNMgsValA ρ S p y' ≤
        6 * ((pairs.card : ℝ) - 1) * U := by
      have hc : ((pairs.erase (i, j)).card : ℝ) = (pairs.card : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hp_mem, Nat.cast_sub (Finset.one_le_card.mpr ⟨_, hp_mem⟩),
          Nat.cast_one]
      calc ∑ p ∈ pairs.erase (i, j), ∑ y' : MSLine, twoOfNMgsValA ρ S p y'
          ≤ ∑ _p ∈ pairs.erase (i, j), ∑ _y' : MSLine, U :=
            Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun y' _ =>
              twoOfNMgsValA_le hρ hρ1 S htr (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2 y'
        _ = 6 * ((pairs.card : ℝ) - 1) * U := by
            simp [Finset.sum_const, Fintype.card_sum, Fintype.card_fin, hc]; ring
    have hsame_p : ∑ y' : MSLine, twoOfNMgsValA ρ S (i, j) y' ≤
        twoOfNMgsValA ρ S (i, j) y + 5 * U := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
      have hrest_y : ∑ y' ∈ Finset.univ.erase y, twoOfNMgsValA ρ S (i, j) y' ≤ 5 * U := by
        have hc : (Finset.univ.erase y).card = 5 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_sum,
            Fintype.card_fin]
        calc ∑ y' ∈ Finset.univ.erase y, twoOfNMgsValA ρ S (i, j) y'
            ≤ ∑ _y' ∈ Finset.univ.erase y, U :=
              Finset.sum_le_sum fun y' _ => twoOfNMgsValA_le hρ hρ1 S htr hij y'
          _ = 5 * U := by simp [Finset.sum_const, hc]
      linarith
    linarith
  have hsplit_AB : ∑ p ∈ pairs, ∑ y' : MSLine, (twoOfNMgsValA ρ S p y' + twoOfNMgsValB ρ S p y') =
      (∑ p ∈ pairs, ∑ y' : MSLine, twoOfNMgsValA ρ S p y') +
      ∑ p ∈ pairs, ∑ y' : MSLine, twoOfNMgsValB ρ S p y' := by
    simp_rw [Finset.sum_add_distrib]
  have hvalA_ge : (1 + ρ) / 2 - 12 * (pairs.card : ℝ) * ε_win -
      (12 * (pairs.card : ℝ) - 1) * (ε_tr ^ 2 / (4 * ρ)) ≤ twoOfNMgsValA ρ S (i, j) y := by
    have hsub : 12 * (pairs.card : ℝ) * ((1 + ρ) / 2 - ε_win) -
        (12 * (pairs.card : ℝ) - 1) * U =
        (1 + ρ) / 2 - 12 * (pairs.card : ℝ) * ε_win -
        (12 * (pairs.card : ℝ) - 1) * (ε_tr ^ 2 / (4 * ρ)) := by
      simp only [U]; ring
    linarith
  have hle_win : twoOfNMgsValA ρ S (i, j) y ≤
      msWinProb φ (msAliceInduced S i j hij y) (S.bobSingle i) := by
    simp only [twoOfNMgsValA]
    split_ifs
    exact alicePair_branch_le_msWinProb hρ.le hρ1.le S i j hij y
  have h1 : 12 * (pairs.card : ℝ) * ε_win ≤ 12 * (n : ℝ) ^ 2 * ε_win := by
    nlinarith
  have h2 : (12 * (pairs.card : ℝ) - 1) * (ε_tr ^ 2 / (4 * ρ)) ≤
      3 * (n : ℝ) ^ 2 * ε_tr ^ 2 / ρ := by
    have htr_nn : 0 ≤ ε_tr ^ 2 / (4 * ρ) := by positivity
    have h12 : (12 * (pairs.card : ℝ) - 1) * (ε_tr ^ 2 / (4 * ρ)) ≤
        (12 * (n : ℝ) ^ 2) * (ε_tr ^ 2 / (4 * ρ)) :=
      mul_le_mul_of_nonneg_right (by linarith) htr_nn
    have heq : (12 * (n : ℝ) ^ 2) * (ε_tr ^ 2 / (4 * ρ)) = 3 * (n : ℝ) ^ 2 * ε_tr ^ 2 / ρ := by
      ring
    linarith
  linarith

end TwoOfNMagicSquareValue

/-! ### Cross-commutation, two-qubit irreducibility, and parallel rigidity -/

section TwoOfNMagicSquareRigidity

/-- **Cross-commutation of distinct indices** (`eq:2n-ms-cross-comm`, Lemma IV.12):
if a 2-out-of-`n` Magic Square strategy (`2 ≤ n`) wins on `(Δ_ρ^{(16)}(Φ^{⊗ 2}))^{⊗ n'}` with
probability at least `(1 + ρ) / 2 - ε_win` (`0 ≤ ε_win`) and trace bound `ε_tr`, setting
`ε = ε_win / ρ + ε_tr² / ρ²`, then for all distinct `i ≠ j : Fin n` and all cells `z₁, z₂`:
`‖[Q_{i, z₁}, Q_{j, z₂}]‖_2 ≤ 5088 n √ε`. -/
theorem lem_two_of_n_mgs_cross_comm {n n' : ℕ} (hn : 2 ≤ n) {ρ ε_win ε_tr : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hε_win : 0 ≤ ε_win)
    (S : TwoOfNMagicSquareStrategy n n') (htr : S.HasTraceBound ε_tr)
    (hwin : (1 + ρ) / 2 - ε_win ≤ S.winProb (bipartiteTensorPower n' (depolarizedTwoEpr ρ)))
    {i j : Fin n} (hij : i ≠ j) (z₁ z₂ : MSCell) :
    let ε : ℝ := ε_win / ρ + ε_tr ^ 2 / ρ ^ 2
    normFrob (matComm (S.bobSingle i z₁).observable (S.bobSingle j z₂).observable) ≤
      5088 * (n : ℝ) * Real.sqrt ε := by
  intro ε
  have hε_nn : 0 ≤ ε := by positivity
  set ε_win' : ℝ := 12 * (n : ℝ) ^ 2 * ε_win + 3 * (n : ℝ) ^ 2 * ε_tr ^ 2 / ρ
  have hε_win'_nn : 0 ≤ ε_win' := by positivity
  set ε' : ℝ := ε_win' / ρ + ε_tr ^ 2 / ρ ^ 2
  have hsqrt4 : Real.sqrt ε' ≤ 4 * (n : ℝ) * Real.sqrt ε := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hε'_le : ε' ≤ 16 * (n : ℝ) ^ 2 * ε := by
      have h1 : ε' =
        12 * (n : ℝ) ^ 2 * (ε_win / ρ) + (3 * (n : ℝ) ^ 2 + 1) * (ε_tr ^ 2 / ρ ^ 2) := by
        simp only [ε', ε_win']; field_simp [hρ.ne']; ring
      have h2 : 16 * (n : ℝ) ^ 2 * ε =
          16 * (n : ℝ) ^ 2 * (ε_win / ρ) + 16 * (n : ℝ) ^ 2 * (ε_tr ^ 2 / ρ ^ 2) := by
        simp only [ε]; ring
      have ha : 0 ≤ ε_win / ρ := by positivity
      have hb : 0 ≤ ε_tr ^ 2 / ρ ^ 2 := by positivity
      have h12 : 12 * (n : ℝ) ^ 2 ≤ 16 * (n : ℝ) ^ 2 := by nlinarith
      have h16 : 3 * (n : ℝ) ^ 2 + 1 ≤ 16 * (n : ℝ) ^ 2 := by nlinarith
      have t1 := mul_le_mul_of_nonneg_right h12 ha
      have t2 := mul_le_mul_of_nonneg_right h16 hb
      linarith
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity), Real.sq_sqrt (by positivity),
      mul_pow, mul_pow, Real.sq_sqrt hε_nn]
    linarith
  set x : MSLine := Sum.inl z₁.1
  set y : MSLine := Sum.inl z₂.1
  set pos₁ : Fin 3 := z₁.2
  set pos₂ : Fin 3 := z₂.2
  obtain ⟨htr_i, hwin_i⟩ := lem_two_of_n_mgs_induced_win hn hρ hρ1 hε_win S htr hwin i j hij y
  obtain ⟨htr_j, hwin_j⟩ :=
    lem_two_of_n_mgs_induced_win hn hρ hρ1 hε_win S htr hwin j i hij.symm x
  have hcons_i := hwin_i.trans (thm_mgs_winning_rate_upper_bound hρ hρ1
    (msAliceInduced S i j hij y) (S.bobSingle i) htr_i).2.2.2
  have hcons_j := hwin_j.trans (thm_mgs_winning_rate_upper_bound hρ hρ1
    (msAliceInduced S j i hij.symm x) (S.bobSingle j) htr_j).2.2.2
  obtain ⟨_, hline_i, _⟩ := lem_mgs_consist_row_col hρ hρ1 hε_win'_nn
    (msAliceInduced S i j hij y) (S.bobSingle i) htr_i hcons_i
  obtain ⟨_, hline_j, _⟩ := lem_mgs_consist_row_col hρ hρ1 hε_win'_nn
    (msAliceInduced S j i hij.symm x) (S.bobSingle j) htr_j hcons_j
  set M := S.alicePair i j hij x y
  set R₁ := msPairFirstObs M pos₁
  set R₂ := msPairSecondObs M pos₂
  have hR₁_eq : R₁ = msLineObs (msAliceInduced S i j hij y) x pos₁ := by
    rw [msAliceInduced_eq, msLineObs_msPairFirstPOVM]
  have hR₂_eq : R₂ = msLineObs (msAliceInduced S j i hij.symm x) y pos₂ :=
    msPairSecondObs_alicePair S i j hij x y pos₂
  have hR₁_obs : IsObservable R₁ := by
    rw [hR₁_eq]; exact isObservable_msLineObs (msAliceInduced S i j hij y) x pos₁
  have hR₂_obs : IsObservable R₂ := by
    rw [hR₂_eq]; exact isObservable_msLineObs (msAliceInduced S j i hij.symm x) y pos₂
  have hR₁_Q₁ : normFrob (R₁ - (S.bobSingle i z₁).observableᵀ) ≤ 72 * (n : ℝ) * Real.sqrt ε := by
    rw [hR₁_eq]
    have h := (hline_i x pos₁).1
    have hcell : msLineCell x pos₁ = z₁ := by simp [x, pos₁]
    rw [hcell] at h
    exact h.trans (by linarith)
  have hR₂_Q₂ : normFrob (R₂ - (S.bobSingle j z₂).observableᵀ) ≤ 72 * (n : ℝ) * Real.sqrt ε := by
    rw [hR₂_eq]
    have h := (hline_j y pos₂).1
    have hcell : msLineCell y pos₂ = z₂ := by simp [y, pos₂]
    rw [hcell] at h
    exact h.trans (by linarith)
  have hR₁_sq : normFrob (R₁ * R₁ - 1) ≤ 48 * (n : ℝ) * Real.sqrt ε := by
    rw [hR₁_eq]; exact (hline_i x pos₁).2.1.trans (by linarith)
  have hR₂_sq : normFrob (R₂ * R₂ - 1) ≤ 48 * (n : ℝ) * Real.sqrt ε := by
    rw [hR₂_eq]; exact (hline_j y pos₂).2.1.trans (by linarith)
  -- Four-outcome partition of `M` by `(a pos₁, b pos₂)`.
  set A := ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool,
    if a pos₁ = false ∧ b pos₂ = false then M.effect (a, b) else 0
  set B := ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool,
    if a pos₁ = false ∧ b pos₂ = true then M.effect (a, b) else 0
  set C := ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool,
    if a pos₁ = true ∧ b pos₂ = false then M.effect (a, b) else 0
  set D := ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool,
    if a pos₁ = true ∧ b pos₂ = true then M.effect (a, b) else 0
  have hA0 : A.PosSemidef := posSemidef_sum _ fun a _ => posSemidef_sum _ fun b _ => by
    split_ifs
    · exact M.posSemidef (a, b)
    · exact PosSemidef.zero
  have hB0 : B.PosSemidef := posSemidef_sum _ fun a _ => posSemidef_sum _ fun b _ => by
    split_ifs
    · exact M.posSemidef (a, b)
    · exact PosSemidef.zero
  have hC0 : C.PosSemidef := posSemidef_sum _ fun a _ => posSemidef_sum _ fun b _ => by
    split_ifs
    · exact M.posSemidef (a, b)
    · exact PosSemidef.zero
  have hD0 : D.PosSemidef := posSemidef_sum _ fun a _ => posSemidef_sum _ fun b _ => by
    split_ifs
    · exact M.posSemidef (a, b)
    · exact PosSemidef.zero
  have hsum : A + B + C + D = 1 := by
    simp only [A, B, C, D, ← Finset.sum_add_distrib]
    calc ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, _
        = ∑ a : Fin 3 → Bool, ∑ b : Fin 3 → Bool, M.effect (a, b) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
            cases a pos₁ <;> cases b pos₂ <;> simp
      _ = ∑ p : (Fin 3 → Bool) × (Fin 3 → Bool), M.effect p := (Fintype.sum_prod_type _).symm
      _ = 1 := M.sum_effect
  have hR₁_part : (A + B) - (C + D) = R₁ := by
    rw [show R₁ = msPairFirstObs M pos₁ from rfl, msPairFirstObs_eq]
    simp only [A, B, C, D, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    cases a pos₁ <;> cases b pos₂ <;> simp
  have hR₂_part : (A + C) - (B + D) = R₂ := by
    rw [show R₂ = msPairSecondObs M pos₂ from rfl, msPairSecondObs_eq]
    simp only [A, B, C, D, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    cases a pos₁ <;> cases b pos₂ <;> simp
  obtain ⟨T₁, T₁', hT₁, _, hT₁_sum, _, _, hT₁_cl⟩ := fact_sqrt_approx_project hR₁_obs.isHermitian
  obtain ⟨T₂, T₂', hT₂, _, hT₂_sum, _, _, hT₂_cl⟩ := fact_sqrt_approx_project hR₂_obs.isHermitian
  have hABT : normFrob (A + B - T₁) ≤ 24 * (n : ℝ) * Real.sqrt ε := by
    have heq : A + B - T₁ = ((2 : ℂ)⁻¹) • (R₁ - (T₁ - T₁')) := by
      rw [← hR₁_part]
      have hCD : C + D = 1 - (A + B) := by rw [← hsum]; abel
      have hP' : T₁' = 1 - T₁ := by rw [← hT₁_sum]; abel
      rw [hCD, hP']; ext p q; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]; ring
    rw [heq, normFrob_smul, show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num]
    have h1 := hT₁_cl.trans hR₁_sq
    linarith
  have hACT : normFrob (A + C - T₂) ≤ 24 * (n : ℝ) * Real.sqrt ε := by
    have heq : A + C - T₂ = ((2 : ℂ)⁻¹) • (R₂ - (T₂ - T₂')) := by
      rw [← hR₂_part]
      have hBD : B + D = 1 - (A + C) := by rw [← hsum]; abel
      have hQ' : T₂' = 1 - T₂ := by rw [← hT₂_sum]; abel
      rw [hBD, hQ']; ext p q; simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul]; ring
    rw [heq, normFrob_smul, show ‖(2 : ℂ)⁻¹‖ = (2 : ℝ)⁻¹ by norm_num]
    have h1 := hT₂_cl.trans hR₂_sq
    linarith
  have hR_comm : normFrob (matComm R₁ R₂) ≤ 4800 * (n : ℝ) * Real.sqrt ε := by
    rw [← hR₁_part, ← hR₂_part]
    exact (four_povm_marginals_comm_bound (by positivity) hA0 hB0 hC0 hD0 hsum hT₁ hT₂ hABT
      hACT).trans (by ring_nf; rfl)
  set Q₁ := (S.bobSingle i z₁).observable
  set Q₂ := (S.bobSingle j z₂).observable
  have hQ₁_obs : IsObservable Q₁ := POVM.isObservable_observable (S.bobSingle i z₁)
  have hQ₂_obs : IsObservable Q₂ := POVM.isObservable_observable (S.bobSingle j z₂)
  have hm1 : normFrob (R₁ * R₂ - Q₁ᵀ * Q₂ᵀ) ≤ 144 * (n : ℝ) * Real.sqrt ε :=
    (fact_approx_multiply hR₁_obs hQ₂_obs.transpose).trans (by linarith [hR₁_Q₁, hR₂_Q₂])
  have hm2 : normFrob (R₂ * R₁ - Q₂ᵀ * Q₁ᵀ) ≤ 144 * (n : ℝ) * Real.sqrt ε :=
    (fact_approx_multiply hR₂_obs hQ₁_obs.transpose).trans (by linarith [hR₁_Q₁, hR₂_Q₂])
  have hQtr_comm : normFrob (matComm Q₁ᵀ Q₂ᵀ) ≤ 5088 * (n : ℝ) * Real.sqrt ε := by
    have hsplit : matComm Q₁ᵀ Q₂ᵀ =
        matComm R₁ R₂ - (R₁ * R₂ - Q₁ᵀ * Q₂ᵀ) + (R₂ * R₁ - Q₂ᵀ * Q₁ᵀ) := by
      rw [matComm_eq, matComm_eq]; abel
    rw [hsplit]
    calc normFrob (matComm R₁ R₂ - (R₁ * R₂ - Q₁ᵀ * Q₂ᵀ) + (R₂ * R₁ - Q₂ᵀ * Q₁ᵀ))
        ≤ normFrob (matComm R₁ R₂ - (R₁ * R₂ - Q₁ᵀ * Q₂ᵀ)) +
          normFrob (R₂ * R₁ - Q₂ᵀ * Q₁ᵀ) := normFrob_add_le _ _
      _ ≤ normFrob (matComm R₁ R₂) + normFrob (-(R₁ * R₂ - Q₁ᵀ * Q₂ᵀ)) +
          normFrob (R₂ * R₁ - Q₂ᵀ * Q₁ᵀ) := by
            rw [sub_eq_add_neg]; exact add_le_add (normFrob_add_le _ _) le_rfl
      _ = normFrob (matComm R₁ R₂) + normFrob (R₁ * R₂ - Q₁ᵀ * Q₂ᵀ) +
          normFrob (R₂ * R₁ - Q₂ᵀ * Q₁ᵀ) := by rw [normFrob_neg]
      _ ≤ 5088 * (n : ℝ) * Real.sqrt ε := by linarith
  have htr_eq : (matComm Q₁ Q₂)ᵀ = -(matComm Q₁ᵀ Q₂ᵀ) := by
    rw [matComm_eq, matComm_eq, transpose_sub, transpose_mul, transpose_mul]; abel
  rw [← normFrob_transpose, htr_eq, normFrob_neg]
  exact hQtr_comm

/-- **Two-qubit irreducibility obstruction**: any `4 × 4` traceless matrix `M` that commutes within
`δ ≥ 0` with the four canonical two-qubit Pauli generators `{X⊗I, Z⊗I, I⊗X, I⊗Z}` satisfies
`‖M‖_2 ≤ δ`. -/
theorem lem_comm_all_canonical_zero {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} {δ : ℝ}
    (hδ : 0 ≤ δ) (htr : M.trace = 0)
    (hXI : normFrob (matComm M (pauliX₂ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) ≤ δ)
    (hZI : normFrob (matComm M (pauliZ₂ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) ≤ δ)
    (hIX : normFrob (matComm M ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliX₂)) ≤ δ)
    (hIZ : normFrob (matComm M ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ₂)) ≤ δ) :
    normFrob M ≤ δ := by
  have hcomm_conj (G : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (hG : IsBinaryObservable G) :
      normFrob (matComm M G) = normFrob (M - G * M * G) := by
    have h1 : matComm M G * G = M - G * M * G := by
      rw [matComm_eq, sub_mul, Matrix.mul_assoc, hG.mul_self, Matrix.mul_one]
    have h2 : normFrob (matComm M G * G) = normFrob (matComm M G) := by
      rw [← sq_eq_sq₀ (normFrob_nonneg _) (normFrob_nonneg _), normFrob_sq, normFrob_sq,
        hsInner_eq, hsInner_eq, conjTranspose_mul, hG.isHermitian.eq, Matrix.mul_assoc G,
        normTrace_mul_comm G, ← Matrix.mul_assoc, Matrix.mul_assoc ((matComm M G)ᴴ * matComm M G),
        hG.mul_self, Matrix.mul_one]
    rw [← h2, h1]
  let XI : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliX₂ ⊗ₖ 1
  let ZI : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := pauliZ₂ ⊗ₖ 1
  let IX : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1 ⊗ₖ pauliX₂
  let IZ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := 1 ⊗ₖ pauliZ₂
  have hXI' : normFrob (M - XI * M * XI) ≤ δ := by
    rw [← hcomm_conj XI (by
      simpa only [XI, msCanonicalTable_00] using (msCanonicalTable_isTracelessBinary 0 0).isBinary)]
    exact hXI
  have hZI' : normFrob (M - ZI * M * ZI) ≤ δ := by
    rw [← hcomm_conj ZI (by
      simpa only [ZI, msCanonicalTable_11] using (msCanonicalTable_isTracelessBinary 1 1).isBinary)]
    exact hZI
  have hIX' : normFrob (M - IX * M * IX) ≤ δ := by
    rw [← hcomm_conj IX (by
      simpa only [IX, msCanonicalTable_01] using (msCanonicalTable_isTracelessBinary 0 1).isBinary)]
    exact hIX
  have hIZ' : normFrob (M - IZ * M * IZ) ≤ δ := by
    rw [← hcomm_conj IZ (by
      simpa only [IZ, msCanonicalTable_10] using (msCanonicalTable_isTracelessBinary 1 0).isBinary)]
    exact hIZ
  have hsqXI : normFrob (M - XI * M * XI) ^ 2 ≤ δ ^ 2 :=
    (sq_le_sq₀ (normFrob_nonneg _) hδ).mpr hXI'
  have hsqZI : normFrob (M - ZI * M * ZI) ^ 2 ≤ δ ^ 2 :=
    (sq_le_sq₀ (normFrob_nonneg _) hδ).mpr hZI'
  have hsqIX : normFrob (M - IX * M * IX) ^ 2 ≤ δ ^ 2 :=
    (sq_le_sq₀ (normFrob_nonneg _) hδ).mpr hIX'
  have hsqIZ : normFrob (M - IZ * M * IZ) ^ 2 ≤ δ ^ 2 :=
    (sq_le_sq₀ (normFrob_nonneg _) hδ).mpr hIZ'
  -- Entrywise expansion of the four commutator squares.
  have hZ_ent (a b : Fin 2) :
      pauliZ₂ a b = if a = b then (if a = 0 then 1 else -1) else 0 := by
    fin_cases a <;> fin_cases b <;> (rw [pauliZ₂_eq, TauCeti.pauli_apply]; norm_num)
  have hX_ent (a b : Fin 2) : pauliX₂ a b = if a = b then 0 else 1 := by
    fin_cases a <;> fin_cases b <;> (rw [pauliX₂_eq, TauCeti.pauli_apply]; norm_num)
  have hZI_val (p q : Fin 2 × Fin 2) :
      (M - ZI * M * ZI) p q = if p.1 = q.1 then 0 else (2 : ℂ) * M p q := by
    rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [ZI, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, kroneckerMap_apply,
        hZ_ent, two_mul]
  have hIZ_val (p q : Fin 2 × Fin 2) :
      (M - IZ * M * IZ) p q = if p.2 = q.2 then 0 else (2 : ℂ) * M p q := by
    rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      simp [IZ, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, kroneckerMap_apply,
        hZ_ent, two_mul]
  have hXI_diag (a b : Fin 2) :
      (M - XI * M * XI) (a, b) (a, b) = M (a, b) (a, b) - M (a + 1, b) (a + 1, b) := by
    fin_cases a <;> fin_cases b <;>
      simp [XI, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, kroneckerMap_apply,
        hX_ent]
  have hIX_diag (a b : Fin 2) :
      (M - IX * M * IX) (a, b) (a, b) = M (a, b) (a, b) - M (a, b + 1) (a, b + 1) := by
    fin_cases a <;> fin_cases b <;>
      simp [IX, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, kroneckerMap_apply,
        hX_ent]
  -- Off-diagonal bound from `Z ⊗ I` and `I ⊗ Z`.
  have hoff : ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2, (if p = q then (0 : ℝ) else ‖M p q‖ ^ 2) ≤
      normFrob (M - ZI * M * ZI) ^ 2 + normFrob (M - IZ * M * IZ) ^ 2 := by
    rw [normFrob_sq_eq_sum_norm_sq, normFrob_sq_eq_sum_norm_sq]
    simp_rw [hZI_val, hIZ_val, Fintype.card_prod, Fintype.card_fin]
    have h4 : ((2 * 2 : ℕ) : ℝ)⁻¹ = (4 : ℝ)⁻¹ := by norm_num
    rw [h4, ← mul_add, ← Finset.sum_add_distrib]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    by_cases hpq : p = q
    · subst hpq; simp
    · simp only [hpq, ite_false]
      have hne : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
        by_contra h; push Not at h; exact hpq (Prod.ext h.1 h.2)
      rcases hne with h1 | h2
      · by_cases h2 : p.2 = q.2
        · simp [h1, h2, mul_pow]; linarith
        · simp [h1, h2, mul_pow]; nlinarith [sq_nonneg ‖M p q‖]
      · by_cases h1 : p.1 = q.1
        · simp [h1, h2, mul_pow]; linarith
        · simp [h1, h2, mul_pow]; nlinarith [sq_nonneg ‖M p q‖]
  -- Diagonal bound from `X ⊗ I`, `I ⊗ X`, and `Tr(M) = 0`.
  set d00 := M (0, 0) (0, 0)
  set d01 := M (0, 1) (0, 1)
  set d10 := M (1, 0) (1, 0)
  set d11 := M (1, 1) (1, 1)
  have htr_d : d00 + d01 + d10 + d11 = 0 := by
    have h := htr
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two] at h
    linear_combination h
  have hdiag_le : ∑ p : Fin 2 × Fin 2, ‖M p p‖ ^ 2 ≤
      normFrob (M - XI * M * XI) ^ 2 + normFrob (M - IX * M * IX) ^ 2 := by
    have hX_low (G : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
        (4 : ℝ)⁻¹ * ∑ p : Fin 2 × Fin 2, ‖(M - G * M * G) p p‖ ^ 2 ≤
        normFrob (M - G * M * G) ^ 2 := by
      rw [normFrob_sq_eq_sum_norm_sq, Fintype.card_prod, Fintype.card_fin]
      have h4 : ((2 * 2 : ℕ) : ℝ)⁻¹ = (4 : ℝ)⁻¹ := by norm_num
      rw [h4]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (by norm_num)
      exact Finset.single_le_sum (f := fun q => ‖(M - G * M * G) p q‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
    have h1 := hX_low XI
    have h2 := hX_low IX
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hXI_diag] at h1
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, hIX_diag] at h2
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
    have hre_id : (d00.re + d01.re + d10.re + d11.re) = 0 := by
      have := congrArg Complex.re htr_d; simpa using this
    have him_id : (d00.im + d01.im + d10.im + d11.im) = 0 := by
      have := congrArg Complex.im htr_d; simpa using this
    have hns (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have halg_real (a b c d : ℝ) (h0 : a + b + c + d = 0) :
        4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) ≤
        ((a - c) ^ 2 + (b - d) ^ 2 + (c - a) ^ 2 + (d - b) ^ 2) +
        ((a - b) ^ 2 + (b - a) ^ 2 + (c - d) ^ 2 + (d - c) ^ 2) := by
      have hid : ((a - c) ^ 2 + (b - d) ^ 2 + (c - a) ^ 2 + (d - b) ^ 2) +
          ((a - b) ^ 2 + (b - a) ^ 2 + (c - d) ^ 2 + (d - c) ^ 2) -
          4 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) =
          4 * (a + d) ^ 2 - 4 * (a + d) * (a + b + c + d) := by ring
      rw [h0] at hid
      nlinarith [sq_nonneg (a + d)]
    have hre_ineq := halg_real d00.re d01.re d10.re d11.re hre_id
    have him_ineq := halg_real d00.im d01.im d10.im d11.im him_id
    change ‖d00‖ ^ 2 + ‖d01‖ ^ 2 + (‖d10‖ ^ 2 + ‖d11‖ ^ 2) ≤ _
    change (4 : ℝ)⁻¹ * (‖d00 - d10‖ ^ 2 + ‖d01 - d11‖ ^ 2 +
      (‖d10 - d00‖ ^ 2 + ‖d11 - d01‖ ^ 2)) ≤ _ at h1
    change (4 : ℝ)⁻¹ * (‖d00 - d01‖ ^ 2 + ‖d01 - d00‖ ^ 2 +
      (‖d10 - d11‖ ^ 2 + ‖d11 - d10‖ ^ 2)) ≤ _ at h2
    simp only [hns, Complex.sub_re, Complex.sub_im] at h1 h2 ⊢
    linarith
  have hM_split : 4 * normFrob M ^ 2 =
      (∑ p : Fin 2 × Fin 2, ‖M p p‖ ^ 2) +
      ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2, (if p = q then (0 : ℝ) else ‖M p q‖ ^ 2) := by
    rw [normFrob_sq_eq_sum_norm_sq, Fintype.card_prod, Fintype.card_fin]
    have h4 : (4 : ℝ) * (((2 * 2 : ℕ) : ℝ)⁻¹ *
        ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2, ‖M p q‖ ^ 2) =
        ∑ p : Fin 2 × Fin 2, ∑ q : Fin 2 × Fin 2, ‖M p q‖ ^ 2 := by
      rw [← mul_assoc]; norm_num
    rw [h4, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase (f := fun q => if p = q then (0 : ℝ) else ‖M p q‖ ^ 2) _
        (Finset.mem_univ p)]
    simp only [ite_true, zero_add]
    congr 1
    refine Finset.sum_congr rfl fun q hq => by simp [(Finset.mem_erase.mp hq).1.symm]
  rw [← sq_le_sq₀ (normFrob_nonneg _) hδ]
  linarith

/-- **2-out-of-`n` Magic Square rigidity theorem** (`2-of-n-thm-rigidity`, Theorem IV.11):
if Alice and Bob share `n' ≥ 1` copies of `depolarizedTwoEpr ρ` (`0 < ρ < 1`, `2 ≤ n`) and win the
2-out-of-`n` Magic Square protocol with probability at least `(1 + ρ) / 2 - ε_win` (`0 ≤ ε_win`)
and trace error bound `ε_tr`, setting `γ = (1 - ρ)⁻¹` and `ε = ε_win / ρ + ε_tr² / ρ²`,
whenever `n · √ε · γ ≤ 1 / 70000000`, there exist pairwise distinct registers `s : Fin n → Fin n'`,
`4 × 4` traceless binary observables `Q_loc`, and `4 × 4` unitaries `U : Fin n → U(4)` such that:
1. `Function.Injective s` (so `n ≤ n'` is forced automatically);
2. `‖Q_{i, (r, c)} - Q_loc(i, r, c)^{(s i)}‖_2 ≤ 35368 n √ε γ` for all `i : Fin n`, `r, c : Fin 3`;
3. `‖(U i).map star * Q_loc(i, r, c) * (U i)ᵀ - P⋆_{r, c}‖_2 ≤ 34099056 n √ε γ` and
   `‖((U i).map star)^{(s i)} Q_{i, (r, c)} (((U i).map star)^{(s i)})ᴴ - (P⋆_{r, c})^{(s i)}‖_2 ≤
     34134424 n √ε γ`. -/
theorem thm_two_of_n_mgs_rigidity {n n' : ℕ} [NeZero n'] (hn : 2 ≤ n) {ρ ε_win ε_tr : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) (hε_win : 0 ≤ ε_win)
    (S : TwoOfNMagicSquareStrategy n n') (htr : S.HasTraceBound ε_tr)
    (hwin : (1 + ρ) / 2 - ε_win ≤ S.winProb (bipartiteTensorPower n' (depolarizedTwoEpr ρ)))
    (hsmall : (n : ℝ) * Real.sqrt (ε_win / ρ + ε_tr ^ 2 / ρ ^ 2) * (1 - ρ)⁻¹ ≤ 1 / 70000000) :
    let γ : ℝ := (1 - ρ)⁻¹
    let ε : ℝ := ε_win / ρ + ε_tr ^ 2 / ρ ^ 2
    ∃ (s : Fin n → Fin n')
      (Q_loc : Fin n → Fin 3 → Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (U : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      Function.Injective s ∧
      (∀ i r c, IsTracelessBinary (Q_loc i r c)) ∧
      (∀ i r c, normFrob ((S.bobSingle i (r, c)).observable - embedAt (s i) (Q_loc i r c)) ≤
        35368 * (n : ℝ) * Real.sqrt ε * γ) ∧
      (∀ i, U i ∈ unitaryGroup (Fin 2 × Fin 2) ℂ) ∧
      (∀ i r c, normFrob ((U i).map star * Q_loc i r c * (U i)ᵀ - msCanonicalTable r c) ≤
        34099056 * (n : ℝ) * Real.sqrt ε * γ) ∧
      (∀ i r c, normFrob (embedAt (s i) ((U i).map star) * (S.bobSingle i (r, c)).observable *
        (embedAt (s i) ((U i).map star))ᴴ - embedAt (s i) (msCanonicalTable r c)) ≤
        34134424 * (n : ℝ) * Real.sqrt ε * γ) := by
  intro γ ε
  have h1mρ : 0 < 1 - ρ := by linarith
  have hγ_ge1 : 1 ≤ γ := (one_le_inv₀ h1mρ).mpr (by linarith)
  have hε_nn : 0 ≤ ε := by positivity
  set ε_win' : ℝ := 12 * (n : ℝ) ^ 2 * ε_win + 3 * (n : ℝ) ^ 2 * ε_tr ^ 2 / ρ
  have hε_win'_nn : 0 ≤ ε_win' := by positivity
  set ε' : ℝ := ε_win' / ρ + ε_tr ^ 2 / ρ ^ 2
  have hsqrt4 : Real.sqrt ε' ≤ 4 * (n : ℝ) * Real.sqrt ε := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hε'_le : ε' ≤ 16 * (n : ℝ) ^ 2 * ε := by
      have h1 : ε' =
        12 * (n : ℝ) ^ 2 * (ε_win / ρ) + (3 * (n : ℝ) ^ 2 + 1) * (ε_tr ^ 2 / ρ ^ 2) := by
        simp only [ε', ε_win']; field_simp [hρ.ne']; ring
      have h2 : 16 * (n : ℝ) ^ 2 * ε =
          16 * (n : ℝ) ^ 2 * (ε_win / ρ) + 16 * (n : ℝ) ^ 2 * (ε_tr ^ 2 / ρ ^ 2) := by
        simp only [ε]; ring
      have ha : 0 ≤ ε_win / ρ := by positivity
      have hb : 0 ≤ ε_tr ^ 2 / ρ ^ 2 := by positivity
      have h12 : 12 * (n : ℝ) ^ 2 ≤ 16 * (n : ℝ) ^ 2 := by nlinarith
      have h16 : 3 * (n : ℝ) ^ 2 + 1 ≤ 16 * (n : ℝ) ^ 2 := by nlinarith
      have t1 := mul_le_mul_of_nonneg_right h12 ha
      have t2 := mul_le_mul_of_nonneg_right h16 hb
      linarith
    rw [← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity), Real.sq_sqrt (by positivity),
      mul_pow, mul_pow, Real.sq_sqrt hε_nn]
    linarith
  have hsqrt4γ : Real.sqrt ε' * γ ≤ 4 * (n : ℝ) * Real.sqrt ε * γ := by
    have h := mul_le_mul_of_nonneg_right hsqrt4 (inv_pos.mpr h1mρ).le
    linarith
  have hsmall' : Real.sqrt ε' * (1 - ρ)⁻¹ ≤ 1 / 60000 := by linarith
  -- Step 1: Apply single-copy `thm_mgs_self_test` for every index `i : Fin n`.
  have hloc_each (i : Fin n) :
      ∃ (si : Fin n') (Qi : Fin 3 → Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
        (Ui : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
        (∀ r c, IsTracelessBinary (Qi r c)) ∧
        (∀ r c, normFrob ((S.bobSingle i (r, c)).observable - embedAt si (Qi r c)) ≤
          35368 * (n : ℝ) * Real.sqrt ε * γ) ∧
        Ui ∈ unitaryGroup (Fin 2 × Fin 2) ℂ ∧
        (∀ r c, normFrob (Ui.map star * Qi r c * Uiᵀ - msCanonicalTable r c) ≤
          34099056 * (n : ℝ) * Real.sqrt ε * γ) ∧
        (∀ r c, normFrob (embedAt si (Ui.map star) * (S.bobSingle i (r, c)).observable *
          (embedAt si (Ui.map star))ᴴ - embedAt si (msCanonicalTable r c)) ≤
          34134424 * (n : ℝ) * Real.sqrt ε * γ) := by
    have hex_j : ∃ j : Fin n, i ≠ j := by
      by_cases hi0 : i.val = 0
      · exact ⟨⟨1, by omega⟩, fun h => by have hv : i.val = 1 := congrArg Fin.val h; omega⟩
      · exact ⟨⟨0, by omega⟩, fun h => by have hv : i.val = 0 := congrArg Fin.val h; omega⟩
    obtain ⟨j, hij⟩ := hex_j
    obtain ⟨htr_i, hwin_i⟩ :=
      lem_two_of_n_mgs_induced_win hn hρ hρ1 hε_win S htr hwin i j hij (Sum.inl 0)
    obtain ⟨si, _, Qi, Ui, _, _, _, _, hQ_tb, _, _, hQ_cl, hU_mem, _, hUB, _, _, hGlobB⟩ :=
      thm_mgs_self_test hρ hρ1 hε_win'_nn (msAliceInduced S i j hij (Sum.inl 0))
        (S.bobSingle i) htr_i hwin_i hsmall'
    exact ⟨si, Qi, Ui, hQ_tb, fun r c => (hQ_cl r c).trans (by linarith), hU_mem,
      fun r c => (hUB r c).trans (by linarith), fun r c => (hGlobB r c).trans (by linarith)⟩
  choose s Q_loc U hQ_tb hQ_cl hU_mem hUB hGlobB using hloc_each
  -- Step 2: Prove `Function.Injective s` using cross-commutation + `lem_comm_all_canonical_zero`.
  have hs_inj : Function.Injective s := by
    intro i j hsij
    by_contra hij
    have hUstar_mem : (U i).map star ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
      rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
      have hUHU : (U i)ᴴ * U i = 1 := by
        simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp (hU_mem i)
      have hconj : ((U i).map star)ᴴ = (U i)ᵀ := by
        ext a b; simp [conjTranspose_apply, transpose_apply]
      rw [hconj]
      have hmul : (U i)ᵀ * (U i).map star = ((U i)ᴴ * U i).map star := by
        ext a b
        simp only [Matrix.mul_apply, Matrix.map_apply, transpose_apply, conjTranspose_apply,
          star_sum, star_mul, star_star]
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hmul, hUHU]; ext a b; simp [Matrix.one_apply]
    have hUstar_conj : ((U i).map star)ᴴ = (U i)ᵀ := by
      ext a b; simp [conjTranspose_apply, transpose_apply]
    have hUstar_prod : (U i)ᵀ * (U i).map star = 1 := by
      rw [← hUstar_conj]
      simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff').mp hUstar_mem
    set M := (U i).map star * Q_loc j 0 0 * (U i)ᵀ
    have hM_tb : IsTracelessBinary M := by
      simpa only [M, hUstar_conj] using (hQ_tb j 0 0).conj_unitary hUstar_mem
    have hM_nf : normFrob M = 1 := by
      rw [← sq_eq_sq₀ (normFrob_nonneg _) zero_le_one, normFrob_sq, hsInner_eq,
        hM_tb.isBinary.isHermitian.eq, hM_tb.isBinary.mul_self, normTrace_one, Complex.one_re,
        one_pow]
    have hcomm_gen (r c : Fin 3) :
        normFrob (matComm M (msCanonicalTable r c)) ≤ 68344672 * (n : ℝ) * Real.sqrt ε * γ := by
      have hglob := lem_two_of_n_mgs_cross_comm hn hρ hρ1 hε_win S htr hwin hij (r, c) (0, 0)
      have hEi := isObservable_embedAt_of_isBinary (s i) (hQ_tb i r c).isBinary
      have hEj := isObservable_embedAt_of_isBinary (s i) (hQ_tb j 0 0).isBinary
      have hcl_j : normFrob ((S.bobSingle j (0, 0)).observable - embedAt (s i) (Q_loc j 0 0)) ≤
          35368 * (n : ℝ) * Real.sqrt ε * γ := hsij ▸ hQ_cl j 0 0
      have hm1 : normFrob ((S.bobSingle i (r, c)).observable * (S.bobSingle j (0, 0)).observable -
          embedAt (s i) (Q_loc i r c) * embedAt (s i) (Q_loc j 0 0)) ≤
          2 * (35368 * (n : ℝ) * Real.sqrt ε * γ) :=
        (fact_approx_multiply (POVM.isObservable_observable (S.bobSingle i (r, c))) hEj).trans
          (by linarith [hQ_cl i r c, hcl_j])
      have hm2 : normFrob ((S.bobSingle j (0, 0)).observable * (S.bobSingle i (r, c)).observable -
          embedAt (s i) (Q_loc j 0 0) * embedAt (s i) (Q_loc i r c)) ≤
          2 * (35368 * (n : ℝ) * Real.sqrt ε * γ) :=
        (fact_approx_multiply (POVM.isObservable_observable (S.bobSingle j (0, 0))) hEi).trans
          (by linarith [hQ_cl i r c, hcl_j])
      have hloc_c : normFrob (matComm (Q_loc j 0 0) (Q_loc i r c)) ≤
          146560 * (n : ℝ) * Real.sqrt ε * γ := by
        rw [← normFrob_embedAt (k := s i)]
        have hdiff : normFrob (matComm (S.bobSingle i (r, c)).observable
              (S.bobSingle j (0, 0)).observable -
              embedAt (s i) (matComm (Q_loc i r c) (Q_loc j 0 0))) ≤
            4 * (35368 * (n : ℝ) * Real.sqrt ε * γ) := by
          have heq : matComm (S.bobSingle i (r, c)).observable (S.bobSingle j (0, 0)).observable -
                embedAt (s i) (matComm (Q_loc i r c) (Q_loc j 0 0)) =
              ((S.bobSingle i (r, c)).observable * (S.bobSingle j (0, 0)).observable -
                embedAt (s i) (Q_loc i r c) * embedAt (s i) (Q_loc j 0 0)) -
              ((S.bobSingle j (0, 0)).observable * (S.bobSingle i (r, c)).observable -
                embedAt (s i) (Q_loc j 0 0) * embedAt (s i) (Q_loc i r c)) := by
            rw [matComm_eq, matComm_eq, embedAt_sub, embedAt_mul_same, embedAt_mul_same]; abel
          rw [heq, sub_eq_add_neg]
          exact (normFrob_add_le _ _).trans (by rw [normFrob_neg]; linarith)
        have htri : normFrob (embedAt (s i) (matComm (Q_loc i r c) (Q_loc j 0 0))) ≤
            normFrob (matComm (S.bobSingle i (r, c)).observable (S.bobSingle j (0, 0)).observable) +
            normFrob (matComm (S.bobSingle i (r, c)).observable (S.bobSingle j (0, 0)).observable -
              embedAt (s i) (matComm (Q_loc i r c) (Q_loc j 0 0))) := by
          have heq : embedAt (s i) (matComm (Q_loc i r c) (Q_loc j 0 0)) =
              matComm (S.bobSingle i (r, c)).observable (S.bobSingle j (0, 0)).observable +
              -(matComm (S.bobSingle i (r, c)).observable (S.bobSingle j (0, 0)).observable -
                embedAt (s i) (matComm (Q_loc i r c) (Q_loc j 0 0))) := by abel
          have h := normFrob_add_le
            (matComm (S.bobSingle i (r, c)).observable (S.bobSingle j (0, 0)).observable)
            (-(matComm (S.bobSingle i (r, c)).observable (S.bobSingle j (0, 0)).observable -
              embedAt (s i) (matComm (Q_loc i r c) (Q_loc j 0 0))))
          rw [← heq, normFrob_neg] at h; exact h
        have hswap : normFrob (embedAt (s i) (matComm (Q_loc j 0 0) (Q_loc i r c))) =
            normFrob (embedAt (s i) (matComm (Q_loc i r c) (Q_loc j 0 0))) := by
          have : matComm (Q_loc j 0 0) (Q_loc i r c) =
              (-1 : ℂ) • matComm (Q_loc i r c) (Q_loc j 0 0) := by
            rw [matComm_eq, matComm_eq, neg_one_smul]; abel
          rw [this, embedAt_smul, normFrob_smul]
          simp
        rw [hswap]
        have hn_le_γ : (n : ℝ) * Real.sqrt ε ≤ (n : ℝ) * Real.sqrt ε * γ := by
          have hnn : 0 ≤ (n : ℝ) * Real.sqrt ε := by positivity
          nlinarith
        linarith
      set Gi := (U i).map star * Q_loc i r c * (U i)ᵀ
      have hM_Gi : normFrob (matComm M Gi) ≤ 146560 * (n : ℝ) * Real.sqrt ε * γ := by
        have heq : matComm M Gi =
            (U i).map star * matComm (Q_loc j 0 0) (Q_loc i r c) * ((U i).map star)ᴴ := by
          rw [hUstar_conj, matComm_eq, matComm_eq]
          simp only [M, Gi, mul_sub, sub_mul, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (U i)ᵀ ((U i).map star), hUstar_prod, Matrix.one_mul,
            ← Matrix.mul_assoc (U i)ᵀ ((U i).map star), hUstar_prod, Matrix.one_mul]
        rw [heq, normFrob_conj_unitary hUstar_mem]; exact hloc_c
      have hsplit : matComm M (msCanonicalTable r c) =
          matComm M Gi + M * (msCanonicalTable r c - Gi) + (Gi - msCanonicalTable r c) * M := by
        simp only [matComm_eq, mul_sub, sub_mul]; abel
      rw [hsplit]
      have ht1 : normFrob (M * (msCanonicalTable r c - Gi)) ≤
          34099056 * (n : ℝ) * Real.sqrt ε * γ :=
        (normFrob_mul_le_of_isObservable_left hM_tb.isBinary.isObservable _).trans
          (by rw [normFrob_sub_comm]; exact hUB i r c)
      have ht2 : normFrob ((Gi - msCanonicalTable r c) * M) ≤
          34099056 * (n : ℝ) * Real.sqrt ε * γ :=
        (normFrob_mul_le_of_isObservable_right hM_tb.isBinary.isObservable _).trans (hUB i r c)
      calc normFrob (matComm M Gi + M * (msCanonicalTable r c - Gi) +
              (Gi - msCanonicalTable r c) * M)
          ≤ normFrob (matComm M Gi + M * (msCanonicalTable r c - Gi)) +
            normFrob ((Gi - msCanonicalTable r c) * M) := normFrob_add_le _ _
        _ ≤ normFrob (matComm M Gi) + normFrob (M * (msCanonicalTable r c - Gi)) +
            normFrob ((Gi - msCanonicalTable r c) * M) :=
            add_le_add (normFrob_add_le _ _) le_rfl
        _ ≤ 68344672 * (n : ℝ) * Real.sqrt ε * γ := by linarith
    have hM_le := lem_comm_all_canonical_zero (δ := 68344672 * (n : ℝ) * Real.sqrt ε * γ)
      (by positivity) hM_tb.trace_eq_zero
      (by simpa only [msCanonicalTable_00] using hcomm_gen 0 0)
      (by simpa only [msCanonicalTable_11] using hcomm_gen 1 1)
      (by simpa only [msCanonicalTable_01] using hcomm_gen 0 1)
      (by simpa only [msCanonicalTable_10] using hcomm_gen 1 0)
    linarith
  exact ⟨s, Q_loc, U, hs_inj, hQ_tb, hQ_cl, hU_mem, hUB, hGlobB⟩

end TwoOfNMagicSquareRigidity

end Papers.arxiv_2509_20350
