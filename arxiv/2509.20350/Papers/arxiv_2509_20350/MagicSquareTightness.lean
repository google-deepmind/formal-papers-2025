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

public import Papers.arxiv_2509_20350.MagicSquareLocalization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Magic Square Optimal Strategy Tightness and Source-Note Counterexamples (`arXiv:2509.20350`)

This module constructs the canonical optimal Magic Square strategy on a single register `ℓ` of
`(Δ_ρ^{(16)}(Φ^{⊗ 2}))^{⊗ n}`, proving tightness of Theorem `mgs-upper-bound-winning-rate`
(`thm_mgs_winning_rate_tight`), and provides compiling counterexample witnesses for three verified
source-preprint discrepancies documented in `README.md` (`## Formalization Notes`):

* `counterexample_mgs_consistency_only_not_obs_constraint` (`main.tex:3125–3138`): consistency-only
  optimality does not imply the column-3 product constraint or off-line anti-commutation.
* `counterexample_mgs_local_canonical_conjugation` (`main.tex:3191, 3246`): for Bob's local
  canonical unitary conjugation, `U.map star * Q * Uᵀ = P⋆` holds while `U * Q.map star * Uᵀ ≠ P⋆`.
* `counterexample_depolarizing_missing_dim_factor` (`main.tex:1227–1236`): omitting `1 / m` in the
  depolarizing channel fails trace preservation whenever `m ≥ 2` and `ρ ≠ 1`.
-/

public section

namespace Papers.arxiv_2509_20350

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Canonical Magic Square strategy and tightness -/

section MagicSquareTightness

/-- Local `4 × 4` projector POVM for Bob measuring a single traceless binary observable `B`. -/
noncomputable def binaryPOVM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (hB : IsBinaryObservable B) : POVM Bool ι where
  effect b := ((2 : ℂ)⁻¹) • ((1 : Matrix ι ι ℂ) + (boolSign b : ℂ) • B)
  posSemidef b := by
    have hP : (((2 : ℂ)⁻¹) • ((1 : Matrix ι ι ℂ) + (boolSign b : ℂ) • B))ᴴ *
        (((2 : ℂ)⁻¹) • ((1 : Matrix ι ι ℂ) + (boolSign b : ℂ) • B)) =
        ((2 : ℂ)⁻¹) • ((1 : Matrix ι ι ℂ) + (boolSign b : ℂ) • B) := by
      have hconj : (((2 : ℂ)⁻¹) • ((1 : Matrix ι ι ℂ) + (boolSign b : ℂ) • B))ᴴ =
          ((2 : ℂ)⁻¹) • ((1 : Matrix ι ι ℂ) + (boolSign b : ℂ) • B) := by
        rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
          hB.isHermitian.eq, Complex.star_def, map_inv₀, map_ofNat, Complex.conj_ofReal]
      rw [hconj]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, Matrix.one_mul,
        Matrix.mul_one, hB.mul_self]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      cases b <;> simp <;> ring
    rw [← hP]
    exact posSemidef_conjTranspose_mul_self _
  sum_effect := by
    rw [Fintype.sum_bool]
    simp only [boolSign_true, boolSign_false, Complex.ofReal_neg, Complex.ofReal_one, neg_smul,
      one_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring

theorem binaryPOVM_observable {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (hB : IsBinaryObservable B) :
    (binaryPOVM B hB).observable = B := by
  rw [POVM.observable]
  show (binaryPOVM B hB).effect false - (binaryPOVM B hB).effect true = B
  change ((2 : ℂ)⁻¹) • (1 + (boolSign false : ℂ) • B) -
      ((2 : ℂ)⁻¹) • (1 + (boolSign true : ℂ) • B) = B
  simp only [boolSign_false, boolSign_true, Complex.ofReal_one, Complex.ofReal_neg, one_smul,
    neg_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
  ring

/-- Helper: exact algebraic commutation and triple-product identities along every line of
`msCanonicalTable`. -/
private theorem msCanonicalTable_line_identities (x : MSLine) :
    let A0 := msCanonicalTable (msLineCell x 0).1 (msLineCell x 0).2
    let A1 := msCanonicalTable (msLineCell x 1).1 (msLineCell x 1).2
    let A2 := msCanonicalTable (msLineCell x 2).1 (msLineCell x 2).2
    A0 * A1 = A1 * A0 ∧ A0 * A1 = (boolSign (msParityTarget x) : ℂ) • A2 := by
  have hXZ : pauliX₂ * pauliZ₂ = (-Complex.I) • pauliY₂ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, pauliX₂_eq, pauliY₂_eq, pauliZ₂_eq,
        TauCeti.pauli_apply]
  have hZX : pauliZ₂ * pauliX₂ = Complex.I • pauliY₂ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, pauliX₂_eq, pauliY₂_eq, pauliZ₂_eq,
        TauCeti.pauli_apply]
  rcases x with i | i <;> fin_cases i <;> constructor <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, msLineCell_inl, msLineCell_inr,
      msCanonicalTable_00, msCanonicalTable_01, msCanonicalTable_02, msCanonicalTable_10,
      msCanonicalTable_11, msCanonicalTable_12, msCanonicalTable_20, msCanonicalTable_21,
      msCanonicalTable_22, msParityTarget_inl, msParityTarget_inr_zero, msParityTarget_inr_one,
      msParityTarget_inr_two, boolSign_false, boolSign_true, Complex.ofReal_one,
      Complex.ofReal_neg, one_smul, neg_smul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      hXZ, hZX]
  · ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [kroneckerMap_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  · ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [kroneckerMap_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    linear_combination -(pauliY₂ a₁ b₁ * pauliY₂ a₂ b₂) * Complex.I_sq
  · ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [kroneckerMap_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    ring
  · ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [kroneckerMap_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
    linear_combination (pauliY₂ a₁ b₁ * pauliY₂ a₂ b₂) * Complex.I_sq

private theorem embedAt_zero {ι : Type*} [DecidableEq ι] {n : ℕ} (ℓ : Fin n) :
    embedAt ℓ (0 : Matrix ι ι ℂ) = 0 := by
  ext u v
  rw [embedAt_eq, tensorProd_apply, Matrix.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ ℓ) (by simp)

private theorem embedAt_sum {ι α : Type*} [DecidableEq ι] {n : ℕ} (ℓ : Fin n)
    (s : Finset α) (f : α → Matrix ι ι ℂ) :
    embedAt ℓ (∑ a ∈ s, f a) = ∑ a ∈ s, embedAt ℓ (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [embedAt_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, embedAt_add, ih, Finset.sum_insert ha]

/-- Local `4 × 4` canonical line POVM for Alice on line `x : MSLine`. -/
noncomputable def msCanonicalLocalAlice (x : MSLine) :
    POVM (Fin 3 → Bool) (Fin 2 × Fin 2) where
  effect a :=
    if msTripleXor a = msParityTarget x then
      let A0 := msCanonicalTable (msLineCell x 0).1 (msLineCell x 0).2
      let A1 := msCanonicalTable (msLineCell x 1).1 (msLineCell x 1).2
      ((4 : ℂ)⁻¹) • ((1 + (boolSign (a 0) : ℂ) • A0) * (1 + (boolSign (a 1) : ℂ) • A1))
    else 0
  posSemidef a := by
    split_ifs
    · set A0 := msCanonicalTable (msLineCell x 0).1 (msLineCell x 0).2
      set A1 := msCanonicalTable (msLineCell x 1).1 (msLineCell x 1).2
      have hA0 : IsBinaryObservable A0 := (msCanonicalTable_isTracelessBinary (msLineCell x 0).1
        (msLineCell x 0).2).isBinary
      have hA1 : IsBinaryObservable A1 := (msCanonicalTable_isTracelessBinary (msLineCell x 1).1
        (msLineCell x 1).2).isBinary
      have hcomm : A0 * A1 = A1 * A0 := (msCanonicalTable_line_identities x).1
      set P0 := ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
        (boolSign (a 0) : ℂ) • A0)
      set P1 := ((2 : ℂ)⁻¹) • ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
        (boolSign (a 1) : ℂ) • A1)
      have hP0_h : P0ᴴ = P0 := by
        simp only [P0, conjTranspose_smul, conjTranspose_add, conjTranspose_one, hA0.isHermitian.eq,
          Complex.star_def, map_inv₀, map_ofNat, Complex.conj_ofReal]
      have hP1_h : P1ᴴ = P1 := by
        simp only [P1, conjTranspose_smul, conjTranspose_add, conjTranspose_one, hA1.isHermitian.eq,
          Complex.star_def, map_inv₀, map_ofNat, Complex.conj_ofReal]
      have hP0_sq : P0 * P0 = P0 := by
        simp only [P0, Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add,
          Matrix.one_mul, Matrix.mul_one, hA0.mul_self]
        ext p q; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        cases a 0 <;> simp <;> ring
      have hP1_sq : P1 * P1 = P1 := by
        simp only [P1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add,
          Matrix.one_mul, Matrix.mul_one, hA1.mul_self]
        ext p q; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
        cases a 1 <;> simp <;> ring
      have hPcomm : P0 * P1 = P1 * P0 := by
        simp only [P0, P1, Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add,
          Matrix.one_mul, Matrix.mul_one, hcomm]
        ext p q; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring
      have heq : ((4 : ℂ)⁻¹) • ((1 + (boolSign (a 0) : ℂ) • A0) *
          (1 + (boolSign (a 1) : ℂ) • A1)) = (P0 * P1)ᴴ * (P0 * P1) := by
        rw [conjTranspose_mul, hP0_h, hP1_h, Matrix.mul_assoc, ← Matrix.mul_assoc P0 P0, hP0_sq,
          ← Matrix.mul_assoc P1 P0, ← hPcomm, Matrix.mul_assoc P0 P1 P1, hP1_sq]
        simp only [P0, P1, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1; norm_num
      rw [heq]
      exact posSemidef_conjTranspose_mul_self _
    · exact PosSemidef.zero
  sum_effect := by
    set A0 := msCanonicalTable (msLineCell x 0).1 (msLineCell x 0).2
    set A1 := msCanonicalTable (msLineCell x 1).1 (msLineCell x 1).2
    let mkGood (b0 b1 : Bool) : Fin 3 → Bool := ![b0, b1, (b0 ^^ b1) ^^ msParityTarget x]
    have hsplit : ∀ a : Fin 3 → Bool,
        (if msTripleXor a = msParityTarget x then
          ((4 : ℂ)⁻¹) • ((1 + (boolSign (a 0) : ℂ) • A0) * (1 + (boolSign (a 1) : ℂ) • A1))
        else 0) =
        (if a = mkGood false false then ((4 : ℂ)⁻¹) • ((1 + A0) * (1 + A1)) else 0) +
        (if a = mkGood false true then ((4 : ℂ)⁻¹) • ((1 + A0) * (1 - A1)) else 0) +
        (if a = mkGood true false then ((4 : ℂ)⁻¹) • ((1 - A0) * (1 + A1)) else 0) +
        (if a = mkGood true true then ((4 : ℂ)⁻¹) • ((1 - A0) * (1 - A1)) else 0) := fun a => by
      have ha : a = ![a 0, a 1, a 2] := by ext k; fin_cases k <;> rfl
      rw [ha]
      cases a 0 <;> cases a 1 <;> cases a 2 <;> cases hpt : msParityTarget x <;>
        simp [mkGood, msTripleXor_eq, hpt, sub_eq_add_neg]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [add_mul, mul_add, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring

/-- Off-parity effects of the canonical local Alice POVM vanish. -/
theorem msCanonicalLocalAlice_effect_eq_zero (x : MSLine) {a : Fin 3 → Bool}
    (ha : msTripleXor a ≠ msParityTarget x) :
    (msCanonicalLocalAlice x).effect a = 0 := by
  simp [msCanonicalLocalAlice, ha]

/-- Canonical Alice strategy acting on a single two-EPR register `ℓ : Fin n`. -/
noncomputable def msCanonicalAlice (n : ℕ) (ℓ : Fin n) (x : MSLine) :
    POVM (Fin 3 → Bool) (Fin n → Fin 2 × Fin 2) where
  effect a := embedAt ℓ ((msCanonicalLocalAlice x).effect a)
  posSemidef a := by
    have h := (msCanonicalLocalAlice x).posSemidef a
    have hsqrt : (msCanonicalLocalAlice x).effect a =
        (CFC.sqrt ((msCanonicalLocalAlice x).effect a))ᴴ *
          CFC.sqrt ((msCanonicalLocalAlice x).effect a) := by
      have hs := Matrix.nonneg_iff_posSemidef.mp
        (CFC.sqrt_nonneg ((msCanonicalLocalAlice x).effect a))
      rw [hs.isHermitian.eq, CFC.sqrt_mul_sqrt_self _ h.nonneg]
    rw [hsqrt, ← embedAt_mul_same, ← embedAt_conjTranspose]
    exact posSemidef_conjTranspose_mul_self _
  sum_effect := by
    rw [← embedAt_sum, (msCanonicalLocalAlice x).sum_effect, embedAt_one]

/-- Effects of `msCanonicalAlice` are single-register embeddings of `msCanonicalLocalAlice`. -/
theorem msCanonicalAlice_effect (n : ℕ) (ℓ : Fin n) (x : MSLine) (a : Fin 3 → Bool) :
    (msCanonicalAlice n ℓ x).effect a = embedAt ℓ ((msCanonicalLocalAlice x).effect a) := by
  rfl

/-- Canonical Bob strategy acting on a single two-EPR register `ℓ : Fin n`. -/
noncomputable def msCanonicalBob (n : ℕ) (ℓ : Fin n) (z : MSCell) :
    POVM Bool (Fin n → Fin 2 × Fin 2) :=
  binaryPOVM (embedAt ℓ (msCanonicalTable z.1 z.2))
    ⟨embedAt_isHermitian ℓ (msCanonicalTable_isTracelessBinary z.1 z.2).isBinary.isHermitian, by
      rw [embedAt_mul_same, (msCanonicalTable_isTracelessBinary z.1 z.2).isBinary.mul_self,
        embedAt_one]⟩

theorem msCanonicalAlice_lineObs (n : ℕ) (ℓ : Fin n) (x : MSLine) (pos : Fin 3) :
    msLineObs (msCanonicalAlice n ℓ) x pos =
      embedAt ℓ (msCanonicalTable (msLineCell x pos).1 (msLineCell x pos).2) := by
  rw [msLineObs_eq]
  simp only [msCanonicalAlice, ← embedAt_smul, ← embedAt_sum]
  congr 1
  set A0 := msCanonicalTable (msLineCell x 0).1 (msLineCell x 0).2
  set A1 := msCanonicalTable (msLineCell x 1).1 (msLineCell x 1).2
  set A2 := msCanonicalTable (msLineCell x 2).1 (msLineCell x 2).2
  have hprod := (msCanonicalTable_line_identities x).2
  let mkGood (b0 b1 : Bool) : Fin 3 → Bool := ![b0, b1, (b0 ^^ b1) ^^ msParityTarget x]
  have hsplit : ∀ a : Fin 3 → Bool,
      (boolSign (a pos) : ℂ) • (msCanonicalLocalAlice x).effect a =
      (if a = mkGood false false then
        (boolSign (mkGood false false pos) : ℂ) • (((4 : ℂ)⁻¹) • ((1 + A0) * (1 + A1))) else 0) +
      (if a = mkGood false true then
        (boolSign (mkGood false true pos) : ℂ) • (((4 : ℂ)⁻¹) • ((1 + A0) * (1 - A1))) else 0) +
      (if a = mkGood true false then
        (boolSign (mkGood true false pos) : ℂ) • (((4 : ℂ)⁻¹) • ((1 - A0) * (1 + A1))) else 0) +
      (if a = mkGood true true then
        (boolSign (mkGood true true pos) : ℂ) • (((4 : ℂ)⁻¹) • ((1 - A0) * (1 - A1))) else 0) := by
    intro a
    have ha : a = ![a 0, a 1, a 2] := by ext k; fin_cases k <;> rfl
    rw [ha]
    cases a 0 <;> cases a 1 <;> cases a 2 <;> cases hpt : msParityTarget x <;>
      simp [msCanonicalLocalAlice, mkGood, msTripleXor_eq, hpt, sub_eq_add_neg, A0, A1]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  fin_cases pos <;> dsimp only
  · simp only [Fin.zero_eta, mkGood, Matrix.cons_val_zero, boolSign_false, boolSign_true,
      Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_smul, add_mul, mul_add, sub_mul,
      mul_sub, Matrix.one_mul, Matrix.mul_one]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · simp only [Fin.mk_one, mkGood, Matrix.cons_val_one, Matrix.cons_val_zero, boolSign_false,
      boolSign_true, Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_smul, add_mul, mul_add,
      sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  · have hA2 : (boolSign (msParityTarget x) : ℂ) • (A0 * A1) = A2 := by
      rw [hprod, smul_smul, ← Complex.ofReal_mul, ← sq, boolSign_sq, Complex.ofReal_one, one_smul]
    change _ = A2
    rw [← hA2]
    cases hpt : msParityTarget x <;>
    · simp only [Fin.reduceFinMk, mkGood, hpt, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
        boolSign_false, boolSign_true, Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_smul,
        add_mul, mul_add, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one]
      ext p q
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring

theorem msCanonicalBob_observable (n : ℕ) (ℓ : Fin n) (z : MSCell) :
    (msCanonicalBob n ℓ z).observable = embedAt ℓ (msCanonicalTable z.1 z.2) :=
  binaryPOVM_observable _ _

theorem msCanonical_traceError (n : ℕ) (ℓ : Fin n) :
    msTraceError (msCanonicalAlice n ℓ) (msCanonicalBob n ℓ) = 0 := by
  have hle : msTraceError (msCanonicalAlice n ℓ) (msCanonicalBob n ℓ) ≤ 0 := by
    rw [msTraceError_le_iff]
    intro i j
    have htr0 : (normTrace (embedAt ℓ (msCanonicalTable i j))).re = 0 := by
      rw [normTrace_embedAt, normTrace_eq, (msCanonicalTable_isTracelessBinary i j).trace_eq_zero,
        mul_zero, Complex.zero_re]
    have hrow : msRowObs (msCanonicalAlice n ℓ) i j = embedAt ℓ (msCanonicalTable i j) := by
      simpa only [msLineObs_inl, msLineCell_inl] using msCanonicalAlice_lineObs n ℓ (Sum.inl i) j
    have hcol : msColObs (msCanonicalAlice n ℓ) i j = embedAt ℓ (msCanonicalTable i j) := by
      simpa only [msLineObs_inr, msLineCell_inr] using msCanonicalAlice_lineObs n ℓ (Sum.inr j) i
    rw [hrow, hcol, msCanonicalBob_observable, htr0, abs_zero]
    exact ⟨⟨le_rfl, le_rfl⟩, le_rfl⟩
  have hge : 0 ≤ msTraceError (msCanonicalAlice n ℓ) (msCanonicalBob n ℓ) :=
    le_trans (abs_nonneg _) ((msTraceError_le_iff _ _ _).mp le_rfl 0 0).2
  linarith

/-- Helper: depolarizing a single-register traceless Hermitian matrix multiplies it by `ρ`. -/
theorem twoQubitPauliBasis_noisyObs_embedAt_traceless {n : ℕ} (ρ : ℝ) (ℓ : Fin n)
    {M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (hMh : M.IsHermitian) (hMtr : M.trace = 0) :
    twoQubitPauliBasis.noisyObs (msDepolWeights ρ) (embedAt ℓ M) = (ρ : ℂ) • embedAt ℓ M := by
  have hdeg1 (x : Fin n → Fin (Fintype.card (Fin 2 × Fin 2) ^ 2)) :
      twoQubitPauliBasis.pauliCoeff (embedAt ℓ M) x ≠ 0 →
        (∀ t ≠ ℓ, x t = StandardONB.zeroIdx) ∧ x ℓ ≠ StandardONB.zeroIdx := by
    intro hne
    rw [StandardONB.pauliCoeff_eq, embedAt_eq, StandardONB.tensorElem_eq, tensorProd_mul,
      normTrace_tensorProd] at hne
    constructor
    · intro t ht
      by_contra hxt
      apply hne
      have h0 : ∏ k : Fin n, normTrace (twoQubitPauliBasis.elem (x k) *
          Function.update (fun _ : Fin n => (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
            ℓ M k) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
        rw [Function.update_of_ne ht, Matrix.mul_one]
        have ho := twoQubitPauliBasis.orthonormal (x t) StandardONB.zeroIdx
        simp only [hxt, ite_false, twoQubitPauliBasis.elem_zeroIdx, Matrix.mul_one] at ho
        exact ho
      rw [h0, Complex.zero_re]
    · intro hxℓ
      apply hne
      have h0 : ∏ k : Fin n, normTrace (twoQubitPauliBasis.elem (x k) *
          Function.update (fun _ : Fin n => (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ))
            ℓ M k) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ ℓ) ?_
        rw [Function.update_self, hxℓ, twoQubitPauliBasis.elem_zeroIdx, Matrix.one_mul,
          normTrace_eq, hMtr, mul_zero]
      rw [h0, Complex.zero_re]
  have hL := twoQubitPauliBasis.pauli_expansion
    (twoQubitPauliBasis.noisyObs_isHermitian (msDepolWeights ρ) (embedAt ℓ M))
  have hR := twoQubitPauliBasis.pauli_expansion (embedAt_isHermitian ℓ hMh)
  conv_lhs => rw [hL]
  conv_rhs => rw [hR, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [twoQubitPauliBasis.pauliCoeff_noisyObs, smul_smul]
  by_cases h0 : twoQubitPauliBasis.pauliCoeff (embedAt ℓ M) x = 0
  · simp [h0]
  · obtain ⟨hrest, hxℓ⟩ := hdeg1 x h0
    rw [← prod_eq_prod_pow_coordCount, ← Finset.mul_prod_erase _ _ (Finset.mem_univ ℓ),
      msDepolWeights_ne ρ hxℓ]
    have h1 : ∏ t ∈ Finset.univ.erase ℓ, msDepolWeights ρ (x t) = 1 :=
      Finset.prod_eq_one fun t ht => by
        rw [hrest t (Finset.mem_erase.mp ht).1, msDepolWeights_zero]
    rw [h1, mul_one, Complex.ofReal_mul, mul_comm]

/-- **Tightness of the Magic Square value upper bound**: for any `n ≥ 1`, register `ℓ : Fin n`,
and `ρ ∈ (0, 1)`, the canonical Magic Square strategy on register `ℓ` has zero trace error,
passes the parity test with probability `1`, and achieves both consistency and full winning
probability exactly `(1 + ρ) / 2`. -/
theorem thm_mgs_winning_rate_tight {n : ℕ} (ℓ : Fin n) (ρ : ℝ) :
    let φ := bipartiteTensorPower n (depolarizedTwoEpr ρ)
    msTraceError (msCanonicalAlice n ℓ) (msCanonicalBob n ℓ) = 0 ∧
    msParityPassProb φ (msCanonicalAlice n ℓ) = 1 ∧
    msConsistencyPassProb φ (msCanonicalAlice n ℓ) (msCanonicalBob n ℓ) = (1 + ρ) / 2 ∧
    msWinProb φ (msCanonicalAlice n ℓ) (msCanonicalBob n ℓ) = (1 + ρ) / 2 := by
  intro φ
  have htr0 := msCanonical_traceError n ℓ
  have hgood (x : MSLine) : msGoodSum (msCanonicalAlice n ℓ) x = 1 := by
    rw [msGoodSum_eq]
    have h1 : ∀ a : Fin 3 → Bool,
        (if msTripleXor a = msParityTarget x then (msCanonicalAlice n ℓ x).effect a else 0) =
        (msCanonicalAlice n ℓ x).effect a := fun a => by
      simp only [msCanonicalAlice, msCanonicalLocalAlice]
      split_ifs <;> simp [embedAt_zero]
    simp_rw [h1]
    exact (msCanonicalAlice n ℓ x).sum_effect
  have hpar : msParityPassProb φ (msCanonicalAlice n ℓ) = 1 := by
    rw [msParityPassProb_depolarizedTwoEpr_eq]
    simp_rw [hgood, normTrace_one, Complex.one_re]
    simp [Fintype.card_sum, Fintype.card_fin]
  have hcell_corr (x : MSLine) (pos : Fin 3) :
      (((msLineObs (msCanonicalAlice n ℓ) x pos ⊗ₖ
        (msCanonicalBob n ℓ (msLineCell x pos)).observable) * φ).trace).re = ρ := by
    rw [msCanonicalAlice_lineObs, msCanonicalBob_observable]
    set A := msCanonicalTable (msLineCell x pos).1 (msLineCell x pos).2
    have hAtb := msCanonicalTable_isTracelessBinary (msLineCell x pos).1 (msLineCell x pos).2
    have hbr := (trace_kronecker_depolarizedTwoEpr_eq_noisyObs (n := n) ρ
      (embedAt_isHermitian ℓ hAtb.isBinary.isHermitian)
      (embedAt_isHermitian ℓ hAtb.isBinary.isHermitian)).1
    rw [hbr, embedAt_transpose, msCanonicalTable_transpose,
      twoQubitPauliBasis_noisyObs_embedAt_traceless ρ ℓ hAtb.isBinary.isHermitian
        hAtb.trace_eq_zero,
      Matrix.mul_smul, normTrace_smul, embedAt_mul_same, hAtb.isBinary.mul_self, embedAt_one,
      normTrace_one, mul_one, Complex.ofReal_re]
  have hcons : msConsistencyPassProb φ (msCanonicalAlice n ℓ) (msCanonicalBob n ℓ) =
    (1 + ρ) / 2 := by
    rw [msConsistencyPassProb_eq]
    have hcell (x : MSLine) (pos : Fin 3) :
        (∑ a : Fin 3 → Bool, ∑ b : Bool,
          if a pos = b then
            (((msCanonicalAlice n ℓ x).effect a ⊗ₖ
              (msCanonicalBob n ℓ (msLineCell x pos)).effect b) * φ).trace.re else 0) =
        (1 + ρ) / 2 := by
      rw [ms_cell_cons_prob_eq φ (trace_bipartiteTensorPower_depolarizedTwoEpr n ρ), hcell_corr]
    simp_rw [hcell]
    simp [Finset.sum_const, Fintype.card_sum, Fintype.card_fin]; ring
  have hwin : msWinProb φ (msCanonicalAlice n ℓ) (msCanonicalBob n ℓ) = (1 + ρ) / 2 := by
    rw [msWinProb_eq, ← hcons, msConsistencyPassProb_eq]
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun pos _ =>
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases hp : msTripleXor a = msParityTarget x
    · simp [hp]
    · have h0 : (msCanonicalAlice n ℓ x).effect a = 0 := by
        simp [msCanonicalAlice, msCanonicalLocalAlice, hp, embedAt_zero]
      simp [hp, h0]
  exact ⟨htr0, hpar, hcons, hwin⟩

end MagicSquareTightness

/-! ### Compiling counterexamples for `## Formalization Notes` -/

section FormalizationNoteCounterexamples

/-- **Counterexample 1** (`main.tex:3125–3138`, Lemma IV.5 `mgs-obs-constraint` & Lemma IV.6
`claim-mgs-anti-commute`): if Alice ignores the parity constraint and measures `X ⊗ I` identically
on every line (outputting `000` or `111`) while Bob measures `X ⊗ I` on every cell, then
`msTraceError = 0` and `msConsistencyPassProb = (1 + ρ) / 2` (exact consistency optimality,
`ε_win = 0`), yet the column-3 triple product is `X ⊗ I ≠ -1`
(`‖P_{0,2} P_{1,2} P_{2,2} + 1‖_2 = √2`) and off-line cells commute instead of anti-commuting
(`‖{P_{0,0}, P_{1,1}}‖_2 = 2`). -/
theorem counterexample_mgs_consistency_only_not_obs_constraint (ρ : ℝ) :
    ∃ (alice : MSLine → POVM (Fin 3 → Bool) (Fin 1 → Fin 2 × Fin 2))
      (bob : MSCell → POVM Bool (Fin 1 → Fin 2 × Fin 2)),
      msTraceError alice bob = 0 ∧
      msConsistencyPassProb (bipartiteTensorPower 1 (depolarizedTwoEpr ρ)) alice bob =
        (1 + ρ) / 2 ∧
      normFrob (msRowObs alice 0 2 * msRowObs alice 1 2 * msRowObs alice 2 2 -
        (boolSign (msParityTarget (Sum.inr 2)) : ℂ) • 1) = Real.sqrt 2 ∧
      normFrob (matAnticomm (msRowObs alice 0 0) (msRowObs alice 1 1)) = 2 := by
  set X0 : Matrix (Fin 1 → Fin 2 × Fin 2) (Fin 1 → Fin 2 × Fin 2) ℂ :=
    embedAt 0 (msCanonicalTable 0 0)
  have hX0_tb : IsTracelessBinary X0 := by
    have h := msCanonicalTable_isTracelessBinary 0 0
    refine ⟨⟨embedAt_isHermitian 0 h.isBinary.isHermitian, by
      rw [embedAt_mul_same, h.isBinary.mul_self, embedAt_one]⟩, ?_⟩
    have hnt : normTrace X0 = 0 := by
      rw [normTrace_embedAt, normTrace_eq, h.trace_eq_zero, mul_zero]
    rw [normTrace_eq] at hnt
    have hcard : ((Fintype.card (Fin 1 → Fin 2 × Fin 2) : ℂ)⁻¹) ≠ 0 := by
      simp [Fintype.card_prod, Fintype.card_fin]
    exact (mul_eq_zero.mp hnt).resolve_left hcard
  let B0 : POVM Bool (Fin 1 → Fin 2 × Fin 2) := binaryPOVM X0 hX0_tb.isBinary
  let alice : MSLine → POVM (Fin 3 → Bool) (Fin 1 → Fin 2 × Fin 2) := fun _ =>
    { effect := fun a =>
        if a = fun _ => false then B0.effect false
        else if a = fun _ => true then B0.effect true
        else 0
      posSemidef := fun a => by
        split_ifs
        · exact B0.posSemidef false
        · exact B0.posSemidef true
        · exact PosSemidef.zero
      sum_effect := by
        have hne : (fun _ : Fin 3 => false) ≠ (fun _ : Fin 3 => true) := by
          intro h; exact Bool.false_ne_true (congrFun h 0)
        have hsplit : ∀ a : Fin 3 → Bool,
            (if a = fun _ => false then B0.effect false
             else if a = fun _ => true then B0.effect true else 0) =
            (if a = fun _ => false then B0.effect false else 0) +
            (if a = fun _ => true then B0.effect true else 0) := fun a => by
          by_cases h1 : a = fun _ => false
          · subst h1; simp [hne]
          · by_cases h2 : a = fun _ => true <;> simp [h1, h2, hne.symm]
        simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        simpa [Fintype.sum_bool, add_comm] using B0.sum_effect }
  let bob : MSCell → POVM Bool (Fin 1 → Fin 2 × Fin 2) := fun _ => B0
  have halice_obs (x : MSLine) (pos : Fin 3) : msLineObs alice x pos = X0 := by
    rw [msLineObs_eq]
    have hne : (fun _ : Fin 3 => false) ≠ (fun _ : Fin 3 => true) := by
      intro h; exact Bool.false_ne_true (congrFun h 0)
    have hsplit : ∀ a : Fin 3 → Bool,
        (boolSign (a pos) : ℂ) • (alice x).effect a =
        (if a = fun _ => false then B0.effect false else 0) -
        (if a = fun _ => true then B0.effect true else 0) := fun a => by
      by_cases h1 : a = fun _ => false
      · subst h1; simp [alice, hne]
      · by_cases h2 : a = fun _ => true
        · subst h2; simp [alice, h1]
        · simp [alice, h1, h2]
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact binaryPOVM_observable X0 hX0_tb.isBinary
  have hrow (i j : Fin 3) : msRowObs alice i j = X0 := by
    simpa only [msLineObs_inl] using halice_obs (Sum.inl i) j
  have hcol (i j : Fin 3) : msColObs alice i j = X0 := by
    simpa only [msLineObs_inr] using halice_obs (Sum.inr j) i
  have hbob (z : MSCell) : (bob z).observable = X0 := binaryPOVM_observable X0 hX0_tb.isBinary
  refine ⟨alice, bob, ?_, ?_, ?_, ?_⟩
  · have htr0 : (normTrace X0).re = 0 := by
      rw [normTrace_eq, hX0_tb.trace_eq_zero, mul_zero, Complex.zero_re]
    have hle : msTraceError alice bob ≤ 0 := by
      rw [msTraceError_le_iff]; intro i j
      rw [hrow, hcol, hbob (i, j), htr0, abs_zero]; exact ⟨⟨le_rfl, le_rfl⟩, le_rfl⟩
    have hge : 0 ≤ msTraceError alice bob :=
      le_trans (abs_nonneg _) ((msTraceError_le_iff _ _ _).mp le_rfl 0 0).2
    linarith
  · rw [msConsistencyPassProb_eq]
    have hcell (x : MSLine) (pos : Fin 3) :
        (∑ a : Fin 3 → Bool, ∑ b : Bool,
          if a pos = b then
            (((alice x).effect a ⊗ₖ (bob (msLineCell x pos)).effect b) *
              bipartiteTensorPower 1 (depolarizedTwoEpr ρ)).trace.re else 0) =
        (1 + ρ) / 2 := by
      rw [ms_cell_cons_prob_eq _ (trace_bipartiteTensorPower_depolarizedTwoEpr 1 ρ),
        halice_obs, hbob (msLineCell x pos)]
      have hbr := (trace_kronecker_depolarizedTwoEpr_eq_noisyObs (n := 1) ρ
        hX0_tb.isBinary.isHermitian hX0_tb.isBinary.isHermitian).1
      rw [hbr]
      have hAtb := msCanonicalTable_isTracelessBinary 0 0
      rw [embedAt_transpose, msCanonicalTable_transpose,
        twoQubitPauliBasis_noisyObs_embedAt_traceless ρ 0 hAtb.isBinary.isHermitian
          hAtb.trace_eq_zero,
        Matrix.mul_smul, normTrace_smul, embedAt_mul_same, hAtb.isBinary.mul_self, embedAt_one,
        normTrace_one, mul_one, Complex.ofReal_re]
    simp_rw [hcell]
    simp [Finset.sum_const, Fintype.card_sum, Fintype.card_fin]; ring
  · rw [hrow, hrow, hrow, msParityTarget_inr_two, boolSign_true, Complex.ofReal_neg,
      Complex.ofReal_one, neg_smul, one_smul, sub_neg_eq_add, hX0_tb.isBinary.mul_self,
      Matrix.one_mul, ← sq_eq_sq₀ (normFrob_nonneg _) (Real.sqrt_nonneg _),
        Real.sq_sqrt (by norm_num),
      normFrob_add_sq, normFrob_one, one_pow]
    have hX1 : normFrob X0 ^ 2 = 1 := by
      rw [normFrob_sq, hsInner_eq, hX0_tb.isBinary.isHermitian.eq, hX0_tb.isBinary.mul_self,
        normTrace_one, Complex.one_re]
    have horth : (hsInner X0 1).re = 0 := by
      rw [hsInner_eq, hX0_tb.isBinary.isHermitian.eq, Matrix.mul_one, normTrace_eq,
        hX0_tb.trace_eq_zero, mul_zero, Complex.zero_re]
    rw [hX1, horth]; ring
  · rw [hrow, hrow, matAnticomm_eq, hX0_tb.isBinary.mul_self, ← two_smul ℂ, normFrob_smul,
      normFrob_one, mul_one]
    norm_num

/-- **Counterexample 2** (`main.tex:3191, 3246`, Lemma IV.9 `lem:ms-local-canonical-form` & Theorem
IV.2 `mgs-self-testing-main-thm`): with `V = diag(1, i, 1, 1) ∈ U(4)`, `P_loc i j = Vᴴ P⋆_{i,j} V`,
and `Q_loc i j = (P_loc i j)ᵀ`, Alice and Bob satisfy exact (`δ = 0`) Magic Square relations
and `V * P_loc i j * Vᴴ = P⋆_{i,j}`, `V.map star * Q_loc i j * Vᵀ = P⋆_{i,j}`, whereas the
source paper's `V * (Q_loc 0 1).map star * Vᵀ` does NOT equal `P⋆_{0,1}` (its `((0,0), (0,1))`
entry is `-1` instead of `1`). -/
theorem counterexample_mgs_local_canonical_conjugation :
    ∃ (V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (P_loc Q_loc : Fin 3 → Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ),
      V ∈ unitaryGroup (Fin 2 × Fin 2) ℂ ∧
      (∀ i j, IsTracelessBinary (P_loc i j)) ∧
      (∀ i j, IsTracelessBinary (Q_loc i j)) ∧
      (∀ i j, P_loc i j = (Q_loc i j)ᵀ) ∧
      (∀ i j, V * P_loc i j * Vᴴ = msCanonicalTable i j) ∧
      (∀ i j, V.map star * Q_loc i j * Vᵀ = msCanonicalTable i j) ∧
      V * (Q_loc 0 1).map star * Vᵀ ≠ msCanonicalTable 0 1 := by
  let d : Fin 2 × Fin 2 → ℂ := fun p => if p = (0, 1) then Complex.I else 1
  let V : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := diagonal d
  have hV_mem : V ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext p q
    simp only [V, Matrix.mul_apply, conjTranspose_apply, diagonal_apply, Matrix.one_apply]
    fin_cases p <;> fin_cases q <;> simp [d]
  have hV' : Vᴴ ∈ unitaryGroup (Fin 2 × Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact (mem_unitaryGroup_iff').mp hV_mem
  have hVVH : V * Vᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using (mem_unitaryGroup_iff).mp hV_mem
  let P_loc : Fin 3 → Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun i j =>
    Vᴴ * msCanonicalTable i j * V
  let Q_loc : Fin 3 → Fin 3 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun i j =>
    (P_loc i j)ᵀ
  have hP_tb (i j : Fin 3) : IsTracelessBinary (P_loc i j) := by
    simpa [P_loc, conjTranspose_conjTranspose] using
      (msCanonicalTable_isTracelessBinary i j).conj_unitary hV'
  have hVP (i j : Fin 3) : V * P_loc i j * Vᴴ = msCanonicalTable i j := by
    simp only [P_loc, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V Vᴴ, hVVH, Matrix.one_mul, Matrix.mul_one]
  refine ⟨V, P_loc, Q_loc, hV_mem, hP_tb, fun i j => (hP_tb i j).transpose,
    fun i j => by simp [Q_loc], hVP, fun i j => ?_, ?_⟩
  · have htr : (V.map star * Q_loc i j * Vᵀ)ᵀ = (msCanonicalTable i j)ᵀ := by
      have hVm : (V.map star)ᵀ = Vᴴ := by ext a b; rfl
      rw [transpose_mul, transpose_mul, transpose_transpose, hVm, show (Q_loc i j)ᵀ = P_loc i j by
        simp [Q_loc], ← Matrix.mul_assoc, hVP, msCanonicalTable_transpose]
    exact congrArg Matrix.transpose htr |>.trans (by rw [transpose_transpose])
  · intro heq
    have h01 := congrFun (congrFun heq (0, 0)) (0, 1)
    simp only [Q_loc, P_loc, V, Matrix.mul_apply, Matrix.map_apply, transpose_apply,
      conjTranspose_apply, diagonal_apply, msCanonicalTable_01, kroneckerMap_apply,
      Matrix.one_apply, pauliX₂_eq, TauCeti.pauli_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      d] at h01
    norm_num at h01

/-- **Counterexample 3** (`main.tex:1227–1236`, Definition of depolarizing channel): omitting the
dimension normalization factor `1 / m` in `Δ_ρ(σ) = ρ σ + (1 - ρ) Tr(σ) I` yields a matrix of
trace `ρ + (1 - ρ) m ≠ 1` whenever `m ≥ 2` and `ρ ≠ 1`, failing trace preservation, whereas
`depolarizingChannel ρ σ` has trace `1`. -/
theorem counterexample_depolarizing_missing_dim_factor {m : ℕ} (hm : 2 ≤ m) {ρ : ℝ} (hρ : ρ ≠ 1)
    {σ : Matrix (Fin m) (Fin m) ℂ} (hσ : σ.trace = 1) :
    ((ρ : ℂ) • σ + ((1 - ρ : ℝ) : ℂ) • (σ.trace • (1 : Matrix (Fin m) (Fin m) ℂ))).trace ≠ 1 ∧
    (depolarizingChannel ρ σ).trace = 1 := by
  have hm_pos : 0 < m := by omega
  have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm_pos
  constructor
  · rw [trace_add, trace_smul, trace_smul, trace_smul, trace_one, hσ, Fintype.card_fin]
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, smul_eq_mul, mul_one, one_mul, Complex.ofReal_re, Complex.mul_re,
      Complex.one_re, Complex.natCast_re, Complex.ofReal_im, Complex.natCast_im, mul_zero,
      sub_zero] at hre
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hfac : (1 - ρ) * ((m : ℝ) - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hρ (by linarith)
    · linarith
  · rw [depolarizingChannel_eq, trace_add, trace_smul, trace_smul, trace_smul, trace_one,
      normTrace_eq, hσ, Fintype.card_fin]
    simp only [smul_eq_mul, mul_one]
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm0]
    push_cast
    ring

end FormalizationNoteCounterexamples

end Papers.arxiv_2509_20350
