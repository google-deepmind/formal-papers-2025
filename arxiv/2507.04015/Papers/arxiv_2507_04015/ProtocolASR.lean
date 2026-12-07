module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Andersson, Akshay Bansal, James T.
   Peat, Jamie Sikora, Jiawei Wu, "Quantum protocols for Rabin oblivious transfer",
   arXiv:2507.04015, https://arxiv.org/abs/2507.04015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04015.Defs
public import Papers.arxiv_2507_04015.BadProtocols
public import Papers.arxiv_2507_04015.ProtocolCKS

/-!
# Protocol 4: Sequence of Rabin Oblivious Transfers from Amiri–Stárek–Reichmuth–Andersson

Formalizes Protocol 4 (`main.tex:458-495`), the two-qubit state family and its symmetry basis,
the $N$-copy tensor-product matrix API, and index bounds (`sqrt_lt_of_two_le`),
preparing the honest completeness proof in `ProtocolASRComplete.lean` and the security analyses in
`ProtocolASRAlice.lean` (Theorem C.1) and `ProtocolASRBob.lean` (Lemma C.2 and Lemma 1.7).

## Main definitions

* `asrPsi`: the four two-qubit states `|00⟩`, `|++⟩`, `|--⟩`, `|11⟩` (`main.tex:463-473`).
* `asrBasis`: the orthonormal symmetry basis `(u₀, u₁, u₂, u₃)` of `ℂ^(Bool × Bool)`.
* `tensorMat`: `N`-fold tensor product of `4 × 4` matrices on `Fin N → Bool × Bool`.
* `protocolASR`: Protocol 4 parameterized by `N ≥ 2`.

## Main results

* `asrZXProj_expect_asrPsi`: exact `Z ⊗ X` measurement probabilities on `asrPsi`.
* `asrBasis_orthonormal`, `asrBasis_complete`, `asrZXOp_eq_basis`: symmetry basis properties.
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### General trace-pure-state helper -/

/-- For any matrix `M` and ket `ψ`, `Tr(M |ψ⟩⟨ψ|) = ⟨ψ, M ψ⟩`. -/
theorem trace_mul_pureState {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    (M * pureState ψ).trace = star ψ.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply,
    dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-! ### Combinatorial index types for Protocol 4 -/

/-- A two-qubit computational basis index (`{0, 1} × {0, 1}`). -/
abbrev QubitPair : Type := Bool × Bool

/-- An `N`-copy register of two-qubit states. -/
abbrev QReg (N : ℕ) : Type := Fin N → QubitPair

/-- Subsets `S ⊆ Fin N` of size `⌊√N⌋` used for cut-and-choose testing (`main.tex:476`). -/
abbrev TestSubset (N : ℕ) : Type := { S : Finset (Fin N) // S.card = Nat.sqrt N }

/-- Index into the `N - ⌊√N⌋` untested positions `Sᶜ`. -/
abbrev UntestedIdx (N : ℕ) : Type := Fin (N - Nat.sqrt N)

/-- Classical announcement of purported two-qubit labels on the `⌊√N⌋` tested positions. -/
abbrev TestAnn (N : ℕ) : Type := Fin (Nat.sqrt N) → Bool × Bool

/-- For `N ≥ 2`, `⌊√N⌋ < N`, so the untested set `Sᶜ` is nonempty. -/
theorem sqrt_lt_of_two_le {N : ℕ} (hN : 2 ≤ N) : Nat.sqrt N < N :=
  Nat.sqrt_lt_self (by omega)

/-- Protocol 4 produces at least one untested ROT site (`0 < N - ⌊√N⌋`) if and only if `2 ≤ N`. -/
theorem sub_sqrt_pos_iff (N : ℕ) : 0 < N - Nat.sqrt N ↔ 2 ≤ N := by
  constructor
  · intro h
    by_contra hlt
    have hle : N ≤ 1 := by omega
    interval_cases N <;> simp at h
  · intro hN
    exact Nat.sub_pos_of_lt (sqrt_lt_of_two_le hN)

/-- For any `S : TestSubset N`, the complement `S.1ᶜ` has cardinality `N - ⌊√N⌋`. -/
theorem card_compl_testSubset {N : ℕ} (S : TestSubset N) : S.1ᶜ.card = N - Nat.sqrt N := by
  rw [Finset.card_compl, Fintype.card_fin, S.2]

/-- Order-preserving enumeration of the `⌊√N⌋` tested positions in `S`. -/
@[expose] noncomputable def testedIndex {N : ℕ} (S : TestSubset N) :
    Fin (Nat.sqrt N) ↪o Fin N :=
  S.1.orderEmbOfFin S.2

theorem testedIndex_eq {N : ℕ} (S : TestSubset N) :
    testedIndex S = S.1.orderEmbOfFin S.2 := rfl

/-- Order-preserving enumeration of the `N - ⌊√N⌋` untested positions in `Sᶜ`. -/
@[expose] noncomputable def untestedIndex {N : ℕ} (S : TestSubset N) :
    UntestedIdx N ↪o Fin N :=
  S.1ᶜ.orderEmbOfFin (card_compl_testSubset S)

theorem untestedIndex_eq {N : ℕ} (S : TestSubset N) :
    untestedIndex S = S.1ᶜ.orderEmbOfFin (card_compl_testSubset S) := rfl

theorem testedIndex_mem {N : ℕ} (S : TestSubset N) (k : Fin (Nat.sqrt N)) :
    testedIndex S k ∈ S.1 :=
  Finset.orderEmbOfFin_mem S.1 S.2 k

theorem untestedIndex_notMem {N : ℕ} (S : TestSubset N) (r : UntestedIdx N) :
    untestedIndex S r ∉ S.1 := by
  have hm := Finset.orderEmbOfFin_mem S.1ᶜ (card_compl_testSubset S) r
  exact Finset.mem_compl.mp hm

theorem testedIndex_ne_untestedIndex {N : ℕ} (S : TestSubset N)
    (k : Fin (Nat.sqrt N)) (r : UntestedIdx N) :
    testedIndex S k ≠ untestedIndex S r := by
  intro heq
  exact untestedIndex_notMem S r (heq ▸ testedIndex_mem S k)

/-- Default test subset `{0, 1, ..., ⌊√N⌋ - 1} ⊆ Fin N`. -/
@[expose] def defaultTestSubset (N : ℕ) : TestSubset N :=
  let emb : Fin (Nat.sqrt N) ↪ Fin N :=
    ⟨fun k => ⟨k.val, lt_of_lt_of_le k.isLt (Nat.sqrt_le_self N)⟩,
      fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  ⟨Finset.univ.map emb, by rw [Finset.card_map, Finset.card_fin]⟩

/-- Default untested index `0 : Fin (N - ⌊√N⌋)` for `N ≥ 2`. -/
@[expose] def defaultUntestedIdx (N : ℕ) (hN : 2 ≤ N) : UntestedIdx N :=
  ⟨0, Nat.sub_pos_of_lt (sqrt_lt_of_two_le hN)⟩

/-- Default pair `(S₀, r₀)` for `N ≥ 2`. -/
@[expose] def defaultSR (N : ℕ) (hN : 2 ≤ N) : TestSubset N × UntestedIdx N :=
  (defaultTestSubset N, defaultUntestedIdx N hN)

theorem card_testSubset_pos (N : ℕ) : 0 < Fintype.card (TestSubset N) := by
  have : Nonempty (TestSubset N) := ⟨defaultTestSubset N⟩
  exact Fintype.card_pos

theorem card_testSubset_prod_pos (N : ℕ) (hN : 2 ≤ N) :
    0 < Fintype.card (TestSubset N × UntestedIdx N) := by
  have : Nonempty (TestSubset N × UntestedIdx N) := ⟨defaultSR N hN⟩
  exact Fintype.card_pos

/-- Classical bit extraction: select first bit if `p = false`, second bit if `p = true`. -/
@[expose] def selectBit (c : Bool × Bool) (p : Bool) : Bool :=
  if p then c.2 else c.1

theorem selectBit_eq (c : Bool × Bool) (p : Bool) : selectBit c p = if p then c.2 else c.1 := rfl

/-! ### `N`-fold tensor product matrices and product kets on `QReg N` -/

/-- `N`-fold tensor product of `4 × 4` matrices on `QReg N = Fin N → QubitPair`. -/
@[expose] def tensorMat {N : ℕ} (M : Fin N → Matrix QubitPair QubitPair ℂ) :
    Matrix (QReg N) (QReg N) ℂ :=
  Matrix.of fun q₁ q₂ => ∏ i : Fin N, M i (q₁ i) (q₂ i)

/-- `N`-fold product ket on `QReg N`. -/
@[expose] noncomputable def prodKet {N : ℕ}
    (v : Fin N → EuclideanSpace ℂ QubitPair) : EuclideanSpace ℂ (QReg N) :=
  WithLp.toLp 2 fun q => ∏ i : Fin N, (v i).ofLp (q i)

theorem prodKet_apply {N : ℕ} (v : Fin N → EuclideanSpace ℂ QubitPair) (q : QReg N) :
    (prodKet v).ofLp q = ∏ i : Fin N, (v i).ofLp (q i) := rfl

theorem tensorMat_apply {N : ℕ} (M : Fin N → Matrix QubitPair QubitPair ℂ) (q₁ q₂ : QReg N) :
    tensorMat M q₁ q₂ = ∏ i : Fin N, M i (q₁ i) (q₂ i) := rfl

theorem tensorMat_mul {N : ℕ} (A B : Fin N → Matrix QubitPair QubitPair ℂ) :
    tensorMat A * tensorMat B = tensorMat (fun i => A i * B i) := by
  ext q₁ q₂
  simp only [Matrix.mul_apply, tensorMat_apply]
  have hprod : (∏ i : Fin N, ∑ b : QubitPair, A i (q₁ i) b * B i b (q₂ i)) =
      ∑ q : QReg N, ∏ i : Fin N, (A i (q₁ i) (q i) * B i (q i) (q₂ i)) :=
    Fintype.prod_sum (fun i b => A i (q₁ i) b * B i b (q₂ i))
  rw [hprod]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.prod_mul_distrib]

theorem tensorMat_conjTranspose {N : ℕ} (A : Fin N → Matrix QubitPair QubitPair ℂ) :
    (tensorMat A)ᴴ = tensorMat (fun i => (A i)ᴴ) := by
  ext q₁ q₂
  simp only [conjTranspose_apply, tensorMat_apply, star_prod]

theorem tensorMat_one (N : ℕ) :
    tensorMat (fun _ : Fin N => (1 : Matrix QubitPair QubitPair ℂ)) = 1 := by
  ext q₁ q₂
  simp only [tensorMat_apply, Matrix.one_apply]
  by_cases h : q₁ = q₂
  · subst h; simp
  · simp only [h, ite_false]
    have hex : ∃ i : Fin N, q₁ i ≠ q₂ i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem tensorMat_pureState {N : ℕ} (v : Fin N → EuclideanSpace ℂ QubitPair) :
    tensorMat (fun i => pureState (v i)) = pureState (prodKet v) := by
  ext q₁ q₂
  simp only [tensorMat_apply, pureState_apply, prodKet, star_prod, Finset.prod_mul_distrib]

theorem norm_prodKet_sq {N : ℕ} (v : Fin N → EuclideanSpace ℂ QubitPair) :
    ‖prodKet v‖ ^ 2 = ∏ i : Fin N, ‖v i‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, prodKet, norm_prod]
  have h1 : ∀ q : QReg N, (∏ i : Fin N, ‖(v i).ofLp (q i)‖) ^ 2 =
      ∏ i : Fin N, ‖(v i).ofLp (q i)‖ ^ 2 := fun q => (Finset.prod_pow Finset.univ 2 _).symm
  simp_rw [h1]
  have h := Fintype.prod_sum (fun i (b : QubitPair) => ‖(v i).ofLp b‖ ^ 2)
  exact h.symm

theorem tensorMat_posSemidef :
    ∀ {N : ℕ} {A : Fin N → Matrix QubitPair QubitPair ℂ},
      (∀ i, (A i).PosSemidef) → (tensorMat A).PosSemidef
  | 0, A, _ => by
    have h1 : tensorMat A = 1 := by
      ext q₁ q₂
      have heq : q₁ = q₂ := funext fun i => i.elim0
      subst heq
      simp [tensorMat_apply]
    rw [h1]
    exact PosSemidef.one
  | N + 1, A, hA => by
    have hrec : (tensorMat (fun i : Fin N => A i.succ)).PosSemidef :=
      tensorMat_posSemidef fun i => hA i.succ
    have hkron : (A 0 ⊗ₖ tensorMat (fun i : Fin N => A i.succ)).PosSemidef :=
      (hA 0).kronecker hrec
    let f : QReg (N + 1) → QubitPair × QReg N := fun q => (q 0, fun i => q i.succ)
    have hsub : tensorMat A = (A 0 ⊗ₖ tensorMat (fun i : Fin N => A i.succ)).submatrix f f := by
      ext q₁ q₂
      simp only [tensorMat_apply, submatrix_apply, kroneckerMap_apply, f, Fin.prod_univ_succ]
    rw [hsub]
    exact hkron.submatrix f

private theorem fin_sum_sub {α : Type*} [AddCommGroup α] :
    ∀ (N : ℕ) (f : Fin (N + 1) → α),
      ∑ k : Fin N, (f k.succ - f k.castSucc) = f (Fin.last N) - f 0
  | 0, f => by simp
  | N + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have ih := fin_sum_sub N (fun i => f i.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero] at ih ⊢
    rw [ih]
    have hlast : (Fin.last N).castSucc = (Fin.last N).castSucc := rfl
    have hsucc : (Fin.last N).succ = Fin.last (N + 1) := rfl
    rw [hsucc]
    abel

/-- Pointwise Loewner monotonicity of `tensorMat`: if `0 ≤ A i ≤ B i` for every site `i`,
then `tensorMat A ≤ tensorMat B` (i.e., `tensorMat B - tensorMat A` is PSD). -/
theorem tensorMat_sub_posSemidef {N : ℕ} {A B : Fin N → Matrix QubitPair QubitPair ℂ}
    (hA : ∀ i, (A i).PosSemidef) (hBA : ∀ i, (B i - A i).PosSemidef) :
    (tensorMat B - tensorMat A).PosSemidef := by
  have hB : ∀ i, (B i).PosSemidef := fun i => by
    have : B i = A i + (B i - A i) := by abel
    rw [this]; exact (hA i).add (hBA i)
  let step : Fin (N + 1) → Matrix (QReg N) (QReg N) ℂ := fun m =>
    tensorMat (fun i => if i.val < m.val then B i else A i)
  have hdiff : ∀ k : Fin N, step k.succ - step k.castSucc =
      tensorMat (fun i => if i.val < k.val then B i else if i = k then B k - A k else A i) := by
    intro k
    ext q₁ q₂
    simp only [step, Matrix.sub_apply, tensorMat_apply]
    have hsplit : ∀ (M : Fin N → Matrix QubitPair QubitPair ℂ),
        (∏ i : Fin N, M i (q₁ i) (q₂ i)) =
          M k (q₁ k) (q₂ k) * ∏ i ∈ Finset.univ.erase k, M i (q₁ i) (q₂ i) := fun M =>
      (Finset.mul_prod_erase Finset.univ (fun i => M i (q₁ i) (q₂ i)) (Finset.mem_univ k)).symm
    rw [hsplit, hsplit, hsplit]
    have hrest1 : ∏ i ∈ Finset.univ.erase k,
          (if i.val < k.succ.val then B i else A i) (q₁ i) (q₂ i) =
        ∏ i ∈ Finset.univ.erase k,
          (if i.val < k.val then B i else A i) (q₁ i) (q₂ i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ k := Finset.ne_of_mem_erase hi
      have hiff : i.val < k.val + 1 ↔ i.val < k.val := by
        constructor
        · intro hlt; exact lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (fun heq => hne (Fin.ext heq))
        · intro hlt; omega
      simp only [Fin.val_succ, hiff]
    have hrest2 : ∏ i ∈ Finset.univ.erase k,
          (if i.val < k.val then B i else if i = k then B k - A k else A i) (q₁ i) (q₂ i) =
        ∏ i ∈ Finset.univ.erase k,
          (if i.val < k.val then B i else A i) (q₁ i) (q₂ i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ k := Finset.ne_of_mem_erase hi
      simp only [hne, ite_false]
    rw [hrest1, hrest2]
    have hlt : k.val < k.succ.val := Nat.lt_succ_self k.val
    have hnlt : ¬ k.val < k.val := lt_irrefl _
    simp only [hlt, hnlt, Fin.val_castSucc, ite_true, ite_false, Matrix.sub_apply]
    ring
  have htel : tensorMat B - tensorMat A = ∑ k : Fin N, (step k.succ - step k.castSucc) := by
    have hsum := fin_sum_sub N step
    have hlast : step (Fin.last N) = tensorMat B := by
      dsimp only [step]; congr 1; funext i; simp [i.isLt]
    have hzero : step 0 = tensorMat A := by
      ext q₁ q₂; simp [step, tensorMat_apply]
    rw [hlast, hzero] at hsum
    exact hsum.symm
  rw [htel]
  refine Matrix.posSemidef_sum Finset.univ fun k _ => ?_
  rw [hdiff k]
  refine tensorMat_posSemidef fun i => ?_
  by_cases hlt : i.val < k.val
  · simp only [hlt, ite_true]; exact hB i
  · by_cases heq : i = k
    · subst heq; simp only [hlt, ite_false, ite_true]; exact hBA i
    · simp only [hlt, heq, ite_false]; exact hA i

/-- Updating a single coordinate in a `tensorMat` factorizes linearly in that coordinate. -/
theorem tensorMat_update_add {N : ℕ} (M : Fin N → Matrix QubitPair QubitPair ℂ) (j : Fin N)
    (X Y : Matrix QubitPair QubitPair ℂ) :
    tensorMat (Function.update M j (X + Y)) =
      tensorMat (Function.update M j X) + tensorMat (Function.update M j Y) := by
  ext q₁ q₂
  simp only [Matrix.add_apply, tensorMat_apply]
  have hsplit : ∀ Z : Matrix QubitPair QubitPair ℂ,
      (∏ i : Fin N, Function.update M j Z i (q₁ i) (q₂ i)) =
        Z (q₁ j) (q₂ j) * ∏ i ∈ Finset.univ.erase j, M i (q₁ i) (q₂ i) := by
    intro Z
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [hsplit (X + Y), hsplit X, hsplit Y, Matrix.add_apply, add_mul]

/-! ### Single-copy Protocol 4 states, symmetry basis, and dual PSD bounds -/

/-- The four two-qubit states `|Ψ_{00}⟩ = |00⟩`, `|Ψ_{01}⟩ = |++⟩`, `|Ψ_{10}⟩ = |--⟩`,
`|Ψ_{11}⟩ = |11⟩` (`main.tex:463-473`). -/
@[expose] noncomputable def asrPsi (c : Bool × Bool) : EuclideanSpace ℂ QubitPair :=
  WithLp.toLp 2 fun u =>
    match c with
    | (false, false) => if u = (false, false) then 1 else 0
    | (false, true)  => (2⁻¹ : ℂ)
    | (true, false)  => if xor u.1 u.2 then -(2⁻¹ : ℂ) else (2⁻¹ : ℂ)
    | (true, true)   => if u = (true, true) then 1 else 0

theorem asrPsi_apply (c : Bool × Bool) (u : QubitPair) :
    (asrPsi c).ofLp u =
      match c with
      | (false, false) => if u = (false, false) then 1 else 0
      | (false, true)  => (2⁻¹ : ℂ)
      | (true, false)  => if xor u.1 u.2 then -(2⁻¹ : ℂ) else (2⁻¹ : ℂ)
      | (true, true)   => if u = (true, true) then 1 else 0 := rfl

theorem norm_asrPsi (c : Bool × Bool) : ‖asrPsi c‖ = 1 := by
  have hsq : ‖asrPsi c‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, asrPsi]
    rcases c with ⟨c₀, c₁⟩
    cases c₀ <;> cases c₁ <;> norm_num
  nlinarith [norm_nonneg (asrPsi c)]

/-- Single-qubit Hadamard ket `|+⟩` (for `false`) and `|-⟩` (for `true`). -/
@[expose] noncomputable def pmKet (v : Bool) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 fun b =>
    if v ∧ b then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹

theorem pmKet_apply (v b : Bool) :
    (pmKet v).ofLp b =
      if v ∧ b then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := rfl

/-- Alice's `Z ⊗ X` measurement ket `|u⟩ ⊗ |±_v⟩` (`main.tex:483-491`). -/
@[expose] noncomputable def asrZXKet (u v : Bool) : EuclideanSpace ℂ QubitPair :=
  prodState (basisKet u) (pmKet v)

theorem norm_asrZXKet (u v : Bool) : ‖asrZXKet u v‖ = 1 := by
  have hpm : ‖pmKet v‖ = 1 := by
    have hsq : ‖pmKet v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
      simp only [pmKet]
      cases v <;> (simp; norm_num)
    nlinarith [norm_nonneg (pmKet v)]
  rw [asrZXKet, norm_prodState, norm_basisKet, hpm, mul_one]

/-- Rank-1 projector `|u⟩⟨u| ⊗ |±_v⟩⟨±_v|` for Alice's `Z ⊗ X` measurement. -/
@[expose] noncomputable def asrZXProj (u v : Bool) : Matrix QubitPair QubitPair ℂ :=
  pureState (asrZXKet u v)

theorem asrZXProj_posSemidef (u v : Bool) : (asrZXProj u v).PosSemidef :=
  posSemidef_pureState (asrZXKet u v)

theorem asrZXProj_sum : ∑ u : Bool, ∑ v : Bool, asrZXProj u v = 1 := by
  have hst : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hmul : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hhalf : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.sum_apply, Fintype.sum_bool, asrZXProj, asrZXKet, Matrix.one_apply]
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
    simp [hst, hmul, hhalf, pureState_apply, prodState_apply, basisKet_apply, pmKet]

/-- The observable `Z ⊗ X = ∑_{u, v} (-1)^{u ⊕ v} |u, ±_v⟩⟨u, ±_v|`. -/
@[expose] noncomputable def asrZXOp : Matrix QubitPair QubitPair ℂ :=
  (asrZXProj false false + asrZXProj true true) - (asrZXProj false true + asrZXProj true false)

theorem asrZXOp_eq :
    asrZXOp =
      (asrZXProj false false + asrZXProj true true) -
        (asrZXProj false true + asrZXProj true false) := rfl

theorem asrZXOp_apply (r c : QubitPair) :
    asrZXOp r c =
      if r.1 = c.1 ∧ r.2 ≠ c.2 then (if r.1 then (-1 : ℂ) else 1) else 0 := by
  have hst : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hmul : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hhalf : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
  have hneg : -(2⁻¹ : ℂ) - 2⁻¹ = -1 := by norm_num
  rcases r with ⟨a₁, b₁⟩
  rcases c with ⟨a₂, b₂⟩
  simp only [asrZXOp, Matrix.sub_apply, Matrix.add_apply, asrZXProj, pureState_apply, asrZXKet,
    prodState_apply, basisKet_apply, pmKet]
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
    simp [hst, hmul, hhalf, hneg]

/-- Exact overlap `|⟨u, ±_v | Ψ_c⟩|²` (`main.tex:485-491`):
Alice's `Z ⊗ X` measurement learns bit `c_{u ⊕ v}` with value `u` with probability `1/2`
and `0` on inconsistent values. -/
theorem asrZXProj_expect_asrPsi (c : Bool × Bool) (u v : Bool) :
    (star (asrPsi c).ofLp ⬝ᵥ (asrZXProj u v *ᵥ (asrPsi c).ofLp)) =
      if selectBit c (xor u v) = u then (2⁻¹ : ℂ) else 0 := by
  have hinner : ∀ a b : EuclideanSpace ℂ QubitPair,
      star a.ofLp ⬝ᵥ (pureState b *ᵥ a.ofLp) =
        (star a.ofLp ⬝ᵥ b.ofLp) * star (star a.ofLp ⬝ᵥ b.ofLp) := by
    intro a b
    simp only [dotProduct, mulVec, pureState_apply, star_sum, star_mul, Pi.star_apply, star_star,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [asrZXProj, hinner]
  have hst : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  have hmul : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsq_r : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hst_half : star (2⁻¹ : ℂ) = 2⁻¹ := by simp
  simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, Pi.star_apply,
    asrPsi, asrZXKet, prodState_apply, basisKet_apply, pmKet, selectBit]
  rcases c with ⟨c₀, c₁⟩
  cases c₀ <;> cases c₁ <;> cases u <;> cases v <;>
    simp only [Prod.mk.injEq, Bool.false_eq_true, Bool.true_eq_false, Bool.xor_false,
      Bool.xor_true, Bool.not_false, bne_self_eq_false, and_self, and_true, and_false,
      ↓reduceIte, zero_mul, mul_zero, one_mul, add_zero, zero_add, neg_zero, neg_mul, mul_neg,
      neg_neg, star_zero, star_one, star_neg, star_add, star_mul, hst, hst_half, hmul] <;>
    first | (ring_nf; done) | (ring_nf; norm_num; done) |
      (ring_nf; rw [inv_pow, hsq_r]; norm_num)

/-- Orthonormal symmetry basis `(u₀, u₁, u₂, u₃)` of `ℂ^(Bool × Bool)`:
`u₀ = (|00⟩ + |11⟩)/√2`, `u₁ = (|00⟩ - |11⟩)/√2`,
`u₂ = (|01⟩ + |10⟩)/√2`, `u₃ = (|01⟩ - |10⟩)/√2`. -/
@[expose] noncomputable def asrBasis (k : Fin 4) : EuclideanSpace ℂ QubitPair :=
  let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  WithLp.toLp 2 fun u =>
    match k with
    | 0 => if u = (false, false) ∨ u = (true, true) then s else 0
    | 1 => if u = (false, false) then s else if u = (true, true) then -s else 0
    | 2 => if u = (false, true) ∨ u = (true, false) then s else 0
    | 3 => if u = (false, true) then s else if u = (true, false) then -s else 0

theorem asrBasis_apply (k : Fin 4) (u : QubitPair) :
    (asrBasis k).ofLp u =
      let s : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      match k with
      | 0 => if u = (false, false) ∨ u = (true, true) then s else 0
      | 1 => if u = (false, false) then s else if u = (true, true) then -s else 0
      | 2 => if u = (false, true) ∨ u = (true, false) then s else 0
      | 3 => if u = (false, true) then s else if u = (true, false) then -s else 0 := rfl

private lemma inv_sqrt_two_mul_self :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem asrBasis_orthonormal (k l : Fin 4) :
    star (asrBasis k).ofLp ⬝ᵥ (asrBasis l).ofLp = if k = l then 1 else 0 := by
  have hhalf : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
  simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, Pi.star_apply, asrBasis]
  fin_cases k <;> fin_cases l <;>
    simp [inv_sqrt_two_mul_self, hhalf]

theorem asrBasis_complete : ∑ k : Fin 4, pureState (asrBasis k) = 1 := by
  have hhalf : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.sum_apply, Fin.sum_univ_four, pureState_apply, asrBasis, Matrix.one_apply]
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
    simp [inv_sqrt_two_mul_self, hhalf]

theorem asrZXOp_eq_basis (r c : QubitPair) :
    asrZXOp r c =
      (asrBasis 0).ofLp r * star ((asrBasis 3).ofLp c) +
      (asrBasis 3).ofLp r * star ((asrBasis 0).ofLp c) +
      (asrBasis 1).ofLp r * star ((asrBasis 2).ofLp c) +
      (asrBasis 2).ofLp r * star ((asrBasis 1).ofLp c) := by
  have hhalf : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
  have hneg : -(2⁻¹ : ℂ) + -(2⁻¹ : ℂ) = -1 := by norm_num
  rcases r with ⟨a₁, b₁⟩
  rcases c with ⟨a₂, b₂⟩
  rw [asrZXOp_apply]
  simp only [asrBasis]
  cases a₁ <;> cases b₁ <;> cases a₂ <;> cases b₂ <;>
    simp [inv_sqrt_two_mul_self, hhalf, hneg]

/-! ### Protocol 4 Definition (`main.tex:458-495`) -/

/-- Alice's private register in Protocol 4: received two-qubit states, chosen `(S, r)`,
received announcements `(x_S, p_j)`, and private abort coin `c_abort`. -/
abbrev ASRA (N : ℕ) : Type :=
  QReg N × (TestSubset N × UntestedIdx N) × (TestAnn N × Bool) × Bool

/-- Message register in Protocol 4: `N` two-qubit states, `(S, r)`, and `(x_S, p_j)`. -/
abbrev ASRMsg (N : ℕ) : Type :=
  QReg N × (TestSubset N × UntestedIdx N) × (TestAnn N × Bool)

/-- Bob's private register in Protocol 4: prepared `QReg N` states (swapped out in Round 0),
all pairs `x : Fin N → Bool × Bool`, all bit choices `p : Fin N → Bool`, and decohered `(S, r)`. -/
abbrev ASRB (N : ℕ) : Type :=
  QReg N × (Fin N → Bool × Bool) × (Fin N → Bool) × (TestSubset N × UntestedIdx N)

/-- Default message register basis element. -/
@[expose] def defaultASRMsg (N : ℕ) (hN : 2 ≤ N) : ASRMsg N :=
  (fun _ => (false, false), defaultSR N hN, (fun _ => (false, false), false))

theorem defaultASRMsg_eq (N : ℕ) (hN : 2 ≤ N) :
    defaultASRMsg N hN =
      (fun _ => (false, false), defaultSR N hN, (fun _ => (false, false), false)) := rfl

/-- Alice's initial state: uniform over `(S, r)` and abort coin `c_abort`, zeroed elsewhere. -/
@[expose] noncomputable def asrInitA (N : ℕ) (_hN : 2 ≤ N) : EuclideanSpace ℂ (ASRA N) :=
  let _ : DecidableEq (QReg N) := Classical.decEq _
  let _ : DecidableEq (TestAnn N) := Classical.decEq _
  WithLp.toLp 2 fun a =>
    if a.1 = (fun _ => (false, false)) ∧ a.2.2.1 = (fun _ => (false, false), false) then
      ((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) : ℝ) : ℂ)⁻¹
    else 0

theorem asrInitA_apply (N : ℕ) (hN : 2 ≤ N) (a : ASRA N) :
    let _ : DecidableEq (QReg N) := Classical.decEq _
    let _ : DecidableEq (TestAnn N) := Classical.decEq _
    (asrInitA N hN).ofLp a =
      if a.1 = (fun _ => (false, false)) ∧ a.2.2.1 = (fun _ => (false, false), false) then
        ((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) : ℝ) : ℂ)⁻¹
      else 0 := rfl

theorem norm_asrInitA (N : ℕ) (hN : 2 ≤ N) : ‖asrInitA N hN‖ = 1 := by
  classical
  have hpos : (0 : ℝ) < 2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) := by
    have := card_testSubset_prod_pos N hN; positivity
  have hsq : ‖asrInitA N hN‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (α₁ := TestSubset N × UntestedIdx N),
      Fintype.sum_prod_type (α₁ := TestAnn N × Bool)]
    simp only [asrInitA]
    have hq : ∀ q : QReg N,
        (∑ sr : TestSubset N × UntestedIdx N, ∑ xp : TestAnn N × Bool, ∑ _c : Bool,
          ‖if q = (fun _ => (false, false)) ∧ xp = (fun _ => (false, false), false) then
            ((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) : ℝ) : ℂ)⁻¹
          else 0‖ ^ 2) =
        if q = (fun _ => (false, false)) then 1 else 0 := by
      intro q
      by_cases hq0 : q = fun _ => (false, false)
      · subst hq0
        simp only [true_and, ite_true]
        have hsr : ∀ _sr : TestSubset N × UntestedIdx N,
            (∑ xp : TestAnn N × Bool, ∑ _c : Bool,
              ‖if xp = (fun _ => (false, false), false) then
                ((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) : ℝ) : ℂ)⁻¹
              else 0‖ ^ 2) =
            (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)⁻¹ := by
          intro _
          have hxp : ∀ xp : TestAnn N × Bool,
              (∑ _c : Bool,
                ‖if xp = (fun _ => (false, false), false) then
                  ((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) : ℝ) : ℂ)⁻¹
                else 0‖ ^ 2) =
              if xp = (fun _ => (false, false), false) then
                (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)⁻¹
              else 0 := by
            intro xp
            by_cases hxp0 : xp = (fun _ => (false, false), false)
            · subst hxp0
              simp only [ite_true, Fintype.sum_bool, norm_inv, Complex.norm_real,
                Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
                Real.sq_sqrt (le_of_lt hpos)]
              have hne : (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) ≠ 0 := by
                exact_mod_cast ne_of_gt (card_testSubset_prod_pos N hN)
              field_simp; ring
            · simp [hxp0]
          simp_rw [hxp]
          rw [Finset.sum_ite_eq']
          simp only [Finset.mem_univ, ite_true]
        trans (∑ _sr : TestSubset N × UntestedIdx N,
            (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)⁻¹)
        · exact Finset.sum_congr rfl fun sr _ => hsr sr
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_inv_cancel₀ (by exact_mod_cast ne_of_gt (card_testSubset_prod_pos N hN))
      · simp [hq0]
    trans (∑ q : QReg N, if q = (fun _ => (false, false)) then (1 : ℝ) else 0)
    · exact Finset.sum_congr rfl fun q _ => hq q
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
  nlinarith [norm_nonneg (asrInitA N hN)]

/-- Bob's initial state: uniform over `x : Fin N → Bool × Bool` and `p : Fin N → Bool`,
holding the freshly prepared product state `⊗_i |Ψ_{x i}⟩` in his first register. -/
@[expose] noncomputable def asrInitB (N : ℕ) (hN : 2 ≤ N) : EuclideanSpace ℂ (ASRB N) :=
  WithLp.toLp 2 fun b =>
    if b.2.2.2 = defaultSR N hN then
      ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ * ∏ i : Fin N, (asrPsi (b.2.1 i)).ofLp (b.1 i)
    else 0

theorem asrInitB_apply (N : ℕ) (hN : 2 ≤ N) (b : ASRB N) :
    (asrInitB N hN).ofLp b =
      if b.2.2.2 = defaultSR N hN then
        ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ * ∏ i : Fin N, (asrPsi (b.2.1 i)).ofLp (b.1 i)
      else 0 := rfl

theorem norm_asrInitB (N : ℕ) (hN : 2 ≤ N) : ‖asrInitB N hN‖ = 1 := by
  have h8pos : (0 : ℝ) < (8 : ℝ) ^ N := by positivity
  have hsq : ‖asrInitB N hN‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (α₁ := Fin N → Bool × Bool),
      Fintype.sum_prod_type (α₁ := Fin N → Bool)]
    simp only [asrInitB]
    have hinv : ‖((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹‖ ^ 2 = ((8 : ℝ) ^ N)⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        inv_pow, Real.sq_sqrt (le_of_lt h8pos)]
    have hsr : ∀ (q : QReg N) (x : Fin N → Bool × Bool) (_p : Fin N → Bool),
        (∑ sr : TestSubset N × UntestedIdx N,
          ‖if sr = defaultSR N hN then
            ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ * ∏ i : Fin N, (asrPsi (x i)).ofLp (q i)
          else 0‖ ^ 2) =
        ((8 : ℝ) ^ N)⁻¹ * ‖(prodKet (fun i => asrPsi (x i))).ofLp q‖ ^ 2 := by
      intro q x _
      have h1 : ∀ sr : TestSubset N × UntestedIdx N,
          ‖if sr = defaultSR N hN then
            ((Real.sqrt ((8 : ℝ) ^ N) : ℝ) : ℂ)⁻¹ * ∏ i : Fin N, (asrPsi (x i)).ofLp (q i)
          else 0‖ ^ 2 =
          if sr = defaultSR N hN then
            ((8 : ℝ) ^ N)⁻¹ * ‖(prodKet (fun i => asrPsi (x i))).ofLp q‖ ^ 2
          else 0 := by
        intro sr
        by_cases h : sr = defaultSR N hN
        · subst h; simp only [ite_true, norm_mul, mul_pow, hinv, prodKet]
        · simp [h]
      simp_rw [h1]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
    trans (∑ q : QReg N, ∑ x : Fin N → Bool × Bool, ∑ _p : Fin N → Bool,
        ((8 : ℝ) ^ N)⁻¹ * ‖(prodKet (fun i => asrPsi (x i))).ofLp q‖ ^ 2)
    · exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun p _ => hsr q x p
    rw [Finset.sum_comm]
    have hqsum : ∀ x : Fin N → Bool × Bool,
        (∑ q : QReg N, ∑ _p : Fin N → Bool,
          ((8 : ℝ) ^ N)⁻¹ * ‖(prodKet (fun i => asrPsi (x i))).ofLp q‖ ^ 2) =
        ((4 : ℝ) ^ N)⁻¹ := by
      intro x
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      have hnorm : ∑ q : QReg N, ‖(prodKet (fun i => asrPsi (x i))).ofLp q‖ ^ 2 = 1 := by
        rw [← EuclideanSpace.norm_sq_eq, norm_prodKet_sq]; simp [norm_asrPsi]
      rw [hnorm, mul_one]
      have h84 : (8 : ℝ) ^ N = (2 : ℝ) ^ N * (4 : ℝ) ^ N := by rw [← mul_pow]; norm_num
      rw [h84, mul_inv, ← mul_assoc]
      have h2ne : ((2 : ℝ) ^ N) ≠ 0 := by positivity
      simp [h2ne]
    simp_rw [hqsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    have h4 : (2 * 2 : ℕ) = 4 := rfl
    rw [h4]; push_cast
    exact mul_inv_cancel₀ (by positivity)
  nlinarith [norm_nonneg (asrInitB N hN)]

/-- Bob's Round-0 permutation: swaps his prepared `QReg N` register `b.1` into `m.1`. -/
@[expose, simps] def asrBobEquiv0 (N : ℕ) : ASRMsg N × ASRB N ≃ ASRMsg N × ASRB N where
  toFun mb := ((mb.2.1, mb.1.2), (mb.1.1, mb.2.2))
  invFun mb := ((mb.2.1, mb.1.2), (mb.1.1, mb.2.2))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl

/-- Alice's Round-1 permutation: swaps `a.1 ↔ m.1` and copies `a.2.1 = (S, r)` into `m.2.1`. -/
@[expose, simps] def asrAliceEquiv1 (N : ℕ) (hN : 2 ≤ N) :
    ASRA N × ASRMsg N ≃ ASRA N × ASRMsg N where
  toFun am :=
    ((am.2.1, am.1.2), (am.1.1, Equiv.swap (defaultSR N hN) am.1.2.1 am.2.2.1, am.2.2.2))
  invFun am :=
    ((am.2.1, am.1.2), (am.1.1, Equiv.swap (defaultSR N hN) am.1.2.1 am.2.2.1, am.2.2.2))
  left_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _⟩⟩ => by simp
  right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _⟩⟩ => by simp

/-- Componentwise XOR on `TestAnn N`. -/
@[expose] def xorTestAnn {N : ℕ} (a b : TestAnn N) : TestAnn N :=
  fun k => (xor (a k).1 (b k).1, xor (a k).2 (b k).2)

theorem xorTestAnn_apply {N : ℕ} (a b : TestAnn N) (k : Fin (Nat.sqrt N)) :
    xorTestAnn a b k = (xor (a k).1 (b k).1, xor (a k).2 (b k).2) := rfl

theorem xorTestAnn_self_cancel {N : ℕ} (a b : TestAnn N) :
    xorTestAnn (xorTestAnn a b) b = a := by
  funext k; ext <;> simp [xorTestAnn]

/-- Bob's Round-1 permutation: copies `m.2.1 = (S, r)` into `b.2.2.2`, XORs `x_S` into `m.2.2.1`,
and XORs `p_j` (for `j = untestedIndex S r`) into `m.2.2.2`. -/
@[expose, simps] noncomputable def asrBobEquiv1 (N : ℕ) (hN : 2 ≤ N) :
    ASRMsg N × ASRB N ≃ ASRMsg N × ASRB N where
  toFun mb :=
    let sr := mb.1.2.1
    let xS : TestAnn N := fun k => mb.2.2.1 (testedIndex sr.1 k)
    let pj : Bool := mb.2.2.2.1 (untestedIndex sr.1 sr.2)
    ((mb.1.1, sr, (xorTestAnn mb.1.2.2.1 xS, xor mb.1.2.2.2 pj)),
      (mb.2.1, mb.2.2.1, mb.2.2.2.1, Equiv.swap (defaultSR N hN) sr mb.2.2.2.2))
  invFun mb :=
    let sr := mb.1.2.1
    let xS : TestAnn N := fun k => mb.2.2.1 (testedIndex sr.1 k)
    let pj : Bool := mb.2.2.2.1 (untestedIndex sr.1 sr.2)
    ((mb.1.1, sr, (xorTestAnn mb.1.2.2.1 xS, xor mb.1.2.2.2 pj)),
      (mb.2.1, mb.2.2.1, mb.2.2.2.1, Equiv.swap (defaultSR N hN) sr mb.2.2.2.2))
  left_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ => by simp [xorTestAnn_self_cancel]
  right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩⟩ => by simp [xorTestAnn_self_cancel]

/-- Alice's Round-2 permutation: swaps `a.2.2.1` and `m.2.2` to store `(x_S, p_j)`. -/
@[expose, simps] def asrAliceEquiv2 (N : ℕ) : ASRA N × ASRMsg N ≃ ASRA N × ASRMsg N where
  toFun am := ((am.1.1, am.1.2.1, am.2.2.2, am.1.2.2.2), (am.2.1, am.2.2.1, am.1.2.2.1))
  invFun am := ((am.1.1, am.1.2.1, am.2.2.2, am.1.2.2.2), (am.2.1, am.2.2.1, am.1.2.2.1))
  left_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _, _, _⟩, ⟨_, _, _⟩⟩ => rfl

/-- Pass-test projector `P_{S, x_S} = ⊗_{i ∈ S} |Ψ_{x_S(k)}⟩⟨Ψ_{x_S(k)}| ⊗ I_{Sᶜ}` on `QReg N`. -/
@[expose] noncomputable def asrTestPassProj {N : ℕ} (S : TestSubset N) (xS : TestAnn N) :
    Matrix (QReg N) (QReg N) ℂ :=
  tensorMat fun i =>
    if h : i ∈ S.1 then
      pureState (asrPsi (xS ((S.1.orderIsoOfFin S.2).symm ⟨i, h⟩)))
    else 1

theorem asrTestPassProj_eq {N : ℕ} (S : TestSubset N) (xS : TestAnn N) :
    asrTestPassProj S xS =
      tensorMat fun i =>
        if h : i ∈ S.1 then
          pureState (asrPsi (xS ((S.1.orderIsoOfFin S.2).symm ⟨i, h⟩)))
        else 1 := rfl

/-- Combined pass-and-measure operator `P_{S, x_S} * (E_j ⊗ I)` on `QReg N`. -/
@[expose] noncomputable def asrPassAndSite {N : ℕ} (S : TestSubset N) (r : UntestedIdx N)
    (xS : TestAnn N) (E : Matrix QubitPair QubitPair ℂ) : Matrix (QReg N) (QReg N) ℂ :=
  tensorMat fun i =>
    if h : i ∈ S.1 then
      pureState (asrPsi (xS ((S.1.orderIsoOfFin S.2).symm ⟨i, h⟩)))
    else if i = untestedIndex S r then E
    else 1

theorem asrPassAndSite_eq {N : ℕ} (S : TestSubset N) (r : UntestedIdx N)
    (xS : TestAnn N) (E : Matrix QubitPair QubitPair ℂ) :
    asrPassAndSite S r xS E =
      tensorMat fun i =>
        if h : i ∈ S.1 then
          pureState (asrPsi (xS ((S.1.orderIsoOfFin S.2).symm ⟨i, h⟩)))
        else if i = untestedIndex S r then E
        else 1 := rfl

theorem asrPassAndSite_posSemidef {N : ℕ} (S : TestSubset N) (r : UntestedIdx N)
    (xS : TestAnn N) {E : Matrix QubitPair QubitPair ℂ} (hE : E.PosSemidef) :
    (asrPassAndSite S r xS E).PosSemidef := by
  refine tensorMat_posSemidef fun i => ?_
  split_ifs
  · exact posSemidef_pureState _
  · exact hE
  · exact PosSemidef.one

theorem asrTestPassProj_le_one {N : ℕ} (S : TestSubset N) (xS : TestAnn N) :
    ((1 : Matrix (QReg N) (QReg N) ℂ) - asrTestPassProj S xS).PosSemidef := by
  rw [← tensorMat_one N]
  refine tensorMat_sub_posSemidef (fun i => ?_) (fun i => ?_)
  · by_cases h : i ∈ S.1
    · simp only [h, ↓reduceDIte]; exact posSemidef_pureState _
    · simp only [h, ↓reduceDIte]; exact PosSemidef.one
  · by_cases h : i ∈ S.1
    · simp only [h, ↓reduceDIte]
      let ψ := asrPsi (xS ((S.1.orderIsoOfFin S.2).symm ⟨i, h⟩))
      have hsq : pureState ψ * pureState ψ = pureState ψ := by
        ext u v
        simp only [Matrix.mul_apply, pureState_apply]
        have h1 : (∑ k : QubitPair,
              (ψ.ofLp u * star (ψ.ofLp k)) * (ψ.ofLp k * star (ψ.ofLp v))) =
            (ψ.ofLp u * star (ψ.ofLp v)) * ∑ k : QubitPair, ψ.ofLp k * star (ψ.ofLp k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
        rw [h1]
        have hn : ∑ k : QubitPair, ψ.ofLp k * star (ψ.ofLp k) = 1 := by
          have hn0 : ‖ψ‖ ^ 2 = 1 := by rw [norm_asrPsi, one_pow]
          have hC := congrArg Complex.ofReal hn0
          rw [EuclideanSpace.norm_sq_eq] at hC
          push_cast at hC
          convert hC using 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Complex.star_def, Complex.mul_conj']
        rw [hn, mul_one]
      have hsub : (1 : Matrix QubitPair QubitPair ℂ) - pureState ψ =
          ((1 : Matrix QubitPair QubitPair ℂ) - pureState ψ)ᴴ *
            ((1 : Matrix QubitPair QubitPair ℂ) - pureState ψ) := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
          (posSemidef_pureState ψ).isHermitian.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
          Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hsq, sub_self, sub_zero]
      rw [hsub]
      exact Matrix.posSemidef_conjTranspose_mul_self _
    · simp only [h, ↓reduceDIte, sub_self]; exact PosSemidef.zero

/-- Site-`j` projector for Alice's ROT outcome `oA` given Bob's bit choice `p_j`. -/
@[expose] noncomputable def asrSiteEffect (p : Bool) :
    Option Bool → Matrix QubitPair QubitPair ℂ
  | some u => asrZXProj u (xor u p)
  | none => asrZXProj false (!p) + asrZXProj true p

theorem asrSiteEffect_some (p u : Bool) :
    asrSiteEffect p (some u) = asrZXProj u (xor u p) := rfl

theorem asrSiteEffect_none (p : Bool) :
    asrSiteEffect p none = asrZXProj false (!p) + asrZXProj true p := rfl

theorem asrSiteEffect_posSemidef (p : Bool) (oA : Option Bool) :
    (asrSiteEffect p oA).PosSemidef := by
  cases oA with
  | none => exact (asrZXProj_posSemidef false (!p)).add (asrZXProj_posSemidef true p)
  | some u => exact asrZXProj_posSemidef u (xor u p)

theorem asrSiteEffect_sum (p : Bool) : ∑ oA : Option Bool, asrSiteEffect p oA = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  have h := asrZXProj_sum
  simp only [Fintype.sum_bool] at h
  cases p
  · simp only [asrSiteEffect, Bool.xor_false, Bool.not_false]; rw [← h]; abel
  · simp only [asrSiteEffect, Bool.xor_true, Bool.not_true, Bool.not_false]; rw [← h]; abel

/-- Per-branch effect on `QReg N` for Alice's final POVM in Protocol 4. -/
@[expose] noncomputable def asrBranchEffect {N : ℕ}
    (sr : TestSubset N × UntestedIdx N) (xp : TestAnn N × Bool) (cAbort : Bool)
    (oA : Option Bool) : Matrix (QReg N) (QReg N) ℂ :=
  asrPassAndSite sr.1 sr.2 xp.1 (asrSiteEffect xp.2 oA) +
    if (oA = some false ∧ cAbort = false) ∨ (oA = none ∧ cAbort = true) then
      (1 : Matrix (QReg N) (QReg N) ℂ) - asrTestPassProj sr.1 xp.1
    else 0

theorem asrBranchEffect_eq {N : ℕ}
    (sr : TestSubset N × UntestedIdx N) (xp : TestAnn N × Bool) (cAbort : Bool)
    (oA : Option Bool) :
    asrBranchEffect sr xp cAbort oA =
      asrPassAndSite sr.1 sr.2 xp.1 (asrSiteEffect xp.2 oA) +
        if (oA = some false ∧ cAbort = false) ∨ (oA = none ∧ cAbort = true) then
          (1 : Matrix (QReg N) (QReg N) ℂ) - asrTestPassProj sr.1 xp.1
        else 0 := rfl

theorem asrBranchEffect_posSemidef {N : ℕ}
    (sr : TestSubset N × UntestedIdx N) (xp : TestAnn N × Bool) (cAbort : Bool)
    (oA : Option Bool) : (asrBranchEffect sr xp cAbort oA).PosSemidef := by
  refine (asrPassAndSite_posSemidef sr.1 sr.2 xp.1 (asrSiteEffect_posSemidef xp.2 oA)).add ?_
  split_ifs
  · exact asrTestPassProj_le_one sr.1 xp.1
  · exact PosSemidef.zero

theorem asrBranchEffect_sum {N : ℕ}
    (sr : TestSubset N × UntestedIdx N) (xp : TestAnn N × Bool) (cAbort : Bool) :
    ∑ oA : Option Bool, asrBranchEffect sr xp cAbort oA = 1 := by
  simp only [asrBranchEffect, Finset.sum_add_distrib]
  have hpass : ∑ oA : Option Bool, asrPassAndSite sr.1 sr.2 xp.1 (asrSiteEffect xp.2 oA) =
      asrTestPassProj sr.1 xp.1 := by
    let base : Fin N → Matrix QubitPair QubitPair ℂ := fun i =>
      if h : i ∈ sr.1.1 then
        pureState (asrPsi (xp.1 ((sr.1.1.orderIsoOfFin sr.1.2).symm ⟨i, h⟩)))
      else 1
    have hupd : ∀ E : Matrix QubitPair QubitPair ℂ,
        asrPassAndSite sr.1 sr.2 xp.1 E =
          tensorMat (Function.update base (untestedIndex sr.1 sr.2) E) := by
      intro E; dsimp only [asrPassAndSite, base]; congr 1; funext i
      by_cases h1 : i ∈ sr.1.1
      · have hne : i ≠ untestedIndex sr.1 sr.2 :=
          fun heq => untestedIndex_notMem sr.1 sr.2 (heq ▸ h1)
        rw [Function.update_of_ne hne]; simp [h1]
      · by_cases h2 : i = untestedIndex sr.1 sr.2
        · subst h2; rw [Function.update_self]; simp [h1]
        · rw [Function.update_of_ne h2]; simp [h1, h2]
    simp_rw [hupd, Fintype.sum_option, Fintype.sum_bool]
    rw [← tensorMat_update_add, ← tensorMat_update_add]
    have hsum : asrSiteEffect xp.2 none + (asrSiteEffect xp.2 (some true) +
        asrSiteEffect xp.2 (some false)) = 1 := by
      simpa [Fintype.sum_option, Fintype.sum_bool] using asrSiteEffect_sum xp.2
    rw [hsum]
    dsimp only [asrTestPassProj, base]; congr 1; funext i
    by_cases h2 : i = untestedIndex sr.1 sr.2
    · subst h2; rw [Function.update_self]; simp [untestedIndex_notMem sr.1 sr.2]
    · rw [Function.update_of_ne h2]
  have habort : ∑ oA : Option Bool,
      (if (oA = some false ∧ cAbort = false) ∨ (oA = none ∧ cAbort = true) then
        (1 : Matrix (QReg N) (QReg N) ℂ) - asrTestPassProj sr.1 xp.1
      else 0) = (1 : Matrix (QReg N) (QReg N) ℂ) - asrTestPassProj sr.1 xp.1 := by
    rw [Fintype.sum_option, Fintype.sum_bool]; cases cAbort <;> simp
  rw [hpass, habort, add_sub_cancel]

/-- Alice's final POVM in Protocol 4. -/
@[expose] noncomputable def asrMeasA (N : ℕ) :
    @POVM (Option Bool) (ASRA N) _ _ (Classical.decEq _) :=
  let _ : DecidableEq (ASRA N) := Classical.decEq _
  { effect := fun oA =>
      let _ : DecidableEq ((TestSubset N × UntestedIdx N) × (TestAnn N × Bool) × Bool) :=
        Classical.decEq _
      Matrix.of fun a₁ a₂ =>
        if a₁.2 = a₂.2 then asrBranchEffect a₁.2.1 a₁.2.2.1 a₁.2.2.2 oA a₁.1 a₂.1 else 0
    posSemidef := fun oA => by
      classical
      let _ : DecidableEq ((TestSubset N × UntestedIdx N) × (TestAnn N × Bool) × Bool) :=
        Classical.decEq _
      have hblock : (Matrix.of fun a₁ a₂ : ASRA N =>
          if a₁.2 = a₂.2 then asrBranchEffect a₁.2.1 a₁.2.2.1 a₁.2.2.2 oA a₁.1 a₂.1 else 0) =
          ∑ c : (TestSubset N × UntestedIdx N) × (TestAnn N × Bool) × Bool,
            (asrBranchEffect c.1 c.2.1 c.2.2 oA ⊗ₖ pureState (basisKet c)) := by
        ext ⟨q₁, c₁⟩ ⟨q₂, c₂⟩
        simp only [Matrix.of_apply, Matrix.sum_apply, kroneckerMap_apply, pureState_apply,
          basisKet_apply]
        by_cases hc : c₁ = c₂
        · subst hc; simp only [ite_true]
          symm
          rw [Finset.sum_eq_single c₁]
          · simp
          · intro c _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ c₁) h
        · simp only [hc, ite_false]; symm
          refine Finset.sum_eq_zero fun c _ => ?_
          by_cases h1 : c₁ = c
          · subst h1; simp [Ne.symm hc]
          · simp [h1]
      rw [hblock]
      exact Matrix.posSemidef_sum Finset.univ fun c _ =>
        (asrBranchEffect_posSemidef c.1 c.2.1 c.2.2 oA).kronecker (posSemidef_pureState _)
    sum_effect := by
      classical
      let _ : DecidableEq ((TestSubset N × UntestedIdx N) × (TestAnn N × Bool) × Bool) :=
        Classical.decEq _
      ext ⟨q₁, c₁⟩ ⟨q₂, c₂⟩
      simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.one_apply]
      by_cases hc : c₁ = c₂
      · subst hc; simp only [ite_true, Prod.mk.injEq, and_true]
        have h := congrFun (congrFun (asrBranchEffect_sum c₁.1 c₁.2.1 c₁.2.2) q₁) q₂
        simpa only [Matrix.sum_apply, Matrix.one_apply] using h
      · have hne : (q₁, c₁) ≠ (q₂, c₂) := fun h => hc (Prod.mk.inj h).2
        simp [hc, hne] }

theorem asrMeasA_effect_apply (N : ℕ) (oA : Option Bool) (a₁ a₂ : ASRA N) :
    (@POVM.effect _ _ _ _ (Classical.decEq _) (asrMeasA N) oA) a₁ a₂ =
      @ite ℂ (a₁.2 = a₂.2) (Classical.decEq _ a₁.2 a₂.2)
        (asrBranchEffect a₁.2.1 a₁.2.2.1 a₁.2.2.2 oA a₁.1 a₂.1) 0 := rfl

/-- Bob's honest output measurement in Protocol 4: outputs `selectBit (x j) (p j)`. -/
@[expose] noncomputable def asrMeasB (N : ℕ) : @POVM Bool (ASRB N) _ _ (Classical.decEq _) :=
  let _ : DecidableEq (ASRB N) := Classical.decEq _
  (POVM.basis (ι := ASRB N)).map fun b =>
    selectBit (b.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2))
      (b.2.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2))

theorem asrMeasB_eq (N : ℕ) :
    let _ : DecidableEq (ASRB N) := Classical.decEq _
    asrMeasB N = (POVM.basis (ι := ASRB N)).map fun b =>
      selectBit (b.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2))
        (b.2.2.1 (untestedIndex b.2.2.2.1 b.2.2.2.2)) := rfl

/-- Protocol 4 (`main.tex:458-495`): Rabin oblivious transfer from `N ≥ 2` two-qubit states. -/
@[expose] noncomputable def protocolASR (N : ℕ) (hN : 2 ≤ N) : ROTProtocol :=
  { A := ASRA N
    M := ASRMsg N
    B := ASRB N
    decEqA := Classical.decEq _
    decEqM := Classical.decEq _
    decEqB := Classical.decEq _
    rounds := 3
    initA := asrInitA N hN
    initM := @basisKet (ASRMsg N) (Classical.decEq _) (defaultASRMsg N hN)
    initB := asrInitB N hN
    initA_norm := norm_asrInitA N hN
    initM_norm := @norm_basisKet (ASRMsg N) _ (Classical.decEq _) _
    initB_norm := norm_asrInitB N hN
    unitaryA := fun r =>
      let _ : DecidableEq (ASRA N) := Classical.decEq _
      let _ : DecidableEq (ASRMsg N) := Classical.decEq _
      if r = 0 then 1
      else if r = 1 then permUnitary (asrAliceEquiv1 N hN)
      else permUnitary (asrAliceEquiv2 N)
    unitaryB := fun r =>
      let _ : DecidableEq (ASRMsg N) := Classical.decEq _
      let _ : DecidableEq (ASRB N) := Classical.decEq _
      if r = 0 then permUnitary (asrBobEquiv0 N)
      else if r = 1 then permUnitary (asrBobEquiv1 N hN)
      else 1
    unitaryA_mem := fun r => by
      let _ : DecidableEq (ASRA N) := Classical.decEq _
      let _ : DecidableEq (ASRMsg N) := Classical.decEq _
      by_cases h0 : r = 0
      · simp only [h0, ite_true]; exact one_mem _
      · by_cases h1 : r = 1
        · subst h1; simp only [show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true]
          exact permUnitary_mem_unitaryGroup (asrAliceEquiv1 N hN)
        · simp only [h0, h1, ite_false]
          exact permUnitary_mem_unitaryGroup (asrAliceEquiv2 N)
    unitaryB_mem := fun r => by
      let _ : DecidableEq (ASRMsg N) := Classical.decEq _
      let _ : DecidableEq (ASRB N) := Classical.decEq _
      by_cases h0 : r = 0
      · simp only [h0, ite_true]
        exact permUnitary_mem_unitaryGroup (asrBobEquiv0 N)
      · by_cases h1 : r = 1
        · subst h1; simp only [show (1 : Fin 3) ≠ 0 by decide, ite_false, ite_true]
          exact permUnitary_mem_unitaryGroup (asrBobEquiv1 N hN)
        · simp only [h0, h1, ite_false]; exact one_mem _
    measA := asrMeasA N
    measB := asrMeasB N }

theorem protocolASR_rounds (N : ℕ) (hN : 2 ≤ N) : (protocolASR N hN).rounds = 3 := rfl

theorem protocolASR_initA (N : ℕ) (hN : 2 ≤ N) : (protocolASR N hN).initA = asrInitA N hN := rfl

theorem protocolASR_initM (N : ℕ) (hN : 2 ≤ N) :
    (protocolASR N hN).initM = @basisKet (ASRMsg N) (Classical.decEq _) (defaultASRMsg N hN) := rfl

theorem protocolASR_initB (N : ℕ) (hN : 2 ≤ N) : (protocolASR N hN).initB = asrInitB N hN := rfl

theorem protocolASR_unitaryA (N : ℕ) (hN : 2 ≤ N) (r : Fin 3) :
    (protocolASR N hN).unitaryA r =
      let _ : DecidableEq (ASRA N) := Classical.decEq _
      let _ : DecidableEq (ASRMsg N) := Classical.decEq _
      if r = 0 then 1
      else if r = 1 then permUnitary (asrAliceEquiv1 N hN)
      else permUnitary (asrAliceEquiv2 N) := rfl

theorem protocolASR_unitaryB (N : ℕ) (hN : 2 ≤ N) (r : Fin 3) :
    (protocolASR N hN).unitaryB r =
      let _ : DecidableEq (ASRMsg N) := Classical.decEq _
      let _ : DecidableEq (ASRB N) := Classical.decEq _
      if r = 0 then permUnitary (asrBobEquiv0 N)
      else if r = 1 then permUnitary (asrBobEquiv1 N hN)
      else 1 := rfl

theorem protocolASR_measA (N : ℕ) (hN : 2 ≤ N) : (protocolASR N hN).measA = asrMeasA N := rfl

theorem protocolASR_measB (N : ℕ) (hN : 2 ≤ N) : (protocolASR N hN).measB = asrMeasB N := rfl


end Papers.arxiv_2507_04015
