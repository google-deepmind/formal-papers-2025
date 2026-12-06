module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Gupta, Mainak Bhattacharyya, Ritik
   Jain, Ankur Raina, "Bare-ancilla fault-tolerant syndrome extraction: General extensions of
   distance-three codes and structural criteria for graph codes", arXiv:2501.12072 (v4),
   https://arxiv.org/abs/2501.12072v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumCode.StabilizerCheck

/-!
# Core Definitions for Bare-Ancilla Fault-Tolerant Quantum Codes

Core definitions and foundational lemmas for `arXiv:2501.12072v4` (`revised4_arxiv.tex`):
1. Single-qubit non-identity Pauli labels `PauliLabel` (`X`, `Z`, `Y`) and binary coordinates.
2. Modified parity-check matrix `modifiedCheckMatrix`, single-qubit error set `e1ErrorSet`
   ($\mathcal{E}_1$), syndrome sets `singleErrorSyndromeFinset` and `sigma1Finset` ($\Sigma_1$),
   and free syndrome count `nFreeSyndromes` / `unusedSyndromeCount` ($N_{\mathrm{free}}$, Eq. 1).
3. Ordered stabilizer generator sequences `PauliSeq`, valid (distinct-qubit) sequences
   `IsValidPauliSeq`, single-qubit ancilla hook errors `ancillaHookError` ($\rho_g(t)$),
   two-qubit gate fault hook errors `twoQubitGateError`, prefix form `correlatedHookErrorPrefix`
   ($E_{t,R}$), uncorrectable hook sets `uncorrectableAncillaHooks`, `uncorrectableTwoQubitHooks`,
   and effective interaction count `effectiveInteractionCount` ($Q$).
4. Validity predicate `ValidErrorSet` ($\mathrm{Valid}_{\mathcal{S}}$),
   `IsBACFaultTolerant` (Definition 1), `HasLookupTableDecoder`, `IsOneQubitAncillaFT`, and
   `IsTwoQubitGateFT`.
-/

public section

namespace Papers.arxiv_2501_12072

open QuantumCode _root_.Matrix

/-! ### 1. Single-Qubit Pauli Labels and Symplectic Pairs -/

/-- Non-identity single-qubit Pauli operators `{X, Z, Y}`. -/
inductive PauliLabel : Type
  | X : PauliLabel
  | Z : PauliLabel
  | Y : PauliLabel
  deriving DecidableEq, Repr

attribute [nolint defsWithUnderscore]
  instDecidableEqPauliLabel instReprPauliLabel instReprPauliLabel.repr

@[nolint defsWithUnderscore]
instance : Fintype PauliLabel where
  elems := {.X, .Z, .Y}
  complete p := by cases p <;> simp

@[simp] theorem card_pauliLabel : Fintype.card PauliLabel = 3 := by decide

/-- Binary `X`-component of a `PauliLabel`. -/
@[nolint defsWithUnderscore]
def PauliLabel.xBit : PauliLabel → ZMod 2
  | .X => 1
  | .Z => 0
  | .Y => 1

/-- Binary `Z`-component of a `PauliLabel`. -/
@[nolint defsWithUnderscore]
def PauliLabel.zBit : PauliLabel → ZMod 2
  | .X => 0
  | .Z => 1
  | .Y => 1

@[simp] theorem PauliLabel.xBit_X : PauliLabel.X.xBit = 1 := by rfl
@[simp] theorem PauliLabel.xBit_Z : PauliLabel.Z.xBit = 0 := by rfl
@[simp] theorem PauliLabel.xBit_Y : PauliLabel.Y.xBit = 1 := by rfl
@[simp] theorem PauliLabel.zBit_X : PauliLabel.X.zBit = 0 := by rfl
@[simp] theorem PauliLabel.zBit_Z : PauliLabel.Z.zBit = 1 := by rfl
@[simp] theorem PauliLabel.zBit_Y : PauliLabel.Y.zBit = 1 := by rfl

theorem PauliLabel.xBit_or_zBit_ne_zero (p : PauliLabel) :
    p.xBit ≠ 0 ∨ p.zBit ≠ 0 := by
  cases p <;> simp

theorem PauliLabel.ext_bits {p₁ p₂ : PauliLabel}
    (hx : p₁.xBit = p₂.xBit) (hz : p₁.zBit = p₂.zBit) : p₁ = p₂ := by
  cases p₁ <;> cases p₂ <;> simp_all

/-- Binary symplectic pair `(Pi.single q p.xBit, Pi.single q p.zBit)` of a single-qubit Pauli
`p` at site `q`. -/
@[nolint defsWithUnderscore]
def pauliLabelPair {ι : Type*} [DecidableEq ι] (q : ι) (p : PauliLabel) :
    (ι → ZMod 2) × (ι → ZMod 2) :=
  (Pi.single q p.xBit, Pi.single q p.zBit)

@[simp] theorem pauliLabelPair_fst {ι : Type*} [DecidableEq ι] (q : ι) (p : PauliLabel) :
    (pauliLabelPair q p).1 = Pi.single q p.xBit := by rfl

@[simp] theorem pauliLabelPair_snd {ι : Type*} [DecidableEq ι] (q : ι) (p : PauliLabel) :
    (pauliLabelPair q p).2 = Pi.single q p.zBit := by rfl

theorem pauliSymplecticWeight_pauliLabelPair {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ι) (p : PauliLabel) :
    pauliSymplecticWeight (pauliLabelPair q p).1 (pauliLabelPair q p).2 = 1 := by
  rw [pauliSymplecticWeight_def]
  have hsub : (Finset.univ.filter fun i : ι ↦
      (pauliLabelPair q p).1 i ≠ 0 ∨ (pauliLabelPair q p).2 i ≠ 0) = {q} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      pauliLabelPair_fst, pauliLabelPair_snd]
    constructor
    · rintro (h | h) <;> by_contra hne <;> simp_all [Pi.single_eq_of_ne]
    · rintro rfl; simpa [Pi.single_eq_same] using p.xBit_or_zBit_ne_zero
  rw [hsub, Finset.card_singleton]

theorem pauliSymplecticWeight_le_one_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι → ZMod 2} :
    pauliSymplecticWeight a b ≤ 1 ↔
      (a = 0 ∧ b = 0) ∨ ∃ (q : ι) (p : PauliLabel), (a, b) = pauliLabelPair q p := by
  constructor
  · intro hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · exact Or.inl ((pauliSymplecticWeight_eq_zero_iff a b).mp h0)
    · rw [pauliSymplecticWeight_def, Finset.card_eq_one] at h1
      obtain ⟨q, hq⟩ := h1
      have ha_ne : ∀ i ≠ q, a i = 0 := fun i hi ↦ by
        by_contra hne
        have : i ∈ ({q} : Finset ι) := hq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hne⟩
        exact hi (Finset.mem_singleton.mp this)
      have hb_ne : ∀ i ≠ q, b i = 0 := fun i hi ↦ by
        by_contra hne
        have : i ∈ ({q} : Finset ι) := hq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hne⟩
        exact hi (Finset.mem_singleton.mp this)
      have hqmem : a q ≠ 0 ∨ b q ≠ 0 := by
        have hmem : q ∈ Finset.univ.filter (fun i : ι ↦ a i ≠ 0 ∨ b i ≠ 0) :=
          hq ▸ Finset.mem_singleton_self q
        exact (Finset.mem_filter.mp hmem).2
      have z2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 :=
        fun x ↦ match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl
      rcases z2 (a q) with ha0 | ha1 <;> rcases z2 (b q) with hb0 | hb1
      · simp [ha0, hb0] at hqmem
      · refine Or.inr ⟨q, .Z, Prod.ext ?_ ?_⟩
        · ext i; by_cases hi : i = q
          · simp [hi, ha0]
          · simp [Pi.single_eq_of_ne hi, ha_ne i hi]
        · ext i; by_cases hi : i = q
          · simp [hi, hb1]
          · simp [Pi.single_eq_of_ne hi, hb_ne i hi]
      · refine Or.inr ⟨q, .X, Prod.ext ?_ ?_⟩
        · ext i; by_cases hi : i = q
          · simp [hi, ha1]
          · simp [Pi.single_eq_of_ne hi, ha_ne i hi]
        · ext i; by_cases hi : i = q
          · simp [hi, hb0]
          · simp [Pi.single_eq_of_ne hi, hb_ne i hi]
      · refine Or.inr ⟨q, .Y, Prod.ext ?_ ?_⟩
        · ext i; by_cases hi : i = q
          · simp [hi, ha1]
          · simp [Pi.single_eq_of_ne hi, ha_ne i hi]
        · ext i; by_cases hi : i = q
          · simp [hi, hb1]
          · simp [Pi.single_eq_of_ne hi, hb_ne i hi]
  · rintro (⟨rfl, rfl⟩ | ⟨q, p, h⟩)
    · simp
    · rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
      rw [pauliSymplecticWeight_pauliLabelPair]

/-! ### 2. Modified Parity-Check Matrix `H_xyz` and Syndrome Counts (`κ`, `S_u`) -/

section ModifiedCheck

variable {r ι : Type*}

/-- Modified parity-check matrix `H_xyz = [H_X | H_Z | H_X + H_Z]`. -/
@[nolint defsWithUnderscore]
def modifiedCheckMatrix (HX HZ : Matrix r ι (ZMod 2)) : Matrix r (ι ⊕ ι ⊕ ι) (ZMod 2) :=
  Matrix.fromCols HX (Matrix.fromCols HZ (HX + HZ))

theorem modifiedCheckMatrix_def (HX HZ : Matrix r ι (ZMod 2)) :
    modifiedCheckMatrix HX HZ = Matrix.fromCols HX (Matrix.fromCols HZ (HX + HZ)) := by rfl

@[simp] theorem modifiedCheckMatrix_apply_inl (HX HZ : Matrix r ι (ZMod 2)) (i : r) (q : ι) :
    modifiedCheckMatrix HX HZ i (Sum.inl q) = HX i q := by rfl

@[simp] theorem modifiedCheckMatrix_apply_inr_inl (HX HZ : Matrix r ι (ZMod 2)) (i : r) (q : ι) :
    modifiedCheckMatrix HX HZ i (Sum.inr (Sum.inl q)) = HZ i q := by rfl

@[simp] theorem modifiedCheckMatrix_apply_inr_inr (HX HZ : Matrix r ι (ZMod 2)) (i : r) (q : ι) :
    modifiedCheckMatrix HX HZ i (Sum.inr (Sum.inr q)) = HX i q + HZ i q := by rfl

/-- Syndrome of a single-qubit Pauli error `p` on qubit `q`. -/
@[nolint defsWithUnderscore]
def pauliLabelSyndrome [Fintype ι] [DecidableEq ι] (HX HZ : Matrix r ι (ZMod 2))
    (q : ι) (p : PauliLabel) : r → ZMod 2 :=
  checkPairSyndrome HX HZ (pauliLabelPair q p).1 (pauliLabelPair q p).2

theorem pauliLabelSyndrome_def [Fintype ι] [DecidableEq ι] (HX HZ : Matrix r ι (ZMod 2))
    (q : ι) (p : PauliLabel) :
    pauliLabelSyndrome HX HZ q p =
      checkPairSyndrome HX HZ (pauliLabelPair q p).1 (pauliLabelPair q p).2 := by rfl

@[simp] theorem pauliLabelSyndrome_apply_X [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) (q : ι) (i : r) :
    pauliLabelSyndrome HX HZ q .X i = HZ i q := by
  rw [pauliLabelSyndrome_def, checkPairSyndrome_apply]
  simp

@[simp] theorem pauliLabelSyndrome_apply_Z [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) (q : ι) (i : r) :
    pauliLabelSyndrome HX HZ q .Z i = HX i q := by
  rw [pauliLabelSyndrome_def, checkPairSyndrome_apply]
  simp

@[simp] theorem pauliLabelSyndrome_apply_Y [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) (q : ι) (i : r) :
    pauliLabelSyndrome HX HZ q .Y i = HX i q + HZ i q := by
  rw [pauliLabelSyndrome_def, checkPairSyndrome_apply]
  simp [add_comm]

@[simp] theorem pauliLabelSyndrome_X [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) (q : ι) :
    pauliLabelSyndrome HX HZ q .X = singleErrorSyndromeX HX HZ q := by
  ext i; simp

@[simp] theorem pauliLabelSyndrome_Z [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) (q : ι) :
    pauliLabelSyndrome HX HZ q .Z = singleErrorSyndromeZ HX HZ q := by
  ext i; simp

@[simp] theorem pauliLabelSyndrome_Y [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) (q : ι) :
    pauliLabelSyndrome HX HZ q .Y = singleErrorSyndromeY HX HZ q := by
  ext i; simp

theorem modifiedCheckMatrix_col_eq_pauliLabelSyndrome [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) (q : ι) :
    (fun i ↦ modifiedCheckMatrix HX HZ i (Sum.inl q)) = pauliLabelSyndrome HX HZ q .Z ∧
    (fun i ↦ modifiedCheckMatrix HX HZ i (Sum.inr (Sum.inl q))) = pauliLabelSyndrome HX HZ q .X ∧
    (fun i ↦ modifiedCheckMatrix HX HZ i (Sum.inr (Sum.inr q))) =
      pauliLabelSyndrome HX HZ q .Y := by
  refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, funext fun i ↦ ?_⟩ <;> simp

/-- Finset of distinct nonzero syndromes produced by single-qubit Pauli errors. -/
@[nolint defsWithUnderscore]
def singleErrorSyndromeFinset [Fintype r] [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) : Finset (r → ZMod 2) :=
  (Finset.univ.image fun qp : ι × PauliLabel ↦ pauliLabelSyndrome HX HZ qp.1 qp.2).erase 0

theorem mem_singleErrorSyndromeFinset_iff [Fintype r] [Fintype ι] [DecidableEq ι]
    {HX HZ : Matrix r ι (ZMod 2)} {s : r → ZMod 2} :
    s ∈ singleErrorSyndromeFinset HX HZ ↔
      s ≠ 0 ∧ ∃ (q : ι) (p : PauliLabel), pauliLabelSyndrome HX HZ q p = s := by
  simp only [singleErrorSyndromeFinset, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
    true_and, Prod.exists]

/-- Number `κ(H_xyz)` of distinct nonzero single-qubit error syndromes. -/
@[nolint defsWithUnderscore]
def distinctSingleSyndromeCount [Fintype r] [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) : ℕ :=
  (singleErrorSyndromeFinset HX HZ).card

theorem distinctSingleSyndromeCount_def [Fintype r] [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) :
    distinctSingleSyndromeCount HX HZ = (singleErrorSyndromeFinset HX HZ).card := by rfl

/-- Number `S_u = 2^|r| - 1 - κ(H_xyz)` of unused nonzero syndromes. -/
@[nolint defsWithUnderscore]
def unusedSyndromeCount [Fintype r] [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) : ℕ :=
  2 ^ Fintype.card r - 1 - distinctSingleSyndromeCount HX HZ

theorem unusedSyndromeCount_def [Fintype r] [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) :
    unusedSyndromeCount HX HZ =
      2 ^ Fintype.card r - 1 - distinctSingleSyndromeCount HX HZ := by rfl

theorem distinctSingleSyndromeCount_le [Fintype r] [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) :
    distinctSingleSyndromeCount HX HZ ≤ 2 ^ Fintype.card r - 1 := by
  classical
  rw [distinctSingleSyndromeCount]
  have hsub : singleErrorSyndromeFinset HX HZ ⊆ Finset.univ.erase (0 : r → ZMod 2) := fun s hs ↦
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hs).1, Finset.mem_univ _⟩
  calc (singleErrorSyndromeFinset HX HZ).card
      ≤ (Finset.univ.erase (0 : r → ZMod 2)).card := Finset.card_le_card hsub
    _ = 2 ^ Fintype.card r - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
          ZMod.card]

theorem distinctSingleSyndromeCount_add_unusedSyndromeCount
    [Fintype r] [Fintype ι] [DecidableEq ι] (HX HZ : Matrix r ι (ZMod 2)) :
    distinctSingleSyndromeCount HX HZ + unusedSyndromeCount HX HZ = 2 ^ Fintype.card r - 1 := by
  rw [unusedSyndromeCount]
  have h := distinctSingleSyndromeCount_le HX HZ
  omega

/-- Single-qubit error set `E_1 = {I, X_i, Y_i, Z_i}` on data qubits (`revised4_arxiv.tex:418`). -/
@[nolint defsWithUnderscore]
def e1ErrorSet (ι : Type*) [Fintype ι] : Set ((ι → ZMod 2) × (ι → ZMod 2)) :=
  { e | pauliSymplecticWeight e.1 e.2 ≤ 1 }

@[simp] theorem mem_e1ErrorSet_iff {ι : Type*} [Fintype ι]
    {e : (ι → ZMod 2) × (ι → ZMod 2)} :
    e ∈ e1ErrorSet ι ↔ pauliSymplecticWeight e.1 e.2 ≤ 1 := Iff.rfl

theorem zero_mem_e1ErrorSet {ι : Type*} [Fintype ι] :
    (0 : (ι → ZMod 2) × (ι → ZMod 2)) ∈ e1ErrorSet ι := by
  simp

/-- Finset `Σ_1 = {s(E) : E ∈ E_1}` including the zero syndrome (`revised4_arxiv.tex:422`). -/
@[nolint defsWithUnderscore]
def sigma1Finset [Fintype r] [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) : Finset (r → ZMod 2) :=
  insert 0 (singleErrorSyndromeFinset HX HZ)

theorem mem_sigma1Finset_iff [Fintype r] [Fintype ι] [DecidableEq ι]
    {HX HZ : Matrix r ι (ZMod 2)} {s : r → ZMod 2} :
    s ∈ sigma1Finset HX HZ ↔
      ∃ e ∈ e1ErrorSet ι, checkPairSyndrome HX HZ e.1 e.2 = s := by
  rw [sigma1Finset, Finset.mem_insert, mem_singleErrorSyndromeFinset_iff]
  constructor
  · rintro (rfl | ⟨_, q, p, rfl⟩)
    · exact ⟨0, zero_mem_e1ErrorSet, checkPairSyndrome_zero HX HZ⟩
    · exact ⟨pauliLabelPair q p,
        by rw [mem_e1ErrorSet_iff, pauliSymplecticWeight_pauliLabelPair], rfl⟩
  · rintro ⟨e, he, rfl⟩
    rw [mem_e1ErrorSet_iff, pauliSymplecticWeight_le_one_iff] at he
    rcases he with ⟨h1, h2⟩ | ⟨q, p, hqp⟩
    · exact Or.inl (by simp [h1, h2])
    · by_cases hs : checkPairSyndrome HX HZ e.1 e.2 = 0
      · exact Or.inl hs
      · right; refine ⟨hs, q, p, ?_⟩
        rw [pauliLabelSyndrome_def, ← hqp]

theorem card_sigma1Finset [Fintype r] [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) :
    (sigma1Finset HX HZ).card = 1 + distinctSingleSyndromeCount HX HZ := by
  rw [sigma1Finset, Finset.card_insert_of_notMem, distinctSingleSyndromeCount_def, add_comm]
  intro hmem
  exact (Finset.mem_erase.mp hmem).1 rfl

/-- Free syndrome count `N_free(C) = 2^{n-k} - |Σ_1|` (`revised4_arxiv.tex:426`, Eq. 1). -/
@[nolint defsWithUnderscore]
def nFreeSyndromes [Fintype r] [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) : ℕ :=
  2 ^ Fintype.card r - (sigma1Finset HX HZ).card

theorem nFreeSyndromes_def [Fintype r] [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) :
    nFreeSyndromes HX HZ = 2 ^ Fintype.card r - (sigma1Finset HX HZ).card := by rfl

theorem nFreeSyndromes_eq_unusedSyndromeCount [Fintype r] [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) :
    nFreeSyndromes HX HZ = unusedSyndromeCount HX HZ := by
  rw [nFreeSyndromes_def, card_sigma1Finset, unusedSyndromeCount_def]
  omega

end ModifiedCheck

/-! ### 3. Ordered Pauli Sequences and Hook Errors -/

section HookErrors

/-- Ordered sequence of single-qubit Pauli factors `(site, label)` forming a generator. -/
@[nolint defsWithUnderscore]
abbrev PauliSeq (ι : Type*) : Type _ := List (ι × PauliLabel)

/-- A `PauliSeq` is valid if all qubit positions in the sequence are pairwise distinct. -/
@[nolint defsWithUnderscore]
def IsValidPauliSeq {ι : Type*} (seq : PauliSeq ι) : Prop :=
  (seq.map Prod.fst).Nodup

theorem isValidPauliSeq_def {ι : Type*} (seq : PauliSeq ι) :
    IsValidPauliSeq seq ↔ (seq.map Prod.fst).Nodup := Iff.rfl

/-- `X`-support vector of an ordered Pauli sequence. -/
@[nolint defsWithUnderscore]
def seqX {ι : Type*} [DecidableEq ι] (seq : PauliSeq ι) : ι → ZMod 2 :=
  (seq.map fun qp ↦ Pi.single qp.1 qp.2.xBit).sum

/-- `Z`-support vector of an ordered Pauli sequence. -/
@[nolint defsWithUnderscore]
def seqZ {ι : Type*} [DecidableEq ι] (seq : PauliSeq ι) : ι → ZMod 2 :=
  (seq.map fun qp ↦ Pi.single qp.1 qp.2.zBit).sum

/-- Symplectic binary pair `(seqX seq, seqZ seq)` of an ordered Pauli sequence. -/
@[nolint defsWithUnderscore]
def seqPair {ι : Type*} [DecidableEq ι] (seq : PauliSeq ι) : (ι → ZMod 2) × (ι → ZMod 2) :=
  (seqX seq, seqZ seq)

theorem seqPair_def {ι : Type*} [DecidableEq ι] (seq : PauliSeq ι) :
    seqPair seq = (seqX seq, seqZ seq) := by rfl

@[simp] theorem seqPair_fst {ι : Type*} [DecidableEq ι] (seq : PauliSeq ι) :
    (seqPair seq).1 = seqX seq := by rfl

@[simp] theorem seqPair_snd {ι : Type*} [DecidableEq ι] (seq : PauliSeq ι) :
    (seqPair seq).2 = seqZ seq := by rfl

@[simp] theorem seqX_nil {ι : Type*} [DecidableEq ι] : seqX ([] : PauliSeq ι) = 0 := by rfl
@[simp] theorem seqZ_nil {ι : Type*} [DecidableEq ι] : seqZ ([] : PauliSeq ι) = 0 := by rfl
@[simp] theorem seqPair_nil {ι : Type*} [DecidableEq ι] :
    seqPair ([] : PauliSeq ι) = 0 := by rfl

@[simp] theorem seqX_cons {ι : Type*} [DecidableEq ι] (qp : ι × PauliLabel) (seq : PauliSeq ι) :
    seqX (qp :: seq) = Pi.single qp.1 qp.2.xBit + seqX seq := by rfl

@[simp] theorem seqZ_cons {ι : Type*} [DecidableEq ι] (qp : ι × PauliLabel) (seq : PauliSeq ι) :
    seqZ (qp :: seq) = Pi.single qp.1 qp.2.zBit + seqZ seq := by rfl

@[simp] theorem seqPair_cons {ι : Type*} [DecidableEq ι] (qp : ι × PauliLabel)
    (seq : PauliSeq ι) :
    seqPair (qp :: seq) = pauliLabelPair qp.1 qp.2 + seqPair seq := by rfl

@[simp] theorem seqX_append {ι : Type*} [DecidableEq ι] (s₁ s₂ : PauliSeq ι) :
    seqX (s₁ ++ s₂) = seqX s₁ + seqX s₂ := by
  simp [seqX, List.map_append, List.sum_append]

@[simp] theorem seqZ_append {ι : Type*} [DecidableEq ι] (s₁ s₂ : PauliSeq ι) :
    seqZ (s₁ ++ s₂) = seqZ s₁ + seqZ s₂ := by
  simp [seqZ, List.map_append, List.sum_append]

@[simp] theorem seqPair_append {ι : Type*} [DecidableEq ι] (s₁ s₂ : PauliSeq ι) :
    seqPair (s₁ ++ s₂) = seqPair s₁ + seqPair s₂ := by
  simp [seqPair, Prod.mk_add_mk]

theorem seqPair_take_add_drop {ι : Type*} [DecidableEq ι] (seq : PauliSeq ι) (k : ℕ) :
    seqPair (seq.take k) + seqPair (seq.drop k) = seqPair seq := by
  rw [← seqPair_append, List.take_append_drop]

theorem seqX_eq_zero_of_notMem {ι : Type*} [DecidableEq ι] {seq : PauliSeq ι} {q : ι}
    (hq : q ∉ seq.map Prod.fst) : seqX seq q = 0 := by
  induction seq with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hq
    simp [seqX_cons, Pi.single_eq_of_ne hq.1, ih hq.2]

theorem seqZ_eq_zero_of_notMem {ι : Type*} [DecidableEq ι] {seq : PauliSeq ι} {q : ι}
    (hq : q ∉ seq.map Prod.fst) : seqZ seq q = 0 := by
  induction seq with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hq
    simp [seqZ_cons, Pi.single_eq_of_ne hq.1, ih hq.2]

private lemma seqX_or_seqZ_ne_zero_of_mem_map_fst {ι : Type*} [DecidableEq ι]
    {seq : PauliSeq ι} (hval : (seq.map Prod.fst).Nodup) {q : ι}
    (hmem : q ∈ seq.map Prod.fst) : seqX seq q ≠ 0 ∨ seqZ seq q ≠ 0 := by
  induction seq with
  | nil => simp at hmem
  | cons a t ih =>
    rw [List.map_cons, List.nodup_cons] at hval
    rw [List.map_cons, List.mem_cons] at hmem
    rcases hmem with rfl | ht
    · have hx0 := seqX_eq_zero_of_notMem hval.1
      have hz0 := seqZ_eq_zero_of_notMem hval.1
      simpa [seqX_cons, seqZ_cons, hx0, hz0] using a.2.xBit_or_zBit_ne_zero
    · have hne : q ≠ a.1 := fun heq ↦ hval.1 (heq ▸ ht)
      simpa [seqX_cons, seqZ_cons, Pi.single_eq_of_ne hne] using ih hval.2 ht

theorem pauliSymplecticWeight_seqPair_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (seq : PauliSeq ι) : pauliSymplecticWeight (seqX seq) (seqZ seq) ≤ seq.length := by
  rw [pauliSymplecticWeight_def]
  have hsub : (Finset.univ.filter fun q : ι ↦ seqX seq q ≠ 0 ∨ seqZ seq q ≠ 0) ⊆
      (seq.map Prod.fst).toFinset := by
    intro q hq
    rw [Finset.mem_filter] at hq
    rw [List.mem_toFinset]
    by_contra hnot
    simp [seqX_eq_zero_of_notMem hnot, seqZ_eq_zero_of_notMem hnot] at hq
  calc (Finset.univ.filter fun q : ι ↦ seqX seq q ≠ 0 ∨ seqZ seq q ≠ 0).card
      ≤ (seq.map Prod.fst).toFinset.card := Finset.card_le_card hsub
    _ ≤ (seq.map Prod.fst).length := List.toFinset_card_le _
    _ = seq.length := List.length_map _

theorem pauliSymplecticWeight_seqPair_of_valid {ι : Type*} [Fintype ι] [DecidableEq ι]
    {seq : PauliSeq ι} (hval : IsValidPauliSeq seq) :
    pauliSymplecticWeight (seqX seq) (seqZ seq) = seq.length := by
  rw [isValidPauliSeq_def] at hval
  rw [pauliSymplecticWeight_def]
  have hsub : (Finset.univ.filter fun q : ι ↦ seqX seq q ≠ 0 ∨ seqZ seq q ≠ 0) =
      (seq.map Prod.fst).toFinset := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset]
    constructor
    · intro hq
      by_contra hnot
      simp [seqX_eq_zero_of_notMem hnot, seqZ_eq_zero_of_notMem hnot] at hq
    · exact seqX_or_seqZ_ne_zero_of_mem_map_fst hval
  rw [hsub, List.toFinset_card_of_nodup hval, List.length_map]

theorem isValidPauliSeq_drop {ι : Type*} {seq : PauliSeq ι}
    (h : IsValidPauliSeq seq) (k : ℕ) : IsValidPauliSeq (seq.drop k) := by
  rw [isValidPauliSeq_def, List.map_drop]
  exact h.sublist (List.drop_sublist k _)

/-- Single-qubit ancilla hook error `ρ_g(a_i)` from an `X` fault before gate `i` (`0`-indexed),
propagating through gates `i, ..., seq.length - 1`. -/
@[nolint defsWithUnderscore]
def ancillaHookError {ι : Type*} [DecidableEq ι] (seq : PauliSeq ι) (i : ℕ) :
    (ι → ZMod 2) × (ι → ZMod 2) :=
  seqPair (seq.drop i)

theorem ancillaHookError_def {ι : Type*} [DecidableEq ι] (seq : PauliSeq ι) (i : ℕ) :
    ancillaHookError seq i = seqPair (seq.drop i) := by rfl

@[simp] theorem ancillaHookError_zero {ι : Type*} [DecidableEq ι] (seq : PauliSeq ι) :
    ancillaHookError seq 0 = seqPair seq := by
  simp [ancillaHookError]

theorem ancillaHookError_one_add_first {ι : Type*} [DecidableEq ι] {seq : PauliSeq ι}
    (hne : seq ≠ []) :
    ancillaHookError seq 1 + seqPair seq = pauliLabelPair (seq.head hne).1 (seq.head hne).2 := by
  cases seq with
  | nil => exact absurd rfl hne
  | cons a t =>
    simp only [ancillaHookError_def, List.drop_succ_cons, List.drop_zero, seqPair_cons,
      List.head_cons]
    ext q
    · simp only [Prod.fst_add, Pi.add_apply, pauliLabelPair_fst]
      rw [add_left_comm, CharTwo.add_self_eq_zero ((seqPair t).1 q), add_zero]
    · simp only [Prod.snd_add, Pi.add_apply, pauliLabelPair_snd]
      rw [add_left_comm, CharTwo.add_self_eq_zero ((seqPair t).2 q), add_zero]

theorem ancillaHookError_last {ι : Type*} [DecidableEq ι] {seq : PauliSeq ι}
    (hpos : 0 < seq.length) :
    ancillaHookError seq (seq.length - 1) =
      pauliLabelPair (seq[seq.length - 1]).1 (seq[seq.length - 1]).2 := by
  have hlt : seq.length - 1 < seq.length := Nat.sub_lt hpos Nat.one_pos
  rw [ancillaHookError_def, List.drop_eq_getElem_cons hlt,
    show seq.length - 1 + 1 = seq.length by omega, List.drop_length]
  ext q <;> simp [seqPair, seqX, seqZ]

/-- Error `e` is uncorrectable by a distance-3 code if `wt(e) > 1` and `wt(e · s) > 1` for every
stabilizer `s` (`revised4_arxiv.tex:446`, Eq. 3 at `448-450`). -/
@[nolint defsWithUnderscore]
def isUncorrectableError {r ι : Type*} [Fintype ι] (HX HZ : Matrix r ι (ZMod 2))
    (e : (ι → ZMod 2) × (ι → ZMod 2)) : Prop :=
  1 < pauliSymplecticWeight e.1 e.2 ∧
    ∀ s ∈ checkRowSpace HX HZ, 1 < pauliSymplecticWeight (e.1 + s.1) (e.2 + s.2)

theorem isUncorrectableError_def {r ι : Type*} [Fintype ι] (HX HZ : Matrix r ι (ZMod 2))
    (e : (ι → ZMod 2) × (ι → ZMod 2)) :
    isUncorrectableError HX HZ e ↔
      1 < pauliSymplecticWeight e.1 e.2 ∧
        ∀ s ∈ checkRowSpace HX HZ, 1 < pauliSymplecticWeight (e.1 + s.1) (e.2 + s.2) := Iff.rfl

/-- Finset `U_g` of uncorrectable single-qubit ancilla hook errors of generator `seq`. -/
@[nolint defsWithUnderscore]
noncomputable def uncorrectableAncillaHooks {r ι : Type*} [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) (seq : PauliSeq ι) : Finset ((ι → ZMod 2) × (ι → ZMod 2)) := by
  classical
  exact ((Finset.range seq.length).image (ancillaHookError seq)).filter
    (isUncorrectableError HX HZ)

theorem mem_uncorrectableAncillaHooks_iff {r ι : Type*} [Fintype ι] [DecidableEq ι]
    {HX HZ : Matrix r ι (ZMod 2)} {seq : PauliSeq ι} {e : (ι → ZMod 2) × (ι → ZMod 2)} :
    e ∈ uncorrectableAncillaHooks HX HZ seq ↔
      (∃ i < seq.length, ancillaHookError seq i = e) ∧ isUncorrectableError HX HZ e := by
  classical
  simp [uncorrectableAncillaHooks, Finset.mem_filter, Finset.mem_image, Finset.mem_range]

/-- Two-qubit gate fault error right after gate `i`: single-qubit error `qOp` on site `seq[i].1`
together with ancilla-propagated suffix `seq.drop (i + 1)`. -/
@[nolint defsWithUnderscore]
def twoQubitGateError {ι : Type*} [DecidableEq ι] (seq : PauliSeq ι) (i : ℕ)
    (qOp : Option PauliLabel) : (ι → ZMod 2) × (ι → ZMod 2) :=
  (match seq[i]? with
   | none => 0
   | some qp => Option.elim qOp 0 (pauliLabelPair qp.1)) + seqPair (seq.drop (i + 1))

theorem twoQubitGateError_def {ι : Type*} [DecidableEq ι] (seq : PauliSeq ι) (i : ℕ)
    (qOp : Option PauliLabel) :
    twoQubitGateError seq i qOp =
      (match seq[i]? with
       | none => 0
       | some qp => Option.elim qOp 0 (pauliLabelPair qp.1)) + seqPair (seq.drop (i + 1)) := by rfl

theorem twoQubitGateError_of_lt {ι : Type*} [DecidableEq ι] {seq : PauliSeq ι} {i : ℕ}
    (hi : i < seq.length) (qOp : Option PauliLabel) :
    twoQubitGateError seq i qOp =
      Option.elim qOp 0 (pauliLabelPair (seq[i]).1) + seqPair (seq.drop (i + 1)) := by
  simp [twoQubitGateError, List.getElem?_eq_getElem hi]

private lemma pauliLabelPair_add_pauliLabelPair {ι : Type*} [DecidableEq ι]
    (q : ι) (p₁ p₂ : PauliLabel) :
    ∃ rOp : Option PauliLabel,
      pauliLabelPair q p₁ + pauliLabelPair q p₂ = Option.elim rOp 0 (pauliLabelPair q) := by
  have hsum : ∀ x₁ x₂ z₁ z₂ : ZMod 2,
      ((Pi.single q x₁, Pi.single q z₁) : (ι → ZMod 2) × (ι → ZMod 2)) +
        (Pi.single q x₂, Pi.single q z₂) =
        (Pi.single q (x₁ + x₂), Pi.single q (z₁ + z₂)) := fun x₁ x₂ z₁ z₂ ↦
    Prod.ext (funext fun j ↦ by by_cases hj : j = q <;> simp [hj])
      (funext fun j ↦ by by_cases hj : j = q <;> simp [hj])
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  cases p₁ <;> cases p₂
  · exact ⟨none, by simpa [pauliLabelPair, h11] using hsum 1 1 0 0⟩
  · exact ⟨some .Y, by simp [pauliLabelPair]⟩
  · exact ⟨some .Z, by simpa [pauliLabelPair, h11] using hsum 1 1 0 1⟩
  · exact ⟨some .Y, by simp [pauliLabelPair]⟩
  · exact ⟨none, by simpa [pauliLabelPair, h11] using hsum 0 0 1 1⟩
  · exact ⟨some .X, by simpa [pauliLabelPair, h11] using hsum 0 1 1 1⟩
  · exact ⟨some .Z, by simpa [pauliLabelPair, h11] using hsum 1 1 1 0⟩
  · exact ⟨some .X, by simpa [pauliLabelPair, h11] using hsum 1 0 1 1⟩
  · exact ⟨none, by simpa [pauliLabelPair, h11] using hsum 1 1 1 1⟩

/-- Any two-qubit fault *before* gate `i` (`qOp` on site `i` plus propagation through `i..`) equals
an *after*-gate fault at `i` with updated data Pauli `qOp'`. -/
theorem exists_twoQubitGateError_before {ι : Type*} [DecidableEq ι] {seq : PauliSeq ι} {i : ℕ}
    (hi : i < seq.length) (qOp : Option PauliLabel) :
    ∃ qOp' : Option PauliLabel,
      Option.elim qOp 0 (pauliLabelPair (seq[i]).1) + seqPair (seq.drop i) =
        twoQubitGateError seq i qOp' := by
  rw [List.drop_eq_getElem_cons hi, seqPair_cons]
  have hsingle : ∃ qOp' : Option PauliLabel,
      Option.elim qOp 0 (pauliLabelPair (seq[i]).1) + pauliLabelPair (seq[i]).1 (seq[i]).2 =
        Option.elim qOp' 0 (pauliLabelPair (seq[i]).1) := by
    cases qOp with
    | none => exact ⟨some (seq[i]).2, by simp⟩
    | some q => exact pauliLabelPair_add_pauliLabelPair (seq[i]).1 q (seq[i]).2
  obtain ⟨qOp', hq'⟩ := hsingle
  refine ⟨qOp', ?_⟩
  rw [twoQubitGateError_of_lt hi, ← hq', add_assoc]

/-- Finset `U_g^(2q)` of uncorrectable two-qubit gate hook errors of generator `seq`. -/
@[nolint defsWithUnderscore]
noncomputable def uncorrectableTwoQubitHooks {r ι : Type*} [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) (seq : PauliSeq ι) : Finset ((ι → ZMod 2) × (ι → ZMod 2)) := by
  classical
  exact ((Finset.range seq.length).biUnion fun i ↦
    (Finset.univ : Finset (Option PauliLabel)).image fun qOp ↦
      twoQubitGateError seq i qOp).filter (isUncorrectableError HX HZ)

theorem mem_uncorrectableTwoQubitHooks_iff {r ι : Type*} [Fintype ι] [DecidableEq ι]
    {HX HZ : Matrix r ι (ZMod 2)} {seq : PauliSeq ι} {e : (ι → ZMod 2) × (ι → ZMod 2)} :
    e ∈ uncorrectableTwoQubitHooks HX HZ seq ↔
      (∃ i < seq.length, ∃ qOp : Option PauliLabel, twoQubitGateError seq i qOp = e) ∧
        isUncorrectableError HX HZ e := by
  classical
  simp [uncorrectableTwoQubitHooks, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_range]

end HookErrors

/-! ### 4. Lookup-Table Decoders and Fault-Tolerance Predicates -/

section FaultTolerance

variable {r ι : Type*} [Fintype ι]

/-- A lookup table `D : (r → ZMod 2) → (ι → ZMod 2) × (ι → ZMod 2)` corrects error set `E`
modulo `checkRowSpace HX HZ` if `D 0 = 0` and `e + D (syn e) ∈ checkRowSpace HX HZ` for every
`e ∈ E`. -/
@[nolint defsWithUnderscore]
def HasLookupTableDecoder (HX HZ : Matrix r ι (ZMod 2))
    (E : Set ((ι → ZMod 2) × (ι → ZMod 2))) : Prop :=
  ∃ D : (r → ZMod 2) → (ι → ZMod 2) × (ι → ZMod 2),
    D 0 = 0 ∧ ∀ e ∈ E, e + D (checkPairSyndrome HX HZ e.1 e.2) ∈ checkRowSpace HX HZ

theorem hasLookupTableDecoder_def (HX HZ : Matrix r ι (ZMod 2))
    (E : Set ((ι → ZMod 2) × (ι → ZMod 2))) :
    HasLookupTableDecoder HX HZ E ↔
      ∃ D : (r → ZMod 2) → (ι → ZMod 2) × (ι → ZMod 2),
        D 0 = 0 ∧ ∀ e ∈ E, e + D (checkPairSyndrome HX HZ e.1 e.2) ∈ checkRowSpace HX HZ :=
  Iff.rfl

theorem hasLookupTableDecoder_iff {HX HZ : Matrix r ι (ZMod 2)}
    {E : Set ((ι → ZMod 2) × (ι → ZMod 2))} :
    HasLookupTableDecoder HX HZ E ↔
      (∀ e ∈ E, checkPairSyndrome HX HZ e.1 e.2 = 0 → e ∈ checkRowSpace HX HZ) ∧
      (∀ e₁ ∈ E, ∀ e₂ ∈ E,
        checkPairSyndrome HX HZ e₁.1 e₁.2 = checkPairSyndrome HX HZ e₂.1 e₂.2 →
          e₁ + e₂ ∈ checkRowSpace HX HZ) := by
  classical
  constructor
  · rintro ⟨D, hD0, hDE⟩
    refine ⟨fun e he hsyn ↦ ?_, fun e₁ h1 e₂ h2 hsyn ↦ ?_⟩
    · have hc := hDE e he
      rw [hsyn, hD0, add_zero] at hc
      exact hc
    · have h1c := hDE e₁ h1
      have h2c := hDE e₂ h2
      rw [hsyn] at h1c
      have hsum := Submodule.add_mem _ h1c h2c
      have heq : (e₁ + D (checkPairSyndrome HX HZ e₂.1 e₂.2)) +
          (e₂ + D (checkPairSyndrome HX HZ e₂.1 e₂.2)) = e₁ + e₂ := by
        ext q
        · simp only [Prod.fst_add, Pi.add_apply]
          have hd := CharTwo.add_self_eq_zero ((D (checkPairSyndrome HX HZ e₂.1 e₂.2)).1 q)
          calc e₁.1 q + (D _).1 q + (e₂.1 q + (D _).1 q)
              = e₁.1 q + e₂.1 q + ((D _).1 q + (D _).1 q) := by ring
            _ = e₁.1 q + e₂.1 q := by rw [hd, add_zero]
        · simp only [Prod.snd_add, Pi.add_apply]
          have hd := CharTwo.add_self_eq_zero ((D (checkPairSyndrome HX HZ e₂.1 e₂.2)).2 q)
          calc e₁.2 q + (D _).2 q + (e₂.2 q + (D _).2 q)
              = e₁.2 q + e₂.2 q + ((D _).2 q + (D _).2 q) := by ring
            _ = e₁.2 q + e₂.2 q := by rw [hd, add_zero]
      rwa [heq] at hsum
  · rintro ⟨hzero, hpair⟩
    let D : (r → ZMod 2) → (ι → ZMod 2) × (ι → ZMod 2) := fun σ ↦
      if h : σ ≠ 0 ∧ ∃ e ∈ E, checkPairSyndrome HX HZ e.1 e.2 = σ then h.2.choose else 0
    refine ⟨D, by simp [D], fun e he ↦ ?_⟩
    by_cases hσ : checkPairSyndrome HX HZ e.1 e.2 = 0
    · have hD : D (checkPairSyndrome HX HZ e.1 e.2) = 0 := by simp [D, hσ]
      rw [hD, add_zero]
      exact hzero e he hσ
    · have hex : checkPairSyndrome HX HZ e.1 e.2 ≠ 0 ∧
          ∃ e' ∈ E, checkPairSyndrome HX HZ e'.1 e'.2 = checkPairSyndrome HX HZ e.1 e.2 :=
        ⟨hσ, e, he, rfl⟩
      have hD : D (checkPairSyndrome HX HZ e.1 e.2) = hex.2.choose := by
        dsimp only [D]
        exact dite_eq_left hex
      rw [hD]
      exact hpair e he hex.2.choose hex.2.choose_spec.1 hex.2.choose_spec.2.symm

end FaultTolerance

section FaultToleranceDecidable

variable {r ι : Type*} [DecidableEq ι]

/-- Predicate asserting that `seqs` gives valid ordered Pauli sequences matching the rows of
`(HX, HZ)`. -/
@[nolint defsWithUnderscore]
def IsOrderedBasis (HX HZ : Matrix r ι (ZMod 2)) (seqs : r → PauliSeq ι) : Prop :=
  ∀ i : r, IsValidPauliSeq (seqs i) ∧ seqPair (seqs i) = (HX.row i, HZ.row i)

theorem isOrderedBasis_def (HX HZ : Matrix r ι (ZMod 2)) (seqs : r → PauliSeq ι) :
    IsOrderedBasis HX HZ seqs ↔
      ∀ i : r, IsValidPauliSeq (seqs i) ∧ seqPair (seqs i) = (HX.row i, HZ.row i) := Iff.rfl

/-- Set of all single-qubit ancilla hook errors generated by `seqs`. -/
@[nolint defsWithUnderscore]
def oneQubitAncillaErrorSet (seqs : r → PauliSeq ι) : Set ((ι → ZMod 2) × (ι → ZMod 2)) :=
  { e | ∃ i : r, ∃ k < (seqs i).length, e = ancillaHookError (seqs i) k }

theorem oneQubitAncillaErrorSet_def (seqs : r → PauliSeq ι) :
    oneQubitAncillaErrorSet seqs =
      { e | ∃ i : r, ∃ k < (seqs i).length, e = ancillaHookError (seqs i) k } := by rfl

/-- Set of all two-qubit gate hook errors generated by `seqs`. -/
@[nolint defsWithUnderscore]
def twoQubitGateErrorSet (seqs : r → PauliSeq ι) : Set ((ι → ZMod 2) × (ι → ZMod 2)) :=
  { e | ∃ (i : r) (k : ℕ) (hk : k < (seqs i).length) (qOp : Option PauliLabel),
      e = twoQubitGateError (seqs i) k qOp ∨
        e = Option.elim qOp 0 (pauliLabelPair ((seqs i)[k]'hk).1) }

theorem twoQubitGateErrorSet_def (seqs : r → PauliSeq ι) :
    twoQubitGateErrorSet seqs =
      { e | ∃ (i : r) (k : ℕ) (hk : k < (seqs i).length) (qOp : Option PauliLabel),
          e = twoQubitGateError (seqs i) k qOp ∨
            e = Option.elim qOp 0 (pauliLabelPair ((seqs i)[k]'hk).1) } := by rfl

section
variable [Fintype ι]

/-- Single-qubit ancilla fault tolerance with a lookup-table decoder. -/
@[nolint defsWithUnderscore]
def IsOneQubitAncillaFT (HX HZ : Matrix r ι (ZMod 2)) (seqs : r → PauliSeq ι) : Prop :=
  HasLookupTableDecoder HX HZ
    ({ e | pauliSymplecticWeight e.1 e.2 ≤ 1 } ∪ oneQubitAncillaErrorSet seqs)

theorem isOneQubitAncillaFT_def (HX HZ : Matrix r ι (ZMod 2)) (seqs : r → PauliSeq ι) :
    IsOneQubitAncillaFT HX HZ seqs ↔
      HasLookupTableDecoder HX HZ
        ({ e | pauliSymplecticWeight e.1 e.2 ≤ 1 } ∪ oneQubitAncillaErrorSet seqs) := Iff.rfl

/-- Two-qubit gate fault tolerance with a lookup-table decoder. -/
@[nolint defsWithUnderscore]
def IsTwoQubitGateFT (HX HZ : Matrix r ι (ZMod 2)) (seqs : r → PauliSeq ι) : Prop :=
  HasLookupTableDecoder HX HZ
    ({ e | pauliSymplecticWeight e.1 e.2 ≤ 1 } ∪ twoQubitGateErrorSet seqs)

theorem isTwoQubitGateFT_def (HX HZ : Matrix r ι (ZMod 2)) (seqs : r → PauliSeq ι) :
    IsTwoQubitGateFT HX HZ seqs ↔
      HasLookupTableDecoder HX HZ
        ({ e | pauliSymplecticWeight e.1 e.2 ≤ 1 } ∪ twoQubitGateErrorSet seqs) := Iff.rfl

end

end FaultToleranceDecidable

section ValidErrorSetTheory

variable {r ι : Type*} [Fintype ι]

/-- `Valid_S(E) = 1` (`revised4_arxiv.tex:397-408`): any two errors in `E` with the same syndrome
differ by an element of `checkRowSpace HX HZ` (are stabilizer-equivalent). -/
@[nolint defsWithUnderscore]
def ValidErrorSet (HX HZ : Matrix r ι (ZMod 2))
    (E : Set ((ι → ZMod 2) × (ι → ZMod 2))) : Prop :=
  ∀ e₁ ∈ E, ∀ e₂ ∈ E,
    checkPairSyndrome HX HZ e₁.1 e₁.2 = checkPairSyndrome HX HZ e₂.1 e₂.2 →
      e₁ + e₂ ∈ checkRowSpace HX HZ

theorem validErrorSet_def (HX HZ : Matrix r ι (ZMod 2))
    (E : Set ((ι → ZMod 2) × (ι → ZMod 2))) :
    ValidErrorSet HX HZ E ↔
      ∀ e₁ ∈ E, ∀ e₂ ∈ E,
        checkPairSyndrome HX HZ e₁.1 e₁.2 = checkPairSyndrome HX HZ e₂.1 e₂.2 →
          e₁ + e₂ ∈ checkRowSpace HX HZ := Iff.rfl

theorem ValidErrorSet.mono {HX HZ : Matrix r ι (ZMod 2)}
    {E₁ E₂ : Set ((ι → ZMod 2) × (ι → ZMod 2))} (hsub : E₁ ⊆ E₂)
    (hvalid : ValidErrorSet HX HZ E₂) : ValidErrorSet HX HZ E₁ :=
  fun e₁ h1 e₂ h2 hsyn ↦ hvalid e₁ (hsub h1) e₂ (hsub h2) hsyn

theorem hasLookupTableDecoder_iff_validErrorSet {HX HZ : Matrix r ι (ZMod 2)}
    {E : Set ((ι → ZMod 2) × (ι → ZMod 2))} (h0 : (0 : (ι → ZMod 2) × (ι → ZMod 2)) ∈ E) :
    HasLookupTableDecoder HX HZ E ↔ ValidErrorSet HX HZ E := by
  rw [hasLookupTableDecoder_iff, validErrorSet_def]
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨fun e he hsyn ↦ ?_, h⟩
    have hsum := h e he 0 h0 (by simpa [checkPairSyndrome_zero] using hsyn)
    simpa using hsum

/-- Exact bare-ancilla fault-tolerance condition (`def:general-bac`, `revised4_arxiv.tex:401-404`):
`0 ∈ F` (the trivial error is in the fault set `F` containing `E_1`) and every equal-syndrome pair
in `F` is stabilizer-equivalent (`Valid_S(F) = 1`, equivalently every stabilizer-inequivalent
transversal subset `B ⊆ F` has pairwise distinct nonzero syndromes modulo `S`). -/
@[nolint defsWithUnderscore]
def IsBACFaultTolerant (HX HZ : Matrix r ι (ZMod 2))
    (F : Set ((ι → ZMod 2) × (ι → ZMod 2))) : Prop :=
  (0 : (ι → ZMod 2) × (ι → ZMod 2)) ∈ F ∧ ValidErrorSet HX HZ F

theorem isBACFaultTolerant_def (HX HZ : Matrix r ι (ZMod 2))
    (F : Set ((ι → ZMod 2) × (ι → ZMod 2))) :
    IsBACFaultTolerant HX HZ F ↔
      (0 : (ι → ZMod 2) × (ι → ZMod 2)) ∈ F ∧ ValidErrorSet HX HZ F := Iff.rfl

theorem isBACFaultTolerant_iff_hasLookupTableDecoder {HX HZ : Matrix r ι (ZMod 2)}
    {F : Set ((ι → ZMod 2) × (ι → ZMod 2))} (h0 : (0 : (ι → ZMod 2) × (ι → ZMod 2)) ∈ F) :
    IsBACFaultTolerant HX HZ F ↔ HasLookupTableDecoder HX HZ F := by
  rw [isBACFaultTolerant_def, hasLookupTableDecoder_iff_validErrorSet h0]
  exact and_iff_right h0

theorem isBACFaultTolerant_iff_transversal {HX HZ : Matrix r ι (ZMod 2)}
    {F : Set ((ι → ZMod 2) × (ι → ZMod 2))} (h0 : (0 : (ι → ZMod 2) × (ι → ZMod 2)) ∈ F) :
    IsBACFaultTolerant HX HZ F ↔
      ∀ B ⊆ F,
        (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → b₁ + b₂ ∉ checkRowSpace HX HZ) →
        (∀ b₁ ∈ B, ∀ b₂ ∈ B,
          checkPairSyndrome HX HZ b₁.1 b₁.2 = checkPairSyndrome HX HZ b₂.1 b₂.2 → b₁ = b₂) ∧
        (∀ b ∈ B, checkPairSyndrome HX HZ b.1 b.2 = 0 → b ∈ checkRowSpace HX HZ) := by
  constructor
  · rintro ⟨_, hval⟩ B hBF hneq
    refine ⟨fun b₁ h1 b₂ h2 hsyn ↦ ?_, fun b hb hsyn ↦ ?_⟩
    · by_contra hne
      exact hneq b₁ h1 b₂ h2 hne (hval b₁ (hBF h1) b₂ (hBF h2) hsyn)
    · simpa using hval b (hBF hb) 0 h0 (by simpa [checkPairSyndrome_zero] using hsyn)
  · intro hT
    refine ⟨h0, fun e₁ h1 e₂ h2 hsyn ↦ ?_⟩
    by_cases h12 : e₁ + e₂ ∈ checkRowSpace HX HZ
    · exact h12
    · exfalso
      have hne : e₁ ≠ e₂ := by
        rintro rfl
        apply h12
        have hz : e₁ + e₁ = 0 := Prod.ext (funext fun q ↦ CharTwo.add_self_eq_zero _)
          (funext fun q ↦ CharTwo.add_self_eq_zero _)
        rw [hz]
        exact Submodule.zero_mem _
      have hB : ({e₁, e₂} : Set _) ⊆ F := by
        intro x hx; rcases hx with rfl | rfl <;> assumption
      have huniq := (hT {e₁, e₂} hB ?_).1 e₁ (by simp) e₂ (by simp) hsyn
      · exact hne huniq
      · intro b₁ hb₁ b₂ hb₂ hbne
        rcases hb₁ with rfl | rfl <;> rcases hb₂ with rfl | rfl
        · exact absurd rfl hbne
        · exact h12
        · rw [add_comm]; exact h12
        · exact absurd rfl hbne

theorem isOneQubitAncillaFT_iff_isBACFaultTolerant [DecidableEq ι] (HX HZ : Matrix r ι (ZMod 2))
    (seqs : r → PauliSeq ι) :
    IsOneQubitAncillaFT HX HZ seqs ↔
      IsBACFaultTolerant HX HZ (e1ErrorSet ι ∪ oneQubitAncillaErrorSet seqs) := by
  rw [isOneQubitAncillaFT_def,
    isBACFaultTolerant_iff_hasLookupTableDecoder (Or.inl zero_mem_e1ErrorSet)]
  rfl

theorem isTwoQubitGateFT_iff_isBACFaultTolerant [DecidableEq ι] (HX HZ : Matrix r ι (ZMod 2))
    (seqs : r → PauliSeq ι) :
    IsTwoQubitGateFT HX HZ seqs ↔
      IsBACFaultTolerant HX HZ (e1ErrorSet ι ∪ twoQubitGateErrorSet seqs) := by
  rw [isTwoQubitGateFT_def,
    isBACFaultTolerant_iff_hasLookupTableDecoder (Or.inl zero_mem_e1ErrorSet)]
  rfl

end ValidErrorSetTheory

section PrefixAndInteraction

variable {ι : Type*}

/-- Prefix correlated hook error `E_{t, R} = P_{a_1} ⋯ P_{a_{t-1}} R_{a_t}` (`1`-indexed `t`,
`revised4_arxiv.tex:595-600`, Eq. 5). -/
@[nolint defsWithUnderscore]
def correlatedHookErrorPrefix [DecidableEq ι] (seq : PauliSeq ι) (t : ℕ) (R : PauliLabel) :
    (ι → ZMod 2) × (ι → ZMod 2) :=
  seqPair (seq.take (t - 1)) +
    match seq[t - 1]? with
    | none => 0
    | some qp => pauliLabelPair qp.1 R

theorem correlatedHookErrorPrefix_def [DecidableEq ι] (seq : PauliSeq ι) (t : ℕ) (R : PauliLabel) :
    correlatedHookErrorPrefix seq t R =
      seqPair (seq.take (t - 1)) +
        match seq[t - 1]? with
        | none => 0
        | some qp => pauliLabelPair qp.1 R := by rfl

/-- Effective number of data-ancilla interactions `Q = ∑_g (n_X + 2 n_Y + n_Z)`
(`revised4_arxiv.tex:1922-1925`). -/
@[nolint defsWithUnderscore]
def effectiveInteractionCount {r : Type*} [Fintype r] (seqs : r → PauliSeq ι) : ℕ :=
  ∑ i : r, ((seqs i).map fun qp ↦ match qp.2 with | .X => 1 | .Z => 1 | .Y => 2).sum

theorem effectiveInteractionCount_eq_weight_add_countY {r : Type*} [Fintype r]
    (seqs : r → PauliSeq ι) :
    effectiveInteractionCount seqs =
      ∑ i : r, ((seqs i).length + ((seqs i).countP fun qp ↦ qp.2 == .Y)) := by
  rw [effectiveInteractionCount]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  induction seqs i with
  | nil => rfl
  | cons a t ih =>
    rcases a with ⟨q, p⟩
    cases p <;> simp at ih ⊢ <;> omega

end PrefixAndInteraction

end Papers.arxiv_2501_12072
