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

public import Papers.arxiv_2501_12072.Defs
import Papers.arxiv_2501_12072.PendantPreservation
import Papers.arxiv_2501_12072.BareCodes67

/-!
# Blockwise Composition and Prescribed-`k` Bare-Ancilla Extensions (Section 4.3)

Formalization of Section 4.3 (`subsec:blockwise-composition`, `revised4_arxiv.tex:1100-1251`)
of `arXiv:2501.12072v4` under standard Lean axioms:
1. Blockwise product check matrices `blockwiseHX`, `blockwiseHZ` and interaction ordering
   `blockwiseSeqs` (`eq:blockwise-code-circuit-product`), preserving symplecticity, row
   independence, codespace dimension `2^(k₁ + k₂)`, minimum distance `min d₁ d₂ = 3`, and
   ordered bases.
2. Theorem 11 (`thm:blockwise-bac-composition`): validity of `blockwiseErrorSet`
   (`validErrorSet_blockwise`), preserving `IsBACFaultTolerant`, `IsOneQubitAncillaFT`, and
   `IsTwoQubitGateFT`.
3. Theorem 12 (`thm:prescribed-k-extension`): `prescribed_k_extension_ancillaOnly` and
   `prescribed_k_extension_correlated` for all `k' > k` and `n' ≥ n + n₀ * (k' - k)`.
4. Corollary 13 (`cor:model-specific-seed-bounds`): instantiation with the `[[6,1,3]]` (`M_a`)
   and `[[7,1,3]]` (`M_c`) seed certificates from `BareCodes67`.
5. Two-seed minimum base length `twoSeedMinBaseLength` (`N_{two-seed}(k')`), achievement and
   single-seed comparison bounds, and two-seed constructive extensions `twoSeed_extension_*`.
-/

public section

namespace Papers.arxiv_2501_12072

open QuantumCode _root_.Matrix

/-! ### Private Algebraic and Pauli-Sequence Helpers -/

private lemma zmod2_add_self_zero'' {α : Type*} (x : α → ZMod 2) : x + x = 0 :=
  funext fun _ ↦ CharTwo.add_self_eq_zero _

private lemma zmod2_pair_add_self'' {ι : Type*} (x : (ι → ZMod 2) × (ι → ZMod 2)) :
    x + x = 0 :=
  Prod.ext (zmod2_add_self_zero'' x.1) (zmod2_add_self_zero'' x.2)

private lemma sum_elim_comp {ι₁ ι₂ α : Type*} (f : (ι₁ ⊕ ι₂) → α) :
    Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) = f := by
  ext (x | y) <;> rfl

private lemma symplecticPairing_sum_elim' {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (a₁ b₁ c₁ d₁ : ι₁ → ZMod 2) (a₂ b₂ c₂ d₂ : ι₂ → ZMod 2) :
    symplecticPairing (Sum.elim a₁ a₂) (Sum.elim b₁ b₂) (Sum.elim c₁ c₂) (Sum.elim d₁ d₂) =
      symplecticPairing a₁ b₁ c₁ d₁ + symplecticPairing a₂ b₂ c₂ d₂ := by
  simp only [symplecticPairing_def, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  ring

private lemma pauliLabelPair_inl {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (q : ι₁) (p : PauliLabel) :
    pauliLabelPair (Sum.inl q : ι₁ ⊕ ι₂) p =
      (Sum.elim (pauliLabelPair q p).1 (0 : ι₂ → ZMod 2),
        Sum.elim (pauliLabelPair q p).2 (0 : ι₂ → ZMod 2)) := by
  apply Prod.ext <;> ext (i | j) <;>
    simp [pauliLabelPair_fst, pauliLabelPair_snd, Pi.single_apply]

private lemma pauliLabelPair_inr {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (q : ι₂) (p : PauliLabel) :
    pauliLabelPair (Sum.inr q : ι₁ ⊕ ι₂) p =
      (Sum.elim (0 : ι₁ → ZMod 2) (pauliLabelPair q p).1,
        Sum.elim (0 : ι₁ → ZMod 2) (pauliLabelPair q p).2) := by
  apply Prod.ext <;> ext (i | j) <;>
    simp [pauliLabelPair_fst, pauliLabelPair_snd, Pi.single_apply]

private lemma seqPair_map_inl' {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (seq : PauliSeq ι₁) :
    seqPair (seq.map fun qp ↦ ((Sum.inl qp.1 : ι₁ ⊕ ι₂), qp.2)) =
      (Sum.elim (seqPair seq).1 (0 : ι₂ → ZMod 2),
        Sum.elim (seqPair seq).2 (0 : ι₂ → ZMod 2)) := by
  induction seq with
  | nil => apply Prod.ext <;> ext (i | j) <;> simp
  | cons a t ih =>
    simp only [List.map_cons, seqPair_cons, ih]
    rw [pauliLabelPair_inl]
    apply Prod.ext <;> ext (i | j) <;> simp [Pi.single_apply]

private lemma seqPair_map_inr' {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (seq : PauliSeq ι₂) :
    seqPair (seq.map fun qp ↦ ((Sum.inr qp.1 : ι₁ ⊕ ι₂), qp.2)) =
      (Sum.elim (0 : ι₁ → ZMod 2) (seqPair seq).1,
        Sum.elim (0 : ι₁ → ZMod 2) (seqPair seq).2) := by
  induction seq with
  | nil => apply Prod.ext <;> ext (i | j) <;> simp
  | cons a t ih =>
    simp only [List.map_cons, seqPair_cons, ih]
    rw [pauliLabelPair_inr]
    apply Prod.ext <;> ext (i | j) <;> simp [Pi.single_apply]

private lemma ancillaHookError_map_inl {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (seq : PauliSeq ι₁) (k : ℕ) :
    ancillaHookError (seq.map fun qp ↦ ((Sum.inl qp.1 : ι₁ ⊕ ι₂), qp.2)) k =
      (Sum.elim (ancillaHookError seq k).1 (0 : ι₂ → ZMod 2),
        Sum.elim (ancillaHookError seq k).2 (0 : ι₂ → ZMod 2)) := by
  rw [ancillaHookError_def, ancillaHookError_def, ← List.map_drop, seqPair_map_inl']

private lemma ancillaHookError_map_inr {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (seq : PauliSeq ι₂) (k : ℕ) :
    ancillaHookError (seq.map fun qp ↦ ((Sum.inr qp.1 : ι₁ ⊕ ι₂), qp.2)) k =
      (Sum.elim (0 : ι₁ → ZMod 2) (ancillaHookError seq k).1,
        Sum.elim (0 : ι₁ → ZMod 2) (ancillaHookError seq k).2) := by
  rw [ancillaHookError_def, ancillaHookError_def, ← List.map_drop, seqPair_map_inr']

private lemma twoQubitGateError_map_inl {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (seq : PauliSeq ι₁) (k : ℕ) (qOp : Option PauliLabel) :
    twoQubitGateError (seq.map fun qp ↦ ((Sum.inl qp.1 : ι₁ ⊕ ι₂), qp.2)) k qOp =
      (Sum.elim (twoQubitGateError seq k qOp).1 (0 : ι₂ → ZMod 2),
        Sum.elim (twoQubitGateError seq k qOp).2 (0 : ι₂ → ZMod 2)) := by
  rw [twoQubitGateError_def, twoQubitGateError_def, List.getElem?_map, ← List.map_drop,
    seqPair_map_inl']
  cases seq[k]? with
  | none => apply Prod.ext <;> ext (i | j) <;> simp
  | some qp =>
    cases qOp with
    | none => apply Prod.ext <;> ext (i | j) <;> simp
    | some p =>
      simp only [Option.map_some, Option.elim_some, pauliLabelPair_inl]
      apply Prod.ext <;> ext (i | j) <;> simp [Pi.single_apply]

private lemma twoQubitGateError_map_inr {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (seq : PauliSeq ι₂) (k : ℕ) (qOp : Option PauliLabel) :
    twoQubitGateError (seq.map fun qp ↦ ((Sum.inr qp.1 : ι₁ ⊕ ι₂), qp.2)) k qOp =
      (Sum.elim (0 : ι₁ → ZMod 2) (twoQubitGateError seq k qOp).1,
        Sum.elim (0 : ι₁ → ZMod 2) (twoQubitGateError seq k qOp).2) := by
  rw [twoQubitGateError_def, twoQubitGateError_def, List.getElem?_map, ← List.map_drop,
    seqPair_map_inr']
  cases seq[k]? with
  | none => apply Prod.ext <;> ext (i | j) <;> simp
  | some qp =>
    cases qOp with
    | none => apply Prod.ext <;> ext (i | j) <;> simp
    | some p =>
      simp only [Option.map_some, Option.elim_some, pauliLabelPair_inr]
      apply Prod.ext <;> ext (i | j) <;> simp [Pi.single_apply]

/-! ### 1. Blockwise Product Definitions and Code Parameters (`eq:blockwise-code-circuit-product`)
-/

section BlockwiseDefs

variable {r₁ r₂ ι₁ ι₂ : Type*}

/-- Blockwise `X` parity-check matrix `diag(HX₁, HX₂)` on `ι₁ ⊕ ι₂`. -/
@[nolint defsWithUnderscore]
def blockwiseHX (HX₁ : Matrix r₁ ι₁ (ZMod 2)) (HX₂ : Matrix r₂ ι₂ (ZMod 2)) :
    Matrix (r₁ ⊕ r₂) (ι₁ ⊕ ι₂) (ZMod 2) :=
  Matrix.fromBlocks HX₁ 0 0 HX₂

theorem blockwiseHX_def (HX₁ : Matrix r₁ ι₁ (ZMod 2)) (HX₂ : Matrix r₂ ι₂ (ZMod 2)) :
    blockwiseHX HX₁ HX₂ = Matrix.fromBlocks HX₁ 0 0 HX₂ := by rfl

@[simp] theorem blockwiseHX_row_inl (HX₁ : Matrix r₁ ι₁ (ZMod 2)) (HX₂ : Matrix r₂ ι₂ (ZMod 2))
    (a : r₁) :
    (blockwiseHX HX₁ HX₂).row (Sum.inl a) = Sum.elim (HX₁.row a) (0 : ι₂ → ZMod 2) := by
  ext (i | j) <;> rfl

@[simp] theorem blockwiseHX_row_inr (HX₁ : Matrix r₁ ι₁ (ZMod 2)) (HX₂ : Matrix r₂ ι₂ (ZMod 2))
    (b : r₂) :
    (blockwiseHX HX₁ HX₂).row (Sum.inr b) = Sum.elim (0 : ι₁ → ZMod 2) (HX₂.row b) := by
  ext (i | j) <;> rfl

/-- Blockwise `Z` parity-check matrix `diag(HZ₁, HZ₂)` on `ι₁ ⊕ ι₂`. -/
@[nolint defsWithUnderscore]
def blockwiseHZ (HZ₁ : Matrix r₁ ι₁ (ZMod 2)) (HZ₂ : Matrix r₂ ι₂ (ZMod 2)) :
    Matrix (r₁ ⊕ r₂) (ι₁ ⊕ ι₂) (ZMod 2) :=
  Matrix.fromBlocks HZ₁ 0 0 HZ₂

theorem blockwiseHZ_def (HZ₁ : Matrix r₁ ι₁ (ZMod 2)) (HZ₂ : Matrix r₂ ι₂ (ZMod 2)) :
    blockwiseHZ HZ₁ HZ₂ = Matrix.fromBlocks HZ₁ 0 0 HZ₂ := by rfl

@[simp] theorem blockwiseHZ_row_inl (HZ₁ : Matrix r₁ ι₁ (ZMod 2)) (HZ₂ : Matrix r₂ ι₂ (ZMod 2))
    (a : r₁) :
    (blockwiseHZ HZ₁ HZ₂).row (Sum.inl a) = Sum.elim (HZ₁.row a) (0 : ι₂ → ZMod 2) := by
  ext (i | j) <;> rfl

@[simp] theorem blockwiseHZ_row_inr (HZ₁ : Matrix r₁ ι₁ (ZMod 2)) (HZ₂ : Matrix r₂ ι₂ (ZMod 2))
    (b : r₂) :
    (blockwiseHZ HZ₁ HZ₂).row (Sum.inr b) = Sum.elim (0 : ι₁ → ZMod 2) (HZ₂.row b) := by
  ext (i | j) <;> rfl

/-- Blockwise interaction ordering `Π_A ⊔ Π_B` acting independently on the two disjoint blocks. -/
@[nolint defsWithUnderscore]
def blockwiseSeqs (seqs₁ : r₁ → PauliSeq ι₁) (seqs₂ : r₂ → PauliSeq ι₂) :
    (r₁ ⊕ r₂) → PauliSeq (ι₁ ⊕ ι₂)
  | Sum.inl a => (seqs₁ a).map fun qp ↦ (Sum.inl qp.1, qp.2)
  | Sum.inr b => (seqs₂ b).map fun qp ↦ (Sum.inr qp.1, qp.2)

theorem blockwiseSeqs_def (seqs₁ : r₁ → PauliSeq ι₁) (seqs₂ : r₂ → PauliSeq ι₂) :
    blockwiseSeqs seqs₁ seqs₂ = fun x ↦ match x with
      | Sum.inl a => (seqs₁ a).map fun qp ↦ (Sum.inl qp.1, qp.2)
      | Sum.inr b => (seqs₂ b).map fun qp ↦ (Sum.inr qp.1, qp.2) := by
  funext x; rcases x with a | b <;> rfl

@[simp] theorem blockwiseSeqs_inl (seqs₁ : r₁ → PauliSeq ι₁) (seqs₂ : r₂ → PauliSeq ι₂)
    (a : r₁) :
    blockwiseSeqs seqs₁ seqs₂ (Sum.inl a) = (seqs₁ a).map fun qp ↦ (Sum.inl qp.1, qp.2) := by
  rfl

@[simp] theorem blockwiseSeqs_inr (seqs₁ : r₁ → PauliSeq ι₁) (seqs₂ : r₂ → PauliSeq ι₂)
    (b : r₂) :
    blockwiseSeqs seqs₁ seqs₂ (Sum.inr b) = (seqs₂ b).map fun qp ↦ (Sum.inr qp.1, qp.2) := by
  rfl

end BlockwiseDefs

section BlockwiseProperties

theorem checkPairSyndrome_blockwise {r₁ r₂ ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (HX₁ HZ₁ : Matrix r₁ ι₁ (ZMod 2)) (HX₂ HZ₂ : Matrix r₂ ι₂ (ZMod 2))
    (a b : (ι₁ ⊕ ι₂) → ZMod 2) :
    checkPairSyndrome (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂) a b =
      Sum.elim (checkPairSyndrome HX₁ HZ₁ (a ∘ Sum.inl) (b ∘ Sum.inl))
        (checkPairSyndrome HX₂ HZ₂ (a ∘ Sum.inr) (b ∘ Sum.inr)) := by
  ext (i | j)
  · simp only [Sum.elim_inl, checkPairSyndrome_apply_eq_symplecticPairing,
      blockwiseHX_row_inl, blockwiseHZ_row_inl]
    rw [← sum_elim_comp a, ← sum_elim_comp b, symplecticPairing_sum_elim']
    simp [symplecticPairing_def]
  · simp only [Sum.elim_inr, checkPairSyndrome_apply_eq_symplecticPairing,
      blockwiseHX_row_inr, blockwiseHZ_row_inr]
    rw [← sum_elim_comp a, ← sum_elim_comp b, symplecticPairing_sum_elim']
    simp [symplecticPairing_def]

theorem mem_checkRowSpace_blockwise_iff {r₁ r₂ ι₁ ι₂ : Type*} [Finite r₁] [Finite r₂]
    (HX₁ HZ₁ : Matrix r₁ ι₁ (ZMod 2)) (HX₂ HZ₂ : Matrix r₂ ι₂ (ZMod 2))
    (a b : (ι₁ ⊕ ι₂) → ZMod 2) :
    (a, b) ∈ checkRowSpace (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂) ↔
      (a ∘ Sum.inl, b ∘ Sum.inl) ∈ checkRowSpace HX₁ HZ₁ ∧
      (a ∘ Sum.inr, b ∘ Sum.inr) ∈ checkRowSpace HX₂ HZ₂ := by
  cases nonempty_fintype r₁; cases nonempty_fintype r₂
  rw [mem_checkRowSpace_iff, mem_checkRowSpace_iff, mem_checkRowSpace_iff]
  constructor
  · rintro ⟨c, hc⟩; rcases Prod.ext_iff.mp hc with ⟨hcX, hcZ⟩
    refine ⟨⟨c ∘ Sum.inl, Prod.ext ?_ ?_⟩, ⟨c ∘ Sum.inr, Prod.ext ?_ ?_⟩⟩ <;> ext q
    · simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, blockwiseHX_def] using
        congrFun hcX (Sum.inl q)
    · simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, blockwiseHZ_def] using
        congrFun hcZ (Sum.inl q)
    · simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, blockwiseHX_def] using
        congrFun hcX (Sum.inr q)
    · simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, blockwiseHZ_def] using
        congrFun hcZ (Sum.inr q)
  · rintro ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩
    rcases Prod.ext_iff.mp hc₁ with ⟨hc₁X, hc₁Z⟩
    rcases Prod.ext_iff.mp hc₂ with ⟨hc₂X, hc₂Z⟩
    refine ⟨Sum.elim c₁ c₂, Prod.ext ?_ ?_⟩ <;> ext (q | q)
    · simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, blockwiseHX_def] using
        congrFun hc₁X q
    · simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, blockwiseHX_def] using
        congrFun hc₂X q
    · simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, blockwiseHZ_def] using
        congrFun hc₁Z q
    · simpa [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, blockwiseHZ_def] using
        congrFun hc₂Z q

theorem pauliSymplecticWeight_sum_elim {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (a₁ b₁ : ι₁ → ZMod 2) (a₂ b₂ : ι₂ → ZMod 2) :
    pauliSymplecticWeight (Sum.elim a₁ a₂) (Sum.elim b₁ b₂) =
      pauliSymplecticWeight a₁ b₁ + pauliSymplecticWeight a₂ b₂ := by
  classical
  rw [pauliSymplecticWeight_def, pauliSymplecticWeight_def, pauliSymplecticWeight_def]
  let S₁ := Finset.univ.filter fun q : ι₁ ↦ a₁ q ≠ 0 ∨ b₁ q ≠ 0
  let S₂ := Finset.univ.filter fun q : ι₂ ↦ a₂ q ≠ 0 ∨ b₂ q ≠ 0
  have hdisj : Disjoint (S₁.map Function.Embedding.inl) (S₂.map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]; rintro u h1 h2
    rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩
    exact Sum.inl_ne_inr h.symm
  have heq : (Finset.univ.filter fun u : ι₁ ⊕ ι₂ ↦
      Sum.elim a₁ a₂ u ≠ 0 ∨ Sum.elim b₁ b₂ u ≠ 0) =
      (S₁.map Function.Embedding.inl) ∪ (S₂.map Function.Embedding.inr) := by
    ext (i | j) <;> simp [S₁, S₂]
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

theorem pauliSymplecticWeight_blockwise {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (a b : (ι₁ ⊕ ι₂) → ZMod 2) :
    pauliSymplecticWeight a b =
      pauliSymplecticWeight (a ∘ Sum.inl) (b ∘ Sum.inl) +
      pauliSymplecticWeight (a ∘ Sum.inr) (b ∘ Sum.inr) := by
  conv_lhs => rw [← sum_elim_comp a, ← sum_elim_comp b]
  exact pauliSymplecticWeight_sum_elim _ _ _ _

theorem isSymplecticCheckPair_blockwise {r₁ r₂ ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {HX₁ HZ₁ : Matrix r₁ ι₁ (ZMod 2)} {HX₂ HZ₂ : Matrix r₂ ι₂ (ZMod 2)}
    (hsymp₁ : IsSymplecticCheckPair HX₁ HZ₁) (hsymp₂ : IsSymplecticCheckPair HX₂ HZ₂) :
    IsSymplecticCheckPair (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂) := by
  rw [isSymplecticCheckPair_iff_symplecticPairing] at hsymp₁ hsymp₂ ⊢
  rintro (a | b) (c | d)
  · simp only [blockwiseHX_row_inl, blockwiseHZ_row_inl, symplecticPairing_sum_elim', hsymp₁ a c]
    simp
  · simp only [blockwiseHX_row_inl, blockwiseHZ_row_inl, blockwiseHX_row_inr, blockwiseHZ_row_inr,
      symplecticPairing_sum_elim']
    simp [symplecticPairing_def]
  · simp only [blockwiseHX_row_inr, blockwiseHZ_row_inr, blockwiseHX_row_inl, blockwiseHZ_row_inl,
      symplecticPairing_sum_elim']
    simp [symplecticPairing_def]
  · simp only [blockwiseHX_row_inr, blockwiseHZ_row_inr, symplecticPairing_sum_elim', hsymp₂ b d]
    simp

theorem linearIndependent_blockwise {r₁ r₂ ι₁ ι₂ : Type*}
    {HX₁ HZ₁ : Matrix r₁ ι₁ (ZMod 2)} {HX₂ HZ₂ : Matrix r₂ ι₂ (ZMod 2)}
    (hli₁ : LinearIndependent (ZMod 2) (fun i : r₁ ↦ (HX₁.row i, HZ₁.row i)))
    (hli₂ : LinearIndependent (ZMod 2) (fun j : r₂ ↦ (HX₂.row j, HZ₂.row j))) :
    LinearIndependent (ZMod 2) (fun u : r₁ ⊕ r₂ ↦
      ((blockwiseHX HX₁ HX₂).row u, (blockwiseHZ HZ₁ HZ₂).row u)) := by
  classical
  rw [linearIndependent_iff'] at hli₁ hli₂ ⊢
  intro s g hg u hu
  let s₁ : Finset r₁ := s.preimage Sum.inl Sum.inl_injective.injOn
  let s₂ : Finset r₂ := s.preimage Sum.inr Sum.inr_injective.injOn
  have hdisj : Disjoint (s₁.map Function.Embedding.inl) (s₂.map Function.Embedding.inr) := by
    rw [Finset.disjoint_left]; rintro _ h1 h2
    rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_map.mp h2 with ⟨_, _, h⟩
    exact Sum.inl_ne_inr h.symm
  have hs : s = (s₁.map Function.Embedding.inl) ∪ (s₂.map Function.Embedding.inr) := by
    ext (i | j) <;> simp [s₁, s₂]
  have hg₁ : ∑ i ∈ s₁, g (Sum.inl i) • (HX₁.row i, HZ₁.row i) = 0 := by
    apply Prod.ext <;> ext q₁
    · have h := congrArg (fun p : ((ι₁ ⊕ ι₂) → ZMod 2) × ((ι₁ ⊕ ι₂) → ZMod 2) ↦
          p.1 (Sum.inl q₁)) hg
      rw [hs, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map] at h
      simpa [Prod.fst_sum, Finset.sum_apply, Matrix.row_apply] using h
    · have h := congrArg (fun p : ((ι₁ ⊕ ι₂) → ZMod 2) × ((ι₁ ⊕ ι₂) → ZMod 2) ↦
          p.2 (Sum.inl q₁)) hg
      rw [hs, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map] at h
      simpa [Prod.snd_sum, Finset.sum_apply, Matrix.row_apply] using h
  have hg₂ : ∑ j ∈ s₂, g (Sum.inr j) • (HX₂.row j, HZ₂.row j) = 0 := by
    apply Prod.ext <;> ext q₂
    · have h := congrArg (fun p : ((ι₁ ⊕ ι₂) → ZMod 2) × ((ι₁ ⊕ ι₂) → ZMod 2) ↦
          p.1 (Sum.inr q₂)) hg
      rw [hs, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map] at h
      simpa [Prod.fst_sum, Finset.sum_apply, Matrix.row_apply] using h
    · have h := congrArg (fun p : ((ι₁ ⊕ ι₂) → ZMod 2) × ((ι₁ ⊕ ι₂) → ZMod 2) ↦
          p.2 (Sum.inr q₂)) hg
      rw [hs, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map] at h
      simpa [Prod.snd_sum, Finset.sum_apply, Matrix.row_apply] using h
  rcases u with i | j
  · exact hli₁ s₁ (fun i ↦ g (Sum.inl i)) hg₁ i (by simpa [s₁] using hu)
  · exact hli₂ s₂ (fun j ↦ g (Sum.inr j)) hg₂ j (by simpa [s₂] using hu)

theorem card_rows_add_k_eq_card_qubits {r ι : Type*} [Fintype r] [Fintype ι] [DecidableEq ι]
    {HX HZ : Matrix r ι (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i))) {k : ℕ}
    (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k) :
    Fintype.card r + k = Fintype.card ι := by
  have hprod := natCard_mul_finrank_stabilizerCodespace
    (isStabilizerSubgroup_checkStabilizerSubgroup hsymp hli)
  rw [natCard_checkStabilizerSubgroup hsymp hli, hdim, ← pow_add] at hprod
  exact Nat.pow_right_injective (by decide : 1 < 2) hprod

theorem finrank_stabilizerCodespace_blockwise {r₁ r₂ ι₁ ι₂ : Type*} [Finite r₁] [Finite r₂]
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {HX₁ HZ₁ : Matrix r₁ ι₁ (ZMod 2)} {HX₂ HZ₂ : Matrix r₂ ι₂ (ZMod 2)}
    (hsymp₁ : IsSymplecticCheckPair HX₁ HZ₁) (hsymp₂ : IsSymplecticCheckPair HX₂ HZ₂)
    (hli₁ : LinearIndependent (ZMod 2) (fun i : r₁ ↦ (HX₁.row i, HZ₁.row i)))
    (hli₂ : LinearIndependent (ZMod 2) (fun j : r₂ ↦ (HX₂.row j, HZ₂.row j)))
    {k₁ k₂ : ℕ}
    (hdim₁ : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX₁ HZ₁)) = 2 ^ k₁)
    (hdim₂ : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX₂ HZ₂)) = 2 ^ k₂) :
    Module.finrank ℂ (stabilizerCodespace
      (checkStabilizerSubgroup (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂))) = 2 ^ (k₁ + k₂) := by
  cases nonempty_fintype r₁; cases nonempty_fintype r₂
  have hc₁ := card_rows_add_k_eq_card_qubits hsymp₁ hli₁ hdim₁
  have hc₂ := card_rows_add_k_eq_card_qubits hsymp₂ hli₂ hdim₂
  have hfr := finrank_stabilizerCodespace_checkStabilizerSubgroup
    (isSymplecticCheckPair_blockwise hsymp₁ hsymp₂) (linearIndependent_blockwise hli₁ hli₂)
    (by simp only [Fintype.card_sum]; omega)
  rwa [Fintype.card_sum, Fintype.card_sum, ← hc₁, ← hc₂,
    show (Fintype.card r₁ + k₁ + (Fintype.card r₂ + k₂)) - (Fintype.card r₁ + Fintype.card r₂) =
      k₁ + k₂ by omega] at hfr

private lemma exists_minDist_logical_pair {r ι : Type*} [Finite r] [Fintype ι] [DecidableEq ι]
    {HX HZ : Matrix r ι (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i)))
    (hd : 1 ≤ stabilizerMinDist (checkStabilizerSubgroup HX HZ)) :
    ∃ L : (ι → ZMod 2) × (ι → ZMod 2), checkPairSyndrome HX HZ L.1 L.2 = 0 ∧
      L ∉ checkRowSpace HX HZ ∧
      pauliSymplecticWeight L.1 L.2 = stabilizerMinDist (checkStabilizerSubgroup HX HZ) := by
  have hne : { d : ℕ | ∃ U : pauliGroup ι,
      U ∈ Subgroup.normalizer ((checkStabilizerSubgroup HX HZ).subgroupOf (pauliGroup ι) :
        Set (pauliGroup ι)) ∧
      U ∉ Subgroup.center (pauliGroup ι) ⊔
        (checkStabilizerSubgroup HX HZ).subgroupOf (pauliGroup ι) ∧
      pauliWeight U = d }.Nonempty := by
    by_contra he
    have h0 : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 0 := by
      rw [stabilizerMinDist_def, Set.not_nonempty_iff_eq_empty.mp he, Nat.sInf_empty]
    omega
  obtain ⟨U, hnorm, hnot, hwt⟩ := Nat.sInf_mem hne
  rw [← stabilizerMinDist_def] at hwt
  exact ⟨pauliSymplecticRepr U,
    (mem_normalizer_checkStabilizerSubgroup_iff hsymp hli).mp hnorm,
    (mem_center_sup_checkStabilizerSubgroup_iff U).not.mp hnot,
    by rwa [← pauliWeight_def U]⟩

theorem stabilizerMinDist_blockwise_eq_min {r₁ r₂ ι₁ ι₂ : Type*} [Finite r₁] [Finite r₂]
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {HX₁ HZ₁ : Matrix r₁ ι₁ (ZMod 2)} {HX₂ HZ₂ : Matrix r₂ ι₂ (ZMod 2)}
    (hsymp₁ : IsSymplecticCheckPair HX₁ HZ₁) (hsymp₂ : IsSymplecticCheckPair HX₂ HZ₂)
    (hli₁ : LinearIndependent (ZMod 2) (fun i : r₁ ↦ (HX₁.row i, HZ₁.row i)))
    (hli₂ : LinearIndependent (ZMod 2) (fun j : r₂ ↦ (HX₂.row j, HZ₂.row j)))
    (hd₁ : 1 ≤ stabilizerMinDist (checkStabilizerSubgroup HX₁ HZ₁))
    (hd₂ : 1 ≤ stabilizerMinDist (checkStabilizerSubgroup HX₂ HZ₂)) :
    stabilizerMinDist (checkStabilizerSubgroup (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂)) =
      min (stabilizerMinDist (checkStabilizerSubgroup HX₁ HZ₁))
        (stabilizerMinDist (checkStabilizerSubgroup HX₂ HZ₂)) := by
  obtain ⟨L₁, hsyn₁, hnot₁, hwt₁⟩ := exists_minDist_logical_pair hsymp₁ hli₁ hd₁
  obtain ⟨L₂, hsyn₂, hnot₂, hwt₂⟩ := exists_minDist_logical_pair hsymp₂ hli₂ hd₂
  have hsymp := isSymplecticCheckPair_blockwise hsymp₁ hsymp₂
  have hli := linearIndependent_blockwise hli₁ hli₂
  let L₁' : ((ι₁ ⊕ ι₂) → ZMod 2) × ((ι₁ ⊕ ι₂) → ZMod 2) :=
    (Sum.elim L₁.1 (0 : ι₂ → ZMod 2), Sum.elim L₁.2 (0 : ι₂ → ZMod 2))
  let L₂' : ((ι₁ ⊕ ι₂) → ZMod 2) × ((ι₁ ⊕ ι₂) → ZMod 2) :=
    (Sum.elim (0 : ι₁ → ZMod 2) L₂.1, Sum.elim (0 : ι₁ → ZMod 2) L₂.2)
  have hsyn₁' : checkPairSyndrome (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂) L₁'.1 L₁'.2 = 0 := by
    rw [checkPairSyndrome_blockwise]; ext (i | j)
    · simpa [L₁'] using congrFun hsyn₁ i
    · simp [L₁', checkPairSyndrome_zero]
  have hnot₁' : L₁' ∉ checkRowSpace (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂) := by
    rw [mem_checkRowSpace_blockwise_iff]; intro h; exact hnot₁ (by simpa [L₁'] using h.1)
  have hwt₁' : pauliSymplecticWeight L₁'.1 L₁'.2 =
      stabilizerMinDist (checkStabilizerSubgroup HX₁ HZ₁) := by
    simp [L₁', pauliSymplecticWeight_sum_elim, hwt₁]
  have hsyn₂' : checkPairSyndrome (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂) L₂'.1 L₂'.2 = 0 := by
    rw [checkPairSyndrome_blockwise]; ext (i | j)
    · simp [L₂', checkPairSyndrome_zero]
    · simpa [L₂'] using congrFun hsyn₂ j
  have hnot₂' : L₂' ∉ checkRowSpace (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂) := by
    rw [mem_checkRowSpace_blockwise_iff]; intro h; exact hnot₂ (by simpa [L₂'] using h.2)
  have hwt₂' : pauliSymplecticWeight L₂'.1 L₂'.2 =
      stabilizerMinDist (checkStabilizerSubgroup HX₂ HZ₂) := by
    simp [L₂', pauliSymplecticWeight_sum_elim, hwt₂]
  let U₁' : pauliGroup (ι₁ ⊕ ι₂) :=
    ⟨pauliOpUnitary L₁'.1 L₁'.2, pauliOpUnitary_mem_pauliGroup L₁'.1 L₁'.2⟩
  let U₂' : pauliGroup (ι₁ ⊕ ι₂) :=
    ⟨pauliOpUnitary L₂'.1 L₂'.2, pauliOpUnitary_mem_pauliGroup L₂'.1 L₂'.2⟩
  have hle₁ : stabilizerMinDist (checkStabilizerSubgroup (blockwiseHX HX₁ HX₂)
      (blockwiseHZ HZ₁ HZ₂)) ≤ stabilizerMinDist (checkStabilizerSubgroup HX₁ HZ₁) := by
    simpa [U₁', hwt₁'] using stabilizerMinDist_le
      ((mem_normalizer_checkStabilizerSubgroup_iff hsymp hli (U := U₁')).mpr
        (by simpa [U₁'] using hsyn₁'))
      ((mem_center_sup_checkStabilizerSubgroup_iff U₁').not.mpr (by simpa [U₁'] using hnot₁'))
  have hle₂ : stabilizerMinDist (checkStabilizerSubgroup (blockwiseHX HX₁ HX₂)
      (blockwiseHZ HZ₁ HZ₂)) ≤ stabilizerMinDist (checkStabilizerSubgroup HX₂ HZ₂) := by
    simpa [U₂', hwt₂'] using stabilizerMinDist_le
      ((mem_normalizer_checkStabilizerSubgroup_iff hsymp hli (U := U₂')).mpr
        (by simpa [U₂'] using hsyn₂'))
      ((mem_center_sup_checkStabilizerSubgroup_iff U₂').not.mpr (by simpa [U₂'] using hnot₂'))
  refine le_antisymm (le_min hle₁ hle₂) ?_
  rw [le_stabilizerMinDist_checkStabilizerSubgroup_iff hsymp hli ⟨L₁'.1, L₁'.2, hsyn₁', hnot₁'⟩]
  intro a b hsyn hnot
  have hsyn1 : checkPairSyndrome HX₁ HZ₁ (a ∘ Sum.inl) (b ∘ Sum.inl) = 0 := by
    ext i; have h := congrFun hsyn (Sum.inl i)
    rw [checkPairSyndrome_blockwise, Sum.elim_inl] at h; exact h
  have hsyn2 : checkPairSyndrome HX₂ HZ₂ (a ∘ Sum.inr) (b ∘ Sum.inr) = 0 := by
    ext j; have h := congrFun hsyn (Sum.inr j)
    rw [checkPairSyndrome_blockwise, Sum.elim_inr] at h; exact h
  rw [mem_checkRowSpace_blockwise_iff, not_and_or] at hnot
  rcases hnot with h1 | h2
  · have hm := (le_stabilizerMinDist_checkStabilizerSubgroup_iff hsymp₁ hli₁
        ⟨L₁.1, L₁.2, hsyn₁, hnot₁⟩).mp le_rfl _ _ hsyn1 h1
    rw [pauliSymplecticWeight_blockwise]; exact (min_le_left _ _).trans (hm.trans (by omega))
  · have hm := (le_stabilizerMinDist_checkStabilizerSubgroup_iff hsymp₂ hli₂
        ⟨L₂.1, L₂.2, hsyn₂, hnot₂⟩).mp le_rfl _ _ hsyn2 h2
    rw [pauliSymplecticWeight_blockwise]; exact (min_le_right _ _).trans (hm.trans (by omega))

theorem stabilizerMinDist_blockwise_eq_three {r₁ r₂ ι₁ ι₂ : Type*} [Finite r₁] [Finite r₂]
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {HX₁ HZ₁ : Matrix r₁ ι₁ (ZMod 2)} {HX₂ HZ₂ : Matrix r₂ ι₂ (ZMod 2)}
    (hsymp₁ : IsSymplecticCheckPair HX₁ HZ₁) (hsymp₂ : IsSymplecticCheckPair HX₂ HZ₂)
    (hli₁ : LinearIndependent (ZMod 2) (fun i : r₁ ↦ (HX₁.row i, HZ₁.row i)))
    (hli₂ : LinearIndependent (ZMod 2) (fun j : r₂ ↦ (HX₂.row j, HZ₂.row j)))
    (hd₁ : stabilizerMinDist (checkStabilizerSubgroup HX₁ HZ₁) = 3)
    (hd₂ : stabilizerMinDist (checkStabilizerSubgroup HX₂ HZ₂) = 3) :
    stabilizerMinDist (checkStabilizerSubgroup (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂)) =
      3 := by
  rw [stabilizerMinDist_blockwise_eq_min hsymp₁ hsymp₂ hli₁ hli₂ (by omega) (by omega), hd₁, hd₂]
  decide

theorem isOrderedBasis_blockwise {r₁ r₂ ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    {HX₁ HZ₁ : Matrix r₁ ι₁ (ZMod 2)} {HX₂ HZ₂ : Matrix r₂ ι₂ (ZMod 2)}
    {seqs₁ : r₁ → PauliSeq ι₁} {seqs₂ : r₂ → PauliSeq ι₂}
    (hord₁ : IsOrderedBasis HX₁ HZ₁ seqs₁) (hord₂ : IsOrderedBasis HX₂ HZ₂ seqs₂) :
    IsOrderedBasis (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂) (blockwiseSeqs seqs₁ seqs₂) := by
  rw [isOrderedBasis_def] at hord₁ hord₂ ⊢
  rintro (a | b)
  · obtain ⟨hval, hsp⟩ := hord₁ a
    refine ⟨?_, ?_⟩
    · rw [isValidPauliSeq_def, blockwiseSeqs_inl, List.map_map]
      have heq : (Prod.fst ∘ fun qp : ι₁ × PauliLabel ↦ ((Sum.inl qp.1 : ι₁ ⊕ ι₂), qp.2)) =
          Sum.inl ∘ Prod.fst := rfl
      rw [heq, ← List.map_map]
      exact ((isValidPauliSeq_def _).mp hval).map Sum.inl_injective
    · rw [blockwiseSeqs_inl, seqPair_map_inl', hsp, blockwiseHX_row_inl, blockwiseHZ_row_inl]
  · obtain ⟨hval, hsp⟩ := hord₂ b
    refine ⟨?_, ?_⟩
    · rw [isValidPauliSeq_def, blockwiseSeqs_inr, List.map_map]
      have heq : (Prod.fst ∘ fun qp : ι₂ × PauliLabel ↦ ((Sum.inr qp.1 : ι₁ ⊕ ι₂), qp.2)) =
          Sum.inr ∘ Prod.fst := rfl
      rw [heq, ← List.map_map]
      exact ((isValidPauliSeq_def _).mp hval).map Sum.inr_injective
    · rw [blockwiseSeqs_inr, seqPair_map_inr', hsp, blockwiseHX_row_inr, blockwiseHZ_row_inr]

end BlockwiseProperties

/-! ### 2. Blockwise BAC Composition (`thm:blockwise-bac-composition`, lines 1127–1174) -/

section BlockwiseBAC

/-- Block-local error set `F₁ ⊔ F₂` on `ι₁ ⊕ ι₂` (`revised4_arxiv.tex:1142-1174`). -/
@[nolint defsWithUnderscore]
def blockwiseErrorSet {ι₁ ι₂ : Type*}
    (F₁ : Set ((ι₁ → ZMod 2) × (ι₁ → ZMod 2)))
    (F₂ : Set ((ι₂ → ZMod 2) × (ι₂ → ZMod 2))) :
    Set (((ι₁ ⊕ ι₂) → ZMod 2) × ((ι₁ ⊕ ι₂) → ZMod 2)) :=
  { e | (∃ e₁ ∈ F₁, e = (Sum.elim e₁.1 (0 : ι₂ → ZMod 2), Sum.elim e₁.2 (0 : ι₂ → ZMod 2))) ∨
        (∃ e₂ ∈ F₂, e = (Sum.elim (0 : ι₁ → ZMod 2) e₂.1, Sum.elim (0 : ι₁ → ZMod 2) e₂.2)) }

theorem blockwiseErrorSet_def {ι₁ ι₂ : Type*}
    (F₁ : Set ((ι₁ → ZMod 2) × (ι₁ → ZMod 2)))
    (F₂ : Set ((ι₂ → ZMod 2) × (ι₂ → ZMod 2))) :
    blockwiseErrorSet F₁ F₂ =
      { e | (∃ e₁ ∈ F₁,
              e = (Sum.elim e₁.1 (0 : ι₂ → ZMod 2), Sum.elim e₁.2 (0 : ι₂ → ZMod 2))) ∨
            (∃ e₂ ∈ F₂,
              e = (Sum.elim (0 : ι₁ → ZMod 2) e₂.1, Sum.elim (0 : ι₁ → ZMod 2) e₂.2)) } := by
  rfl

@[simp] theorem mem_blockwiseErrorSet_iff {ι₁ ι₂ : Type*}
    (F₁ : Set ((ι₁ → ZMod 2) × (ι₁ → ZMod 2)))
    (F₂ : Set ((ι₂ → ZMod 2) × (ι₂ → ZMod 2)))
    {e : ((ι₁ ⊕ ι₂) → ZMod 2) × ((ι₁ ⊕ ι₂) → ZMod 2)} :
    e ∈ blockwiseErrorSet F₁ F₂ ↔
      (∃ e₁ ∈ F₁, e = (Sum.elim e₁.1 (0 : ι₂ → ZMod 2), Sum.elim e₁.2 (0 : ι₂ → ZMod 2))) ∨
        (∃ e₂ ∈ F₂, e = (Sum.elim (0 : ι₁ → ZMod 2) e₂.1, Sum.elim (0 : ι₁ → ZMod 2) e₂.2)) :=
  Iff.rfl

theorem zero_mem_blockwiseErrorSet {ι₁ ι₂ : Type*}
    {F₁ : Set ((ι₁ → ZMod 2) × (ι₁ → ZMod 2))}
    {F₂ : Set ((ι₂ → ZMod 2) × (ι₂ → ZMod 2))}
    (h0₁ : (0 : (ι₁ → ZMod 2) × (ι₁ → ZMod 2)) ∈ F₁) :
    (0 : ((ι₁ ⊕ ι₂) → ZMod 2) × ((ι₁ ⊕ ι₂) → ZMod 2)) ∈ blockwiseErrorSet F₁ F₂ := by
  left; exact ⟨0, h0₁, Prod.ext (by ext (i | j) <;> rfl) (by ext (i | j) <;> rfl)⟩

theorem e1ErrorSet_subset_blockwiseErrorSet {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {F₁ : Set ((ι₁ → ZMod 2) × (ι₁ → ZMod 2))}
    {F₂ : Set ((ι₂ → ZMod 2) × (ι₂ → ZMod 2))}
    (he₁ : e1ErrorSet ι₁ ⊆ F₁) (he₂ : e1ErrorSet ι₂ ⊆ F₂) :
    e1ErrorSet (ι₁ ⊕ ι₂) ⊆ blockwiseErrorSet F₁ F₂ := by
  classical
  rintro ⟨a, b⟩ he; rw [mem_e1ErrorSet_iff, pauliSymplecticWeight_le_one_iff] at he
  rcases he with ⟨rfl, rfl⟩ | ⟨q | q, p, hqp⟩
  · exact zero_mem_blockwiseErrorSet (he₁ zero_mem_e1ErrorSet)
  · rw [hqp, pauliLabelPair_inl]
    left; exact ⟨pauliLabelPair q p,
      he₁ (by rw [mem_e1ErrorSet_iff, pauliSymplecticWeight_pauliLabelPair]), rfl⟩
  · rw [hqp, pauliLabelPair_inr]
    right; exact ⟨pauliLabelPair q p,
      he₂ (by rw [mem_e1ErrorSet_iff, pauliSymplecticWeight_pauliLabelPair]), rfl⟩

/-- Validity of `blockwiseErrorSet F₁ F₂` (`revised4_arxiv.tex:1143-1174`): equal-syndrome
pairs in the same block reduce to local validity, while cross-block pairs force both components
to have zero syndrome and hence lie in the local stabilizer rowspaces. -/
theorem validErrorSet_blockwise {r₁ r₂ ι₁ ι₂ : Type*} [Finite r₁] [Finite r₂]
    [Fintype ι₁] [Fintype ι₂]
    {HX₁ HZ₁ : Matrix r₁ ι₁ (ZMod 2)} {HX₂ HZ₂ : Matrix r₂ ι₂ (ZMod 2)}
    {F₁ : Set ((ι₁ → ZMod 2) × (ι₁ → ZMod 2))}
    {F₂ : Set ((ι₂ → ZMod 2) × (ι₂ → ZMod 2))}
    (h0₁ : (0 : (ι₁ → ZMod 2) × (ι₁ → ZMod 2)) ∈ F₁)
    (h0₂ : (0 : (ι₂ → ZMod 2) × (ι₂ → ZMod 2)) ∈ F₂)
    (hval₁ : ValidErrorSet HX₁ HZ₁ F₁) (hval₂ : ValidErrorSet HX₂ HZ₂ F₂) :
    ValidErrorSet (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂) (blockwiseErrorSet F₁ F₂) := by
  rw [validErrorSet_def] at hval₁ hval₂ ⊢
  have hcross : ∀ e₁ ∈ F₁, ∀ e₂ ∈ F₂,
      checkPairSyndrome (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂)
          (Sum.elim e₁.1 (0 : ι₂ → ZMod 2)) (Sum.elim e₁.2 (0 : ι₂ → ZMod 2)) =
        checkPairSyndrome (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂)
          (Sum.elim (0 : ι₁ → ZMod 2) e₂.1) (Sum.elim (0 : ι₁ → ZMod 2) e₂.2) →
      (Sum.elim e₁.1 (0 : ι₂ → ZMod 2), Sum.elim e₁.2 (0 : ι₂ → ZMod 2)) +
          (Sum.elim (0 : ι₁ → ZMod 2) e₂.1, Sum.elim (0 : ι₁ → ZMod 2) e₂.2) ∈
        checkRowSpace (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂) := by
    intro e₁ h1 e₂ h2 hsyn
    have hsyn₁ : checkPairSyndrome HX₁ HZ₁ e₁.1 e₁.2 = checkPairSyndrome HX₁ HZ₁ 0 0 := by
      ext i
      have h := congrFun hsyn (Sum.inl i)
      rw [checkPairSyndrome_blockwise, checkPairSyndrome_blockwise] at h
      exact h
    have hsyn₂ : checkPairSyndrome HX₂ HZ₂ 0 0 = checkPairSyndrome HX₂ HZ₂ e₂.1 e₂.2 := by
      ext j
      have h := congrFun hsyn (Sum.inr j)
      rw [checkPairSyndrome_blockwise, checkPairSyndrome_blockwise] at h
      exact h
    have hm₁ : e₁ ∈ checkRowSpace HX₁ HZ₁ := by
      simpa using hval₁ e₁ h1 0 h0₁ hsyn₁
    have hm₂ : e₂ ∈ checkRowSpace HX₂ HZ₂ := by
      simpa using hval₂ 0 h0₂ e₂ h2 hsyn₂
    rw [Prod.mk_add_mk, mem_checkRowSpace_blockwise_iff]
    refine ⟨?_, ?_⟩
    · have h1 : ((Sum.elim e₁.1 (0 : ι₂ → ZMod 2) + Sum.elim (0 : ι₁ → ZMod 2) e₂.1) ∘ Sum.inl,
          (Sum.elim e₁.2 (0 : ι₂ → ZMod 2) + Sum.elim (0 : ι₁ → ZMod 2) e₂.2) ∘ Sum.inl) =
          e₁ := by
        ext q <;> simp
      rwa [h1]
    · have h2 : ((Sum.elim e₁.1 (0 : ι₂ → ZMod 2) + Sum.elim (0 : ι₁ → ZMod 2) e₂.1) ∘ Sum.inr,
          (Sum.elim e₁.2 (0 : ι₂ → ZMod 2) + Sum.elim (0 : ι₁ → ZMod 2) e₂.2) ∘ Sum.inr) =
          e₂ := by
        ext q <;> simp
      rwa [h2]
  intro e he e' he' hsyn
  rw [mem_blockwiseErrorSet_iff] at he he'
  rcases he with ⟨e₁, h1, rfl⟩ | ⟨e₂, h2, rfl⟩ <;>
    rcases he' with ⟨e₁', h1', rfl⟩ | ⟨e₂', h2', rfl⟩
  · have hsyn₁ : checkPairSyndrome HX₁ HZ₁ e₁.1 e₁.2 =
        checkPairSyndrome HX₁ HZ₁ e₁'.1 e₁'.2 := by
      ext i
      have h := congrFun hsyn (Sum.inl i)
      rw [checkPairSyndrome_blockwise, checkPairSyndrome_blockwise] at h
      exact h
    have hm₁ := hval₁ e₁ h1 e₁' h1' hsyn₁
    rw [Prod.mk_add_mk, mem_checkRowSpace_blockwise_iff]
    refine ⟨?_, ?_⟩
    · have h1 : ((Sum.elim e₁.1 (0 : ι₂ → ZMod 2) + Sum.elim e₁'.1 (0 : ι₂ → ZMod 2)) ∘ Sum.inl,
          (Sum.elim e₁.2 (0 : ι₂ → ZMod 2) + Sum.elim e₁'.2 (0 : ι₂ → ZMod 2)) ∘ Sum.inl) =
          e₁ + e₁' := by
        ext q <;> simp
      rwa [h1]
    · have h2 : ((Sum.elim e₁.1 (0 : ι₂ → ZMod 2) + Sum.elim e₁'.1 (0 : ι₂ → ZMod 2)) ∘ Sum.inr,
          (Sum.elim e₁.2 (0 : ι₂ → ZMod 2) + Sum.elim e₁'.2 (0 : ι₂ → ZMod 2)) ∘ Sum.inr) =
          0 := by
        ext q <;> simp
      rw [h2]; exact Submodule.zero_mem _
  · exact hcross e₁ h1 e₂' h2' hsyn
  · rw [add_comm]; exact hcross e₁' h1' e₂ h2 hsyn.symm
  · have hsyn₂ : checkPairSyndrome HX₂ HZ₂ e₂.1 e₂.2 =
        checkPairSyndrome HX₂ HZ₂ e₂'.1 e₂'.2 := by
      ext j
      have h := congrFun hsyn (Sum.inr j)
      rw [checkPairSyndrome_blockwise, checkPairSyndrome_blockwise] at h
      exact h
    have hm₂ := hval₂ e₂ h2 e₂' h2' hsyn₂
    rw [Prod.mk_add_mk, mem_checkRowSpace_blockwise_iff]
    refine ⟨?_, ?_⟩
    · have h1 : ((Sum.elim (0 : ι₁ → ZMod 2) e₂.1 + Sum.elim (0 : ι₁ → ZMod 2) e₂'.1) ∘ Sum.inl,
          (Sum.elim (0 : ι₁ → ZMod 2) e₂.2 + Sum.elim (0 : ι₁ → ZMod 2) e₂'.2) ∘ Sum.inl) =
          0 := by
        ext q <;> simp
      rw [h1]; exact Submodule.zero_mem _
    · have h2 : ((Sum.elim (0 : ι₁ → ZMod 2) e₂.1 + Sum.elim (0 : ι₁ → ZMod 2) e₂'.1) ∘ Sum.inr,
          (Sum.elim (0 : ι₁ → ZMod 2) e₂.2 + Sum.elim (0 : ι₁ → ZMod 2) e₂'.2) ∘ Sum.inr) =
          e₂ + e₂' := by
        ext q <;> simp
      rwa [h2]

theorem isBACFaultTolerant_blockwise {r₁ r₂ ι₁ ι₂ : Type*} [Finite r₁] [Finite r₂]
    [Fintype ι₁] [Fintype ι₂]
    {HX₁ HZ₁ : Matrix r₁ ι₁ (ZMod 2)} {HX₂ HZ₂ : Matrix r₂ ι₂ (ZMod 2)}
    {F₁ : Set ((ι₁ → ZMod 2) × (ι₁ → ZMod 2))}
    {F₂ : Set ((ι₂ → ZMod 2) × (ι₂ → ZMod 2))}
    (hft₁ : IsBACFaultTolerant HX₁ HZ₁ F₁) (hft₂ : IsBACFaultTolerant HX₂ HZ₂ F₂) :
    IsBACFaultTolerant (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂)
      (blockwiseErrorSet F₁ F₂) := by
  rw [isBACFaultTolerant_def] at hft₁ hft₂ ⊢
  exact ⟨zero_mem_blockwiseErrorSet hft₁.1,
    validErrorSet_blockwise hft₁.1 hft₂.1 hft₁.2 hft₂.2⟩

theorem isOneQubitAncillaFT_blockwise {r₁ r₂ ι₁ ι₂ : Type*} [Finite r₁] [Finite r₂]
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {HX₁ HZ₁ : Matrix r₁ ι₁ (ZMod 2)} {HX₂ HZ₂ : Matrix r₂ ι₂ (ZMod 2)}
    {seqs₁ : r₁ → PauliSeq ι₁} {seqs₂ : r₂ → PauliSeq ι₂}
    (hft₁ : IsOneQubitAncillaFT HX₁ HZ₁ seqs₁)
    (hft₂ : IsOneQubitAncillaFT HX₂ HZ₂ seqs₂) :
    IsOneQubitAncillaFT (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂)
      (blockwiseSeqs seqs₁ seqs₂) := by
  rw [isOneQubitAncillaFT_iff_isBACFaultTolerant] at hft₁ hft₂ ⊢
  have hsub : e1ErrorSet (ι₁ ⊕ ι₂) ∪ oneQubitAncillaErrorSet (blockwiseSeqs seqs₁ seqs₂) ⊆
      blockwiseErrorSet (e1ErrorSet ι₁ ∪ oneQubitAncillaErrorSet seqs₁)
        (e1ErrorSet ι₂ ∪ oneQubitAncillaErrorSet seqs₂) := by
    rintro e (he1 | hehook)
    · exact e1ErrorSet_subset_blockwiseErrorSet Set.subset_union_left Set.subset_union_left he1
    · rw [oneQubitAncillaErrorSet_def] at hehook
      obtain ⟨i | j, k, hk, rfl⟩ := hehook
      · rw [blockwiseSeqs_inl, List.length_map] at hk
        rw [blockwiseSeqs_inl, ancillaHookError_map_inl]
        left; exact ⟨ancillaHookError (seqs₁ i) k,
          .inr (by rw [oneQubitAncillaErrorSet_def]; exact ⟨i, k, hk, rfl⟩), rfl⟩
      · rw [blockwiseSeqs_inr, List.length_map] at hk
        rw [blockwiseSeqs_inr, ancillaHookError_map_inr]
        right; exact ⟨ancillaHookError (seqs₂ j) k,
          .inr (by rw [oneQubitAncillaErrorSet_def]; exact ⟨j, k, hk, rfl⟩), rfl⟩
  have hbac := isBACFaultTolerant_blockwise hft₁ hft₂
  rw [isBACFaultTolerant_def] at hbac ⊢
  exact ⟨.inl zero_mem_e1ErrorSet, hbac.2.mono hsub⟩

theorem isTwoQubitGateFT_blockwise {r₁ r₂ ι₁ ι₂ : Type*} [Finite r₁] [Finite r₂]
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {HX₁ HZ₁ : Matrix r₁ ι₁ (ZMod 2)} {HX₂ HZ₂ : Matrix r₂ ι₂ (ZMod 2)}
    {seqs₁ : r₁ → PauliSeq ι₁} {seqs₂ : r₂ → PauliSeq ι₂}
    (hft₁ : IsTwoQubitGateFT HX₁ HZ₁ seqs₁)
    (hft₂ : IsTwoQubitGateFT HX₂ HZ₂ seqs₂) :
    IsTwoQubitGateFT (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂)
      (blockwiseSeqs seqs₁ seqs₂) := by
  rw [isTwoQubitGateFT_iff_isBACFaultTolerant] at hft₁ hft₂ ⊢
  have hsub : e1ErrorSet (ι₁ ⊕ ι₂) ∪ twoQubitGateErrorSet (blockwiseSeqs seqs₁ seqs₂) ⊆
      blockwiseErrorSet (e1ErrorSet ι₁ ∪ twoQubitGateErrorSet seqs₁)
        (e1ErrorSet ι₂ ∪ twoQubitGateErrorSet seqs₂) := by
    rintro e (he1 | hehook)
    · exact e1ErrorSet_subset_blockwiseErrorSet Set.subset_union_left Set.subset_union_left he1
    · rw [twoQubitGateErrorSet_def] at hehook
      obtain ⟨i | j, k, hk, qOp, rfl | rfl⟩ := hehook
      · rw [blockwiseSeqs_inl, List.length_map] at hk
        rw [blockwiseSeqs_inl, twoQubitGateError_map_inl]
        left; exact ⟨twoQubitGateError (seqs₁ i) k qOp,
          .inr (by rw [twoQubitGateErrorSet_def]; exact ⟨i, k, hk, qOp, .inl rfl⟩), rfl⟩
      · have hk₁ : k < (seqs₁ i).length := by simpa [blockwiseSeqs_inl] using hk
        have hsite : ((blockwiseSeqs seqs₁ seqs₂ (Sum.inl i))[k]'hk).1 =
            Sum.inl ((seqs₁ i)[k]'hk₁).1 := by
          simp [blockwiseSeqs_inl]
        rw [hsite]
        cases qOp with
        | none =>
          rw [Option.elim_none]
          exact zero_mem_blockwiseErrorSet (.inl zero_mem_e1ErrorSet)
        | some p =>
          rw [Option.elim_some, pauliLabelPair_inl]
          left; exact ⟨pauliLabelPair ((seqs₁ i)[k]'hk₁).1 p,
            .inr (by rw [twoQubitGateErrorSet_def]; exact ⟨i, k, hk₁, some p, .inr rfl⟩), rfl⟩
      · rw [blockwiseSeqs_inr, List.length_map] at hk
        rw [blockwiseSeqs_inr, twoQubitGateError_map_inr]
        right; exact ⟨twoQubitGateError (seqs₂ j) k qOp,
          .inr (by rw [twoQubitGateErrorSet_def]; exact ⟨j, k, hk, qOp, .inl rfl⟩), rfl⟩
      · have hk₂ : k < (seqs₂ j).length := by simpa [blockwiseSeqs_inr] using hk
        have hsite : ((blockwiseSeqs seqs₁ seqs₂ (Sum.inr j))[k]'hk).1 =
            Sum.inr ((seqs₂ j)[k]'hk₂).1 := by
          simp [blockwiseSeqs_inr]
        rw [hsite]
        cases qOp with
        | none =>
          rw [Option.elim_none]
          exact zero_mem_blockwiseErrorSet (.inl zero_mem_e1ErrorSet)
        | some p =>
          rw [Option.elim_some, pauliLabelPair_inr]
          right; exact ⟨pauliLabelPair ((seqs₂ j)[k]'hk₂).1 p,
            .inr (by rw [twoQubitGateErrorSet_def]; exact ⟨j, k, hk₂, some p, .inr rfl⟩), rfl⟩
  have hbac := isBACFaultTolerant_blockwise hft₁ hft₂
  rw [isBACFaultTolerant_def] at hbac ⊢
  exact ⟨.inl zero_mem_e1ErrorSet, hbac.2.mono hsub⟩

/-- Blockwise BAC composition (`thm:blockwise-bac-composition`) for general BAC fault sets
`F₁`, `F₂`. -/
theorem blockwise_bac_composition {r₁ r₂ ι₁ ι₂ : Type*} [Finite r₁] [Finite r₂]
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {HX₁ HZ₁ : Matrix r₁ ι₁ (ZMod 2)} {HX₂ HZ₂ : Matrix r₂ ι₂ (ZMod 2)}
    (hsymp₁ : IsSymplecticCheckPair HX₁ HZ₁) (hsymp₂ : IsSymplecticCheckPair HX₂ HZ₂)
    (hli₁ : LinearIndependent (ZMod 2) (fun i : r₁ ↦ (HX₁.row i, HZ₁.row i)))
    (hli₂ : LinearIndependent (ZMod 2) (fun j : r₂ ↦ (HX₂.row j, HZ₂.row j)))
    {k₁ k₂ : ℕ}
    (hdim₁ : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX₁ HZ₁)) = 2 ^ k₁)
    (hdim₂ : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX₂ HZ₂)) = 2 ^ k₂)
    (hd₁ : stabilizerMinDist (checkStabilizerSubgroup HX₁ HZ₁) = 3)
    (hd₂ : stabilizerMinDist (checkStabilizerSubgroup HX₂ HZ₂) = 3)
    {F₁ : Set ((ι₁ → ZMod 2) × (ι₁ → ZMod 2))}
    {F₂ : Set ((ι₂ → ZMod 2) × (ι₂ → ZMod 2))}
    (hft₁ : IsBACFaultTolerant HX₁ HZ₁ F₁) (hft₂ : IsBACFaultTolerant HX₂ HZ₂ F₂) :
    IsSymplecticCheckPair (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂) ∧
      LinearIndependent (ZMod 2) (fun u : r₁ ⊕ r₂ ↦
        ((blockwiseHX HX₁ HX₂).row u, (blockwiseHZ HZ₁ HZ₂).row u)) ∧
      Module.finrank ℂ (stabilizerCodespace
        (checkStabilizerSubgroup (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂))) =
        2 ^ (k₁ + k₂) ∧
      stabilizerMinDist
        (checkStabilizerSubgroup (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂)) = 3 ∧
      IsBACFaultTolerant (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂)
        (blockwiseErrorSet F₁ F₂) :=
  ⟨isSymplecticCheckPair_blockwise hsymp₁ hsymp₂,
   linearIndependent_blockwise hli₁ hli₂,
   finrank_stabilizerCodespace_blockwise hsymp₁ hsymp₂ hli₁ hli₂ hdim₁ hdim₂,
   stabilizerMinDist_blockwise_eq_three hsymp₁ hsymp₂ hli₁ hli₂ hd₁ hd₂,
   isBACFaultTolerant_blockwise hft₁ hft₂⟩

/-- Blockwise BAC composition (`thm:blockwise-bac-composition`, `revised4_arxiv.tex:1127-1174`)
under `M_a`. -/
theorem blockwise_bac_composition_ancillaOnly {r₁ r₂ ι₁ ι₂ : Type*} [Finite r₁] [Finite r₂]
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {HX₁ HZ₁ : Matrix r₁ ι₁ (ZMod 2)} {HX₂ HZ₂ : Matrix r₂ ι₂ (ZMod 2)}
    (hsymp₁ : IsSymplecticCheckPair HX₁ HZ₁) (hsymp₂ : IsSymplecticCheckPair HX₂ HZ₂)
    (hli₁ : LinearIndependent (ZMod 2) (fun i : r₁ ↦ (HX₁.row i, HZ₁.row i)))
    (hli₂ : LinearIndependent (ZMod 2) (fun j : r₂ ↦ (HX₂.row j, HZ₂.row j)))
    {k₁ k₂ : ℕ}
    (hdim₁ : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX₁ HZ₁)) = 2 ^ k₁)
    (hdim₂ : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX₂ HZ₂)) = 2 ^ k₂)
    (hd₁ : stabilizerMinDist (checkStabilizerSubgroup HX₁ HZ₁) = 3)
    (hd₂ : stabilizerMinDist (checkStabilizerSubgroup HX₂ HZ₂) = 3)
    {seqs₁ : r₁ → PauliSeq ι₁} {seqs₂ : r₂ → PauliSeq ι₂}
    (hord₁ : IsOrderedBasis HX₁ HZ₁ seqs₁) (hord₂ : IsOrderedBasis HX₂ HZ₂ seqs₂)
    (hft₁ : IsOneQubitAncillaFT HX₁ HZ₁ seqs₁) (hft₂ : IsOneQubitAncillaFT HX₂ HZ₂ seqs₂) :
    IsSymplecticCheckPair (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂) ∧
      LinearIndependent (ZMod 2) (fun u : r₁ ⊕ r₂ ↦
        ((blockwiseHX HX₁ HX₂).row u, (blockwiseHZ HZ₁ HZ₂).row u)) ∧
      Module.finrank ℂ (stabilizerCodespace
        (checkStabilizerSubgroup (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂))) =
        2 ^ (k₁ + k₂) ∧
      stabilizerMinDist
        (checkStabilizerSubgroup (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂)) = 3 ∧
      IsOrderedBasis (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂) (blockwiseSeqs seqs₁ seqs₂) ∧
      IsOneQubitAncillaFT (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂)
        (blockwiseSeqs seqs₁ seqs₂) :=
  ⟨isSymplecticCheckPair_blockwise hsymp₁ hsymp₂,
   linearIndependent_blockwise hli₁ hli₂,
   finrank_stabilizerCodespace_blockwise hsymp₁ hsymp₂ hli₁ hli₂ hdim₁ hdim₂,
   stabilizerMinDist_blockwise_eq_three hsymp₁ hsymp₂ hli₁ hli₂ hd₁ hd₂,
   isOrderedBasis_blockwise hord₁ hord₂,
   isOneQubitAncillaFT_blockwise hft₁ hft₂⟩

/-- Blockwise BAC composition (`thm:blockwise-bac-composition`, `revised4_arxiv.tex:1127-1174`)
under `M_c`. -/
theorem blockwise_bac_composition_correlated {r₁ r₂ ι₁ ι₂ : Type*} [Finite r₁] [Finite r₂]
    [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {HX₁ HZ₁ : Matrix r₁ ι₁ (ZMod 2)} {HX₂ HZ₂ : Matrix r₂ ι₂ (ZMod 2)}
    (hsymp₁ : IsSymplecticCheckPair HX₁ HZ₁) (hsymp₂ : IsSymplecticCheckPair HX₂ HZ₂)
    (hli₁ : LinearIndependent (ZMod 2) (fun i : r₁ ↦ (HX₁.row i, HZ₁.row i)))
    (hli₂ : LinearIndependent (ZMod 2) (fun j : r₂ ↦ (HX₂.row j, HZ₂.row j)))
    {k₁ k₂ : ℕ}
    (hdim₁ : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX₁ HZ₁)) = 2 ^ k₁)
    (hdim₂ : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX₂ HZ₂)) = 2 ^ k₂)
    (hd₁ : stabilizerMinDist (checkStabilizerSubgroup HX₁ HZ₁) = 3)
    (hd₂ : stabilizerMinDist (checkStabilizerSubgroup HX₂ HZ₂) = 3)
    {seqs₁ : r₁ → PauliSeq ι₁} {seqs₂ : r₂ → PauliSeq ι₂}
    (hord₁ : IsOrderedBasis HX₁ HZ₁ seqs₁) (hord₂ : IsOrderedBasis HX₂ HZ₂ seqs₂)
    (hft₁ : IsTwoQubitGateFT HX₁ HZ₁ seqs₁) (hft₂ : IsTwoQubitGateFT HX₂ HZ₂ seqs₂) :
    IsSymplecticCheckPair (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂) ∧
      LinearIndependent (ZMod 2) (fun u : r₁ ⊕ r₂ ↦
        ((blockwiseHX HX₁ HX₂).row u, (blockwiseHZ HZ₁ HZ₂).row u)) ∧
      Module.finrank ℂ (stabilizerCodespace
        (checkStabilizerSubgroup (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂))) =
        2 ^ (k₁ + k₂) ∧
      stabilizerMinDist
        (checkStabilizerSubgroup (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂)) = 3 ∧
      IsOrderedBasis (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂) (blockwiseSeqs seqs₁ seqs₂) ∧
      IsTwoQubitGateFT (blockwiseHX HX₁ HX₂) (blockwiseHZ HZ₁ HZ₂)
        (blockwiseSeqs seqs₁ seqs₂) :=
  ⟨isSymplecticCheckPair_blockwise hsymp₁ hsymp₂,
   linearIndependent_blockwise hli₁ hli₂,
   finrank_stabilizerCodespace_blockwise hsymp₁ hsymp₂ hli₁ hli₂ hdim₁ hdim₂,
   stabilizerMinDist_blockwise_eq_three hsymp₁ hsymp₂ hli₁ hli₂ hd₁ hd₂,
   isOrderedBasis_blockwise hord₁ hord₂,
   isTwoQubitGateFT_blockwise hft₁ hft₂⟩

end BlockwiseBAC

/-! ### 3. Prescribed-`k` Extension Theorem (`thm:prescribed-k-extension`, lines 1179–1204) -/

section PrescribedKExtension

private lemma fin_rows_add_k_eq {r n k : ℕ} {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)}
    (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin r ↦ (HX.row i, HZ.row i)))
    (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k) :
    r + k = n := by
  simpa only [Fintype.card_fin] using card_rows_add_k_eq_card_qubits hsymp hli hdim

private lemma reindex_fin_ancillaOnly {r n r' n' k : ℕ} (hr : r = r') (hn : n = n')
    {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin r ↦ (HX.row i, HZ.row i)))
    (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3)
    {seqs : Fin r → PauliSeq (Fin n)} (hord : IsOrderedBasis HX HZ seqs)
    (hft : IsOneQubitAncillaFT HX HZ seqs) :
    ∃ (HX' HZ' : Matrix (Fin r') (Fin n') (ZMod 2)) (seqs' : Fin r' → PauliSeq (Fin n')),
      IsSymplecticCheckPair HX' HZ' ∧
      LinearIndependent (ZMod 2) (fun i : Fin r' ↦ (HX'.row i, HZ'.row i)) ∧
      Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX' HZ')) = 2 ^ k ∧
      stabilizerMinDist (checkStabilizerSubgroup HX' HZ') = 3 ∧
      IsOrderedBasis HX' HZ' seqs' ∧
      IsOneQubitAncillaFT HX' HZ' seqs' := by
  let eR := finCongr hr; let eQ := finCongr hn
  exact ⟨HX.submatrix eR.symm eQ.symm, HZ.submatrix eR.symm eQ.symm, reindexSeqs eR eQ seqs,
    (isSymplecticCheckPair_submatrix eR eQ).mpr hsymp, linearIndependent_submatrix eR eQ hli,
    (finrank_stabilizerCodespace_submatrix eR eQ hsymp hli).trans hdim,
    (stabilizerMinDist_submatrix_eq eR eQ hsymp hli).trans hd,
    isOrderedBasis_reindex eR eQ hord, isOneQubitAncillaFT_reindex eR eQ hft⟩

private lemma reindex_fin_correlated {r n r' n' k : ℕ} (hr : r = r') (hn : n = n')
    {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin r ↦ (HX.row i, HZ.row i)))
    (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3)
    {seqs : Fin r → PauliSeq (Fin n)} (hord : IsOrderedBasis HX HZ seqs)
    (hft : IsTwoQubitGateFT HX HZ seqs) :
    ∃ (HX' HZ' : Matrix (Fin r') (Fin n') (ZMod 2)) (seqs' : Fin r' → PauliSeq (Fin n')),
      IsSymplecticCheckPair HX' HZ' ∧
      LinearIndependent (ZMod 2) (fun i : Fin r' ↦ (HX'.row i, HZ'.row i)) ∧
      Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX' HZ')) = 2 ^ k ∧
      stabilizerMinDist (checkStabilizerSubgroup HX' HZ') = 3 ∧
      IsOrderedBasis HX' HZ' seqs' ∧
      IsTwoQubitGateFT HX' HZ' seqs' := by
  let eR := finCongr hr; let eQ := finCongr hn
  exact ⟨HX.submatrix eR.symm eQ.symm, HZ.submatrix eR.symm eQ.symm, reindexSeqs eR eQ seqs,
    (isSymplecticCheckPair_submatrix eR eQ).mpr hsymp, linearIndependent_submatrix eR eQ hli,
    (finrank_stabilizerCodespace_submatrix eR eQ hsymp hli).trans hdim,
    (stabilizerMinDist_submatrix_eq eR eQ hsymp hli).trans hd,
    isOrderedBasis_reindex eR eQ hord, isTwoQubitGateFT_reindex eR eQ hft⟩

private lemma blockwise_fin_ancillaOnly {r₁ n₁ k₁ r₂ n₂ k₂ : ℕ}
    {HX₁ HZ₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {HX₂ HZ₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (hsymp₁ : IsSymplecticCheckPair HX₁ HZ₁) (hsymp₂ : IsSymplecticCheckPair HX₂ HZ₂)
    (hli₁ : LinearIndependent (ZMod 2) (fun i : Fin r₁ ↦ (HX₁.row i, HZ₁.row i)))
    (hli₂ : LinearIndependent (ZMod 2) (fun j : Fin r₂ ↦ (HX₂.row j, HZ₂.row j)))
    (hdim₁ : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX₁ HZ₁)) = 2 ^ k₁)
    (hdim₂ : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX₂ HZ₂)) = 2 ^ k₂)
    (hd₁ : stabilizerMinDist (checkStabilizerSubgroup HX₁ HZ₁) = 3)
    (hd₂ : stabilizerMinDist (checkStabilizerSubgroup HX₂ HZ₂) = 3)
    {seqs₁ : Fin r₁ → PauliSeq (Fin n₁)} {seqs₂ : Fin r₂ → PauliSeq (Fin n₂)}
    (hord₁ : IsOrderedBasis HX₁ HZ₁ seqs₁) (hord₂ : IsOrderedBasis HX₂ HZ₂ seqs₂)
    (hft₁ : IsOneQubitAncillaFT HX₁ HZ₁ seqs₁) (hft₂ : IsOneQubitAncillaFT HX₂ HZ₂ seqs₂) :
    ∃ (HX' HZ' : Matrix (Fin (r₁ + r₂)) (Fin (n₁ + n₂)) (ZMod 2))
      (seqs' : Fin (r₁ + r₂) → PauliSeq (Fin (n₁ + n₂))),
      IsSymplecticCheckPair HX' HZ' ∧
      LinearIndependent (ZMod 2) (fun i : Fin (r₁ + r₂) ↦ (HX'.row i, HZ'.row i)) ∧
      Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX' HZ')) = 2 ^ (k₁ + k₂) ∧
      stabilizerMinDist (checkStabilizerSubgroup HX' HZ') = 3 ∧
      IsOrderedBasis HX' HZ' seqs' ∧
      IsOneQubitAncillaFT HX' HZ' seqs' := by
  obtain ⟨hsymp, hli, hdim, hd, hord, hft⟩ :=
    blockwise_bac_composition_ancillaOnly hsymp₁ hsymp₂ hli₁ hli₂ hdim₁ hdim₂ hd₁ hd₂
      hord₁ hord₂ hft₁ hft₂
  let eR : Fin r₁ ⊕ Fin r₂ ≃ Fin (r₁ + r₂) := finSumFinEquiv
  let eQ : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂) := finSumFinEquiv
  exact ⟨(blockwiseHX HX₁ HX₂).submatrix eR.symm eQ.symm,
    (blockwiseHZ HZ₁ HZ₂).submatrix eR.symm eQ.symm,
    reindexSeqs eR eQ (blockwiseSeqs seqs₁ seqs₂),
    (isSymplecticCheckPair_submatrix eR eQ).mpr hsymp, linearIndependent_submatrix eR eQ hli,
    (finrank_stabilizerCodespace_submatrix eR eQ hsymp hli).trans hdim,
    (stabilizerMinDist_submatrix_eq eR eQ hsymp hli).trans hd,
    isOrderedBasis_reindex eR eQ hord, isOneQubitAncillaFT_reindex eR eQ hft⟩

private lemma blockwise_fin_correlated {r₁ n₁ k₁ r₂ n₂ k₂ : ℕ}
    {HX₁ HZ₁ : Matrix (Fin r₁) (Fin n₁) (ZMod 2)} {HX₂ HZ₂ : Matrix (Fin r₂) (Fin n₂) (ZMod 2)}
    (hsymp₁ : IsSymplecticCheckPair HX₁ HZ₁) (hsymp₂ : IsSymplecticCheckPair HX₂ HZ₂)
    (hli₁ : LinearIndependent (ZMod 2) (fun i : Fin r₁ ↦ (HX₁.row i, HZ₁.row i)))
    (hli₂ : LinearIndependent (ZMod 2) (fun j : Fin r₂ ↦ (HX₂.row j, HZ₂.row j)))
    (hdim₁ : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX₁ HZ₁)) = 2 ^ k₁)
    (hdim₂ : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX₂ HZ₂)) = 2 ^ k₂)
    (hd₁ : stabilizerMinDist (checkStabilizerSubgroup HX₁ HZ₁) = 3)
    (hd₂ : stabilizerMinDist (checkStabilizerSubgroup HX₂ HZ₂) = 3)
    {seqs₁ : Fin r₁ → PauliSeq (Fin n₁)} {seqs₂ : Fin r₂ → PauliSeq (Fin n₂)}
    (hord₁ : IsOrderedBasis HX₁ HZ₁ seqs₁) (hord₂ : IsOrderedBasis HX₂ HZ₂ seqs₂)
    (hft₁ : IsTwoQubitGateFT HX₁ HZ₁ seqs₁) (hft₂ : IsTwoQubitGateFT HX₂ HZ₂ seqs₂) :
    ∃ (HX' HZ' : Matrix (Fin (r₁ + r₂)) (Fin (n₁ + n₂)) (ZMod 2))
      (seqs' : Fin (r₁ + r₂) → PauliSeq (Fin (n₁ + n₂))),
      IsSymplecticCheckPair HX' HZ' ∧
      LinearIndependent (ZMod 2) (fun i : Fin (r₁ + r₂) ↦ (HX'.row i, HZ'.row i)) ∧
      Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX' HZ')) = 2 ^ (k₁ + k₂) ∧
      stabilizerMinDist (checkStabilizerSubgroup HX' HZ') = 3 ∧
      IsOrderedBasis HX' HZ' seqs' ∧
      IsTwoQubitGateFT HX' HZ' seqs' := by
  obtain ⟨hsymp, hli, hdim, hd, hord, hft⟩ :=
    blockwise_bac_composition_correlated hsymp₁ hsymp₂ hli₁ hli₂ hdim₁ hdim₂ hd₁ hd₂
      hord₁ hord₂ hft₁ hft₂
  let eR : Fin r₁ ⊕ Fin r₂ ≃ Fin (r₁ + r₂) := finSumFinEquiv
  let eQ : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂) := finSumFinEquiv
  exact ⟨(blockwiseHX HX₁ HX₂).submatrix eR.symm eQ.symm,
    (blockwiseHZ HZ₁ HZ₂).submatrix eR.symm eQ.symm,
    reindexSeqs eR eQ (blockwiseSeqs seqs₁ seqs₂),
    (isSymplecticCheckPair_submatrix eR eQ).mpr hsymp, linearIndependent_submatrix eR eQ hli,
    (finrank_stabilizerCodespace_submatrix eR eQ hsymp hli).trans hdim,
    (stabilizerMinDist_submatrix_eq eR eQ hsymp hli).trans hd,
    isOrderedBasis_reindex eR eQ hord, isTwoQubitGateFT_reindex eR eQ hft⟩

private lemma iterate_blockwise_ancillaOnly {r n k : ℕ}
    {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin r ↦ (HX.row i, HZ.row i)))
    (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3)
    {seqs : Fin r → PauliSeq (Fin n)} (hord : IsOrderedBasis HX HZ seqs)
    (hft : IsOneQubitAncillaFT HX HZ seqs) (m : ℕ) :
    ∃ (HX' HZ' : Matrix (Fin ((m + 1) * r)) (Fin ((m + 1) * n)) (ZMod 2))
      (seqs' : Fin ((m + 1) * r) → PauliSeq (Fin ((m + 1) * n))),
      IsSymplecticCheckPair HX' HZ' ∧
      LinearIndependent (ZMod 2) (fun i : Fin ((m + 1) * r) ↦ (HX'.row i, HZ'.row i)) ∧
      Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX' HZ')) =
        2 ^ ((m + 1) * k) ∧
      stabilizerMinDist (checkStabilizerSubgroup HX' HZ') = 3 ∧
      IsOrderedBasis HX' HZ' seqs' ∧
      IsOneQubitAncillaFT HX' HZ' seqs' := by
  induction m with
  | zero =>
    exact reindex_fin_ancillaOnly (one_mul r).symm (one_mul n).symm hsymp hli
      (by simpa [one_mul] using hdim) hd hord hft
  | succ m ih =>
    obtain ⟨HXm, HZm, seqsm, hsympm, hlim, hdimm, hdm, hordm, hftm⟩ := ih
    obtain ⟨HXb, HZb, seqsb, hsympb, hlib, hdimb, hdb, hordb, hftb⟩ :=
      blockwise_fin_ancillaOnly hsympm hsymp hlim hli hdimm hdim hdm hd hordm hord hftm hft
    exact reindex_fin_ancillaOnly (add_one_mul (m + 1) r).symm (add_one_mul (m + 1) n).symm
      hsympb hlib (by simpa [add_one_mul] using hdimb) hdb hordb hftb

private lemma iterate_blockwise_correlated {r n k : ℕ}
    {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin r ↦ (HX.row i, HZ.row i)))
    (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3)
    {seqs : Fin r → PauliSeq (Fin n)} (hord : IsOrderedBasis HX HZ seqs)
    (hft : IsTwoQubitGateFT HX HZ seqs) (m : ℕ) :
    ∃ (HX' HZ' : Matrix (Fin ((m + 1) * r)) (Fin ((m + 1) * n)) (ZMod 2))
      (seqs' : Fin ((m + 1) * r) → PauliSeq (Fin ((m + 1) * n))),
      IsSymplecticCheckPair HX' HZ' ∧
      LinearIndependent (ZMod 2) (fun i : Fin ((m + 1) * r) ↦ (HX'.row i, HZ'.row i)) ∧
      Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX' HZ')) =
        2 ^ ((m + 1) * k) ∧
      stabilizerMinDist (checkStabilizerSubgroup HX' HZ') = 3 ∧
      IsOrderedBasis HX' HZ' seqs' ∧
      IsTwoQubitGateFT HX' HZ' seqs' := by
  induction m with
  | zero =>
    exact reindex_fin_correlated (one_mul r).symm (one_mul n).symm hsymp hli
      (by simpa [one_mul] using hdim) hd hord hft
  | succ m ih =>
    obtain ⟨HXm, HZm, seqsm, hsympm, hlim, hdimm, hdm, hordm, hftm⟩ := ih
    obtain ⟨HXb, HZb, seqsb, hsympb, hlib, hdimb, hdb, hordb, hftb⟩ :=
      blockwise_fin_correlated hsympm hsymp hlim hli hdimm hdim hdm hd hordm hord hftm hft
    exact reindex_fin_correlated (add_one_mul (m + 1) r).symm (add_one_mul (m + 1) n).symm
      hsympb hlib (by simpa [add_one_mul] using hdimb) hdb hordb hftb

private lemma append_seed_ancillaOnly {R N K r₀ n₀ : ℕ}
    {HX HZ : Matrix (Fin R) (Fin N) (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin R ↦ (HX.row i, HZ.row i)))
    (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ K)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3)
    {seqs : Fin R → PauliSeq (Fin N)} (hord : IsOrderedBasis HX HZ seqs)
    (hft : IsOneQubitAncillaFT HX HZ seqs)
    {HX₀ HZ₀ : Matrix (Fin r₀) (Fin n₀) (ZMod 2)} (hsymp₀ : IsSymplecticCheckPair HX₀ HZ₀)
    (hli₀ : LinearIndependent (ZMod 2) (fun i : Fin r₀ ↦ (HX₀.row i, HZ₀.row i)))
    (hdim₀ : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX₀ HZ₀)) = 2)
    (hd₀ : stabilizerMinDist (checkStabilizerSubgroup HX₀ HZ₀) = 3)
    {seqs₀ : Fin r₀ → PauliSeq (Fin n₀)} (hord₀ : IsOrderedBasis HX₀ HZ₀ seqs₀)
    (hft₀ : IsOneQubitAncillaFT HX₀ HZ₀ seqs₀) (b : ℕ) :
    ∃ (HX' HZ' : Matrix (Fin (R + b * r₀)) (Fin (N + b * n₀)) (ZMod 2))
      (seqs' : Fin (R + b * r₀) → PauliSeq (Fin (N + b * n₀))),
      IsSymplecticCheckPair HX' HZ' ∧
      LinearIndependent (ZMod 2) (fun i : Fin (R + b * r₀) ↦ (HX'.row i, HZ'.row i)) ∧
      Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX' HZ')) = 2 ^ (K + b) ∧
      stabilizerMinDist (checkStabilizerSubgroup HX' HZ') = 3 ∧
      IsOrderedBasis HX' HZ' seqs' ∧
      IsOneQubitAncillaFT HX' HZ' seqs' := by
  induction b with
  | zero =>
    exact reindex_fin_ancillaOnly (by omega) (by omega) hsymp hli
      (by simpa using hdim) hd hord hft
  | succ b ih =>
    obtain ⟨HXb, HZb, seqsb, hsympb, hlib, hdimb, hdb, hordb, hftb⟩ := ih
    obtain ⟨HXc, HZc, seqsc, hsympc, hlic, hdimc, hdc, hordc, hftc⟩ :=
      blockwise_fin_ancillaOnly hsympb hsymp₀ hlib hli₀ hdimb (hdim₀.trans (pow_one 2).symm)
        hdb hd₀ hordb hord₀ hftb hft₀
    exact reindex_fin_ancillaOnly (by ring) (by ring) hsympc hlic
      (by simpa [add_assoc] using hdimc) hdc hordc hftc

private lemma append_seed_correlated {R N K r₀ n₀ : ℕ}
    {HX HZ : Matrix (Fin R) (Fin N) (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin R ↦ (HX.row i, HZ.row i)))
    (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ K)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3)
    {seqs : Fin R → PauliSeq (Fin N)} (hord : IsOrderedBasis HX HZ seqs)
    (hft : IsTwoQubitGateFT HX HZ seqs)
    {HX₀ HZ₀ : Matrix (Fin r₀) (Fin n₀) (ZMod 2)} (hsymp₀ : IsSymplecticCheckPair HX₀ HZ₀)
    (hli₀ : LinearIndependent (ZMod 2) (fun i : Fin r₀ ↦ (HX₀.row i, HZ₀.row i)))
    (hdim₀ : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX₀ HZ₀)) = 2)
    (hd₀ : stabilizerMinDist (checkStabilizerSubgroup HX₀ HZ₀) = 3)
    {seqs₀ : Fin r₀ → PauliSeq (Fin n₀)} (hord₀ : IsOrderedBasis HX₀ HZ₀ seqs₀)
    (hft₀ : IsTwoQubitGateFT HX₀ HZ₀ seqs₀) (b : ℕ) :
    ∃ (HX' HZ' : Matrix (Fin (R + b * r₀)) (Fin (N + b * n₀)) (ZMod 2))
      (seqs' : Fin (R + b * r₀) → PauliSeq (Fin (N + b * n₀))),
      IsSymplecticCheckPair HX' HZ' ∧
      LinearIndependent (ZMod 2) (fun i : Fin (R + b * r₀) ↦ (HX'.row i, HZ'.row i)) ∧
      Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX' HZ')) = 2 ^ (K + b) ∧
      stabilizerMinDist (checkStabilizerSubgroup HX' HZ') = 3 ∧
      IsOrderedBasis HX' HZ' seqs' ∧
      IsTwoQubitGateFT HX' HZ' seqs' := by
  induction b with
  | zero =>
    exact reindex_fin_correlated (by omega) (by omega) hsymp hli
      (by simpa using hdim) hd hord hft
  | succ b ih =>
    obtain ⟨HXb, HZb, seqsb, hsympb, hlib, hdimb, hdb, hordb, hftb⟩ := ih
    obtain ⟨HXc, HZc, seqsc, hsympc, hlic, hdimc, hdc, hordc, hftc⟩ :=
      blockwise_fin_correlated hsympb hsymp₀ hlib hli₀ hdimb (hdim₀.trans (pow_one 2).symm)
        hdb hd₀ hordb hord₀ hftb hft₀
    exact reindex_fin_correlated (by ring) (by ring) hsympc hlic
      (by simpa [add_assoc] using hdimc) hdc hordc hftc

private lemma two_seed_compose_and_extend_ancillaOnly {r n k r₀ n₀ a b k' n' : ℕ}
    {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin r ↦ (HX.row i, HZ.row i)))
    (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3)
    {seqs : Fin r → PauliSeq (Fin n)} (hord : IsOrderedBasis HX HZ seqs)
    (hft : IsOneQubitAncillaFT HX HZ seqs)
    {HX₀ HZ₀ : Matrix (Fin r₀) (Fin n₀) (ZMod 2)} (hsymp₀ : IsSymplecticCheckPair HX₀ HZ₀)
    (hli₀ : LinearIndependent (ZMod 2) (fun i : Fin r₀ ↦ (HX₀.row i, HZ₀.row i)))
    (hdim₀ : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX₀ HZ₀)) = 2)
    (hd₀ : stabilizerMinDist (checkStabilizerSubgroup HX₀ HZ₀) = 3)
    {seqs₀ : Fin r₀ → PauliSeq (Fin n₀)} (hord₀ : IsOrderedBasis HX₀ HZ₀ seqs₀)
    (hft₀ : IsOneQubitAncillaFT HX₀ HZ₀ seqs₀)
    (ha : 1 ≤ a) (hab : a * k + b = k') (hn' : a * n + b * n₀ ≤ n') :
    ∃ (HX' HZ' : Matrix (Fin (n' - k')) (Fin n') (ZMod 2))
      (seqs' : Fin (n' - k') → PauliSeq (Fin n')),
      IsSymplecticCheckPair HX' HZ' ∧
      LinearIndependent (ZMod 2) (fun i : Fin (n' - k') ↦ (HX'.row i, HZ'.row i)) ∧
      Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX' HZ')) = 2 ^ k' ∧
      stabilizerMinDist (checkStabilizerSubgroup HX' HZ') = 3 ∧
      IsOrderedBasis HX' HZ' seqs' ∧
      IsOneQubitAncillaFT HX' HZ' seqs' := by
  have hrk := fin_rows_add_k_eq hsymp hli hdim
  have hrk₀ := fin_rows_add_k_eq hsymp₀ hli₀ (by simpa using hdim₀ :
    Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX₀ HZ₀)) = 2 ^ 1)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, a = m + 1 := ⟨a - 1, by omega⟩
  obtain ⟨HXa, HZa, seqsa, hsympa, hlia, hdima, hda, horda, hfta⟩ :=
    iterate_blockwise_ancillaOnly hsymp hli hdim hd hord hft m
  obtain ⟨HXb, HZb, seqsb, hsympb, hlib, hdimb, hdb, hordb, hftb⟩ :=
    append_seed_ancillaOnly hsympa hlia hdima hda horda hfta hsymp₀ hli₀ hdim₀ hd₀ hord₀ hft₀ b
  have hsum_eq : (m + 1) * r + b * r₀ + k' = (m + 1) * n + b * n₀ := by
    calc (m + 1) * r + b * r₀ + k'
        = (m + 1) * r + b * r₀ + ((m + 1) * k + b) := by rw [hab]
      _ = (m + 1) * (r + k) + b * (r₀ + 1) := by ring
      _ = (m + 1) * n + b * n₀ := by rw [hrk, hrk₀]
  obtain ⟨HXp, HZp, seqsp, hsympp, hlip, hdimp, hdp, hordp, hftp⟩ :=
    repeated_pendant_extension_ancillaOnly hsympb hlib hdimb hdb hordb hftb
      (n' - ((m + 1) * n + b * n₀))
  exact reindex_fin_ancillaOnly (by omega) (by omega) hsympp hlip
    (by simpa [hab] using hdimp) hdp hordp hftp

private lemma two_seed_compose_and_extend_correlated {r n k r₀ n₀ a b k' n' : ℕ}
    {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin r ↦ (HX.row i, HZ.row i)))
    (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3)
    {seqs : Fin r → PauliSeq (Fin n)} (hord : IsOrderedBasis HX HZ seqs)
    (hft : IsTwoQubitGateFT HX HZ seqs)
    {HX₀ HZ₀ : Matrix (Fin r₀) (Fin n₀) (ZMod 2)} (hsymp₀ : IsSymplecticCheckPair HX₀ HZ₀)
    (hli₀ : LinearIndependent (ZMod 2) (fun i : Fin r₀ ↦ (HX₀.row i, HZ₀.row i)))
    (hdim₀ : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX₀ HZ₀)) = 2)
    (hd₀ : stabilizerMinDist (checkStabilizerSubgroup HX₀ HZ₀) = 3)
    {seqs₀ : Fin r₀ → PauliSeq (Fin n₀)} (hord₀ : IsOrderedBasis HX₀ HZ₀ seqs₀)
    (hft₀ : IsTwoQubitGateFT HX₀ HZ₀ seqs₀)
    (ha : 1 ≤ a) (hab : a * k + b = k') (hn' : a * n + b * n₀ ≤ n') :
    ∃ (HX' HZ' : Matrix (Fin (n' - k')) (Fin n') (ZMod 2))
      (seqs' : Fin (n' - k') → PauliSeq (Fin n')),
      IsSymplecticCheckPair HX' HZ' ∧
      LinearIndependent (ZMod 2) (fun i : Fin (n' - k') ↦ (HX'.row i, HZ'.row i)) ∧
      Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX' HZ')) = 2 ^ k' ∧
      stabilizerMinDist (checkStabilizerSubgroup HX' HZ') = 3 ∧
      IsOrderedBasis HX' HZ' seqs' ∧
      IsTwoQubitGateFT HX' HZ' seqs' := by
  have hrk := fin_rows_add_k_eq hsymp hli hdim
  have hrk₀ := fin_rows_add_k_eq hsymp₀ hli₀ (by simpa using hdim₀ :
    Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX₀ HZ₀)) = 2 ^ 1)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, a = m + 1 := ⟨a - 1, by omega⟩
  obtain ⟨HXa, HZa, seqsa, hsympa, hlia, hdima, hda, horda, hfta⟩ :=
    iterate_blockwise_correlated hsymp hli hdim hd hord hft m
  obtain ⟨HXb, HZb, seqsb, hsympb, hlib, hdimb, hdb, hordb, hftb⟩ :=
    append_seed_correlated hsympa hlia hdima hda horda hfta hsymp₀ hli₀ hdim₀ hd₀ hord₀ hft₀ b
  have hsum_eq : (m + 1) * r + b * r₀ + k' = (m + 1) * n + b * n₀ := by
    calc (m + 1) * r + b * r₀ + k'
        = (m + 1) * r + b * r₀ + ((m + 1) * k + b) := by rw [hab]
      _ = (m + 1) * (r + k) + b * (r₀ + 1) := by ring
      _ = (m + 1) * n + b * n₀ := by rw [hrk, hrk₀]
  obtain ⟨HXp, HZp, seqsp, hsympp, hlip, hdimp, hdp, hordp, hftp⟩ :=
    repeated_pendant_extension_correlated hsympb hlib hdimb hdb hordb hftb
      (n' - ((m + 1) * n + b * n₀))
  exact reindex_fin_correlated (by omega) (by omega) hsympp hlip
    (by simpa [hab] using hdimp) hdp hordp hftp

/-- Prescribed-`k` extension (`thm:prescribed-k-extension`, `revised4_arxiv.tex:1179-1204`)
under `M_a`: combining an `[[n, k, 3]]` BAC with `k' - k` copies of an `[[n₀, 1, 3]]`
seed BAC and `n' - (n + n₀ * (k' - k))` pendant extensions yields an `[[n', k', 3]]` BAC under
`M_a`. -/
theorem prescribed_k_extension_ancillaOnly {r n k r₀ n₀ : ℕ}
    {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin r ↦ (HX.row i, HZ.row i)))
    (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3)
    {seqs : Fin r → PauliSeq (Fin n)} (hord : IsOrderedBasis HX HZ seqs)
    (hft : IsOneQubitAncillaFT HX HZ seqs)
    {HX₀ HZ₀ : Matrix (Fin r₀) (Fin n₀) (ZMod 2)} (hsymp₀ : IsSymplecticCheckPair HX₀ HZ₀)
    (hli₀ : LinearIndependent (ZMod 2) (fun i : Fin r₀ ↦ (HX₀.row i, HZ₀.row i)))
    (hdim₀ : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX₀ HZ₀)) = 2)
    (hd₀ : stabilizerMinDist (checkStabilizerSubgroup HX₀ HZ₀) = 3)
    {seqs₀ : Fin r₀ → PauliSeq (Fin n₀)} (hord₀ : IsOrderedBasis HX₀ HZ₀ seqs₀)
    (hft₀ : IsOneQubitAncillaFT HX₀ HZ₀ seqs₀)
    {k' n' : ℕ} (hk' : k < k') (hn' : n + n₀ * (k' - k) ≤ n') :
    ∃ (HX' HZ' : Matrix (Fin (n' - k')) (Fin n') (ZMod 2))
      (seqs' : Fin (n' - k') → PauliSeq (Fin n')),
      IsSymplecticCheckPair HX' HZ' ∧
      LinearIndependent (ZMod 2) (fun i : Fin (n' - k') ↦ (HX'.row i, HZ'.row i)) ∧
      Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX' HZ')) = 2 ^ k' ∧
      stabilizerMinDist (checkStabilizerSubgroup HX' HZ') = 3 ∧
      IsOrderedBasis HX' HZ' seqs' ∧
      IsOneQubitAncillaFT HX' HZ' seqs' :=
  two_seed_compose_and_extend_ancillaOnly hsymp hli hdim hd hord hft hsymp₀ hli₀ hdim₀ hd₀
    hord₀ hft₀ (a := 1) (b := k' - k) le_rfl (by omega) (by linarith)

/-- Prescribed-`k` extension (`thm:prescribed-k-extension`, `revised4_arxiv.tex:1179-1204`)
under `M_c`. -/
theorem prescribed_k_extension_correlated {r n k r₀ n₀ : ℕ}
    {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin r ↦ (HX.row i, HZ.row i)))
    (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3)
    {seqs : Fin r → PauliSeq (Fin n)} (hord : IsOrderedBasis HX HZ seqs)
    (hft : IsTwoQubitGateFT HX HZ seqs)
    {HX₀ HZ₀ : Matrix (Fin r₀) (Fin n₀) (ZMod 2)} (hsymp₀ : IsSymplecticCheckPair HX₀ HZ₀)
    (hli₀ : LinearIndependent (ZMod 2) (fun i : Fin r₀ ↦ (HX₀.row i, HZ₀.row i)))
    (hdim₀ : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX₀ HZ₀)) = 2)
    (hd₀ : stabilizerMinDist (checkStabilizerSubgroup HX₀ HZ₀) = 3)
    {seqs₀ : Fin r₀ → PauliSeq (Fin n₀)} (hord₀ : IsOrderedBasis HX₀ HZ₀ seqs₀)
    (hft₀ : IsTwoQubitGateFT HX₀ HZ₀ seqs₀)
    {k' n' : ℕ} (hk' : k < k') (hn' : n + n₀ * (k' - k) ≤ n') :
    ∃ (HX' HZ' : Matrix (Fin (n' - k')) (Fin n') (ZMod 2))
      (seqs' : Fin (n' - k') → PauliSeq (Fin n')),
      IsSymplecticCheckPair HX' HZ' ∧
      LinearIndependent (ZMod 2) (fun i : Fin (n' - k') ↦ (HX'.row i, HZ'.row i)) ∧
      Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX' HZ')) = 2 ^ k' ∧
      stabilizerMinDist (checkStabilizerSubgroup HX' HZ') = 3 ∧
      IsOrderedBasis HX' HZ' seqs' ∧
      IsTwoQubitGateFT HX' HZ' seqs' :=
  two_seed_compose_and_extend_correlated hsymp hli hdim hd hord hft hsymp₀ hli₀ hdim₀ hd₀
    hord₀ hft₀ (a := 1) (b := k' - k) le_rfl (by omega) (by linarith)

end PrescribedKExtension

/-! ### 4. Model-Specific Seed Bounds (`cor:model-specific-seed-bounds`, lines 1206–1224) -/

section ModelSpecificBounds

/-- Model-specific seed bound (`cor:model-specific-seed-bounds`,
`revised4_arxiv.tex:1210-1216`): under `M_a`, using `(hx613, hz613, seqs6)` yields
`[[n', k', 3]]_{BAC}` for every `k' > k` and `n' ≥ n + 6 * (k' - k)`. -/
theorem corollary_ancillaOnly_seed_bound {r n k : ℕ}
    {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin r ↦ (HX.row i, HZ.row i)))
    (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3)
    {seqs : Fin r → PauliSeq (Fin n)} (hord : IsOrderedBasis HX HZ seqs)
    (hft : IsOneQubitAncillaFT HX HZ seqs)
    {k' n' : ℕ} (hk' : k < k') (hn' : n + 6 * (k' - k) ≤ n') :
    ∃ (HX' HZ' : Matrix (Fin (n' - k')) (Fin n') (ZMod 2))
      (seqs' : Fin (n' - k') → PauliSeq (Fin n')),
      IsSymplecticCheckPair HX' HZ' ∧
      LinearIndependent (ZMod 2) (fun i : Fin (n' - k') ↦ (HX'.row i, HZ'.row i)) ∧
      Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX' HZ')) = 2 ^ k' ∧
      stabilizerMinDist (checkStabilizerSubgroup HX' HZ') = 3 ∧
      IsOrderedBasis HX' HZ' seqs' ∧
      IsOneQubitAncillaFT HX' HZ' seqs' :=
  prescribed_k_extension_ancillaOnly hsymp hli hdim hd hord hft
    isSymplecticCheckPair_code613 linearIndependent_code613 finrank_stabilizerCodespace_code613
    stabilizerMinDist_code613 isOrderedBasis_code613 isOneQubitAncillaFT_code613 hk' hn'

/-- Model-specific seed bound (`cor:model-specific-seed-bounds`,
`revised4_arxiv.tex:1217-1223`): under `M_c`, using `(hx713, hz713, seqs7)` yields
`[[n', k', 3]]_{BAC}` for every `k' > k` and `n' ≥ n + 7 * (k' - k)`. -/
theorem corollary_correlated_seed_bound {r n k : ℕ}
    {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin r ↦ (HX.row i, HZ.row i)))
    (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3)
    {seqs : Fin r → PauliSeq (Fin n)} (hord : IsOrderedBasis HX HZ seqs)
    (hft : IsTwoQubitGateFT HX HZ seqs)
    {k' n' : ℕ} (hk' : k < k') (hn' : n + 7 * (k' - k) ≤ n') :
    ∃ (HX' HZ' : Matrix (Fin (n' - k')) (Fin n') (ZMod 2))
      (seqs' : Fin (n' - k') → PauliSeq (Fin n')),
      IsSymplecticCheckPair HX' HZ' ∧
      LinearIndependent (ZMod 2) (fun i : Fin (n' - k') ↦ (HX'.row i, HZ'.row i)) ∧
      Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX' HZ')) = 2 ^ k' ∧
      stabilizerMinDist (checkStabilizerSubgroup HX' HZ') = 3 ∧
      IsOrderedBasis HX' HZ' seqs' ∧
      IsTwoQubitGateFT HX' HZ' seqs' :=
  prescribed_k_extension_correlated hsymp hli hdim hd hord hft
    isSymplecticCheckPair_code713 linearIndependent_code713 finrank_stabilizerCodespace_code713
    stabilizerMinDist_code713 isOrderedBasis_code713 isTwoQubitGateFT_code713 hk' hn'

end ModelSpecificBounds

/-! ### 5. Two-Seed Minimum Base Length Formula (`revised4_arxiv.tex:1233-1242`) -/

section TwoSeedMinimum

/-- Minimum physical length `N_{two-seed}(k')` generated by at least one copy of an `[[n,k,3]]`
code and `b ≥ 0` copies of an `[[n₀,1,3]]` seed (`revised4_arxiv.tex:1235`). -/
@[nolint defsWithUnderscore]
noncomputable def twoSeedMinBaseLength (n k n₀ k' : ℕ) : ℕ :=
  sInf { m : ℕ | ∃ (a b : ℕ), 1 ≤ a ∧ a * k + b = k' ∧ m = a * n + b * n₀ }

theorem twoSeedMinBaseLength_def (n k n₀ k' : ℕ) :
    twoSeedMinBaseLength n k n₀ k' =
      sInf { m : ℕ | ∃ (a b : ℕ), 1 ≤ a ∧ a * k + b = k' ∧ m = a * n + b * n₀ } := by rfl

theorem twoSeedMinBaseLength_le {n k n₀ k' a b : ℕ} (ha : 1 ≤ a) (hab : a * k + b = k') :
    twoSeedMinBaseLength n k n₀ k' ≤ a * n + b * n₀ :=
  Nat.sInf_le ⟨a, b, ha, hab, rfl⟩

theorem twoSeedMinBaseLength_achieved {n k n₀ k' : ℕ} (hk : k ≤ k') :
    ∃ a b : ℕ, 1 ≤ a ∧ a * k + b = k' ∧ a * n + b * n₀ = twoSeedMinBaseLength n k n₀ k' := by
  have hne : { m : ℕ | ∃ (a b : ℕ), 1 ≤ a ∧ a * k + b = k' ∧ m = a * n + b * n₀ }.Nonempty :=
    ⟨1 * n + (k' - k) * n₀, 1, k' - k, le_rfl, by omega, rfl⟩
  obtain ⟨a, b, ha, hab, hm⟩ := Nat.sInf_mem hne
  exact ⟨a, b, ha, hab, hm.symm⟩

theorem twoSeedMinBaseLength_le_singleSeed {n k n₀ k' : ℕ} (hk : k ≤ k') :
    twoSeedMinBaseLength n k n₀ k' ≤ n + n₀ * (k' - k) := by
  simpa [one_mul, mul_comm] using
    twoSeedMinBaseLength_le (n := n) (n₀ := n₀) (a := 1) (b := k' - k) le_rfl (by omega)

/-- Two-seed extension under `M_a`: for every `k' ≥ k` and every
`n' ≥ twoSeedMinBaseLength n k n₀ k'`, a minimizing pair `(a, b)` yields an `[[n', k', 3]]`
`M_a`-BAC via `a`-fold self-composition, `b`-fold seed composition, and pendant extensions. -/
theorem twoSeed_extension_ancillaOnly {r n k r₀ n₀ : ℕ}
    {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin r ↦ (HX.row i, HZ.row i)))
    (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3)
    {seqs : Fin r → PauliSeq (Fin n)} (hord : IsOrderedBasis HX HZ seqs)
    (hft : IsOneQubitAncillaFT HX HZ seqs)
    {HX₀ HZ₀ : Matrix (Fin r₀) (Fin n₀) (ZMod 2)} (hsymp₀ : IsSymplecticCheckPair HX₀ HZ₀)
    (hli₀ : LinearIndependent (ZMod 2) (fun i : Fin r₀ ↦ (HX₀.row i, HZ₀.row i)))
    (hdim₀ : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX₀ HZ₀)) = 2)
    (hd₀ : stabilizerMinDist (checkStabilizerSubgroup HX₀ HZ₀) = 3)
    {seqs₀ : Fin r₀ → PauliSeq (Fin n₀)} (hord₀ : IsOrderedBasis HX₀ HZ₀ seqs₀)
    (hft₀ : IsOneQubitAncillaFT HX₀ HZ₀ seqs₀)
    {k' n' : ℕ} (hk' : k ≤ k') (hn' : twoSeedMinBaseLength n k n₀ k' ≤ n') :
    ∃ (HX' HZ' : Matrix (Fin (n' - k')) (Fin n') (ZMod 2))
      (seqs' : Fin (n' - k') → PauliSeq (Fin n')),
      IsSymplecticCheckPair HX' HZ' ∧
      LinearIndependent (ZMod 2) (fun i : Fin (n' - k') ↦ (HX'.row i, HZ'.row i)) ∧
      Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX' HZ')) = 2 ^ k' ∧
      stabilizerMinDist (checkStabilizerSubgroup HX' HZ') = 3 ∧
      IsOrderedBasis HX' HZ' seqs' ∧
      IsOneQubitAncillaFT HX' HZ' seqs' := by
  obtain ⟨a, b, ha, hab, hmin⟩ := twoSeedMinBaseLength_achieved (n := n) (n₀ := n₀) hk'
  exact two_seed_compose_and_extend_ancillaOnly hsymp hli hdim hd hord hft hsymp₀ hli₀ hdim₀ hd₀
    hord₀ hft₀ ha hab (hmin.trans_le hn')

/-- Two-seed extension under `M_c` (`revised4_arxiv.tex:1233-1242`). -/
theorem twoSeed_extension_correlated {r n k r₀ n₀ : ℕ}
    {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin r ↦ (HX.row i, HZ.row i)))
    (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3)
    {seqs : Fin r → PauliSeq (Fin n)} (hord : IsOrderedBasis HX HZ seqs)
    (hft : IsTwoQubitGateFT HX HZ seqs)
    {HX₀ HZ₀ : Matrix (Fin r₀) (Fin n₀) (ZMod 2)} (hsymp₀ : IsSymplecticCheckPair HX₀ HZ₀)
    (hli₀ : LinearIndependent (ZMod 2) (fun i : Fin r₀ ↦ (HX₀.row i, HZ₀.row i)))
    (hdim₀ : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX₀ HZ₀)) = 2)
    (hd₀ : stabilizerMinDist (checkStabilizerSubgroup HX₀ HZ₀) = 3)
    {seqs₀ : Fin r₀ → PauliSeq (Fin n₀)} (hord₀ : IsOrderedBasis HX₀ HZ₀ seqs₀)
    (hft₀ : IsTwoQubitGateFT HX₀ HZ₀ seqs₀)
    {k' n' : ℕ} (hk' : k ≤ k') (hn' : twoSeedMinBaseLength n k n₀ k' ≤ n') :
    ∃ (HX' HZ' : Matrix (Fin (n' - k')) (Fin n') (ZMod 2))
      (seqs' : Fin (n' - k') → PauliSeq (Fin n')),
      IsSymplecticCheckPair HX' HZ' ∧
      LinearIndependent (ZMod 2) (fun i : Fin (n' - k') ↦ (HX'.row i, HZ'.row i)) ∧
      Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX' HZ')) = 2 ^ k' ∧
      stabilizerMinDist (checkStabilizerSubgroup HX' HZ') = 3 ∧
      IsOrderedBasis HX' HZ' seqs' ∧
      IsTwoQubitGateFT HX' HZ' seqs' := by
  obtain ⟨a, b, ha, hab, hmin⟩ := twoSeedMinBaseLength_achieved (n := n) (n₀ := n₀) hk'
  exact two_seed_compose_and_extend_correlated hsymp hli hdim hd hord hft hsymp₀ hli₀ hdim₀ hd₀
    hord₀ hft₀ ha hab (hmin.trans_le hn')

/-- Two-seed extension under `M_a` specialized to the `[[6,1,3]]` seed (`n₀ = 6`). -/
theorem twoSeed_extension_ancillaOnly_six {r n k : ℕ}
    {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin r ↦ (HX.row i, HZ.row i)))
    (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3)
    {seqs : Fin r → PauliSeq (Fin n)} (hord : IsOrderedBasis HX HZ seqs)
    (hft : IsOneQubitAncillaFT HX HZ seqs)
    {k' n' : ℕ} (hk' : k ≤ k') (hn' : twoSeedMinBaseLength n k 6 k' ≤ n') :
    ∃ (HX' HZ' : Matrix (Fin (n' - k')) (Fin n') (ZMod 2))
      (seqs' : Fin (n' - k') → PauliSeq (Fin n')),
      IsSymplecticCheckPair HX' HZ' ∧
      LinearIndependent (ZMod 2) (fun i : Fin (n' - k') ↦ (HX'.row i, HZ'.row i)) ∧
      Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX' HZ')) = 2 ^ k' ∧
      stabilizerMinDist (checkStabilizerSubgroup HX' HZ') = 3 ∧
      IsOrderedBasis HX' HZ' seqs' ∧
      IsOneQubitAncillaFT HX' HZ' seqs' :=
  twoSeed_extension_ancillaOnly hsymp hli hdim hd hord hft
    isSymplecticCheckPair_code613 linearIndependent_code613 finrank_stabilizerCodespace_code613
    stabilizerMinDist_code613 isOrderedBasis_code613 isOneQubitAncillaFT_code613 hk' hn'

/-- Two-seed extension under `M_c` specialized to the `[[7,1,3]]` seed (`n₀ = 7`). -/
theorem twoSeed_extension_correlated_seven {r n k : ℕ}
    {HX HZ : Matrix (Fin r) (Fin n) (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin r ↦ (HX.row i, HZ.row i)))
    (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3)
    {seqs : Fin r → PauliSeq (Fin n)} (hord : IsOrderedBasis HX HZ seqs)
    (hft : IsTwoQubitGateFT HX HZ seqs)
    {k' n' : ℕ} (hk' : k ≤ k') (hn' : twoSeedMinBaseLength n k 7 k' ≤ n') :
    ∃ (HX' HZ' : Matrix (Fin (n' - k')) (Fin n') (ZMod 2))
      (seqs' : Fin (n' - k') → PauliSeq (Fin n')),
      IsSymplecticCheckPair HX' HZ' ∧
      LinearIndependent (ZMod 2) (fun i : Fin (n' - k') ↦ (HX'.row i, HZ'.row i)) ∧
      Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX' HZ')) = 2 ^ k' ∧
      stabilizerMinDist (checkStabilizerSubgroup HX' HZ') = 3 ∧
      IsOrderedBasis HX' HZ' seqs' ∧
      IsTwoQubitGateFT HX' HZ' seqs' :=
  twoSeed_extension_correlated hsymp hli hdim hd hord hft
    isSymplecticCheckPair_code713 linearIndependent_code713 finrank_stabilizerCodespace_code713
    stabilizerMinDist_code713 isOrderedBasis_code713 isTwoQubitGateFT_code713 hk' hn'

end TwoSeedMinimum

end Papers.arxiv_2501_12072
