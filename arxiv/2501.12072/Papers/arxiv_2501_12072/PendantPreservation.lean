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
public import Papers.arxiv_2501_12072.PendantCode

/-!
# Preservation of the Bare-Ancilla Condition under Pendant Extension (Section 4.2)

Formalization of Section 4.2 (`revised4_arxiv.tex:971-1098`) of `arXiv:2501.12072v4` under
standard Lean axioms:
1. General `Equiv`-reindexing lemmas for symplectic check pairs, codespace dimension, minimum
   distance, ordered bases, `ValidErrorSet`, `IsOneQubitAncillaFT`, and `IsTwoQubitGateFT`.
2. Extended stabilizer interaction ordering `pendantSingleOrder` ($\Pi^{(1)}$) and its ordered-basis
   invariant `isOrderedBasis_pendantSingleOrder`.
3. Lifted error cover `liftedErrorCover` ($\mathcal{A}^{(1)}$, Eq. 15), three closure properties
   `PendantClosureProperties`, and unconditional verification for `M_a` and `M_c`.
4. `validErrorSet_liftedErrorCover` (`lem:lifted-error-validity`), single-step preservation
   (`thm:pendant-bac-preservation`), and inductive extensions `repeated_pendant_extension_*`
   (`cor:repeated-pendant-extension`).
-/

public section

namespace Papers.arxiv_2501_12072

open QuantumCode _root_.Matrix

/-! ### Private Algebraic and Pauli-Sequence Helpers -/

private lemma zmod2_add_self_zero' {α : Type*} (x : α → ZMod 2) : x + x = 0 :=
  funext fun _ ↦ CharTwo.add_self_eq_zero _

private lemma zmod2_pair_add_self' {ι : Type*} (x : (ι → ZMod 2) × (ι → ZMod 2)) : x + x = 0 :=
  Prod.ext (zmod2_add_self_zero' x.1) (zmod2_add_self_zero' x.2)

private lemma zmod2_eq_of_add_eq_zero' {α : Type*} {x y : α → ZMod 2} (h : x + y = 0) :
    x = y := by
  have h1 := congrArg (· + y) h
  simpa only [add_assoc, zmod2_add_self_zero', add_zero, zero_add] using h1

private lemma zmod2_cases_val (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma row_mem_checkRowSpace' {r ι : Type*} [Finite r]
    (HX HZ : Matrix r ι (ZMod 2)) (i : r) :
    (HX.row i, HZ.row i) ∈ checkRowSpace HX HZ := by
  classical
  have : Fintype r := Fintype.ofFinite r
  rw [mem_checkRowSpace_iff]; refine ⟨Pi.single i 1, Prod.ext ?_ ?_⟩ <;>
    (ext q; simp only [Matrix.row_apply, Matrix.vecMul, dotProduct]
     rw [Finset.sum_eq_single i (fun _ _ hji ↦ by simp [Pi.single_eq_of_ne hji])
       (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp)

private lemma pauliLabelPair_sum_inl {ι : Type*} [DecidableEq ι] (q : ι) (p : PauliLabel) :
    pauliLabelPair (Sum.inl q : ι ⊕ Unit) p =
      (Sum.elim (pauliLabelPair q p).1 0, Sum.elim (pauliLabelPair q p).2 0) := by
  apply Prod.ext <;> ext (i | u) <;>
    simp [pauliLabelPair_fst, pauliLabelPair_snd, Pi.single_apply]

private lemma pauliLabelPair_sum_inr {ι : Type*} [DecidableEq ι] (p : PauliLabel) :
    pauliLabelPair (Sum.inr () : ι ⊕ Unit) p =
      (Sum.elim (0 : ι → ZMod 2) (fun _ ↦ p.xBit),
        Sum.elim (0 : ι → ZMod 2) (fun _ ↦ p.zBit)) := by
  apply Prod.ext <;> ext (i | u)
  · simp [pauliLabelPair_fst]
  · cases u; simp [pauliLabelPair_fst]
  · simp [pauliLabelPair_snd]
  · cases u; simp [pauliLabelPair_snd]

private lemma seqPair_map_inl {ι : Type*} [DecidableEq ι] (seq : PauliSeq ι) :
    seqPair (seq.map fun qp ↦ ((Sum.inl qp.1 : ι ⊕ Unit), qp.2)) =
      (Sum.elim (seqPair seq).1 0, Sum.elim (seqPair seq).2 0) := by
  induction seq with
  | nil => apply Prod.ext <;> ext (i | u) <;> simp
  | cons a t ih =>
    simp only [List.map_cons, seqPair_cons, ih, pauliLabelPair_sum_inl]
    apply Prod.ext <;> ext (i | u) <;> simp [Pi.single_apply]

private lemma drop_append_singleton_of_le {α : Type*} (l : List α) (x : α) {k : ℕ}
    (hk : k ≤ l.length) : (l ++ [x]).drop k = l.drop k ++ [x] := by
  induction l generalizing k with
  | nil => obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk; rfl
  | cons a t ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih (Nat.succ_le_succ_iff.mp hk)

private lemma drop_append_singleton_of_lt {α : Type*} (l : List α) (x : α) {k : ℕ}
    (hk : l.length < k) : (l ++ [x]).drop k = [] := by
  induction l generalizing k with
  | nil => cases k with | zero => simp at hk | succ k => simp
  | cons a t ih =>
    cases k with
    | zero => simp at hk
    | succ k => exact ih (Nat.succ_lt_succ_iff.mp hk)

private lemma getElem_append_singleton_lt {α : Type*} (l : List α) (x : α) (k : ℕ)
    (hk : k < l.length) (hlt : k < (l ++ [x]).length) :
    (l ++ [x])[k]'hlt = l[k]'hk := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a t ih => cases k with | zero => rfl | succ k => exact ih k (by simpa using hk) _

private lemma getElem_append_singleton_eq {α : Type*} (l : List α) (x : α)
    (hlt : l.length < (l ++ [x]).length) : (l ++ [x])[l.length]'hlt = x := by
  induction l with | nil => rfl | cons a t ih => exact ih _

private lemma nodup_append_singleton_of_notMem {α : Type*} {l : List α} {x : α}
    (hl : l.Nodup) (hx : x ∉ l) : (l ++ [x]).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.mem_cons, not_or] at hx
    rw [List.nodup_cons] at hl
    rw [List.cons_append, List.nodup_cons]
    refine ⟨fun h ↦ ?_, ih hl.2 hx.2⟩
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact hl.1 h
    · exact hx.1 rfl

/-! ### 1. General `Equiv`-Reindexing Lemmas -/

section Reindexing

/-- Reindex generator interaction sequences along row equivalence `eR` and qubit equivalence `eQ`.
-/
@[nolint defsWithUnderscore]
def reindexSeqs {r r' ι ι' : Type*} (eR : r ≃ r') (eQ : ι ≃ ι') (seqs : r → PauliSeq ι) :
    r' → PauliSeq ι' :=
  fun i' ↦ (seqs (eR.symm i')).map fun qp ↦ (eQ qp.1, qp.2)

theorem reindexSeqs_def {r r' ι ι' : Type*} (eR : r ≃ r') (eQ : ι ≃ ι')
    (seqs : r → PauliSeq ι) :
    reindexSeqs eR eQ seqs = fun i' ↦ (seqs (eR.symm i')).map fun qp ↦ (eQ qp.1, qp.2) := by
  rfl

@[simp] theorem reindexSeqs_apply {r r' ι ι' : Type*} (eR : r ≃ r') (eQ : ι ≃ ι')
    (seqs : r → PauliSeq ι) (i' : r') :
    reindexSeqs eR eQ seqs i' = (seqs (eR.symm i')).map fun qp ↦ (eQ qp.1, qp.2) := by rfl

private lemma matrix_row_submatrix {r r' ι ι' : Type*} (eR : r ≃ r') (eQ : ι ≃ ι')
    (M : Matrix r ι (ZMod 2)) (i' : r') :
    (M.submatrix eR.symm eQ.symm).row i' = M.row (eR.symm i') ∘ eQ.symm := rfl

private lemma symplecticPairing_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (eQ : ι ≃ ι') (a₁ b₁ a₂ b₂ : ι → ZMod 2) :
    symplecticPairing (a₁ ∘ eQ.symm) (b₁ ∘ eQ.symm) (a₂ ∘ eQ.symm) (b₂ ∘ eQ.symm) =
      symplecticPairing a₁ b₁ a₂ b₂ := by
  simp only [symplecticPairing_def, dotProduct, Function.comp_apply]
  rw [Equiv.sum_comp eQ.symm (fun i ↦ a₁ i * b₂ i),
    Equiv.sum_comp eQ.symm (fun i ↦ b₁ i * a₂ i)]

theorem isSymplecticCheckPair_submatrix {r r' ι ι' : Type*} [Fintype ι] [Fintype ι']
    (eR : r ≃ r') (eQ : ι ≃ ι') {HX HZ : Matrix r ι (ZMod 2)} :
    IsSymplecticCheckPair (HX.submatrix eR.symm eQ.symm) (HZ.submatrix eR.symm eQ.symm) ↔
      IsSymplecticCheckPair HX HZ := by
  rw [isSymplecticCheckPair_iff_symplecticPairing, isSymplecticCheckPair_iff_symplecticPairing]
  refine ⟨fun h i j ↦ ?_, fun h i' j' ↦ ?_⟩
  · have h1 := h (eR i) (eR j)
    simp_rw [matrix_row_submatrix, Equiv.symm_apply_apply] at h1
    rwa [symplecticPairing_comp_equiv] at h1
  · simp_rw [matrix_row_submatrix, symplecticPairing_comp_equiv]
    exact h (eR.symm i') (eR.symm j')

theorem linearIndependent_submatrix {r r' ι ι' : Type*} (eR : r ≃ r') (eQ : ι ≃ ι')
    {HX HZ : Matrix r ι (ZMod 2)}
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i))) :
    LinearIndependent (ZMod 2) (fun i' : r' ↦
      ((HX.submatrix eR.symm eQ.symm).row i', (HZ.submatrix eR.symm eQ.symm).row i')) := by
  classical
  rw [linearIndependent_iff'] at hli ⊢
  intro s g hg i' hi'
  have hsum : ∑ i ∈ s.image eR.symm, g (eR i) • (HX.row i, HZ.row i) = 0 := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ eR.symm.injective h)]
    apply Prod.ext <;> ext q
    · have hq := congrFun (congrArg Prod.fst hg) (eQ q)
      simpa [Prod.fst_sum, Matrix.submatrix_apply, Matrix.row_apply] using hq
    · have hq := congrFun (congrArg Prod.snd hg) (eQ q)
      simpa [Prod.snd_sum, Matrix.submatrix_apply, Matrix.row_apply] using hq
  simpa using hli (s.image eR.symm) (fun i ↦ g (eR i)) hsum (eR.symm i')
    (Finset.mem_image_of_mem eR.symm hi')

theorem checkPairSyndrome_submatrix {r r' ι ι' : Type*} [Fintype ι] [Fintype ι']
    (eR : r ≃ r') (eQ : ι ≃ ι') (HX HZ : Matrix r ι (ZMod 2)) (a b : ι → ZMod 2) :
    checkPairSyndrome (HX.submatrix eR.symm eQ.symm) (HZ.submatrix eR.symm eQ.symm)
        (a ∘ eQ.symm) (b ∘ eQ.symm) =
      (checkPairSyndrome HX HZ a b) ∘ eR.symm := by
  ext i'
  rw [checkPairSyndrome_apply_eq_symplecticPairing, Function.comp_apply,
    checkPairSyndrome_apply_eq_symplecticPairing, matrix_row_submatrix, matrix_row_submatrix,
    symplecticPairing_comp_equiv]

theorem mem_checkRowSpace_submatrix_iff {r r' ι ι' : Type*} [Finite r] [Finite r']
    (eR : r ≃ r') (eQ : ι ≃ ι') (HX HZ : Matrix r ι (ZMod 2)) (a b : ι → ZMod 2) :
    (a ∘ eQ.symm, b ∘ eQ.symm) ∈
        checkRowSpace (HX.submatrix eR.symm eQ.symm) (HZ.submatrix eR.symm eQ.symm) ↔
      (a, b) ∈ checkRowSpace HX HZ := by
  cases nonempty_fintype r; cases nonempty_fintype r'
  rw [mem_checkRowSpace_iff, mem_checkRowSpace_iff]; constructor
  · rintro ⟨c', hc'⟩; refine ⟨c' ∘ eR, Prod.ext ?_ ?_⟩ <;> ext q
    · have hq := congrFun (congrArg Prod.fst hc') (eQ q)
      simp only [Function.comp_apply, Matrix.vecMul, dotProduct, Matrix.submatrix_apply,
        Equiv.symm_apply_apply] at hq ⊢
      exact hq.trans (by
        simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
          (Equiv.sum_comp eR (fun i' ↦ c' i' * HX (eR.symm i') q)).symm)
    · have hq := congrFun (congrArg Prod.snd hc') (eQ q)
      simp only [Function.comp_apply, Matrix.vecMul, dotProduct, Matrix.submatrix_apply,
        Equiv.symm_apply_apply] at hq ⊢
      exact hq.trans (by
        simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
          (Equiv.sum_comp eR (fun i' ↦ c' i' * HZ (eR.symm i') q)).symm)
  · rintro ⟨c, hc⟩; refine ⟨c ∘ eR.symm, Prod.ext ?_ ?_⟩ <;> ext q'
    · have hq := congrFun (congrArg Prod.fst hc) (eQ.symm q')
      simp only [Function.comp_apply, Matrix.vecMul, dotProduct, Matrix.submatrix_apply] at hq ⊢
      exact hq.trans (Equiv.sum_comp eR.symm (fun i ↦ c i * HX i (eQ.symm q'))).symm
    · have hq := congrFun (congrArg Prod.snd hc) (eQ.symm q')
      simp only [Function.comp_apply, Matrix.vecMul, dotProduct, Matrix.submatrix_apply] at hq ⊢
      exact hq.trans (Equiv.sum_comp eR.symm (fun i ↦ c i * HZ i (eQ.symm q'))).symm

theorem pauliSymplecticWeight_comp_equiv {ι ι' : Type*} [Fintype ι] [Fintype ι']
    (eQ : ι ≃ ι') (a b : ι → ZMod 2) :
    pauliSymplecticWeight (a ∘ eQ.symm) (b ∘ eQ.symm) = pauliSymplecticWeight a b := by
  classical
  rw [pauliSymplecticWeight_def, pauliSymplecticWeight_def]
  refine Finset.card_bij (fun q' _ ↦ eQ.symm q') ?_ (fun _ _ _ _ h ↦ eQ.symm.injective h) ?_
  · intro q' hq'
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] using hq'
  · intro q hq
    refine ⟨eQ q, ?_, eQ.symm_apply_apply q⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.symm_apply_apply] using hq

theorem finrank_stabilizerCodespace_submatrix {r r' ι ι' : Type*} [Finite r] [Finite r']
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] (eR : r ≃ r') (eQ : ι ≃ ι')
    {HX HZ : Matrix r ι (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i))) :
    Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup
      (HX.submatrix eR.symm eQ.symm) (HZ.submatrix eR.symm eQ.symm))) =
      Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) := by
  cases nonempty_fintype r; cases nonempty_fintype r'
  have hprod := natCard_mul_finrank_stabilizerCodespace
    (isStabilizerSubgroup_checkStabilizerSubgroup hsymp hli)
  rw [natCard_checkStabilizerSubgroup hsymp hli] at hprod
  have hle : Fintype.card r ≤ Fintype.card ι := by
    by_contra hlt; push Not at hlt
    have hdvd : 2 ^ Fintype.card r ∣ 2 ^ Fintype.card ι :=
      ⟨Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)), hprod.symm⟩
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.le_of_dvd (by positivity) hdvd)
    omega
  have hsymp' := (isSymplecticCheckPair_submatrix eR eQ).mpr hsymp
  have hli' := linearIndependent_submatrix eR eQ hli
  have hcr : Fintype.card r' = Fintype.card r := Fintype.card_congr eR.symm
  have hci : Fintype.card ι' = Fintype.card ι := Fintype.card_congr eQ.symm
  rw [finrank_stabilizerCodespace_checkStabilizerSubgroup hsymp hli hle,
    finrank_stabilizerCodespace_checkStabilizerSubgroup hsymp' hli' (by omega), hcr, hci]

theorem stabilizerMinDist_submatrix_eq {r r' ι ι' : Type*} [Finite r] [Finite r'] [Fintype ι]
    [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] (eR : r ≃ r') (eQ : ι ≃ ι')
    {HX HZ : Matrix r ι (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i))) :
    stabilizerMinDist (checkStabilizerSubgroup (HX.submatrix eR.symm eQ.symm)
      (HZ.submatrix eR.symm eQ.symm)) = stabilizerMinDist (checkStabilizerSubgroup HX HZ) := by
  have hsymp' := (isSymplecticCheckPair_submatrix eR eQ).mpr hsymp
  have hli' := linearIndependent_submatrix eR eQ hli
  have hset : { d : ℕ | ∃ U : pauliGroup ι',
      U ∈ Subgroup.normalizer ((checkStabilizerSubgroup (HX.submatrix eR.symm eQ.symm)
        (HZ.submatrix eR.symm eQ.symm)).subgroupOf (pauliGroup ι') : Set (pauliGroup ι')) ∧
      U ∉ Subgroup.center (pauliGroup ι') ⊔ (checkStabilizerSubgroup
        (HX.submatrix eR.symm eQ.symm) (HZ.submatrix eR.symm eQ.symm)).subgroupOf (pauliGroup ι') ∧
      pauliWeight U = d } =
      { d : ℕ | ∃ U : pauliGroup ι,
        U ∈ Subgroup.normalizer ((checkStabilizerSubgroup HX HZ).subgroupOf (pauliGroup ι) :
          Set (pauliGroup ι)) ∧
        U ∉ Subgroup.center (pauliGroup ι) ⊔
          (checkStabilizerSubgroup HX HZ).subgroupOf (pauliGroup ι) ∧
        pauliWeight U = d } := by
    ext d; constructor
    · rintro ⟨U', hnorm', hnot', rfl⟩
      let ab := pauliSymplecticRepr U'
      have hsyn' := (mem_normalizer_checkStabilizerSubgroup_iff hsymp' hli').mp hnorm'
      have hnotrow' := (mem_center_sup_checkStabilizerSubgroup_iff U').not.mp hnot'
      let a := ab.1 ∘ eQ; let b := ab.2 ∘ eQ
      have hcomp : (a ∘ eQ.symm, b ∘ eQ.symm) = ab := by
        ext q' <;> simp [a, b, Function.comp_apply]
      have hsyn : checkPairSyndrome HX HZ a b = 0 := by
        ext i; have h1 := congrFun hsyn' (eR i)
        change checkPairSyndrome (HX.submatrix eR.symm eQ.symm)
          (HZ.submatrix eR.symm eQ.symm) ab.1 ab.2 (eR i) = _ at h1
        rw [← hcomp, checkPairSyndrome_submatrix, Function.comp_apply,
          Equiv.symm_apply_apply] at h1
        exact h1
      have hnotrow : (a, b) ∉ checkRowSpace HX HZ := by
        rwa [← mem_checkRowSpace_submatrix_iff eR eQ HX HZ a b, hcomp]
      let U : pauliGroup ι := ⟨pauliOpUnitary a b, pauliOpUnitary_mem_pauliGroup a b⟩
      have hU_norm : U ∈ Subgroup.normalizer ((checkStabilizerSubgroup HX HZ).subgroupOf
          (pauliGroup ι) : Set (pauliGroup ι)) :=
        (mem_normalizer_checkStabilizerSubgroup_iff hsymp hli).mpr (by simpa [U] using hsyn)
      refine ⟨U, hU_norm,
        (mem_center_sup_checkStabilizerSubgroup_iff U).not.mpr (by simpa [U] using hnotrow), ?_⟩
      dsimp only [U]
      rw [pauliWeight_pauliOp, pauliWeight_def]
      have hw := pauliSymplecticWeight_comp_equiv eQ a b
      rw [show (pauliSymplecticRepr U').1 = a ∘ eQ.symm from (congrArg Prod.fst hcomp).symm,
        show (pauliSymplecticRepr U').2 = b ∘ eQ.symm from (congrArg Prod.snd hcomp).symm, hw]
    · rintro ⟨U, hnorm, hnot, rfl⟩
      let ab := pauliSymplecticRepr U
      have hsyn := (mem_normalizer_checkStabilizerSubgroup_iff hsymp hli).mp hnorm
      have hnotrow := (mem_center_sup_checkStabilizerSubgroup_iff U).not.mp hnot
      let a' := ab.1 ∘ eQ.symm; let b' := ab.2 ∘ eQ.symm
      let U' : pauliGroup ι' := ⟨pauliOpUnitary a' b', pauliOpUnitary_mem_pauliGroup a' b'⟩
      refine ⟨U', (mem_normalizer_checkStabilizerSubgroup_iff hsymp' hli').mpr ?_,
        (mem_center_sup_checkStabilizerSubgroup_iff U').not.mpr ?_, ?_⟩
      · simpa [U', a', b', checkPairSyndrome_submatrix] using congrArg (· ∘ eR.symm) hsyn
      · simpa [U', a', b', mem_checkRowSpace_submatrix_iff] using hnotrow
      · dsimp only [U']
        rw [pauliWeight_pauliOp, pauliWeight_def]
        exact pauliSymplecticWeight_comp_equiv eQ ab.1 ab.2
  rw [stabilizerMinDist_def, stabilizerMinDist_def, hset]

private lemma seqPair_map_equiv {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    (eQ : ι ≃ ι') (seq : PauliSeq ι) :
    seqPair (seq.map fun qp ↦ (eQ qp.1, qp.2)) =
      ((seqPair seq).1 ∘ eQ.symm, (seqPair seq).2 ∘ eQ.symm) := by
  induction seq with
  | nil => apply Prod.ext <;> ext q' <;> simp
  | cons a t ih =>
    simp only [List.map_cons, seqPair_cons, ih]
    apply Prod.ext <;> ext q' <;>
      simp [pauliLabelPair_fst, pauliLabelPair_snd, Pi.single_apply, eQ.symm_apply_eq]

theorem isOrderedBasis_reindex {r r' ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    (eR : r ≃ r') (eQ : ι ≃ ι') {HX HZ : Matrix r ι (ZMod 2)} {seqs : r → PauliSeq ι}
    (hord : IsOrderedBasis HX HZ seqs) :
    IsOrderedBasis (HX.submatrix eR.symm eQ.symm) (HZ.submatrix eR.symm eQ.symm)
      (reindexSeqs eR eQ seqs) := by
  rw [isOrderedBasis_def] at hord ⊢; intro i'
  obtain ⟨hval, hsp⟩ := hord (eR.symm i'); refine ⟨?_, ?_⟩
  · rw [isValidPauliSeq_def, reindexSeqs_apply, List.map_map]
    have heq : (Prod.fst ∘ fun qp : ι × PauliLabel ↦ (eQ qp.1, qp.2)) = eQ ∘ Prod.fst := rfl
    rw [heq, ← List.map_map]; exact ((isValidPauliSeq_def _).mp hval).map eQ.injective
  · rw [reindexSeqs_apply, seqPair_map_equiv eQ, hsp]; apply Prod.ext <;> ext q' <;> rfl

private lemma validErrorSet_submatrix_of {r r' ι ι' : Type*} [Finite r] [Finite r']
    [Fintype ι] [Fintype ι'] (eR : r ≃ r') (eQ : ι ≃ ι')
    {HX HZ : Matrix r ι (ZMod 2)} {E : Set ((ι → ZMod 2) × (ι → ZMod 2))}
    {E' : Set ((ι' → ZMod 2) × (ι' → ZMod 2))}
    (hE : ∀ e' ∈ E', (e'.1 ∘ eQ, e'.2 ∘ eQ) ∈ E) (hval : ValidErrorSet HX HZ E) :
    ValidErrorSet (HX.submatrix eR.symm eQ.symm) (HZ.submatrix eR.symm eQ.symm) E' := by
  rw [validErrorSet_def] at hval ⊢; intro e₁' h1 e₂' h2 hsyn
  have hsyn12 : checkPairSyndrome HX HZ (e₁'.1 ∘ eQ) (e₁'.2 ∘ eQ) =
      checkPairSyndrome HX HZ (e₂'.1 ∘ eQ) (e₂'.2 ∘ eQ) := by
    have h1' := checkPairSyndrome_submatrix eR eQ HX HZ (e₁'.1 ∘ eQ) (e₁'.2 ∘ eQ)
    have h2' := checkPairSyndrome_submatrix eR eQ HX HZ (e₂'.1 ∘ eQ) (e₂'.2 ∘ eQ)
    rw [show (e₁'.1 ∘ eQ) ∘ eQ.symm = e₁'.1 from funext fun _ ↦ by simp,
      show (e₁'.2 ∘ eQ) ∘ eQ.symm = e₁'.2 from funext fun _ ↦ by simp] at h1'
    rw [show (e₂'.1 ∘ eQ) ∘ eQ.symm = e₂'.1 from funext fun _ ↦ by simp,
      show (e₂'.2 ∘ eQ) ∘ eQ.symm = e₂'.2 from funext fun _ ↦ by simp] at h2'
    ext i; have heqi := congrFun hsyn (eR i)
    have ha := congrFun h1' (eR i); have hb := congrFun h2' (eR i)
    simp only [Function.comp_apply, Equiv.symm_apply_apply] at ha hb
    rwa [ha, hb] at heqi
  have hrow := hval _ (hE e₁' h1) _ (hE e₂' h2) hsyn12
  rw [← mem_checkRowSpace_submatrix_iff eR eQ] at hrow
  have hs1 : (e₁'.1 ∘ eQ + e₂'.1 ∘ eQ) ∘ eQ.symm = (e₁' + e₂').1 := funext fun _ ↦ by simp
  have hs2 : (e₁'.2 ∘ eQ + e₂'.2 ∘ eQ) ∘ eQ.symm = (e₁' + e₂').2 := funext fun _ ↦ by simp
  change ((e₁'.1 ∘ eQ + e₂'.1 ∘ eQ) ∘ eQ.symm, (e₁'.2 ∘ eQ + e₂'.2 ∘ eQ) ∘ eQ.symm) ∈ _ at hrow
  rwa [hs1, hs2] at hrow

private lemma ancillaHookError_map_equiv {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    (eQ : ι ≃ ι') (seq : PauliSeq ι) (k : ℕ) :
    ancillaHookError (seq.map fun qp ↦ (eQ qp.1, qp.2)) k =
      ((ancillaHookError seq k).1 ∘ eQ.symm, (ancillaHookError seq k).2 ∘ eQ.symm) := by
  rw [ancillaHookError_def, ancillaHookError_def, ← List.map_drop, seqPair_map_equiv eQ]

private lemma twoQubitGateError_map_equiv {ι ι' : Type*} [DecidableEq ι] [DecidableEq ι']
    (eQ : ι ≃ ι') (seq : PauliSeq ι) (k : ℕ) (qOp : Option PauliLabel) :
    twoQubitGateError (seq.map fun qp ↦ (eQ qp.1, qp.2)) k qOp =
      ((twoQubitGateError seq k qOp).1 ∘ eQ.symm,
        (twoQubitGateError seq k qOp).2 ∘ eQ.symm) := by
  rw [twoQubitGateError_def, twoQubitGateError_def, List.getElem?_map, ← List.map_drop,
    seqPair_map_equiv eQ]
  cases seq[k]? with
  | none => apply Prod.ext <;> ext q' <;> simp
  | some qp =>
    cases qOp with
    | none => apply Prod.ext <;> ext q' <;> simp
    | some p => apply Prod.ext <;> ext q' <;>
        simp [pauliLabelPair_fst, pauliLabelPair_snd, Pi.single_apply, eQ.symm_apply_eq]

theorem isOneQubitAncillaFT_reindex {r r' ι ι' : Type*} [Finite r] [Finite r']
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] (eR : r ≃ r') (eQ : ι ≃ ι')
    {HX HZ : Matrix r ι (ZMod 2)} {seqs : r → PauliSeq ι}
    (hft : IsOneQubitAncillaFT HX HZ seqs) :
    IsOneQubitAncillaFT (HX.submatrix eR.symm eQ.symm) (HZ.submatrix eR.symm eQ.symm)
      (reindexSeqs eR eQ seqs) := by
  rw [isOneQubitAncillaFT_iff_isBACFaultTolerant, isBACFaultTolerant_def] at hft ⊢
  refine ⟨.inl zero_mem_e1ErrorSet, validErrorSet_submatrix_of eR eQ ?_ hft.2⟩
  rintro e' (h1 | h2)
  · left; rw [mem_e1ErrorSet_iff] at h1 ⊢
    have hw := pauliSymplecticWeight_comp_equiv eQ.symm e'.1 e'.2
    simp only [Equiv.symm_symm] at hw
    exact hw.symm ▸ h1
  · right; rw [oneQubitAncillaErrorSet_def] at h2 ⊢; obtain ⟨i', k, hk, rfl⟩ := h2
    rw [reindexSeqs_apply, List.length_map] at hk
    refine ⟨eR.symm i', k, hk, ?_⟩
    rw [reindexSeqs_apply, ancillaHookError_map_equiv eQ]; ext q <;> simp

theorem isTwoQubitGateFT_reindex {r r' ι ι' : Type*} [Finite r] [Finite r']
    [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι'] (eR : r ≃ r') (eQ : ι ≃ ι')
    {HX HZ : Matrix r ι (ZMod 2)} {seqs : r → PauliSeq ι}
    (hft : IsTwoQubitGateFT HX HZ seqs) :
    IsTwoQubitGateFT (HX.submatrix eR.symm eQ.symm) (HZ.submatrix eR.symm eQ.symm)
      (reindexSeqs eR eQ seqs) := by
  rw [isTwoQubitGateFT_iff_isBACFaultTolerant, isBACFaultTolerant_def] at hft ⊢
  refine ⟨.inl zero_mem_e1ErrorSet, validErrorSet_submatrix_of eR eQ ?_ hft.2⟩
  rintro e' (h1 | h2)
  · left; rw [mem_e1ErrorSet_iff] at h1 ⊢
    have hw := pauliSymplecticWeight_comp_equiv eQ.symm e'.1 e'.2
    simp only [Equiv.symm_symm] at hw
    exact hw.symm ▸ h1
  · right; rw [twoQubitGateErrorSet_def] at h2 ⊢; obtain ⟨i', k, hk, qOp, rfl | rfl⟩ := h2
    · rw [reindexSeqs_apply, List.length_map] at hk
      refine ⟨eR.symm i', k, hk, qOp, .inl ?_⟩
      rw [reindexSeqs_apply, twoQubitGateError_map_equiv eQ]; ext q <;> simp
    · rw [reindexSeqs_apply, List.length_map] at hk
      refine ⟨eR.symm i', k, hk, qOp, .inr ?_⟩
      simp only [reindexSeqs_apply, List.getElem_map]
      cases qOp with
      | none => apply Prod.ext <;> ext q <;> simp
      | some p => apply Prod.ext <;> ext q <;>
          simp [pauliLabelPair_fst, pauliLabelPair_snd, Pi.single_apply]

end Reindexing

/-! ### 2. Extended Interaction Ordering (`Π^{(1)}`, `revised4_arxiv.tex:985-990`) -/

section ExtendedOrdering

/-- Extended interaction ordering `Π^{(1)}` for a single-qubit pendant extension at hub `h`. -/
@[nolint defsWithUnderscore]
def pendantSingleOrder {r ι : Type*} (HX : Matrix r ι (ZMod 2)) (h : ι)
    (seqs : r → PauliSeq ι) : (r ⊕ Unit) → PauliSeq (ι ⊕ Unit)
  | Sum.inl a =>
    let base := (seqs a).map fun qp ↦ (Sum.inl qp.1, qp.2)
    if HX a h = 0 then base else base ++ [(Sum.inr (), .Z)]
  | Sum.inr () => [(Sum.inl h, .Z), (Sum.inr (), .X)]

theorem pendantSingleOrder_def {r ι : Type*} (HX : Matrix r ι (ZMod 2)) (h : ι)
    (seqs : r → PauliSeq ι) :
    pendantSingleOrder HX h seqs = fun x ↦ match x with
      | Sum.inl a =>
        let base := (seqs a).map fun qp ↦ (Sum.inl qp.1, qp.2)
        if HX a h = 0 then base else base ++ [(Sum.inr (), .Z)]
      | Sum.inr () => [(Sum.inl h, .Z), (Sum.inr (), .X)] := by
  funext x; rcases x with a | ⟨⟩ <;> rfl

@[simp] theorem pendantSingleOrder_inl {r ι : Type*} (HX : Matrix r ι (ZMod 2)) (h : ι)
    (seqs : r → PauliSeq ι) (a : r) :
    pendantSingleOrder HX h seqs (Sum.inl a) =
      let base := (seqs a).map fun qp ↦ (Sum.inl qp.1, qp.2)
      if HX a h = 0 then base else base ++ [(Sum.inr (), .Z)] := by rfl

@[simp] theorem pendantSingleOrder_inr {r ι : Type*} (HX : Matrix r ι (ZMod 2)) (h : ι)
    (seqs : r → PauliSeq ι) :
    pendantSingleOrder HX h seqs (Sum.inr ()) = [(Sum.inl h, .Z), (Sum.inr (), .X)] := by rfl

/-- The extended interaction ordering `pendantSingleOrder` is a valid ordered basis for
`(pendantHX HX Unit, pendantHZ HX HZ h Unit)`. -/
theorem isOrderedBasis_pendantSingleOrder {r ι : Type*} [DecidableEq ι]
    {HX HZ : Matrix r ι (ZMod 2)} {h : ι} {seqs : r → PauliSeq ι}
    (hord : IsOrderedBasis HX HZ seqs) :
    IsOrderedBasis (pendantHX HX Unit) (pendantHZ HX HZ h Unit)
      (pendantSingleOrder HX h seqs) := by
  rw [isOrderedBasis_def] at hord ⊢; rintro (a | u)
  · obtain ⟨hval, hsp⟩ := hord a
    have hndBase : (((seqs a).map fun qp ↦ ((Sum.inl qp.1 : ι ⊕ Unit), qp.2)).map
        Prod.fst).Nodup := by
      have heq : (Prod.fst ∘ fun qp : ι × PauliLabel ↦ ((Sum.inl qp.1 : ι ⊕ Unit), qp.2)) =
          (Sum.inl : ι → ι ⊕ Unit) ∘ Prod.fst := rfl
      rw [List.map_map, heq, ← List.map_map]
      exact ((isValidPauliSeq_def _).mp hval).map Sum.inl_injective
    have hnot : (Sum.inr () : ι ⊕ Unit) ∉
        (((seqs a).map fun qp ↦ ((Sum.inl qp.1 : ι ⊕ Unit), qp.2)).map Prod.fst) := by simp
    simp only [pendantSingleOrder_inl]
    split_ifs with hzero
    · refine ⟨(isValidPauliSeq_def _).mpr hndBase, ?_⟩
      rw [seqPair_map_inl, hsp, pendantHX_row_inl, pendantHZ_row_inl]
      apply Prod.ext <;> ext (q | u) <;> simp [hzero]
    · refine ⟨?_, ?_⟩
      · rw [isValidPauliSeq_def, List.map_append, List.map_cons, List.map_nil]
        exact nodup_append_singleton_of_notMem hndBase hnot
      · have h1 : HX a h = 1 := by
          rcases zmod2_cases_val (HX a h) with h0 | h1
          · exact absurd h0 hzero
          · exact h1
        rw [seqPair_append, seqPair_map_inl, hsp, pendantHX_row_inl, pendantHZ_row_inl,
          seqPair_cons, seqPair_nil, add_zero, pauliLabelPair_sum_inr]
        apply Prod.ext <;> ext (q | u) <;> simp [h1]
  · cases u
    refine ⟨?_, ?_⟩
    · rw [pendantSingleOrder_inr, isValidPauliSeq_def]; simp [List.nodup_cons]
    · rw [pendantSingleOrder_inr, seqPair_cons, seqPair_cons, seqPair_nil, add_zero,
        pauliLabelPair_sum_inl, pauliLabelPair_sum_inr, pendantHX_row_inr, pendantHZ_row_inr]
      apply Prod.ext <;> ext (q | ⟨⟩) <;>
        simp [pauliLabelPair_fst, pauliLabelPair_snd, Pi.single_apply]

end ExtendedOrdering

/-! ### 3. Lifted Error Cover and Three Closure Properties (`revised4_arxiv.tex:992-1020`) -/

section ClosureProperties

/-- Lifted hook error cover `A^{(1)} = { E Z_ℓ^ε : E ∈ F, ε ∈ F_2 } ∪ { X_ℓ^u Z_ℓ^v : u, v ∈ F_2 }`
(`eq:lifted-error-cover`, `revised4_arxiv.tex:1018`). -/
@[nolint defsWithUnderscore]
def liftedErrorCover {ι : Type*} (F : Set ((ι → ZMod 2) × (ι → ZMod 2))) :
    Set (((ι ⊕ Unit) → ZMod 2) × ((ι ⊕ Unit) → ZMod 2)) :=
  { e' | (∃ e ∈ F, ∃ ε : ZMod 2, e' = (Sum.elim e.1 0, Sum.elim e.2 (fun _ ↦ ε))) ∨
         (∃ u v : ZMod 2, e' = (Sum.elim (0 : ι → ZMod 2) (fun _ ↦ u),
           Sum.elim (0 : ι → ZMod 2) (fun _ ↦ v))) }

theorem liftedErrorCover_def {ι : Type*} (F : Set ((ι → ZMod 2) × (ι → ZMod 2))) :
    liftedErrorCover F =
      { e' | (∃ e ∈ F, ∃ ε : ZMod 2, e' = (Sum.elim e.1 0, Sum.elim e.2 (fun _ ↦ ε))) ∨
             (∃ u v : ZMod 2, e' = (Sum.elim (0 : ι → ZMod 2) (fun _ ↦ u),
               Sum.elim (0 : ι → ZMod 2) (fun _ ↦ v))) } := by rfl

@[simp] theorem mem_liftedErrorCover_iff {ι : Type*} (F : Set ((ι → ZMod 2) × (ι → ZMod 2)))
    {e' : ((ι ⊕ Unit) → ZMod 2) × ((ι ⊕ Unit) → ZMod 2)} :
    e' ∈ liftedErrorCover F ↔
      (∃ e ∈ F, ∃ ε : ZMod 2, e' = (Sum.elim e.1 0, Sum.elim e.2 (fun _ ↦ ε))) ∨
        (∃ u v : ZMod 2, e' = (Sum.elim (0 : ι → ZMod 2) (fun _ ↦ u),
          Sum.elim (0 : ι → ZMod 2) (fun _ ↦ v))) := by exact Iff.rfl

/-- Every single-qubit error on `ι ⊕ Unit` belongs to `liftedErrorCover F` when `E_1(ι) ⊆ F`. -/
theorem e1ErrorSet_subset_liftedErrorCover {ι : Type*} [Fintype ι]
    {F : Set ((ι → ZMod 2) × (ι → ZMod 2))} (he1 : e1ErrorSet ι ⊆ F) :
    e1ErrorSet (ι ⊕ Unit) ⊆ liftedErrorCover F := by
  classical
  rintro ⟨a', b'⟩ he'; rw [mem_e1ErrorSet_iff, pauliSymplecticWeight_le_one_iff] at he'
  rcases he' with ⟨rfl, rfl⟩ | ⟨q | ⟨⟩, p, hqp⟩
  · right; refine ⟨0, 0, Prod.ext ?_ ?_⟩ <;> ext (i | ⟨⟩) <;> simp
  · rw [hqp, pauliLabelPair_sum_inl]
    left; exact ⟨pauliLabelPair q p,
      he1 (by rw [mem_e1ErrorSet_iff, pauliSymplecticWeight_pauliLabelPair]), 0, rfl⟩
  · rw [hqp]; right; exact ⟨p.xBit, p.zBit, pauliLabelPair_sum_inr p⟩

/-- The three closure properties (`revised4_arxiv.tex:996-998`) for an extended fault set `F₁`
relative to seed fault set `F` at hub `h`. -/
@[nolint defsWithUnderscore]
def PendantClosureProperties {r ι : Type*} [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) (h : ι)
    (F : Set ((ι → ZMod 2) × (ι → ZMod 2)))
    (F₁ : Set (((ι ⊕ Unit) → ZMod 2) × ((ι ⊕ Unit) → ZMod 2))) : Prop :=
  ∃ F_oldPrefix F_appended F_new :
      Set (((ι ⊕ Unit) → ZMod 2) × ((ι ⊕ Unit) → ZMod 2)),
    F₁ = e1ErrorSet (ι ⊕ Unit) ∪ F_oldPrefix ∪ F_appended ∪ F_new ∧
    (∀ e' ∈ F_oldPrefix, ∃ E ∈ F, ∃ ε : ZMod 2,
      e' = (Sum.elim E.1 0, Sum.elim E.2 (fun _ ↦ ε))) ∧
    (∀ e' ∈ F_appended, ∃ u v : ZMod 2,
      e' = (Sum.elim (0 : ι → ZMod 2) (fun _ ↦ u),
        Sum.elim (0 : ι → ZMod 2) (fun _ ↦ v))) ∧
    (∀ e' ∈ F_new, ∃ e₁ ∈ e1ErrorSet (ι ⊕ Unit),
      e' + e₁ ∈ checkRowSpace (pendantHX HX Unit) (pendantHZ HX HZ h Unit))

theorem pendantClosureProperties_def {r ι : Type*} [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) (h : ι)
    (F : Set ((ι → ZMod 2) × (ι → ZMod 2)))
    (F₁ : Set (((ι ⊕ Unit) → ZMod 2) × ((ι ⊕ Unit) → ZMod 2))) :
    PendantClosureProperties HX HZ h F F₁ ↔
      ∃ F_oldPrefix F_appended F_new :
          Set (((ι ⊕ Unit) → ZMod 2) × ((ι ⊕ Unit) → ZMod 2)),
        F₁ = e1ErrorSet (ι ⊕ Unit) ∪ F_oldPrefix ∪ F_appended ∪ F_new ∧
        (∀ e' ∈ F_oldPrefix, ∃ E ∈ F, ∃ ε : ZMod 2,
          e' = (Sum.elim E.1 0, Sum.elim E.2 (fun _ ↦ ε))) ∧
        (∀ e' ∈ F_appended, ∃ u v : ZMod 2,
          e' = (Sum.elim (0 : ι → ZMod 2) (fun _ ↦ u),
            Sum.elim (0 : ι → ZMod 2) (fun _ ↦ v))) ∧
        (∀ e' ∈ F_new, ∃ e₁ ∈ e1ErrorSet (ι ⊕ Unit),
          e' + e₁ ∈ checkRowSpace (pendantHX HX Unit) (pendantHZ HX HZ h Unit)) := by
  exact Iff.rfl

theorem e1ErrorSet_subset_of_pendantClosureProperties {r ι : Type*} [Fintype ι] [DecidableEq ι]
    {HX HZ : Matrix r ι (ZMod 2)} {h : ι} {F : Set ((ι → ZMod 2) × (ι → ZMod 2))}
    {F₁ : Set (((ι ⊕ Unit) → ZMod 2) × ((ι ⊕ Unit) → ZMod 2))}
    (hclos : PendantClosureProperties HX HZ h F F₁) :
    e1ErrorSet (ι ⊕ Unit) ⊆ F₁ := by
  obtain ⟨_, _, _, rfl, -⟩ := hclos; exact fun _ he ↦ .inl (.inl (.inl he))

/-- Under `E_1(ι) ⊆ F`, the three closure properties imply that every error in `F₁` is
stabilizer-equivalent modulo `S^{(1)}` to an element of `liftedErrorCover F`. -/
theorem pendantClosureProperties_imp_equiv_liftedErrorCover {r ι : Type*} [Fintype ι]
    [DecidableEq ι] {HX HZ : Matrix r ι (ZMod 2)} {h : ι}
    {F : Set ((ι → ZMod 2) × (ι → ZMod 2))}
    {F₁ : Set (((ι ⊕ Unit) → ZMod 2) × ((ι ⊕ Unit) → ZMod 2))}
    (he1 : e1ErrorSet ι ⊆ F) (hclos : PendantClosureProperties HX HZ h F F₁) :
    ∀ e' ∈ F₁, ∃ a ∈ liftedErrorCover F,
      e' + a ∈ checkRowSpace (pendantHX HX Unit) (pendantHZ HX HZ h Unit) := by
  obtain ⟨_, _, _, rfl, hpre, happ, hnew⟩ := hclos
  rintro e' (((he | hp) | ha) | hn)
  · exact ⟨e', e1ErrorSet_subset_liftedErrorCover he1 he,
      zmod2_pair_add_self' e' ▸ Submodule.zero_mem _⟩
  · obtain ⟨E, hEF, ε, rfl⟩ := hpre e' hp
    exact ⟨_, (mem_liftedErrorCover_iff F).mpr (.inl ⟨E, hEF, ε, rfl⟩),
      zmod2_pair_add_self' _ ▸ Submodule.zero_mem _⟩
  · obtain ⟨u, v, rfl⟩ := happ e' ha
    exact ⟨_, (mem_liftedErrorCover_iff F).mpr (.inr ⟨u, v, rfl⟩),
      zmod2_pair_add_self' _ ▸ Submodule.zero_mem _⟩
  · obtain ⟨e₁, he₁, hmem⟩ := hnew e' hn
    exact ⟨e₁, e1ErrorSet_subset_liftedErrorCover he1 he₁, hmem⟩

private lemma pendantClosureProperties_of_cases {r ι : Type*} [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) (h : ι)
    (F : Set ((ι → ZMod 2) × (ι → ZMod 2)))
    (F₁ : Set (((ι ⊕ Unit) → ZMod 2) × ((ι ⊕ Unit) → ZMod 2)))
    (he1sub : e1ErrorSet (ι ⊕ Unit) ⊆ F₁)
    (hcases : ∀ e' ∈ F₁,
      e' ∈ e1ErrorSet (ι ⊕ Unit) ∨
      (∃ E ∈ F, ∃ ε : ZMod 2, e' = (Sum.elim E.1 0, Sum.elim E.2 (fun _ ↦ ε))) ∨
      (∃ u v : ZMod 2, e' = (Sum.elim (0 : ι → ZMod 2) (fun _ ↦ u),
        Sum.elim (0 : ι → ZMod 2) (fun _ ↦ v))) ∨
      (∃ e₁ ∈ e1ErrorSet (ι ⊕ Unit),
        e' + e₁ ∈ checkRowSpace (pendantHX HX Unit) (pendantHZ HX HZ h Unit))) :
    PendantClosureProperties HX HZ h F F₁ := by
  refine ⟨{ e' ∈ F₁ | ∃ E ∈ F, ∃ ε : ZMod 2, e' = (Sum.elim E.1 0, Sum.elim E.2 (fun _ ↦ ε)) },
    { e' ∈ F₁ | ∃ u v : ZMod 2, e' = (Sum.elim (0 : ι → ZMod 2) (fun _ ↦ u),
      Sum.elim (0 : ι → ZMod 2) (fun _ ↦ v)) },
    { e' ∈ F₁ | ∃ e₁ ∈ e1ErrorSet (ι ⊕ Unit),
      e' + e₁ ∈ checkRowSpace (pendantHX HX Unit) (pendantHZ HX HZ h Unit) },
    ?_, fun _ h ↦ h.2, fun _ h ↦ h.2, fun _ h ↦ h.2⟩
  ext e'; refine ⟨fun he' ↦ ?_, ?_⟩
  · rcases hcases e' he' with h1 | h2 | h3 | h4
    · exact .inl (.inl (.inl h1))
    · exact .inl (.inl (.inr ⟨he', h2⟩))
    · exact .inl (.inr ⟨he', h3⟩)
    · exact .inr ⟨he', h4⟩
  · rintro (((h1 | h2) | h3) | h4)
    exacts [he1sub h1, h2.1, h3.1, h4.1]

/-- Unconditional verification of the three closure properties for `M_a`. -/
theorem pendantClosureProperties_ancillaOnly {r ι : Type*} [Finite r] [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) (h : ι) (seqs : r → PauliSeq ι) :
    PendantClosureProperties HX HZ h (e1ErrorSet ι ∪ oneQubitAncillaErrorSet seqs)
      (e1ErrorSet (ι ⊕ Unit) ∪ oneQubitAncillaErrorSet (pendantSingleOrder HX h seqs)) := by
  refine pendantClosureProperties_of_cases HX HZ h _ _ Set.subset_union_left ?_
  rintro e' (h1 | h2); · exact .inl h1
  rw [oneQubitAncillaErrorSet_def] at h2; rcases h2 with ⟨i, k, hk, rfl⟩; rcases i with a | u
  · simp only [pendantSingleOrder_inl] at hk ⊢
    by_cases hz : HX a h = 0 <;> simp only [hz, ↓reduceIte] at hk ⊢
    · rw [List.length_map] at hk
      rw [ancillaHookError_def, ← List.map_drop, seqPair_map_inl, ← ancillaHookError_def]
      exact .inr (.inl ⟨ancillaHookError (seqs a) k,
        .inr (by rw [oneQubitAncillaErrorSet_def]; exact ⟨a, k, hk, rfl⟩), 0, rfl⟩)
    · let base : PauliSeq (ι ⊕ Unit) := (seqs a).map fun qp ↦ (Sum.inl qp.1, qp.2)
      change k < (base ++ [(Sum.inr (), PauliLabel.Z)]).length at hk
      rw [List.length_append, List.length_singleton] at hk
      by_cases hlt : k < (seqs a).length
      · have hdrop : (base ++ [(Sum.inr (), PauliLabel.Z)]).drop k =
            (((seqs a).drop k).map fun qp ↦ ((Sum.inl qp.1 : ι ⊕ Unit), qp.2)) ++
              [(Sum.inr (), PauliLabel.Z)] := by
          rw [drop_append_singleton_of_le base _ (by simp [base, hlt.le]), List.map_drop]
        have hdrop' : (((seqs a).map fun qp : ι × PauliLabel ↦ (Sum.inl qp.1, qp.2)) ++
            [(Sum.inr (), PauliLabel.Z)]).drop k =
            (((seqs a).drop k).map fun qp ↦ ((Sum.inl qp.1 : ι ⊕ Unit), qp.2)) ++
              [(Sum.inr (), PauliLabel.Z)] := hdrop
        rw [ancillaHookError_def, hdrop', seqPair_append, seqPair_map_inl, seqPair_cons,
          seqPair_nil, add_zero, pauliLabelPair_sum_inr]
        refine .inr (.inl ⟨ancillaHookError (seqs a) k,
          .inr (by rw [oneQubitAncillaErrorSet_def]; exact ⟨a, k, hlt, rfl⟩), 1, ?_⟩)
        rw [← ancillaHookError_def]
        apply Prod.ext <;> ext (q | ⟨⟩) <;> simp
      · have hlen : base.length = (seqs a).length := List.length_map _
        have hkb : k = base.length := by omega
        have hdrop : (base ++ [(Sum.inr (), PauliLabel.Z)]).drop k =
            [(Sum.inr (), PauliLabel.Z)] := by
          rw [hkb, drop_append_singleton_of_le base _ le_rfl, List.drop_length, List.nil_append]
        have hdrop' : (((seqs a).map fun qp : ι × PauliLabel ↦ (Sum.inl qp.1, qp.2)) ++
            [(Sum.inr (), PauliLabel.Z)]).drop k =
            [(Sum.inr (), PauliLabel.Z)] := hdrop
        rw [ancillaHookError_def, hdrop', seqPair_cons, seqPair_nil, add_zero,
          pauliLabelPair_sum_inr, PauliLabel.xBit_Z, PauliLabel.zBit_Z]
        exact .inr (.inr (.inl ⟨0, 1, rfl⟩))
  · cases u
    simp only [pendantSingleOrder_inr, List.length_cons, List.length_nil] at hk
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · refine .inr (.inr (.inr ⟨0, zero_mem_e1ErrorSet, ?_⟩))
      rw [ancillaHookError_zero, add_zero, pendantSingleOrder_inr, seqPair_cons, seqPair_cons,
        seqPair_nil, add_zero, pauliLabelPair_sum_inl, pauliLabelPair_sum_inr]
      convert row_mem_checkRowSpace' (pendantHX HX Unit) (pendantHZ HX HZ h Unit)
        (Sum.inr ()) using 1
      rw [pendantHX_row_inr, pendantHZ_row_inr]
      apply Prod.ext <;> ext (q | ⟨⟩) <;>
        simp [pauliLabelPair_fst, pauliLabelPair_snd, Pi.single_apply]
    · refine .inl ?_
      rw [ancillaHookError_def, pendantSingleOrder_inr,
        (by rfl : List.drop 1 [(Sum.inl h, PauliLabel.Z), (Sum.inr (), PauliLabel.X)] =
          [(Sum.inr (), PauliLabel.X)]),
        seqPair_cons, seqPair_nil, add_zero, mem_e1ErrorSet_iff,
        pauliSymplecticWeight_pauliLabelPair]

/-- Every error in `M_a` for the pendant single-qubit extension is stabilizer-equivalent modulo
`S^{(1)}` to `liftedErrorCover (e1ErrorSet ι ∪ oneQubitAncillaErrorSet seqs)`. -/
theorem pendantClosure_ancillaOnly {r ι : Type*} [Finite r] [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) (h : ι) (seqs : r → PauliSeq ι) :
    ∀ e' ∈ e1ErrorSet (ι ⊕ Unit) ∪ oneQubitAncillaErrorSet (pendantSingleOrder HX h seqs),
      ∃ a ∈ liftedErrorCover (e1ErrorSet ι ∪ oneQubitAncillaErrorSet seqs),
        e' + a ∈ checkRowSpace (pendantHX HX Unit) (pendantHZ HX HZ h Unit) :=
  pendantClosureProperties_imp_equiv_liftedErrorCover Set.subset_union_left
    (pendantClosureProperties_ancillaOnly HX HZ h seqs)

/-- Unconditional verification of the three closure properties for `M_c`. -/
theorem pendantClosureProperties_correlated {r ι : Type*} [Finite r] [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) (h : ι) (seqs : r → PauliSeq ι) :
    PendantClosureProperties HX HZ h (e1ErrorSet ι ∪ twoQubitGateErrorSet seqs)
      (e1ErrorSet (ι ⊕ Unit) ∪ twoQubitGateErrorSet (pendantSingleOrder HX h seqs)) := by
  refine pendantClosureProperties_of_cases HX HZ h _ _ Set.subset_union_left ?_
  rintro e' (h1 | h2); · exact .inl h1
  rw [twoQubitGateErrorSet_def] at h2
  obtain ⟨i, k, hk, qOp, rfl | rfl⟩ := h2
  · rcases i with a | u
    · simp only [pendantSingleOrder_inl] at hk ⊢
      by_cases hz : HX a h = 0 <;> simp only [hz, ↓reduceIte] at hk ⊢
      · rw [List.length_map] at hk
        have heq : twoQubitGateError ((seqs a).map fun qp ↦ ((Sum.inl qp.1 : ι ⊕ Unit), qp.2))
              k qOp =
            (Sum.elim (twoQubitGateError (seqs a) k qOp).1 0,
              Sum.elim (twoQubitGateError (seqs a) k qOp).2 0) := by
          rw [twoQubitGateError_of_lt (by simpa), twoQubitGateError_of_lt hk, List.getElem_map,
            ← List.map_drop, seqPair_map_inl]
          cases qOp with
          | none => apply Prod.ext <;> ext (q | ⟨⟩) <;> simp
          | some p => rw [Option.elim_some, Option.elim_some, pauliLabelPair_sum_inl]
                      apply Prod.ext <;> ext (q | ⟨⟩) <;> simp [Pi.single_apply]
        rw [heq]
        exact .inr (.inl ⟨twoQubitGateError (seqs a) k qOp,
          .inr (by rw [twoQubitGateErrorSet_def]; exact ⟨a, k, hk, qOp, .inl rfl⟩), 0, rfl⟩)
      · rw [List.length_append, List.length_map, List.length_singleton] at hk
        by_cases hlt : k < (seqs a).length
        · let base : PauliSeq (ι ⊕ Unit) := (seqs a).map fun qp ↦ (Sum.inl qp.1, qp.2)
          have hlt' : k < (base ++ [(Sum.inr (), PauliLabel.Z)]).length := by
            simp [base]; omega
          have hget := getElem_append_singleton_lt base (Sum.inr (), .Z) k
            (by simp [base, hlt]) hlt'
          rw [List.getElem_map] at hget
          have hdrop : (base ++ [(Sum.inr (), PauliLabel.Z)]).drop (k + 1) =
              (((seqs a).drop (k + 1)).map fun qp ↦ ((Sum.inl qp.1 : ι ⊕ Unit), qp.2)) ++
                [(Sum.inr (), PauliLabel.Z)] := by
            rw [drop_append_singleton_of_le base _ (by simp [base]; omega), List.map_drop]
          rw [twoQubitGateError_of_lt hlt', hget, hdrop, seqPair_append, seqPair_map_inl,
            seqPair_cons, seqPair_nil, add_zero, pauliLabelPair_sum_inr]
          refine .inr (.inl ⟨twoQubitGateError (seqs a) k qOp,
            .inr (by rw [twoQubitGateErrorSet_def]; exact ⟨a, k, hlt, qOp, .inl rfl⟩), 1, ?_⟩)
          rw [twoQubitGateError_of_lt hlt]
          cases qOp with
          | none => apply Prod.ext <;> ext (q | ⟨⟩) <;> simp
          | some p => rw [Option.elim_some, Option.elim_some, pauliLabelPair_sum_inl]
                      apply Prod.ext <;> ext (q | ⟨⟩) <;> simp [Pi.single_apply]
        · let base : PauliSeq (ι ⊕ Unit) := (seqs a).map fun qp ↦ (Sum.inl qp.1, qp.2)
          have hkb : k = base.length := by simp [base]; omega
          subst hkb
          have hget := getElem_append_singleton_eq base (Sum.inr (), .Z) (by simp)
          have hdrop := drop_append_singleton_of_lt base (Sum.inr (), .Z) (Nat.lt_succ_self _)
          rw [twoQubitGateError_of_lt (by simp [base]), hget, hdrop, seqPair_nil, add_zero]
          cases qOp with
          | none =>
            exact .inr (.inr (.inl ⟨0, 0, by apply Prod.ext <;> ext (q | ⟨⟩) <;> simp⟩))
          | some p => rw [Option.elim_some, pauliLabelPair_sum_inr]
                      exact .inr (.inr (.inl ⟨p.xBit, p.zBit, rfl⟩))
    · cases u
      simp only [pendantSingleOrder_inr, List.length_cons, List.length_nil] at hk
      have hrow : ((pendantHX HX Unit).row (Sum.inr ()),
          (pendantHZ HX HZ h Unit).row (Sum.inr ())) ∈
          checkRowSpace (pendantHX HX Unit) (pendantHZ HX HZ h Unit) :=
        row_mem_checkRowSpace' _ _ _
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · rw [pendantSingleOrder_inr, twoQubitGateError_of_lt (by simp)]
        simp only [List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero, seqPair_cons,
          seqPair_nil, add_zero]
        cases qOp with
        | none =>
          left; rw [Option.elim_none, zero_add, mem_e1ErrorSet_iff,
            pauliSymplecticWeight_pauliLabelPair]
        | some p =>
          cases p
          · refine .inr (.inr (.inr ⟨pauliLabelPair (Sum.inl h) .Y,
              by rw [mem_e1ErrorSet_iff, pauliSymplecticWeight_pauliLabelPair], ?_⟩))
            convert hrow using 1; rw [pendantHX_row_inr, pendantHZ_row_inr]
            apply Prod.ext <;> ext (q | ⟨⟩) <;>
              simp [pauliLabelPair_fst, pauliLabelPair_snd, Pi.single_apply,
                CharTwo.add_self_eq_zero]
          · refine .inr (.inr (.inr ⟨0, zero_mem_e1ErrorSet, ?_⟩))
            convert hrow using 1; rw [add_zero, pendantHX_row_inr, pendantHZ_row_inr]
            apply Prod.ext <;> ext (q | ⟨⟩) <;>
              simp [pauliLabelPair_fst, pauliLabelPair_snd, Pi.single_apply]
          · refine .inr (.inr (.inr ⟨pauliLabelPair (Sum.inl h) .X,
              by rw [mem_e1ErrorSet_iff, pauliSymplecticWeight_pauliLabelPair], ?_⟩))
            convert hrow using 1; rw [pendantHX_row_inr, pendantHZ_row_inr]
            apply Prod.ext <;> ext (q | ⟨⟩) <;>
              simp [pauliLabelPair_fst, pauliLabelPair_snd, Pi.single_apply,
                CharTwo.add_self_eq_zero]
      · rw [pendantSingleOrder_inr, twoQubitGateError_of_lt (by simp)]
        simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.drop_succ_cons,
          List.drop_nil, seqPair_nil, add_zero]
        left; cases qOp with
        | none => exact zero_mem_e1ErrorSet
        | some p => rw [Option.elim_some, mem_e1ErrorSet_iff, pauliSymplecticWeight_pauliLabelPair]
  · left; cases qOp with
    | none => exact zero_mem_e1ErrorSet
    | some p => rw [Option.elim_some, mem_e1ErrorSet_iff, pauliSymplecticWeight_pauliLabelPair]

/-- Every error in `M_c` for the pendant single-qubit extension is stabilizer-equivalent modulo
`S^{(1)}` to `liftedErrorCover (e1ErrorSet ι ∪ twoQubitGateErrorSet seqs)`. -/
theorem pendantClosure_correlated {r ι : Type*} [Finite r] [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) (h : ι) (seqs : r → PauliSeq ι) :
    ∀ e' ∈ e1ErrorSet (ι ⊕ Unit) ∪ twoQubitGateErrorSet (pendantSingleOrder HX h seqs),
      ∃ a ∈ liftedErrorCover (e1ErrorSet ι ∪ twoQubitGateErrorSet seqs),
        e' + a ∈ checkRowSpace (pendantHX HX Unit) (pendantHZ HX HZ h Unit) :=
  pendantClosureProperties_imp_equiv_liftedErrorCover Set.subset_union_left
    (pendantClosureProperties_correlated HX HZ h seqs)

end ClosureProperties

/-! ### 4. Validity of the Lifted Error Cover (`lem:lifted-error-validity`) -/

section LiftedErrorValidity

private lemma checkPairSyndrome_pendant_lift_inl {r ι : Type*} [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) (h : ι) (e : (ι → ZMod 2) × (ι → ZMod 2)) (ε : ZMod 2)
    (a : r) :
    checkPairSyndrome (pendantHX HX Unit) (pendantHZ HX HZ h Unit)
        (Sum.elim e.1 0) (Sum.elim e.2 (fun _ ↦ ε)) (Sum.inl a) =
      checkPairSyndrome HX HZ e.1 e.2 a := by
  rw [checkPairSyndrome_apply_eq_symplecticPairing, pendantHX_row_inl, pendantHZ_row_inl,
    checkPairSyndrome_apply_eq_symplecticPairing, symplecticPairing_def, symplecticPairing_def,
    dotProduct, dotProduct, dotProduct, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [Matrix.row_apply]

private lemma checkPairSyndrome_pendant_lift_inr {r ι : Type*} [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) (h : ι) (e : (ι → ZMod 2) × (ι → ZMod 2)) (ε : ZMod 2) :
    checkPairSyndrome (pendantHX HX Unit) (pendantHZ HX HZ h Unit)
        (Sum.elim e.1 0) (Sum.elim e.2 (fun _ ↦ ε)) (Sum.inr ()) = e.1 h + ε := by
  rw [checkPairSyndrome_apply_eq_symplecticPairing, pendantHX_row_inr, pendantHZ_row_inr,
    symplecticPairing_def, dotProduct, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [Pi.single_apply, add_comm]

private lemma checkPairSyndrome_pendant_ell_inl {r ι : Type*} [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) (h : ι) (u v : ZMod 2) (a : r) :
    checkPairSyndrome (pendantHX HX Unit) (pendantHZ HX HZ h Unit)
        (Sum.elim (0 : ι → ZMod 2) (fun _ ↦ u))
        (Sum.elim (0 : ι → ZMod 2) (fun _ ↦ v)) (Sum.inl a) = u * HX a h := by
  rw [checkPairSyndrome_apply_eq_symplecticPairing, pendantHX_row_inl, pendantHZ_row_inl,
    symplecticPairing_def, dotProduct, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp [mul_comm]

private lemma checkPairSyndrome_pendant_ell_inr {r ι : Type*} [Fintype ι] [DecidableEq ι]
    (HX HZ : Matrix r ι (ZMod 2)) (h : ι) (u v : ZMod 2) :
    checkPairSyndrome (pendantHX HX Unit) (pendantHZ HX HZ h Unit)
        (Sum.elim (0 : ι → ZMod 2) (fun _ ↦ u))
        (Sum.elim (0 : ι → ZMod 2) (fun _ ↦ v)) (Sum.inr ()) = v := by
  rw [checkPairSyndrome_apply_eq_symplecticPairing, pendantHX_row_inr, pendantHZ_row_inr,
    symplecticPairing_def, dotProduct, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp

private lemma le_pauliSymplecticWeight_of_le_stabilizerMinDist {r ι : Type*} [Finite r]
    [Fintype ι] [DecidableEq ι] {HX HZ : Matrix r ι (ZMod 2)}
    (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i)))
    {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ stabilizerMinDist (checkStabilizerSubgroup HX HZ))
    {a b : ι → ZMod 2} (hsyn : checkPairSyndrome HX HZ a b = 0)
    (hnot : (a, b) ∉ checkRowSpace HX HZ) : d ≤ pauliSymplecticWeight a b := by
  have hne : ∃ a₀ b₀ : ι → ZMod 2,
      checkPairSyndrome HX HZ a₀ b₀ = 0 ∧ (a₀, b₀) ∉ checkRowSpace HX HZ := by
    by_contra hno; push Not at hno
    have hempty : { n : ℕ | ∃ U : pauliGroup ι,
        U ∈ Subgroup.normalizer ((checkStabilizerSubgroup HX HZ).subgroupOf (pauliGroup ι) :
          Set (pauliGroup ι)) ∧
        U ∉ Subgroup.center (pauliGroup ι) ⊔
          (checkStabilizerSubgroup HX HZ).subgroupOf (pauliGroup ι) ∧
        pauliWeight U = n } = ∅ := by
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro U hnorm hnotU _
      exact hnotU ((mem_center_sup_checkStabilizerSubgroup_iff U).mpr
        (hno _ _ ((mem_normalizer_checkStabilizerSubgroup_iff hsymp hli).mp hnorm)))
    have h0 : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 0 := by
      rw [stabilizerMinDist_def, hempty, Nat.sInf_empty]
    omega
  exact (le_stabilizerMinDist_checkStabilizerSubgroup_iff hsymp hli hne).mp hd a b hsyn hnot

/-- Lemma (`lem:lifted-error-validity`, `revised4_arxiv.tex:1013-1064`): under `E_1(ι) ⊆ F`,
`Valid_S(F)`, and `3 ≤ d(C^{(1)})`, `liftedErrorCover F` is valid for `S^{(1)}`. -/
theorem validErrorSet_liftedErrorCover {r ι : Type*} [Finite r] [Fintype ι] [DecidableEq ι]
    {HX HZ : Matrix r ι (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i)))
    {h : ι} {F : Set ((ι → ZMod 2) × (ι → ZMod 2))}
    (he1 : e1ErrorSet ι ⊆ F) (hval : ValidErrorSet HX HZ F)
    (hd3 : 3 ≤ stabilizerMinDist (checkStabilizerSubgroup
      (pendantHX HX Unit) (pendantHZ HX HZ h Unit))) :
    ValidErrorSet (pendantHX HX Unit) (pendantHZ HX HZ h Unit) (liftedErrorCover F) := by
  have hsymp' := isSymplecticCheckPair_pendant (J := Unit) hsymp h
  have hli' := linearIndependent_pendant (J := Unit) hli h
  rw [validErrorSet_def] at hval ⊢
  have hcase2 : ∀ (e : (ι → ZMod 2) × (ι → ZMod 2)), e ∈ F → ∀ ε u v : ZMod 2,
      checkPairSyndrome (pendantHX HX Unit) (pendantHZ HX HZ h Unit)
          (Sum.elim e.1 0) (Sum.elim e.2 (fun _ ↦ ε)) =
        checkPairSyndrome (pendantHX HX Unit) (pendantHZ HX HZ h Unit)
          (Sum.elim (0 : ι → ZMod 2) (fun _ ↦ u))
          (Sum.elim (0 : ι → ZMod 2) (fun _ ↦ v)) →
      ((Sum.elim e.1 0, Sum.elim e.2 (fun _ ↦ ε)) +
        (Sum.elim (0 : ι → ZMod 2) (fun _ ↦ u),
          Sum.elim (0 : ι → ZMod 2) (fun _ ↦ v))) ∈
          checkRowSpace (pendantHX HX Unit) (pendantHZ HX HZ h Unit) := by
    intro e heF ε u v hsyn
    let zhu : (ι → ZMod 2) × (ι → ZMod 2) := (0, u • Pi.single h (1 : ZMod 2))
    have hzhu_mem : zhu ∈ F := by
      apply he1; rw [mem_e1ErrorSet_iff]
      rcases zmod2_cases_val u with rfl | rfl
      · simp [zhu]
      · simpa [zhu, one_smul] using (pauliSymplecticWeight_pauliLabelPair h .Z).le
    have hsyn_base : checkPairSyndrome HX HZ e.1 e.2 = checkPairSyndrome HX HZ zhu.1 zhu.2 := by
      ext a; have ha := congrFun hsyn (Sum.inl a)
      rw [checkPairSyndrome_pendant_lift_inl, checkPairSyndrome_pendant_ell_inl] at ha
      rw [ha, checkPairSyndrome_apply_eq_symplecticPairing, symplecticPairing_def]
      simp only [dotProduct, row_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.zero_apply,
        Finset.sum_const_zero, add_zero, zhu]
      exact mul_comm _ _
    have hD' := (pendantLogical_mem_checkRowSpace_iff (J := Unit) h (e + zhu)).mpr
      (hval e heF zhu hzhu_mem hsyn_base)
    have hrow_inr : ((pendantHX HX Unit).row (Sum.inr ()),
        (pendantHZ HX HZ h Unit).row (Sum.inr ())) ∈
        checkRowSpace (pendantHX HX Unit) (pendantHZ HX HZ h Unit) := row_mem_checkRowSpace' _ _ _
    have hbit : ε + v = e.1 h := by
      have hb := congrFun hsyn (Sum.inr ())
      rw [checkPairSyndrome_pendant_lift_inr, checkPairSyndrome_pendant_ell_inr] at hb
      rw [← hb, add_left_comm, CharTwo.add_self_eq_zero, add_zero]
    have heq : (Sum.elim e.1 0, Sum.elim e.2 (fun _ ↦ ε)) +
          (Sum.elim (0 : ι → ZMod 2) (fun _ ↦ u),
            Sum.elim (0 : ι → ZMod 2) (fun _ ↦ v)) =
        pendantLogical h Unit (e + zhu) +
          u • ((pendantHX HX Unit).row (Sum.inr ()),
            (pendantHZ HX HZ h Unit).row (Sum.inr ())) := by
      apply Prod.ext <;> ext (q | ⟨⟩)
      · simp [pendantLogical_def, zhu, pendantHX_row_inr]
      · simp [pendantLogical_def, zhu, pendantHX_row_inr]
      · simp [pendantLogical_def, pendantHZ_row_inr, zhu, Pi.single_apply,
          add_assoc, CharTwo.add_self_eq_zero]
      · simp [pendantLogical_def, pendantHZ_row_inr, zhu, hbit]
    exact heq ▸ Submodule.add_mem _ hD' (Submodule.smul_mem _ u hrow_inr)
  intro e₁' h1 e₂' h2 hsyn; rw [mem_liftedErrorCover_iff] at h1 h2
  rcases h1 with ⟨e₁, he₁F, ε₁, rfl⟩ | ⟨u₁, v₁, rfl⟩ <;>
    rcases h2 with ⟨e₂, he₂F, ε₂, rfl⟩ | ⟨u₂, v₂, rfl⟩
  · have hsyn_base : checkPairSyndrome HX HZ e₁.1 e₁.2 = checkPairSyndrome HX HZ e₂.1 e₂.2 := by
      ext a; have ha := congrFun hsyn (Sum.inl a)
      rwa [checkPairSyndrome_pendant_lift_inl, checkPairSyndrome_pendant_lift_inl] at ha
    have hD' := (pendantLogical_mem_checkRowSpace_iff (J := Unit) h (e₁ + e₂)).mpr
      (hval e₁ he₁F e₂ he₂F hsyn_base)
    have hbit : ε₁ + ε₂ = e₁.1 h + e₂.1 h := by
      have hb := congrFun hsyn (Sum.inr ())
      rw [checkPairSyndrome_pendant_lift_inr, checkPairSyndrome_pendant_lift_inr] at hb
      have hb' := congrArg (· + e₁.1 h + ε₂) hb
      ring_nf at hb'
      simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero, zero_add] at hb'
      exact hb'
    have heq : (Sum.elim e₁.1 0, Sum.elim e₁.2 (fun _ ↦ ε₁)) +
          (Sum.elim e₂.1 0, Sum.elim e₂.2 (fun _ ↦ ε₂)) = pendantLogical h Unit (e₁ + e₂) := by
      apply Prod.ext <;> ext (q | ⟨⟩) <;> simp [pendantLogical_def, hbit]
    rwa [heq]
  · exact hcase2 e₁ he₁F ε₁ u₂ v₂ hsyn
  · rw [add_comm]; exact hcase2 e₂ he₂F ε₂ u₁ v₁ hsyn.symm
  · by_contra hnot
    have hsyn0 : checkPairSyndrome (pendantHX HX Unit) (pendantHZ HX HZ h Unit)
        (Sum.elim (0 : ι → ZMod 2) (fun _ ↦ u₁) +
          Sum.elim (0 : ι → ZMod 2) (fun _ ↦ u₂))
        (Sum.elim (0 : ι → ZMod 2) (fun _ ↦ v₁) +
          Sum.elim (0 : ι → ZMod 2) (fun _ ↦ v₂)) = 0 := by
      change checkPairSyndrome _ _
        (Sum.elim (0 : ι → ZMod 2) (fun _ ↦ u₁) +
          Sum.elim (0 : ι → ZMod 2) (fun _ ↦ u₂))
        (Sum.elim (0 : ι → ZMod 2) (fun _ ↦ v₁) +
          Sum.elim (0 : ι → ZMod 2) (fun _ ↦ v₂)) = 0
      rw [checkPairSyndrome_add, hsyn]; exact zmod2_add_self_zero' _
    have h3 : 3 ≤ pauliSymplecticWeight
        (Sum.elim (0 : ι → ZMod 2) (fun _ : Unit ↦ u₁) +
          Sum.elim (0 : ι → ZMod 2) (fun _ : Unit ↦ u₂))
        (Sum.elim (0 : ι → ZMod 2) (fun _ : Unit ↦ v₁) +
          Sum.elim (0 : ι → ZMod 2) (fun _ : Unit ↦ v₂)) :=
      le_pauliSymplecticWeight_of_le_stabilizerMinDist hsymp' hli' (by decide) hd3 hsyn0 hnot
    have hle1 : pauliSymplecticWeight
        (Sum.elim (0 : ι → ZMod 2) (fun _ : Unit ↦ u₁) +
          Sum.elim (0 : ι → ZMod 2) (fun _ : Unit ↦ u₂))
        (Sum.elim (0 : ι → ZMod 2) (fun _ : Unit ↦ v₁) +
          Sum.elim (0 : ι → ZMod 2) (fun _ : Unit ↦ v₂)) ≤ 1 := by
      rw [pauliSymplecticWeight_def]
      refine le_trans (Finset.card_le_card (t := ({Sum.inr ()} : Finset (ι ⊕ Unit))) ?_) (by simp)
      rintro (q | ⟨⟩) hq <;> simp at hq ⊢
    omega

end LiftedErrorValidity

/-! ### 5. Preservation Theorem and Repeated Extension (`thm:pendant-bac-preservation`,
`cor:repeated-pendant-extension`) -/

section Preservation

private lemma validErrorSet_of_equiv_mod_checkRowSpace {r ι : Type*} [Fintype ι]
    {HX HZ : Matrix r ι (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    {E₁ E₂ : Set ((ι → ZMod 2) × (ι → ZMod 2))}
    (h12 : ∀ e ∈ E₁, ∃ e' ∈ E₂, e + e' ∈ checkRowSpace HX HZ)
    (hB : ValidErrorSet HX HZ E₂) : ValidErrorSet HX HZ E₁ := by
  rw [validErrorSet_def] at hB ⊢; intro e₁ h1 e₂ h2 hsyn
  obtain ⟨e₁', h1', hs1⟩ := h12 e₁ h1; obtain ⟨e₂', h2', hs2⟩ := h12 e₂ h2
  have hse : ∀ x y : (ι → ZMod 2) × (ι → ZMod 2), x + y ∈ checkRowSpace HX HZ →
      checkPairSyndrome HX HZ x.1 x.2 = checkPairSyndrome HX HZ y.1 y.2 := fun x y hxy ↦ by
    have h0 := checkPairSyndrome_eq_zero_of_mem_checkRowSpace hsymp hxy
    change checkPairSyndrome HX HZ (x.1 + y.1) (x.2 + y.2) = 0 at h0
    exact zmod2_eq_of_add_eq_zero' (checkPairSyndrome_add HX HZ x.1 x.2 y.1 y.2 ▸ h0)
  have hs12 := hB e₁' h1' e₂' h2' ((hse _ _ hs1).symm.trans (hsyn.trans (hse _ _ hs2)))
  have heq : (e₁ + e₁') + (e₁' + e₂') + (e₂ + e₂') = e₁ + e₂ := by
    apply Prod.ext <;> ext j <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;>
      (ring_nf; simp [show (2 : ZMod 2) = 0 by decide])
  exact heq ▸ Submodule.add_mem _ (Submodule.add_mem _ hs1 hs12) hs2

/-- Theorem (`thm:pendant-bac-preservation`, `revised4_arxiv.tex:1066-1082`): under
`PendantClosureProperties HX HZ h F F₁` and `E_1(ι) ⊆ F`, the single-qubit pendant extension
`(C^{(1)}, F₁)` is an `[[n + 1, k, 3]]` BAC. -/
theorem pendant_bac_preservation {r ι : Type*} [Finite r] [Fintype ι] [DecidableEq ι]
    {HX HZ : Matrix r ι (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i)))
    {k : ℕ} (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3) (h : ι)
    (hL₀ : ∃ L₀ : (ι → ZMod 2) × (ι → ZMod 2), checkPairSyndrome HX HZ L₀.1 L₀.2 = 0 ∧
      L₀ ∉ checkRowSpace HX HZ ∧ pauliSymplecticWeight L₀.1 L₀.2 = 3 ∧
      L₀.1 h = 0 ∧ L₀.2 h = 0)
    {F : Set ((ι → ZMod 2) × (ι → ZMod 2))}
    {F₁ : Set (((ι ⊕ Unit) → ZMod 2) × ((ι ⊕ Unit) → ZMod 2))}
    (hft : IsBACFaultTolerant HX HZ F) (he1 : e1ErrorSet ι ⊆ F)
    (hclos : PendantClosureProperties HX HZ h F F₁) :
    IsSymplecticCheckPair (pendantHX HX Unit) (pendantHZ HX HZ h Unit) ∧
      LinearIndependent (ZMod 2) (fun u : r ⊕ Unit ↦
        ((pendantHX HX Unit).row u, (pendantHZ HX HZ h Unit).row u)) ∧
      Module.finrank ℂ (stabilizerCodespace
        (checkStabilizerSubgroup (pendantHX HX Unit) (pendantHZ HX HZ h Unit))) = 2 ^ k ∧
      stabilizerMinDist (checkStabilizerSubgroup (pendantHX HX Unit) (pendantHZ HX HZ h Unit)) = 3 ∧
      IsBACFaultTolerant (pendantHX HX Unit) (pendantHZ HX HZ h Unit) F₁ := by
  have hsymp' := isSymplecticCheckPair_pendant (J := Unit) hsymp h
  have hli' := linearIndependent_pendant (J := Unit) hli h
  have hdim' := finrank_stabilizerCodespace_pendant (J := Unit) hsymp hli hdim h
  have hd' := stabilizerMinDist_pendant_eq_three (J := Unit) hsymp hli hd h hL₀
  have hvalA := validErrorSet_liftedErrorCover hsymp hli he1
    ((isBACFaultTolerant_def HX HZ F).mp hft).2 hd'.ge
  have hvalF₁ := validErrorSet_of_equiv_mod_checkRowSpace hsymp'
    (pendantClosureProperties_imp_equiv_liftedErrorCover he1 hclos) hvalA
  exact ⟨hsymp', hli', hdim', hd',
    (isBACFaultTolerant_def _ _ _).mpr
      ⟨e1ErrorSet_subset_of_pendantClosureProperties hclos zero_mem_e1ErrorSet, hvalF₁⟩⟩

/-- Unconditional single-qubit pendant preservation for `M_a` at a specified hub `h ∉ supp(L₀)`.
-/
theorem isOneQubitAncillaFT_pendantSingle_at_hub {r ι : Type*} [Finite r] [Fintype ι]
    [DecidableEq ι] {HX HZ : Matrix r ι (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i)))
    {k : ℕ} (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3) (h : ι)
    (hL₀ : ∃ L₀ : (ι → ZMod 2) × (ι → ZMod 2), checkPairSyndrome HX HZ L₀.1 L₀.2 = 0 ∧
      L₀ ∉ checkRowSpace HX HZ ∧ pauliSymplecticWeight L₀.1 L₀.2 = 3 ∧
      L₀.1 h = 0 ∧ L₀.2 h = 0)
    {seqs : r → PauliSeq ι} (hord : IsOrderedBasis HX HZ seqs)
    (hft : IsOneQubitAncillaFT HX HZ seqs) :
    IsSymplecticCheckPair (pendantHX HX Unit) (pendantHZ HX HZ h Unit) ∧
      LinearIndependent (ZMod 2) (fun u : r ⊕ Unit ↦
        ((pendantHX HX Unit).row u, (pendantHZ HX HZ h Unit).row u)) ∧
      Module.finrank ℂ (stabilizerCodespace
        (checkStabilizerSubgroup (pendantHX HX Unit) (pendantHZ HX HZ h Unit))) = 2 ^ k ∧
      stabilizerMinDist (checkStabilizerSubgroup (pendantHX HX Unit) (pendantHZ HX HZ h Unit)) = 3 ∧
      IsOrderedBasis (pendantHX HX Unit) (pendantHZ HX HZ h Unit)
        (pendantSingleOrder HX h seqs) ∧
      IsOneQubitAncillaFT (pendantHX HX Unit) (pendantHZ HX HZ h Unit)
        (pendantSingleOrder HX h seqs) := by
  obtain ⟨hsymp', hli', hdim', hd', hbac'⟩ := pendant_bac_preservation hsymp hli hdim hd h hL₀
    ((isOneQubitAncillaFT_iff_isBACFaultTolerant HX HZ seqs).mp hft)
    Set.subset_union_left (pendantClosureProperties_ancillaOnly HX HZ h seqs)
  exact ⟨hsymp', hli', hdim', hd', isOrderedBasis_pendantSingleOrder hord,
    (isOneQubitAncillaFT_iff_isBACFaultTolerant _ _ _).mpr hbac'⟩

/-- Unconditional single-qubit pendant preservation for `M_a`. -/
theorem isOneQubitAncillaFT_pendantSingle {r ι : Type*} [Finite r] [Fintype ι] [DecidableEq ι]
    {HX HZ : Matrix r ι (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i)))
    {k : ℕ} (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3)
    {seqs : r → PauliSeq ι} (hord : IsOrderedBasis HX HZ seqs)
    (hft : IsOneQubitAncillaFT HX HZ seqs) :
    ∃ h : ι,
      IsSymplecticCheckPair (pendantHX HX Unit) (pendantHZ HX HZ h Unit) ∧
      LinearIndependent (ZMod 2) (fun u : r ⊕ Unit ↦
        ((pendantHX HX Unit).row u, (pendantHZ HX HZ h Unit).row u)) ∧
      Module.finrank ℂ (stabilizerCodespace
        (checkStabilizerSubgroup (pendantHX HX Unit) (pendantHZ HX HZ h Unit))) = 2 ^ k ∧
      stabilizerMinDist (checkStabilizerSubgroup (pendantHX HX Unit) (pendantHZ HX HZ h Unit)) = 3 ∧
      IsOrderedBasis (pendantHX HX Unit) (pendantHZ HX HZ h Unit)
        (pendantSingleOrder HX h seqs) ∧
      IsOneQubitAncillaFT (pendantHX HX Unit) (pendantHZ HX HZ h Unit)
        (pendantSingleOrder HX h seqs) := by
  obtain ⟨_, L₀, hnorm, hnot, _, h, hh1, hh2⟩ :=
    exists_weight_three_logical_and_hub hsymp hli hdim hd
  refine ⟨h, isOneQubitAncillaFT_pendantSingle_at_hub hsymp hli hdim hd h ⟨pauliSymplecticRepr L₀,
    (mem_normalizer_checkStabilizerSubgroup_iff hsymp hli).mp hnorm,
    (mem_center_sup_checkStabilizerSubgroup_iff L₀).not.mp hnot,
    by rwa [← pauliWeight_def L₀], hh1, hh2⟩ hord hft⟩

/-- Unconditional single-qubit pendant preservation for `M_c` at a specified hub `h ∉ supp(L₀)`.
-/
theorem isTwoQubitGateFT_pendantSingle_at_hub {r ι : Type*} [Finite r] [Fintype ι]
    [DecidableEq ι] {HX HZ : Matrix r ι (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i)))
    {k : ℕ} (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3) (h : ι)
    (hL₀ : ∃ L₀ : (ι → ZMod 2) × (ι → ZMod 2), checkPairSyndrome HX HZ L₀.1 L₀.2 = 0 ∧
      L₀ ∉ checkRowSpace HX HZ ∧ pauliSymplecticWeight L₀.1 L₀.2 = 3 ∧
      L₀.1 h = 0 ∧ L₀.2 h = 0)
    {seqs : r → PauliSeq ι} (hord : IsOrderedBasis HX HZ seqs)
    (hft : IsTwoQubitGateFT HX HZ seqs) :
    IsSymplecticCheckPair (pendantHX HX Unit) (pendantHZ HX HZ h Unit) ∧
      LinearIndependent (ZMod 2) (fun u : r ⊕ Unit ↦
        ((pendantHX HX Unit).row u, (pendantHZ HX HZ h Unit).row u)) ∧
      Module.finrank ℂ (stabilizerCodespace
        (checkStabilizerSubgroup (pendantHX HX Unit) (pendantHZ HX HZ h Unit))) = 2 ^ k ∧
      stabilizerMinDist (checkStabilizerSubgroup (pendantHX HX Unit) (pendantHZ HX HZ h Unit)) = 3 ∧
      IsOrderedBasis (pendantHX HX Unit) (pendantHZ HX HZ h Unit)
        (pendantSingleOrder HX h seqs) ∧
      IsTwoQubitGateFT (pendantHX HX Unit) (pendantHZ HX HZ h Unit)
        (pendantSingleOrder HX h seqs) := by
  obtain ⟨hsymp', hli', hdim', hd', hbac'⟩ := pendant_bac_preservation hsymp hli hdim hd h hL₀
    ((isTwoQubitGateFT_iff_isBACFaultTolerant HX HZ seqs).mp hft)
    Set.subset_union_left (pendantClosureProperties_correlated HX HZ h seqs)
  exact ⟨hsymp', hli', hdim', hd', isOrderedBasis_pendantSingleOrder hord,
    (isTwoQubitGateFT_iff_isBACFaultTolerant _ _ _).mpr hbac'⟩

/-- Unconditional single-qubit pendant preservation for `M_c`. -/
theorem isTwoQubitGateFT_pendantSingle {r ι : Type*} [Finite r] [Fintype ι] [DecidableEq ι]
    {HX HZ : Matrix r ι (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : r ↦ (HX.row i, HZ.row i)))
    {k : ℕ} (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3)
    {seqs : r → PauliSeq ι} (hord : IsOrderedBasis HX HZ seqs)
    (hft : IsTwoQubitGateFT HX HZ seqs) :
    ∃ h : ι,
      IsSymplecticCheckPair (pendantHX HX Unit) (pendantHZ HX HZ h Unit) ∧
      LinearIndependent (ZMod 2) (fun u : r ⊕ Unit ↦
        ((pendantHX HX Unit).row u, (pendantHZ HX HZ h Unit).row u)) ∧
      Module.finrank ℂ (stabilizerCodespace
        (checkStabilizerSubgroup (pendantHX HX Unit) (pendantHZ HX HZ h Unit))) = 2 ^ k ∧
      stabilizerMinDist (checkStabilizerSubgroup (pendantHX HX Unit) (pendantHZ HX HZ h Unit)) = 3 ∧
      IsOrderedBasis (pendantHX HX Unit) (pendantHZ HX HZ h Unit)
        (pendantSingleOrder HX h seqs) ∧
      IsTwoQubitGateFT (pendantHX HX Unit) (pendantHZ HX HZ h Unit)
        (pendantSingleOrder HX h seqs) := by
  obtain ⟨_, L₀, hnorm, hnot, _, h, hh1, hh2⟩ :=
    exists_weight_three_logical_and_hub hsymp hli hdim hd
  refine ⟨h, isTwoQubitGateFT_pendantSingle_at_hub hsymp hli hdim hd h ⟨pauliSymplecticRepr L₀,
    (mem_normalizer_checkStabilizerSubgroup_iff hsymp hli).mp hnorm,
    (mem_center_sup_checkStabilizerSubgroup_iff L₀).not.mp hnot,
    by rwa [← pauliWeight_def L₀], hh1, hh2⟩ hord hft⟩

private def finSumUnitEquiv (m : ℕ) : Fin m ⊕ Unit ≃ Fin (m + 1) where
  toFun := Sum.elim Fin.castSucc (fun _ ↦ Fin.last m)
  invFun i := if h : i.val < m then Sum.inl ⟨i.val, h⟩ else Sum.inr ()
  left_inv x := by rcases x with i | ⟨⟩ <;> simp
  right_inv i := by
    by_cases h : i.val < m
    · simp [h]
    · have : i.val = m := by omega
      simp [Fin.ext_iff, this]

/-- Corollary (`cor:repeated-pendant-extension`, `revised4_arxiv.tex:1085-1098`) for `M_a`. -/
theorem repeated_pendant_extension_ancillaOnly {r₀ n : ℕ}
    {HX HZ : Matrix (Fin r₀) (Fin n) (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin r₀ ↦ (HX.row i, HZ.row i)))
    {k : ℕ} (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3)
    {seqs : Fin r₀ → PauliSeq (Fin n)} (hord : IsOrderedBasis HX HZ seqs)
    (hft : IsOneQubitAncillaFT HX HZ seqs) (r : ℕ) :
    ∃ (HX' HZ' : Matrix (Fin (r₀ + r)) (Fin (n + r)) (ZMod 2))
      (seqs' : Fin (r₀ + r) → PauliSeq (Fin (n + r))),
      IsSymplecticCheckPair HX' HZ' ∧
      LinearIndependent (ZMod 2) (fun i : Fin (r₀ + r) ↦ (HX'.row i, HZ'.row i)) ∧
      Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX' HZ')) = 2 ^ k ∧
      stabilizerMinDist (checkStabilizerSubgroup HX' HZ') = 3 ∧
      IsOrderedBasis HX' HZ' seqs' ∧
      IsOneQubitAncillaFT HX' HZ' seqs' := by
  induction r with
  | zero => exact ⟨HX, HZ, seqs, hsymp, hli, hdim, hd, hord, hft⟩
  | succ m ih =>
    obtain ⟨HXm, HZm, seqsm, hsympm, hlim, hdimm, hdm, hordm, hftm⟩ := ih
    obtain ⟨h, hsymp1, hli1, hdim1, hd1, hord1, hft1⟩ :=
      isOneQubitAncillaFT_pendantSingle hsympm hlim hdimm hdm hordm hftm
    let eR := finSumUnitEquiv (r₀ + m); let eQ := finSumUnitEquiv (n + m)
    exact ⟨(pendantHX HXm Unit).submatrix eR.symm eQ.symm,
      (pendantHZ HXm HZm h Unit).submatrix eR.symm eQ.symm,
      reindexSeqs eR eQ (pendantSingleOrder HXm h seqsm),
      (isSymplecticCheckPair_submatrix eR eQ).mpr hsymp1, linearIndependent_submatrix eR eQ hli1,
      (finrank_stabilizerCodespace_submatrix eR eQ hsymp1 hli1).trans hdim1,
      (stabilizerMinDist_submatrix_eq eR eQ hsymp1 hli1).trans hd1,
      isOrderedBasis_reindex eR eQ hord1, isOneQubitAncillaFT_reindex eR eQ hft1⟩

/-- Corollary (`cor:repeated-pendant-extension`, `revised4_arxiv.tex:1085-1098`) for `M_c`. -/
theorem repeated_pendant_extension_correlated {r₀ n : ℕ}
    {HX HZ : Matrix (Fin r₀) (Fin n) (ZMod 2)} (hsymp : IsSymplecticCheckPair HX HZ)
    (hli : LinearIndependent (ZMod 2) (fun i : Fin r₀ ↦ (HX.row i, HZ.row i)))
    {k : ℕ} (hdim : Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX HZ)) = 2 ^ k)
    (hd : stabilizerMinDist (checkStabilizerSubgroup HX HZ) = 3)
    {seqs : Fin r₀ → PauliSeq (Fin n)} (hord : IsOrderedBasis HX HZ seqs)
    (hft : IsTwoQubitGateFT HX HZ seqs) (r : ℕ) :
    ∃ (HX' HZ' : Matrix (Fin (r₀ + r)) (Fin (n + r)) (ZMod 2))
      (seqs' : Fin (r₀ + r) → PauliSeq (Fin (n + r))),
      IsSymplecticCheckPair HX' HZ' ∧
      LinearIndependent (ZMod 2) (fun i : Fin (r₀ + r) ↦ (HX'.row i, HZ'.row i)) ∧
      Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup HX' HZ')) = 2 ^ k ∧
      stabilizerMinDist (checkStabilizerSubgroup HX' HZ') = 3 ∧
      IsOrderedBasis HX' HZ' seqs' ∧
      IsTwoQubitGateFT HX' HZ' seqs' := by
  induction r with
  | zero => exact ⟨HX, HZ, seqs, hsymp, hli, hdim, hd, hord, hft⟩
  | succ m ih =>
    obtain ⟨HXm, HZm, seqsm, hsympm, hlim, hdimm, hdm, hordm, hftm⟩ := ih
    obtain ⟨h, hsymp1, hli1, hdim1, hd1, hord1, hft1⟩ :=
      isTwoQubitGateFT_pendantSingle hsympm hlim hdimm hdm hordm hftm
    let eR := finSumUnitEquiv (r₀ + m); let eQ := finSumUnitEquiv (n + m)
    exact ⟨(pendantHX HXm Unit).submatrix eR.symm eQ.symm,
      (pendantHZ HXm HZm h Unit).submatrix eR.symm eQ.symm,
      reindexSeqs eR eQ (pendantSingleOrder HXm h seqsm),
      (isSymplecticCheckPair_submatrix eR eQ).mpr hsymp1, linearIndependent_submatrix eR eQ hli1,
      (finrank_stabilizerCodespace_submatrix eR eQ hsymp1 hli1).trans hdim1,
      (stabilizerMinDist_submatrix_eq eR eQ hsymp1 hli1).trans hd1,
      isOrderedBasis_reindex eR eQ hord1, isTwoQubitGateFT_reindex eR eQ hft1⟩

end Preservation

end Papers.arxiv_2501_12072
