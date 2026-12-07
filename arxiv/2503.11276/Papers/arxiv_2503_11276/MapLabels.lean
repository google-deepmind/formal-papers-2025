module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward Pearce-Crump, "Permutation
   Equivariant Neural Networks for Symmetric Tensors", arXiv:2503.11276 (v2),
   https://arxiv.org/abs/2503.11276v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2503_11276.FullyLabelledDiagrams
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Sym.Card
import Mathlib.Logic.Equiv.Fin.Basic
import TauCeti.LinearAlgebra.PiTensorProduct.Basis.Basic

/-!
# Map Label Notation and Subprocedures III–V (Section 7 and Appendix D)

This module formalizes Subprocedures III–V, the Main Procedure generating transformation map
labels, and coordinate evaluation on symmetric tensors from Section 7 and Appendix D of
`arXiv:2503.11276` (`v1`) under standard Lean axioms.

## Main definitions

- `Papers.arxiv_2503_11276.GroupedMapLabel`, `Papers.arxiv_2503_11276.toGroupedMapLabel`,
  `Papers.arxiv_2503_11276.evalGroupedMapLabel`: Subprocedure III grouped map labels and
  their coordinate evaluation.
- `Papers.arxiv_2503_11276.freeSymmetries`, `Papers.arxiv_2503_11276.extendFreePerm`:
  permutations of free labels preserving free input-wire multiplicities.
- `Papers.arxiv_2503_11276.LeftGroupedTerm`, `Papers.arxiv_2503_11276.subprocedureIV`,
  `Papers.arxiv_2503_11276.LeftGroupedMapLabel`,
  `Papers.arxiv_2503_11276.subprocedureIVGrouped`: Subprocedure IV unrolling of input
  multisets modulo free-label symmetries.
- `Papers.arxiv_2503_11276.outSymmetries`, `Papers.arxiv_2503_11276.MapLabel`,
  `Papers.arxiv_2503_11276.subprocedureV`, `Papers.arxiv_2503_11276.mapLabelProcedure`,
  `Papers.arxiv_2503_11276.evalMapLabel`, `Papers.arxiv_2503_11276.evalMapLabels`:
  Subprocedure V output-side unrolling, the Main Procedure, and tensor evaluation.

## Main results

- `Papers.arxiv_2503_11276.freeSym_acts_freely`,
  `Papers.arxiv_2503_11276.outSym_acts_freely`: freeness of free- and output-symmetry actions.
- `Papers.arxiv_2503_11276.evalLeftGrouped_eq_evalGrouped`: Subprocedure IV preserves tensor
  coordinate evaluation for every input tensor `T` and injective fixed-label assignment `c`.
-/

@[expose] public section

namespace Papers.arxiv_2503_11276

open scoped Papers.arxiv_2503_11276 TensorProduct

private theorem count_Sym_ofFn_eq_card_filter {t : ℕ} {α : Type*} [DecidableEq α]
    (f : Fin t → α) (a : α) :
    Multiset.count a (Sym.ofFn f).1 = (Finset.univ.filter fun i => f i = a).card := by
  have hof : (Finset.univ : Finset (Fin t)).val.map f = ↑(List.ofFn f) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, List.ofFn_succ, ← Multiset.cons_coe]
      congr 1
      rw [Finset.map_val, Multiset.map_map]
      exact ih (f ∘ Fin.succ)
  rw [Sym.val_eq_coe, Sym.coe_ofFn, ← hof, Multiset.count_map]
  simp only [Finset.card_def, Finset.filter_val]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ => eq_comm)

/-! ### Grouped Map Labels and Subprocedure III -/

/-- A grouped map label obtained from a fully labelled diagram via Subprocedure III: a fixed
grouped-output left-hand side and an unordered input multiset `rhs : Sym (Fin (r + f)) k`. -/
structure GroupedMapLabel (k l : ℕ) where
  /-- Grouped output pattern defining the fixed color labels. -/
  groupedOutput : GroupedOutput l
  /-- Left-hand-side output label tuple (`Fin l → Fin numColors`). -/
  lhs : Fin l → Fin groupedOutput.numColors
  /-- Input wires on each fixed color. -/
  fixIn : Fin groupedOutput.numColors → ℕ
  /-- Number of distinct free colors. -/
  numFree : ℕ
  /-- Input wires on each free color (non-increasing and positive). -/
  freeIn : Fin numFree → ℕ
  /-- Free input-wire counts are non-increasing. -/
  freeIn_antitone : Antitone freeIn
  /-- Every free color has at least one input wire. -/
  freeIn_pos : ∀ p, 0 < freeIn p
  /-- Each fixed label appears on `lhs` with its grouped-output multiplicity. -/
  lhs_count : ∀ q, (Finset.univ.filter fun i => lhs i = q).card = groupedOutput.counts q
  /-- Unordered input multiset over `Fin (numColors + numFree)`. -/
  rhs : Sym (Fin (groupedOutput.numColors + numFree)) k
  /-- Multiplicity of each fixed color in `rhs`. -/
  rhs_fix_count : ∀ q, Multiset.count (Fin.castAdd numFree q) rhs.1 = fixIn q
  /-- Multiplicity of each free color in `rhs`. -/
  rhs_free_count : ∀ p, Multiset.count (Fin.natAdd groupedOutput.numColors p) rhs.1 = freeIn p

/-- **Subprocedure III**: converts a fully labelled diagram `F` into its grouped map label. -/
def toGroupedMapLabel {k l : ℕ} (F : FullyLabelledDiagram k l) : GroupedMapLabel k l :=
  let r := F.groupedOutput.numColors
  let f := F.numFree
  let rhsM : Multiset (Fin (r + f)) :=
    ((Finset.univ : Finset (Fin r)).val.bind fun q =>
        Multiset.replicate (F.fixIn q) (Fin.castAdd f q)) +
      ((Finset.univ : Finset (Fin f)).val.bind fun p =>
        Multiset.replicate (F.freeIn p) (Fin.natAdd r p))
  { groupedOutput := F.groupedOutput, lhs := F.groupedOutput.canonicalTuple
    fixIn := F.fixIn, numFree := f, freeIn := F.freeIn
    freeIn_antitone := F.freeIn_antitone, freeIn_pos := F.freeIn_pos
    lhs_count := F.groupedOutput.canonicalTuple_count
    rhs := ⟨rhsM, by
      simp only [rhsM, Multiset.card_add, Multiset.card_bind, Function.comp_def,
        Multiset.card_replicate]
      exact F.sum_in⟩
    rhs_fix_count := fun q => by
      simp only [rhsM, Multiset.count_add, Multiset.count_bind, Multiset.count_replicate]
      have h1 : (∑ q' : Fin r, if Fin.castAdd f q' = Fin.castAdd f q then F.fixIn q' else 0) =
          F.fixIn q := by simp [Fin.castAdd_inj]
      have h2 : (∑ p : Fin f, if Fin.natAdd r p = Fin.castAdd f q then F.freeIn p else 0) = 0 :=
        Finset.sum_eq_zero fun p _ => by
          have hne : Fin.natAdd r p ≠ Fin.castAdd f q := fun h => by
            have := congrArg Fin.val h
            simp at this
            omega
          simp [hne]
      change (∑ q' : Fin r, if Fin.castAdd f q' = Fin.castAdd f q then F.fixIn q' else 0) +
          (∑ p : Fin f, if Fin.natAdd r p = Fin.castAdd f q then F.freeIn p else 0) = _
      rw [h1, h2, add_zero]
    rhs_free_count := fun p => by
      simp only [rhsM, Multiset.count_add, Multiset.count_bind, Multiset.count_replicate]
      have h1 : (∑ q : Fin r, if Fin.castAdd f q = Fin.natAdd r p then F.fixIn q else 0) = 0 :=
        Finset.sum_eq_zero fun q _ => by
          have hne : Fin.castAdd f q ≠ Fin.natAdd r p := fun h => by
            have := congrArg Fin.val h
            simp at this
            omega
          simp [hne]
      have h2 : (∑ p' : Fin f, if Fin.natAdd r p' = Fin.natAdd r p then F.freeIn p' else 0) =
          F.freeIn p := by simp [Fin.natAdd_inj]
      change (∑ q : Fin r, if Fin.castAdd f q = Fin.natAdd r p then F.fixIn q else 0) +
          (∑ p' : Fin f, if Fin.natAdd r p' = Fin.natAdd r p then F.freeIn p' else 0) = _
      rw [h1, h2, zero_add] }

@[simp]
theorem toGroupedMapLabel_groupedOutput {k l : ℕ} (F : FullyLabelledDiagram k l) :
    (toGroupedMapLabel F).groupedOutput = F.groupedOutput := by rfl

@[simp]
theorem toGroupedMapLabel_numFree {k l : ℕ} (F : FullyLabelledDiagram k l) :
    (toGroupedMapLabel F).numFree = F.numFree := by rfl

@[simp]
theorem toGroupedMapLabel_freeIn {k l : ℕ} (F : FullyLabelledDiagram k l) :
    (toGroupedMapLabel F).freeIn = F.freeIn := by rfl

@[simp]
theorem toGroupedMapLabel_fixIn {k l : ℕ} (F : FullyLabelledDiagram k l) :
    (toGroupedMapLabel F).fixIn = F.fixIn := by rfl

/-- Evaluation of a grouped map label `G` on an input tensor `T` at an injective assignment
`c : Fin G.groupedOutput.numColors ↪ Fin n` of the fixed output labels. -/
noncomputable def evalGroupedMapLabel {n k l : ℕ} (G : GroupedMapLabel k l)
    (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ) (c : Fin G.groupedOutput.numColors ↪ Fin n) : ℝ := by
  classical
  exact ∑ J ∈ Finset.univ.filter (fun J : Fin k → Fin n =>
      ∃ φ : Fin (G.groupedOutput.numColors + G.numFree) ↪ Fin n,
        (∀ q, φ (Fin.castAdd G.numFree q) = c q) ∧ Sym.ofFn J = G.rhs.map φ),
    (TauCeti.tensorPowerBasis ℝ n k).repr T J

theorem evalGroupedMapLabel_def {n k l : ℕ} (G : GroupedMapLabel k l)
    (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ) (c : Fin G.groupedOutput.numColors ↪ Fin n) :
    evalGroupedMapLabel G T c =
      @Finset.sum (Fin k → Fin n) ℝ _
        (@Finset.filter (Fin k → Fin n) (fun J : Fin k → Fin n =>
            ∃ φ : Fin (G.groupedOutput.numColors + G.numFree) ↪ Fin n,
              (∀ q, φ (Fin.castAdd G.numFree q) = c q) ∧ Sym.ofFn J = G.rhs.map φ)
          (Classical.decPred _) Finset.univ)
        (fun J => (TauCeti.tensorPowerBasis ℝ n k).repr T J) := by
  classical
  dsimp only [evalGroupedMapLabel]
  congr 1
  ext
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-! ### Free-Index Symmetries and Subprocedure IV -/

/-- Subgroup of permutations of the `f` free indices preserving free input-wire counts. -/
def freeSymmetries {f : ℕ} (freeIn : Fin f → ℕ) : Subgroup (Equiv.Perm (Fin f)) where
  carrier := {τ | freeIn ∘ τ = freeIn}
  one_mem' := rfl
  mul_mem' {a b} ha hb := funext fun p => (congrFun ha (b p)).trans (congrFun hb p)
  inv_mem' {a} ha := funext fun p => by
    simpa [Function.comp_apply] using (congrFun ha (a⁻¹ p)).symm

/-- Lifts a permutation `τ : Equiv.Perm (Fin f)` of the free labels to `Fin (r + f)`, acting as
the identity on the `r` fixed labels. -/
def extendFreePerm (r : ℕ) {f : ℕ} (τ : Equiv.Perm (Fin f)) : Equiv.Perm (Fin (r + f)) :=
  finSumFinEquiv.permCongr (Equiv.sumCongr (Equiv.refl (Fin r)) τ)

@[simp]
theorem extendFreePerm_castAdd (r f : ℕ) (τ : Equiv.Perm (Fin f)) (q : Fin r) :
    extendFreePerm r τ (Fin.castAdd f q) = Fin.castAdd f q := by
  simp [extendFreePerm, Equiv.permCongr_apply]

@[simp]
theorem extendFreePerm_natAdd (r f : ℕ) (τ : Equiv.Perm (Fin f)) (p : Fin f) :
    extendFreePerm r τ (Fin.natAdd r p) = Fin.natAdd r (τ p) := by
  simp [extendFreePerm, Equiv.permCongr_apply]

@[simp]
theorem extendFreePerm_one (r f : ℕ) : extendFreePerm r (1 : Equiv.Perm (Fin f)) = 1 := by
  ext x
  simp [extendFreePerm]

@[simp]
theorem extendFreePerm_mul (r f : ℕ) (τ₁ τ₂ : Equiv.Perm (Fin f)) :
    extendFreePerm r (τ₁ * τ₂) = extendFreePerm r τ₁ * extendFreePerm r τ₂ := by
  ext x
  simp [extendFreePerm, Equiv.Perm.mul_apply]

/-- Input index words `Fin k → Fin (r + f)` whose multiset matches `G.rhs`. -/
def MatchingInputWords {k l : ℕ} (G : GroupedMapLabel k l) : Type :=
  {w : Fin k → Fin (G.groupedOutput.numColors + G.numFree) // Sym.ofFn w = G.rhs}

instance instFintypeMatchingInputWords {k l : ℕ} (G : GroupedMapLabel k l) :
    Fintype (MatchingInputWords G) :=
  inferInstanceAs (Fintype {w : Fin k → Fin (G.groupedOutput.numColors + G.numFree) //
    Sym.ofFn w = G.rhs})

/-- Action of `freeSymmetries G.freeIn` on `MatchingInputWords G` by permuting free indices. -/
scoped instance instMulActionFreeSym {k l : ℕ} (G : GroupedMapLabel k l) :
    MulAction (freeSymmetries G.freeIn) (MatchingInputWords G) where
  smul τ w := ⟨extendFreePerm G.groupedOutput.numColors τ.1 ∘ w.1, by
    rw [← Sym.map_ofFn, w.2]
    ext x
    obtain ⟨y, rfl⟩ := (extendFreePerm G.groupedOutput.numColors τ.1).surjective x
    rw [Sym.coe_map,
      Multiset.count_map_eq_count' _ _ (extendFreePerm G.groupedOutput.numColors τ.1).injective]
    refine Fin.addCases (fun q => ?_) (fun p => ?_) y
    · rw [extendFreePerm_castAdd]
    · rw [extendFreePerm_natAdd]
      exact (G.rhs_free_count p).trans
        ((congrFun τ.2 p).symm.trans (G.rhs_free_count (τ.1 p)).symm)⟩
  one_smul _ := Subtype.ext (funext fun i => by
    change extendFreePerm G.groupedOutput.numColors (1 : Equiv.Perm (Fin G.numFree)) _ = _
    simp)
  mul_smul a b _ := Subtype.ext (funext fun i => by
    change extendFreePerm G.groupedOutput.numColors (a.1 * b.1) _ =
      extendFreePerm G.groupedOutput.numColors a.1 (extendFreePerm G.groupedOutput.numColors b.1 _)
    simp [Equiv.Perm.mul_apply])

/-- Because every free color has at least one input wire (`0 < G.freeIn p`), `freeSymmetries`
acts freely on `MatchingInputWords G`. -/
theorem freeSym_acts_freely {k l : ℕ} (G : GroupedMapLabel k l)
    (τ : freeSymmetries G.freeIn) (w : MatchingInputWords G) (h : τ • w = w) : τ = 1 := by
  refine Subtype.ext (Equiv.ext fun p => ?_)
  have hpos : 0 < G.freeIn p := G.freeIn_pos p
  rw [← G.rhs_free_count p, ← w.2, count_Sym_ofFn_eq_card_filter] at hpos
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  have heq : extendFreePerm G.groupedOutput.numColors τ.1 (w.1 i) = w.1 i :=
    congrFun (congrArg Subtype.val h) i
  rw [(Finset.mem_filter.mp hi).2, extendFreePerm_natAdd] at heq
  exact Fin.ext (by simpa using congrArg Fin.val heq)

/-- A term on the right-hand side of a left grouped map label: `numFree` free indices and an
ordered input tuple `Fin k → Fin (r + numFree)`. -/
structure LeftGroupedTerm (k r : ℕ) where
  /-- Number of free labels appearing in this term. -/
  numFree : ℕ
  /-- Ordered input word over `Fin (r + numFree)`. -/
  word : Fin k → Fin (r + numFree)

namespace LeftGroupedTerm

instance instDecidableEq (k r : ℕ) : DecidableEq (LeftGroupedTerm k r) := by
  rintro ⟨f₁, w₁⟩ ⟨f₂, w₂⟩
  by_cases hf : f₁ = f₂
  · subst hf
    exact decidable_of_iff (w₁ = w₂)
      ⟨fun h => by subst h; rfl, fun h => by cases h; rfl⟩
  · exact isFalse fun h => hf (congrArg LeftGroupedTerm.numFree h)

/-- Transports a `LeftGroupedTerm` across an equality `r₁ = r₂` of fixed color counts. -/
def cast {k r₁ r₂ : ℕ} (h : r₁ = r₂) (t : LeftGroupedTerm k r₁) : LeftGroupedTerm k r₂ :=
  ⟨t.numFree, fun i => Fin.cast (congrArg (· + t.numFree) h) (t.word i)⟩

/-- Definitional unfolding of `LeftGroupedTerm.cast`. -/
theorem cast_def {k r₁ r₂ : ℕ} (h : r₁ = r₂) (t : LeftGroupedTerm k r₁) :
    cast h t = ⟨t.numFree, fun i => Fin.cast (congrArg (· + t.numFree) h) (t.word i)⟩ := by rfl

/-- Injectivity of `LeftGroupedTerm.cast h`. -/
theorem cast_injective {k r₁ r₂ : ℕ} (h : r₁ = r₂) : Function.Injective (cast (k := k) h) := by
  rintro ⟨f₁, w₁⟩ ⟨f₂, w₂⟩ hw
  have hf : f₁ = f₂ := congrArg LeftGroupedTerm.numFree hw
  subst hf
  have hweq : w₁ = w₂ := funext fun i => Fin.ext (by
    simpa [cast] using congrArg (fun t : LeftGroupedTerm k r₂ => (t.word i).1) hw)
  subst hweq
  rfl

end LeftGroupedTerm

/-- **Subprocedure IV**: unrolls the unordered RHS of a grouped map label `G` into canonical
orbit representatives of `MatchingInputWords G` modulo `freeSymmetries G.freeIn`. -/
noncomputable def subprocedureIV {k l : ℕ} (G : GroupedMapLabel k l) :
    Finset (LeftGroupedTerm k G.groupedOutput.numColors) :=
  (orbitReps (G := freeSymmetries G.freeIn) (X := MatchingInputWords G)).image
    fun w => ⟨G.numFree, w.1⟩

theorem subprocedureIV_def {k l : ℕ} (G : GroupedMapLabel k l) :
    subprocedureIV G =
      (orbitReps (G := freeSymmetries G.freeIn) (X := MatchingInputWords G)).image
        fun w => ⟨G.numFree, w.1⟩ := by rfl

/-- Evaluates a left grouped RHS term `t` on input tensor `T` at fixed assignment
`c : Fin r ↪ Fin n`, summing over all injective extensions `φ : Fin (r + t.numFree) ↪ Fin n`
of `c`. -/
noncomputable def evalLeftGroupedTerm {n k r : ℕ} (t : LeftGroupedTerm k r)
    (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ) (c : Fin r ↪ Fin n) : ℝ :=
  ∑ φ : {φ : Fin (r + t.numFree) ↪ Fin n // ∀ q, φ (Fin.castAdd t.numFree q) = c q},
    (TauCeti.tensorPowerBasis ℝ n k).repr T (φ.1 ∘ t.word)

/-- Transporting a `LeftGroupedTerm` across `r₁ = r₂` commutes with `evalLeftGroupedTerm`. -/
theorem evalLeftGroupedTerm_cast {n k r₁ r₂ : ℕ} (h : r₁ = r₂)
    (t : LeftGroupedTerm k r₁) (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ) (c : Fin r₂ ↪ Fin n) :
    evalLeftGroupedTerm (t.cast h) T c =
      evalLeftGroupedTerm t T ⟨fun q => c (Fin.cast h q),
        fun _ _ hq => Fin.cast_injective h (c.injective hq)⟩ := by
  let e : Fin (r₁ + t.numFree) ≃ Fin (r₂ + t.numFree) :=
    (Fin.castOrderIso (congrArg (· + t.numFree) h)).toEquiv
  let eqPhi :
      {φ : Fin (r₂ + t.numFree) ↪ Fin n // ∀ q, φ (Fin.castAdd t.numFree q) = c q} ≃
      {φ : Fin (r₁ + t.numFree) ↪ Fin n // ∀ q, φ (Fin.castAdd t.numFree q) = c (Fin.cast h q)} :=
    { toFun := fun φ => ⟨e.toEmbedding.trans φ.1, fun q => by
        have hq : e (Fin.castAdd t.numFree q) = Fin.castAdd t.numFree (Fin.cast h q) := Fin.ext rfl
        simpa [hq] using φ.2 (Fin.cast h q)⟩
      invFun := fun φ => ⟨e.symm.toEmbedding.trans φ.1, fun q => by
        have hq : e.symm (Fin.castAdd t.numFree q) = Fin.castAdd t.numFree (Fin.cast h.symm q) :=
          Fin.ext rfl
        simpa [hq] using φ.2 (Fin.cast h.symm q)⟩
      left_inv := fun _ => Subtype.ext (by ext x; simp [e])
      right_inv := fun _ => Subtype.ext (by ext x; simp [e]) }
  exact Fintype.sum_equiv eqPhi _ _ fun _ => rfl

/-- **Subprocedure IV correctness**: unrolling the RHS of `G` preserves tensor evaluation for
every input tensor `T` and every injective fixed-color assignment `c`. -/
theorem evalLeftGrouped_eq_evalGrouped {n k l : ℕ} (G : GroupedMapLabel k l)
    (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ) (c : Fin G.groupedOutput.numColors ↪ Fin n) :
    ∑ t ∈ subprocedureIV G, evalLeftGroupedTerm t T c = evalGroupedMapLabel G T c := by
  classical
  let r := G.groupedOutput.numColors
  let f := G.numFree
  let S_orb := orbitReps (G := freeSymmetries G.freeIn) (X := MatchingInputWords G)
  have hsum_img :
      ∑ t ∈ subprocedureIV G, evalLeftGroupedTerm t T c =
        ∑ w ∈ S_orb,
          ∑ φ : {φ : Fin (r + f) ↪ Fin n // ∀ q, φ (Fin.castAdd f q) = c q},
            (TauCeti.tensorPowerBasis ℝ n k).repr T (φ.1 ∘ w.1) := by
    rw [subprocedureIV_def, Finset.sum_image]
    · rfl
    · intro w₁ _ w₂ _ hw
      exact Subtype.ext (funext fun i => Fin.ext (by
        simpa using congrArg (fun t : LeftGroupedTerm k r => (t.word i).1) hw))
  rw [hsum_img, ← Finset.sum_product', evalGroupedMapLabel_def]
  refine Finset.sum_bij (fun p _ => p.2.1 ∘ p.1.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨w, ⟨φ, hφ⟩⟩ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨φ, hφ, by rw [← Sym.map_ofFn, w.2]⟩
  · rintro ⟨w₁, ⟨φ₁, hφ₁⟩⟩ hw₁ ⟨w₂, ⟨φ₂, hφ₂⟩⟩ hw₂ heq
    have hw₁_orb : w₁ ∈ S_orb := (Finset.mem_product.mp hw₁).1
    have hw₂_orb : w₂ ∈ S_orb := (Finset.mem_product.mp hw₂).1
    have hhit : ∀ p : Fin f, ∃ i : Fin k, w₁.1 i = Fin.natAdd r p := fun p => by
      have hpos := G.freeIn_pos p
      rw [← G.rhs_free_count p, ← w₁.2, count_Sym_ofFn_eq_card_filter] at hpos
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      exact ⟨i, (Finset.mem_filter.mp hi).2⟩
    have himg_free : ∀ p : Fin f, ∃ p' : Fin f, φ₂ (Fin.natAdd r p') = φ₁ (Fin.natAdd r p) := by
      intro p
      obtain ⟨i, hi⟩ := hhit p
      have heqi : φ₁ (w₁.1 i) = φ₂ (w₂.1 i) := congrFun heq i
      rw [hi] at heqi
      have hcase : ∀ x : Fin (r + f),
          w₂.1 i = x → ∃ p', φ₂ (Fin.natAdd r p') = φ₁ (Fin.natAdd r p) :=
        Fin.addCases
          (fun q hq => by
            rw [hq, hφ₂ q] at heqi
            have := congrArg Fin.val (φ₁.injective (heqi.trans (hφ₁ q).symm))
            simp at this
            omega)
          (fun p' hp' => ⟨p', by rw [hp'] at heqi; exact heqi.symm⟩)
      exact hcase (w₂.1 i) rfl
    let τ_fun : Fin f → Fin f := fun p => Classical.choose (himg_free p)
    have hτ_spec : ∀ p, φ₂ (Fin.natAdd r (τ_fun p)) = φ₁ (Fin.natAdd r p) := fun p =>
      Classical.choose_spec (himg_free p)
    have hτ_inj : Function.Injective τ_fun := fun p₁ p₂ h => Fin.ext (by
      have hval := congrArg (fun p => φ₂ (Fin.natAdd r p)) h
      rw [hτ_spec p₁, hτ_spec p₂] at hval
      simpa using congrArg Fin.val (φ₁.injective hval))
    let τ : Equiv.Perm (Fin f) :=
      Equiv.ofBijective τ_fun (Finite.injective_iff_bijective.mp hτ_inj)
    have hφ_comp : φ₂ ∘ extendFreePerm r τ = φ₁ := funext (Fin.addCases
      (fun q => by simp [extendFreePerm_castAdd, hφ₁, hφ₂])
      (fun p => by simp [extendFreePerm_natAdd, τ, hτ_spec p]))
    have hw_comp : extendFreePerm r τ ∘ w₁.1 = w₂.1 := funext fun i => φ₂.injective
      ((congrFun hφ_comp (w₁.1 i)).trans (congrFun heq i))
    have hτ_mem : τ ∈ freeSymmetries G.freeIn := funext fun p => by
      have hcnt1 := G.rhs_free_count (τ p)
      have hcnt2 := G.rhs_free_count p
      rw [← w₂.2, count_Sym_ofFn_eq_card_filter] at hcnt1
      rw [← w₁.2, count_Sym_ofFn_eq_card_filter] at hcnt2
      change G.freeIn (τ p) = G.freeIn p
      rw [← hcnt1, ← hcnt2]
      refine congrArg Finset.card (Finset.ext fun i => ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hw_comp, Function.comp_apply]
      rw [← extendFreePerm_natAdd r f τ p, (extendFreePerm r τ).injective.eq_iff]
    have hw_eq : w₁ = w₂ :=
      orbitReps_unique_of_orbit hw₁_orb hw₂_orb ⟨⟨τ, hτ_mem⟩, Subtype.ext hw_comp⟩
    subst hw_eq
    have hφ_eq : φ₁ = φ₂ := Function.Embedding.ext
      (Fin.addCases (fun q => (hφ₁ q).trans (hφ₂ q).symm)
        (fun p => by
          obtain ⟨i, hi⟩ := hhit p
          have heqi : φ₁ (w₁.1 i) = φ₂ (w₁.1 i) := congrFun heq i
          rw [← hi, heqi, hi]))
    exact Prod.ext rfl (Subtype.ext hφ_eq)
  · intro J hJ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
    rcases hJ with ⟨φ, hφ, hsym⟩
    obtain ⟨w_base, hw_base⟩ := Sym.ofFn_surjective G.rhs
    have hEq : Sym.ofFn J = Sym.ofFn (φ ∘ w_base) := by rw [hsym, ← Sym.map_ofFn, hw_base]
    obtain ⟨ρ, hρ⟩ := Sym.ofFn_eq_ofFn_iff.mp hEq
    let w : MatchingInputWords G :=
      ⟨w_base ∘ ρ.symm, by simpa [Sym.ofFn_comp_perm] using hw_base⟩
    obtain ⟨w₀, hw₀_orb, τ, hτ⟩ := exists_orbitRep_of_free (G := freeSymmetries G.freeIn) w
    let φ' : {φ' : Fin (r + f) ↪ Fin n // ∀ q, φ' (Fin.castAdd f q) = c q} :=
      ⟨(extendFreePerm r τ.1).toEmbedding.trans φ, fun q => by
        change φ (extendFreePerm r τ.1 (Fin.castAdd f q)) = c q
        rw [extendFreePerm_castAdd, hφ q]⟩
    refine ⟨(w₀, φ'), Finset.mem_product.mpr ⟨hw₀_orb, Finset.mem_univ _⟩, funext fun i => ?_⟩
    have hτi : extendFreePerm r τ.1 (w₀.1 i) = w.1 i := congrFun (congrArg Subtype.val hτ) i
    change φ (extendFreePerm r τ.1 (w₀.1 i)) = J i
    rw [hτi]
    calc φ (w_base (ρ.symm i)) = J (ρ (ρ.symm i)) := (congrFun hρ (ρ.symm i)).symm
      _ = J i := congrArg J (Equiv.apply_symm_apply ρ i)

/-! ### Left Grouped Map Labels, Subprocedure V, and Main Procedure -/

/-- Combined left grouped map label associated with grouped output `g` (Main Procedure Step
2(e)). -/
@[ext]
structure LeftGroupedMapLabel (k l : ℕ) where
  /-- Common grouped output pattern. -/
  groupedOutput : GroupedOutput l
  /-- Canonical left-hand-side output label tuple. -/
  lhs : Fin l → Fin groupedOutput.numColors
  /-- Combined set of unrolled right-hand-side terms across all valid diagrams for `g`. -/
  terms : Finset (LeftGroupedTerm k groupedOutput.numColors)

/-- Main Procedure Step 2(c)–(e): converts all `n`-admissible fully labelled diagrams for grouped
output `g` into left grouped map labels and sums their right-hand sides. -/
noncomputable def subprocedureIVGrouped {k l : ℕ} (π : Bipartition k l) (n : ℕ)
    (g : GroupedOutput l) : LeftGroupedMapLabel k l where
  groupedOutput := g
  lhs := g.canonicalTuple
  terms := ((subprocedureIIForGrouped π g).filter fun F => F.numSpiders ≤ n).biUnion fun F =>
    let G := toGroupedMapLabel F
    if h : G.groupedOutput.numColors = g.numColors then
      (subprocedureIV G).image (LeftGroupedTerm.cast h)
    else ∅

@[simp]
theorem subprocedureIVGrouped_groupedOutput {k l : ℕ} (π : Bipartition k l) (n : ℕ)
    (g : GroupedOutput l) : (subprocedureIVGrouped π n g).groupedOutput = g := by rfl

@[simp]
theorem subprocedureIVGrouped_lhs {k l : ℕ} (π : Bipartition k l) (n : ℕ)
    (g : GroupedOutput l) : (subprocedureIVGrouped π n g).lhs = g.canonicalTuple := by rfl

theorem subprocedureIVGrouped_terms {k l : ℕ} (π : Bipartition k l) (n : ℕ)
    (g : GroupedOutput l) :
    (subprocedureIVGrouped π n g).terms =
      ((subprocedureIIForGrouped π g).filter fun F => F.numSpiders ≤ n).biUnion fun F =>
        let G := toGroupedMapLabel F
        if h : G.groupedOutput.numColors = g.numColors then
          (subprocedureIV G).image (LeftGroupedTerm.cast h)
        else ∅ := by rfl

/-- Subgroup of permutations of the `g.numColors` fixed output labels preserving multiplicities
`g.counts`. -/
def outSymmetries {l : ℕ} (g : GroupedOutput l) : Subgroup (Equiv.Perm (Fin g.numColors)) where
  carrier := {σ | g.counts ∘ σ = g.counts}
  one_mem' := rfl
  mul_mem' {a b} ha hb := funext fun q => (congrFun ha (b q)).trans (congrFun hb q)
  inv_mem' {a} ha := funext fun q => by
    simpa [Function.comp_apply] using (congrFun ha (a⁻¹ q)).symm

/-- Output index words `Fin l → Fin g.numColors` realizing the grouped output multiplicities
`g.counts`. -/
def MatchingOutputWords {l : ℕ} (g : GroupedOutput l) : Type :=
  {u : Fin l → Fin g.numColors // ∀ q, (Finset.univ.filter fun i => u i = q).card = g.counts q}

instance instFintypeMatchingOutputWords {l : ℕ} (g : GroupedOutput l) :
    Fintype (MatchingOutputWords g) :=
  inferInstanceAs (Fintype {u : Fin l → Fin g.numColors //
    ∀ q, (Finset.univ.filter fun i => u i = q).card = g.counts q})

/-- Action of `outSymmetries g` on `MatchingOutputWords g` by relabelling fixed output colors. -/
scoped instance instMulActionOutSym {l : ℕ} (g : GroupedOutput l) :
    MulAction (outSymmetries g) (MatchingOutputWords g) where
  smul σ u := ⟨σ.1 ∘ u.1, fun q => by
    change (Finset.univ.filter fun i => σ.1 (u.1 i) = q).card = g.counts q
    have hfilt : (Finset.univ.filter fun i => σ.1 (u.1 i) = q) =
        Finset.univ.filter fun i => u.1 i = σ.1.symm q := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply],
        fun h => by rw [h, Equiv.apply_symm_apply]⟩
    rw [hfilt, u.2 (σ.1.symm q)]
    exact congrFun ((outSymmetries g).inv_mem σ.2) q⟩
  one_smul _ := Subtype.ext rfl
  mul_smul _ _ _ := Subtype.ext (funext fun _ => rfl)

/-- Because every grouped-output label occurs on at least one output wire (`0 < g.counts q`),
`outSymmetries g` acts freely on `MatchingOutputWords g`. -/
theorem outSym_acts_freely {l : ℕ} (g : GroupedOutput l)
    (σ : outSymmetries g) (u : MatchingOutputWords g) (h : σ • u = u) : σ = 1 := by
  refine Subtype.ext (Equiv.ext fun q => ?_)
  have hpos : 0 < g.counts q := g.counts_pos q
  rw [← u.2 q] at hpos
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  have heq : σ.1 (u.1 i) = u.1 i := congrFun (congrArg Subtype.val h) i
  rwa [(Finset.mem_filter.mp hi).2] at heq

/-- A map label (or transformation map label) produced by Subprocedure V: an unrolled left-hand
side pattern `lhsPattern` paired with the right-hand side formal sum `rhsTerms`. -/
structure MapLabel (k l : ℕ) where
  /-- Grouped output pattern defining the fixed color labels. -/
  groupedOutput : GroupedOutput l
  /-- Left-hand-side output label pattern in the orbit of `groupedOutput`. -/
  lhsPattern : Fin l → Fin groupedOutput.numColors
  /-- Every fixed label appears on `lhsPattern` with multiplicity `groupedOutput.counts q`. -/
  lhs_count : ∀ q, (Finset.univ.filter fun i => lhsPattern i = q).card = groupedOutput.counts q
  /-- Unrolled right-hand-side terms over `Fin (numColors + numFree)`. -/
  rhsTerms : Finset (LeftGroupedTerm k groupedOutput.numColors)

namespace MapLabel

instance instDecidableEq (k l : ℕ) : DecidableEq (MapLabel k l) := by
  rintro ⟨g₁, l₁, _, r₁⟩ ⟨g₂, l₂, _, r₂⟩
  by_cases hg : g₁ = g₂
  · subst hg
    exact decidable_of_iff (l₁ = l₂ ∧ r₁ = r₂)
      ⟨fun ⟨h1, h2⟩ => by subst h1 h2; rfl, fun h => by cases h; exact ⟨rfl, rfl⟩⟩
  · exact isFalse fun h => hg (congrArg MapLabel.groupedOutput h)

end MapLabel

/-- **Subprocedure V**: unrolls the left-hand side of a left grouped map label `L` across all
`outSymmetries L.groupedOutput`-orbits on `MatchingOutputWords L.groupedOutput`. -/
noncomputable def subprocedureV {k l : ℕ} (L : LeftGroupedMapLabel k l) : Finset (MapLabel k l) :=
  (orbitReps (G := outSymmetries L.groupedOutput)
    (X := MatchingOutputWords L.groupedOutput)).image
      fun u => ⟨L.groupedOutput, u.1, u.2, L.terms⟩

theorem subprocedureV_def {k l : ℕ} (L : LeftGroupedMapLabel k l) :
    subprocedureV L =
      (orbitReps (G := outSymmetries L.groupedOutput)
        (X := MatchingOutputWords L.groupedOutput)).image
          fun u => ⟨L.groupedOutput, u.1, u.2, L.terms⟩ := by rfl

/-- **Main Procedure** (Section 7 / Appendix D): generates the finite set of transformation map
labels representing `D_π(T)` for a `(k, l)`-bipartition `π` and ambient dimension `n`. -/
noncomputable def mapLabelProcedure (n : ℕ) {k l : ℕ} (π : Bipartition k l) :
    Finset (MapLabel k l) :=
  ((Finset.univ : Finset (GroupedOutput l)).filter fun g =>
      ((subprocedureIIForGrouped π g).filter fun F => F.numSpiders ≤ n).Nonempty).biUnion
    fun g => subprocedureV (subprocedureIVGrouped π n g)

theorem mapLabelProcedure_def (n : ℕ) {k l : ℕ} (π : Bipartition k l) :
    mapLabelProcedure n π =
      ((Finset.univ : Finset (GroupedOutput l)).filter fun g =>
          ((subprocedureIIForGrouped π g).filter fun F => F.numSpiders ≤ n).Nonempty).biUnion
        fun g => subprocedureV (subprocedureIVGrouped π n g) := by rfl

/-- Evaluates a single transformation map label `M` on tensor `T` at output index `I : Fin l →
Fin n` (Main Procedure Step 4). -/
noncomputable def evalMapLabel (n k l : ℕ) (M : MapLabel k l)
    (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ) (I : Fin l → Fin n) : ℝ := by
  classical
  exact ∑ c : Fin M.groupedOutput.numColors ↪ Fin n,
    if c ∘ M.lhsPattern = I then ∑ t ∈ M.rhsTerms, evalLeftGroupedTerm t T c else 0

theorem evalMapLabel_def (n k l : ℕ) (M : MapLabel k l)
    (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ) (I : Fin l → Fin n) :
    evalMapLabel n k l M T I =
      ∑ c : Fin M.groupedOutput.numColors ↪ Fin n,
        @ite ℝ (c ∘ M.lhsPattern = I) (Classical.propDecidable _)
          (∑ t ∈ M.rhsTerms, evalLeftGroupedTerm t T c) 0 := by
  classical
  dsimp only [evalMapLabel]
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 1

/-- Evaluates a set of transformation map labels on tensor `T` at output index `I : Fin l →
Fin n`. -/
noncomputable def evalMapLabels (n k l : ℕ) (labels : Finset (MapLabel k l))
    (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ) (I : Fin l → Fin n) : ℝ :=
  ∑ M ∈ labels, evalMapLabel n k l M T I

theorem evalMapLabels_def (n k l : ℕ) (labels : Finset (MapLabel k l))
    (T : ⨂[ℝ] _ : Fin k, Fin n → ℝ) (I : Fin l → Fin n) :
    evalMapLabels n k l labels T I = ∑ M ∈ labels, evalMapLabel n k l M T I := by rfl

end Papers.arxiv_2503_11276
