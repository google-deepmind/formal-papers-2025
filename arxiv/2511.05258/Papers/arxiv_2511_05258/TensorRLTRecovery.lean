module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liding Xu, Ye-Chao Liu, Sebastian Pokutta,
   "Convex semidefinite tensor optimization and quantum entanglement", arXiv:2511.05258,
   https://arxiv.org/abs/2511.05258v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_05258.TensorRLT

/-!
# Tensor RLT Steps 2–4 and Worked 4-Term Example

Continuation of Section 4.1.4 (`L1161–1186`) of *Convex semidefinite tensor
optimization and quantum entanglement* (`arXiv:2511.05258v2`) under standard Lean axioms:
- **Steps 2–4 of Tensor RLT (`L1161–1170`)**: `FactorAtom.expand`, `expandFactorAtoms`,
  `evalExpandedRLT`, `evalLinearizedRLT`, `evalFactorAtoms_eq_evalExpandedRLT`,
  `evalExpandedRLT_eq_evalLinearizedRLT`, and `evalLinearizedRLT_sound`.
- **Example `L1174–1186`**: `evalLinearizedRLT_rltExampleAtoms_eq`,
  `rltExample_valid_equality`, and `rltExample_nonvacuity`.

DPS constraint recovery (`L1188–1194`) and the `L1191` erratum are proved in the companion module
`Papers.arxiv_2511_05258.TensorRLTDPS`.

## Main declarations

- `Papers.arxiv_2511_05258.FactorAtom.expand`,
  `Papers.arxiv_2511_05258.expandFactorAtoms`,
  `Papers.arxiv_2511_05258.evalExpandedRLT`,
  `Papers.arxiv_2511_05258.evalLinearizedRLT`,
  `Papers.arxiv_2511_05258.evalFactorAtoms_eq_evalExpandedRLT`,
  `Papers.arxiv_2511_05258.evalLinearizedRLT_evalBaseWord_eq_evalFactorAtoms`,
  `Papers.arxiv_2511_05258.evalLinearizedRLT_sound`.
- `Papers.arxiv_2511_05258.evalLinearizedRLT_rltExampleAtoms_eq`,
  `Papers.arxiv_2511_05258.rltExample_valid_equality`,
  `Papers.arxiv_2511_05258.rltExample_nonvacuity`.
-/

public section

namespace Papers.arxiv_2511_05258

open scoped ComplexOrder Kronecker

/-! ### 1. Tensor RLT Steps 2–4: Expansion, Rewriting, and Linearization Soundness -/

section TensorRLTSteps

/-- Expand a single `FactorAtom N` into a real-weighted list of `ExtFactor N` words (`L1161`). -/
@[expose] def FactorAtom.expand {N : Type*} :
    FactorAtom N → List (ℝ × List (ExtFactor N))
  | .pos k => [(1, [.var k])]
  | .subFromId k => [(1, [.id k]), (-1, [.var k])]
  | .transposePos k => [(1, [.transpose k])]
  | .transposeSubFromId k => [(1, [.id k]), (-1, [.transpose k])]
  | .traceSubOne k => [(1, [.traceVar k]), (-1, [])]
  | .traceTransposeSubOne k => [(1, [.traceTranspose k]), (-1, [])]

@[simp] lemma FactorAtom.expand_pos {N : Type*} (k : N) :
    (FactorAtom.pos k).expand = [(1, [.var k])] := rfl
@[simp] lemma FactorAtom.expand_subFromId {N : Type*} (k : N) :
    (FactorAtom.subFromId k).expand = [(1, [.id k]), (-1, [.var k])] := rfl
@[simp] lemma FactorAtom.expand_transposePos {N : Type*} (k : N) :
    (FactorAtom.transposePos k).expand = [(1, [.transpose k])] := rfl
@[simp] lemma FactorAtom.expand_transposeSubFromId {N : Type*} (k : N) :
    (FactorAtom.transposeSubFromId k).expand = [(1, [.id k]), (-1, [.transpose k])] := rfl
@[simp] lemma FactorAtom.expand_traceSubOne {N : Type*} (k : N) :
    (FactorAtom.traceSubOne k).expand = [(1, [.traceVar k]), (-1, [])] := rfl
@[simp] lemma FactorAtom.expand_traceTransposeSubOne {N : Type*} (k : N) :
    (FactorAtom.traceTransposeSubOne k).expand = [(1, [.traceTranspose k]), (-1, [])] := rfl

/-- Step 2 expansion (`L1161–1164`): expand a list of `FactorAtom N` factors into a real-weighted
linear combination of extended tensor monomials in `List (ExtFactor N)`. -/
@[expose] def expandFactorAtoms {N : Type*} :
    List (FactorAtom N) → List (ℝ × List (ExtFactor N))
  | [] => [(1, [])]
  | a :: rest => a.expand.flatMap fun (c, p) ↦
      (expandFactorAtoms rest).map fun (c', w) ↦ (c * c', p ++ w)

@[simp] lemma expandFactorAtoms_nil {N : Type*} :
    expandFactorAtoms ([] : List (FactorAtom N)) = [(1, [])] := rfl

lemma expandFactorAtoms_cons {N : Type*} (a : FactorAtom N) (rest : List (FactorAtom N)) :
    expandFactorAtoms (a :: rest) = a.expand.flatMap fun (c, p) ↦
      (expandFactorAtoms rest).map fun (c', w) ↦ (c * c', p ++ w) := rfl

private lemma extUntraced_append {N : Type*} (w₁ w₂ : List (ExtFactor N)) :
    extUntraced (w₁ ++ w₂) = extUntraced w₁ ++ extUntraced w₂ := by
  simp [extUntraced_def, List.filter_append]

private lemma atomMatrixList_cons_isScalar_false {N : Type*} {a : FactorAtom N}
    (ha : a.isScalar = false) (rest : List (FactorAtom N)) :
    atomMatrixList (a :: rest) = a :: atomMatrixList rest := by
  simp [atomMatrixList_def, ha]

private lemma atomMatrixList_cons_isScalar_true {N : Type*} {a : FactorAtom N}
    (ha : a.isScalar = true) (rest : List (FactorAtom N)) :
    atomMatrixList (a :: rest) = atomMatrixList rest := by
  simp [atomMatrixList_def, ha, Bool.false_eq_true]

private lemma extUntraced_mode_single {N : Type*} {a : FactorAtom N} {c : ℝ}
    {p : List (ExtFactor N)} (hp : (c, p) ∈ a.expand) :
    (extUntraced p).map ExtFactor.mode = (atomMatrixList [a]).map FactorAtom.mode := by
  rcases a with k | k | k | k | k | k <;>
    simp only [FactorAtom.expand, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hp
  · rcases hp with ⟨_, rfl⟩; rfl
  · rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  · rcases hp with ⟨_, rfl⟩; rfl
  · rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  · rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  · rcases hp with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl

/-- Mode invariance of Step 2 expansion: every term `(c, w) ∈ expandFactorAtoms atoms` has the
same untraced mode list as `atomMatrixList atoms`. -/
theorem extUntraced_mode_eq_of_mem_expandFactorAtoms {N : Type*}
    {atoms : List (FactorAtom N)} {c : ℝ} {w : List (ExtFactor N)}
    (hw : (c, w) ∈ expandFactorAtoms atoms) :
    (extUntraced w).map ExtFactor.mode = (atomMatrixList atoms).map FactorAtom.mode := by
  induction atoms generalizing c w with
  | nil =>
    simp only [expandFactorAtoms_nil, List.mem_singleton, Prod.mk.injEq] at hw
    rcases hw with ⟨_, rfl⟩
    simp
  | cons a rest ih =>
    rw [expandFactorAtoms_cons, List.mem_flatMap] at hw
    rcases hw with ⟨⟨c₁, p₁⟩, hp₁, hw'⟩
    rw [List.mem_map] at hw'
    rcases hw' with ⟨⟨c₂, w₂⟩, hw₂, hpair⟩
    have hw_eq : w = p₁ ++ w₂ := congrArg Prod.snd hpair.symm
    subst hw_eq
    rw [extUntraced_append, List.map_append, extUntraced_mode_single hp₁, ih hw₂,
      ← List.map_append]
    congr 1
    simp only [atomMatrixList_def, List.filter_cons]
    cases a.isScalar <;> simp

/-- Canonical index equivalence identifying `TensorIdx (extWordDims d w)` with
`TensorIdx (atomDims d atoms)` for any expanded term `w`. -/
@[expose] def expandTermIdxEquiv {N : Type*} (d : N → ℕ) (atoms : List (FactorAtom N))
    (w : List (ExtFactor N))
    (h : (extUntraced w).map ExtFactor.mode = (atomMatrixList atoms).map FactorAtom.mode) :
    TensorIdx (extWordDims d w) ≃ TensorIdx (atomDims d atoms) :=
  tensorIdxCongr (by simpa using congrArg List.length h) fun i ↦ by
    have hm := congrArg (fun l : List N ↦ l[i.1]?) h
    have h1 : i.1 < ((extUntraced w).map ExtFactor.mode).length := by simp [i.isLt]
    have h2 : i.1 < ((atomMatrixList atoms).map FactorAtom.mode).length := by
      simpa [congrArg List.length h] using h1
    simp only [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.some.injEq,
      List.getElem_map] at hm
    exact congrArg d hm

@[simp] lemma expandTermIdxEquiv_symm_apply_val {N : Type*} (d : N → ℕ)
    (atoms : List (FactorAtom N)) (w : List (ExtFactor N))
    (h : (extUntraced w).map ExtFactor.mode = (atomMatrixList atoms).map FactorAtom.mode)
    (τ : TensorIdx (atomDims d atoms)) (i : Fin (extUntraced w).length) :
    ((expandTermIdxEquiv d atoms w h).symm τ i).1 =
      (τ (i.cast (by simpa using congrArg List.length h))).1 := by
  simp [expandTermIdxEquiv]

/-- Step 2 evaluation (`L1161–1164`): sum of expanded terms `a_i • evalExtWord d Z w_i` in
`HermTensorSpace (atomDims d atoms)`. -/
@[expose] noncomputable def evalExpandedRLT {N : Type*} (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) (atoms : List (FactorAtom N)) :
    HermTensorSpace (atomDims d atoms) :=
  ((expandFactorAtoms atoms).attach.map fun t ↦
    t.1.1 • hermCongr (expandTermIdxEquiv d atoms t.1.2
      (extUntraced_mode_eq_of_mem_expandFactorAtoms t.2)) (evalExtWord d Z t.1.2)).sum

lemma evalExpandedRLT_def {N : Type*} (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) (atoms : List (FactorAtom N)) :
    evalExpandedRLT d Z atoms = ((expandFactorAtoms atoms).attach.map fun t ↦
      t.1.1 • hermCongr (expandTermIdxEquiv d atoms t.1.2
        (extUntraced_mode_eq_of_mem_expandFactorAtoms t.2)) (evalExtWord d Z t.1.2)).sum := by
  rfl

private lemma toMatrix_listSum {α : Type*} (l : List (Matrix.HermFrobenius α)) :
    l.sum.toMatrix = (l.map Matrix.HermFrobenius.toMatrix).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.sum_cons, ih]

private lemma list_sum_matrix_apply {α R : Type*} [AddCommMonoid R]
    (l : List (Matrix α α R)) (σ τ : α) :
    l.sum σ τ = (l.map fun M ↦ M σ τ).sum := by
  induction l with
  | nil => rfl
  | cons M Ms ih => simp [List.sum_cons, ih]

private lemma list_sum_map_attach {α : Type*} (l : List α) (f : α → ℂ) :
    (l.attach.map fun t ↦ f t.1).sum = (l.map f).sum := by
  simp

private lemma list_sum_flatMap {α β : Type*} (l₁ : List α) (g : α → List β) (f : β → ℂ) :
    ((l₁.flatMap g).map f).sum = (l₁.map fun a ↦ ((g a).map f).sum).sum := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private noncomputable def evalUntracedList {N : Type*} [DecidableEq N] (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) :
    List (ExtFactor N) → List (Σ k : N, Fin (d k)) → List (Σ k : N, Fin (d k)) → ℂ
  | [], [], [] => 1
  | f :: u, ⟨k₁, a⟩ :: σs, ⟨k₂, b⟩ :: τs =>
    if h₁ : f.mode = k₁ then
      if h₂ : f.mode = k₂ then
        (f.matrixEval d Z).toMatrix (Fin.cast (congrArg d h₁.symm) a)
          (Fin.cast (congrArg d h₂.symm) b) * evalUntracedList d Z u σs τs
      else 0
    else 0
  | _, _, _ => 0

private noncomputable def evalAtomList {N : Type*} [DecidableEq N] (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) :
    List (FactorAtom N) → List (Σ k : N, Fin (d k)) → List (Σ k : N, Fin (d k)) → ℂ
  | [], [], [] => 1
  | a :: rest, ⟨k₁, x⟩ :: σs, ⟨k₂, y⟩ :: τs =>
    if h₁ : a.mode = k₁ then
      if h₂ : a.mode = k₂ then
        (a.matrixEval d Z).toMatrix (Fin.cast (congrArg d h₁.symm) x)
          (Fin.cast (congrArg d h₂.symm) y) * evalAtomList d Z rest σs τs
      else 0
    else 0
  | _, _, _ => 0

private def idxToList {N : Type*} {d : N → ℕ} (target : List (FactorAtom N))
    (σ : ∀ i : Fin target.length, Fin (d (target[i]).mode)) : List (Σ k : N, Fin (d k)) :=
  List.ofFn fun i : Fin target.length ↦ ⟨(target[i]).mode, σ i⟩

private lemma idxToList_cons {N : Type*} {d : N → ℕ} (a : FactorAtom N)
    (rest : List (FactorAtom N))
    (σ : ∀ i : Fin (a :: rest).length, Fin (d ((a :: rest)[i]).mode)) :
    idxToList (a :: rest) σ =
      ⟨((a :: rest)[(0 : Fin (a :: rest).length)]).mode, σ 0⟩ ::
        idxToList rest (fun j ↦ σ j.succ) := by
  simp [idxToList, List.ofFn_succ]

private lemma evalUntracedList_of_eq {N : Type*} [DecidableEq N] (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) :
    ∀ (target : List (FactorAtom N)) (u : List (ExtFactor N))
      (h : u.map ExtFactor.mode = target.map FactorAtom.mode)
      (σ τ : ∀ i : Fin target.length, Fin (d (target[i]).mode)),
      evalUntracedList d Z u (idxToList target σ) (idxToList target τ) =
        ∏ i : Fin u.length,
          ((u[i]).matrixEval d Z).toMatrix
            ((tensorIdxCongr (d₁ := fun j ↦ d (u[j]).mode) (d₂ := fun j ↦ d (target[j]).mode)
              (by simpa using congrArg List.length h) fun j ↦ by
              have hm := congrArg (fun l : List N ↦ l[j.1]?) h
              have h1 : j.1 < (u.map ExtFactor.mode).length := by simp [j.isLt]
              have h2 : j.1 < (target.map FactorAtom.mode).length := by
                simpa [congrArg List.length h] using h1
              simp only [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
                Option.some.injEq, List.getElem_map] at hm
              exact congrArg d hm).symm σ i)
            ((tensorIdxCongr (d₁ := fun j ↦ d (u[j]).mode) (d₂ := fun j ↦ d (target[j]).mode)
              (by simpa using congrArg List.length h) fun j ↦ by
              have hm := congrArg (fun l : List N ↦ l[j.1]?) h
              have h1 : j.1 < (u.map ExtFactor.mode).length := by simp [j.isLt]
              have h2 : j.1 < (target.map FactorAtom.mode).length := by
                simpa [congrArg List.length h] using h1
              simp only [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
                Option.some.injEq, List.getElem_map] at hm
              exact congrArg d hm).symm τ i)
  | [], [], _, _, _ => by simp [idxToList, evalUntracedList]
  | _ :: _, [], h, _, _ => by simp at h
  | [], _ :: _, h, _, _ => by simp at h
  | a :: rest, f :: u, h, σ, τ => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases h with ⟨hm, hrest⟩
    have hm0 : f.mode = ((a :: rest)[(0 : Fin (a :: rest).length)]).mode := by
      simpa using hm
    rw [idxToList_cons, idxToList_cons, evalUntracedList]
    simp only [hm0, ↓reduceDIte]
    erw [Fin.prod_univ_succ]
    congr 1
    · exact congrArg₂ (f.matrixEval d Z).toMatrix (Fin.ext (by simp)) (Fin.ext (by simp))
    · refine (evalUntracedList_of_eq d Z rest u hrest _ _).trans ?_
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      exact congrArg₂ ((u[j]).matrixEval d Z).toMatrix (Fin.ext (by simp)) (Fin.ext (by simp))

private lemma evalAtomList_eq_prod {N : Type*} [DecidableEq N] (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) :
    ∀ (target : List (FactorAtom N))
      (σ τ : ∀ i : Fin target.length, Fin (d (target[i]).mode)),
      evalAtomList d Z target (idxToList target σ) (idxToList target τ) =
        ∏ i : Fin target.length, ((target[i]).matrixEval d Z).toMatrix (σ i) (τ i)
  | [], _, _ => by simp [idxToList, evalAtomList]
  | a :: rest, σ, τ => by
    have hm0 : a.mode = ((a :: rest)[(0 : Fin (a :: rest).length)]).mode := by simp
    rw [idxToList_cons, idxToList_cons, evalAtomList]
    simp only [hm0, ↓reduceDIte]
    erw [Fin.prod_univ_succ]
    congr 1
    refine (evalAtomList_eq_prod d Z rest _ _).trans ?_
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact congrArg₂ ((rest[j]).matrixEval d Z).toMatrix (Fin.ext rfl) (Fin.ext rfl)

private lemma evalAtomList_cons_eq {N : Type*} [DecidableEq N] (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) (a : FactorAtom N)
    (rest : List (FactorAtom N)) (xv yv : Fin (d a.mode))
    (σs' τs' : List (Σ k : N, Fin (d k))) :
    evalAtomList d Z (a :: rest) (⟨a.mode, xv⟩ :: σs') (⟨a.mode, yv⟩ :: τs') =
      (a.matrixEval d Z).toMatrix xv yv * evalAtomList d Z rest σs' τs' := by
  simp [evalAtomList]

private lemma evalAtomList_pos_cons {N : Type*} [DecidableEq N] (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) (k : N) (rest : List (FactorAtom N))
    (xv yv : Fin (d k)) (σs' τs' : List (Σ k : N, Fin (d k))) :
    evalAtomList d Z (.pos k :: rest) (⟨k, xv⟩ :: σs') (⟨k, yv⟩ :: τs') =
      (Z k).toMatrix xv yv * evalAtomList d Z rest σs' τs' :=
  evalAtomList_cons_eq d Z (.pos k) rest xv yv σs' τs'

private lemma evalAtomList_subFromId_cons {N : Type*} [DecidableEq N] (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) (k : N) (rest : List (FactorAtom N))
    (xv yv : Fin (d k)) (σs' τs' : List (Σ k : N, Fin (d k))) :
    evalAtomList d Z (.subFromId k :: rest) (⟨k, xv⟩ :: σs') (⟨k, yv⟩ :: τs') =
      (hermIdMat (d k) - Z k).toMatrix xv yv * evalAtomList d Z rest σs' τs' :=
  evalAtomList_cons_eq d Z (.subFromId k) rest xv yv σs' τs'

private lemma evalAtomList_transposePos_cons {N : Type*} [DecidableEq N] (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) (k : N) (rest : List (FactorAtom N))
    (xv yv : Fin (d k)) (σs' τs' : List (Σ k : N, Fin (d k))) :
    evalAtomList d Z (.transposePos k :: rest) (⟨k, xv⟩ :: σs') (⟨k, yv⟩ :: τs') =
      (hermTranspose (Z k)).toMatrix xv yv * evalAtomList d Z rest σs' τs' :=
  evalAtomList_cons_eq d Z (.transposePos k) rest xv yv σs' τs'

private lemma evalAtomList_transposeSubFromId_cons {N : Type*} [DecidableEq N] (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) (k : N) (rest : List (FactorAtom N))
    (xv yv : Fin (d k)) (σs' τs' : List (Σ k : N, Fin (d k))) :
    evalAtomList d Z (.transposeSubFromId k :: rest) (⟨k, xv⟩ :: σs') (⟨k, yv⟩ :: τs') =
      (hermIdMat (d k) - hermTranspose (Z k)).toMatrix xv yv * evalAtomList d Z rest σs' τs' :=
  evalAtomList_cons_eq d Z (.transposeSubFromId k) rest xv yv σs' τs'

private lemma evalUntracedList_cons_eq {N : Type*} [DecidableEq N] (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) (f : ExtFactor N)
    (u : List (ExtFactor N)) (xv yv : Fin (d f.mode))
    (σs' τs' : List (Σ k : N, Fin (d k))) :
    evalUntracedList d Z (f :: u) (⟨f.mode, xv⟩ :: σs') (⟨f.mode, yv⟩ :: τs') =
      (f.matrixEval d Z).toMatrix xv yv * evalUntracedList d Z u σs' τs' := by
  simp [evalUntracedList]

private lemma evalUntracedList_var_cons {N : Type*} [DecidableEq N] (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) (k : N) (u : List (ExtFactor N))
    (xv yv : Fin (d k)) (σs' τs' : List (Σ k : N, Fin (d k))) :
    evalUntracedList d Z (.var k :: u) (⟨k, xv⟩ :: σs') (⟨k, yv⟩ :: τs') =
      (Z k).toMatrix xv yv * evalUntracedList d Z u σs' τs' :=
  evalUntracedList_cons_eq d Z (.var k) u xv yv σs' τs'

private lemma evalUntracedList_id_cons {N : Type*} [DecidableEq N] (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) (k : N) (u : List (ExtFactor N))
    (xv yv : Fin (d k)) (σs' τs' : List (Σ k : N, Fin (d k))) :
    evalUntracedList d Z (.id k :: u) (⟨k, xv⟩ :: σs') (⟨k, yv⟩ :: τs') =
      (hermIdMat (d k)).toMatrix xv yv * evalUntracedList d Z u σs' τs' :=
  evalUntracedList_cons_eq d Z (.id k) u xv yv σs' τs'

private lemma evalUntracedList_transpose_cons {N : Type*} [DecidableEq N] (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) (k : N) (u : List (ExtFactor N))
    (xv yv : Fin (d k)) (σs' τs' : List (Σ k : N, Fin (d k))) :
    evalUntracedList d Z (.transpose k :: u) (⟨k, xv⟩ :: σs') (⟨k, yv⟩ :: τs') =
      (hermTranspose (Z k)).toMatrix xv yv * evalUntracedList d Z u σs' τs' :=
  evalUntracedList_cons_eq d Z (.transpose k) u xv yv σs' τs'

private lemma evalFactorList_eq_sum_expand {N : Type*} [DecidableEq N] (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) :
    ∀ (atoms : List (FactorAtom N)) (σs τs : List (Σ k : N, Fin (d k))),
      ((atoms.map (FactorAtom.scalarEval d Z)).prod : ℂ) *
          evalAtomList d Z (atomMatrixList atoms) σs τs =
        ((expandFactorAtoms atoms).map fun t ↦
          (t.1 : ℂ) * (extWordScalar d Z t.2 : ℂ) *
            evalUntracedList d Z (extUntraced t.2) σs τs).sum
  | [], [], [] => by
    simp [evalAtomList, extWordScalar_nil, evalUntracedList]
  | [], [], _ :: _ => by
    simp [evalAtomList, evalUntracedList]
  | [], _ :: _, [] => by
    simp [evalAtomList, evalUntracedList]
  | [], _ :: _, _ :: _ => by
    simp [evalAtomList, evalUntracedList]
  | a :: rest, σs, τs => by
    rw [expandFactorAtoms_cons, list_sum_flatMap]
    simp only [List.map_map]
    dsimp only [Function.comp_def]
    have ih := evalFactorList_eq_sum_expand d Z rest
    cases a with
    | traceSubOne k =>
      have ht : atomMatrixList (.traceSubOne k :: rest) = atomMatrixList rest :=
        atomMatrixList_cons_isScalar_true rfl rest
      rw [ht, List.map_cons, List.prod_cons, Complex.ofReal_mul, mul_assoc, ih σs τs]
      simp only [FactorAtom.scalarEval_traceSubOne, FactorAtom.expand_traceSubOne, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul, neg_mul, List.cons_append,
        List.nil_append, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg,
        Complex.ofReal_mul,
        extWordScalar_cons_true _ _ _ (ExtFactor.isTrace_traceVar k),
        extUntraced_cons_true _ (ExtFactor.isTrace_traceVar k)]
      have heq1 : (expandFactorAtoms rest).map (fun x ↦
          ((x.1 : ℂ) * (((Z k).toMatrix.trace.re : ℂ) * (extWordScalar d Z x.2 : ℂ))) *
            evalUntracedList d Z (extUntraced x.2) σs τs) =
          (expandFactorAtoms rest).map (fun x ↦ ((Z k).toMatrix.trace.re : ℂ) *
            ((x.1 : ℂ) * (extWordScalar d Z x.2 : ℂ) *
              evalUntracedList d Z (extUntraced x.2) σs τs)) :=
        List.map_congr_left fun x _ ↦ by ring
      have heq2 : (expandFactorAtoms rest).map (fun x ↦
          -((x.1 : ℂ) * (extWordScalar d Z x.2 : ℂ) *
            evalUntracedList d Z (extUntraced x.2) σs τs)) =
          (expandFactorAtoms rest).map (fun x ↦ (-1 : ℂ) *
            ((x.1 : ℂ) * (extWordScalar d Z x.2 : ℂ) *
              evalUntracedList d Z (extUntraced x.2) σs τs)) :=
        List.map_congr_left fun x _ ↦ by ring
      erw [heq1, heq2, List.sum_map_mul_left, List.sum_map_mul_left]; ring
    | traceTransposeSubOne k =>
      have ht : atomMatrixList (.traceTransposeSubOne k :: rest) = atomMatrixList rest :=
        atomMatrixList_cons_isScalar_true rfl rest
      rw [ht, List.map_cons, List.prod_cons, Complex.ofReal_mul, mul_assoc, ih σs τs]
      simp only [FactorAtom.scalarEval_traceTransposeSubOne, FactorAtom.expand_traceTransposeSubOne,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul, neg_mul,
        List.cons_append, List.nil_append, Complex.ofReal_sub, Complex.ofReal_one,
        Complex.ofReal_neg, Complex.ofReal_mul,
        extWordScalar_cons_true _ _ _ (ExtFactor.isTrace_traceTranspose k),
        extUntraced_cons_true _ (ExtFactor.isTrace_traceTranspose k)]
      have heq1 : (expandFactorAtoms rest).map (fun x ↦
          ((x.1 : ℂ) * (((Z k).toMatrix.trace.re : ℂ) * (extWordScalar d Z x.2 : ℂ))) *
            evalUntracedList d Z (extUntraced x.2) σs τs) =
          (expandFactorAtoms rest).map (fun x ↦ ((Z k).toMatrix.trace.re : ℂ) *
            ((x.1 : ℂ) * (extWordScalar d Z x.2 : ℂ) *
              evalUntracedList d Z (extUntraced x.2) σs τs)) :=
        List.map_congr_left fun x _ ↦ by ring
      have heq2 : (expandFactorAtoms rest).map (fun x ↦
          -((x.1 : ℂ) * (extWordScalar d Z x.2 : ℂ) *
            evalUntracedList d Z (extUntraced x.2) σs τs)) =
          (expandFactorAtoms rest).map (fun x ↦ (-1 : ℂ) *
            ((x.1 : ℂ) * (extWordScalar d Z x.2 : ℂ) *
              evalUntracedList d Z (extUntraced x.2) σs τs)) :=
        List.map_congr_left fun x _ ↦ by ring
      erw [heq1, heq2, List.sum_map_mul_left, List.sum_map_mul_left]; ring
    | pos k =>
      rw [atomMatrixList_cons_isScalar_false rfl rest, List.map_cons, List.prod_cons,
        FactorAtom.scalarEval_pos, one_mul]
      cases σs with
      | nil =>
        cases τs
        · simp [evalAtomList, extUntraced_cons_false _ (ExtFactor.isTrace_var k), evalUntracedList]
        · simp [evalAtomList, evalUntracedList]
      | cons x σs' =>
        rcases x with ⟨xk, xv⟩
        cases τs with
        | nil => simp [evalAtomList, evalUntracedList]
        | cons y τs' =>
          rcases y with ⟨yk, yv⟩
          simp only [FactorAtom.expand_pos, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, one_mul, List.cons_append, List.nil_append,
            extWordScalar_cons_false _ _ _ (ExtFactor.isTrace_var k),
            extUntraced_cons_false _ (ExtFactor.isTrace_var k)]
          rcases eq_or_ne k xk with rfl | h1
          · rcases eq_or_ne k yk with rfl | h2
            · rw [evalAtomList_pos_cons]
              simp only [evalUntracedList_var_cons]
              rw [mul_left_comm _ ((Z k).toMatrix xv yv), ih σs' τs', ← List.sum_map_mul_left]
              exact congrArg List.sum (List.map_congr_left fun t _ ↦ by ring)
            · simp [evalAtomList, evalUntracedList, h2]
          · simp [evalAtomList, evalUntracedList, h1]
    | subFromId k =>
      rw [atomMatrixList_cons_isScalar_false rfl rest, List.map_cons, List.prod_cons,
        FactorAtom.scalarEval_subFromId, one_mul]
      cases σs with
      | nil =>
        cases τs
        · simp [evalAtomList, extUntraced_cons_false _ (ExtFactor.isTrace_id k),
            extUntraced_cons_false _ (ExtFactor.isTrace_var k), evalUntracedList]
        · simp [evalAtomList, evalUntracedList]
      | cons x σs' =>
        rcases x with ⟨xk, xv⟩
        cases τs with
        | nil => simp [evalAtomList, evalUntracedList]
        | cons y τs' =>
          rcases y with ⟨yk, yv⟩
          simp only [FactorAtom.expand_subFromId, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, one_mul, neg_mul, List.cons_append, List.nil_append,
            extWordScalar_cons_false _ _ _ (ExtFactor.isTrace_id k),
            extWordScalar_cons_false _ _ _ (ExtFactor.isTrace_var k),
            extUntraced_cons_false _ (ExtFactor.isTrace_id k),
            extUntraced_cons_false _ (ExtFactor.isTrace_var k),
            Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_mul]
          rcases eq_or_ne k xk with rfl | h1
          · rcases eq_or_ne k yk with rfl | h2
            · rw [evalAtomList_subFromId_cons, map_sub, Matrix.sub_apply]
              simp only [evalUntracedList_id_cons, evalUntracedList_var_cons]
              rw [mul_left_comm _ (_ - _), ih σs' τs', sub_mul]
              have heq1 : (expandFactorAtoms rest).map (fun t ↦
                  ((t.1 : ℂ) * (extWordScalar d Z t.2 : ℂ)) *
                    ((hermIdMat (d k)).toMatrix xv yv *
                      evalUntracedList d Z (extUntraced t.2) σs' τs')) =
                  (expandFactorAtoms rest).map (fun t ↦
                    (hermIdMat (d k)).toMatrix xv yv *
                      ((t.1 : ℂ) * (extWordScalar d Z t.2 : ℂ) *
                        evalUntracedList d Z (extUntraced t.2) σs' τs')) :=
                List.map_congr_left fun t _ ↦ by ring
              have heq2 : (expandFactorAtoms rest).map (fun t ↦
                  -(((t.1 : ℂ) * (extWordScalar d Z t.2 : ℂ)) *
                    ((Z k).toMatrix xv yv * evalUntracedList d Z (extUntraced t.2) σs' τs'))) =
                  (expandFactorAtoms rest).map (fun t ↦
                    -(Z k).toMatrix xv yv *
                      ((t.1 : ℂ) * (extWordScalar d Z t.2 : ℂ) *
                        evalUntracedList d Z (extUntraced t.2) σs' τs')) :=
                List.map_congr_left fun t _ ↦ by ring
              rw [heq1, heq2, List.sum_map_mul_left, List.sum_map_mul_left]; ring
            · simp [evalAtomList, evalUntracedList, h2]
          · simp [evalAtomList, evalUntracedList, h1]
    | transposePos k =>
      rw [atomMatrixList_cons_isScalar_false rfl rest, List.map_cons, List.prod_cons,
        FactorAtom.scalarEval_transposePos, one_mul]
      cases σs with
      | nil =>
        cases τs
        · simp [evalAtomList, extUntraced_cons_false _ (ExtFactor.isTrace_transpose k),
            evalUntracedList]
        · simp [evalAtomList, evalUntracedList]
      | cons x σs' =>
        rcases x with ⟨xk, xv⟩
        cases τs with
        | nil => simp [evalAtomList, evalUntracedList]
        | cons y τs' =>
          rcases y with ⟨yk, yv⟩
          simp only [FactorAtom.expand_transposePos, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, one_mul, List.cons_append, List.nil_append,
            extWordScalar_cons_false _ _ _ (ExtFactor.isTrace_transpose k),
            extUntraced_cons_false _ (ExtFactor.isTrace_transpose k)]
          rcases eq_or_ne k xk with rfl | h1
          · rcases eq_or_ne k yk with rfl | h2
            · rw [evalAtomList_transposePos_cons]
              simp only [evalUntracedList_transpose_cons]
              rw [mul_left_comm _ ((hermTranspose (Z k)).toMatrix xv yv), ih σs' τs',
                ← List.sum_map_mul_left]
              exact congrArg List.sum (List.map_congr_left fun t _ ↦ by ring)
            · simp [evalAtomList, evalUntracedList, h2]
          · simp [evalAtomList, evalUntracedList, h1]
    | transposeSubFromId k =>
      rw [atomMatrixList_cons_isScalar_false rfl rest, List.map_cons, List.prod_cons,
        FactorAtom.scalarEval_transposeSubFromId, one_mul]
      cases σs with
      | nil =>
        cases τs
        · simp [evalAtomList, extUntraced_cons_false _ (ExtFactor.isTrace_id k),
            extUntraced_cons_false _ (ExtFactor.isTrace_transpose k), evalUntracedList]
        · simp [evalAtomList, evalUntracedList]
      | cons x σs' =>
        rcases x with ⟨xk, xv⟩
        cases τs with
        | nil => simp [evalAtomList, evalUntracedList]
        | cons y τs' =>
          rcases y with ⟨yk, yv⟩
          simp only [FactorAtom.expand_transposeSubFromId, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, add_zero, one_mul, neg_mul, List.cons_append,
            List.nil_append,
            extWordScalar_cons_false _ _ _ (ExtFactor.isTrace_id k),
            extWordScalar_cons_false _ _ _ (ExtFactor.isTrace_transpose k),
            extUntraced_cons_false _ (ExtFactor.isTrace_id k),
            extUntraced_cons_false _ (ExtFactor.isTrace_transpose k),
            Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_mul]
          rcases eq_or_ne k xk with rfl | h1
          · rcases eq_or_ne k yk with rfl | h2
            · rw [evalAtomList_transposeSubFromId_cons, map_sub, Matrix.sub_apply]
              simp only [evalUntracedList_id_cons, evalUntracedList_transpose_cons]
              rw [mul_left_comm _ (_ - _), ih σs' τs', sub_mul]
              have heq1 : (expandFactorAtoms rest).map (fun t ↦
                  ((t.1 : ℂ) * (extWordScalar d Z t.2 : ℂ)) *
                    ((hermIdMat (d k)).toMatrix xv yv *
                      evalUntracedList d Z (extUntraced t.2) σs' τs')) =
                  (expandFactorAtoms rest).map (fun t ↦
                    (hermIdMat (d k)).toMatrix xv yv *
                      ((t.1 : ℂ) * (extWordScalar d Z t.2 : ℂ) *
                        evalUntracedList d Z (extUntraced t.2) σs' τs')) :=
                List.map_congr_left fun t _ ↦ by ring
              have heq2 : (expandFactorAtoms rest).map (fun t ↦
                  -(((t.1 : ℂ) * (extWordScalar d Z t.2 : ℂ)) *
                    ((hermTranspose (Z k)).toMatrix xv yv *
                      evalUntracedList d Z (extUntraced t.2) σs' τs'))) =
                  (expandFactorAtoms rest).map (fun t ↦
                    -(hermTranspose (Z k)).toMatrix xv yv *
                      ((t.1 : ℂ) * (extWordScalar d Z t.2 : ℂ) *
                        evalUntracedList d Z (extUntraced t.2) σs' τs')) :=
                List.map_congr_left fun t _ ↦ by ring
              rw [heq1, heq2, List.sum_map_mul_left, List.sum_map_mul_left]; ring
            · simp [evalAtomList, evalUntracedList, h2]
          · simp [evalAtomList, evalUntracedList, h1]

/-- **Step 2 of Tensor RLT (`L1161–1164`)**: expanding `evalFactorAtoms d Z atoms` along
`expandFactorAtoms atoms` yields the exact weighted sum `evalExpandedRLT d Z atoms`. -/
theorem evalFactorAtoms_eq_evalExpandedRLT {N : Type*} (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) (atoms : List (FactorAtom N)) :
    evalFactorAtoms d Z atoms = evalExpandedRLT d Z atoms := by
  classical
  ext σ τ
  rw [evalFactorAtoms_def, Matrix.smul_apply, Complex.real_smul, Matrix.piKronecker_apply,
    ← evalAtomList_eq_prod d Z (atomMatrixList atoms) σ τ,
    evalFactorList_eq_sum_expand d Z atoms (idxToList (atomMatrixList atoms) σ)
      (idxToList (atomMatrixList atoms) τ),
    evalExpandedRLT_def, toMatrix_listSum, list_sum_matrix_apply,
    ← list_sum_map_attach (expandFactorAtoms atoms)]
  simp only [List.map_map]
  congr 1
  refine List.map_congr_left fun t _ ↦ ?_
  change (t.1.1 : ℂ) * (extWordScalar d Z t.1.2 : ℂ) *
      evalUntracedList d Z (extUntraced t.1.2) (idxToList (atomMatrixList atoms) σ)
        (idxToList (atomMatrixList atoms) τ) =
    (t.1.1 • hermCongr (expandTermIdxEquiv d atoms t.1.2
      (extUntraced_mode_eq_of_mem_expandFactorAtoms t.2)) (evalExtWord d Z t.1.2)).toMatrix σ τ
  rw [map_smul, Matrix.smul_apply, Complex.real_smul, toMatrix_hermCongr_apply, evalExtWord_def,
    Matrix.smul_apply, Complex.real_smul, Matrix.piKronecker_apply,
    evalUntracedList_of_eq d Z (atomMatrixList atoms) (extUntraced t.1.2)
      (extUntraced_mode_eq_of_mem_expandFactorAtoms t.2) σ τ, mul_assoc]
  rfl

/-- Base trace subset `S_A` in `Fin (w.map ExtFactor.toBase).length` (`thm.rewrite`). -/
@[expose] def baseTraceSet {N : Type*} (w : List (ExtFactor N)) :
    Finset (Fin (w.map ExtFactor.toBase).length) :=
  (extTraceSet w).map (finCongr (List.length_map ExtFactor.toBase).symm).toEmbedding

/-- Base transpose subset `S_B` in `Fin (w.map ExtFactor.toBase).length` (`thm.rewrite`). -/
@[expose] def baseTransposeSet {N : Type*} (w : List (ExtFactor N)) :
    Finset (Fin (w.map ExtFactor.toBase).length) :=
  (extTransposeSet w).map (finCongr (List.length_map ExtFactor.toBase).symm).toEmbedding

@[simp] lemma mem_baseTraceSet_iff {N : Type*} (w : List (ExtFactor N))
    (i : Fin (w.map ExtFactor.toBase).length) :
    i ∈ baseTraceSet w ↔
      (w[i.1]'(by simpa using i.isLt)).isTrace = true := by
  rw [baseTraceSet, Finset.mem_map_equiv, mem_extTraceSet_iff]
  rfl

@[simp] lemma mem_baseTransposeSet_iff {N : Type*} (w : List (ExtFactor N))
    (i : Fin (w.map ExtFactor.toBase).length) :
    i ∈ baseTransposeSet w ↔
      (w[i.1]'(by simpa using i.isLt)).isTranspose = true := by
  rw [baseTransposeSet, Finset.mem_map_equiv, mem_extTransposeSet_iff]
  rfl

/-- Canonical index equivalence transporting `(baseTraceSet w)ᶜ` to `TensorIdx (extWordDims d w)`.
-/
@[expose] def baseUntracedEquiv {N : Type*} (d : N → ℕ) (w : List (ExtFactor N)) :
    (∀ i : ↥((baseTraceSet w)ᶜ : Finset (Fin (w.map ExtFactor.toBase).length)),
      Fin (d ((w.map ExtFactor.toBase)[i.1]).mode)) ≃ TensorIdx (extWordDims d w) :=
  let eFin : Fin w.length ≃ Fin (w.map ExtFactor.toBase).length :=
    finCongr (List.length_map ExtFactor.toBase).symm
  let e0 : (∀ i : ↥((extTraceSet w)ᶜ : Finset (Fin w.length)), Fin (d (w[i.1]).mode)) ≃
      (∀ i : ↥((baseTraceSet w)ᶜ : Finset (Fin (w.map ExtFactor.toBase).length)),
        Fin (d ((w.map ExtFactor.toBase)[i.1]).mode)) :=
    { toFun σ i := Fin.cast (by simp [eFin]) (σ ⟨eFin.symm i.1, Finset.mem_compl.mpr (by
        intro hm; exact Finset.mem_compl.mp i.2 (Finset.mem_map_equiv.mpr hm))⟩)
      invFun τ i := Fin.cast (by simp [eFin]) (τ ⟨eFin i.1, Finset.mem_compl.mpr (by
        intro hm; rw [baseTraceSet, Finset.mem_map_equiv, eFin.symm_apply_apply] at hm
        exact Finset.mem_compl.mp i.2 hm)⟩)
      left_inv σ := funext fun i ↦ Fin.ext ((Fin.val_cast _ _).trans
        (congrArg (fun p : ↥((extTraceSet w)ᶜ : Finset (Fin w.length)) ↦ (σ p).1)
          (Subtype.ext (eFin.symm_apply_apply i.1))))
      right_inv τ := funext fun j ↦ Fin.ext ((Fin.val_cast _ _).trans
        (congrArg (fun p : ↥((baseTraceSet w)ᶜ : Finset (Fin (w.map ExtFactor.toBase).length)) ↦
          (τ p).1) (Subtype.ext (eFin.apply_symm_apply j.1)))) }
  e0.symm.trans (untracedTensorEquiv d w)

lemma baseExpandEquiv_symm_apply_val {N : Type*} (d : N → ℕ)
    (atoms : List (FactorAtom N)) (w : List (ExtFactor N))
    (hmem : (extUntraced w).map ExtFactor.mode = (atomMatrixList atoms).map FactorAtom.mode)
    (ρ : TensorIdx (atomDims d atoms))
    (i : ↥((baseTraceSet w)ᶜ : Finset (Fin (w.map ExtFactor.toBase).length)))
    (hlt : i.1.1 < (atomMatrixList atoms).length)
    (hprefix : ∀ (j : ℕ) (_hj : j < i.1.1),
      (w[j]'(by
        have := i.1.isLt
        simp only [List.length_map] at this
        omega)).isTrace = false) :
    (((baseUntracedEquiv d w).trans (expandTermIdxEquiv d atoms w hmem)).symm ρ i).1 =
      (ρ ⟨i.1.1, hlt⟩).1 := by
  let eFin : Fin w.length ≃ Fin (w.map ExtFactor.toBase).length :=
    finCongr (List.length_map ExtFactor.toBase).symm
  let i' : ↥((extTraceSet w)ᶜ : Finset (Fin w.length)) :=
    ⟨eFin.symm i.1, Finset.mem_compl.mpr fun hm ↦
      Finset.mem_compl.mp i.2 (Finset.mem_map_equiv.mpr hm)⟩
  have hlt_u : i'.1.1 < (extUntraced w).length :=
    lt_length_extUntraced_of_prefix w i' (fun j hj ↦ hprefix j hj)
  have hu : (((untracedTensorEquiv d w).symm
      ((expandTermIdxEquiv d atoms w hmem).symm ρ)) i').1 =
      (((expandTermIdxEquiv d atoms w hmem).symm ρ) ⟨i'.1.1, hlt_u⟩).1 :=
    untracedTensorEquiv_symm_apply_val d w _ i' hlt_u (fun j hj ↦ hprefix j hj)
  simp only [baseUntracedEquiv, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.coe_fn_mk,
    Fin.val_cast]
  refine hu.trans ?_
  simp only [expandTermIdxEquiv_symm_apply_val]
  exact congrArg (fun k : Fin (atomMatrixList atoms).length ↦ (ρ k).1) (Fin.ext rfl)

/-- Constructive `thm.rewrite` (`L1146–1149`) with output sets on `w.map ExtFactor.toBase`. -/
theorem evalExtWord_eq_basePartialTrace_partialTranspose {N : Type*} (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) (w : List (ExtFactor N)) :
    evalExtWord d Z w =
      hermCongr (baseUntracedEquiv d w)
        (hermPartialTraceSubset (baseTraceSet w)
          (hermPartialTransposeSubset (baseTransposeSet w)
            (evalBaseWord d Z (w.map ExtFactor.toBase)))) := by
  let s := w.map ExtFactor.toBase; let hs : w.length = s.length := (List.length_map _).symm
  let eFin : Fin w.length ≃ Fin s.length := finCongr hs
  rw [evalExtWord_eq_partialTrace_partialTranspose]; ext σ τ
  simp only [toMatrix_hermCongr_apply, baseUntracedEquiv, Equiv.symm_trans_apply,
    Equiv.symm_symm, Equiv.coe_fn_mk]
  erw [toMatrix_hermPartialTraceSubset_apply, toMatrix_hermPartialTraceSubset_apply]
  let ep : (∀ i : extTraceSet w, Fin (d (w[i.1]).mode)) ≃
      (∀ i : baseTraceSet w, Fin (d (s[i.1]).mode)) :=
    { toFun p j := Fin.cast (by simp [s, eFin])
        (p ⟨eFin.symm j.1, Finset.mem_map_equiv.mp j.2⟩)
      invFun q i := Fin.cast (by simp [s, eFin])
        (q ⟨eFin i.1, Finset.mem_map_equiv.mpr (by simp [eFin])⟩)
      left_inv p := funext fun i ↦ Fin.ext ((Fin.val_cast _ _).trans
        (congrArg (fun r : ↥(extTraceSet w) ↦ (p r).1)
          (Subtype.ext (eFin.symm_apply_apply i.1))))
      right_inv q := funext fun j ↦ Fin.ext ((Fin.val_cast _ _).trans
        (congrArg (fun r : ↥(baseTraceSet w) ↦ (q r).1)
          (Subtype.ext (eFin.apply_symm_apply j.1)))) }
  rw [← Equiv.sum_comp ep]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  erw [toMatrix_hermPartialTransposeSubset_apply, toMatrix_hermPartialTransposeSubset_apply,
    toMatrix_hermCongr_apply]
  apply congrArg₂ (evalBaseWord d Z s).toMatrix <;> ext k <;>
    · rw [tensorIdxCongr_symm_apply, Fin.val_cast]
      have hk' : k.cast (List.length_map ExtFactor.toBase) ∈ extTraceSet w ↔
          eFin.symm k ∈ extTraceSet w :=
        iff_of_eq (congrArg (· ∈ extTraceSet w)
          (Fin.ext rfl : k.cast (List.length_map ExtFactor.toBase) = eFin.symm k))
      have htr' : k.cast (List.length_map ExtFactor.toBase) ∈ extTransposeSet w ↔
          k ∈ baseTransposeSet w :=
        (iff_of_eq (congrArg (· ∈ extTransposeSet w)
          (Fin.ext rfl : k.cast (List.length_map ExtFactor.toBase) = eFin.symm k))).trans
          Finset.mem_map_equiv.symm
      by_cases hk : eFin.symm k ∈ extTraceSet w
      · have hkS : k ∈ baseTraceSet w := Finset.mem_map_equiv.mpr hk
        simp only [subsetSplitEquiv_symm_apply_mem _ _ (hk'.mpr hk),
          subsetSplitEquiv_symm_apply_mem _ _ hkS, ep, Equiv.coe_fn_mk]
        split_ifs <;>
          exact congrArg (fun r : ↥(extTraceSet w) ↦ (p r).1) (Subtype.ext (Fin.ext rfl))
      · have hkS : k ∉ baseTraceSet w := fun hm ↦ hk (Finset.mem_map_equiv.mp hm)
        by_cases hB : k ∈ baseTransposeSet w
        · simp only [htr'.mpr hB, hB, ↓reduceIte,
            subsetSplitEquiv_symm_apply_not_mem _ _ (mt hk'.mp hk),
            subsetSplitEquiv_symm_apply_not_mem _ _ hkS, Fin.val_cast]
          apply congrArg (fun r : ↥((extTraceSet w)ᶜ : Finset (Fin w.length)) ↦
            ((untracedTensorEquiv d w).symm _ r).1)
          exact Subtype.ext (Fin.ext rfl)
        · simp only [mt htr'.mp hB, hB, ↓reduceIte,
            subsetSplitEquiv_symm_apply_not_mem _ _ (mt hk'.mp hk),
            subsetSplitEquiv_symm_apply_not_mem _ _ hkS, Fin.val_cast]
          apply congrArg (fun r : ↥((extTraceSet w)ᶜ : Finset (Fin w.length)) ↦
            ((untracedTensorEquiv d w).symm _ r).1)
          exact Subtype.ext (Fin.ext rfl)

lemma hermCongr_trans {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (e₁ : α ≃ β) (e₂ : β ≃ γ) (X : Matrix.HermFrobenius α) :
    hermCongr (e₁.trans e₂) X = hermCongr e₂ (hermCongr e₁ X) := by
  ext a b; simp

/-- **Step 3–4 linearization (`L1165–1170`)**: linear combination
`∑ a_i tr_{S_{A_i}}(Tr_{S_{B_i}}(X_{s_i}))` in lifted matrix variables
`X : ∀ s : List (BaseFactor N), HermTensorSpace (baseWordDims d s)`. -/
@[expose] noncomputable def evalLinearizedRLT {N : Type*} (d : N → ℕ)
    (X : ∀ s : List (BaseFactor N), HermTensorSpace (baseWordDims d s))
    (atoms : List (FactorAtom N)) :
    HermTensorSpace (atomDims d atoms) :=
  ((expandFactorAtoms atoms).attach.map fun t ↦
    t.1.1 • hermCongr ((baseUntracedEquiv d t.1.2).trans
      (expandTermIdxEquiv d atoms t.1.2 (extUntraced_mode_eq_of_mem_expandFactorAtoms t.2)))
      (hermPartialTraceSubset (baseTraceSet t.1.2)
        (hermPartialTransposeSubset (baseTransposeSet t.1.2)
          (X (t.1.2.map ExtFactor.toBase))))).sum

lemma evalLinearizedRLT_def {N : Type*} (d : N → ℕ)
    (X : ∀ s : List (BaseFactor N), HermTensorSpace (baseWordDims d s))
    (atoms : List (FactorAtom N)) :
    evalLinearizedRLT d X atoms = ((expandFactorAtoms atoms).attach.map fun t ↦
      t.1.1 • hermCongr ((baseUntracedEquiv d t.1.2).trans
        (expandTermIdxEquiv d atoms t.1.2 (extUntraced_mode_eq_of_mem_expandFactorAtoms t.2)))
        (hermPartialTraceSubset (baseTraceSet t.1.2)
          (hermPartialTransposeSubset (baseTransposeSet t.1.2)
            (X (t.1.2.map ExtFactor.toBase))))).sum := by
  rfl

/-- **Step 3 monomial rewriting equivalence**: substituting `X s := evalBaseWord d Z s` in
`evalLinearizedRLT` recovers `evalExpandedRLT`. -/
theorem evalExpandedRLT_eq_evalLinearizedRLT {N : Type*} (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) (atoms : List (FactorAtom N)) :
    evalExpandedRLT d Z atoms = evalLinearizedRLT d (evalBaseWord d Z) atoms := by
  rw [evalExpandedRLT_def, evalLinearizedRLT_def]
  congr 1; refine List.map_congr_left fun t _ ↦ ?_
  rw [evalExtWord_eq_basePartialTrace_partialTranspose d Z t.1.2, hermCongr_trans]

/-- Exact algebraic equivalence of Steps 1–4: `evalLinearizedRLT d (evalBaseWord d Z) atoms`
equals `evalFactorAtoms d Z atoms`. -/
theorem evalLinearizedRLT_evalBaseWord_eq_evalFactorAtoms {N : Type*} (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) (atoms : List (FactorAtom N)) :
    evalLinearizedRLT d (evalBaseWord d Z) atoms = evalFactorAtoms d Z atoms :=
  (evalExpandedRLT_eq_evalLinearizedRLT d Z atoms).symm.trans
    (evalFactorAtoms_eq_evalExpandedRLT d Z atoms).symm

private lemma baseFactor_eval_posSemidef {N : Type*} (d : N → ℕ)
    {Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))}
    (hZ : ∀ k : N, (Z k).toMatrix.PosSemidef) (f : BaseFactor N) :
    (f.eval d Z).toMatrix.PosSemidef := by
  cases f with
  | var k => exact hZ k
  | id k =>
    change (hermIdMat (d k)).toMatrix.PosSemidef
    erw [toMatrix_hermIdMat]
    exact Matrix.PosSemidef.one

/-- Every lifted variable `evalBaseWord d Z s` is PSD whenever each `Z k` is PSD. -/
theorem evalBaseWord_posSemidef {N : Type*} (d : N → ℕ)
    {Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))}
    (hZ : ∀ k : N, (Z k).toMatrix.PosSemidef) (s : List (BaseFactor N)) :
    (evalBaseWord d Z s).toMatrix.PosSemidef := by
  rw [evalBaseWord_def]
  exact Matrix.PosSemidef.piKronecker fun i ↦ baseFactor_eval_posSemidef d hZ s[i]

/-- **Step 4 soundness (`L1166–1170`)**: whenever `Z` satisfies all atoms in `atoms`, the
linearized RLT expression at `X s := evalBaseWord d Z s` is PSD (and `0` if any atom is scalar). -/
theorem evalLinearizedRLT_sound {N : Type*} (d : N → ℕ)
    (Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))) (atoms : List (FactorAtom N))
    (hsat : ∀ a ∈ atoms, a.Satisfies d Z) :
    (evalLinearizedRLT d (evalBaseWord d Z) atoms).toMatrix.PosSemidef ∧
      ((∃ a ∈ atoms, a.isScalar = true) →
        evalLinearizedRLT d (evalBaseWord d Z) atoms = 0) := by
  rw [evalLinearizedRLT_evalBaseWord_eq_evalFactorAtoms]
  exact evalFactorAtoms_posSemidef_and_zero d Z atoms hsat

private lemma trace_baseFactor_eval_eq_one {N : Type*} (d : N → ℕ)
    {Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))} (hZ : ∀ k : N, Z k ∈ densitySet (Fin (d k)))
    (f : BaseFactor N) (hf : ∀ k, BaseFactor.id k ≠ f) :
    (f.eval d Z).toMatrix.trace = 1 := by
  cases f with
  | var k => exact (hZ k).2
  | id k => exact absurd rfl (hf k)

/-- Density-matrix specialization of Step 4 soundness: if `Z k ∈ densitySet (Fin (d k))` for
every `k`, then `X s := evalBaseWord d Z s` satisfies `X s ⪰ 0` (and `X s ∈ densitySet` when `s`
has no `I_k` symbol), while `evalLinearizedRLT d X atoms` is PSD and vanishes whenever `atoms`
contains a scalar atom. -/
theorem evalLinearizedRLT_sound_of_mem_densitySet {N : Type*} (d : N → ℕ)
    {Z : ∀ k : N, Matrix.HermFrobenius (Fin (d k))}
    (hZ : ∀ k : N, Z k ∈ densitySet (Fin (d k))) (atoms : List (FactorAtom N)) :
    (∀ s : List (BaseFactor N), (evalBaseWord d Z s).toMatrix.PosSemidef) ∧
      (∀ s : List (BaseFactor N), (∀ k, BaseFactor.id k ∉ s) →
        evalBaseWord d Z s ∈ densitySet (TensorIdx (baseWordDims d s))) ∧
      (evalLinearizedRLT d (evalBaseWord d Z) atoms).toMatrix.PosSemidef ∧
      ((∃ a ∈ atoms, a.isScalar = true) →
        evalLinearizedRLT d (evalBaseWord d Z) atoms = 0) := by
  have hpsd : ∀ s : List (BaseFactor N), (evalBaseWord d Z s).toMatrix.PosSemidef :=
    evalBaseWord_posSemidef d fun k ↦ (hZ k).1
  have hden : ∀ s : List (BaseFactor N), (∀ k, BaseFactor.id k ∉ s) →
      evalBaseWord d Z s ∈ densitySet (TensorIdx (baseWordDims d s)) := fun s hs ↦ by
    refine ⟨hpsd s, ?_⟩
    rw [evalBaseWord_def, Matrix.trace_piKronecker]
    exact Finset.prod_eq_one fun i _ ↦
      trace_baseFactor_eval_eq_one d hZ s[i] fun k heq ↦ hs k (heq ▸ List.getElem_mem i.isLt)
  have hsat := evalLinearizedRLT_sound d Z atoms fun a _ ↦
    FactorAtom.satisfies_of_mem_densitySet (hZ a.mode)
  exact ⟨hpsd, hden, hsat.1, hsat.2⟩

lemma attach_sum_one {α M : Type*} [AddCommMonoid M]
    {l : List α} {a : α} (hl : l = [a]) (f : {x // x ∈ l} → M) :
    (l.attach.map f).sum = f ⟨a, hl ▸ List.mem_singleton_self a⟩ := by
  subst hl; simp

lemma attach_sum_two {α M : Type*} [AddCommMonoid M]
    {l : List α} {a₁ a₂ : α} (hl : l = [a₁, a₂]) (f : {x // x ∈ l} → M) :
    (l.attach.map f).sum =
      f ⟨a₁, hl ▸ by simp⟩ + f ⟨a₂, hl ▸ by simp⟩ := by
  subst hl; simp [List.attach_cons]

lemma attach_sum_four {α M : Type*} [AddCommMonoid M]
    {l : List α} {a₁ a₂ a₃ a₄ : α} (hl : l = [a₁, a₂, a₃, a₄]) (f : {x // x ∈ l} → M) :
    (l.attach.map f).sum =
      f ⟨a₁, hl ▸ by simp⟩ + f ⟨a₂, hl ▸ by simp⟩ +
        f ⟨a₃, hl ▸ by simp⟩ + f ⟨a₄, hl ▸ by simp⟩ := by
  subst hl; simp [List.attach_cons, add_assoc]

lemma sum_eq_of_unique {α β : Type*} [Fintype α] [AddCommMonoid β] (h : Unique α) (f : α → β) :
    ∑ x : α, f x = f h.default := by
  have hu : (Finset.univ : Finset α) = {h.default} := by
    ext x; simp [h.eq_default x]
  rw [hu, Finset.sum_singleton]

end TensorRLTSteps

/-! ### 2. Worked Example (`L1174–1186`) -/

section RLTExample

/-- Output index equivalence identifying `TensorIdx (atomDims d rltExampleAtoms)` with
`TensorIdx ![d 0, d 1]`. -/
@[expose] def rltExampleOutEquiv (d : Fin 3 → ℕ) :
    TensorIdx (atomDims d rltExampleAtoms) ≃ TensorIdx ![d 0, d 1] :=
  tensorIdxCongr (by rw [rltExampleAtoms_def]; rfl) fun ⟨i, hi⟩ ↦ by
    rcases i with _ | _ | i
    · rw [atomDims_apply]; simp [rltExampleAtoms_def]; rfl
    · rw [atomDims_apply]; simp [rltExampleAtoms_def]; rfl
    · rw [rltExampleAtoms_def] at hi; change i + 2 < 2 at hi; omega

/-- Exact expansion of `rltExampleAtoms = (Z_1, I_2 - Z_2, tr(Z_3^⊤) - 1)` (`L1177`). -/
theorem expandFactorAtoms_rltExampleAtoms :
    expandFactorAtoms rltExampleAtoms =
      [(1, [.var 0, .id 1, .traceTranspose 2]), (-1, [.var 0, .id 1]),
       (-1, [.var 0, .var 1, .traceTranspose 2]), (1, [.var 0, .var 1])] := by
  rw [rltExampleAtoms_def]
  simp [expandFactorAtoms_cons]

/-- Index equivalence identifying `{2}ᶜ ⊆ Fin 3` with `TensorIdx ![d 0, d 1]`. -/
@[expose] def rltExDrop2Equiv (d : Fin 3 → ℕ) (s : List (BaseFactor (Fin 3))) (hs : s.length = 3)
    (hm0 : (s[0]'(by omega)).mode = 0) (hm1 : (s[1]'(by omega)).mode = 1) :
    (∀ i : ↥((({2} : Finset (Fin 3)) : Finset (Fin 3))ᶜ),
      Fin (baseWordDims d s (i.1.cast hs.symm))) ≃ TensorIdx ![d 0, d 1] where
  toFun σ j := match j with
    | ⟨0, _⟩ => Fin.cast (congrArg d hm0) (σ ⟨0, by decide⟩)
    | ⟨1, _⟩ => Fin.cast (congrArg d hm1) (σ ⟨1, by decide⟩)
  invFun τ i := match i with
    | ⟨⟨0, _⟩, _⟩ => Fin.cast (congrArg d hm0.symm) (τ 0)
    | ⟨⟨1, _⟩, _⟩ => Fin.cast (congrArg d hm1.symm) (τ 1)
    | ⟨⟨2, _⟩, hi⟩ => False.elim (Finset.mem_compl.mp hi (Finset.mem_singleton_self 2))
  left_inv σ := funext fun ⟨k, hk⟩ ↦ by
    fin_cases k
    · exact Fin.ext rfl
    · exact Fin.ext rfl
    · exact False.elim (Finset.mem_compl.mp hk (Finset.mem_singleton_self 2))
  right_inv τ := funext fun j ↦ by fin_cases j <;> exact Fin.ext rfl

/-- Index equivalence identifying a length-2 base word with `TensorIdx ![d 0, d 1]`. -/
@[expose] def rltExTwoEquiv (d : Fin 3 → ℕ) (s : List (BaseFactor (Fin 3))) (hs : s.length = 2)
    (hm0 : (s[0]'(by omega)).mode = 0) (hm1 : (s[1]'(by omega)).mode = 1) :
    TensorIdx (baseWordDims d s) ≃ TensorIdx ![d 0, d 1] :=
  tensorIdxCongr hs fun j ↦ by
    rcases j with ⟨_ | _ | j', hj'⟩
    · exact congrArg d hm0
    · exact congrArg d hm1
    · omega

/-- First linearized term `tr_{2}(Tr_{2}(X_{Z_0, I_1, Z_2}))` of Example `L1174` (`L1181`). -/
@[expose] noncomputable def rltExampleTerm1 (d : Fin 3 → ℕ)
    (X : HermTensorSpace (baseWordDims d [.var 0, .id 1, .var 2])) :
    HermTensorSpace ![d 0, d 1] :=
  hermCongr (rltExDrop2Equiv d [.var 0, .id 1, .var 2] rfl rfl rfl)
    (hermPartialTraceSubset ({2} : Finset (Fin 3))
      (hermPartialTransposeSubset ({2} : Finset (Fin 3)) X))

/-- Second linearized term `tr_{2}(Tr_{2}(X_{Z_0, Z_1, Z_2}))` of Example `L1174` (`L1182`). -/
@[expose] noncomputable def rltExampleTerm2 (d : Fin 3 → ℕ)
    (X : HermTensorSpace (baseWordDims d [.var 0, .var 1, .var 2])) :
    HermTensorSpace ![d 0, d 1] :=
  hermCongr (rltExDrop2Equiv d [.var 0, .var 1, .var 2] rfl rfl rfl)
    (hermPartialTraceSubset ({2} : Finset (Fin 3))
      (hermPartialTransposeSubset ({2} : Finset (Fin 3)) X))

/-- Third linearized term `X_{Z_0, I_1}` of Example `L1174` (`L1183`). -/
@[expose] noncomputable def rltExampleTerm3 (d : Fin 3 → ℕ)
    (X : HermTensorSpace (baseWordDims d [.var 0, .id 1])) : HermTensorSpace ![d 0, d 1] :=
  hermCongr (rltExTwoEquiv d [.var 0, .id 1] rfl rfl rfl) X

/-- Fourth linearized term `X_{Z_0, Z_1}` of Example `L1174` (`L1183`). -/
@[expose] noncomputable def rltExampleTerm4 (d : Fin 3 → ℕ)
    (X : HermTensorSpace (baseWordDims d [.var 0, .var 1])) : HermTensorSpace ![d 0, d 1] :=
  hermCongr (rltExTwoEquiv d [.var 0, .var 1] rfl rfl rfl) X

private lemma rltExample_trace_term_match (d : Fin 3 → ℕ) (f₁ : ExtFactor (Fin 3))
    (hf_tr : f₁.isTrace = false) (hf_tp : f₁.isTranspose = false) (hf_md : f₁.mode = 1)
    (hmem : (extUntraced [.var 0, f₁, .traceTranspose 2]).map ExtFactor.mode =
      (atomMatrixList rltExampleAtoms).map FactorAtom.mode)
    (X : HermTensorSpace (baseWordDims d [.var 0, f₁.toBase, .var 2])) :
    hermCongr (rltExampleOutEquiv d)
      (hermCongr ((baseUntracedEquiv d [.var 0, f₁, .traceTranspose 2]).trans
          (expandTermIdxEquiv d rltExampleAtoms [.var 0, f₁, .traceTranspose 2] hmem))
        (hermPartialTraceSubset (baseTraceSet [.var 0, f₁, .traceTranspose 2])
          (hermPartialTransposeSubset (baseTransposeSet [.var 0, f₁, .traceTranspose 2]) X))) =
    hermCongr (rltExDrop2Equiv d [.var 0, f₁.toBase, .var 2] rfl rfl
        (by simp [ExtFactor.mode_toBase, hf_md]))
      (hermPartialTraceSubset ({2} : Finset (Fin 3))
        (hermPartialTransposeSubset ({2} : Finset (Fin 3)) X)) := by
  have hlen : (atomMatrixList rltExampleAtoms).length = 2 := by
    rw [rltExampleAtoms_def]; rfl
  have hS : baseTraceSet [.var 0, f₁, .traceTranspose 2] = ({2} : Finset (Fin 3)) := by
    ext ⟨k, hk⟩
    rw [mem_baseTraceSet_iff, Finset.mem_singleton]
    rcases k with _ | _ | _ | k
    · simp [Fin.ext_iff]
    · simp [hf_tr, Fin.ext_iff]
    · simp [Fin.ext_iff]
    · simp at hk; omega
  have hT : baseTransposeSet [.var 0, f₁, .traceTranspose 2] = ({2} : Finset (Fin 3)) := by
    ext ⟨k, hk⟩
    rw [mem_baseTransposeSet_iff, Finset.mem_singleton]
    rcases k with _ | _ | _ | k
    · simp [Fin.ext_iff]
    · simp [hf_tp, Fin.ext_iff]
    · simp [Fin.ext_iff]
    · simp at hk; omega
  erw [← hermCongr_trans]
  ext σ τ
  erw [toMatrix_hermCongr_apply, toMatrix_hermCongr_apply]
  erw [toMatrix_hermPartialTraceSubset_apply, toMatrix_hermPartialTraceSubset_apply]
  let ep : (∀ k : baseTraceSet [.var 0, f₁, .traceTranspose 2],
      Fin (baseWordDims d [.var 0, f₁.toBase, .var 2] k.1)) ≃
      (∀ k : ({2} : Finset (Fin 3)), Fin (baseWordDims d [.var 0, f₁.toBase, .var 2] k.1)) :=
    { toFun p k := p ⟨k.1, by rw [hS]; exact k.2⟩
      invFun q k := q ⟨k.1, by rw [← hS]; exact k.2⟩
      left_inv _ := rfl, right_inv _ := rfl }
  rw [← Equiv.sum_comp ep.symm]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  erw [toMatrix_hermPartialTransposeSubset_apply, toMatrix_hermPartialTransposeSubset_apply]
  let i0 : Fin 3 := ⟨0, by decide⟩
  let i1 : Fin 3 := ⟨1, by decide⟩
  let i2 : Fin 3 := ⟨2, by decide⟩
  have hnot0 : i0 ∉ ({2} : Finset (Fin 3)) := by decide
  have hnot1 : i1 ∉ ({2} : Finset (Fin 3)) := by decide
  have h2mem : i2 ∈ ({2} : Finset (Fin 3)) := by decide
  have h0_bt : i0 ∉ baseTraceSet [.var 0, f₁, .traceTranspose 2] := by rw [hS]; exact hnot0
  have h1_bt : i1 ∉ baseTraceSet [.var 0, f₁, .traceTranspose 2] := by rw [hS]; exact hnot1
  have h2_bt : i2 ∈ baseTraceSet [.var 0, f₁, .traceTranspose 2] := by rw [hS]; exact h2mem
  have h0_bp : i0 ∉ baseTransposeSet [.var 0, f₁, .traceTranspose 2] := by rw [hT]; exact hnot0
  have h1_bp : i1 ∉ baseTransposeSet [.var 0, f₁, .traceTranspose 2] := by rw [hT]; exact hnot1
  have h2_bp : i2 ∈ baseTransposeSet [.var 0, f₁, .traceTranspose 2] := by rw [hT]; exact h2mem
  have hv0 (ρ : TensorIdx ![d 0, d 1]) :
      (((baseUntracedEquiv d [.var 0, f₁, .traceTranspose 2]).trans
        (expandTermIdxEquiv d rltExampleAtoms [.var 0, f₁, .traceTranspose 2] hmem)).symm
        ((rltExampleOutEquiv d).symm ρ) ⟨i0, Finset.mem_compl.mpr h0_bt⟩).1 = (ρ 0).1 := by
    rw [baseExpandEquiv_symm_apply_val d rltExampleAtoms [.var 0, f₁, .traceTranspose 2] hmem _ _
      (by simp [i0, hlen]) (fun j hj ↦ by simp [i0] at hj)]
    simp only [rltExampleOutEquiv, tensorIdxCongr_symm_apply, Fin.val_cast]
    rfl
  have hv1 (ρ : TensorIdx ![d 0, d 1]) :
      (((baseUntracedEquiv d [.var 0, f₁, .traceTranspose 2]).trans
        (expandTermIdxEquiv d rltExampleAtoms [.var 0, f₁, .traceTranspose 2] hmem)).symm
        ((rltExampleOutEquiv d).symm ρ) ⟨i1, Finset.mem_compl.mpr h1_bt⟩).1 = (ρ 1).1 := by
    rw [baseExpandEquiv_symm_apply_val d rltExampleAtoms [.var 0, f₁, .traceTranspose 2] hmem _ _
      (by simp [i1, hlen]) (fun j hj ↦ by
        obtain rfl : j = 0 := by simp [i1] at hj; omega
        rfl)]
    simp only [rltExampleOutEquiv, tensorIdxCongr_symm_apply, Fin.val_cast]
    rfl
  have hrow (ρ₁ ρ₂ : TensorIdx ![d 0, d 1]) (k : Fin 3) :
      (if k ∈ baseTransposeSet [.var 0, f₁, .traceTranspose 2] then
        (subsetSplitEquiv (fun j : Fin 3 ↦ Fin (baseWordDims d [.var 0, f₁.toBase, .var 2] j))
          (baseTraceSet [.var 0, f₁, .traceTranspose 2])).symm
          (ep.symm p, (((baseUntracedEquiv d [.var 0, f₁, .traceTranspose 2]).trans
            (expandTermIdxEquiv d rltExampleAtoms [.var 0, f₁, .traceTranspose 2] hmem)).trans
              (rltExampleOutEquiv d)).symm ρ₂) k
      else
        (subsetSplitEquiv (fun j : Fin 3 ↦ Fin (baseWordDims d [.var 0, f₁.toBase, .var 2] j))
          (baseTraceSet [.var 0, f₁, .traceTranspose 2])).symm
          (ep.symm p, (((baseUntracedEquiv d [.var 0, f₁, .traceTranspose 2]).trans
            (expandTermIdxEquiv d rltExampleAtoms [.var 0, f₁, .traceTranspose 2] hmem)).trans
              (rltExampleOutEquiv d)).symm ρ₁) k) =
      if k ∈ ({2} : Finset (Fin 3)) then
        (subsetSplitEquiv (fun j : Fin 3 ↦ Fin (baseWordDims d [.var 0, f₁.toBase, .var 2] j))
          ({2} : Finset (Fin 3))).symm
          (p, (rltExDrop2Equiv d [.var 0, f₁.toBase, .var 2] rfl rfl
            (by simp [ExtFactor.mode_toBase, hf_md])).symm ρ₂) k
      else
        (subsetSplitEquiv (fun j : Fin 3 ↦ Fin (baseWordDims d [.var 0, f₁.toBase, .var 2] j))
          ({2} : Finset (Fin 3))).symm
          (p, (rltExDrop2Equiv d [.var 0, f₁.toBase, .var 2] rfl rfl
            (by simp [ExtFactor.mode_toBase, hf_md])).symm ρ₁) k := by
    rcases k with ⟨_ | _ | _ | k, hk⟩
    · erw [ite_eq_right h0_bp, ite_eq_right hnot0,
        subsetSplitEquiv_symm_apply_not_mem _ _ h0_bt,
        subsetSplitEquiv_symm_apply_not_mem _ _ hnot0]
      apply Fin.ext
      simp only [rltExDrop2Equiv, Equiv.coe_fn_symm_mk]
      exact hv0 ρ₁
    · erw [ite_eq_right h1_bp, ite_eq_right hnot1,
        subsetSplitEquiv_symm_apply_not_mem _ _ h1_bt,
        subsetSplitEquiv_symm_apply_not_mem _ _ hnot1]
      apply Fin.ext
      simp only [rltExDrop2Equiv, Equiv.coe_fn_symm_mk]
      exact hv1 ρ₁
    · erw [ite_eq_left h2_bp, ite_eq_left h2mem,
        subsetSplitEquiv_symm_apply_mem _ _ h2_bt,
        subsetSplitEquiv_symm_apply_mem _ _ h2mem]
      rfl
    · omega
  exact congrArg₂ X.toMatrix (funext (hrow σ τ)) (funext (hrow τ σ))

private lemma rltExample_two_term_match (d : Fin 3 → ℕ) (f₁ : ExtFactor (Fin 3))
    (hf_tr : f₁.isTrace = false) (hf_tp : f₁.isTranspose = false) (hf_md : f₁.mode = 1)
    (hmem : (extUntraced [.var 0, f₁]).map ExtFactor.mode =
      (atomMatrixList rltExampleAtoms).map FactorAtom.mode)
    (X : HermTensorSpace (baseWordDims d [.var 0, f₁.toBase])) :
    hermCongr (rltExampleOutEquiv d)
      (hermCongr ((baseUntracedEquiv d [.var 0, f₁]).trans
          (expandTermIdxEquiv d rltExampleAtoms [.var 0, f₁] hmem))
        (hermPartialTraceSubset (baseTraceSet [.var 0, f₁])
          (hermPartialTransposeSubset (baseTransposeSet [.var 0, f₁]) X))) =
    hermCongr (rltExTwoEquiv d [.var 0, f₁.toBase] rfl rfl
        (by simp [ExtFactor.mode_toBase, hf_md])) X := by
  have hlen : (atomMatrixList rltExampleAtoms).length = 2 := by
    rw [rltExampleAtoms_def]; rfl
  have hS : baseTraceSet [.var 0, f₁] = ∅ := by
    ext ⟨k, hk⟩
    rw [mem_baseTraceSet_iff]
    rcases k with _ | _ | k
    · simp
    · simp [hf_tr]
    · simp at hk
  have hT : baseTransposeSet [.var 0, f₁] = ∅ := by
    ext ⟨k, hk⟩
    rw [mem_baseTransposeSet_iff]
    rcases k with _ | _ | k
    · simp
    · simp [hf_tp]
    · simp at hk
  let huniq : Unique (∀ k : baseTraceSet [.var 0, f₁],
      Fin (baseWordDims d [.var 0, f₁.toBase] k.1)) :=
    ⟨⟨fun k ↦ False.elim (by rw [hS] at k; exact Finset.notMem_empty k.1 k.2)⟩,
      fun p ↦ funext fun k ↦ False.elim (by rw [hS] at k; exact Finset.notMem_empty k.1 k.2)⟩
  let i0 : Fin 2 := ⟨0, by decide⟩
  let i1 : Fin 2 := ⟨1, by decide⟩
  have h0_bt : i0 ∉ baseTraceSet [.var 0, f₁] := by rw [hS]; exact Finset.notMem_empty _
  have h1_bt : i1 ∉ baseTraceSet [.var 0, f₁] := by rw [hS]; exact Finset.notMem_empty _
  have h0_bp : i0 ∉ baseTransposeSet [.var 0, f₁] := by rw [hT]; exact Finset.notMem_empty _
  have h1_bp : i1 ∉ baseTransposeSet [.var 0, f₁] := by rw [hT]; exact Finset.notMem_empty _
  have hv0 (ρ : TensorIdx ![d 0, d 1]) :
      (((baseUntracedEquiv d [.var 0, f₁]).trans
        (expandTermIdxEquiv d rltExampleAtoms [.var 0, f₁] hmem)).symm
        ((rltExampleOutEquiv d).symm ρ) ⟨i0, Finset.mem_compl.mpr h0_bt⟩).1 = (ρ 0).1 := by
    rw [baseExpandEquiv_symm_apply_val d rltExampleAtoms [.var 0, f₁] hmem _ _
      (by simp [i0, hlen]) (fun j hj ↦ by simp [i0] at hj)]
    simp only [rltExampleOutEquiv, tensorIdxCongr_symm_apply, Fin.val_cast]
    rfl
  have hv1 (ρ : TensorIdx ![d 0, d 1]) :
      (((baseUntracedEquiv d [.var 0, f₁]).trans
        (expandTermIdxEquiv d rltExampleAtoms [.var 0, f₁] hmem)).symm
        ((rltExampleOutEquiv d).symm ρ) ⟨i1, Finset.mem_compl.mpr h1_bt⟩).1 = (ρ 1).1 := by
    rw [baseExpandEquiv_symm_apply_val d rltExampleAtoms [.var 0, f₁] hmem _ _
      (by simp [i1, hlen]) (fun j hj ↦ by
        obtain rfl : j = 0 := by simp [i1] at hj; omega
        rfl)]
    simp only [rltExampleOutEquiv, tensorIdxCongr_symm_apply, Fin.val_cast]
    rfl
  erw [← hermCongr_trans]
  ext σ τ
  erw [toMatrix_hermCongr_apply, toMatrix_hermCongr_apply]
  erw [toMatrix_hermPartialTraceSubset_apply]
  rw [sum_eq_of_unique huniq]
  erw [toMatrix_hermPartialTransposeSubset_apply]
  have hrow (ρ₁ ρ₂ : TensorIdx ![d 0, d 1]) (k : Fin 2) :
      (if k ∈ baseTransposeSet [.var 0, f₁] then
        (subsetSplitEquiv (fun j : Fin 2 ↦ Fin (baseWordDims d [.var 0, f₁.toBase] j))
          (baseTraceSet [.var 0, f₁])).symm
          (huniq.default, (((baseUntracedEquiv d [.var 0, f₁]).trans
            (expandTermIdxEquiv d rltExampleAtoms [.var 0, f₁] hmem)).trans
              (rltExampleOutEquiv d)).symm ρ₂) k
      else
        (subsetSplitEquiv (fun j : Fin 2 ↦ Fin (baseWordDims d [.var 0, f₁.toBase] j))
          (baseTraceSet [.var 0, f₁])).symm
          (huniq.default, (((baseUntracedEquiv d [.var 0, f₁]).trans
            (expandTermIdxEquiv d rltExampleAtoms [.var 0, f₁] hmem)).trans
              (rltExampleOutEquiv d)).symm ρ₁) k) =
      (rltExTwoEquiv d [.var 0, f₁.toBase] rfl rfl
        (by simp [ExtFactor.mode_toBase, hf_md])).symm ρ₁ k := by
    rcases k with ⟨_ | _ | k, hk⟩
    · erw [ite_eq_right h0_bp, subsetSplitEquiv_symm_apply_not_mem _ _ h0_bt]
      simp only [rltExTwoEquiv, tensorIdxCongr_symm_apply]
      exact Fin.ext ((hv0 ρ₁).trans (Fin.val_cast _ _).symm)
    · erw [ite_eq_right h1_bp, subsetSplitEquiv_symm_apply_not_mem _ _ h1_bt]
      simp only [rltExTwoEquiv, tensorIdxCongr_symm_apply]
      exact Fin.ext ((hv1 ρ₁).trans (Fin.val_cast _ _).symm)
    · omega
  exact congrArg₂ X.toMatrix (funext (hrow σ τ)) (funext (hrow τ σ))

/-- Exact 4-term linear form of Example `L1174` (`L1181–1183`): `evalLinearizedRLT` on
`rltExampleAtoms` equals
`tr_{2}(Tr_{2}(X_{Z_0, I_1, Z_2})) - tr_{2}(Tr_{2}(X_{Z_0, Z_1, Z_2}))`
`- X_{Z_0, I_1} + X_{Z_0, Z_1}`. -/
theorem evalLinearizedRLT_rltExampleAtoms_eq (d : Fin 3 → ℕ)
    (X : ∀ s : List (BaseFactor (Fin 3)), HermTensorSpace (baseWordDims d s)) :
    hermCongr (rltExampleOutEquiv d) (evalLinearizedRLT d X rltExampleAtoms) =
      rltExampleTerm1 d (X [.var 0, .id 1, .var 2]) -
        rltExampleTerm2 d (X [.var 0, .var 1, .var 2]) -
        rltExampleTerm3 d (X [.var 0, .id 1]) +
        rltExampleTerm4 d (X [.var 0, .var 1]) := by
  rw [evalLinearizedRLT_def, attach_sum_four expandFactorAtoms_rltExampleAtoms]
  dsimp only
  simp only [one_smul, neg_smul, map_add, map_neg]
  have ht1 := rltExample_trace_term_match d (.id 1) rfl rfl rfl
    (extUntraced_mode_eq_of_mem_expandFactorAtoms (c := 1)
      (by rw [expandFactorAtoms_rltExampleAtoms]; simp))
    (X [.var 0, .id 1, .var 2])
  have ht2 := rltExample_trace_term_match d (.var 1) rfl rfl rfl
    (extUntraced_mode_eq_of_mem_expandFactorAtoms (c := -1)
      (by rw [expandFactorAtoms_rltExampleAtoms]; simp))
    (X [.var 0, .var 1, .var 2])
  have ht3 := rltExample_two_term_match d (.id 1) rfl rfl rfl
    (extUntraced_mode_eq_of_mem_expandFactorAtoms (c := -1)
      (by rw [expandFactorAtoms_rltExampleAtoms]; simp))
    (X [.var 0, .id 1])
  have ht4 := rltExample_two_term_match d (.var 1) rfl rfl rfl
    (extUntraced_mode_eq_of_mem_expandFactorAtoms (c := 1)
      (by rw [expandFactorAtoms_rltExampleAtoms]; simp))
    (X [.var 0, .var 1])
  erw [ht1, ht3, ht2, ht4]
  change ((rltExampleTerm1 d (X [.var 0, .id 1, .var 2]) +
      -rltExampleTerm3 d (X [.var 0, .id 1])) +
      -rltExampleTerm2 d (X [.var 0, .var 1, .var 2])) +
      rltExampleTerm4 d (X [.var 0, .var 1]) = _
  abel

/-- Validity of Example `L1174` (`L1180–1185`): whenever `Z 0, Z 1, Z 2` satisfy
`Z 0 ⪰ 0`, `I_1 - Z 1 ⪰ 0`, `tr(Z 2^⊤) = 1` (in particular whenever `Z k ∈ densitySet`), the
4-term linearized RLT constraint vanishes on `X s := evalBaseWord d Z s`. -/
theorem rltExample_valid_equality (d : Fin 3 → ℕ)
    (Z : ∀ k : Fin 3, Matrix.HermFrobenius (Fin (d k)))
    (hsat : ∀ a ∈ rltExampleAtoms, a.Satisfies d Z) :
    rltExampleTerm1 d (evalBaseWord d Z [.var 0, .id 1, .var 2]) -
        rltExampleTerm2 d (evalBaseWord d Z [.var 0, .var 1, .var 2]) -
        rltExampleTerm3 d (evalBaseWord d Z [.var 0, .id 1]) +
        rltExampleTerm4 d (evalBaseWord d Z [.var 0, .var 1]) = 0 := by
  rw [← evalLinearizedRLT_rltExampleAtoms_eq]
  have hz := (evalLinearizedRLT_sound d Z rltExampleAtoms hsat).2
    ⟨.traceTransposeSubOne 2, by rw [rltExampleAtoms_def]; simp, rfl⟩
  rw [hz, map_zero]

private noncomputable def threeQubitMixed : ∀ k : Fin 3, Matrix.HermFrobenius (Fin (![2, 2, 2] k))
  | ⟨0, _⟩ => (1 / 2 : ℝ) • hermIdMat 2
  | ⟨1, _⟩ => (1 / 2 : ℝ) • hermIdMat 2
  | ⟨2, _⟩ => (1 / 2 : ℝ) • hermIdMat 2

/-- Joint non-vacuity witness for Example `L1174` (`d = ![2, 2, 2]` and maximally mixed qubit
density matrices `Z k = (1/2) I_2`). -/
theorem rltExample_nonvacuity :
    ∃ (Z : ∀ k : Fin 3, Matrix.HermFrobenius (Fin (![2, 2, 2] k))),
      (∀ k, Z k ∈ densitySet (Fin (![2, 2, 2] k))) ∧
      (∀ a ∈ rltExampleAtoms, a.Satisfies ![2, 2, 2] Z) ∧
      (∀ s, (evalBaseWord ![2, 2, 2] Z s).toMatrix.PosSemidef) ∧
      (rltExampleTerm1 ![2, 2, 2] (evalBaseWord ![2, 2, 2] Z [.var 0, .id 1, .var 2]) -
        rltExampleTerm2 ![2, 2, 2] (evalBaseWord ![2, 2, 2] Z [.var 0, .var 1, .var 2]) -
        rltExampleTerm3 ![2, 2, 2] (evalBaseWord ![2, 2, 2] Z [.var 0, .id 1]) +
        rltExampleTerm4 ![2, 2, 2] (evalBaseWord ![2, 2, 2] Z [.var 0, .var 1]) = 0) := by
  have hm : ((1 / 2 : ℝ) • hermIdMat 2) ∈ densitySet (Fin 2) := by
    refine ⟨?_, ?_⟩
    · rw [map_smul, toMatrix_hermIdMat]
      exact (Matrix.PosSemidef.one : (1 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef).smul (by norm_num)
    · rw [map_smul, toMatrix_hermIdMat, Matrix.trace_smul, Matrix.trace_one, Complex.real_smul]
      norm_num
  have hden : ∀ k : Fin 3, threeQubitMixed k ∈ densitySet (Fin (![2, 2, 2] k)) := fun ⟨k, hk⟩ ↦ by
    rcases k with _ | _ | _ | k
    · exact hm
    · exact hm
    · exact hm
    · omega
  have hsat : ∀ a ∈ rltExampleAtoms, a.Satisfies ![2, 2, 2] threeQubitMixed := fun a _ ↦
    FactorAtom.satisfies_of_mem_densitySet (hden a.mode)
  exact ⟨threeQubitMixed, hden, hsat, evalBaseWord_posSemidef ![2, 2, 2] fun k ↦ (hden k).1,
    rltExample_valid_equality ![2, 2, 2] threeQubitMixed hsat⟩

end RLTExample

attribute [nolint defsWithUnderscore]
  FactorAtom.expand expandFactorAtoms expandTermIdxEquiv evalExpandedRLT baseTraceSet
  baseTransposeSet baseUntracedEquiv evalLinearizedRLT rltExampleOutEquiv rltExDrop2Equiv
  rltExTwoEquiv rltExampleTerm1 rltExampleTerm2 rltExampleTerm3 rltExampleTerm4

end Papers.arxiv_2511_05258
