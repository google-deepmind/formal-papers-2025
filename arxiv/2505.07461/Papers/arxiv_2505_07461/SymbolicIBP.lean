/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Ayberk Çakmak, Özgür Sarıoğlu,
   "Chern-Simons potentials of higher-dimensional Pontryagin densities", arXiv:2505.07461 (v3),
   https://arxiv.org/abs/2505.07461. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_07461.BlockPermutations

/-!
# Symbolic Integration by Parts, Parity Classification, and Sector Nullspace Elimination

Formalizes general `(dω, ω)` differential-form words (`FormAtom`), even/odd `ω`-run parity
classification (`IsEvenFormWord`, `IsOddFormWord`), block duplication (`duplicateBlocks`) and its
exact differential-form bridge (`evalFormWord_duplicateBlocks`), signed cyclic trace shifts
(`evalFormWord_append_comm`), symbolic integration by parts `\stackrel{i,j}{=}` (`symbolicIBP`,
`symbolicIBPAt`, `evalFormWord_symbolicIBP`), explicit symbolic and differential-form examples,
sector equation counts (`tildeM`, `sectorPotentialOrbits`, `sectorIndepEqCount`, and all 15 rows
from `D = 4` to `D = 12`), and sector-wise odd-term nullspace elimination (`SectorIBPSystem`,
`csPotentialFromSectors`, `symbolicIBP_transgression`).

## Main declarations

* `Papers.arxiv_2505_07461.FormAtom`, `Papers.arxiv_2505_07461.IsEvenFormWord`,
  `Papers.arxiv_2505_07461.IsOddFormWord`, `Papers.arxiv_2505_07461.duplicateBlocks`:
  general `(dω, ω)` form words, even/odd `ω`-run parity predicates, and binary-block duplication.
* `Papers.arxiv_2505_07461.nthGroupDwSplit`, `Papers.arxiv_2505_07461.symbolicIBP`,
  `Papers.arxiv_2505_07461.symbolicIBPAt`: 1-indexed `(i, j)` `dω`-group splitter and symbolic
  integration-by-parts operator `\stackrel{i,j}{=}`.
* `Papers.arxiv_2505_07461.evalFormWord`,
  `Papers.arxiv_2505_07461.evalFormWord_duplicateBlocks`,
  `Papers.arxiv_2505_07461.evalFormWord_append_comm`,
  `Papers.arxiv_2505_07461.evalFormWord_symbolicIBP`: differential-form evaluation, block-word
  duplication compatibility, signed cyclic trace shift law, and symbolic IBP soundness.
* `Papers.arxiv_2505_07461.example_ibp_2_2_split`,
  `Papers.arxiv_2505_07461.example_ibp_2_2_form`,
  `Papers.arxiv_2505_07461.example_redundant_ibp_symbolic`,
  `Papers.arxiv_2505_07461.example_redundant_ibp_form`,
  `Papers.arxiv_2505_07461.example_step3_10100`,
  `Papers.arxiv_2505_07461.example_step3_10111`,
  `Papers.arxiv_2505_07461.example_step2_110110_odd_cancel`,
  `Papers.arxiv_2505_07461.example_step2_110110`: worked symbolic IBP, redundancy, parity, and
  signed-shift examples.
* `Papers.arxiv_2505_07461.tildeM`, `Papers.arxiv_2505_07461.sectorPotentialOrbits`,
  `Papers.arxiv_2505_07461.sectorIndepEqCount`, `Papers.arxiv_2505_07461.table2_D4_to_D12`:
  maximum IBP count `\widetilde{m}^{\{\bar{a}, n-a\}}`, distinct cyclic `(2n - 1)`-form potential
  orbits, exact row-echelon rank `m^{\{\bar{a}, n-a\}}`, and sector counts for `4 ≤ D ≤ 12`.
* `Papers.arxiv_2505_07461.SectorIBPSystem`, `Papers.arxiv_2505_07461.csPotentialFromSectors`,
  `Papers.arxiv_2505_07461.symbolicIBP_transgression`: matrix IBP linear system, nullspace
  elimination of odd terms, and higher-dimensional Chern-Simons transgression
  `d\mathcal{K}_{2n-1} = \mathcal{P}_{2n}` under standard Lean axioms.

## Source correspondence

* Section 2 (Eq. (2.3) lines 270–276, Eq. (2.12) lines 357–369): even/odd classification of
  `\bigwedge_k (d\omega)^{A_k} \wedge \omega^{B_k}` by `ω`-run parities and `\stackrel{i,j}{=}`
  integration by parts on `(dω) ∧ ω^2 ∧ (dω)^3 ∧ ω^4`.
* Section 3 (line 454, Eq. (3.3) lines 458–470, Table 2 `\label{tab:mTable}` lines 474–509,
  `\label{eq:matrix_eqn}`–`\label{eq:CS}` lines 511–625): `\widetilde{m}^{\{\bar{a}, n-a\}}`,
  redundant IBP example in `D = 10`,
  Table 2 independent/redundant equation counts from `D = 4` to `D = 12`, odd-term nullspace
  projection `K M_{\mathrm{odd}} = 0`, `K M_{\mathrm{even}} = k (1 \dots 1)`, and sector assembly
  of `\mathcal{K}_{2n-1}`.
* Appendix B (`\label{sec:app}`, lines 970–996): binary-block duplication `0 ↦ 0, 1 ↦ 11`,
  Step 1–2 symbolic IBP example on `110110`, and Step 3 signed cyclic shifts on `10100` and
  `10111`.

## Formalization Notes

* Section 3, Table 2, row `D = 12, (\bar{4}, 2)` (`arXiv:2505.07461v3`,
  lines 500–501, Footnote 4): in sector `(n, a) = (6, 4)` (`\widetilde{m}^{\{\bar{4}, 2\}} = 12`),
  symbolic IBP generates `6` distinct cyclic `(2n - 1)`-form potential orbits (matching the
  6-component total-derivative vector in `\label{eq:D12_ex}`, lines 592–599), and the single
  four-term linear dependence `\label{eq:deriv_rel}` (lines 604–609) reduces the independent IBP
  equation rank to `5` (leaving `12 - 5 = 7` redundant equations), whereas Footnote 4 states that
  the count before `\label{eq:deriv_rel}` `"seems to be 5"` and subtracts `1` to print `4` (and `8`
  redundant equations). By contrast, in sectors `(5, 4)` (`3` potential orbits, `2` independent)
  and `(6, 5)` (`4` potential orbits, `3` independent), the `d^2 = 0` reduction is already
  reflected in Table 2's printed values `2` and `3`. See `sectorPotentialOrbits`,
  `sectorIndepEqCount`, and `table2_D4_to_D12`.
-/

public section

open TauCeti
open scoped ContDiff Manifold

namespace Papers.arxiv_2505_07461

/-! ### 1. General Form Words, Parity Classification, Duplication, and Symbolic IBP -/

/-- Elementary factor in a general differential-form word: `.dw` (`dω`, degree `2`) or `.w` (`ω`,
degree `1`). -/
inductive FormAtom : Type
  /-- Exterior derivative factor `dω` of degree `2`. -/
  | dw : FormAtom
  /-- Connection factor `ω` of degree `1`. -/
  | w : FormAtom
  deriving DecidableEq, Repr

/-- Exterior degree of a `FormAtom` (`2` for `.dw` and `1` for `.w`). -/
@[expose] def FormAtom.deg : FormAtom → ℕ
  | .dw => 2
  | .w => 1

/-- Exterior degree of `FormAtom.dw` is `2`. -/
@[simp] theorem FormAtom.deg_dw : FormAtom.deg .dw = 2 := by rfl

/-- Exterior degree of `FormAtom.w` is `1`. -/
@[simp] theorem FormAtom.deg_w : FormAtom.deg .w = 1 := by rfl

/-- Total exterior degree of a `FormAtom` word. -/
@[expose] def formWordDeg : List FormAtom → ℕ
  | [] => 0
  | a :: L => a.deg + formWordDeg L

/-- The empty `FormAtom` word has exterior degree `0`. -/
@[simp] theorem formWordDeg_nil : formWordDeg [] = 0 := by rfl

/-- Prepending `a` adds `a.deg` to `formWordDeg`. -/
@[simp] theorem formWordDeg_cons (a : FormAtom) (L : List FormAtom) :
    formWordDeg (a :: L) = a.deg + formWordDeg L := by rfl

/-- Exterior degree is additive under word concatenation. -/
theorem formWordDeg_append (L₁ L₂ : List FormAtom) :
    formWordDeg (L₁ ++ L₂) = formWordDeg L₁ + formWordDeg L₂ := by
  induction L₁ with
  | nil => simp
  | cons a L₁ ih => simp [ih, Nat.add_assoc]

/-- Tail-recursive checker verifying that every maximal contiguous run of `.w` atoms has even
length, given `r` preceding consecutive `.w` atoms. -/
def evenRunsAux : List FormAtom → ℕ → Bool
  | [], r => r % 2 == 0
  | .dw :: L, r => (r % 2 == 0) && evenRunsAux L 0
  | .w :: L, r => evenRunsAux L (r + 1)

/-- Base step of `evenRunsAux` on the empty word. -/
@[simp] theorem evenRunsAux_nil (r : ℕ) : evenRunsAux [] r = (r % 2 == 0) := by rfl

/-- Step of `evenRunsAux` across a `.dw` separator. -/
@[simp] theorem evenRunsAux_dw (L : List FormAtom) (r : ℕ) :
    evenRunsAux (.dw :: L) r = ((r % 2 == 0) && evenRunsAux L 0) := by rfl

/-- Step of `evenRunsAux` across a `.w` atom. -/
@[simp] theorem evenRunsAux_w (L : List FormAtom) (r : ℕ) :
    evenRunsAux (.w :: L) r = evenRunsAux L (r + 1) := by rfl

/-- A `FormAtom` word is *even* if every maximal contiguous run of `.w` factors has even length. -/
def IsEvenFormWord (L : List FormAtom) : Prop := evenRunsAux L 0 = true

/-- Boolean characterization of `IsEvenFormWord`. -/
@[simp] theorem isEvenFormWord_iff (L : List FormAtom) :
    IsEvenFormWord L ↔ evenRunsAux L 0 = true := Iff.rfl

/-- Decidability of `IsEvenFormWord`. -/
instance instDecidableIsEvenFormWord (L : List FormAtom) : Decidable (IsEvenFormWord L) :=
  inferInstanceAs (Decidable (evenRunsAux L 0 = true))

/-- A `FormAtom` word is *odd* if it contains at least one maximal contiguous run of `.w` factors
of odd length. -/
def IsOddFormWord (L : List FormAtom) : Prop := ¬ IsEvenFormWord L

/-- Complement characterization of `IsOddFormWord`. -/
@[simp] theorem isOddFormWord_iff (L : List FormAtom) :
    IsOddFormWord L ↔ ¬ IsEvenFormWord L := Iff.rfl

/-- Decidability of `IsOddFormWord`. -/
instance instDecidableIsOddFormWord (L : List FormAtom) : Decidable (IsOddFormWord L) :=
  inferInstanceAs (Decidable (¬ IsEvenFormWord L))

/-- Duplication map sending `false` (`dω`) to `[.dw]` and `true` (`ω^2`) to `[.w, .w]`. -/
def duplicateBlocks : List Bool → List FormAtom
  | [] => []
  | false :: bs => .dw :: duplicateBlocks bs
  | true :: bs => .w :: .w :: duplicateBlocks bs

/-- Duplicating the empty bit-list yields the empty `FormAtom` word. -/
@[simp] theorem duplicateBlocks_nil : duplicateBlocks [] = [] := by rfl

/-- Duplicating `false :: bs` prepends `.dw`. -/
@[simp] theorem duplicateBlocks_false (bs : List Bool) :
    duplicateBlocks (false :: bs) = .dw :: duplicateBlocks bs := by rfl

/-- Duplicating `true :: bs` prepends `.w :: .w`. -/
@[simp] theorem duplicateBlocks_true (bs : List Bool) :
    duplicateBlocks (true :: bs) = .w :: .w :: duplicateBlocks bs := by rfl

/-- Duplication commutes with list concatenation. -/
theorem duplicateBlocks_append (bs₁ bs₂ : List Bool) :
    duplicateBlocks (bs₁ ++ bs₂) = duplicateBlocks bs₁ ++ duplicateBlocks bs₂ := by
  induction bs₁ with
  | nil => rfl
  | cons b bs₁ ih => cases b <;> simp [ih]

/-- Duplicating `bs : List Bool` produces a `FormAtom` word of exterior degree `2 * bs.length`. -/
theorem formWordDeg_duplicateBlocks (bs : List Bool) :
    formWordDeg (duplicateBlocks bs) = 2 * bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [ih] <;> omega

private theorem evenRunsAux_duplicateBlocks (bs : List Bool) :
    ∀ k : ℕ, evenRunsAux (duplicateBlocks bs) (2 * k) = true := by
  induction bs with
  | nil => intro k; simp
  | cons b bs ih =>
    intro k; cases b
    · simp only [duplicateBlocks_false, evenRunsAux_dw, Nat.mul_mod_right, beq_self_eq_true,
        Bool.true_and]
      exact ih 0
    · simp only [duplicateBlocks_true, evenRunsAux_w]
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
      exact ih (k + 1)

/-- Every duplicated binary block word is an even `FormAtom` word. -/
theorem isEvenFormWord_duplicateBlocks (bs : List Bool) :
    IsEvenFormWord (duplicateBlocks bs) :=
  evenRunsAux_duplicateBlocks bs 0

private def nthGroupDwSplitAux : List FormAtom → List FormAtom → ℕ → ℕ → ℕ → Bool →
    Option (List FormAtom × List FormAtom)
  | [], _, _, _, _, _ => none
  | .w :: L, revPre, i, j, curG, _ => nthGroupDwSplitAux L (.w :: revPre) i j curG false
  | .dw :: L, revPre, i, j, curG, inRun =>
    let g := if inRun then curG else curG + 1
    let pos := if g == i then j else 0
    if g == i && pos == 1 then some (revPre.reverse, L)
    else nthGroupDwSplitAux L (.dw :: revPre) i (if g == i then j - 1 else j) g true

/-- Locate the `j`-th `.dw` atom inside the `i`-th maximal contiguous `.dw`-group (both 1-indexed),
returning `some (pre, post)` such that `L = pre ++ [.dw] ++ post`. -/
def nthGroupDwSplit (L : List FormAtom) (i j : ℕ) : Option (List FormAtom × List FormAtom) :=
  if i == 0 || j == 0 then none else nthGroupDwSplitAux L [] i j 0 false

private theorem nthGroupDwSplitAux_sound :
    ∀ (L revPre : List FormAtom) (i j curG : ℕ) (inRun : Bool) {pre post : List FormAtom},
      nthGroupDwSplitAux L revPre i j curG inRun = some (pre, post) →
      revPre.reverse ++ L = pre ++ [.dw] ++ post
  | [], _, _, _, _, _, _, _, h => by simp [nthGroupDwSplitAux] at h
  | .w :: L, revPre, i, j, curG, _, pre, post, h => by
    simp only [nthGroupDwSplitAux] at h
    have ih := nthGroupDwSplitAux_sound L (.w :: revPre) i j curG false h
    simpa [List.reverse_cons, List.append_assoc] using ih
  | .dw :: L, revPre, i, j, curG, inRun, pre, post, h => by
    dsimp only [nthGroupDwSplitAux] at h
    by_cases hhit : ((if inRun then curG else curG + 1) == i &&
        (if (if inRun then curG else curG + 1) == i then j else 0) == 1) = true
    · simp only [hhit, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩; simp
    · simp only [hhit, Bool.false_eq_true, ↓reduceIte] at h
      have ih := nthGroupDwSplitAux_sound L (.dw :: revPre) i _ _ true h
      simpa [List.reverse_cons, List.append_assoc] using ih

/-- Soundness of `nthGroupDwSplit`: whenever it returns `some (pre, post)`, `L` decomposes as
`pre ++ [.dw] ++ post`. -/
theorem nthGroupDwSplit_sound {L pre post : List FormAtom} {i j : ℕ}
    (h : nthGroupDwSplit L i j = some (pre, post)) : L = pre ++ [.dw] ++ post := by
  dsimp only [nthGroupDwSplit] at h; split_ifs at h
  have hs := nthGroupDwSplitAux_sound L [] i j 0 false h
  simpa using hs

/-- Formal graded exterior derivative `d(L)` of a `FormAtom` word, represented as signed words of
degree `formWordDeg L + 1` using `d(dω) = 0` and `d(ω) = dω`. -/
def derivWordTerms : List FormAtom → List (ℤ × List FormAtom)
  | [] => []
  | .dw :: L => (derivWordTerms L).map fun (s, M) ↦ (s, .dw :: M)
  | .w :: L => (1, .dw :: L) :: (derivWordTerms L).map fun (s, M) ↦ (-s, .w :: M)

/-- The formal exterior derivative of the empty word has no terms. -/
@[simp] theorem derivWordTerms_nil : derivWordTerms [] = [] := by rfl

/-- Graded Leibniz rule of `derivWordTerms` across `.dw` (`d(dω) = 0`, degree `2` is even). -/
@[simp] theorem derivWordTerms_dw (L : List FormAtom) :
    derivWordTerms (.dw :: L) = (derivWordTerms L).map fun (s, M) ↦ (s, .dw :: M) := by rfl

/-- Graded Leibniz rule of `derivWordTerms` across `.w` (`d(ω) = dω`, degree `1` flips sign). -/
@[simp] theorem derivWordTerms_w (L : List FormAtom) :
    derivWordTerms (.w :: L) =
      (1, .dw :: L) :: (derivWordTerms L).map fun (s, M) ↦ (-s, .w :: M) := by rfl

/-- Result of symbolic integration by parts on a `FormAtom` word, recording the signed `(2n - 1)`
potential word inside `d(...)` and the signed `2n`-degree Leibniz correction terms. -/
structure SymbolicIBPResult where
  /-- Signed potential word `(sgn, P)` contributing `sgn • d(Tr(P))`. -/
  potentialTerm : ℤ × List FormAtom
  /-- Signed correction words resulting from graded Leibniz differentiation of `pre` and `post`. -/
  correctionTerms : List (ℤ × List FormAtom)
  deriving DecidableEq, Repr

/-- Symbolic integration-by-parts operator on a split `L = pre ++ [.dw] ++ post`, replacing the
selected `.dw` by `.w` inside `d(...)` and subtracting graded Leibniz derivatives on `pre` and
`post`. -/
def symbolicIBP (pre post : List FormAtom) : SymbolicIBPResult where
  potentialTerm := ((-1 : ℤ) ^ formWordDeg pre, pre ++ [.w] ++ post)
  correctionTerms :=
    (derivWordTerms pre).map
        (fun (s, pre') ↦ (-((-1 : ℤ) ^ formWordDeg pre) * s, pre' ++ [.w] ++ post)) ++
      (derivWordTerms post).map (fun (s, post') ↦ (s, pre ++ [.w] ++ post'))

/-- Definitional unfolding of `symbolicIBP`. -/
theorem symbolicIBP_def (pre post : List FormAtom) :
    symbolicIBP pre post =
      { potentialTerm := ((-1 : ℤ) ^ formWordDeg pre, pre ++ [.w] ++ post)
        correctionTerms :=
          (derivWordTerms pre).map
              (fun (s, pre') ↦ (-((-1 : ℤ) ^ formWordDeg pre) * s, pre' ++ [.w] ++ post)) ++
            (derivWordTerms post).map (fun (s, post') ↦ (s, pre ++ [.w] ++ post')) } := by rfl

/-- Symbolic integration by parts `\stackrel{i,j}{=}` applied to the `j`-th `.dw` in the `i`-th
contiguous `.dw`-group of `L`. -/
def symbolicIBPAt (L : List FormAtom) (i j : ℕ) : Option SymbolicIBPResult :=
  (nthGroupDwSplit L i j).map fun (pre, post) ↦ symbolicIBP pre post

/-- Definitional formula for `symbolicIBPAt`. -/
theorem symbolicIBPAt_def (L : List FormAtom) (i j : ℕ) :
    symbolicIBPAt L i j = (nthGroupDwSplit L i j).map fun (pre, post) ↦ symbolicIBP pre post := by
  rfl

/-! ### 2. Differential-Form Evaluation, Duplication Bridge, Signed Shifts & Symbolic IBP -/

noncomputable section FormWordEval

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Differential-form realization of a `FormAtom` (`dω` for `.dw`, `ω` for `.w`). -/
def evalFormAtom (conn : SmoothForm I M A 1) : (a : FormAtom) → SmoothForm I M A a.deg
  | .dw => mextDerivₗ I 1 conn
  | .w => conn

/-- Evaluating `FormAtom.dw` yields `dω`. -/
theorem evalFormAtom_dw (conn : SmoothForm I M A 1) :
    evalFormAtom conn .dw = mextDerivₗ I 1 conn := by rfl

/-- Evaluating `FormAtom.w` yields `ω`. -/
theorem evalFormAtom_w (conn : SmoothForm I M A 1) :
    evalFormAtom conn .w = conn := by rfl

/-- Un-traced right-associated wedge product of a `FormAtom` word. -/
def evalFormWordRaw (conn : SmoothForm I M A 1) :
    (L : List FormAtom) → SmoothForm I M A (formWordDeg L)
  | [] => constOneForm
  | a :: L => formWedge (evalFormAtom conn a) (evalFormWordRaw conn L)

/-- Evaluating the empty `FormAtom` word yields the constant `1` `0`-form. -/
theorem evalFormWordRaw_nil (conn : SmoothForm I M A 1) :
    evalFormWordRaw conn [] = constOneForm := by rfl

/-- Evaluating `a :: L` wedges `evalFormAtom conn a` with `evalFormWordRaw conn L`. -/
theorem evalFormWordRaw_cons (conn : SmoothForm I M A 1) (a : FormAtom)
    (L : List FormAtom) :
    evalFormWordRaw conn (a :: L) = formWedge (evalFormAtom conn a) (evalFormWordRaw conn L) := by
  rfl

/-- Traced differential-form evaluation `\mathrm{Tr}(L)` of a `FormAtom` word `L`. -/
def evalFormWord (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (L : List FormAtom) : SmoothForm I M ℝ (formWordDeg L) :=
  trForm τ (evalFormWordRaw conn L)

/-- Definitional formula for `evalFormWord`. -/
theorem evalFormWord_def (τ : CyclicTrace A) (conn : SmoothForm I M A 1) (L : List FormAtom) :
    evalFormWord τ conn L = trForm τ (evalFormWordRaw conn L) := by rfl

/-- Un-traced evaluation of a signed list of `FormAtom` words in target degree `d`. -/
def evalSignedRawList (conn : SmoothForm I M A 1) (d : ℕ) :
    List (ℤ × List FormAtom) → SmoothForm I M A d
  | [] => 0
  | (s, L) :: ts =>
    (if h : formWordDeg L = d then (s : ℝ) • castForm h (evalFormWordRaw conn L) else 0) +
      evalSignedRawList conn d ts

/-- Evaluating an empty signed list yields `0`. -/
@[simp] theorem evalSignedRawList_nil (conn : SmoothForm I M A 1) (d : ℕ) :
    evalSignedRawList conn d [] = 0 := by rfl

/-- Recursive step of `evalSignedRawList` on `(s, L) :: ts`. -/
@[simp] theorem evalSignedRawList_cons (conn : SmoothForm I M A 1) (d : ℕ) (s : ℤ)
    (L : List FormAtom) (ts : List (ℤ × List FormAtom)) :
    evalSignedRawList conn d ((s, L) :: ts) =
      (if h : formWordDeg L = d then (s : ℝ) • castForm h (evalFormWordRaw conn L) else 0) +
        evalSignedRawList conn d ts := by rfl

/-- Traced evaluation of a signed list of `FormAtom` words in target degree `d`. -/
def evalSignedWordList (τ : CyclicTrace A) (conn : SmoothForm I M A 1) (d : ℕ)
    (ts : List (ℤ × List FormAtom)) : SmoothForm I M ℝ d :=
  trForm τ (evalSignedRawList conn d ts)

/-- Definitional formula for `evalSignedWordList`. -/
theorem evalSignedWordList_def (τ : CyclicTrace A) (conn : SmoothForm I M A 1) (d : ℕ)
    (ts : List (ℤ × List FormAtom)) :
    evalSignedWordList τ conn d ts = trForm τ (evalSignedRawList conn d ts) := by rfl

private theorem evalFormWordRaw_congr (conn : SmoothForm I M A 1) {L₁ L₂ : List FormAtom}
    (h : L₁ = L₂) :
    evalFormWordRaw conn L₁ = castForm (congrArg formWordDeg h.symm) (evalFormWordRaw conn L₂) := by
  subst h; rfl

private theorem evalFormWordRaw_append (conn : SmoothForm I M A 1) :
    ∀ (L₁ L₂ : List FormAtom), evalFormWordRaw conn (L₁ ++ L₂) =
      castForm (formWordDeg_append L₁ L₂).symm
        (formWedge (evalFormWordRaw conn L₁) (evalFormWordRaw conn L₂))
  | [], L₂ => by
    dsimp only [List.nil_append, evalFormWordRaw, formWordDeg]
    exact (formWedge_constOneForm_left (evalFormWordRaw conn L₂)).symm
  | a :: L₁, L₂ => by
    dsimp only [List.cons_append, evalFormWordRaw, formWordDeg]
    rw [evalFormWordRaw_append conn L₁ L₂, formWedge_castForm_right, ← formWedge_assoc,
      castForm_castForm]; rfl

private theorem listOfFn_succ_snoc {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) :
    List.ofFn f = List.ofFn (fun i : Fin n ↦ f i.castSucc) ++ [f (Fin.last n)] := by
  refine List.ext_getElem (by simp) fun k hk1 _ ↦ ?_
  rw [List.getElem_ofFn]
  have hk : k < n + 1 := by simpa using hk1
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
  · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]; rfl
  · simp [Fin.last]

private theorem evalFormWordRaw_duplicateBlocks_singleton (conn : SmoothForm I M A 1) (b : Bool) :
    evalFormWordRaw conn (duplicateBlocks [b]) =
      castForm (by simp [formWordDeg_duplicateBlocks]) (blockAtomForm conn b) := by
  cases b
  · change evalFormWordRaw conn [.dw] = castForm _ (blockAtomForm conn false)
    have ha : evalFormWordRaw conn [.dw] = mextDerivₗ I 1 conn := by
      simp only [evalFormWordRaw, evalFormAtom]
      exact formWedge_constOneForm_right _
    rw [ha, blockAtomForm_false]; rfl
  · change evalFormWordRaw conn [.w, .w] = castForm _ (blockAtomForm conn true)
    have ha : evalFormWordRaw conn [.w, .w] = formWedge conn conn := by
      change formWedge conn (formWedge conn constOneForm) = formWedge conn conn
      rw [formWedge_constOneForm_right]
    rw [ha, blockAtomForm_true]; rfl

private theorem evalFormWordRaw_duplicateBlocks_listOfFn (conn : SmoothForm I M A 1) :
    ∀ {n : ℕ} (w : BlockWord n),
      evalFormWordRaw conn (duplicateBlocks (List.ofFn w)) =
        castForm (by rw [formWordDeg_duplicateBlocks, List.length_ofFn])
          (evalBlockWordRaw conn w)
  | 0, w => by
    change constOneForm = castForm _ (evalBlockWordRaw conn w)
    rw [evalBlockWordRaw_zero]; rfl
  | n + 1, w => by
    have hsplit : duplicateBlocks (List.ofFn w) =
        duplicateBlocks (List.ofFn (fun i : Fin n ↦ w i.castSucc)) ++
          duplicateBlocks [w (Fin.last n)] := by
      rw [listOfFn_succ_snoc, duplicateBlocks_append]
    rw [evalFormWordRaw_congr conn hsplit, evalFormWordRaw_append,
      evalFormWordRaw_duplicateBlocks_listOfFn conn (fun i : Fin n ↦ w i.castSucc),
      evalFormWordRaw_duplicateBlocks_singleton conn (w (Fin.last n)), evalBlockWordRaw_succ,
      formWedge_castForm_left, formWedge_castForm_right]
    simp only [castForm_castForm]

/-- Evaluating the duplicated `FormAtom` word `duplicateBlocks (List.ofFn w)` agrees with
`evalBlockWord τ conn w` up to exterior-degree transport. -/
theorem evalFormWord_duplicateBlocks (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    {n : ℕ} (w : BlockWord n) :
    evalFormWord τ conn (duplicateBlocks (List.ofFn w)) =
      castForm (by rw [formWordDeg_duplicateBlocks, List.length_ofFn])
        (evalBlockWord τ conn w) := by
  rw [evalFormWord_def, evalFormWordRaw_duplicateBlocks_listOfFn, trForm_castForm,
    evalBlockWord_def]

/-- **Signed cyclic shift law**: cycling a prefix `L₁` past `L₂` inside `\mathrm{Tr}(L₁ ++ L₂)`
multiplies by `(-1)^{\deg(L_1)\,\deg(L_2)}`. -/
theorem evalFormWord_append_comm (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (L₁ L₂ : List FormAtom) :
    evalFormWord τ conn (L₁ ++ L₂) =
      ((-1 : ℝ) ^ (formWordDeg L₁ * formWordDeg L₂)) •
        castForm (by rw [formWordDeg_append, formWordDeg_append, Nat.add_comm])
          (evalFormWord τ conn (L₂ ++ L₁)) := by
  rw [evalFormWord_def, evalFormWordRaw_append, trForm_castForm, trForm_wedge_comm,
    evalFormWord_def, evalFormWordRaw_append, trForm_castForm, castForm_smul, castForm_castForm,
    castForm_castForm]

private theorem evalSignedRawList_append (conn : SmoothForm I M A 1) (d : ℕ)
    (ts₁ ts₂ : List (ℤ × List FormAtom)) :
    evalSignedRawList conn d (ts₁ ++ ts₂) =
      evalSignedRawList conn d ts₁ + evalSignedRawList conn d ts₂ := by
  induction ts₁ with
  | nil => simp
  | cons p ts₁ ih => rcases p with ⟨s, L⟩; simp [ih, add_assoc]

private theorem evalSignedRawList_cast (conn : SmoothForm I M A 1) {d₁ d₂ : ℕ} (hd : d₁ = d₂) :
    ∀ (ts : List (ℤ × List FormAtom)),
      evalSignedRawList conn d₁ ts = castForm hd.symm (evalSignedRawList conn d₂ ts)
  | [] => by simp
  | (s, N) :: ts => by
    simp only [evalSignedRawList_cons, castForm_add, evalSignedRawList_cast conn hd ts]; congr 1
    split_ifs with h1 h2 h2
    · rw [castForm_smul, castForm_castForm]
    · exact absurd (h1.trans hd) h2
    · exact absurd (h2.trans hd.symm) h1
    · simp

private theorem evalSignedRawList_map_cons (conn : SmoothForm I M A 1) (a : FormAtom)
    (c : ℤ) (d : ℕ) : ∀ (ts : List (ℤ × List FormAtom)),
    evalSignedRawList conn (a.deg + d) (ts.map fun (s, N) ↦ (c * s, a :: N)) =
      (c : ℝ) • formWedge (evalFormAtom conn a) (evalSignedRawList conn d ts)
  | [] => by simp [formWedge_zero_right (A := A)]
  | (s, N) :: ts => by
    simp only [List.map_cons, evalSignedRawList_cons, formWedge_add_right, smul_add]
    rw [evalSignedRawList_map_cons conn a c d ts]; congr 1
    have hiff : formWordDeg (a :: N) = a.deg + d ↔ formWordDeg N = d := by
      simp only [formWordDeg_cons]; omega
    split_ifs with h1 h2 h2
    · rw [Int.cast_mul, mul_smul, formWedge_smul_right, formWedge_castForm_right]; rfl
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · rw [formWedge_zero_right (A := A), smul_zero]

private theorem evalSignedRawList_derivWordTerms (conn : SmoothForm I M A 1) :
    ∀ (M : List FormAtom),
      evalSignedRawList conn (formWordDeg M + 1) (derivWordTerms M) =
        mextDerivₗ I (formWordDeg M) (evalFormWordRaw conn M)
  | [] => by
    dsimp only [derivWordTerms, evalSignedRawList, formWordDeg, evalFormWordRaw]
    exact mextDerivₗ_constOneForm.symm
  | .dw :: L => by
    have hd : mextDerivₗ I (formWordDeg (.dw :: L)) (evalFormWordRaw conn (.dw :: L)) =
        castForm (show 2 + (formWordDeg L + 1) = formWordDeg (.dw :: L) + 1 by simp; omega)
          (formWedge (mextDerivₗ I 1 conn)
            (mextDerivₗ I (formWordDeg L) (evalFormWordRaw conn L))) := by
      change mextDerivₗ I (2 + formWordDeg L)
        (formWedge (mextDerivₗ I 1 conn) (evalFormWordRaw conn L)) = _
      rw [mextDerivₗ_formWedge (mextDerivₗ I 1 conn) (evalFormWordRaw conn L),
        mextDerivₗ_twice, formWedge_zero_left (A := A), castForm_zero, zero_add]
      have hev : (-1 : ℝ) ^ (2 : ℕ) = 1 := Even.neg_one_pow ⟨1, rfl⟩
      rw [hev, one_smul]; rfl
    have hmap : derivWordTerms (.dw :: L) =
        (derivWordTerms L).map fun (s, N) ↦ (1 * s, FormAtom.dw :: N) := by simp
    have hdeg : formWordDeg (.dw :: L) + 1 = FormAtom.dw.deg + (formWordDeg L + 1) := by
      simp; omega
    rw [hd, hmap, evalSignedRawList_cast conn hdeg, evalSignedRawList_map_cons,
      evalSignedRawList_derivWordTerms conn L]
    simp [evalFormAtom]; rfl
  | .w :: L => by
    have hdeg : formWordDeg (.w :: L) + 1 = FormAtom.w.deg + (formWordDeg L + 1) := by
      simp; omega
    have hmap : ((derivWordTerms L).map fun (s, N) ↦ (-s, FormAtom.w :: N)) =
        ((derivWordTerms L).map fun (s, N) ↦ ((-1 : ℤ) * s, FormAtom.w :: N)) := by simp
    simp only [derivWordTerms_w, evalSignedRawList_cons, hmap]
    have h0 : formWordDeg (.dw :: L) = formWordDeg (.w :: L) + 1 := by simp; omega
    simp only [h0, ↓reduceDIte]
    rw [evalSignedRawList_cast conn hdeg, evalSignedRawList_map_cons,
      evalSignedRawList_derivWordTerms conn L]
    simp only [evalFormWordRaw, evalFormAtom, castForm_smul, Int.cast_one, one_smul]
    change castForm h0 (formWedge (mextDerivₗ I 1 conn) (evalFormWordRaw conn L)) +
        ((-1 : ℤ) : ℝ) •
          castForm _ (formWedge conn (mextDerivₗ I (formWordDeg L) (evalFormWordRaw conn L))) =
      mextDerivₗ I (1 + formWordDeg L) (formWedge conn (evalFormWordRaw conn L))
    rw [mextDerivₗ_formWedge conn (evalFormWordRaw conn L)]
    have h1 : ((-1 : ℤ) : ℝ) = (-1 : ℝ) ^ (1 : ℕ) := by norm_num
    rw [h1]; rfl

private theorem evalSignedRawList_map_append_right (conn : SmoothForm I M A 1)
    (tail : List FormAtom) (c : ℤ) (d : ℕ) : ∀ (ts : List (ℤ × List FormAtom)),
    evalSignedRawList conn (d + formWordDeg tail)
      (ts.map fun (s, N) ↦ (c * s, N ++ tail)) =
      (c : ℝ) • formWedge (evalSignedRawList conn d ts) (evalFormWordRaw conn tail)
  | [] => by
    simp only [List.map_nil, evalSignedRawList_nil, formWedge_zero_left (A := A), smul_zero]
  | (s, N) :: ts => by
    simp only [List.map_cons, evalSignedRawList_cons, formWedge_add_left, smul_add]
    rw [evalSignedRawList_map_append_right conn tail c d ts]; congr 1
    have hiff : formWordDeg (N ++ tail) = d + formWordDeg tail ↔ formWordDeg N = d := by
      simp only [formWordDeg_append]; omega
    split_ifs with h1 h2 h2
    · rw [evalFormWordRaw_append, Int.cast_mul, mul_smul, formWedge_smul_left,
        formWedge_castForm_left, castForm_castForm]
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · simp only [formWedge_zero_left (A := A), smul_zero]

private theorem evalSignedRawList_map_append_left (conn : SmoothForm I M A 1)
    (head : List FormAtom) (c : ℤ) (d : ℕ) : ∀ (ts : List (ℤ × List FormAtom)),
    evalSignedRawList conn (formWordDeg head + d)
      (ts.map fun (s, N) ↦ (c * s, head ++ N)) =
      (c : ℝ) • formWedge (evalFormWordRaw conn head) (evalSignedRawList conn d ts)
  | [] => by
    simp only [List.map_nil, evalSignedRawList_nil, formWedge_zero_right (A := A), smul_zero]
  | (s, N) :: ts => by
    simp only [List.map_cons, evalSignedRawList_cons, formWedge_add_right, smul_add]
    rw [evalSignedRawList_map_append_left conn head c d ts]; congr 1
    have hiff : formWordDeg (head ++ N) = formWordDeg head + d ↔ formWordDeg N = d := by
      simp only [formWordDeg_append]; omega
    split_ifs with h1 h2 h2
    · rw [evalFormWordRaw_append, Int.cast_mul, mul_smul, formWedge_smul_right,
        formWedge_castForm_right, castForm_castForm]
    · exact absurd (hiff.mp h1) h2
    · exact absurd (hiff.mpr h2) h1
    · simp only [formWedge_zero_right (A := A), smul_zero]

private theorem evalFormWordRaw_insert_w (conn : SmoothForm I M A 1)
    (pre post : List FormAtom) :
    evalFormWordRaw conn (pre ++ [FormAtom.w] ++ post) =
      castForm (by simp [formWordDeg_append]; omega)
        (formWedge (formWedge (evalFormWordRaw conn pre) conn)
          (evalFormWordRaw conn post)) := by
  rw [evalFormWordRaw_append, evalFormWordRaw_append]
  have ha : evalFormWordRaw conn [FormAtom.w] = conn := by
    simp only [evalFormWordRaw]; exact formWedge_constOneForm_right conn
  rw [ha, formWedge_castForm_left, castForm_castForm]; rfl

private theorem evalFormWordRaw_insert_dw (conn : SmoothForm I M A 1)
    (pre post : List FormAtom) :
    evalFormWordRaw conn (pre ++ [FormAtom.dw] ++ post) =
      castForm (by simp [formWordDeg_append]; omega)
        (formWedge (formWedge (evalFormWordRaw conn pre) (mextDerivₗ I 1 conn))
          (evalFormWordRaw conn post)) := by
  rw [evalFormWordRaw_append, evalFormWordRaw_append]
  have ha : evalFormWordRaw conn [FormAtom.dw] = mextDerivₗ I 1 conn := by
    simp only [evalFormWordRaw]; exact formWedge_constOneForm_right (mextDerivₗ I 1 conn)
  rw [ha, formWedge_castForm_left, castForm_castForm]; rfl

private theorem mextDerivₗ_insert_w (conn : SmoothForm I M A 1) (pre post : List FormAtom) :
    mextDerivₗ I (formWordDeg (pre ++ [FormAtom.w] ++ post))
      (evalFormWordRaw conn (pre ++ [FormAtom.w] ++ post)) =
      castForm (by simp [formWordDeg_append]; omega)
        (formWedge (formWedge (mextDerivₗ I (formWordDeg pre) (evalFormWordRaw conn pre)) conn)
          (evalFormWordRaw conn post)) +
      ((-1 : ℝ) ^ formWordDeg pre) •
        castForm (by simp [formWordDeg_append]; omega)
          (formWedge (formWedge (evalFormWordRaw conn pre) (mextDerivₗ I 1 conn))
            (evalFormWordRaw conn post)) +
      ((-1 : ℝ) ^ (formWordDeg pre + 1)) •
        castForm (by simp [formWordDeg_append]; omega)
          (formWedge (formWedge (evalFormWordRaw conn pre) conn)
            (mextDerivₗ I (formWordDeg post) (evalFormWordRaw conn post))) := by
  conv_lhs => rw [evalFormWordRaw_insert_w conn pre post, mextDerivₗ_castForm]
  rw [mextDerivₗ_formWedge, mextDerivₗ_formWedge, formWedge_add_left, formWedge_smul_left,
    formWedge_castForm_left, formWedge_castForm_left, castForm_add, castForm_add, castForm_smul,
    castForm_smul, castForm_castForm, castForm_castForm, castForm_castForm]
  rw [castForm_add, castForm_smul, castForm_castForm, castForm_castForm]

/-- Symbolic IBP reduces exterior degree by `1` on the potential word:
`formWordDeg res.potentialTerm.2 + 1 = formWordDeg L`. -/
theorem formWordDeg_symbolicIBPAt {L : List FormAtom} {i j : ℕ} {res : SymbolicIBPResult}
    (h : symbolicIBPAt L i j = some res) :
    formWordDeg res.potentialTerm.2 + 1 = formWordDeg L := by
  dsimp only [symbolicIBPAt, Option.map] at h
  rcases hsp : nthGroupDwSplit L i j with _ | ⟨pre, post⟩
  · simp only [hsp, reduceCtorEq] at h
  · simp only [hsp, Option.some.injEq] at h
    subst h; rw [nthGroupDwSplit_sound hsp]
    simp [symbolicIBP, formWordDeg_append]; omega

private theorem ibp_add_cancel {G : Type*} [AddCommGroup G] (a b c : G) :
    b = a + b + -c + (-a + c) := by
  abel

private theorem evalSignedRawList_ibp_pre (conn : SmoothForm I M A 1)
    (pre post : List FormAtom) :
    evalSignedRawList conn (formWordDeg (pre ++ [FormAtom.dw] ++ post))
      ((derivWordTerms pre).map fun (s, pre') ↦
        (-((-1 : ℤ) ^ formWordDeg pre) * s, pre' ++ [FormAtom.w] ++ post)) =
      ((-((-1 : ℤ) ^ formWordDeg pre) : ℤ) : ℝ) •
        castForm (by simp [formWordDeg_append]; omega)
          (formWedge (formWedge (mextDerivₗ I (formWordDeg pre) (evalFormWordRaw conn pre)) conn)
            (evalFormWordRaw conn post)) := by
  have hd1 : formWordDeg (pre ++ [FormAtom.dw] ++ post) =
      (formWordDeg pre + 1) + formWordDeg ([FormAtom.w] ++ post) := by
    simp [formWordDeg_append]; omega
  have hm : ((derivWordTerms pre).map fun (s, pre') ↦
      (-((-1 : ℤ) ^ formWordDeg pre) * s, pre' ++ [FormAtom.w] ++ post)) =
      ((derivWordTerms pre).map fun (s, pre') ↦
        ((-((-1 : ℤ) ^ formWordDeg pre)) * s, pre' ++ ([FormAtom.w] ++ post))) := by
    simp [List.append_assoc]
  rw [hm, evalSignedRawList_cast conn hd1, evalSignedRawList_map_append_right,
    evalSignedRawList_derivWordTerms]
  have hw : evalFormWordRaw conn ([FormAtom.w] ++ post) =
      castForm (by simp) (formWedge conn (evalFormWordRaw conn post)) := by
    rw [evalFormWordRaw_append]
    have ha : evalFormWordRaw conn [FormAtom.w] = conn := by
      simp only [evalFormWordRaw]; exact formWedge_constOneForm_right conn
    rw [ha]; rfl
  rw [hw, formWedge_castForm_right, ← formWedge_assoc, castForm_smul, castForm_castForm,
    castForm_castForm]

private theorem evalSignedRawList_ibp_post (conn : SmoothForm I M A 1)
    (pre post : List FormAtom) :
    evalSignedRawList conn (formWordDeg (pre ++ [FormAtom.dw] ++ post))
      ((derivWordTerms post).map fun (s, post') ↦ (s, pre ++ [FormAtom.w] ++ post')) =
      castForm (by simp [formWordDeg_append]; omega)
        (formWedge (formWedge (evalFormWordRaw conn pre) conn)
          (mextDerivₗ I (formWordDeg post) (evalFormWordRaw conn post))) := by
  have hd2 : formWordDeg (pre ++ [FormAtom.dw] ++ post) =
      formWordDeg (pre ++ [FormAtom.w]) + (formWordDeg post + 1) := by
    simp [formWordDeg_append]; omega
  have hm : ((derivWordTerms post).map fun (s, post') ↦ (s, pre ++ [FormAtom.w] ++ post')) =
      ((derivWordTerms post).map fun (s, post') ↦
        ((1 : ℤ) * s, (pre ++ [FormAtom.w]) ++ post')) := by simp [List.append_assoc]
  rw [hm, evalSignedRawList_cast conn hd2, evalSignedRawList_map_append_left,
    evalSignedRawList_derivWordTerms]
  have hw : evalFormWordRaw conn (pre ++ [FormAtom.w]) =
      castForm (by simp [formWordDeg_append])
        (formWedge (evalFormWordRaw conn pre) conn) := by
    rw [evalFormWordRaw_append]
    have ha : evalFormWordRaw conn [FormAtom.w] = conn := by
      simp only [evalFormWordRaw]; exact formWedge_constOneForm_right conn
    rw [ha]; rfl
  rw [hw, formWedge_castForm_left, Int.cast_one, one_smul, castForm_castForm]

/-- Differential-form soundness of `symbolicIBP` directly on a split `pre ++ [.dw] ++ post`. -/
theorem evalFormWord_symbolicIBP_split (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (pre post : List FormAtom) :
    evalFormWord τ conn (pre ++ [FormAtom.dw] ++ post) =
      (((-1 : ℤ) ^ formWordDeg pre : ℤ) : ℝ) •
        castForm (by simp [formWordDeg_append]; omega)
          (mextDerivₗ I (formWordDeg (pre ++ [FormAtom.w] ++ post))
            (evalFormWord τ conn (pre ++ [FormAtom.w] ++ post))) +
      evalSignedWordList τ conn (formWordDeg (pre ++ [FormAtom.dw] ++ post))
        (symbolicIBP pre post).correctionTerms := by
  have hp2 : (-1 : ℝ) ^ formWordDeg pre * (-1 : ℝ) ^ formWordDeg pre = 1 := by
    rw [← pow_add]; exact Even.neg_one_pow ⟨formWordDeg pre, by ring⟩
  have hp1 : (-1 : ℝ) ^ formWordDeg pre * (-1 : ℝ) ^ (formWordDeg pre + 1) = -1 := by
    rw [← pow_add, show formWordDeg pre + (formWordDeg pre + 1) = 2 * formWordDeg pre + 1 by omega]
    exact Odd.neg_one_pow ⟨formWordDeg pre, rfl⟩
  have hcorr : evalSignedWordList τ conn (formWordDeg (pre ++ [FormAtom.dw] ++ post))
      (symbolicIBP pre post).correctionTerms =
      trForm τ
        (((-((-1 : ℤ) ^ formWordDeg pre) : ℤ) : ℝ) •
          castForm (by simp [formWordDeg_append]; omega)
            (formWedge (formWedge (mextDerivₗ I (formWordDeg pre) (evalFormWordRaw conn pre)) conn)
              (evalFormWordRaw conn post)) +
        castForm (by simp [formWordDeg_append]; omega)
          (formWedge (formWedge (evalFormWordRaw conn pre) conn)
            (mextDerivₗ I (formWordDeg post) (evalFormWordRaw conn post)))) := by
    dsimp only [evalSignedWordList, symbolicIBP]
    rw [evalSignedRawList_append, trForm_add, evalSignedRawList_ibp_pre, evalSignedRawList_ibp_post,
      ← trForm_add]
  rw [hcorr]
  simp only [evalFormWord_def]
  rw [mextDerivₗ_trForm τ, evalFormWordRaw_insert_dw, mextDerivₗ_insert_w, ← trForm_castForm,
    ← trForm_smul, ← trForm_add]
  congr 1
  rw [castForm_add, castForm_add, castForm_smul, castForm_smul, castForm_castForm,
    castForm_castForm, castForm_castForm]
  have hcast_pot : (((-1 : ℤ) ^ formWordDeg pre : ℤ) : ℝ) = (-1 : ℝ) ^ formWordDeg pre := by
    norm_cast
  have hcast_neg : ((-((-1 : ℤ) ^ formWordDeg pre) : ℤ) : ℝ) = -((-1 : ℝ) ^ formWordDeg pre) := by
    rw [Int.cast_neg, hcast_pot]
  rw [hcast_pot, hcast_neg, smul_add, smul_add, smul_smul, smul_smul, hp2, hp1, one_smul,
    neg_one_smul, neg_smul]
  exact @ibp_add_cancel (SmoothForm I M A (formWordDeg (pre ++ [FormAtom.dw] ++ post))) _ _ _ _

/-- **Differential-form soundness of symbolic integration by parts**: if
`symbolicIBPAt L i j = some res`, then `\mathrm{Tr}(L)` equals the signed exterior derivative of
`\mathrm{Tr}(\mathrm{res.potentialTerm})` plus the traced evaluation of `res.correctionTerms`. -/
theorem evalFormWord_symbolicIBP (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    {L : List FormAtom} {i j : ℕ} {res : SymbolicIBPResult}
    (h : symbolicIBPAt L i j = some res)
    (hdeg : formWordDeg res.potentialTerm.2 + 1 = formWordDeg L :=
      formWordDeg_symbolicIBPAt h) :
    evalFormWord τ conn L =
      (res.potentialTerm.1 : ℝ) •
        castForm hdeg
          (mextDerivₗ I (formWordDeg res.potentialTerm.2)
            (evalFormWord τ conn res.potentialTerm.2)) +
      evalSignedWordList τ conn (formWordDeg L) res.correctionTerms := by
  rcases res with ⟨⟨sgn, pot⟩, corr⟩
  dsimp only [symbolicIBPAt, Option.map] at h
  rcases hsp : nthGroupDwSplit L i j with _ | ⟨pre, post⟩
  · simp only [hsp, reduceCtorEq] at h
  · simp only [hsp, Option.some.injEq] at h
    have hL : L = pre ++ [FormAtom.dw] ++ post := nthGroupDwSplit_sound hsp
    subst hL
    have hsgn : sgn = (-1 : ℤ) ^ formWordDeg pre :=
      (congrArg Prod.fst (congrArg SymbolicIBPResult.potentialTerm h)).symm
    have hpot : pot = pre ++ [FormAtom.w] ++ post :=
      (congrArg Prod.snd (congrArg SymbolicIBPResult.potentialTerm h)).symm
    have hcorr : corr = (symbolicIBP pre post).correctionTerms :=
      (congrArg SymbolicIBPResult.correctionTerms h).symm
    subst hsgn; subst hpot; subst hcorr
    exact evalFormWord_symbolicIBP_split τ conn pre post

end FormWordEval

/-! ### 3. Worked Symbolic IBP, Redundancy, Parity, and Signed-Shift Examples -/

noncomputable section Examples

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private theorem evalFormWord_ibp_four (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (d p : ℕ) {L pot L₁ L₂ L₃ L₄ : List FormAtom} {i j : ℕ} {s₁ s₂ s₃ s₄ : ℤ}
    (hibp : symbolicIBPAt L i j =
      some ⟨(1, pot), [(s₁, L₁), (s₂, L₂), (s₃, L₃), (s₄, L₄)]⟩)
    (hd : formWordDeg L = d) (hp : formWordDeg pot = p) (hpd : p + 1 = d)
    (h₁ : formWordDeg L₁ = d) (h₂ : formWordDeg L₂ = d)
    (h₃ : formWordDeg L₃ = d) (h₄ : formWordDeg L₄ = d) :
    castForm hd (evalFormWord τ conn L) =
      castForm hpd (mextDerivₗ I p (castForm hp (evalFormWord τ conn pot))) +
      ((s₁ : ℝ) • castForm h₁ (evalFormWord τ conn L₁) +
      ((s₂ : ℝ) • castForm h₂ (evalFormWord τ conn L₂) +
      ((s₃ : ℝ) • castForm h₃ (evalFormWord τ conn L₃) +
        (s₄ : ℝ) • castForm h₄ (evalFormWord τ conn L₄)))) := by
  subst hd; subst hp
  have h := evalFormWord_symbolicIBP τ conn hibp hpd
  dsimp only at h
  simp only [Int.cast_one, one_smul, evalSignedWordList_def, evalSignedRawList_cons,
    evalSignedRawList_nil, h₁, h₂, h₃, h₄, ↓reduceDIte, add_zero, trForm_add, trForm_smul,
    trForm_castForm, ← evalFormWord_def] at h
  exact h

/-- Sample `14`-form word `(dω) ∧ ω^2 ∧ (dω)^3 ∧ ω^4` illustrating `(2, 2)`-group splitting. -/
abbrev exampleWord212 : List FormAtom := [.dw, .w, .w, .dw, .dw, .dw, .w, .w, .w, .w]

/-- Locating the second `dω` inside the second contiguous `(dω)^3` group of `exampleWord212`
splits the word into `([.dw, .w, .w, .dw], [.dw, .w, .w, .w, .w])` with potential word
`(dω) ∧ ω^2 ∧ (dω) ∧ ω ∧ (dω) ∧ ω^4`. -/
theorem example_ibp_2_2_split :
    nthGroupDwSplit exampleWord212 2 2 =
      some ([.dw, .w, .w, .dw], [.dw, .w, .w, .w, .w]) ∧
    (symbolicIBP [.dw, .w, .w, .dw] [.dw, .w, .w, .w, .w]).potentialTerm =
      (1, [.dw, .w, .w, .dw, .w, .dw, .w, .w, .w, .w]) := by
  decide

/-- Differential-form integration-by-parts expansion of `exampleWord212` at `(2, 2)`. -/
theorem example_ibp_2_2_form (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    (evalFormWord τ conn exampleWord212 : SmoothForm I M ℝ 14) =
      mextDerivₗ I 13
        (evalFormWord τ conn [.dw, .w, .w, .dw, .w, .dw, .w, .w, .w, .w]) +
      evalSignedWordList τ conn 14
        (symbolicIBP [.dw, .w, .w, .dw] [.dw, .w, .w, .w, .w]).correctionTerms := by
  have hibp : symbolicIBPAt exampleWord212 2 2 =
      some ⟨(1, [.dw, .w, .w, .dw, .w, .dw, .w, .w, .w, .w]),
        (symbolicIBP [.dw, .w, .w, .dw] [.dw, .w, .w, .w, .w]).correctionTerms⟩ := by decide
  have h := evalFormWord_symbolicIBP τ conn hibp rfl
  simp only [Int.cast_one, one_smul] at h
  exact h

/-- Symbolic verification that applying IBP to `e₁ = (dω)^3 ∧ ω^4` at `(1, 3)` and to
`e₂ = (dω)^2 ∧ ω^2 ∧ (dω) ∧ ω^2` at `(2, 1)` produces the identical potential term
`(+1, (dω)^2 ∧ ω^5)` together with matching even (`e₁, e₂`) and odd (`o₁, o₂`) correction words. -/
theorem example_redundant_ibp_symbolic :
    let e₁ : List FormAtom := [.dw, .dw, .dw, .w, .w, .w, .w]
    let e₂ : List FormAtom := [.dw, .dw, .w, .w, .dw, .w, .w]
    let o₁ : List FormAtom := [.dw, .dw, .w, .dw, .w, .w, .w]
    let o₂ : List FormAtom := [.dw, .dw, .w, .w, .w, .dw, .w]
    let pot : List FormAtom := [.dw, .dw, .w, .w, .w, .w, .w]
    symbolicIBPAt e₁ 1 3 =
      some ⟨(1, pot), [(1, o₁), (-1, e₂), (1, o₂), (-1, [.dw, .dw, .w, .w, .w, .w, .dw])]⟩ ∧
    symbolicIBPAt e₂ 2 1 =
      some ⟨(1, pot), [(-1, e₁), (1, o₁), (1, o₂), (-1, [.dw, .dw, .w, .w, .w, .w, .dw])]⟩ ∧
    IsEvenFormWord e₁ ∧ IsEvenFormWord e₂ ∧ IsOddFormWord o₁ ∧ IsOddFormWord o₂ := by
  decide

/-- Differential-form verification that IBP on `(dω)^3 ∧ ω^4` at `(1, 3)` and IBP on
`(dω)^2 ∧ ω^2 ∧ (dω) ∧ ω^2` at `(2, 1)` yield the exact same traced identity
`2 Tr(e₁) + Tr(e₂) = d Tr((dω)^2 ∧ ω^5) + Tr(o₁) + Tr(o₂)`. -/
theorem example_redundant_ibp_form (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    let F₁ : SmoothForm I M ℝ 10 := evalFormWord τ conn [.dw, .dw, .dw, .w, .w, .w, .w]
    let F₂ : SmoothForm I M ℝ 10 := evalFormWord τ conn [.dw, .dw, .w, .w, .dw, .w, .w]
    let O₁ : SmoothForm I M ℝ 10 := evalFormWord τ conn [.dw, .dw, .w, .dw, .w, .w, .w]
    let O₂ : SmoothForm I M ℝ 10 := evalFormWord τ conn [.dw, .dw, .w, .w, .w, .dw, .w]
    let P : SmoothForm I M ℝ 9 := evalFormWord τ conn [.dw, .dw, .w, .w, .w, .w, .w]
    (F₁ = mextDerivₗ I 9 P + O₁ - F₂ + O₂ - F₁) ∧
    (F₂ = mextDerivₗ I 9 P - F₁ + O₁ + O₂ - F₁) ∧
    ((2 : ℝ) • F₁ + F₂ = mextDerivₗ I 9 P + O₁ + O₂) := by
  intro F₁ F₂ O₁ O₂ P
  let e₁ : List FormAtom := [.dw, .dw, .dw, .w, .w, .w, .w]
  let e₂ : List FormAtom := [.dw, .dw, .w, .w, .dw, .w, .w]
  let o₁ : List FormAtom := [.dw, .dw, .w, .dw, .w, .w, .w]
  let o₂ : List FormAtom := [.dw, .dw, .w, .w, .w, .dw, .w]
  let pot : List FormAtom := [.dw, .dw, .w, .w, .w, .w, .w]
  let C₁ : SmoothForm I M ℝ 10 := evalFormWord τ conn [.dw, .dw, .w, .w, .w, .w, .dw]
  have hcyc : C₁ = F₁ := by
    have h := evalFormWord_append_comm τ conn [.dw, .dw, .w, .w, .w, .w] [.dw]
    have hexp : (-1 : ℝ) ^ (formWordDeg [.dw, .dw, .w, .w, .w, .w] * formWordDeg [.dw]) = 1 := by
      norm_num [formWordDeg, FormAtom.deg]
    simp only [List.cons_append, List.nil_append, hexp, one_smul] at h
    exact h
  have hibp1 : symbolicIBPAt e₁ 1 3 =
      some ⟨(1, pot), [(1, o₁), (-1, e₂), (1, o₂), (-1, [.dw, .dw, .w, .w, .w, .w, .dw])]⟩ := by
    decide
  have h1 := evalFormWord_ibp_four τ conn 10 9 hibp1 rfl rfl rfl rfl rfl rfl rfl
  simp only [Int.cast_one, Int.cast_neg, one_smul, neg_one_smul] at h1
  have h1' : F₁ = mextDerivₗ I 9 P + (O₁ + (-F₂ + (O₂ + -F₁))) := by
    have h1a : F₁ = mextDerivₗ I 9 P + (O₁ + (-F₂ + (O₂ + -C₁))) := h1
    rw [hcyc] at h1a
    exact h1a
  have hibp2 : symbolicIBPAt e₂ 2 1 =
      some ⟨(1, pot), [(-1, e₁), (1, o₁), (1, o₂), (-1, [.dw, .dw, .w, .w, .w, .w, .dw])]⟩ := by
    decide
  have h2 := evalFormWord_ibp_four τ conn 10 9 hibp2 rfl rfl rfl rfl rfl rfl rfl
  simp only [Int.cast_one, Int.cast_neg, one_smul, neg_one_smul] at h2
  have h2' : F₂ = mextDerivₗ I 9 P + (-F₁ + (O₁ + (O₂ + -F₁))) := by
    have h2a : F₂ = mextDerivₗ I 9 P + (-F₁ + (O₁ + (O₂ + -C₁))) := h2
    rw [hcyc] at h2a
    exact h2a
  refine ⟨by nth_rw 1 [h1']; abel, by nth_rw 1 [h2']; abel, ?_⟩
  rw [two_smul]
  nth_rw 1 [h1']
  abel

/-- Signed cyclic shift example `10100 -> +00101`: shifting two `dω` factors across degree `4`
preserves the sign of `\mathrm{Tr}(ω ∧ dω ∧ ω ∧ (dω)^2)`. -/
theorem example_step3_10100 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    evalFormWord τ conn [.w, .dw, .w, .dw, .dw] =
      evalFormWord τ conn [.dw, .dw, .w, .dw, .w] := by
  have h := evalFormWord_append_comm τ conn [.w, .dw, .w] [.dw, .dw]
  have hexp : (-1 : ℝ) ^ (formWordDeg [.w, .dw, .w] * formWordDeg [.dw, .dw]) = 1 := by
    norm_num [formWordDeg, FormAtom.deg]
  simp only [List.cons_append, List.nil_append, hexp, one_smul] at h
  exact h

/-- Signed cyclic shift example `10111 -> -01111`: shifting a single `ω` factor across odd degree
`5` negates `\mathrm{Tr}(ω ∧ dω ∧ ω^3)`. -/
theorem example_step3_10111 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    evalFormWord τ conn [.w, .dw, .w, .w, .w] =
      -evalFormWord τ conn [.dw, .w, .w, .w, .w] := by
  have h := evalFormWord_append_comm τ conn [.w] [.dw, .w, .w, .w]
  have hexp : (-1 : ℝ) ^ (formWordDeg [.w] * formWordDeg [.dw, .w, .w, .w]) = -1 := by
    norm_num [formWordDeg, FormAtom.deg]
  simp only [List.cons_append, List.nil_append, hexp, neg_one_smul] at h
  exact h

/-- Mutual cancellation `\mathrm{Tr}(101110) + \mathrm{Tr}(111010) = 0` of the two odd `8`-form
words generated by symbolic IBP on `110110`, since cycling `ω ∧ dω` (degree `3`) past `ω^3 ∧ dω`
(degree `5`) introduces `(-1)^{3 \cdot 5} = -1`. -/
theorem example_step2_110110_odd_cancel (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    let OA : SmoothForm I M ℝ 8 := evalFormWord τ conn [.w, .dw, .w, .w, .w, .dw]
    let OB : SmoothForm I M ℝ 8 := evalFormWord τ conn [.w, .w, .w, .dw, .w, .dw]
    OA + OB = 0 := by
  intro OA OB
  have h := evalFormWord_append_comm τ conn [.w, .dw] [.w, .w, .w, .dw]
  have hexp : (-1 : ℝ) ^ (formWordDeg [.w, .dw] * formWordDeg [.w, .w, .w, .dw]) = -1 := by
    norm_num [formWordDeg, FormAtom.deg]
  simp only [List.cons_append, List.nil_append, hexp, neg_one_smul] at h
  have h' : OA = -OB := h
  rw [h', neg_add_cancel]

/-- Complete symbolic and differential-form analysis of `110110` (`ω^2 ∧ dω ∧ ω^2 ∧ dω`) at
`(1, 1)`: verifies parity of the four correction words (`011110` and `111100` even, `101110` and
`111010` odd), the graded Leibniz IBP expansion, and the traced display identity with subtracted
odd terms (using `example_step2_110110_odd_cancel`). -/
theorem example_step2_110110 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    let e_a : List FormAtom := [.dw, .w, .w, .w, .w, .dw]
    let o_a : List FormAtom := [.w, .dw, .w, .w, .w, .dw]
    let o_b : List FormAtom := [.w, .w, .w, .dw, .w, .dw]
    let e_b : List FormAtom := [.w, .w, .w, .w, .dw, .dw]
    let LHS : SmoothForm I M ℝ 8 := evalFormWord τ conn [.w, .w, .dw, .w, .w, .dw]
    let POT : SmoothForm I M ℝ 7 := evalFormWord τ conn [.w, .w, .w, .w, .w, .dw]
    let EA : SmoothForm I M ℝ 8 := evalFormWord τ conn e_a
    let OA : SmoothForm I M ℝ 8 := evalFormWord τ conn o_a
    let OB : SmoothForm I M ℝ 8 := evalFormWord τ conn o_b
    let EB : SmoothForm I M ℝ 8 := evalFormWord τ conn e_b
    IsEvenFormWord e_a ∧ IsOddFormWord o_a ∧ IsOddFormWord o_b ∧ IsEvenFormWord e_b ∧
    (LHS = mextDerivₗ I 7 POT - EA + OA + OB - EB) ∧
    (LHS = mextDerivₗ I 7 POT - EA - OA - OB - EB) := by
  intro e_a o_a o_b e_b LHS POT EA OA OB EB
  have hibp : symbolicIBPAt [.w, .w, .dw, .w, .w, .dw] 1 1 =
      some ⟨(1, [.w, .w, .w, .w, .w, .dw]), [(-1, e_a), (1, o_a), (1, o_b), (-1, e_b)]⟩ := by
    decide
  have h1 := evalFormWord_ibp_four τ conn 8 7 hibp rfl rfl rfl rfl rfl rfl rfl
  simp only [Int.cast_one, Int.cast_neg, one_smul, neg_one_smul] at h1
  have h1' : LHS = mextDerivₗ I 7 POT + (-EA + (OA + (OB + -EB))) := h1
  have hcancel : OA + OB = 0 := example_step2_110110_odd_cancel τ conn
  have hleib : LHS = mextDerivₗ I 7 POT - EA + OA + OB - EB := by rw [h1']; abel
  have hdisp : LHS = mextDerivₗ I 7 POT - EA - OA - OB - EB := by
    calc
      LHS = (mextDerivₗ I 7 POT - EA - EB) + (OA + OB) := by rw [hleib]; abel
      _ = (mextDerivₗ I 7 POT - EA - EB) - (OA + OB) := by rw [hcancel, add_zero, sub_zero]
      _ = _ := by abel
  exact ⟨by decide, by decide, by decide, by decide, hleib, hdisp⟩

end Examples

/-! ### 4. Sector Equation Counts `\widetilde{m}^{\{\bar{a}, n-a\}}` and Independent IBP Rank -/

/-- Maximum count
`\widetilde{m}^{\{\bar{a}, n-a\}} := a \cdot |S_{\mathrm{dist}}^{\{\bar{a}, n-a\}}|`
of symbolic IBP equations generated across all `dω` positions in `distinctPermSet n a`. -/
def tildeM (n a : ℕ) : ℕ := a * (distinctPermSet n a).card

/-- Definitional formula for `tildeM`. -/
theorem tildeM_def (n a : ℕ) : tildeM n a = a * (distinctPermSet n a).card := by rfl

/-- Computable counterpart of `tildeM` evaluated via `table1OrbitList`. -/
def tildeMComp (n a : ℕ) : ℕ := a * (table1OrbitList n a).length

/-- Definitional formula for `tildeMComp`. -/
theorem tildeMComp_def (n a : ℕ) : tildeMComp n a = a * (table1OrbitList n a).length := by rfl

/-- Agreement between `tildeM` and computable `tildeMComp`. -/
theorem tildeM_eq_tildeMComp (n a : ℕ) : tildeM n a = tildeMComp n a := by
  rw [tildeM_def, tildeMComp_def, distinctPermSet_card_eq_orbitCardMultiset_card,
    ← multiset_table1OrbitList_eq]
  simp

private def chooseBoolWords : ℕ → ℕ → List (List Bool)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, 0 => (chooseBoolWords n 0).map (true :: ·)
  | n + 1, a + 1 =>
    (chooseBoolWords n a).map (false :: ·) ++ (chooseBoolWords n (a + 1)).map (true :: ·)

private def lexLtBool : List Bool → List Bool → Bool
  | [], _ | _, [] => false
  | a :: as, b :: bs => if a == b then lexLtBool as bs else !a

private def minRotBool (l : List Bool) : List Bool :=
  (List.range l.length).foldl
    (fun best k ↦ let cand := l.rotate k; if lexLtBool cand best then cand else best) l

private def dedupPreserve {α : Type*} [BEq α] (xs : List α) : List α :=
  xs.foldl (fun acc x ↦ if acc.contains x then acc else acc ++ [x]) []

private def canonSectorBoolWords (n a : ℕ) : List (List Bool) :=
  dedupPreserve ((chooseBoolWords n a).map minRotBool)

private def lexLtAtom : List FormAtom → List FormAtom → Bool
  | [], _ | _, [] => false
  | a :: as, b :: bs =>
    if a == b then lexLtAtom as bs
    else match a, b with | .dw, .w => true | _, _ => false

private def minRotAtom (L : List FormAtom) : List FormAtom :=
  (List.range L.length).foldl
    (fun best k ↦ let cand := L.rotate k; if lexLtAtom cand best then cand else best) L

private def replaceEachDw : List FormAtom → List (List FormAtom)
  | [] => []
  | .dw :: L => (.w :: L) :: (replaceEachDw L).map (.dw :: ·)
  | .w :: L => (replaceEachDw L).map (.w :: ·)

/-- Deduplicated list of canonical cyclic `(2n - 1)`-form potential words generated by symbolic
integration by parts across all `dω` positions of `S_{\mathrm{dist}}^{\{\bar{a}, n-a\}}`. -/
def sectorPotentialOrbits (n a : ℕ) : List (List FormAtom) :=
  dedupPreserve
    (((canonSectorBoolWords n a).flatMap fun b ↦ replaceEachDw (duplicateBlocks b)).map minRotAtom)

private def rotSignAtom (w : List FormAtom) (k : ℕ) : ℤ :=
  if (formWordDeg (w.take k) * formWordDeg (w.drop k)) % 2 == 0 then 1 else -1

private def signedCanonAtom (w : List FormAtom) : Option (ℤ × List FormAtom) :=
  let ks := List.range w.length
  if ks.any (fun k ↦ w.rotate k == w && rotSignAtom w k == -1) then none
  else
    let m := minRotAtom w
    match ks.find? (fun k ↦ w.rotate k == m) with
    | some k => some (rotSignAtom w k, m)
    | none => some (1, w)

private def addSparseInt (key : List FormAtom) (c : ℤ) :
    List (List FormAtom × ℤ) → List (List FormAtom × ℤ)
  | [] => if c == 0 then [] else [(key, c)]
  | (k, v) :: rest =>
    if k == key then
      let v' := v + c
      if v' == 0 then rest else (k, v') :: rest
    else (k, v) :: addSparseInt key c rest

private def derivCanonicalRow (p : List FormAtom) : List (List FormAtom × ℤ) :=
  (derivWordTerms p).foldl
    (fun row (s, w) ↦
      match signedCanonAtom w with
      | none => row
      | some (sgn, m) => addSparseInt m (s * sgn) row) []

private def lookupSparseInt (key : List FormAtom) : List (List FormAtom × ℤ) → ℤ
  | [] => 0
  | (k, v) :: rest => if k == key then v else lookupSparseInt key rest

private def scaleSparseInt (s : ℤ) (row : List (List FormAtom × ℤ)) :
    List (List FormAtom × ℤ) :=
  if s == 0 then [] else row.map fun (k, v) ↦ (k, s * v)

private def elimPivotInt (pivVal c : ℤ) (piv row : List (List FormAtom × ℤ)) :
    List (List FormAtom × ℤ) :=
  piv.foldl (fun acc (k, v) ↦ addSparseInt k (-c * v) acc) (scaleSparseInt pivVal row)

private def intRowRankAux : ℕ → List (List (List FormAtom × ℤ)) → ℕ
  | 0, _ => 0
  | _, [] => 0
  | fuel + 1, row :: rest =>
    match row.find? (fun (_, v) ↦ v != 0) with
    | none => intRowRankAux fuel rest
    | some (pivKey, pivVal) =>
      let rest' := rest.map fun r ↦
        let c := lookupSparseInt pivKey r
        if c == 0 then r else elimPivotInt pivVal c row r
      1 + intRowRankAux fuel rest'

private def intRowRank (rows : List (List (List FormAtom × ℤ))) : ℕ :=
  intRowRankAux rows.length rows

/-- Number `m^{\{\bar{a}, n-a\}}` of linearly independent symbolic IBP equations in sector `(n, a)`
over signed cyclic `2n`-form classes, computed via exact fraction-free integer Gaussian
elimination. -/
def sectorIndepEqCount (n a : ℕ) : ℕ :=
  intRowRank ((sectorPotentialOrbits n a).map derivCanonicalRow)

/-- Number `\widetilde{m}^{\{\bar{a}, n-a\}} - m^{\{\bar{a}, n-a\}}` of redundant symbolic IBP
equations in sector `(n, a)`. -/
def sectorRedundantEqCount (n a : ℕ) : ℕ :=
  tildeM n a - sectorIndepEqCount n a

/-- Definitional formula for `sectorRedundantEqCount`. -/
theorem sectorRedundantEqCount_def (n a : ℕ) :
    sectorRedundantEqCount n a = tildeM n a - sectorIndepEqCount n a := by rfl

private theorem sectorStatsOfMultiset {n a sCard mTilde potLen mIndep red : ℕ} {ms : Multiset ℕ}
    (horb : orbitCardMultiset n a = ms)
    (hs : ms.card = sCard := by decide)
    (hm : a * sCard = mTilde := by decide)
    (hp : (sectorPotentialOrbits n a).length = potLen := by decide)
    (hi : sectorIndepEqCount n a = mIndep := by decide)
    (hr : mTilde - mIndep = red := by decide) :
    (distinctPermSet n a).card = sCard ∧ tildeM n a = mTilde ∧
      (sectorPotentialOrbits n a).length = potLen ∧
      sectorIndepEqCount n a = mIndep ∧ sectorRedundantEqCount n a = red := by
  have hcard : (distinctPermSet n a).card = sCard := by
    rw [distinctPermSet_card_eq_orbitCardMultiset_card, horb, hs]
  have htm : tildeM n a = mTilde := by rw [tildeM_def, hcard, hm]
  exact ⟨hcard, htm, hp, hi, by rw [sectorRedundantEqCount_def, htm, hi, hr]⟩

/-- Verification of `(distinctPermSet n a).card`, `tildeM n a`,
`(sectorPotentialOrbits n a).length`, `sectorIndepEqCount n a`, and `sectorRedundantEqCount n a`
across all 15 non-trivial sectors `1 ≤ a < n` for even dimensions `D = 4, 6, 8, 10, 12`
(`2 ≤ n ≤ 6`), including the `d^2 = 0` potential-orbit reductions in sectors `(5, 4)` (`3 -> 2`),
`(6, 4)` (`6 -> 5`), and `(6, 5)` (`4 -> 3`). -/
theorem table2_D4_to_D12 :
    -- D = 4 (n = 2)
    ((distinctPermSet 2 1).card = 1 ∧ tildeM 2 1 = 1 ∧
      (sectorPotentialOrbits 2 1).length = 1 ∧
      sectorIndepEqCount 2 1 = 1 ∧ sectorRedundantEqCount 2 1 = 0) ∧
    -- D = 6 (n = 3)
    ((distinctPermSet 3 1).card = 1 ∧ tildeM 3 1 = 1 ∧
      (sectorPotentialOrbits 3 1).length = 1 ∧
      sectorIndepEqCount 3 1 = 1 ∧ sectorRedundantEqCount 3 1 = 0) ∧
    ((distinctPermSet 3 2).card = 1 ∧ tildeM 3 2 = 2 ∧
      (sectorPotentialOrbits 3 2).length = 1 ∧
      sectorIndepEqCount 3 2 = 1 ∧ sectorRedundantEqCount 3 2 = 1) ∧
    -- D = 8 (n = 4)
    ((distinctPermSet 4 1).card = 1 ∧ tildeM 4 1 = 1 ∧
      (sectorPotentialOrbits 4 1).length = 1 ∧
      sectorIndepEqCount 4 1 = 1 ∧ sectorRedundantEqCount 4 1 = 0) ∧
    ((distinctPermSet 4 2).card = 2 ∧ tildeM 4 2 = 4 ∧
      (sectorPotentialOrbits 4 2).length = 1 ∧
      sectorIndepEqCount 4 2 = 1 ∧ sectorRedundantEqCount 4 2 = 3) ∧
    ((distinctPermSet 4 3).card = 1 ∧ tildeM 4 3 = 3 ∧
      (sectorPotentialOrbits 4 3).length = 2 ∧
      sectorIndepEqCount 4 3 = 2 ∧ sectorRedundantEqCount 4 3 = 1) ∧
    -- D = 10 (n = 5)
    ((distinctPermSet 5 1).card = 1 ∧ tildeM 5 1 = 1 ∧
      (sectorPotentialOrbits 5 1).length = 1 ∧
      sectorIndepEqCount 5 1 = 1 ∧ sectorRedundantEqCount 5 1 = 0) ∧
    ((distinctPermSet 5 2).card = 2 ∧ tildeM 5 2 = 4 ∧
      (sectorPotentialOrbits 5 2).length = 1 ∧
      sectorIndepEqCount 5 2 = 1 ∧ sectorRedundantEqCount 5 2 = 3) ∧
    ((distinctPermSet 5 3).card = 2 ∧ tildeM 5 3 = 6 ∧
      (sectorPotentialOrbits 5 3).length = 3 ∧
      sectorIndepEqCount 5 3 = 3 ∧ sectorRedundantEqCount 5 3 = 3) ∧
    ((distinctPermSet 5 4).card = 1 ∧ tildeM 5 4 = 4 ∧
      (sectorPotentialOrbits 5 4).length = 3 ∧
      sectorIndepEqCount 5 4 = 2 ∧ sectorRedundantEqCount 5 4 = 2) ∧
    -- D = 12 (n = 6)
    ((distinctPermSet 6 1).card = 1 ∧ tildeM 6 1 = 1 ∧
      (sectorPotentialOrbits 6 1).length = 1 ∧
      sectorIndepEqCount 6 1 = 1 ∧ sectorRedundantEqCount 6 1 = 0) ∧
    ((distinctPermSet 6 2).card = 3 ∧ tildeM 6 2 = 6 ∧
      (sectorPotentialOrbits 6 2).length = 1 ∧
      sectorIndepEqCount 6 2 = 1 ∧ sectorRedundantEqCount 6 2 = 5) ∧
    ((distinctPermSet 6 3).card = 4 ∧ tildeM 6 3 = 12 ∧
      (sectorPotentialOrbits 6 3).length = 4 ∧
      sectorIndepEqCount 6 3 = 4 ∧ sectorRedundantEqCount 6 3 = 8) ∧
    ((distinctPermSet 6 4).card = 3 ∧ tildeM 6 4 = 12 ∧
      (sectorPotentialOrbits 6 4).length = 6 ∧
      sectorIndepEqCount 6 4 = 5 ∧ sectorRedundantEqCount 6 4 = 7) ∧
    ((distinctPermSet 6 5).card = 1 ∧ tildeM 6 5 = 5 ∧
      (sectorPotentialOrbits 6 5).length = 4 ∧
      sectorIndepEqCount 6 5 = 3 ∧ sectorRedundantEqCount 6 5 = 2) := by
  rcases table1_D4 with ⟨_, h21, _⟩
  rcases table1_D6 with ⟨_, h31, h32, _⟩
  rcases table1_D8 with ⟨_, h41, h42, h43, _⟩
  rcases table1_D10 with ⟨_, h51, h52, h53, h54, _⟩
  rcases table1_D12 with ⟨_, h61, h62, h63, h64, h65, _⟩
  exact ⟨sectorStatsOfMultiset h21,
    sectorStatsOfMultiset h31, sectorStatsOfMultiset h32,
    sectorStatsOfMultiset h41, sectorStatsOfMultiset h42, sectorStatsOfMultiset h43,
    sectorStatsOfMultiset h51, sectorStatsOfMultiset h52,
    sectorStatsOfMultiset h53, sectorStatsOfMultiset h54,
    sectorStatsOfMultiset h61, sectorStatsOfMultiset h62, sectorStatsOfMultiset h63,
    sectorStatsOfMultiset h64, sectorStatsOfMultiset h65⟩

/-! ### 5. Nullspace-Elimination & Symbolic IBP Transgression Theorem -/

noncomputable section Transgression

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

private theorem castForm_finset_sum {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {k₁ k₂ : ℕ} (h : k₁ = k₂) {ι : Type*} (s : Finset ι) (f : ι → SmoothForm I M B k₁) :
    castForm h (∑ i ∈ s, f i) = ∑ i ∈ s, castForm h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Sector-wise symbolic IBP linear system and odd-term nullspace elimination data for sector
`(\bar{a}, n - a)`. -/
structure SectorIBPSystem (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    {n : ℕ} (hn : 1 ≤ n) (a : ℕ) where
  /-- Number `m^{\{\bar{a}, n-a\}}` of IBP equations in the sector system. -/
  m : ℕ
  /-- Number of odd `2n`-form basis elements appearing in the sector system. -/
  rOdd : ℕ
  /-- Column vector `u_{\mathrm{odd}}^{\{\bar{a}, n-a\}}` of odd `2n`-forms. -/
  uOdd : Fin rOdd → SmoothForm I M ℝ (2 * n)
  /-- Column vector `u_d^{\{\bar{a}, n-a\}}` of `(2n - 1)`-form potential terms. -/
  uDeriv : Fin m → SmoothForm I M ℝ (2 * n - 1)
  /-- Coefficient matrix `M_{\mathrm{even}}^{\{\bar{a}, n-a\}}` multiplying orbit-weighted even
  representatives `|[s]_{\mathrm{cyc}}|\, s`. -/
  mEven : Matrix (Fin m) (distinctPermSet n a) ℝ
  /-- Coefficient matrix `M_{\mathrm{odd}}^{\{\bar{a}, n-a\}}` multiplying `uOdd`. -/
  mOdd : Matrix (Fin m) (Fin rOdd) ℝ
  /-- Matrix IBP equation
  `M_{\mathrm{even}} u_{\mathrm{even}} = d u_d + M_{\mathrm{odd}} u_{\mathrm{odd}}`. -/
  matrix_eqn : ∀ i : Fin m,
    ∑ s : distinctPermSet n a,
      mEven i s • ((cycOrbitCard s.1 : ℝ) • evalBlockWord τ conn s.1) =
    castForm (show 2 * n - 1 + 1 = 2 * n by omega) (mextDerivₗ I (2 * n - 1) (uDeriv i)) +
      ∑ j : Fin rOdd, mOdd i j • uOdd j
  /-- Left-nullspace projection row vector `K^{\{\bar{a}, n-a\}}`. -/
  kVec : Fin m → ℝ
  /-- Nonzero sector normalization constant `k^{\{\bar{a}, n-a\}}`. -/
  kScale : ℝ
  /-- Non-vanishing of the sector normalization constant `kScale`. -/
  kScale_ne_zero : kScale ≠ 0
  /-- Left-nullspace annihilation `K M_{\mathrm{odd}} = 0` eliminating all odd terms. -/
  odd_annihilated : ∀ j : Fin rOdd, ∑ i : Fin m, kVec i * mOdd i j = 0
  /-- Uniform projection `K M_{\mathrm{even}} = k (1, \dots, 1)` onto the sector's even sum. -/
  even_projected : ∀ s : distinctPermSet n a, ∑ i : Fin m, kVec i * mEven i s = kScale

/-- Sector Chern-Simons `(2n - 1)`-form potential
`(k^{\{\bar{a}, n-a\}})^{-1} K^{\{\bar{a}, n-a\}} u_d^{\{\bar{a}, n-a\}}`. -/
def SectorIBPSystem.potential {τ : CyclicTrace A} {conn : SmoothForm I M A 1}
    {n : ℕ} {hn : 1 ≤ n} {a : ℕ} (S : SectorIBPSystem τ conn hn a) :
    SmoothForm I M ℝ (2 * n - 1) :=
  S.kScale⁻¹ • ∑ i : Fin S.m, S.kVec i • S.uDeriv i

/-- Definitional formula for `SectorIBPSystem.potential`. -/
theorem SectorIBPSystem.potential_def {τ : CyclicTrace A} {conn : SmoothForm I M A 1}
    {n : ℕ} {hn : 1 ≤ n} {a : ℕ} (S : SectorIBPSystem τ conn hn a) :
    S.potential = S.kScale⁻¹ • ∑ i : Fin S.m, S.kVec i • S.uDeriv i := by rfl

/-- Odd-term elimination identity `K M_{\mathrm{even}} u_{\mathrm{even}} = d(K u_d)`. -/
theorem SectorIBPSystem.odd_eliminated {τ : CyclicTrace A} {conn : SmoothForm I M A 1}
    {n : ℕ} {hn : 1 ≤ n} {a : ℕ} (S : SectorIBPSystem τ conn hn a) :
    ∑ s ∈ distinctPermSet n a, (S.kScale * (cycOrbitCard s : ℝ)) • evalBlockWord τ conn s =
      castForm (show 2 * n - 1 + 1 = 2 * n by omega)
        (mextDerivₗ I (2 * n - 1) (∑ i : Fin S.m, S.kVec i • S.uDeriv i)) := by
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin S.m)) = Finset.univ)
    fun i _ ↦ congrArg (S.kVec i • ·) (S.matrix_eqn i)
  simp only [Finset.smul_sum, smul_add, smul_smul] at hsum
  rw [Finset.sum_comm] at hsum
  have heven : ∑ y : distinctPermSet n a, ∑ x : Fin S.m,
      (S.kVec x * (S.mEven x y * (cycOrbitCard y.1 : ℝ))) • evalBlockWord τ conn y.1 =
      ∑ s ∈ distinctPermSet n a, (S.kScale * (cycOrbitCard s : ℝ)) • evalBlockWord τ conn s := by
    rw [← Finset.sum_coe_sort (distinctPermSet n a)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp_rw [← mul_assoc]; rw [← Finset.sum_smul, ← Finset.sum_mul, S.even_projected s]
  have hodd : ∑ i : Fin S.m, ∑ j : Fin S.rOdd, (S.kVec i * S.mOdd i j) • S.uOdd j = 0 := by
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_smul, S.odd_annihilated j, zero_smul]
  simp_rw [← castForm_smul] at hsum
  rw [Finset.sum_add_distrib, hodd, add_zero, heven, ← castForm_finset_sum] at hsum
  rw [map_sum]; simp_rw [map_smul]; exact hsum

/-- Sector transgression identity: the exterior derivative of `S.potential` recovers the orbit-sum
contribution `\sum_{s \in S_{\mathrm{dist}}} |[s]_{\mathrm{cyc}}|\, \mathrm{eval}(s)`. -/
theorem SectorIBPSystem.sector_transgression {τ : CyclicTrace A} {conn : SmoothForm I M A 1}
    {n : ℕ} {hn : 1 ≤ n} {a : ℕ} (S : SectorIBPSystem τ conn hn a) :
    castForm (show 2 * n - 1 + 1 = 2 * n by omega) (mextDerivₗ I (2 * n - 1) S.potential) =
      ∑ s ∈ distinctPermSet n a, (cycOrbitCard s : ℝ) • evalBlockWord τ conn s := by
  rw [SectorIBPSystem.potential_def, map_smul, castForm_smul, ← S.odd_eliminated, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ S.kScale_ne_zero, one_mul]

/-- Higher-dimensional Chern-Simons `(2n - 1)`-form potential `\mathcal{K}_{2n-1}` assembled by
summing the sector potentials over `1 ≤ a ≤ n`. -/
def csPotentialFromSectors {τ : CyclicTrace A} {conn : SmoothForm I M A 1}
    {n : ℕ} (hn : 1 ≤ n) (sys : ∀ a ∈ Finset.Icc 1 n, SectorIBPSystem τ conn hn a) :
    SmoothForm I M ℝ (2 * n - 1) :=
  ∑ a ∈ (Finset.Icc 1 n).attach, (sys a.1 a.2).potential

/-- Definitional formula for `csPotentialFromSectors`. -/
theorem csPotentialFromSectors_def {τ : CyclicTrace A} {conn : SmoothForm I M A 1}
    {n : ℕ} (hn : 1 ≤ n) (sys : ∀ a ∈ Finset.Icc 1 n, SectorIBPSystem τ conn hn a) :
    csPotentialFromSectors hn sys = ∑ a ∈ (Finset.Icc 1 n).attach, (sys a.1 a.2).potential := by
  rfl

/-- **Symbolic IBP Transgression Theorem**: for any `n ≥ 1`, summing sector nullspace-eliminated
Chern-Simons potentials over `1 ≤ a ≤ n` satisfies `d\mathcal{K}_{2n-1} = \mathcal{P}_{2n}`. -/
theorem symbolicIBP_transgression {τ : CyclicTrace A} {conn : SmoothForm I M A 1}
    {n : ℕ} (hn : 1 ≤ n) (sys : ∀ a ∈ Finset.Icc 1 n, SectorIBPSystem τ conn hn a) :
    castForm (show 2 * n - 1 + 1 = 2 * n by omega)
      (mextDerivₗ I (2 * n - 1) (csPotentialFromSectors hn sys)) =
      pontryaginDensity τ conn n := by
  rw [csPotentialFromSectors_def, map_sum, castForm_finset_sum,
    pontryaginDensity_eq_orbitSum τ conn hn, ← Finset.sum_attach (Finset.Icc 1 n)]
  exact Finset.sum_congr rfl fun a _ ↦ (sys a.1 a.2).sector_transgression

end Transgression

end Papers.arxiv_2505_07461
