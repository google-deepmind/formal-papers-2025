module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Legault, Filipe Cabral, Xu Andy Sun,
   "Bus Fleet Electrification Planning Through Logic-Based Benders Decomposition and Restriction
   Heuristics", arXiv:2508.05863, https://arxiv.org/abs/2508.05863v3. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Papers.arxiv_2508_05863.Model

/-!
# Compact Operational Index Types and Vector Conversions for BFEP

Defines the variable and constraint index types and vector conversion maps for the compact
matrix-vector operational reformulation (3) from Section 3.3 of Legault, Cabral, and Sun
(`arXiv:2508.05863v3`).

## Main declarations

- `OpVarIdx`, `OpLinkRow`, `OpRouteRow`, `OpTotalRow`, `OpTotalCol`.
- `OperationalVars.routeVec`, `operationalVarsOfTotalVec`.

## Source correspondence

- `main_revision_arxiv.tex:338-350`: compact matrix-vector
  operational variable and row index types.
-/

public section

namespace Papers.arxiv_2508_05863

section CompactIndices

/-- Variable index type for route `r` operational decisions `y_{pr}` in compact form (3),
matching `(w, v, z, \widetilde{w}, \widehat{w})`. -/
inductive OpVarIdx (B I J K : Type*) (cap : B → ℕ) (T : ℕ) : Type _
  | w (b : B) (s : Fin (cap b)) (t : ZMod T)
  | v (b : B) (s : Fin (cap b + 1)) (t : ZMod T)
  | z (b : B) (i : I) (k : K) (s : Fin (cap b)) (t : ZMod T)
  | wTilde (j : J) (t : ZMod T)
  | wHat (t : ZMod T)
  deriving DecidableEq

/-- Fintype instance for `OpVarIdx` when `[NeZero T]` and constituent index types are finite. -/
scoped instance instFintypeOpVarIdx (B I J K : Type*) [Fintype B] [Fintype I] [Fintype J]
    [Fintype K] (cap : B → ℕ) (T : ℕ) [NeZero T] : Fintype (OpVarIdx B I J K cap T) :=
  Fintype.ofEquiv
    ((Σ b : B, Fin (cap b) × ZMod T) ⊕
     (Σ b : B, Fin (cap b + 1) × ZMod T) ⊕
     (Σ b : B, I × K × Fin (cap b) × ZMod T) ⊕
     (J × ZMod T) ⊕
     ZMod T)
    { toFun := fun
        | .inl ⟨b, s, t⟩ => .w b s t
        | .inr (.inl ⟨b, s, t⟩) => .v b s t
        | .inr (.inr (.inl ⟨b, i, k, s, t⟩)) => .z b i k s t
        | .inr (.inr (.inr (.inl ⟨j, t⟩))) => .wTilde j t
        | .inr (.inr (.inr (.inr t))) => .wHat t
      invFun := fun
        | .w b s t => .inl ⟨b, s, t⟩
        | .v b s t => .inr (.inl ⟨b, s, t⟩)
        | .z b i k s t => .inr (.inr (.inl ⟨b, i, k, s, t⟩))
        | .wTilde j t => .inr (.inr (.inr (.inl ⟨j, t⟩)))
        | .wHat t => .inr (.inr (.inr (.inr t)))
      left_inv := by rintro (⟨b, s, t⟩ | ⟨b, s, t⟩ | ⟨b, i, k, s, t⟩ | ⟨j, t⟩ | t) <;> rfl
      right_inv := by rintro (⟨b, s, t⟩ | ⟨b, s, t⟩ | ⟨b, i, k, s, t⟩ | ⟨j, t⟩ | t) <;> rfl }

/-- Row index type for linking constraints (3b) across depots `(i, k, t)` and terminals
`(j, t)`. -/
inductive OpLinkRow (I J K : Type*) (T : ℕ) : Type _
  | depotCap (i : I) (k : K) (t : ZMod T)
  | termCap (j : J) (t : ZMod T)
  deriving DecidableEq

/-- `Fintype` instance for `OpLinkRow`. -/
scoped instance instFintypeOpLinkRow (I J K : Type*) [Fintype I] [Fintype J] [Fintype K]
    (T : ℕ) [NeZero T] : Fintype (OpLinkRow I J K T) :=
  Fintype.ofEquiv ((I × K × ZMod T) ⊕ (J × ZMod T))
    { toFun := fun
        | .inl ⟨i, k, t⟩ => .depotCap i k t
        | .inr ⟨j, t⟩ => .termCap j t
      invFun := fun
        | .depotCap i k t => .inl ⟨i, k, t⟩
        | .termCap j t => .inr ⟨j, t⟩
      left_inv := by rintro (⟨i, k, t⟩ | ⟨j, t⟩) <;> rfl
      right_inv := by rintro (⟨i, k, t⟩ | ⟨j, t⟩) <;> rfl }

/-- Row index type for route-separable constraints (3c) of route `r`, encoding both `≤`
inequalities and both directions (`+`/`-`) of flow conservation equalities. -/
inductive OpRouteRow (B J : Type*) (cap : B → ℕ) (T : ℕ) : Type _
  | demand (t : ZMod T)
  | flowFullPos (b : B) (t : ZMod T)
  | flowFullNeg (b : B) (t : ZMod T)
  | flowMidPos (b : B) (s : Fin (cap b)) (t : ZMod T)
  | flowMidNeg (b : B) (s : Fin (cap b)) (t : ZMod T)
  | flowEmptyPos (b : B) (t : ZMod T)
  | flowEmptyNeg (b : B) (t : ZMod T)
  | depotFleet (b : B)
  | onRouteFleet (t : ZMod T)
  | convFleet (t : ZMod T)
  | unusedTermPos (j : J) (t : ZMod T)
  | unusedTermNeg (j : J) (t : ZMod T)
  deriving DecidableEq

/-- `Fintype` instance for `OpRouteRow`. -/
scoped instance instFintypeOpRouteRow (B J : Type*) [Fintype B] [Fintype J] (cap : B → ℕ)
    (T : ℕ) [NeZero T] : Fintype (OpRouteRow B J cap T) :=
  Fintype.ofEquiv
    (ZMod T ⊕
     (B × ZMod T) ⊕ (B × ZMod T) ⊕
     (Σ b : B, Fin (cap b) × ZMod T) ⊕ (Σ b : B, Fin (cap b) × ZMod T) ⊕
     (B × ZMod T) ⊕ (B × ZMod T) ⊕
     B ⊕ ZMod T ⊕ ZMod T ⊕
     (J × ZMod T) ⊕ (J × ZMod T))
    { toFun := fun
        | .inl t => .demand t
        | .inr (.inl ⟨b, t⟩) => .flowFullPos b t
        | .inr (.inr (.inl ⟨b, t⟩)) => .flowFullNeg b t
        | .inr (.inr (.inr (.inl ⟨b, s, t⟩))) => .flowMidPos b s t
        | .inr (.inr (.inr (.inr (.inl ⟨b, s, t⟩)))) => .flowMidNeg b s t
        | .inr (.inr (.inr (.inr (.inr (.inl ⟨b, t⟩))))) => .flowEmptyPos b t
        | .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, t⟩)))))) => .flowEmptyNeg b t
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl b))))))) => .depotFleet b
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl t)))))))) => .onRouteFleet t
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl t))))))))) => .convFleet t
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, t⟩)))))))))) =>
            .unusedTermPos j t
        | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨j, t⟩)))))))))) =>
            .unusedTermNeg j t
      invFun := fun
        | .demand t => .inl t
        | .flowFullPos b t => .inr (.inl ⟨b, t⟩)
        | .flowFullNeg b t => .inr (.inr (.inl ⟨b, t⟩))
        | .flowMidPos b s t => .inr (.inr (.inr (.inl ⟨b, s, t⟩)))
        | .flowMidNeg b s t => .inr (.inr (.inr (.inr (.inl ⟨b, s, t⟩))))
        | .flowEmptyPos b t => .inr (.inr (.inr (.inr (.inr (.inl ⟨b, t⟩)))))
        | .flowEmptyNeg b t => .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨b, t⟩))))))
        | .depotFleet b => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl b)))))))
        | .onRouteFleet t => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl t))))))))
        | .convFleet t => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl t)))))))))
        | .unusedTermPos j t =>
            .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨j, t⟩))))))))))
        | .unusedTermNeg j t =>
            .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨j, t⟩))))))))))
      left_inv := by
        rintro (t | ⟨b, t⟩ | ⟨b, t⟩ | ⟨b, s, t⟩ | ⟨b, s, t⟩ | ⟨b, t⟩ | ⟨b, t⟩ | b | t | t |
          ⟨j, t⟩ | ⟨j, t⟩) <;> rfl
      right_inv := by
        rintro (t | ⟨b, t⟩ | ⟨b, t⟩ | ⟨b, s, t⟩ | ⟨b, s, t⟩ | ⟨b, t⟩ | ⟨b, t⟩ | b | t | t |
          ⟨j, t⟩ | ⟨j, t⟩) <;> rfl }

/-- Combined row index for all operational constraints `(3b)–(3c)` in `≥` standard inequality form
for `LinearProgramming.IsIneqPrimalFeasible (-M) (-rhs) y` (`-M * y ≥ -rhs`). -/
abbrev OpTotalRow (R B I J K : Type*) (cap : B → ℕ) (T : ℕ) : Type _ :=
  OpLinkRow I J K T ⊕ (R × OpRouteRow B J cap T)

/-- Combined variable index `(r, v)` across all routes `r : R`. -/
abbrev OpTotalCol (R B I J K : Type*) (cap : B → ℕ) (T : ℕ) : Type _ :=
  R × OpVarIdx B I J K cap T

end CompactIndices

section VectorConversions

variable {R B I J K : Type*} [Fintype R] [Fintype B] [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq R] [DecidableEq B] [DecidableEq I] [DecidableEq J] [DecidableEq K]
  (inst : BFEPInstance R B I J K)

/-- Extracts the route-`r` decision vector `y_{pr}` from `OperationalVars`. -/
def OperationalVars.routeVec
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ)
    (r : R) : OpVarIdx B I J K inst.batteryCap inst.numIntervals → ℝ
  | .w b s t => y.w r b s t
  | .v b s t => y.v r b s t
  | .z b i k s t => y.z r b i k s t
  | .wTilde j t => y.wTilde r j t
  | .wHat t => y.wHat r t

@[simp] lemma OperationalVars.routeVec_w
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ)
    (r : R) (b : B) (s : Fin (inst.batteryCap b)) (t : ZMod inst.numIntervals) :
    y.routeVec inst r (.w b s t) = y.w r b s t := by rfl

@[simp] lemma OperationalVars.routeVec_v
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ)
    (r : R) (b : B) (s : Fin (inst.batteryCap b + 1)) (t : ZMod inst.numIntervals) :
    y.routeVec inst r (.v b s t) = y.v r b s t := by rfl

@[simp] lemma OperationalVars.routeVec_z
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ)
    (r : R) (b : B) (i : I) (k : K) (s : Fin (inst.batteryCap b)) (t : ZMod inst.numIntervals) :
    y.routeVec inst r (.z b i k s t) = y.z r b i k s t := by rfl

@[simp] lemma OperationalVars.routeVec_wTilde
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ)
    (r : R) (j : J) (t : ZMod inst.numIntervals) :
    y.routeVec inst r (.wTilde j t) = y.wTilde r j t := by rfl

@[simp] lemma OperationalVars.routeVec_wHat
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ)
    (r : R) (t : ZMod inst.numIntervals) :
    y.routeVec inst r (.wHat t) = y.wHat r t := by rfl

/-- Reconstructs `OperationalVars` from a combined vector `OpTotalCol → ℝ`. -/
def operationalVarsOfTotalVec
    (vec : OpTotalCol R B I J K inst.batteryCap inst.numIntervals → ℝ) :
    OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ where
  w r b s t := vec (r, .w b s t)
  v r b s t := vec (r, .v b s t)
  z r b i k s t := vec (r, .z b i k s t)
  wTilde r j t := vec (r, .wTilde j t)
  wHat r t := vec (r, .wHat t)

@[simp] lemma operationalVarsOfTotalVec_routeVec
    (y : OperationalVars R B I J K inst.batteryCap inst.numIntervals ℝ) :
    operationalVarsOfTotalVec inst (fun ⟨r, idx⟩ ↦ y.routeVec inst r idx) = y := by
  cases y; ext r b s t <;> rfl

@[simp] lemma operationalVarsOfTotalVec_routeVec_apply
    (vec : OpTotalCol R B I J K inst.batteryCap inst.numIntervals → ℝ) (r : R)
    (idx : OpVarIdx B I J K inst.batteryCap inst.numIntervals) :
    (operationalVarsOfTotalVec inst vec).routeVec inst r idx = vec (r, idx) := by
  cases idx <;> rfl

end VectorConversions

end Papers.arxiv_2508_05863
