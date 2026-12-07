module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Benzmüller, "Faithful Logic
   Embeddings in HOL -- Deep and Shallow", arXiv:2502.19311 (v3),
   https://arxiv.org/abs/2502.19311. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19311.CubeLogics

/-!
# Modal Logic Cube Test Formulas $F_1$–$F_{10}$ and Positive Validity Theorems

Formalization of the ten modal logic cube benchmark formulas $F_1$–$F_{10}$ across minimal shallow,
maximal shallow, and deep embeddings, their cross-embedding semantic bridges, and all positive
validity proofs in the modal cube (`fig:experimentresults`, Section 8 and Appendix
`*_further_tests_{1,2}*.thy`) from Christoph Benzmüller, *Faithful Logic Embeddings in HOL --
Deep and Shallow* (`arXiv:2502.19311v3`), under standard Lean axioms.

## Main declarations

- `F1m`–`F10m`, `F1s`–`F10s`, `F1d`–`F10d`: the ten cube test formulas across all three
  embeddings.
- `evalCubeFormulaMin`, `evalCubeFormulaMax`, `evalCubeFormulaDeep`, `cubeFormulaHoldsIn`:
  indexed test formulas (`i : Fin 10`) and the weakest-logic classification table.
- `evalCubeFormulaMax_const_iff_min`, `relativeTruthD_evalCubeFormulaDeep_iff_min`,
  `relativeTruthD_evalCubeFormulaDeep_iff_max`: cross-embedding evaluation bridges.
- `holds_F1_max`–`holds_F10_max`, `holds_F1_min`–`holds_F10_min`,
  `holds_F1_deep`–`holds_F10_deep`, and indexed `holds_evalCubeFormula{Max,Min,Deep}`: positive
  soundness proofs on the modal logic cube.
-/

public section

namespace Papers.arxiv_2502_19311

universe u v

/-! ### The ten modal cube test formulas $F_1$–$F_{10}$ across all embeddings -/

section CubeFormulas

variable {S : Type u} {w : Type v}

@[elab_as_elim]
private lemma fin10_elim {P : Fin 10 → Prop} (i : Fin 10)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) : P i := by
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, hn⟩ <;>
    first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 |
      exact h7 | exact h8 | exact h9 | exact absurd hn (by omega)

/-- Minimal shallow $F_1 := \Diamond^m\Diamond^m\varphi \supset^m \Diamond^m\varphi$. -/
def F1m (R : w → w → Prop) (φ : MinShallowFormula w) : MinShallowFormula w :=
  impM (diaM R (diaM R φ)) (diaM R φ)
/-- Definitional expansion of `F1m`. -/
lemma F1m_def (R : w → w → Prop) (φ : MinShallowFormula w) :
    F1m R φ = impM (diaM R (diaM R φ)) (diaM R φ) := by rfl
/-- Evaluation of `F1m` at world `x`. -/
@[simp, grind =] theorem F1m_apply {R : w → w → Prop} {φ : MinShallowFormula w} {x : w} :
    F1m R φ x ↔ (∃ v, R x v ∧ ∃ u, R v u ∧ φ u) → ∃ v, R x v ∧ φ v := by
  rw [F1m_def, impM_apply, diaM_apply]; simp only [diaM_apply]

/-- Minimal shallow $F_2 := \Diamond^m\Box^m\varphi \supset^m \Box^m\Diamond^m\varphi$. -/
def F2m (R : w → w → Prop) (φ : MinShallowFormula w) : MinShallowFormula w :=
  impM (diaM R (boxM R φ)) (boxM R (diaM R φ))
/-- Definitional expansion of `F2m`. -/
lemma F2m_def (R : w → w → Prop) (φ : MinShallowFormula w) :
    F2m R φ = impM (diaM R (boxM R φ)) (boxM R (diaM R φ)) := by rfl
/-- Evaluation of `F2m` at world `x`. -/
@[simp, grind =] theorem F2m_apply {R : w → w → Prop} {φ : MinShallowFormula w} {x : w} :
    F2m R φ x ↔ (∃ u, R x u ∧ ∀ t, R u t → φ t) → ∀ v, R x v → ∃ t, R v t ∧ φ t := by
  rw [F2m_def, impM_apply, diaM_apply, boxM_apply]; simp only [boxM_apply, diaM_apply]

/-- Minimal shallow $F_3 := \Diamond^m\Box^m\varphi \supset^m \Box^m\varphi$. -/
def F3m (R : w → w → Prop) (φ : MinShallowFormula w) : MinShallowFormula w :=
  impM (diaM R (boxM R φ)) (boxM R φ)
/-- Definitional expansion of `F3m`. -/
lemma F3m_def (R : w → w → Prop) (φ : MinShallowFormula w) :
    F3m R φ = impM (diaM R (boxM R φ)) (boxM R φ) := by rfl
/-- Evaluation of `F3m` at world `x`. -/
@[simp, grind =] theorem F3m_apply {R : w → w → Prop} {φ : MinShallowFormula w} {x : w} :
    F3m R φ x ↔ (∃ u, R x u ∧ ∀ t, R u t → φ t) → ∀ v, R x v → φ v := by
  rw [F3m_def, impM_apply, diaM_apply, boxM_apply]; simp only [boxM_apply]

/-- Minimal shallow $F_4$:
$\Box^m\Diamond^m\Box^m\Diamond^m\varphi \supset^m \Box^m\Diamond^m\varphi$. -/
def F4m (R : w → w → Prop) (φ : MinShallowFormula w) : MinShallowFormula w :=
  impM (boxM R (diaM R (boxM R (diaM R φ)))) (boxM R (diaM R φ))
/-- Definitional expansion of `F4m`. -/
lemma F4m_def (R : w → w → Prop) (φ : MinShallowFormula w) :
    F4m R φ = impM (boxM R (diaM R (boxM R (diaM R φ)))) (boxM R (diaM R φ)) := by rfl
/-- Evaluation of `F4m` at world `x`. -/
@[simp, grind =] theorem F4m_apply {R : w → w → Prop} {φ : MinShallowFormula w} {x : w} :
    F4m R φ x ↔
      (∀ v, R x v → ∃ z, R v z ∧ ∀ u, R z u → ∃ t, R u t ∧ φ t) →
      ∀ v, R x v → ∃ t, R v t ∧ φ t := by
  rw [F4m_def, impM_apply, boxM_apply, boxM_apply]; simp only [diaM_apply, boxM_apply]

/-- Minimal shallow $F_5$:
$\Diamond^m(\varphi \land^m \Diamond^m\psi) \supset^m (\Diamond^m\varphi \land^m \Diamond^m\psi)$.
-/
def F5m (R : w → w → Prop) (φ ψ : MinShallowFormula w) : MinShallowFormula w :=
  impM (diaM R (andM φ (diaM R ψ))) (andM (diaM R φ) (diaM R ψ))
/-- Definitional expansion of `F5m`. -/
lemma F5m_def (R : w → w → Prop) (φ ψ : MinShallowFormula w) :
    F5m R φ ψ = impM (diaM R (andM φ (diaM R ψ))) (andM (diaM R φ) (diaM R ψ)) := by rfl
/-- Evaluation of `F5m` at world `x`. -/
@[simp, grind =] theorem F5m_apply {R : w → w → Prop} {φ ψ : MinShallowFormula w} {x : w} :
    F5m R φ ψ x ↔
      (∃ v, R x v ∧ φ v ∧ ∃ u, R v u ∧ ψ u) → (∃ v, R x v ∧ φ v) ∧ (∃ u, R x u ∧ ψ u) := by
  rw [F5m_def, impM_apply, diaM_apply, andM_apply]; simp only [andM_apply, diaM_apply]

/-- Minimal shallow $F_6$:
$(\Box^m(\varphi \supset^m \psi) \land^m \Diamond^m\Box^m\neg^m\psi)
\supset^m \neg^m\Diamond^m\psi$. -/
def F6m (R : w → w → Prop) (φ ψ : MinShallowFormula w) : MinShallowFormula w :=
  impM (andM (boxM R (impM φ ψ)) (diaM R (boxM R (negM ψ)))) (negM (diaM R ψ))
/-- Definitional expansion of `F6m`. -/
lemma F6m_def (R : w → w → Prop) (φ ψ : MinShallowFormula w) :
    F6m R φ ψ =
      impM (andM (boxM R (impM φ ψ)) (diaM R (boxM R (negM ψ)))) (negM (diaM R ψ)) := by rfl
/-- Evaluation of `F6m` at world `x`. -/
@[simp, grind =] theorem F6m_apply {R : w → w → Prop} {φ ψ : MinShallowFormula w} {x : w} :
    F6m R φ ψ x ↔
      ((∀ v, R x v → φ v → ψ v) ∧ ∃ u, R x u ∧ ∀ t, R u t → ¬ ψ t) → ¬ ∃ v, R x v ∧ ψ v := by
  rw [F6m_def, impM_apply, andM_apply, negM_apply]
  simp only [boxM_apply, impM_apply, diaM_apply, negM_apply]

/-- Minimal shallow $F_7 := \Diamond^m\varphi \supset^m \Box^m(\varphi \lor^m \Diamond^m\varphi)$.
-/
def F7m (R : w → w → Prop) (φ : MinShallowFormula w) : MinShallowFormula w :=
  impM (diaM R φ) (boxM R (orM φ (diaM R φ)))
/-- Definitional expansion of `F7m`. -/
lemma F7m_def (R : w → w → Prop) (φ : MinShallowFormula w) :
    F7m R φ = impM (diaM R φ) (boxM R (orM φ (diaM R φ))) := by rfl
/-- Evaluation of `F7m` at world `x`. -/
@[simp, grind =] theorem F7m_apply {R : w → w → Prop} {φ : MinShallowFormula w} {x : w} :
    F7m R φ x ↔ (∃ u, R x u ∧ φ u) → ∀ v, R x v → φ v ∨ ∃ t, R v t ∧ φ t := by
  rw [F7m_def, impM_apply, diaM_apply, boxM_apply]; simp only [orM_apply, diaM_apply]

/-- Minimal shallow $F_8$:
$\Diamond^m\Box^m\varphi \supset^m (\varphi \lor^m \Diamond^m\varphi)$. -/
def F8m (R : w → w → Prop) (φ : MinShallowFormula w) : MinShallowFormula w :=
  impM (diaM R (boxM R φ)) (orM φ (diaM R φ))
/-- Definitional expansion of `F8m`. -/
lemma F8m_def (R : w → w → Prop) (φ : MinShallowFormula w) :
    F8m R φ = impM (diaM R (boxM R φ)) (orM φ (diaM R φ)) := by rfl
/-- Evaluation of `F8m` at world `x`. -/
@[simp, grind =] theorem F8m_apply {R : w → w → Prop} {φ : MinShallowFormula w} {x : w} :
    F8m R φ x ↔ (∃ u, R x u ∧ ∀ t, R u t → φ t) → φ x ∨ ∃ v, R x v ∧ φ v := by
  rw [F8m_def, impM_apply, diaM_apply, orM_apply]; simp only [boxM_apply, diaM_apply]

/-- Minimal shallow $F_9$:
$(\Box^m\Diamond^m\varphi \land^m \Box^m\Diamond^m\neg^m\varphi) \supset^m
\Diamond^m\Diamond^m\varphi$. -/
def F9m (R : w → w → Prop) (φ : MinShallowFormula w) : MinShallowFormula w :=
  impM (andM (boxM R (diaM R φ)) (boxM R (diaM R (negM φ)))) (diaM R (diaM R φ))
/-- Definitional expansion of `F9m`. -/
lemma F9m_def (R : w → w → Prop) (φ : MinShallowFormula w) :
    F9m R φ =
      impM (andM (boxM R (diaM R φ)) (boxM R (diaM R (negM φ)))) (diaM R (diaM R φ)) := by rfl
/-- Evaluation of `F9m` at world `x`. -/
@[simp, grind =] theorem F9m_apply {R : w → w → Prop} {φ : MinShallowFormula w} {x : w} :
    F9m R φ x ↔
      ((∀ v, R x v → ∃ u, R v u ∧ φ u) ∧ (∀ v, R x v → ∃ u, R v u ∧ ¬ φ u)) →
      ∃ v, R x v ∧ ∃ u, R v u ∧ φ u := by
  rw [F9m_def, impM_apply, andM_apply, diaM_apply]; simp only [boxM_apply, diaM_apply, negM_apply]

/-- Minimal shallow $F_{10}$:
$(\Box^m(\varphi \supset^m \Box^m\psi) \land^m \Box^m\Diamond^m\neg^m\psi) \supset^m
\neg^m\Box^m\psi$. -/
def F10m (R : w → w → Prop) (φ ψ : MinShallowFormula w) : MinShallowFormula w :=
  impM (andM (boxM R (impM φ (boxM R ψ))) (boxM R (diaM R (negM ψ)))) (negM (boxM R ψ))
/-- Definitional expansion of `F10m`. -/
lemma F10m_def (R : w → w → Prop) (φ ψ : MinShallowFormula w) :
    F10m R φ ψ =
      impM (andM (boxM R (impM φ (boxM R ψ))) (boxM R (diaM R (negM ψ))))
        (negM (boxM R ψ)) := by rfl
/-- Evaluation of `F10m` at world `x`. -/
@[simp, grind =] theorem F10m_apply {R : w → w → Prop} {φ ψ : MinShallowFormula w} {x : w} :
    F10m R φ ψ x ↔
      ((∀ v, R x v → φ v → ∀ u, R v u → ψ u) ∧ (∀ v, R x v → ∃ u, R v u ∧ ¬ ψ u)) →
      ¬ ∀ v, R x v → ψ v := by
  rw [F10m_def, impM_apply, andM_apply, negM_apply]
  simp only [boxM_apply, impM_apply, diaM_apply, negM_apply]

/-- Maximal shallow $F_1 := \Diamond^s\Diamond^s\varphi \supset^s \Diamond^s\varphi$. -/
def F1s (φ : MaxShallowFormula S w) : MaxShallowFormula S w := impS (diaS (diaS φ)) (diaS φ)
/-- Definitional expansion of `F1s`. -/
lemma F1s_def (φ : MaxShallowFormula S w) : F1s φ = impS (diaS (diaS φ)) (diaS φ) := by rfl

/-- Maximal shallow $F_2 := \Diamond^s\Box^s\varphi \supset^s \Box^s\Diamond^s\varphi$. -/
def F2s (φ : MaxShallowFormula S w) : MaxShallowFormula S w := impS (diaS (boxS φ)) (boxS (diaS φ))
/-- Definitional expansion of `F2s`. -/
lemma F2s_def (φ : MaxShallowFormula S w) :
    F2s φ = impS (diaS (boxS φ)) (boxS (diaS φ)) := by rfl

/-- Maximal shallow $F_3 := \Diamond^s\Box^s\varphi \supset^s \Box^s\varphi$. -/
def F3s (φ : MaxShallowFormula S w) : MaxShallowFormula S w := impS (diaS (boxS φ)) (boxS φ)
/-- Definitional expansion of `F3s`. -/
lemma F3s_def (φ : MaxShallowFormula S w) : F3s φ = impS (diaS (boxS φ)) (boxS φ) := by rfl

/-- Maximal shallow $F_4$:
$\Box^s\Diamond^s\Box^s\Diamond^s\varphi \supset^s \Box^s\Diamond^s\varphi$. -/
def F4s (φ : MaxShallowFormula S w) : MaxShallowFormula S w :=
  impS (boxS (diaS (boxS (diaS φ)))) (boxS (diaS φ))
/-- Definitional expansion of `F4s`. -/
lemma F4s_def (φ : MaxShallowFormula S w) :
    F4s φ = impS (boxS (diaS (boxS (diaS φ)))) (boxS (diaS φ)) := by rfl

/-- Maximal shallow $F_5$:
$\Diamond^s(\varphi \land^s \Diamond^s\psi) \supset^s (\Diamond^s\varphi \land^s \Diamond^s\psi)$.
-/
def F5s (φ ψ : MaxShallowFormula S w) : MaxShallowFormula S w :=
  impS (diaS (andS φ (diaS ψ))) (andS (diaS φ) (diaS ψ))
/-- Definitional expansion of `F5s`. -/
lemma F5s_def (φ ψ : MaxShallowFormula S w) :
    F5s φ ψ = impS (diaS (andS φ (diaS ψ))) (andS (diaS φ) (diaS ψ)) := by rfl

/-- Maximal shallow $F_6$:
$(\Box^s(\varphi \supset^s \psi) \land^s \Diamond^s\Box^s\neg^s\psi)
\supset^s \neg^s\Diamond^s\psi$. -/
def F6s (φ ψ : MaxShallowFormula S w) : MaxShallowFormula S w :=
  impS (andS (boxS (impS φ ψ)) (diaS (boxS (negS ψ)))) (negS (diaS ψ))
/-- Definitional expansion of `F6s`. -/
lemma F6s_def (φ ψ : MaxShallowFormula S w) :
    F6s φ ψ = impS (andS (boxS (impS φ ψ)) (diaS (boxS (negS ψ)))) (negS (diaS ψ)) := by rfl

/-- Maximal shallow $F_7 := \Diamond^s\varphi \supset^s \Box^s(\varphi \lor^s \Diamond^s\varphi)$.
-/
def F7s (φ : MaxShallowFormula S w) : MaxShallowFormula S w :=
  impS (diaS φ) (boxS (orS φ (diaS φ)))
/-- Definitional expansion of `F7s`. -/
lemma F7s_def (φ : MaxShallowFormula S w) :
    F7s φ = impS (diaS φ) (boxS (orS φ (diaS φ))) := by rfl

/-- Maximal shallow $F_8$:
$\Diamond^s\Box^s\varphi \supset^s (\varphi \lor^s \Diamond^s\varphi)$. -/
def F8s (φ : MaxShallowFormula S w) : MaxShallowFormula S w :=
  impS (diaS (boxS φ)) (orS φ (diaS φ))
/-- Definitional expansion of `F8s`. -/
lemma F8s_def (φ : MaxShallowFormula S w) :
    F8s φ = impS (diaS (boxS φ)) (orS φ (diaS φ)) := by rfl

/-- Maximal shallow $F_9$:
$(\Box^s\Diamond^s\varphi \land^s \Box^s\Diamond^s\neg^s\varphi) \supset^s
\Diamond^s\Diamond^s\varphi$. -/
def F9s (φ : MaxShallowFormula S w) : MaxShallowFormula S w :=
  impS (andS (boxS (diaS φ)) (boxS (diaS (negS φ)))) (diaS (diaS φ))
/-- Definitional expansion of `F9s`. -/
lemma F9s_def (φ : MaxShallowFormula S w) :
    F9s φ = impS (andS (boxS (diaS φ)) (boxS (diaS (negS φ)))) (diaS (diaS φ)) := by rfl

/-- Maximal shallow $F_{10}$:
$(\Box^s(\varphi \supset^s \Box^s\psi) \land^s \Box^s\Diamond^s\neg^s\psi) \supset^s
\neg^s\Box^s\psi$. -/
def F10s (φ ψ : MaxShallowFormula S w) : MaxShallowFormula S w :=
  impS (andS (boxS (impS φ (boxS ψ))) (boxS (diaS (negS ψ)))) (negS (boxS ψ))
/-- Definitional expansion of `F10s`. -/
lemma F10s_def (φ ψ : MaxShallowFormula S w) :
    F10s φ ψ =
      impS (andS (boxS (impS φ (boxS ψ))) (boxS (diaS (negS ψ)))) (negS (boxS ψ)) := by rfl

/-- Deeply embedded $F_1 := \Diamond^d\Diamond^d\varphi \supset^d \Diamond^d\varphi$. -/
def F1d (φ : PmlFormula S) : PmlFormula S := .imp (diaD (diaD φ)) (diaD φ)
/-- Definitional expansion of `F1d`. -/
lemma F1d_def (φ : PmlFormula S) : F1d φ = .imp (diaD (diaD φ)) (diaD φ) := by rfl

/-- Deeply embedded $F_2 := \Diamond^d\Box^d\varphi \supset^d \Box^d\Diamond^d\varphi$. -/
def F2d (φ : PmlFormula S) : PmlFormula S := .imp (diaD (.box φ)) (.box (diaD φ))
/-- Definitional expansion of `F2d`. -/
lemma F2d_def (φ : PmlFormula S) : F2d φ = .imp (diaD (.box φ)) (.box (diaD φ)) := by rfl

/-- Deeply embedded $F_3 := \Diamond^d\Box^d\varphi \supset^d \Box^d\varphi$. -/
def F3d (φ : PmlFormula S) : PmlFormula S := .imp (diaD (.box φ)) (.box φ)
/-- Definitional expansion of `F3d`. -/
lemma F3d_def (φ : PmlFormula S) : F3d φ = .imp (diaD (.box φ)) (.box φ) := by rfl

/-- Deeply embedded $F_4$:
$\Box^d\Diamond^d\Box^d\Diamond^d\varphi \supset^d \Box^d\Diamond^d\varphi$. -/
def F4d (φ : PmlFormula S) : PmlFormula S := .imp (.box (diaD (.box (diaD φ)))) (.box (diaD φ))
/-- Definitional expansion of `F4d`. -/
lemma F4d_def (φ : PmlFormula S) :
    F4d φ = .imp (.box (diaD (.box (diaD φ)))) (.box (diaD φ)) := by rfl

/-- Deeply embedded $F_5$:
$\Diamond^d(\varphi \land^d \Diamond^d\psi) \supset^d (\Diamond^d\varphi \land^d \Diamond^d\psi)$.
-/
def F5d (φ ψ : PmlFormula S) : PmlFormula S :=
  .imp (diaD (andD φ (diaD ψ))) (andD (diaD φ) (diaD ψ))
/-- Definitional expansion of `F5d`. -/
lemma F5d_def (φ ψ : PmlFormula S) :
    F5d φ ψ = .imp (diaD (andD φ (diaD ψ))) (andD (diaD φ) (diaD ψ)) := by rfl

/-- Deeply embedded $F_6$:
$(\Box^d(\varphi \supset^d \psi) \land^d \Diamond^d\Box^d\neg^d\psi)
\supset^d \neg^d\Diamond^d\psi$. -/
def F6d (φ ψ : PmlFormula S) : PmlFormula S :=
  .imp (andD (.box (.imp φ ψ)) (diaD (.box (.neg ψ)))) (.neg (diaD ψ))
/-- Definitional expansion of `F6d`. -/
lemma F6d_def (φ ψ : PmlFormula S) :
    F6d φ ψ = .imp (andD (.box (.imp φ ψ)) (diaD (.box (.neg ψ)))) (.neg (diaD ψ)) := by rfl

/-- Deeply embedded $F_7 := \Diamond^d\varphi \supset^d \Box^d(\varphi \lor^d \Diamond^d\varphi)$.
-/
def F7d (φ : PmlFormula S) : PmlFormula S := .imp (diaD φ) (.box (orD φ (diaD φ)))
/-- Definitional expansion of `F7d`. -/
lemma F7d_def (φ : PmlFormula S) : F7d φ = .imp (diaD φ) (.box (orD φ (diaD φ))) := by rfl

/-- Deeply embedded $F_8$:
$\Diamond^d\Box^d\varphi \supset^d (\varphi \lor^d \Diamond^d\varphi)$. -/
def F8d (φ : PmlFormula S) : PmlFormula S := .imp (diaD (.box φ)) (orD φ (diaD φ))
/-- Definitional expansion of `F8d`. -/
lemma F8d_def (φ : PmlFormula S) : F8d φ = .imp (diaD (.box φ)) (orD φ (diaD φ)) := by rfl

/-- Deeply embedded $F_9$:
$(\Box^d\Diamond^d\varphi \land^d \Box^d\Diamond^d\neg^d\varphi) \supset^d
\Diamond^d\Diamond^d\varphi$. -/
def F9d (φ : PmlFormula S) : PmlFormula S :=
  .imp (andD (.box (diaD φ)) (.box (diaD (.neg φ)))) (diaD (diaD φ))
/-- Definitional expansion of `F9d`. -/
lemma F9d_def (φ : PmlFormula S) :
    F9d φ = .imp (andD (.box (diaD φ)) (.box (diaD (.neg φ)))) (diaD (diaD φ)) := by rfl

/-- Deeply embedded $F_{10}$:
$(\Box^d(\varphi \supset^d \Box^d\psi) \land^d \Box^d\Diamond^d\neg^d\psi) \supset^d
\neg^d\Box^d\psi$. -/
def F10d (φ ψ : PmlFormula S) : PmlFormula S :=
  .imp (andD (.box (.imp φ (.box ψ))) (.box (diaD (.neg ψ)))) (.neg (.box ψ))
/-- Definitional expansion of `F10d`. -/
lemma F10d_def (φ ψ : PmlFormula S) :
    F10d φ ψ =
      .imp (andD (.box (.imp φ (.box ψ))) (.box (diaD (.neg ψ)))) (.neg (.box ψ)) := by rfl

/-- Indexed minimal shallow cube test formula `F_{i+1}` for `i : Fin 10`. -/
def evalCubeFormulaMin (i : Fin 10) (R : w → w → Prop)
    (φ ψ : MinShallowFormula w) : MinShallowFormula w :=
  match i with
  | 0 => F1m R φ | 1 => F2m R φ | 2 => F3m R φ | 3 => F4m R φ | 4 => F5m R φ ψ
  | 5 => F6m R φ ψ | 6 => F7m R φ | 7 => F8m R φ | 8 => F9m R φ | 9 => F10m R φ ψ
/-- Definitional expansion of `evalCubeFormulaMin`. -/
lemma evalCubeFormulaMin_def (i : Fin 10) (R : w → w → Prop) (φ ψ : MinShallowFormula w) :
    evalCubeFormulaMin i R φ ψ = match i with
      | 0 => F1m R φ | 1 => F2m R φ | 2 => F3m R φ | 3 => F4m R φ | 4 => F5m R φ ψ
      | 5 => F6m R φ ψ | 6 => F7m R φ | 7 => F8m R φ | 8 => F9m R φ | 9 => F10m R φ ψ := by rfl

/-- Indexed maximal shallow cube test formula `F_{i+1}` for `i : Fin 10`. -/
def evalCubeFormulaMax (i : Fin 10) (φ ψ : MaxShallowFormula S w) : MaxShallowFormula S w :=
  match i with
  | 0 => F1s φ | 1 => F2s φ | 2 => F3s φ | 3 => F4s φ | 4 => F5s φ ψ
  | 5 => F6s φ ψ | 6 => F7s φ | 7 => F8s φ | 8 => F9s φ | 9 => F10s φ ψ
/-- Definitional expansion of `evalCubeFormulaMax`. -/
lemma evalCubeFormulaMax_def (i : Fin 10) (φ ψ : MaxShallowFormula S w) :
    evalCubeFormulaMax i φ ψ = match i with
      | 0 => F1s φ | 1 => F2s φ | 2 => F3s φ | 3 => F4s φ | 4 => F5s φ ψ
      | 5 => F6s φ ψ | 6 => F7s φ | 7 => F8s φ | 8 => F9s φ | 9 => F10s φ ψ := by rfl

/-- Indexed deeply embedded cube test formula `F_{i+1}` for `i : Fin 10`. -/
def evalCubeFormulaDeep (i : Fin 10) (φ ψ : PmlFormula S) : PmlFormula S :=
  match i with
  | 0 => F1d φ | 1 => F2d φ | 2 => F3d φ | 3 => F4d φ | 4 => F5d φ ψ
  | 5 => F6d φ ψ | 6 => F7d φ | 7 => F8d φ | 8 => F9d φ | 9 => F10d φ ψ
/-- Definitional expansion of `evalCubeFormulaDeep`. -/
lemma evalCubeFormulaDeep_def (i : Fin 10) (φ ψ : PmlFormula S) :
    evalCubeFormulaDeep i φ ψ = match i with
      | 0 => F1d φ | 1 => F2d φ | 2 => F3d φ | 3 => F4d φ | 4 => F5d φ ψ
      | 5 => F6d φ ψ | 6 => F7d φ | 7 => F8d φ | 8 => F9d φ | 9 => F10d φ ψ := by rfl

/-- Exact boolean classification of whether cube test formula `F_{i+1}` is valid in `L`. -/
@[expose] def cubeFormulaHoldsIn (i : Fin 10) (L : CubeLogic) : Bool :=
  match i with
  | 0 => L.has4 | 1 => L.hasB | 2 => L.hasB && L.has4 | 3 => L.hasB || L.has4
  | 4 => L.has4 | 5 => L.hasB && L.has4 | 6 => L.hasB && L.has4 | 7 => L.hasT || L.hasB
  | 8 => L.hasT | 9 => L.hasT
/-- Definitional expansion of `cubeFormulaHoldsIn`. -/
lemma cubeFormulaHoldsIn_def (i : Fin 10) (L : CubeLogic) :
    cubeFormulaHoldsIn i L = match i with
      | 0 => L.has4 | 1 => L.hasB | 2 => L.hasB && L.has4 | 3 => L.hasB || L.has4
      | 4 => L.has4 | 5 => L.hasB && L.has4 | 6 => L.hasB && L.has4 | 7 => L.hasT || L.hasB
      | 8 => L.hasT | 9 => L.hasT := by rfl

/-- Cross-embedding bridge relating constant-parameter `evalCubeFormulaMax` on `Set.univ`
to `evalCubeFormulaMin`. -/
theorem evalCubeFormulaMax_const_iff_min (i : Fin 10) (R : w → w → Prop) (V : S → Set w)
    (φ ψ : MinShallowFormula w) (x : w) :
    relativeTruthS Set.univ R V x
      (evalCubeFormulaMax i (fun _ _ _ y ↦ φ y) (fun _ _ _ y ↦ ψ y)) ↔
      relativeTruthM x (evalCubeFormulaMin i R φ ψ) := by
  cases i using fin10_elim <;>
    simp only [evalCubeFormulaMax_def, evalCubeFormulaMin_def,
      F1s_def, F2s_def, F3s_def, F4s_def, F5s_def, F6s_def, F7s_def, F8s_def, F9s_def, F10s_def,
      F1m_apply, F2m_apply, F3m_apply, F4m_apply, F5m_apply, F6m_apply, F7m_apply, F8m_apply,
      F9m_apply, F10m_apply, relativeTruthS_iff, relativeTruthM_iff,
      impS_apply, diaS_apply, boxS_apply, andS_apply, orS_apply, negS_apply,
      Set.mem_univ, true_and, forall_true_left]

/-- Cross-embedding bridge relating `evalCubeFormulaDeep` on `Set.univ` to
`evalCubeFormulaMin`. -/
theorem relativeTruthD_evalCubeFormulaDeep_iff_min (i : Fin 10) (R : w → w → Prop)
    (V : S → Set w) (φ ψ : PmlFormula S) (x : w) :
    relativeTruthD Set.univ R V x (evalCubeFormulaDeep i φ ψ) ↔
      relativeTruthM x
        (evalCubeFormulaMin i R (fun y ↦ relativeTruthD Set.univ R V y φ)
          (fun y ↦ relativeTruthD Set.univ R V y ψ)) := by
  cases i using fin10_elim <;>
    simp only [evalCubeFormulaDeep_def, evalCubeFormulaMin_def,
      F1d_def, F2d_def, F3d_def, F4d_def, F5d_def, F6d_def, F7d_def, F8d_def, F9d_def, F10d_def,
      F1m_apply, F2m_apply, F3m_apply, F4m_apply, F5m_apply, F6m_apply, F7m_apply, F8m_apply,
      F9m_apply, F10m_apply, relativeTruthM_iff,
      relativeTruthD_imp, relativeTruthD_diaD, relativeTruthD_box, relativeTruthD_andD,
      relativeTruthD_orD, relativeTruthD_neg,
      Set.mem_univ, true_and, forall_true_left]

/-- Cross-embedding bridge relating `evalCubeFormulaDeep` in `(W, R, V)` to
`evalCubeFormulaMax`. -/
theorem relativeTruthD_evalCubeFormulaDeep_iff_max (i : Fin 10) {W : Set w}
    {R : w → w → Prop} {V : S → Set w} (φ ψ : PmlFormula S) (x : w) :
    relativeTruthD W R V x (evalCubeFormulaDeep i φ ψ) ↔
      relativeTruthS W R V x (evalCubeFormulaMax i
        (fun W' R' V' y ↦ relativeTruthD W' R' V' y φ)
        (fun W' R' V' y ↦ relativeTruthD W' R' V' y ψ)) := by
  cases i using fin10_elim <;>
    simp only [evalCubeFormulaDeep_def, evalCubeFormulaMax_def, F1d_def, F2d_def, F3d_def,
      F4d_def, F5d_def, F6d_def, F7d_def, F8d_def, F9d_def, F10d_def, F1s_def, F2s_def,
      F3s_def, F4s_def, F5s_def, F6s_def, F7s_def, F8s_def, F9s_def, F10s_def,
      relativeTruthS_iff, impS_apply, diaS_apply, boxS_apply, andS_apply, orS_apply,
      negS_apply, relativeTruthD_imp, relativeTruthD_diaD, relativeTruthD_box,
      relativeTruthD_andD, relativeTruthD_orD, relativeTruthD_neg]

end CubeFormulas

/-! ### Positive validity theorems for $F_1$–$F_{10}$ -/

section CubePositive

variable {S : Type u} {w : Type v}

/-- `F1s` holds on all transitive frames (`K4`). -/
theorem holds_F1_max {R : w → w → Prop} (h : IsTrans w R) (φ : MaxShallowFormula S w)
    (W : Set w) (V : S → Set w) : ∀ x ∈ W, relativeTruthS W R V x (F1s φ) := by
  intro x _; rw [relativeTruthS_iff, F1s_def, impS_apply, diaS_apply]
  rintro ⟨v, _, hxv, hv⟩; obtain ⟨u, huW, hvu, hφu⟩ := diaS_apply.mp hv
  exact diaS_apply.mpr ⟨u, huW, h.trans _ _ _ hxv hvu, hφu⟩

/-- `F2s` holds on all symmetric frames (`KB`). -/
theorem holds_F2_max {R : w → w → Prop} (h : Std.Symm R) (φ : MaxShallowFormula S w)
    (W : Set w) (V : S → Set w) : ∀ x ∈ W, relativeTruthS W R V x (F2s φ) := by
  intro x hx; rw [relativeTruthS_iff, F2s_def, impS_apply, diaS_apply, boxS_apply]
  rintro ⟨u, _, hxu, hu⟩ v _ hxv
  exact diaS_apply.mpr ⟨x, hx, h.symm _ _ hxv, boxS_apply.mp hu x hx (h.symm _ _ hxu)⟩

/-- `F3s` holds on all symmetric transitive frames (`KB4`). -/
theorem holds_F3_max {R : w → w → Prop} (h : Std.Symm R ∧ IsTrans w R)
    (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w) :
    ∀ x ∈ W, relativeTruthS W R V x (F3s φ) := by
  intro x _; rw [relativeTruthS_iff, F3s_def, impS_apply, diaS_apply, boxS_apply]
  rintro ⟨u, _, hxu, hu⟩ v hvW hxv
  exact boxS_apply.mp hu v hvW (h.2.trans _ _ _ (h.1.symm _ _ hxu) hxv)

/-- `F4s` holds on all symmetric or transitive frames (`KB` or `K4`). -/
theorem holds_F4_max {R : w → w → Prop} (h : Std.Symm R ∨ IsTrans w R)
    (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w) :
    ∀ x ∈ W, relativeTruthS W R V x (F4s φ) := by
  intro x _; rw [relativeTruthS_iff, F4s_def, impS_apply, boxS_apply, boxS_apply]
  intro hPrem v hvW hxv; obtain ⟨z, hzW, hvz, hz⟩ := diaS_apply.mp (hPrem v hvW hxv)
  rw [boxS_apply] at hz
  rcases h with hSymm | hTrans
  · exact hz v hvW (hSymm.symm _ _ hvz)
  · obtain ⟨u, huW, hzu, _⟩ := diaS_apply.mp (hPrem z hzW (hTrans.trans _ _ _ hxv hvz))
    obtain ⟨t, htW, hut, hφt⟩ := diaS_apply.mp (hz u huW hzu)
    exact diaS_apply.mpr ⟨t, htW, hTrans.trans _ _ _ hvz (hTrans.trans _ _ _ hzu hut), hφt⟩

/-- `F5s` holds on all transitive frames (`K4`). -/
theorem holds_F5_max {R : w → w → Prop} (h : IsTrans w R) (φ ψ : MaxShallowFormula S w)
    (W : Set w) (V : S → Set w) : ∀ x ∈ W, relativeTruthS W R V x (F5s φ ψ) := by
  intro x _; rw [relativeTruthS_iff, F5s_def, impS_apply, diaS_apply, andS_apply]
  rintro ⟨v, hvW, hxv, hv⟩; obtain ⟨hφv, hdv⟩ := andS_apply.mp hv
  obtain ⟨u, huW, hvu, hψu⟩ := diaS_apply.mp hdv
  exact ⟨diaS_apply.mpr ⟨v, hvW, hxv, hφv⟩,
    diaS_apply.mpr ⟨u, huW, h.trans _ _ _ hxv hvu, hψu⟩⟩

/-- `F6s` holds on all symmetric transitive frames (`KB4`). -/
theorem holds_F6_max {R : w → w → Prop} (h : Std.Symm R ∧ IsTrans w R)
    (φ ψ : MaxShallowFormula S w) (W : Set w) (V : S → Set w) :
    ∀ x ∈ W, relativeTruthS W R V x (F6s φ ψ) := by
  intro x _; rw [relativeTruthS_iff, F6s_def, impS_apply, andS_apply, negS_apply]
  rintro ⟨_, hd⟩ hdψ; obtain ⟨u, _, hxu, hu⟩ := diaS_apply.mp hd
  obtain ⟨v, hvW, hxv, hψv⟩ := diaS_apply.mp hdψ
  exact negS_apply.mp (boxS_apply.mp hu v hvW (h.2.trans _ _ _ (h.1.symm _ _ hxu) hxv)) hψv

/-- `F7s` holds on all symmetric transitive frames (`KB4`). -/
theorem holds_F7_max {R : w → w → Prop} (h : Std.Symm R ∧ IsTrans w R)
    (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w) :
    ∀ x ∈ W, relativeTruthS W R V x (F7s φ) := by
  intro x _; rw [relativeTruthS_iff, F7s_def, impS_apply, diaS_apply, boxS_apply]
  rintro ⟨u, huW, hxu, hφu⟩ v _ hxv
  exact orS_apply.mpr (Or.inr (diaS_apply.mpr
    ⟨u, huW, h.2.trans _ _ _ (h.1.symm _ _ hxv) hxu, hφu⟩))

/-- `F8s` holds on all reflexive or symmetric frames (`KT` or `KB`). -/
theorem holds_F8_max {R : w → w → Prop} (h : Std.Refl R ∨ Std.Symm R)
    (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w) :
    ∀ x ∈ W, relativeTruthS W R V x (F8s φ) := by
  intro x hx; rw [relativeTruthS_iff, F8s_def, impS_apply, diaS_apply, orS_apply]
  rintro ⟨u, huW, hxu, hu⟩
  rcases h with hRefl | hSymm
  · exact Or.inr (diaS_apply.mpr ⟨u, huW, hxu, boxS_apply.mp hu u huW (hRefl.refl u)⟩)
  · exact Or.inl (boxS_apply.mp hu x hx (hSymm.symm _ _ hxu))

/-- `F9s` holds on all reflexive frames (`KT`). -/
theorem holds_F9_max {R : w → w → Prop} (h : Std.Refl R) (φ : MaxShallowFormula S w)
    (W : Set w) (V : S → Set w) : ∀ x ∈ W, relativeTruthS W R V x (F9s φ) := by
  intro x hx; rw [relativeTruthS_iff, F9s_def, impS_apply, andS_apply, diaS_apply]
  rintro ⟨h1, _⟩; exact ⟨x, hx, h.refl x, boxS_apply.mp h1 x hx (h.refl x)⟩

/-- `F10s` holds on all reflexive frames (`KT`). -/
theorem holds_F10_max {R : w → w → Prop} (h : Std.Refl R) (φ ψ : MaxShallowFormula S w)
    (W : Set w) (V : S → Set w) : ∀ x ∈ W, relativeTruthS W R V x (F10s φ ψ) := by
  intro x hx; rw [relativeTruthS_iff, F10s_def, impS_apply, andS_apply, negS_apply]
  rintro ⟨_, h2⟩ hbox
  obtain ⟨u, huW, hxu, hnψu⟩ := diaS_apply.mp (boxS_apply.mp h2 x hx (h.refl x))
  exact negS_apply.mp hnψu (boxS_apply.mp hbox u huW hxu)

/-- Positive soundness for indexed maximal shallow cube formulas whenever
`cubeFormulaHoldsIn i L = true` and `L.SatFrame R`. -/
theorem holds_evalCubeFormulaMax {i : Fin 10} {L : CubeLogic} {R : w → w → Prop}
    (hholds : cubeFormulaHoldsIn i L = true) (hR : L.SatFrame R)
    (φ ψ : MaxShallowFormula S w) (W : Set w) (V : S → Set w) :
    ∀ x ∈ W, relativeTruthS W R V x (evalCubeFormulaMax i φ ψ) := by
  rw [CubeLogic.satFrame_iff_conds] at hR; rw [cubeFormulaHoldsIn_def] at hholds
  cases i using fin10_elim <;> rw [evalCubeFormulaMax_def] <;>
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hholds
  · exact holds_F1_max (hR.2.2 hholds) φ W V
  · exact holds_F2_max (hR.2.1 hholds) φ W V
  · exact holds_F3_max ⟨hR.2.1 hholds.1, hR.2.2 hholds.2⟩ φ W V
  · exact holds_F4_max (hholds.imp hR.2.1 hR.2.2) φ W V
  · exact holds_F5_max (hR.2.2 hholds) φ ψ W V
  · exact holds_F6_max ⟨hR.2.1 hholds.1, hR.2.2 hholds.2⟩ φ ψ W V
  · exact holds_F7_max ⟨hR.2.1 hholds.1, hR.2.2 hholds.2⟩ φ W V
  · exact holds_F8_max (hholds.imp hR.1 hR.2.1) φ W V
  · exact holds_F9_max (hR.1 hholds) φ W V
  · exact holds_F10_max (hR.1 hholds) φ ψ W V

/-- Positive soundness for indexed minimal shallow cube formulas whenever
`cubeFormulaHoldsIn i L = true` and `L.SatFrame R`. -/
theorem holds_evalCubeFormulaMin {i : Fin 10} {L : CubeLogic} {R : w → w → Prop}
    (hholds : cubeFormulaHoldsIn i L = true) (hR : L.SatFrame R)
    (φ ψ : MinShallowFormula w) : ValM (evalCubeFormulaMin i R φ ψ) :=
  valM_iff.mpr fun x ↦
    (evalCubeFormulaMax_const_iff_min (S := PUnit.{1}) i R (fun _ ↦ ∅) φ ψ x).mp
      (holds_evalCubeFormulaMax (S := PUnit.{1}) hholds hR
        (fun _ _ _ y ↦ φ y) (fun _ _ _ y ↦ ψ y) Set.univ (fun _ ↦ ∅) x trivial)

/-- Positive soundness for indexed deeply embedded cube formulas whenever
`cubeFormulaHoldsIn i L = true` and `L.SatFrame R`. -/
theorem holds_evalCubeFormulaDeep {i : Fin 10} {L : CubeLogic} {R : w → w → Prop}
    (hholds : cubeFormulaHoldsIn i L = true) (hR : L.SatFrame R)
    (φ ψ : PmlFormula S) (W : Set w) (V : S → Set w) :
    ∀ x ∈ W, relativeTruthD W R V x (evalCubeFormulaDeep i φ ψ) := fun x hx ↦
  (relativeTruthD_evalCubeFormulaDeep_iff_max i φ ψ x).mpr
    (holds_evalCubeFormulaMax hholds hR _ _ W V x hx)

/-- `F1m` holds on all transitive frames (`K4`). -/
theorem holds_F1_min {R : w → w → Prop} (h : IsTrans w R) (φ : MinShallowFormula w) :
    ValM (F1m R φ) :=
  holds_evalCubeFormulaMin (i := 0) (L := .K4) rfl ((CubeLogic.satFrame_K4 R).mpr h)
    φ fun _ ↦ False
/-- `F2m` holds on all symmetric frames (`KB`). -/
theorem holds_F2_min {R : w → w → Prop} (h : Std.Symm R) (φ : MinShallowFormula w) :
    ValM (F2m R φ) :=
  holds_evalCubeFormulaMin (i := 1) (L := .KB) rfl ((CubeLogic.satFrame_KB R).mpr h)
    φ fun _ ↦ False
/-- `F3m` holds on all symmetric transitive frames (`KB4`). -/
theorem holds_F3_min {R : w → w → Prop} (h : Std.Symm R ∧ IsTrans w R) (φ : MinShallowFormula w) :
    ValM (F3m R φ) :=
  holds_evalCubeFormulaMin (i := 2) (L := .KB4) rfl ((CubeLogic.satFrame_KB4 R).mpr h)
    φ fun _ ↦ False
/-- `F4m` holds on all symmetric or transitive frames (`KB` or `K4`). -/
theorem holds_F4_min {R : w → w → Prop} (h : Std.Symm R ∨ IsTrans w R) (φ : MinShallowFormula w) :
    ValM (F4m R φ) :=
  h.elim
    (fun hs ↦ holds_evalCubeFormulaMin (i := 3) (L := .KB) rfl
      ((CubeLogic.satFrame_KB R).mpr hs) φ fun _ ↦ False)
    (fun ht ↦ holds_evalCubeFormulaMin (i := 3) (L := .K4) rfl
      ((CubeLogic.satFrame_K4 R).mpr ht) φ fun _ ↦ False)
/-- `F5m` holds on all transitive frames (`K4`). -/
theorem holds_F5_min {R : w → w → Prop} (h : IsTrans w R) (φ ψ : MinShallowFormula w) :
    ValM (F5m R φ ψ) :=
  holds_evalCubeFormulaMin (i := 4) (L := .K4) rfl ((CubeLogic.satFrame_K4 R).mpr h) φ ψ
/-- `F6m` holds on all symmetric transitive frames (`KB4`). -/
theorem holds_F6_min {R : w → w → Prop} (h : Std.Symm R ∧ IsTrans w R)
    (φ ψ : MinShallowFormula w) : ValM (F6m R φ ψ) :=
  holds_evalCubeFormulaMin (i := 5) (L := .KB4) rfl ((CubeLogic.satFrame_KB4 R).mpr h) φ ψ
/-- `F7m` holds on all symmetric transitive frames (`KB4`). -/
theorem holds_F7_min {R : w → w → Prop} (h : Std.Symm R ∧ IsTrans w R) (φ : MinShallowFormula w) :
    ValM (F7m R φ) :=
  holds_evalCubeFormulaMin (i := 6) (L := .KB4) rfl ((CubeLogic.satFrame_KB4 R).mpr h)
    φ fun _ ↦ False
/-- `F8m` holds on all reflexive or symmetric frames (`KT` or `KB`). -/
theorem holds_F8_min {R : w → w → Prop} (h : Std.Refl R ∨ Std.Symm R) (φ : MinShallowFormula w) :
    ValM (F8m R φ) :=
  h.elim
    (fun hr ↦ holds_evalCubeFormulaMin (i := 7) (L := .KT) rfl
      ((CubeLogic.satFrame_KT R).mpr hr) φ fun _ ↦ False)
    (fun hs ↦ holds_evalCubeFormulaMin (i := 7) (L := .KB) rfl
      ((CubeLogic.satFrame_KB R).mpr hs) φ fun _ ↦ False)
/-- `F9m` holds on all reflexive frames (`KT`). -/
theorem holds_F9_min {R : w → w → Prop} (h : Std.Refl R) (φ : MinShallowFormula w) :
    ValM (F9m R φ) :=
  holds_evalCubeFormulaMin (i := 8) (L := .KT) rfl ((CubeLogic.satFrame_KT R).mpr h)
    φ fun _ ↦ False
/-- `F10m` holds on all reflexive frames (`KT`). -/
theorem holds_F10_min {R : w → w → Prop} (h : Std.Refl R) (φ ψ : MinShallowFormula w) :
    ValM (F10m R φ ψ) :=
  holds_evalCubeFormulaMin (i := 9) (L := .KT) rfl ((CubeLogic.satFrame_KT R).mpr h) φ ψ

/-- `F1d` holds on all transitive frames (`K4`). -/
theorem holds_F1_deep {R : w → w → Prop} (h : IsTrans w R) (φ : PmlFormula S)
    (W : Set w) (V : S → Set w) : ∀ x ∈ W, relativeTruthD W R V x (F1d φ) :=
  holds_evalCubeFormulaDeep (i := 0) (L := .K4) rfl ((CubeLogic.satFrame_K4 R).mpr h) φ φ W V
/-- `F2d` holds on all symmetric frames (`KB`). -/
theorem holds_F2_deep {R : w → w → Prop} (h : Std.Symm R) (φ : PmlFormula S)
    (W : Set w) (V : S → Set w) : ∀ x ∈ W, relativeTruthD W R V x (F2d φ) :=
  holds_evalCubeFormulaDeep (i := 1) (L := .KB) rfl ((CubeLogic.satFrame_KB R).mpr h) φ φ W V
/-- `F3d` holds on all symmetric transitive frames (`KB4`). -/
theorem holds_F3_deep {R : w → w → Prop} (h : Std.Symm R ∧ IsTrans w R) (φ : PmlFormula S)
    (W : Set w) (V : S → Set w) : ∀ x ∈ W, relativeTruthD W R V x (F3d φ) :=
  holds_evalCubeFormulaDeep (i := 2) (L := .KB4) rfl ((CubeLogic.satFrame_KB4 R).mpr h) φ φ W V
/-- `F4d` holds on all symmetric or transitive frames (`KB` or `K4`). -/
theorem holds_F4_deep {R : w → w → Prop} (h : Std.Symm R ∨ IsTrans w R) (φ : PmlFormula S)
    (W : Set w) (V : S → Set w) : ∀ x ∈ W, relativeTruthD W R V x (F4d φ) :=
  h.elim
    (fun hs ↦ holds_evalCubeFormulaDeep (i := 3) (L := .KB) rfl
      ((CubeLogic.satFrame_KB R).mpr hs) φ φ W V)
    (fun ht ↦ holds_evalCubeFormulaDeep (i := 3) (L := .K4) rfl
      ((CubeLogic.satFrame_K4 R).mpr ht) φ φ W V)
/-- `F5d` holds on all transitive frames (`K4`). -/
theorem holds_F5_deep {R : w → w → Prop} (h : IsTrans w R) (φ ψ : PmlFormula S)
    (W : Set w) (V : S → Set w) : ∀ x ∈ W, relativeTruthD W R V x (F5d φ ψ) :=
  holds_evalCubeFormulaDeep (i := 4) (L := .K4) rfl ((CubeLogic.satFrame_K4 R).mpr h) φ ψ W V
/-- `F6d` holds on all symmetric transitive frames (`KB4`). -/
theorem holds_F6_deep {R : w → w → Prop} (h : Std.Symm R ∧ IsTrans w R) (φ ψ : PmlFormula S)
    (W : Set w) (V : S → Set w) : ∀ x ∈ W, relativeTruthD W R V x (F6d φ ψ) :=
  holds_evalCubeFormulaDeep (i := 5) (L := .KB4) rfl ((CubeLogic.satFrame_KB4 R).mpr h) φ ψ W V
/-- `F7d` holds on all symmetric transitive frames (`KB4`). -/
theorem holds_F7_deep {R : w → w → Prop} (h : Std.Symm R ∧ IsTrans w R) (φ : PmlFormula S)
    (W : Set w) (V : S → Set w) : ∀ x ∈ W, relativeTruthD W R V x (F7d φ) :=
  holds_evalCubeFormulaDeep (i := 6) (L := .KB4) rfl ((CubeLogic.satFrame_KB4 R).mpr h) φ φ W V
/-- `F8d` holds on all reflexive or symmetric frames (`KT` or `KB`). -/
theorem holds_F8_deep {R : w → w → Prop} (h : Std.Refl R ∨ Std.Symm R) (φ : PmlFormula S)
    (W : Set w) (V : S → Set w) : ∀ x ∈ W, relativeTruthD W R V x (F8d φ) :=
  h.elim
    (fun hr ↦ holds_evalCubeFormulaDeep (i := 7) (L := .KT) rfl
      ((CubeLogic.satFrame_KT R).mpr hr) φ φ W V)
    (fun hs ↦ holds_evalCubeFormulaDeep (i := 7) (L := .KB) rfl
      ((CubeLogic.satFrame_KB R).mpr hs) φ φ W V)
/-- `F9d` holds on all reflexive frames (`KT`). -/
theorem holds_F9_deep {R : w → w → Prop} (h : Std.Refl R) (φ : PmlFormula S)
    (W : Set w) (V : S → Set w) : ∀ x ∈ W, relativeTruthD W R V x (F9d φ) :=
  holds_evalCubeFormulaDeep (i := 8) (L := .KT) rfl ((CubeLogic.satFrame_KT R).mpr h) φ φ W V
/-- `F10d` holds on all reflexive frames (`KT`). -/
theorem holds_F10_deep {R : w → w → Prop} (h : Std.Refl R) (φ ψ : PmlFormula S)
    (W : Set w) (V : S → Set w) : ∀ x ∈ W, relativeTruthD W R V x (F10d φ ψ) :=
  holds_evalCubeFormulaDeep (i := 9) (L := .KT) rfl ((CubeLogic.satFrame_KT R).mpr h) φ ψ W V

end CubePositive

end Papers.arxiv_2502_19311
