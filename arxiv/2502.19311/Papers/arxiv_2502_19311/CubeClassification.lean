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

public import Papers.arxiv_2502_19311.CubeFormulas

/-!
# Full 80-Pair Modal Logic Cube Classification across All Three Embeddings

Formalization of the complete weakest-logic classification (`fig:experimentresults`, 38 valid
and 42 invalid formula–logic pairs out of 80) for $F_1$–$F_{10}$ across all eight logics of the
modal logic cube (`K`, `KT`, `KB`, `K4`, `KTB`, `KB4`, `S4`, `S5`) and across minimal shallow,
maximal shallow, and deep embeddings (Section 8 and Appendix `*_further_tests_{1,2}*.thy`) from
Christoph Benzmüller, *Faithful Logic Embeddings in HOL -- Deep and Shallow*
(`arXiv:2502.19311v3`), under standard Lean axioms.

## Main declarations

- `CubeValidMin`, `CubeAxValidMin`, `CubeValidMax`, `CubeAxValidMax`, `CubeValidDeep`,
  `CubeAxValidDeep`: semantic frame validity and syntactic axiom validity on the cube.
- `cubeAxValidMin_iff_cubeValidMin`, `cubeAxValidMax_iff_cubeValidMax`,
  `cubeAxValidDeep_iff_cubeValidDeep`: equivalence of syntactic and semantic cube validity.
- `cubeFormula_valid_min_iff`, `cubeFormula_axValid_min_iff`, `cubeFormula_valid_max_iff`,
  `cubeFormula_axValid_max_iff`, `cubeFormula_valid_deep_iff`, `cubeFormula_axValid_deep_iff`:
  unified 80-pair if-and-only-if classifications across all embeddings.
- `cube_valid_F1_min`–`cube_valid_F10_min`, `cube_valid_F1_max`–`cube_valid_F10_max`,
  `cube_valid_F1_deep`–`cube_valid_F10_deep`: per-formula weakest-logic corollaries.
-/

public section

namespace Papers.arxiv_2502_19311

universe u v

/-! ### Cube validity predicates, countermodels, and 80-pair classification -/

section CubeClassification

@[elab_as_elim]
private lemma fin10_elim {P : Fin 10 → Prop} (i : Fin 10)
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4)
    (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (h9 : P 9) : P i := by
  rcases i with ⟨_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _, hn⟩ <;>
    first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 |
      exact h7 | exact h8 | exact h9 | exact absurd hn (by omega)

/-- Minimal shallow semantic frame validity of cube test formula `F_{i+1}` in logic `L`. -/
def CubeValidMin (L : CubeLogic) (i : Fin 10) : Prop :=
  ∀ (w : Type v) (R : w → w → Prop),
    L.SatFrame R → ∀ φ ψ : MinShallowFormula w, ValM (evalCubeFormulaMin i R φ ψ)
/-- Definitional expansion of `CubeValidMin`. -/
lemma cubeValidMin_def (L : CubeLogic) (i : Fin 10) :
    CubeValidMin.{v} L i = ∀ (w : Type v) (R : w → w → Prop),
      L.SatFrame R → ∀ φ ψ : MinShallowFormula w, ValM (evalCubeFormulaMin i R φ ψ) := by rfl

/-- Minimal shallow syntactic axiom validity of cube test formula `F_{i+1}` in logic `L`. -/
def CubeAxValidMin (L : CubeLogic) (i : Fin 10) : Prop :=
  ∀ (w : Type v) (R : w → w → Prop),
    L.SatAxiomMin R → ∀ φ ψ : MinShallowFormula w, ValM (evalCubeFormulaMin i R φ ψ)
/-- Definitional expansion of `CubeAxValidMin`. -/
lemma cubeAxValidMin_def (L : CubeLogic) (i : Fin 10) :
    CubeAxValidMin.{v} L i = ∀ (w : Type v) (R : w → w → Prop),
      L.SatAxiomMin R → ∀ φ ψ : MinShallowFormula w, ValM (evalCubeFormulaMin i R φ ψ) := by rfl

/-- Maximal shallow semantic frame validity of cube test formula `F_{i+1}` in logic `L`. -/
def CubeValidMax (S : Type u) (L : CubeLogic) (i : Fin 10) : Prop :=
  ∀ (w : Type v) (R : w → w → Prop),
    L.SatFrame R → ∀ (φ ψ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
      ∀ x ∈ W, relativeTruthS W R V x (evalCubeFormulaMax i φ ψ)
/-- Definitional expansion of `CubeValidMax`. -/
lemma cubeValidMax_def (S : Type u) (L : CubeLogic) (i : Fin 10) :
    CubeValidMax.{u, v} S L i = ∀ (w : Type v) (R : w → w → Prop),
      L.SatFrame R → ∀ (φ ψ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (evalCubeFormulaMax i φ ψ) := by rfl

/-- Maximal shallow syntactic axiom validity of cube test formula `F_{i+1}` in logic `L`. -/
def CubeAxValidMax (S : Type u) (L : CubeLogic) (i : Fin 10) : Prop :=
  ∀ (w : Type v) (R : w → w → Prop),
    L.SatAxiomMax S R → ∀ (φ ψ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
      ∀ x ∈ W, relativeTruthS W R V x (evalCubeFormulaMax i φ ψ)
/-- Definitional expansion of `CubeAxValidMax`. -/
lemma cubeAxValidMax_def (S : Type u) (L : CubeLogic) (i : Fin 10) :
    CubeAxValidMax.{u, v} S L i = ∀ (w : Type v) (R : w → w → Prop),
      L.SatAxiomMax S R → ∀ (φ ψ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (evalCubeFormulaMax i φ ψ) := by rfl

/-- Deep semantic frame validity of cube test formula `F_{i+1}` in logic `L`. -/
def CubeValidDeep (S : Type u) (L : CubeLogic) (i : Fin 10) : Prop :=
  ∀ (w : Type v) (R : w → w → Prop),
    L.SatFrame R → ∀ (φ ψ : PmlFormula S) (W : Set w) (V : S → Set w),
      ∀ x ∈ W, relativeTruthD W R V x (evalCubeFormulaDeep i φ ψ)
/-- Definitional expansion of `CubeValidDeep`. -/
lemma cubeValidDeep_def (S : Type u) (L : CubeLogic) (i : Fin 10) :
    CubeValidDeep.{u, v} S L i = ∀ (w : Type v) (R : w → w → Prop),
      L.SatFrame R → ∀ (φ ψ : PmlFormula S) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthD W R V x (evalCubeFormulaDeep i φ ψ) := by rfl

/-- Deep syntactic axiom validity of cube test formula `F_{i+1}` in logic `L`. -/
def CubeAxValidDeep (S : Type u) (L : CubeLogic) (i : Fin 10) : Prop :=
  ∀ (w : Type v) (R : w → w → Prop),
    L.SatAxiomDeep S R → ∀ (φ ψ : PmlFormula S) (W : Set w) (V : S → Set w),
      ∀ x ∈ W, relativeTruthD W R V x (evalCubeFormulaDeep i φ ψ)
/-- Definitional expansion of `CubeAxValidDeep`. -/
lemma cubeAxValidDeep_def (S : Type u) (L : CubeLogic) (i : Fin 10) :
    CubeAxValidDeep.{u, v} S L i = ∀ (w : Type v) (R : w → w → Prop),
      L.SatAxiomDeep S R → ∀ (φ ψ : PmlFormula S) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthD W R V x (evalCubeFormulaDeep i φ ψ) := by rfl

/-- `CubeAxValidMin` coincides with `CubeValidMin` for every logic and test formula. -/
theorem cubeAxValidMin_iff_cubeValidMin (L : CubeLogic) (i : Fin 10) :
    CubeAxValidMin.{v} L i ↔ CubeValidMin.{v} L i := by
  simp only [cubeAxValidMin_def, cubeValidMin_def, cubeLogic_satAxiomMin_iff_satFrame]

/-- `CubeAxValidMax` coincides with `CubeValidMax` for every logic and test formula. -/
theorem cubeAxValidMax_iff_cubeValidMax (S : Type u) (L : CubeLogic) (i : Fin 10) :
    CubeAxValidMax.{u, v} S L i ↔ CubeValidMax.{u, v} S L i := by
  simp only [cubeAxValidMax_def, cubeValidMax_def, cubeLogic_satAxiomMax_iff_satFrame]

/-- `CubeAxValidDeep` coincides with `CubeValidDeep` for nonempty signatures `S`. -/
theorem cubeAxValidDeep_iff_cubeValidDeep (S : Type u) [Nonempty S] (L : CubeLogic) (i : Fin 10) :
    CubeAxValidDeep.{u, v} S L i ↔ CubeValidDeep.{u, v} S L i := by
  simp only [cubeAxValidDeep_def, cubeValidDeep_def, cubeLogic_satAxiomDeep_iff_satFrame]

private def cmKTBRel (x y : Fin 3) : Bool :=
  x == y || (x == 0 && y == 1) || (x == 1 && y == 0) || (x == 1 && y == 2) ||
    (x == 2 && y == 1)
private def cmS4ForkRel (x y : Fin 3) : Bool := x == y || (x == 0 && (y == 1 || y == 2))
private def cmS4LeRel (x y : Fin 2) : Bool := decide (x ≤ y)
private def cmKTRel (x y : Fin 3) : Bool := x == y || (x == 0 && y == 1) || (x == 1 && y == 2)
private def cmK4Rel (x y : Fin 2) : Bool := x == 0 && y == 1

private lemma satFrame_ulift {L : CubeLogic} {n : ℕ} {R : Fin n → Fin n → Prop}
    (hR : L.SatFrame R) : L.SatFrame (fun x y : ULift.{v} (Fin n) ↦ R x.down y.down) := by
  rw [CubeLogic.satFrame_iff_conds] at hR ⊢
  exact ⟨fun h ↦ ⟨fun x ↦ (hR.1 h).refl x.down⟩,
    fun h ↦ ⟨fun _ _ hxy ↦ (hR.2.1 h).symm _ _ hxy⟩,
    fun h ↦ ⟨fun _ _ _ hxy hyz ↦ (hR.2.2 h).trans _ _ _ hxy hyz⟩⟩

private lemma relativeTruthD_ulift {n : ℕ} {S : Type u} (R : Fin n → Fin n → Prop)
    (V : S → Set (Fin n)) (x : ULift.{v} (Fin n)) (φ : PmlFormula S) :
    relativeTruthD Set.univ (fun a b : ULift.{v} (Fin n) ↦ R a.down b.down)
      (fun a ↦ {y | y.down ∈ V a}) x φ ↔ relativeTruthD Set.univ R V x.down φ := by
  induction φ generalizing x with
  | atm a => simp [relativeTruthD_atm]
  | neg φ ih => simp [relativeTruthD_neg, ih x]
  | imp φ ψ ihφ ihψ => simp [relativeTruthD_imp, ihφ x, ihψ x]
  | box φ ih =>
    simp only [relativeTruthD_box, Set.mem_univ, forall_true_left]
    exact ⟨fun h v hxv ↦ (ih ⟨v⟩).mp (h ⟨v⟩ hxv), fun h v hxv ↦ (ih v).mpr (h v.down hxv)⟩

private lemma refutes_cube_of_deep_fin {n : ℕ} {S : Type u} {L₀ L : CubeLogic} {i : Fin 10}
    {R₀ : Fin n → Fin n → Prop} (hR₀ : L₀.SatFrame R₀) (hsub : L.subLogic L₀ = true)
    (x₀ : Fin n) (V₀ : S → Set (Fin n)) (φ₀ ψ₀ : PmlFormula S)
    (hnot : ¬ relativeTruthD Set.univ R₀ V₀ x₀ (evalCubeFormulaDeep i φ₀ ψ₀)) :
    ¬ CubeValidMin.{v} L i ∧ ¬ CubeValidMax.{u, v} S L i ∧ ¬ CubeValidDeep.{u, v} S L i := by
  let R' : ULift.{v} (Fin n) → ULift.{v} (Fin n) → Prop := fun a b ↦ R₀ a.down b.down
  let V' : S → Set (ULift.{v} (Fin n)) := fun a ↦ {y | y.down ∈ V₀ a}
  have hRL : L.SatFrame R' := satFrame_ulift (CubeLogic.satFrame_of_subLogic hsub hR₀)
  have hnot' : ¬ relativeTruthD Set.univ R' V' ⟨x₀⟩ (evalCubeFormulaDeep i φ₀ ψ₀) :=
    fun h ↦ hnot ((relativeTruthD_ulift R₀ V₀ ⟨x₀⟩ (evalCubeFormulaDeep i φ₀ ψ₀)).mp h)
  let φm : MinShallowFormula (ULift.{v} (Fin n)) := fun y ↦ relativeTruthD Set.univ R' V' y φ₀
  let ψm : MinShallowFormula (ULift.{v} (Fin n)) := fun y ↦ relativeTruthD Set.univ R' V' y ψ₀
  have hnotM : ¬ relativeTruthM ⟨x₀⟩ (evalCubeFormulaMin i R' φm ψm) :=
    fun h ↦ hnot' ((relativeTruthD_evalCubeFormulaDeep_iff_min i R' V' φ₀ ψ₀ ⟨x₀⟩).mpr h)
  refine ⟨fun hmin ↦ hnotM (valM_iff.mp (hmin (ULift.{v} (Fin n)) R' hRL φm ψm) ⟨x₀⟩),
    fun hmax ↦ ?_, fun hdeep ↦ ?_⟩
  · have hs := hmax (ULift.{v} (Fin n)) R' hRL
      (fun _ _ _ y ↦ φm y) (fun _ _ _ y ↦ ψm y) Set.univ (fun _ ↦ ∅) ⟨x₀⟩ trivial
    exact hnotM ((evalCubeFormulaMax_const_iff_min i R' (fun _ ↦ ∅) φm ψm ⟨x₀⟩).mp hs)
  · exact hnot' (hdeep (ULift.{v} (Fin n)) R' hRL φ₀ ψ₀ Set.univ V' ⟨x₀⟩ trivial)

private lemma refutes_fin_bool {n : ℕ} {S : Type u} [Nonempty S] {L₀ L : CubeLogic}
    {i : Fin 10} {R₀ : Fin n → Fin n → Bool}
    (hR₀ : L₀.SatFrame (fun x y ↦ R₀ x y = true)) (hsub : L.subLogic L₀ = true)
    (x₀ : Fin n) (B₀ : Fin n → Bool) (flipφ : Bool)
    (hnot : ¬ evalCubeFormulaMin i (fun x y ↦ R₀ x y = true)
      (fun y ↦ if flipφ then B₀ y ≠ true else B₀ y = true) (fun y ↦ B₀ y = true) x₀) :
    ¬ CubeValidMin.{v} L i ∧ ¬ CubeValidMax.{u, v} S L i ∧ ¬ CubeValidDeep.{u, v} S L i := by
  obtain ⟨p₀⟩ := ‹Nonempty S›
  let φ₀ : PmlFormula S := if flipφ then .neg (.atm p₀) else .atm p₀
  refine refutes_cube_of_deep_fin hR₀ hsub x₀ (fun _ ↦ {y | B₀ y = true}) φ₀ (.atm p₀) ?_
  rw [relativeTruthD_evalCubeFormulaDeep_iff_min, relativeTruthM_iff]
  have hφ : (fun y ↦ relativeTruthD Set.univ (fun x y ↦ R₀ x y = true)
      (fun _ ↦ {y | B₀ y = true}) y φ₀) =
      (fun y ↦ if flipφ then B₀ y ≠ true else B₀ y = true) := by
    funext y; cases flipφ <;> simp [φ₀, relativeTruthD_neg, relativeTruthD_atm, Set.mem_ofPred_eq]
  have hψ : (fun y ↦ relativeTruthD Set.univ (fun x y ↦ R₀ x y = true)
      (fun _ ↦ {y | B₀ y = true}) y (.atm p₀)) = (fun y ↦ B₀ y = true) := by
    funext y; simp [relativeTruthD_atm, Set.mem_ofPred_eq]
  simpa only [hφ, hψ] using hnot

private lemma subLogic_of_holds_false (i : Fin 10) (L L₀ : CubeLogic)
    (hfalse : cubeFormulaHoldsIn i L = false)
    (hok : ∀ L' : CubeLogic, cubeFormulaHoldsIn i L' = false → L'.subLogic L₀ = true) :
    L.subLogic L₀ = true := hok L hfalse

private lemma subLogic_KTB_or_S4_of_and {i : Fin 10} {L : CubeLogic}
    (hfalse : cubeFormulaHoldsIn i L = false)
    (hB : ∀ L' : CubeLogic, L'.hasB = true → cubeFormulaHoldsIn i L' = false →
      L'.subLogic .KTB = true)
    (hnB : ∀ L' : CubeLogic, L'.hasB ≠ true → cubeFormulaHoldsIn i L' = false →
      L'.subLogic .S4 = true) :
    (L.hasB = true → L.subLogic .KTB = true) ∧ (L.hasB ≠ true → L.subLogic .S4 = true) :=
  ⟨fun hb ↦ hB L hb hfalse, fun hnb ↦ hnB L hnb hfalse⟩

private lemma refutes_cube_of_holds_false {S : Type u} [Nonempty S] {i : Fin 10} {L : CubeLogic}
    (hfalse : cubeFormulaHoldsIn i L = false) :
    ¬ CubeValidMin.{v} L i ∧ ¬ CubeValidMax.{u, v} S L i ∧ ¬ CubeValidDeep.{u, v} S L i := by
  have hKTB : CubeLogic.SatFrame .KTB (fun x y ↦ cmKTBRel x y = true) :=
    (CubeLogic.satFrame_KTB _).mpr ⟨⟨by decide⟩, ⟨by decide⟩⟩
  have hS4F : CubeLogic.SatFrame .S4 (fun x y ↦ cmS4ForkRel x y = true) :=
    (CubeLogic.satFrame_S4 _).mpr ⟨⟨by decide⟩, ⟨by decide⟩⟩
  have hS4L : CubeLogic.SatFrame .S4 (fun x y ↦ cmS4LeRel x y = true) :=
    (CubeLogic.satFrame_S4 _).mpr ⟨⟨by decide⟩, ⟨by decide⟩⟩
  have hKT : CubeLogic.SatFrame .KT (fun x y ↦ cmKTRel x y = true) :=
    (CubeLogic.satFrame_KT _).mpr ⟨by decide⟩
  have hK4 : CubeLogic.SatFrame .K4 (fun x y ↦ cmK4Rel x y = true) :=
    (CubeLogic.satFrame_K4 _).mpr ⟨by decide⟩
  have hKB4 : CubeLogic.SatFrame .KB4 (fun x y : Fin 1 ↦ (x != y) = true) :=
    (CubeLogic.satFrame_KB4 _).mpr ⟨⟨by decide⟩, ⟨by decide⟩⟩
  cases i using fin10_elim
  · exact refutes_fin_bool hKTB
      (subLogic_of_holds_false 0 L .KTB hfalse fun L' ↦ by cases L' <;> decide)
      0 (fun y ↦ y == 2) false (by simp only [evalCubeFormulaMin_def, F1m_apply]; decide)
  · exact refutes_fin_bool hS4F
      (subLogic_of_holds_false 1 L .S4 hfalse fun L' ↦ by cases L' <;> decide)
      0 (fun y ↦ y == 1) false (by simp only [evalCubeFormulaMin_def, F2m_apply]; decide)
  · have hsp := subLogic_KTB_or_S4_of_and hfalse
      (fun L' ↦ by cases L' <;> decide) (fun L' ↦ by cases L' <;> decide)
    by_cases hb : L.hasB = true
    · exact refutes_fin_bool hKTB (hsp.1 hb) 1 (fun y ↦ y == 1 || y == 2) false
        (by simp only [evalCubeFormulaMin_def, F3m_apply]; decide)
    · exact refutes_fin_bool hS4L (hsp.2 hb) 0 (fun y ↦ y == 1) false
        (by simp only [evalCubeFormulaMin_def, F3m_apply]; decide)
  · exact refutes_fin_bool hKT
      (subLogic_of_holds_false 3 L .KT hfalse fun L' ↦ by cases L' <;> decide)
      0 (fun y ↦ y == 2) false (by simp only [evalCubeFormulaMin_def, F4m_apply]; decide)
  · exact refutes_fin_bool hKTB
      (subLogic_of_holds_false 4 L .KTB hfalse fun L' ↦ by cases L' <;> decide)
      0 (fun y ↦ y == 2) true (by simp only [evalCubeFormulaMin_def, F5m_apply]; decide)
  · have hsp := subLogic_KTB_or_S4_of_and hfalse
      (fun L' ↦ by cases L' <;> decide) (fun L' ↦ by cases L' <;> decide)
    by_cases hb : L.hasB = true
    · exact refutes_fin_bool hKTB (hsp.1 hb) 1 (fun y ↦ y == 0) false
        (by simp only [evalCubeFormulaMin_def, F6m_apply]; decide)
    · exact refutes_fin_bool hS4L (hsp.2 hb) 0 (fun y ↦ y == 0) false
        (by simp only [evalCubeFormulaMin_def, F6m_apply]; decide)
  · have hsp := subLogic_KTB_or_S4_of_and hfalse
      (fun L' ↦ by cases L' <;> decide) (fun L' ↦ by cases L' <;> decide)
    by_cases hb : L.hasB = true
    · exact refutes_fin_bool hKTB (hsp.1 hb) 1 (fun y ↦ y == 0) false
        (by simp only [evalCubeFormulaMin_def, F7m_apply]; decide)
    · exact refutes_fin_bool hS4L (hsp.2 hb) 0 (fun y ↦ y == 0) false
        (by simp only [evalCubeFormulaMin_def, F7m_apply]; decide)
  · exact refutes_fin_bool hK4
      (subLogic_of_holds_false 7 L .K4 hfalse fun L' ↦ by cases L' <;> decide)
      0 (fun _ ↦ false) false (by simp only [evalCubeFormulaMin_def, F8m_apply]; decide)
  · exact refutes_fin_bool hKB4
      (subLogic_of_holds_false 8 L .KB4 hfalse fun L' ↦ by cases L' <;> decide)
      0 (fun _ ↦ false) false (by simp only [evalCubeFormulaMin_def, F9m_apply]; decide)
  · exact refutes_fin_bool hKB4
      (subLogic_of_holds_false 9 L .KB4 hfalse fun L' ↦ by cases L' <;> decide)
      0 (fun _ ↦ false) false (by simp only [evalCubeFormulaMin_def, F10m_apply]; decide)

/-- Unified 80-pair semantic cube classification in minimal shallow HOL. -/
theorem cubeFormula_valid_min_iff (i : Fin 10) (L : CubeLogic) :
    CubeValidMin.{v} L i ↔ cubeFormulaHoldsIn i L = true := by
  refine ⟨fun h ↦ ?_, fun h w R hR φ ψ ↦ holds_evalCubeFormulaMin h hR φ ψ⟩
  cases hval : cubeFormulaHoldsIn i L with
  | true => rfl
  | false => exact absurd h ((refutes_cube_of_holds_false (S := PUnit.{1}) hval).1)

/-- Unified 80-pair syntactic cube classification in minimal shallow HOL. -/
theorem cubeFormula_axValid_min_iff (i : Fin 10) (L : CubeLogic) :
    CubeAxValidMin.{v} L i ↔ cubeFormulaHoldsIn i L = true :=
  (cubeAxValidMin_iff_cubeValidMin L i).trans (cubeFormula_valid_min_iff i L)

/-- Unified 80-pair semantic cube classification in maximal shallow HOL. -/
theorem cubeFormula_valid_max_iff (S : Type u) (i : Fin 10) (L : CubeLogic) :
    CubeValidMax.{u, v} S L i ↔ cubeFormulaHoldsIn i L = true := by
  refine ⟨fun h ↦ ?_, fun h w R hR φ ψ W V ↦ holds_evalCubeFormulaMax h hR φ ψ W V⟩
  cases hval : cubeFormulaHoldsIn i L with
  | true => rfl
  | false =>
    have hmin : CubeValidMin.{v} L i := fun w R hR φ ψ ↦ valM_iff.mpr fun x ↦
      (evalCubeFormulaMax_const_iff_min (S := S) i R (fun _ ↦ ∅) φ ψ x).mp
        (h w R hR (fun _ _ _ y ↦ φ y) (fun _ _ _ y ↦ ψ y) Set.univ (fun _ ↦ ∅) x trivial)
    exact absurd hmin ((refutes_cube_of_holds_false (S := PUnit.{1}) hval).1)

/-- Unified 80-pair syntactic cube classification in maximal shallow HOL. -/
theorem cubeFormula_axValid_max_iff (S : Type u) (L : CubeLogic) (i : Fin 10) :
    CubeAxValidMax.{u, v} S L i ↔ cubeFormulaHoldsIn i L = true :=
  (cubeAxValidMax_iff_cubeValidMax S L i).trans (cubeFormula_valid_max_iff S i L)

/-- Unified 80-pair semantic cube classification in the deep embedding for nonempty `S`. -/
theorem cubeFormula_valid_deep_iff (S : Type u) [Nonempty S] (i : Fin 10) (L : CubeLogic) :
    CubeValidDeep.{u, v} S L i ↔ cubeFormulaHoldsIn i L = true := by
  refine ⟨fun h ↦ ?_, fun h w R hR φ ψ W V ↦ holds_evalCubeFormulaDeep h hR φ ψ W V⟩
  cases hval : cubeFormulaHoldsIn i L with
  | true => rfl
  | false => exact absurd h ((refutes_cube_of_holds_false (S := S) hval).2.2)

/-- Unified 80-pair syntactic cube classification in the deep embedding for nonempty `S`. -/
theorem cubeFormula_axValid_deep_iff (S : Type u) [Nonempty S] (i : Fin 10) (L : CubeLogic) :
    CubeAxValidDeep.{u, v} S L i ↔ cubeFormulaHoldsIn i L = true :=
  (cubeAxValidDeep_iff_cubeValidDeep S L i).trans (cubeFormula_valid_deep_iff S i L)

end CubeClassification

/-! ### Explicit per-formula cube classification corollaries -/

section PerFormulaCubeCorollaries

private lemma cube_valid_min_unary {L : CubeLogic} {i : Fin 10}
    (F : ∀ w : Type v, (w → w → Prop) → MinShallowFormula w → MinShallowFormula w)
    (hF : ∀ w R φ ψ, evalCubeFormulaMin i R φ ψ = F w R φ) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R → ∀ φ, ValM (F w R φ)) ↔
      cubeFormulaHoldsIn i L = true := by
  have h := cubeFormula_valid_min_iff.{v} i L; rw [cubeValidMin_def] at h
  refine ⟨fun h1 ↦ h.mp fun w R hR φ ψ ↦ hF w R φ ψ ▸ h1 w R hR φ, fun h1 w R hR φ ↦ ?_⟩
  exact hF w R φ (fun _ ↦ False) ▸ h.mpr h1 w R hR φ (fun _ ↦ False)

private lemma cube_valid_max_unary {S : Type u} {L : CubeLogic} {i : Fin 10}
    (F : ∀ w : Type v, MaxShallowFormula S w → MaxShallowFormula S w)
    (hF : ∀ (w : Type v) (φ ψ : MaxShallowFormula S w), evalCubeFormulaMax i φ ψ = F w φ) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R →
      ∀ (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (F w φ)) ↔
      cubeFormulaHoldsIn i L = true := by
  have h := cubeFormula_valid_max_iff.{u, v} S i L; rw [cubeValidMax_def] at h
  refine ⟨fun h1 ↦ h.mp fun w R hR φ ψ W V x hx ↦ hF w φ ψ ▸ h1 w R hR φ W V x hx,
    fun h1 w R hR φ W V x hx ↦ ?_⟩
  exact hF w φ (fun _ _ _ _ ↦ False) ▸
    h.mpr h1 w R hR φ (fun _ _ _ _ ↦ False) W V x hx

private lemma cube_valid_deep_unary {S : Type u} [Nonempty S] {L : CubeLogic} {i : Fin 10}
    (F : PmlFormula S → PmlFormula S) (hF : ∀ φ ψ, evalCubeFormulaDeep i φ ψ = F φ) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R → ∀ (φ : PmlFormula S)
      (W : Set w) (V : S → Set w), ∀ x ∈ W, relativeTruthD W R V x (F φ)) ↔
      cubeFormulaHoldsIn i L = true := by
  obtain ⟨p₀⟩ := ‹Nonempty S›
  have h := cubeFormula_valid_deep_iff.{u, v} S i L; rw [cubeValidDeep_def] at h
  refine ⟨fun h1 ↦ h.mp fun w R hR φ ψ W V x hx ↦ hF φ ψ ▸ h1 w R hR φ W V x hx,
    fun h1 w R hR φ W V x hx ↦ hF φ (.atm p₀) ▸ h.mpr h1 w R hR φ (.atm p₀) W V x hx⟩

/-- Weakest-logic classification of $F_1$ in minimal shallow HOL (`K4`). -/
theorem cube_valid_F1_min (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R → ∀ φ, ValM (F1m R φ)) ↔ L.has4 = true := by
  simpa only [cubeFormulaHoldsIn_def] using
    cube_valid_min_unary.{v} (L := L) (i := 0) (fun _ R φ ↦ F1m R φ)
      fun _ R φ ψ ↦ evalCubeFormulaMin_def 0 R φ ψ
/-- Weakest-logic classification of $F_2$ in minimal shallow HOL (`KB`). -/
theorem cube_valid_F2_min (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R → ∀ φ, ValM (F2m R φ)) ↔ L.hasB = true := by
  simpa only [cubeFormulaHoldsIn_def] using
    cube_valid_min_unary.{v} (L := L) (i := 1) (fun _ R φ ↦ F2m R φ)
      fun _ R φ ψ ↦ evalCubeFormulaMin_def 1 R φ ψ
/-- Weakest-logic classification of $F_3$ in minimal shallow HOL (`KB4`). -/
theorem cube_valid_F3_min (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R → ∀ φ, ValM (F3m R φ)) ↔
      (L.hasB && L.has4) = true := by
  simpa only [cubeFormulaHoldsIn_def] using
    cube_valid_min_unary.{v} (L := L) (i := 2) (fun _ R φ ↦ F3m R φ)
      fun _ R φ ψ ↦ evalCubeFormulaMin_def 2 R φ ψ
/-- Weakest-logic classification of $F_4$ in minimal shallow HOL (`KB` or `K4`). -/
theorem cube_valid_F4_min (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R → ∀ φ, ValM (F4m R φ)) ↔
      (L.hasB || L.has4) = true := by
  simpa only [cubeFormulaHoldsIn_def] using
    cube_valid_min_unary.{v} (L := L) (i := 3) (fun _ R φ ↦ F4m R φ)
      fun _ R φ ψ ↦ evalCubeFormulaMin_def 3 R φ ψ
/-- Weakest-logic classification of $F_5$ in minimal shallow HOL (`K4`). -/
theorem cube_valid_F5_min (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R → ∀ φ ψ, ValM (F5m R φ ψ)) ↔
      L.has4 = true := by
  simpa only [cubeValidMin_def, evalCubeFormulaMin_def, cubeFormulaHoldsIn_def] using
    cubeFormula_valid_min_iff.{v} 4 L
/-- Weakest-logic classification of $F_6$ in minimal shallow HOL (`KB4`). -/
theorem cube_valid_F6_min (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R → ∀ φ ψ, ValM (F6m R φ ψ)) ↔
      (L.hasB && L.has4) = true := by
  simpa only [cubeValidMin_def, evalCubeFormulaMin_def, cubeFormulaHoldsIn_def] using
    cubeFormula_valid_min_iff.{v} 5 L
/-- Weakest-logic classification of $F_7$ in minimal shallow HOL (`KB4`). -/
theorem cube_valid_F7_min (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R → ∀ φ, ValM (F7m R φ)) ↔
      (L.hasB && L.has4) = true := by
  simpa only [cubeFormulaHoldsIn_def] using
    cube_valid_min_unary.{v} (L := L) (i := 6) (fun _ R φ ↦ F7m R φ)
      fun _ R φ ψ ↦ evalCubeFormulaMin_def 6 R φ ψ
/-- Weakest-logic classification of $F_8$ in minimal shallow HOL (`KT` or `KB`). -/
theorem cube_valid_F8_min (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R → ∀ φ, ValM (F8m R φ)) ↔
      (L.hasT || L.hasB) = true := by
  simpa only [cubeFormulaHoldsIn_def] using
    cube_valid_min_unary.{v} (L := L) (i := 7) (fun _ R φ ↦ F8m R φ)
      fun _ R φ ψ ↦ evalCubeFormulaMin_def 7 R φ ψ
/-- Weakest-logic classification of $F_9$ in minimal shallow HOL (`KT`). -/
theorem cube_valid_F9_min (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R → ∀ φ, ValM (F9m R φ)) ↔ L.hasT = true := by
  simpa only [cubeFormulaHoldsIn_def] using
    cube_valid_min_unary.{v} (L := L) (i := 8) (fun _ R φ ↦ F9m R φ)
      fun _ R φ ψ ↦ evalCubeFormulaMin_def 8 R φ ψ
/-- Weakest-logic classification of $F_{10}$ in minimal shallow HOL (`KT`). -/
theorem cube_valid_F10_min (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R → ∀ φ ψ, ValM (F10m R φ ψ)) ↔
      L.hasT = true := by
  simpa only [cubeValidMin_def, evalCubeFormulaMin_def, cubeFormulaHoldsIn_def] using
    cubeFormula_valid_min_iff.{v} 9 L

/-- Weakest-logic classification of $F_1$ in maximal shallow HOL (`K4`). -/
theorem cube_valid_F1_max (S : Type u) (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R →
      ∀ (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (F1s φ)) ↔ L.has4 = true := by
  simpa only [cubeFormulaHoldsIn_def] using
    cube_valid_max_unary.{u, v} (S := S) (L := L) (i := 0) (fun _ φ ↦ F1s φ)
      fun _ φ ψ ↦ evalCubeFormulaMax_def 0 φ ψ
/-- Weakest-logic classification of $F_2$ in maximal shallow HOL (`KB`). -/
theorem cube_valid_F2_max (S : Type u) (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R →
      ∀ (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (F2s φ)) ↔ L.hasB = true := by
  simpa only [cubeFormulaHoldsIn_def] using
    cube_valid_max_unary.{u, v} (S := S) (L := L) (i := 1) (fun _ φ ↦ F2s φ)
      fun _ φ ψ ↦ evalCubeFormulaMax_def 1 φ ψ
/-- Weakest-logic classification of $F_3$ in maximal shallow HOL (`KB4`). -/
theorem cube_valid_F3_max (S : Type u) (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R →
      ∀ (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (F3s φ)) ↔ (L.hasB && L.has4) = true := by
  simpa only [cubeFormulaHoldsIn_def] using
    cube_valid_max_unary.{u, v} (S := S) (L := L) (i := 2) (fun _ φ ↦ F3s φ)
      fun _ φ ψ ↦ evalCubeFormulaMax_def 2 φ ψ
/-- Weakest-logic classification of $F_4$ in maximal shallow HOL (`KB` or `K4`). -/
theorem cube_valid_F4_max (S : Type u) (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R →
      ∀ (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (F4s φ)) ↔ (L.hasB || L.has4) = true := by
  simpa only [cubeFormulaHoldsIn_def] using
    cube_valid_max_unary.{u, v} (S := S) (L := L) (i := 3) (fun _ φ ↦ F4s φ)
      fun _ φ ψ ↦ evalCubeFormulaMax_def 3 φ ψ
/-- Weakest-logic classification of $F_5$ in maximal shallow HOL (`K4`). -/
theorem cube_valid_F5_max (S : Type u) (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R →
      ∀ (φ ψ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (F5s φ ψ)) ↔ L.has4 = true := by
  simpa only [cubeValidMax_def, evalCubeFormulaMax_def, cubeFormulaHoldsIn_def] using
    cubeFormula_valid_max_iff.{u, v} S 4 L
/-- Weakest-logic classification of $F_6$ in maximal shallow HOL (`KB4`). -/
theorem cube_valid_F6_max (S : Type u) (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R →
      ∀ (φ ψ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (F6s φ ψ)) ↔ (L.hasB && L.has4) = true := by
  simpa only [cubeValidMax_def, evalCubeFormulaMax_def, cubeFormulaHoldsIn_def] using
    cubeFormula_valid_max_iff.{u, v} S 5 L
/-- Weakest-logic classification of $F_7$ in maximal shallow HOL (`KB4`). -/
theorem cube_valid_F7_max (S : Type u) (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R →
      ∀ (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (F7s φ)) ↔ (L.hasB && L.has4) = true := by
  simpa only [cubeFormulaHoldsIn_def] using
    cube_valid_max_unary.{u, v} (S := S) (L := L) (i := 6) (fun _ φ ↦ F7s φ)
      fun _ φ ψ ↦ evalCubeFormulaMax_def 6 φ ψ
/-- Weakest-logic classification of $F_8$ in maximal shallow HOL (`KT` or `KB`). -/
theorem cube_valid_F8_max (S : Type u) (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R →
      ∀ (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (F8s φ)) ↔ (L.hasT || L.hasB) = true := by
  simpa only [cubeFormulaHoldsIn_def] using
    cube_valid_max_unary.{u, v} (S := S) (L := L) (i := 7) (fun _ φ ↦ F8s φ)
      fun _ φ ψ ↦ evalCubeFormulaMax_def 7 φ ψ
/-- Weakest-logic classification of $F_9$ in maximal shallow HOL (`KT`). -/
theorem cube_valid_F9_max (S : Type u) (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R →
      ∀ (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (F9s φ)) ↔ L.hasT = true := by
  simpa only [cubeFormulaHoldsIn_def] using
    cube_valid_max_unary.{u, v} (S := S) (L := L) (i := 8) (fun _ φ ↦ F9s φ)
      fun _ φ ψ ↦ evalCubeFormulaMax_def 8 φ ψ
/-- Weakest-logic classification of $F_{10}$ in maximal shallow HOL (`KT`). -/
theorem cube_valid_F10_max (S : Type u) (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R →
      ∀ (φ ψ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (F10s φ ψ)) ↔ L.hasT = true := by
  simpa only [cubeValidMax_def, evalCubeFormulaMax_def, cubeFormulaHoldsIn_def] using
    cubeFormula_valid_max_iff.{u, v} S 9 L

/-- Weakest-logic classification of $F_1$ in the deep embedding (`K4`). -/
theorem cube_valid_F1_deep (S : Type u) [Nonempty S] (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R → ∀ (φ : PmlFormula S)
      (W : Set w) (V : S → Set w), ∀ x ∈ W, relativeTruthD W R V x (F1d φ)) ↔ L.has4 = true := by
  simpa only [cubeFormulaHoldsIn_def] using
    cube_valid_deep_unary.{u, v} (S := S) (L := L) (i := 0) F1d
      fun φ ψ ↦ evalCubeFormulaDeep_def 0 φ ψ
/-- Weakest-logic classification of $F_2$ in the deep embedding (`KB`). -/
theorem cube_valid_F2_deep (S : Type u) [Nonempty S] (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R → ∀ (φ : PmlFormula S)
      (W : Set w) (V : S → Set w), ∀ x ∈ W, relativeTruthD W R V x (F2d φ)) ↔ L.hasB = true := by
  simpa only [cubeFormulaHoldsIn_def] using
    cube_valid_deep_unary.{u, v} (S := S) (L := L) (i := 1) F2d
      fun φ ψ ↦ evalCubeFormulaDeep_def 1 φ ψ
/-- Weakest-logic classification of $F_3$ in the deep embedding (`KB4`). -/
theorem cube_valid_F3_deep (S : Type u) [Nonempty S] (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R → ∀ (φ : PmlFormula S)
      (W : Set w) (V : S → Set w), ∀ x ∈ W, relativeTruthD W R V x (F3d φ)) ↔
      (L.hasB && L.has4) = true := by
  simpa only [cubeFormulaHoldsIn_def] using
    cube_valid_deep_unary.{u, v} (S := S) (L := L) (i := 2) F3d
      fun φ ψ ↦ evalCubeFormulaDeep_def 2 φ ψ
/-- Weakest-logic classification of $F_4$ in the deep embedding (`KB` or `K4`). -/
theorem cube_valid_F4_deep (S : Type u) [Nonempty S] (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R → ∀ (φ : PmlFormula S)
      (W : Set w) (V : S → Set w), ∀ x ∈ W, relativeTruthD W R V x (F4d φ)) ↔
      (L.hasB || L.has4) = true := by
  simpa only [cubeFormulaHoldsIn_def] using
    cube_valid_deep_unary.{u, v} (S := S) (L := L) (i := 3) F4d
      fun φ ψ ↦ evalCubeFormulaDeep_def 3 φ ψ
/-- Weakest-logic classification of $F_5$ in the deep embedding (`K4`). -/
theorem cube_valid_F5_deep (S : Type u) [Nonempty S] (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R → ∀ (φ ψ : PmlFormula S)
      (W : Set w) (V : S → Set w), ∀ x ∈ W, relativeTruthD W R V x (F5d φ ψ)) ↔
      L.has4 = true := by
  simpa only [cubeValidDeep_def, evalCubeFormulaDeep_def, cubeFormulaHoldsIn_def] using
    cubeFormula_valid_deep_iff.{u, v} S 4 L
/-- Weakest-logic classification of $F_6$ in the deep embedding (`KB4`). -/
theorem cube_valid_F6_deep (S : Type u) [Nonempty S] (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R → ∀ (φ ψ : PmlFormula S)
      (W : Set w) (V : S → Set w), ∀ x ∈ W, relativeTruthD W R V x (F6d φ ψ)) ↔
      (L.hasB && L.has4) = true := by
  simpa only [cubeValidDeep_def, evalCubeFormulaDeep_def, cubeFormulaHoldsIn_def] using
    cubeFormula_valid_deep_iff.{u, v} S 5 L
/-- Weakest-logic classification of $F_7$ in the deep embedding (`KB4`). -/
theorem cube_valid_F7_deep (S : Type u) [Nonempty S] (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R → ∀ (φ : PmlFormula S)
      (W : Set w) (V : S → Set w), ∀ x ∈ W, relativeTruthD W R V x (F7d φ)) ↔
      (L.hasB && L.has4) = true := by
  simpa only [cubeFormulaHoldsIn_def] using
    cube_valid_deep_unary.{u, v} (S := S) (L := L) (i := 6) F7d
      fun φ ψ ↦ evalCubeFormulaDeep_def 6 φ ψ
/-- Weakest-logic classification of $F_8$ in the deep embedding (`KT` or `KB`). -/
theorem cube_valid_F8_deep (S : Type u) [Nonempty S] (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R → ∀ (φ : PmlFormula S)
      (W : Set w) (V : S → Set w), ∀ x ∈ W, relativeTruthD W R V x (F8d φ)) ↔
      (L.hasT || L.hasB) = true := by
  simpa only [cubeFormulaHoldsIn_def] using
    cube_valid_deep_unary.{u, v} (S := S) (L := L) (i := 7) F8d
      fun φ ψ ↦ evalCubeFormulaDeep_def 7 φ ψ
/-- Weakest-logic classification of $F_9$ in the deep embedding (`KT`). -/
theorem cube_valid_F9_deep (S : Type u) [Nonempty S] (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R → ∀ (φ : PmlFormula S)
      (W : Set w) (V : S → Set w), ∀ x ∈ W, relativeTruthD W R V x (F9d φ)) ↔ L.hasT = true := by
  simpa only [cubeFormulaHoldsIn_def] using
    cube_valid_deep_unary.{u, v} (S := S) (L := L) (i := 8) F9d
      fun φ ψ ↦ evalCubeFormulaDeep_def 8 φ ψ
/-- Weakest-logic classification of $F_{10}$ in the deep embedding (`KT`). -/
theorem cube_valid_F10_deep (S : Type u) [Nonempty S] (L : CubeLogic) :
    (∀ (w : Type v) (R : w → w → Prop), L.SatFrame R → ∀ (φ ψ : PmlFormula S)
      (W : Set w) (V : S → Set w), ∀ x ∈ W, relativeTruthD W R V x (F10d φ ψ)) ↔
      L.hasT = true := by
  simpa only [cubeValidDeep_def, evalCubeFormulaDeep_def, cubeFormulaHoldsIn_def] using
    cubeFormula_valid_deep_iff.{u, v} S 9 L

end PerFormulaCubeCorollaries

end Papers.arxiv_2502_19311
