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

public import Papers.arxiv_2502_19311.Embeddings

/-!
# The Löb Axiom across Deep and Shallow Modal Embeddings

Formalization of the Section 8 and Appendix Isabelle/HOL tests for the Gödel–Löb provability
axiom (`PMLinHOL_shallow_minimal_Loeb_tests.thy`, `PMLinHOL_shallow_Loeb_tests.thy`, and
`PMLinHOL_deep_Loeb_tests.thy`) from Christoph Benzmüller, *Faithful Logic Embeddings in HOL --
Deep and Shallow* (`arXiv:2502.19311v3`), together with bridges to `UnimodalFormula.loebFormula`
in `PaperLib.Logic.NonClassical.KripkeSemantics`.

## Main declarations

- `loebD`, `loebS`, `loebM`: Löb axiom formulas in deep, maximal shallow, and minimal shallow HOL.
- `loeb1_min`, `loeb2_min`, `loeb3a_min`, `loeb3b_min`, `loeb3_min`, `loeb3c_min`: countermodel,
  soundness, completeness, characterization (`ConverseWf R ∧ IsTrans w R`), and irreflexivity
  in minimal shallow HOL.
- `loeb1_max`, `loeb2_max`, `loeb3a_max`, `loeb3b_max`, `loeb3_max`, `loeb3c_max`: analogous
  results in maximal shallow HOL.
- `loeb1_deep`, `loeb2_deep`, `loeb3a_deep`, `loeb3b_deep`, `loeb3_deep`, `loeb3c_deep`: analogous
  results in the deep embedding.
- `loeb_deep_iff_unimodal_frameValid`, `loeb_min_iff_unimodal_frameValid`,
  `loeb_max_iff_unimodal_frameValid`: bridges to `UnimodalFormula.FrameValid`.
-/

public section

namespace Papers.arxiv_2502_19311

universe u v

/-! ### The Löb axiom across deep and shallow embeddings -/

section LoebDefinitions

variable {S : Type u} {w : Type v}

/-- Deeply embedded Löb axiom
$\Box^d(\Box^d \varphi \supset^d \varphi) \supset^d \Box^d \varphi$. -/
def loebD (φ : PmlFormula S) : PmlFormula S := .imp (.box (.imp (.box φ) φ)) (.box φ)
/-- Definitional expansion of `loebD`. -/
lemma loebD_def (φ : PmlFormula S) :
    loebD φ = .imp (.box (.imp (.box φ) φ)) (.box φ) := by rfl
/-- Evaluation of `loebD` in a Kripke model $\langle W, R, V \rangle$ at world `x`. -/
@[simp, grind =] theorem relativeTruthD_loebD {W : Set w} {R : w → w → Prop} {V : S → Set w}
    {x : w} {φ : PmlFormula S} :
    relativeTruthD W R V x (loebD φ) ↔
      (∀ v ∈ W, R x v → (∀ u ∈ W, R v u → relativeTruthD W R V u φ) →
        relativeTruthD W R V v φ) →
      ∀ v ∈ W, R x v → relativeTruthD W R V v φ := by
  rw [loebD_def, relativeTruthD_imp, relativeTruthD_box, relativeTruthD_box]
  simp only [relativeTruthD_imp, relativeTruthD_box]

/-- Deep Löb axiom translates via `toUnimodalFormula` to `UnimodalFormula.loebFormula`. -/
theorem toUnimodalFormula_loebD_atm (p : S) :
    toUnimodalFormula (loebD (.atm p)) = UnimodalFormula.loebFormula p := by
  rw [loebD_def, toUnimodalFormula_imp, toUnimodalFormula_box, toUnimodalFormula_imp,
    toUnimodalFormula_box, toUnimodalFormula_atm, UnimodalFormula.loebFormula_def]

/-- Maximal shallow Löb axiom
$\Box^s(\Box^s \varphi \supset^s \varphi) \supset^s \Box^s \varphi$. -/
def loebS (φ : MaxShallowFormula S w) : MaxShallowFormula S w :=
  impS (boxS (impS (boxS φ) φ)) (boxS φ)
/-- Definitional expansion of `loebS`. -/
lemma loebS_def (φ : MaxShallowFormula S w) :
    loebS φ = impS (boxS (impS (boxS φ) φ)) (boxS φ) := by rfl
/-- Evaluation of `loebS` on `(W, R, V, x)`. -/
@[simp, grind =] theorem loebS_apply {φ : MaxShallowFormula S w} {W : Set w} {R : w → w → Prop}
    {V : S → Set w} {x : w} :
    loebS φ W R V x ↔
      (∀ v ∈ W, R x v → (∀ u ∈ W, R v u → φ W R V u) → φ W R V v) →
      ∀ v ∈ W, R x v → φ W R V v := by
  rw [loebS_def, impS_apply, boxS_apply, boxS_apply]
  simp only [impS_apply, boxS_apply]

/-- Minimal shallow Löb axiom
$\Box^m(\Box^m \varphi \supset^m \varphi) \supset^m \Box^m \varphi$. -/
def loebM (R : w → w → Prop) (φ : MinShallowFormula w) : MinShallowFormula w :=
  impM (boxM R (impM (boxM R φ) φ)) (boxM R φ)
/-- Definitional expansion of `loebM`. -/
lemma loebM_def (R : w → w → Prop) (φ : MinShallowFormula w) :
    loebM R φ = impM (boxM R (impM (boxM R φ) φ)) (boxM R φ) := by rfl
/-- Evaluation of `loebM` at world `x`. -/
@[simp, grind =] theorem loebM_apply {R : w → w → Prop} {φ : MinShallowFormula w} {x : w} :
    loebM R φ x ↔
      (∀ v : w, R x v → (∀ u : w, R v u → φ u) → φ v) → ∀ v : w, R x v → φ v := by
  rw [loebM_def, impM_apply, boxM_apply, boxM_apply]
  simp only [impM_apply, boxM_apply]

end LoebDefinitions

section LoebCores

private lemma loeb_sound_core {w : Type v} {W : Set w} {R : w → w → Prop} {P : w → Prop}
    (h : ConverseWf R ∧ IsTrans w R) {x : w}
    (hPrem : ∀ v ∈ W, R x v → (∀ u ∈ W, R v u → P u) → P v) :
    ∀ v ∈ W, R x v → P v := by
  have hind : ∀ y, (∀ z, R y z → z ∈ W → R x z → P z) → y ∈ W → R x y → P y := fun y ih hy hxy ↦
    hPrem y hy hxy fun z hz hyz ↦ ih z hyz hz (h.2.trans _ _ _ hxy hyz)
  exact fun v hv hxv ↦
    converseWf_iff_forall_ind.mp h.1 (fun y ↦ y ∈ W → R x y → P y) hind v hv hxv

private lemma irreflexive_of_converseWf {w : Type v} {R : w → w → Prop} (hwf : ConverseWf R) :
    Std.Irrefl R := ⟨fun x hxx ↦ by
  obtain ⟨m, hm, hmMax⟩ := converseWf_iff_has_max.mp hwf {x} (Set.singleton_nonempty x)
  rw [Set.mem_singleton_iff] at hm; subst hm
  exact hmMax m (Set.mem_singleton m) hxx⟩

end LoebCores

section LoebMinShallow

variable {w : Type v}

/-- Disproof of general validity of the Löb axiom in minimal shallow HOL on a 1-world reflexive
countermodel (`nitpick[card w=1, card S=1]`). -/
theorem loeb1_min :
    ¬ (∀ (w : Type v) (R : w → w → Prop) (φ : MinShallowFormula w), ValM (loebM R φ)) := by
  intro h
  have h0 := valM_iff.mp (h (ULift.{v} (Fin 1)) (fun _ _ ↦ True) (fun _ ↦ False)) ⟨0⟩
  rw [relativeTruthM_iff, loebM_apply] at h0
  exact h0 (fun _ _ hbox ↦ hbox ⟨0⟩ trivial) ⟨0⟩ trivial

/-- Converse well-foundedness and transitivity of `R` imply Löb in minimal shallow HOL. -/
theorem loeb2_min {R : w → w → Prop} :
    ConverseWf R ∧ IsTrans w R → ∀ φ : MinShallowFormula w, ValM (loebM R φ) := by
  intro h φ; rw [valM_iff]; intro x; rw [relativeTruthM_iff, loebM_apply]; intro hPrem v hxv
  exact loeb_sound_core (W := Set.univ) h
    (fun u _ hxu hbu ↦ hPrem u hxu fun t hut ↦ hbu t trivial hut) v trivial hxv

/-- The Löb axiom in minimal shallow HOL implies converse well-foundedness of `R` (`Loeb3a`). -/
theorem loeb3a_min {R : w → w → Prop} :
    (∀ φ : MinShallowFormula w, ValM (loebM R φ)) → ConverseWf R := by
  intro h; rw [converseWf_iff_forall_ind]; intro P hInd x
  have hx := valM_iff.mp (h P) x; rw [relativeTruthM_iff, loebM_apply] at hx
  exact hInd x (hx fun v _ ↦ hInd v)

/-- The Löb axiom in minimal shallow HOL implies transitivity of `R` (`Loeb3b`, using
$\psi := \varphi \land \Box \varphi$). -/
theorem loeb3b_min {R : w → w → Prop} :
    (∀ φ : MinShallowFormula w, ValM (loebM R φ)) → IsTrans w R := by
  intro h; refine ⟨fun x y z hxy hyz ↦ ?_⟩
  let ψ : MinShallowFormula w := andM (fun v ↦ R x v) (boxM R (fun v ↦ R x v))
  have hx := valM_iff.mp (h ψ) x; rw [relativeTruthM_iff, loebM_apply] at hx
  have hPrem : ∀ v, R x v → (∀ u, R v u → ψ u) → ψ v := fun v hxv hvBox ↦ by
    dsimp only [ψ]; rw [andM_apply, boxM_apply]
    exact ⟨hxv, fun u hvu ↦ (andM_apply.mp (hvBox u hvu)).1⟩
  have hy := hx hPrem y hxy; dsimp only [ψ] at hy
  exact (boxM_apply.mp (andM_apply.mp hy).2) z hyz

/-- Characterization of the Löb axiom in minimal shallow HOL: converse well-foundedness and
transitivity of `R` (`Loeb3`). -/
theorem loeb3_min {R : w → w → Prop} :
    (ConverseWf R ∧ IsTrans w R) ↔ ∀ φ : MinShallowFormula w, ValM (loebM R φ) :=
  ⟨loeb2_min, fun h ↦ ⟨loeb3a_min h, loeb3b_min h⟩⟩

/-- The Löb axiom in minimal shallow HOL implies irreflexivity of `R` (`Loeb3c`). -/
theorem loeb3c_min {R : w → w → Prop} :
    (∀ φ : MinShallowFormula w, ValM (loebM R φ)) → Std.Irrefl R :=
  fun h ↦ irreflexive_of_converseWf (loeb3a_min h)

end LoebMinShallow

section LoebMaxShallow

variable {S : Type u}

/-- Disproof of general validity of the Löb axiom in maximal shallow HOL on a 1-world reflexive
countermodel (`nitpick[card w=1, card S=1]`). -/
theorem loeb1_max :
    ¬ (∀ (φ : ∀ {w : Type v}, MaxShallowFormula S w), ValS.{u, v} (fun {_} ↦ loebS φ)) := by
  intro h
  have h0 := valSOn_iff.mp (valSOn_of_valS (h (fun {_} _ _ _ _ ↦ False)) (ULift.{v} (Fin 1)))
    Set.univ (fun _ _ ↦ True) (fun _ ↦ ∅) ⟨0⟩ trivial
  rw [relativeTruthS_iff, loebS_apply] at h0
  exact h0 (fun _ _ _ hbox ↦ hbox ⟨0⟩ trivial trivial) ⟨0⟩ trivial trivial

variable {w : Type v}

/-- Converse well-foundedness and transitivity of `R` imply Löb in maximal shallow HOL. -/
theorem loeb2_max {R : w → w → Prop} :
    ConverseWf R ∧ IsTrans w R →
      ∀ (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (loebS φ) := by
  intro h φ W V x _; rw [relativeTruthS_iff, loebS_apply]
  intro hPrem v hvW hxv; exact loeb_sound_core h hPrem v hvW hxv

/-- The Löb axiom in maximal shallow HOL implies converse well-foundedness of `R` (`Loeb3a`). -/
theorem loeb3a_max {R : w → w → Prop} :
    (∀ (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (loebS φ)) → ConverseWf R := by
  intro h; rw [converseWf_iff_forall_ind]; intro P hInd x
  have hx := h (fun _ _ _ v ↦ P v) Set.univ (fun _ ↦ ∅) x trivial
  rw [relativeTruthS_iff, loebS_apply] at hx
  exact hInd x fun y hxy ↦ hx (fun v _ _ hv ↦ hInd v fun u hu ↦ hv u trivial hu) y trivial hxy

/-- The Löb axiom in maximal shallow HOL implies transitivity of `R` (`Loeb3b`, using
$\psi := \varphi \land \Box \varphi$). -/
theorem loeb3b_max {R : w → w → Prop} :
    (∀ (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (loebS φ)) → IsTrans w R := by
  intro h; refine ⟨fun x y z hxy hyz ↦ ?_⟩
  let base : MaxShallowFormula S w := fun _ _ _ v ↦ R x v
  let ψ : MaxShallowFormula S w := andS base (boxS base)
  have hx := h ψ Set.univ (fun _ ↦ ∅) x trivial; rw [relativeTruthS_iff, loebS_apply] at hx
  have hPrem : ∀ v ∈ Set.univ, R x v →
      (∀ u ∈ Set.univ, R v u → ψ Set.univ R (fun _ ↦ ∅) u) → ψ Set.univ R (fun _ ↦ ∅) v := by
    intro v _ hxv hvBox; dsimp only [ψ]; rw [andS_apply, boxS_apply]
    exact ⟨hxv, fun u _ hvu ↦ (andS_apply.mp (hvBox u trivial hvu)).1⟩
  have hy := hx hPrem y trivial hxy; dsimp only [ψ] at hy
  exact (boxS_apply.mp (andS_apply.mp hy).2) z trivial hyz

/-- Characterization of the Löb axiom in maximal shallow HOL: converse well-foundedness and
transitivity of `R` (`Loeb3`). -/
theorem loeb3_max {R : w → w → Prop} :
    (ConverseWf R ∧ IsTrans w R) ↔
      ∀ (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (loebS φ) :=
  ⟨loeb2_max, fun h ↦ ⟨loeb3a_max h, loeb3b_max h⟩⟩

/-- The Löb axiom in maximal shallow HOL implies irreflexivity of `R` (`Loeb3c`). -/
theorem loeb3c_max {R : w → w → Prop} :
    (∀ (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (loebS φ)) → Std.Irrefl R :=
  fun h ↦ irreflexive_of_converseWf (loeb3a_max h)

end LoebMaxShallow

section LoebDeep

variable {S : Type u} {w : Type v}

/-- Disproof of general validity of the Löb axiom in the deep embedding on a 1-world reflexive
countermodel (`nitpick[card w=1, card S=1]`). -/
theorem loeb1_deep [Nonempty S] : ¬ (∀ φ : PmlFormula S, ValD.{u, v} (loebD φ)) := by
  intro h; obtain ⟨p₀⟩ := ‹Nonempty S›
  have h0 := valDOn_iff.mp (valDOn_of_valD (h (.atm p₀)) (ULift.{v} (Fin 1)))
    Set.univ (fun _ _ ↦ True) (fun _ ↦ ∅) ⟨0⟩ trivial
  simp only [relativeTruthD_loebD, relativeTruthD_atm, Set.mem_empty_iff_false] at h0
  exact h0 (fun _ _ _ hbox ↦ hbox ⟨0⟩ trivial trivial) ⟨0⟩ trivial trivial

/-- Converse well-foundedness and transitivity of `R` imply Löb in the deep embedding. -/
theorem loeb2_deep {R : w → w → Prop} :
    ConverseWf R ∧ IsTrans w R →
      ∀ (φ : PmlFormula S) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthD W R V x (loebD φ) := by
  intro h φ W V x _; rw [relativeTruthD_loebD]
  intro hPrem v hvW hxv; exact loeb_sound_core h hPrem v hvW hxv

/-- The Löb axiom in the deep embedding implies converse well-foundedness of `R` (`Loeb3a`). -/
theorem loeb3a_deep [Nonempty S] {R : w → w → Prop} :
    (∀ (φ : PmlFormula S) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthD W R V x (loebD φ)) → ConverseWf R := by
  intro h; obtain ⟨p₀⟩ := ‹Nonempty S›; rw [converseWf_iff_forall_ind]; intro P hInd x
  have hx := h (.atm p₀) Set.univ (fun _ ↦ {v | P v}) x trivial
  simp only [relativeTruthD_loebD, relativeTruthD_atm, Set.mem_ofPred_eq] at hx
  exact hInd x fun y hxy ↦ hx (fun v _ _ hv ↦ hInd v fun u hu ↦ hv u trivial hu) y trivial hxy

/-- The Löb axiom in the deep embedding implies transitivity of `R` (`Loeb3b`, using
$\psi := \varphi \land^d \Box^d \varphi$). -/
theorem loeb3b_deep [Nonempty S] {R : w → w → Prop} :
    (∀ (φ : PmlFormula S) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthD W R V x (loebD φ)) → IsTrans w R := by
  intro h; refine ⟨fun x y z hxy hyz ↦ ?_⟩; obtain ⟨p₀⟩ := ‹Nonempty S›
  let ψ : PmlFormula S := andD (.atm p₀) (.box (.atm p₀))
  let V : S → Set w := fun _ ↦ {v | R x v}
  have hx := h ψ Set.univ V x trivial; rw [relativeTruthD_loebD] at hx
  have hPrem : ∀ v ∈ Set.univ, R x v →
      (∀ u ∈ Set.univ, R v u → relativeTruthD Set.univ R V u ψ) →
      relativeTruthD Set.univ R V v ψ := fun v _ hxv hvBox ↦ by
    dsimp only [ψ]; rw [relativeTruthD_andD, relativeTruthD_box, relativeTruthD_atm]
    refine ⟨hxv, fun u _ hvu ↦ relativeTruthD_atm.mpr ?_⟩
    exact relativeTruthD_atm.mp (relativeTruthD_andD.mp (hvBox u trivial hvu)).1
  have hy := hx hPrem y trivial hxy; dsimp only [ψ] at hy
  exact relativeTruthD_atm.mp (relativeTruthD_box.mp (relativeTruthD_andD.mp hy).2 z trivial hyz)

/-- Characterization of the Löb axiom in the deep embedding: converse well-foundedness and
transitivity of `R` (`Loeb3`). -/
theorem loeb3_deep [Nonempty S] {R : w → w → Prop} :
    (ConverseWf R ∧ IsTrans w R) ↔
      ∀ (φ : PmlFormula S) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthD W R V x (loebD φ) :=
  ⟨loeb2_deep, fun h ↦ ⟨loeb3a_deep h, loeb3b_deep h⟩⟩

/-- The Löb axiom in the deep embedding implies irreflexivity of `R` (`Loeb3c`). -/
theorem loeb3c_deep [Nonempty S] {R : w → w → Prop} :
    (∀ (φ : PmlFormula S) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthD W R V x (loebD φ)) → Std.Irrefl R :=
  fun h ↦ irreflexive_of_converseWf (loeb3a_deep h)

/-- Canonical `PaperLib` bridge: deep Löb frame validity coincides with
`UnimodalFormula.FrameValid R (UnimodalFormula.loebFormula p)`. -/
theorem loeb_deep_iff_unimodal_frameValid (R : w → w → Prop) (p : S) :
    (∀ (φ : PmlFormula S) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthD W R V x (loebD φ)) ↔
      UnimodalFormula.FrameValid R (UnimodalFormula.loebFormula p) := by
  have : Nonempty S := ⟨p⟩
  rw [← loeb3_deep (S := S) (R := R), UnimodalFormula.frameValid_loebFormula_iff R p,
    converseWf_iff]
  exact ⟨fun ⟨hwf, htr⟩ ↦ ⟨htr.trans, hwf⟩, fun ⟨htr, hwf⟩ ↦ ⟨hwf, ⟨htr⟩⟩⟩

/-- Canonical `PaperLib` bridge for minimal shallow Löb validity on `(w, R)`. -/
theorem loeb_min_iff_unimodal_frameValid (R : w → w → Prop) (p : S) :
    (∀ φ : MinShallowFormula w, ValM (loebM R φ)) ↔
      UnimodalFormula.FrameValid R (UnimodalFormula.loebFormula p) := by
  rw [← loeb3_min (R := R), UnimodalFormula.frameValid_loebFormula_iff R p, converseWf_iff]
  exact ⟨fun ⟨hwf, htr⟩ ↦ ⟨htr.trans, hwf⟩, fun ⟨htr, hwf⟩ ↦ ⟨hwf, ⟨htr⟩⟩⟩

/-- Canonical `PaperLib` bridge for maximal shallow Löb validity on `(w, R)`. -/
theorem loeb_max_iff_unimodal_frameValid (R : w → w → Prop) (p : S) :
    (∀ (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
        ∀ x ∈ W, relativeTruthS W R V x (loebS φ)) ↔
      UnimodalFormula.FrameValid R (UnimodalFormula.loebFormula p) := by
  rw [← loeb3_max (S := S) (R := R), UnimodalFormula.frameValid_loebFormula_iff R p,
    converseWf_iff]
  exact ⟨fun ⟨hwf, htr⟩ ↦ ⟨htr.trans, hwf⟩, fun ⟨htr, hwf⟩ ↦ ⟨hwf, ⟨htr⟩⟩⟩

end LoebDeep

end Papers.arxiv_2502_19311
