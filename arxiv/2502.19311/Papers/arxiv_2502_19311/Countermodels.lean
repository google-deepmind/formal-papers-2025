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
# Countermodels to Non-Theorems across Modal Embeddings

Formalization of the Figure 5 counterexample to `reflexive R → axiom 4` and the finite
countermodels to modal collapse, linearity, and Church–Rosser across the minimal shallow,
maximal shallow, and deep embeddings (Section 8 and Appendix, `PMLinHOL_shallow_minimal_tests`,
`PMLinHOL_shallow_tests`, `PMLinHOL_deep_tests`) from Christoph Benzmüller, *Faithful Logic
Embeddings in HOL -- Deep and Shallow* (`arXiv:2502.19311v3`), under standard Lean axioms.

## Main declarations

- `fig5Rel`, `fig5Pred`, `fig5Rel_refl`, `fig5_box_at_w3`, `fig5_not_box_box_at_w3`: Figure 5
  3-world reflexive Kripke countermodel (`0 ↦ {0, 1, 2}`, `1 ↦ {1}`, `2 ↦ {0, 2}`).
- `not_refl_imp_axiom4_min`, `not_refl_imp_axiom4_max`, `not_refl_imp_axiom4_deep`: formal
  refutations of `reflexive R → axiom 4`.
- `not_modalCollapse_*`, `not_linearity_*`, `not_churchRosser_*`: formal refutations of modal
  collapse, linearity, and Church–Rosser across all three embeddings.
-/

public section

namespace Papers.arxiv_2502_19311

universe u v

/-! ### Countermodels (`Fig. 5`, modal collapse, linearity, and Church–Rosser) -/

section Countermodels

/-- Accessibility relation on `Fin 3` (`0 = w₁`, `1 = w₂`, `2 = w₃`) from Figure 5:
`0 ↦ {0, 1, 2}`, `1 ↦ {1}`, `2 ↦ {0, 2}`. -/
def fig5Rel (x y : Fin 3) : Prop :=
  x = 0 ∨ (x = 1 ∧ y = 1) ∨ (x = 2 ∧ (y = 0 ∨ y = 2))

/-- Definitional expansion of `fig5Rel`. -/
lemma fig5Rel_def (x y : Fin 3) :
    fig5Rel x y = (x = 0 ∨ (x = 1 ∧ y = 1) ∨ (x = 2 ∧ (y = 0 ∨ y = 2))) := by rfl

/-- Characterization of `fig5Rel`. -/
theorem fig5Rel_iff (x y : Fin 3) :
    fig5Rel x y ↔ x = 0 ∨ (x = 1 ∧ y = 1) ∨ (x = 2 ∧ (y = 0 ∨ y = 2)) := Iff.rfl

/-- Counterexample predicate `φ` on `Fin 3` from Figure 5: true at `w₁` (`0`) and `w₃` (`2`),
false at `w₂` (`1`). -/
def fig5Pred : MinShallowFormula (Fin 3) := fun x ↦ x ≠ 1

/-- Definitional expansion of `fig5Pred`. -/
lemma fig5Pred_def : fig5Pred = fun x : Fin 3 ↦ x ≠ 1 := by rfl

/-- Evaluation of `fig5Pred` at a world `x : Fin 3`. -/
theorem fig5Pred_apply (x : Fin 3) : fig5Pred x ↔ x ≠ 1 := Iff.rfl

/-- The Figure 5 accessibility relation `fig5Rel` is reflexive. -/
theorem fig5Rel_refl : Std.Refl fig5Rel := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_⟩
  rw [fig5Rel_iff]
  match k with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | 2 => exact Or.inr (Or.inr ⟨rfl, Or.inr rfl⟩)
  | _ + 3 => exact absurd hk (by omega)

/-- In Figure 5, `□ fig5Pred` holds at world `w₃` (`2`). -/
theorem fig5_box_at_w3 : boxM fig5Rel fig5Pred 2 := by
  rw [boxM_apply]
  intro v hv
  rw [fig5Rel_iff] at hv
  rw [fig5Pred_apply]
  intro h1
  subst h1
  simp at hv

/-- In Figure 5, `□□ fig5Pred` fails at world `w₃` (`2`) since `2 → 0 → 1` and `¬ fig5Pred 1`. -/
theorem fig5_not_box_box_at_w3 : ¬ boxM fig5Rel (boxM fig5Rel fig5Pred) 2 := by
  intro h
  have h0 : boxM fig5Rel fig5Pred 0 := boxM_apply.mp h 0 (by rw [fig5Rel_iff]; simp)
  have h1 : fig5Pred 1 := boxM_apply.mp h0 1 (by rw [fig5Rel_iff]; simp)
  exact (fig5Pred_apply 1).mp h1 rfl

/-- Reflexivity does not imply axiom 4 in the minimal shallow embedding (Figure 5
countermodel). -/
theorem not_refl_imp_axiom4_min :
    ¬ (∀ (w : Type v) (R : w → w → Prop), Std.Refl R →
        ∀ φ : MinShallowFormula w, ValM (impM (boxM R φ) (boxM R (boxM R φ)))) := by
  intro h
  let R : ULift.{v} (Fin 3) → ULift.{v} (Fin 3) → Prop := fun x y ↦ fig5Rel x.down y.down
  have hR : Std.Refl R := ⟨fun x ↦ fig5Rel_refl.refl x.down⟩
  have hval := impM_apply.mp (relativeTruthM_iff.mp
    (valM_iff.mp (h (ULift.{v} (Fin 3)) R hR (fun x ↦ fig5Pred x.down)) ⟨2⟩))
  have hbb := hval (boxM_apply.mpr fun v hv ↦ boxM_apply.mp fig5_box_at_w3 v.down hv)
  exact fig5_not_box_box_at_w3
    (boxM_apply.mpr fun v hv ↦ boxM_apply.mpr fun u hu ↦
      boxM_apply.mp (boxM_apply.mp hbb ⟨v⟩ hv) ⟨u⟩ hu)

/-- Reflexivity does not imply axiom 4 in the maximal shallow embedding (Figure 5
countermodel). -/
theorem not_refl_imp_axiom4_max {S : Type u} :
    ¬ (∀ (w : Type v) (R : w → w → Prop), Std.Refl R →
        ∀ (φ : MaxShallowFormula S w) (W : Set w) (V : S → Set w),
          ∀ x ∈ W, relativeTruthS W R V x (impS (boxS φ) (boxS (boxS φ)))) := by
  intro h
  let R : ULift.{v} (Fin 3) → ULift.{v} (Fin 3) → Prop := fun x y ↦ fig5Rel x.down y.down
  let φ : MaxShallowFormula S (ULift.{v} (Fin 3)) := fun _ _ _ x ↦ fig5Pred x.down
  have hR : Std.Refl R := ⟨fun x ↦ fig5Rel_refl.refl x.down⟩
  have hval := impS_apply.mp (relativeTruthS_iff.mp
    (h (ULift.{v} (Fin 3)) R hR φ Set.univ (fun _ ↦ ∅) ⟨2⟩ trivial))
  have hbb := hval (boxS_apply.mpr fun v _ hv ↦ boxM_apply.mp fig5_box_at_w3 v.down hv)
  exact fig5_not_box_box_at_w3
    (boxM_apply.mpr fun v hv ↦ boxM_apply.mpr fun u hu ↦
      boxS_apply.mp (boxS_apply.mp hbb ⟨v⟩ trivial hv) ⟨u⟩ trivial hu)

/-- Reflexivity does not imply axiom 4 in the deep embedding (Figure 5 countermodel). -/
theorem not_refl_imp_axiom4_deep {S : Type u} [Nonempty S] :
    ¬ (∀ (w : Type v) (R : w → w → Prop), Std.Refl R →
        ∀ (φ : PmlFormula S) (W : Set w) (V : S → Set w),
          ∀ x ∈ W, relativeTruthD W R V x (.imp (.box φ) (.box (.box φ)))) := by
  intro h
  obtain ⟨p₀⟩ := ‹Nonempty S›
  let R : ULift.{v} (Fin 3) → ULift.{v} (Fin 3) → Prop := fun x y ↦ fig5Rel x.down y.down
  let V : S → Set (ULift.{v} (Fin 3)) := fun _ ↦ {x | fig5Pred x.down}
  have hR : Std.Refl R := ⟨fun x ↦ fig5Rel_refl.refl x.down⟩
  have hval := relativeTruthD_imp.mp (h (ULift.{v} (Fin 3)) R hR (.atm p₀) Set.univ V ⟨2⟩ trivial)
  have hbb := hval (relativeTruthD_box.mpr fun v _ hv ↦
    relativeTruthD_atm.mpr (boxM_apply.mp fig5_box_at_w3 v.down hv))
  exact fig5_not_box_box_at_w3
    (boxM_apply.mpr fun v hv ↦ boxM_apply.mpr fun u hu ↦
      relativeTruthD_atm.mp
        (relativeTruthD_box.mp (relativeTruthD_box.mp hbb ⟨v⟩ trivial hv) ⟨u⟩ trivial hu))

/-- Disproof of modal collapse $\varphi \supset^m \Box^m\varphi$ in minimal shallow HOL on a
2-world countermodel. -/
theorem not_modalCollapse_min :
    ¬ (∀ (w : Type v) (R : w → w → Prop) (φ : MinShallowFormula w),
        ValM (impM φ (boxM R φ))) := by
  intro h
  let R : ULift.{v} (Fin 2) → ULift.{v} (Fin 2) → Prop := fun _ _ ↦ True
  let φ : MinShallowFormula (ULift.{v} (Fin 2)) := fun x ↦ x.down = 0
  have hval := impM_apply.mp (relativeTruthM_iff.mp (valM_iff.mp (h (ULift.{v} (Fin 2)) R φ) ⟨0⟩))
  exact Fin.zero_ne_one (boxM_apply.mp (hval rfl) ⟨1⟩ trivial).symm

/-- Disproof of modal collapse $\varphi \supset^s \Box^s\varphi$ in maximal shallow HOL on a
2-world countermodel. -/
theorem not_modalCollapse_max {S : Type u} :
    ¬ (∀ (φ : ∀ {w : Type v}, MaxShallowFormula S w),
        ValS.{u, v} (fun {_} ↦ impS φ (boxS φ))) := by
  intro h
  let R : ULift.{v} (Fin 2) → ULift.{v} (Fin 2) → Prop := fun x _ ↦ x.down = 0
  have hval := impS_apply.mp (relativeTruthS_iff.mp (valSOn_iff.mp
    (valSOn_of_valS (h (fun {_} _ R _ x ↦ R x x)) (ULift.{v} (Fin 2)))
    Set.univ R (fun _ ↦ ∅) ⟨0⟩ trivial))
  exact Fin.zero_ne_one (boxS_apply.mp (hval rfl) ⟨1⟩ trivial rfl).symm

/-- Disproof of modal collapse $\varphi \supset^d \Box^d\varphi$ in the deep embedding on a
2-world countermodel. -/
theorem not_modalCollapse_deep {S : Type u} [Nonempty S] :
    ¬ (∀ φ : PmlFormula S, ValD.{u, v} (.imp φ (.box φ))) := by
  intro h
  obtain ⟨p₀⟩ := ‹Nonempty S›
  let R : ULift.{v} (Fin 2) → ULift.{v} (Fin 2) → Prop := fun _ _ ↦ True
  let V : S → Set (ULift.{v} (Fin 2)) := fun _ ↦ {x | x.down = 0}
  have hval := valDOn_iff.mp (valDOn_of_valD (h (.atm p₀)) (ULift.{v} (Fin 2)))
    Set.univ R V ⟨0⟩ trivial
  simp only [relativeTruthD_imp, relativeTruthD_box, relativeTruthD_atm] at hval
  have h1 : (⟨1⟩ : ULift.{v} (Fin 2)) ∈ V p₀ := hval rfl ⟨1⟩ trivial trivial
  exact Fin.zero_ne_one h1.symm

private def linCounterRel (x y : Fin 3) : Prop :=
  (x = 0 ∧ (y = 1 ∨ y = 2)) ∨ (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = 0)

private lemma linCounterRel_iff (x y : Fin 3) :
    linCounterRel x y ↔ (x = 0 ∧ (y = 1 ∨ y = 2)) ∨ (x = 1 ∧ y = 1) ∨ (x = 2 ∧ y = 0) :=
  Iff.rfl

private lemma linCounterRel_one_iff (y : Fin 3) : linCounterRel 1 y ↔ y = 1 := by
  rw [linCounterRel_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inl ⟨rfl, h⟩)⟩
  rcases h with ⟨h0, _⟩ | ⟨_, h1⟩ | ⟨h2, _⟩
  · exact absurd h0 (by decide)
  · exact h1
  · exact absurd h2 (by decide)

private lemma linCounterRel_two_iff (y : Fin 3) : linCounterRel 2 y ↔ y = 0 := by
  rw [linCounterRel_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inr ⟨rfl, h⟩)⟩
  rcases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, h0⟩
  · exact absurd h0 (by decide)
  · exact absurd h1 (by decide)
  · exact h0

/-- Disproof of linearity $\Box^m(\Box^m\varphi \supset^m \Box^m\psi) \lor^m
\Box^m(\Box^m\psi \supset^m \Box^m\varphi)$ in minimal shallow HOL on a 3-world countermodel. -/
theorem not_linearity_min :
    ¬ (∀ (w : Type v) (R : w → w → Prop) (φ ψ : MinShallowFormula w),
        ValM (orM (boxM R (impM (boxM R φ) (boxM R ψ)))
          (boxM R (impM (boxM R ψ) (boxM R φ))))) := by
  intro h
  let R : ULift.{v} (Fin 3) → ULift.{v} (Fin 3) → Prop := fun x y ↦ linCounterRel x.down y.down
  let φ : MinShallowFormula (ULift.{v} (Fin 3)) := fun x ↦ x.down = 1
  let ψ : MinShallowFormula (ULift.{v} (Fin 3)) := fun x ↦ x.down = 0
  rcases orM_apply.mp (relativeTruthM_iff.mp
    (valM_iff.mp (h (ULift.{v} (Fin 3)) R φ ψ) ⟨0⟩)) with hL | hR
  · have h1 := impM_apply.mp
      (boxM_apply.mp hL ⟨1⟩ (show linCounterRel 0 1 from Or.inl ⟨rfl, Or.inl rfl⟩))
    have hboxφ : boxM R φ ⟨1⟩ := boxM_apply.mpr fun _ hv ↦ (linCounterRel_one_iff _).mp hv
    exact (by decide : (1 : Fin 3) ≠ 0)
      (boxM_apply.mp (h1 hboxφ) ⟨1⟩ ((linCounterRel_one_iff 1).mpr rfl))
  · have h2 := impM_apply.mp
      (boxM_apply.mp hR ⟨2⟩ (show linCounterRel 0 2 from Or.inl ⟨rfl, Or.inr rfl⟩))
    have hboxψ : boxM R ψ ⟨2⟩ := boxM_apply.mpr fun _ hv ↦ (linCounterRel_two_iff _).mp hv
    exact Fin.zero_ne_one (boxM_apply.mp (h2 hboxψ) ⟨0⟩ ((linCounterRel_two_iff 0).mpr rfl))

/-- Disproof of linearity $\Box^s(\Box^s\varphi \supset^s \Box^s\psi) \lor^s
\Box^s(\Box^s\psi \supset^s \Box^s\varphi)$ in maximal shallow HOL on a 3-world countermodel. -/
theorem not_linearity_max {S : Type u} :
    ¬ (∀ (φ ψ : ∀ {w : Type v}, MaxShallowFormula S w),
        ValS.{u, v} (fun {_} ↦
          orS (boxS (impS (boxS φ) (boxS ψ))) (boxS (impS (boxS ψ) (boxS φ))))) := by
  intro h
  let R : ULift.{v} (Fin 3) → ULift.{v} (Fin 3) → Prop := fun x y ↦ linCounterRel x.down y.down
  let φ : ∀ {w : Type v}, MaxShallowFormula S w := fun {_} _ R _ x ↦ R x x
  let ψ : ∀ {w : Type v}, MaxShallowFormula S w := fun {_} _ R _ x ↦ ¬ R x x
  rcases orS_apply.mp (relativeTruthS_iff.mp (valSOn_iff.mp
    (valSOn_of_valS (h φ ψ) (ULift.{v} (Fin 3))) Set.univ R (fun _ ↦ ∅) ⟨0⟩ trivial)) with hL | hR
  · have h1 := impS_apply.mp
      (boxS_apply.mp hL ⟨1⟩ trivial (show linCounterRel 0 1 from Or.inl ⟨rfl, Or.inl rfl⟩))
    have hboxφ : boxS φ Set.univ R (fun _ ↦ ∅) ⟨1⟩ := boxS_apply.mpr fun v _ hv ↦ by
      have hv1 : v.down = 1 := (linCounterRel_one_iff v.down).mp hv
      change linCounterRel v.down v.down
      rw [hv1, linCounterRel_one_iff]
    have hnot : ¬ linCounterRel 1 1 :=
      boxS_apply.mp (h1 hboxφ) ⟨1⟩ trivial ((linCounterRel_one_iff 1).mpr rfl)
    exact hnot ((linCounterRel_one_iff 1).mpr rfl)
  · have h2 := impS_apply.mp
      (boxS_apply.mp hR ⟨2⟩ trivial (show linCounterRel 0 2 from Or.inl ⟨rfl, Or.inr rfl⟩))
    have hboxψ : boxS ψ Set.univ R (fun _ ↦ ∅) ⟨2⟩ := boxS_apply.mpr fun v _ hv ↦ by
      have hv0 : v.down = 0 := (linCounterRel_two_iff v.down).mp hv
      change ¬ linCounterRel v.down v.down
      rw [hv0, linCounterRel_iff]; decide
    have hloop : linCounterRel 0 0 :=
      boxS_apply.mp (h2 hboxψ) ⟨0⟩ trivial ((linCounterRel_two_iff 0).mpr rfl)
    rw [linCounterRel_iff] at hloop; simp at hloop

/-- Disproof of linearity $\Box^d(\Box^d\varphi \supset^d \Box^d\psi) \lor^d
\Box^d(\Box^d\psi \supset^d \Box^d\varphi)$ in the deep embedding on a 3-world countermodel. -/
theorem not_linearity_deep {S : Type u} [Nonempty S] :
    ¬ (∀ φ ψ : PmlFormula S,
        ValD.{u, v} (orD (.box (.imp (.box φ) (.box ψ))) (.box (.imp (.box ψ) (.box φ))))) := by
  intro h
  obtain ⟨p₀⟩ := ‹Nonempty S›
  let R : ULift.{v} (Fin 3) → ULift.{v} (Fin 3) → Prop := fun x y ↦ linCounterRel x.down y.down
  let V : S → Set (ULift.{v} (Fin 3)) := fun _ ↦ {x | R x x}
  rcases relativeTruthD_orD.mp (valDOn_iff.mp
    (valDOn_of_valD (h (.atm p₀) (.neg (.atm p₀))) (ULift.{v} (Fin 3)))
    Set.univ R V ⟨0⟩ trivial) with hL | hR
  · have h1 := relativeTruthD_imp.mp
      (relativeTruthD_box.mp hL ⟨1⟩ trivial
        (show linCounterRel 0 1 from Or.inl ⟨rfl, Or.inl rfl⟩))
    have hboxφ : relativeTruthD Set.univ R V ⟨1⟩ (.box (.atm p₀)) :=
      relativeTruthD_box.mpr fun v _ hv ↦ by
        have hv1 : v.down = 1 := (linCounterRel_one_iff v.down).mp hv
        rw [relativeTruthD_atm, Set.mem_ofPred_eq]
        change linCounterRel v.down v.down
        rw [hv1, linCounterRel_one_iff]
    have hnot := relativeTruthD_neg.mp
      (relativeTruthD_box.mp (h1 hboxφ) ⟨1⟩ trivial ((linCounterRel_one_iff 1).mpr rfl))
    exact hnot (relativeTruthD_atm.mpr (show R ⟨1⟩ ⟨1⟩ from (linCounterRel_one_iff 1).mpr rfl))
  · have h2 := relativeTruthD_imp.mp
      (relativeTruthD_box.mp hR ⟨2⟩ trivial
        (show linCounterRel 0 2 from Or.inl ⟨rfl, Or.inr rfl⟩))
    have hboxψ : relativeTruthD Set.univ R V ⟨2⟩ (.box (.neg (.atm p₀))) :=
      relativeTruthD_box.mpr fun v _ hv ↦ by
        have hv0 : v.down = 0 := (linCounterRel_two_iff v.down).mp hv
        rw [relativeTruthD_neg, relativeTruthD_atm, Set.mem_ofPred_eq]
        change ¬ linCounterRel v.down v.down
        rw [hv0, linCounterRel_iff]; decide
    have hloop : linCounterRel 0 0 := relativeTruthD_atm.mp
      (relativeTruthD_box.mp (h2 hboxψ) ⟨0⟩ trivial ((linCounterRel_two_iff 0).mpr rfl))
    rw [linCounterRel_iff] at hloop; simp at hloop

/-- Disproof of the Church–Rosser schema $\Diamond^m\Box^m\varphi \supset^m
\Box^m\Diamond^m\varphi$ in minimal shallow HOL on a 2-world countermodel. -/
theorem not_churchRosser_min :
    ¬ (∀ (w : Type v) (R : w → w → Prop) (φ : MinShallowFormula w),
        ValM (impM (diaM R (boxM R φ)) (boxM R (diaM R φ)))) := by
  intro h
  let R : ULift.{v} (Fin 2) → ULift.{v} (Fin 2) → Prop := fun x y ↦ x.down = 0 ∧ y.down = 1
  have hval := impM_apply.mp (relativeTruthM_iff.mp
    (valM_iff.mp (h (ULift.{v} (Fin 2)) R (fun _ ↦ True)) ⟨0⟩))
  have hdia : diaM R (boxM R (fun _ ↦ True)) ⟨0⟩ :=
    diaM_apply.mpr ⟨⟨1⟩, ⟨rfl, rfl⟩, boxM_apply.mpr fun _ hv ↦ (Fin.zero_ne_one hv.1.symm).elim⟩
  obtain ⟨_, hu, _⟩ := diaM_apply.mp (boxM_apply.mp (hval hdia) ⟨1⟩ ⟨rfl, rfl⟩)
  exact Fin.zero_ne_one hu.1.symm

/-- Disproof of the Church–Rosser schema $\Diamond^s\Box^s\varphi \supset^s
\Box^s\Diamond^s\varphi$ in maximal shallow HOL on a 2-world countermodel. -/
theorem not_churchRosser_max {S : Type u} :
    ¬ (∀ (φ : ∀ {w : Type v}, MaxShallowFormula S w),
        ValS.{u, v} (fun {_} ↦ impS (diaS (boxS φ)) (boxS (diaS φ)))) := by
  intro h
  let R : ULift.{v} (Fin 2) → ULift.{v} (Fin 2) → Prop := fun x y ↦ x.down = 0 ∧ y.down = 1
  let φ : ∀ {w : Type v}, MaxShallowFormula S w := fun {_} _ _ _ _ ↦ True
  have hval := impS_apply.mp (relativeTruthS_iff.mp (valSOn_iff.mp
    (valSOn_of_valS (h φ) (ULift.{v} (Fin 2))) Set.univ R (fun _ ↦ ∅) ⟨0⟩ trivial))
  have hdia : diaS (boxS φ) Set.univ R (fun _ ↦ ∅) ⟨0⟩ :=
    diaS_apply.mpr ⟨⟨1⟩, trivial, ⟨rfl, rfl⟩,
      boxS_apply.mpr fun _ _ hv ↦ (Fin.zero_ne_one hv.1.symm).elim⟩
  obtain ⟨_, _, hu, _⟩ := diaS_apply.mp (boxS_apply.mp (hval hdia) ⟨1⟩ trivial ⟨rfl, rfl⟩)
  exact Fin.zero_ne_one hu.1.symm

/-- Disproof of the Church–Rosser schema $\Diamond^d\Box^d\varphi \supset^d
\Box^d\Diamond^d\varphi$ in the deep embedding on a 2-world countermodel. -/
theorem not_churchRosser_deep {S : Type u} [Nonempty S] :
    ¬ (∀ φ : PmlFormula S, ValD.{u, v} (.imp (diaD (.box φ)) (.box (diaD φ)))) := by
  intro h
  obtain ⟨p₀⟩ := ‹Nonempty S›
  let R : ULift.{v} (Fin 2) → ULift.{v} (Fin 2) → Prop := fun x y ↦ x.down = 0 ∧ y.down = 1
  have hval := relativeTruthD_imp.mp (valDOn_iff.mp
    (valDOn_of_valD (h (topD p₀)) (ULift.{v} (Fin 2))) Set.univ R (fun _ ↦ ∅) ⟨0⟩ trivial)
  have hdia : relativeTruthD Set.univ R (fun _ ↦ ∅) ⟨0⟩ (diaD (.box (topD p₀))) :=
    relativeTruthD_diaD.mpr ⟨⟨1⟩, trivial, ⟨rfl, rfl⟩,
      relativeTruthD_box.mpr fun _ _ hv ↦ (Fin.zero_ne_one hv.1.symm).elim⟩
  obtain ⟨_, _, hu, _⟩ := relativeTruthD_diaD.mp
    (relativeTruthD_box.mp (hval hdia) ⟨1⟩ trivial ⟨rfl, rfl⟩)
  exact Fin.zero_ne_one hu.1.symm

end Countermodels

end Papers.arxiv_2502_19311
