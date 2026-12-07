module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dieter Spreen, "Domains, Information
   Frames, Rough Sets: An Equivalence of Categories", arXiv:2502.20991 (v2),
   https://arxiv.org/abs/2502.20991v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20991.InfoDomCorresp
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Approximable Mappings and the Functors `DDD` and `FFF`

This module formalizes Section 4 (`\label{sect-appmap}`, lines 447--595) of Dieter Spreen,
*Domains, Information Frames, Rough Sets: An Equivalence of Categories* (`arXiv:2502.20991v2`),
under standard Lean axioms.

## Main declarations

- `ApproximableMap`, `ApproximableMap.RespectsTruthElements`: approximable mappings and
  truth-element preservation.
- `pn_amint_of_parts`, `pn_amint_iff_of_rules`, `pn_amint`, `unitInfoFrame`,
  `disproof_pn_amint_raw`, `lem_amstrong3`: split interpolation,
  raw-family counterexample, and stronger left cut.
- `ApproximableMap.id`, `ApproximableMap.comp`, `lem_amprop_3`, `lem_amprop_4`: identity,
  composition, truth preservation, and unit/associativity laws.
- `InfoFrameCat` (`INF`), `aINF`, `sINF`, `asINF`, `TruthInfoFrameCat` (`INFT`), `aINFT`, `sINFT`,
  `asINFT`, and `truthInfoFrameEquivFullSubcategory`: frame categories and subcategories.
- `mapStateOfAppMap`, `lem_apsc`, `lem_apmapst`, `DDD`, `DDD_a`, `DDD_t`, `DDD_at`, `lem_funcl`:
  the domain functor `\DDD : INF ⥤ DOM` and its restrictions.
- `appMapOfScottContinuous`, `lem_scam_respectsTruthElements`, `domainBasis`, `FFF_inf`, `FFF`,
  `FFF_a`, `FFF_t`, `FFF_at`, `lem_funci`: the functor `\FFF : DOM ⥤ sINF` and its restrictions.

## Source correspondence

- `dom-ifr-rough-rev.tex`: Section `\label{sect-appmap}` (lines 447--595):
  Definition `\label{dn-am}`, Lemmas `\label{pn-amint}`, `\label{lem-funci}`.

## Formalization notes

Lemma `\label{pn-amint}` (`dom-ifr-rough-rev.tex:483--492`) states equivalence between Condition
`\label{dn-am-5}` and Conditions `\label{pn-amint-1}` and `\label{pn-amint-2}` for an
arbitrary family `(H_i)_{i ∈ A}` with `H_i ⊆ con_i × A'`. While the converse implication
holds for any raw family (`pn_amint_of_parts`), the forward implication relies on Conditions
`\label{dn-am-1}`, and `\label{dn-am-4}`. We formalize the Case 1
counterexample `disproof_pn_amint_raw` on `unitInfoFrame` refuting the raw-family forward
implication, alongside the sharp equivalence `pn_amint_iff_of_rules` under Conditions
`\label{dn-am-1}`, and `\label{dn-am-4}` and its specialization `pn_amint`
to approximable mappings.
-/

public section

universe u

namespace Papers.arxiv_2502_20991

open CategoryTheory Set

/-! ### Approximable Mappings -/

/-- An *approximable mapping* `H = (H_i)_{i ∈ A} : A → B` between information frames. -/
@[ext]
structure ApproximableMap (A B : InfoFrame.{u}) : Type u where
  /-- Underlying family of relations `X H_i b` indexed by nodes `i : A.carrier`. -/
  rel : A.carrier → Finset A.carrier → B.carrier → Prop
  /-- Every related premise set `X` is `i`-consistent. -/
  rel_con : ∀ {i : A.carrier} {X : Finset A.carrier} {b : B.carrier},
    rel i X b → X ∈ A.con i
  /-- Right entailment closure. -/
  entails_right : ∀ {i : A.carrier} {X : Finset A.carrier} {k : B.carrier}
    {Y : Finset B.carrier} {b : B.carrier},
    rel i X k → (∀ c ∈ Y, rel i X c) → B.entails k Y b → rel i X b
  /-- Left subset weakening. -/
  subset_left : ∀ {i : A.carrier} {X X' : Finset A.carrier} {b : B.carrier},
    X' ∈ A.con i → X ⊆ X' → rel i X b → rel i X' b
  /-- Left entailment cut. -/
  entails_left : ∀ {i : A.carrier} {X X' : Finset A.carrier} {b : B.carrier},
    X ∈ A.con i → X' ∈ A.con i → A.entailsFin i X X' → rel i X' b → rel i X b
  /-- Accessibility transfer. -/
  acc_left : ∀ {i j : A.carrier} {X : Finset A.carrier} {b : B.carrier},
    A.accRel i j → rel i X b → rel j X b
  /-- Simultaneous domain/codomain interpolation. -/
  interp : ∀ {i : A.carrier} {X : Finset A.carrier} {F : Finset B.carrier},
    X ∈ A.con i → (∀ b ∈ F, rel i X b) →
      ∃ c : A.carrier, ∃ e : B.carrier, ∃ U ∈ A.con c, ∃ V ∈ B.con e,
        A.entails i X c ∧ A.entailsFin i X U ∧
        rel c U e ∧ (∀ d ∈ V, rel c U d) ∧ B.entailsFin e V F

namespace ApproximableMap

theorem ext_rel {A B : InfoFrame.{u}} {G H : ApproximableMap A B}
    (h : ∀ i X b, G.rel i X b ↔ H.rel i X b) : G = H := by ext i X b; exact h i X b

/-- Finite-set form `X H_i F`: `H.rel i X b` for all `b ∈ F`. -/
@[expose] def relFin {A B : InfoFrame.{u}} (H : ApproximableMap A B)
    (i : A.carrier) (X : Finset A.carrier) (F : Finset B.carrier) : Prop :=
  ∀ b ∈ F, H.rel i X b
theorem relFin_def {A B : InfoFrame.{u}} (H : ApproximableMap A B)
    (i : A.carrier) (X : Finset A.carrier) (F : Finset B.carrier) :
    H.relFin i X F = ∀ b ∈ F, H.rel i X b := rfl
@[simp, grind =] theorem relFin_iff {A B : InfoFrame.{u}} {H : ApproximableMap A B}
    {i : A.carrier} {X : Finset A.carrier} {F : Finset B.carrier} :
    H.relFin i X F ↔ ∀ b ∈ F, H.rel i X b := Iff.rfl

/-- Condition `\label{dn-am-6}`: `H` *respects truth elements* if `∅ H_t t'` whenever `t` and `t'`
are truth elements of `A` and `B`, respectively. -/
@[expose] def RespectsTruthElements {A B : InfoFrame.{u}} (H : ApproximableMap A B) : Prop :=
  ∀ t : A.carrier, A.IsTruthElement t → ∀ t' : B.carrier, B.IsTruthElement t' → H.rel t ∅ t'
theorem respectsTruthElements_def {A B : InfoFrame.{u}} (H : ApproximableMap A B) :
    H.RespectsTruthElements = (∀ t : A.carrier, A.IsTruthElement t →
      ∀ t' : B.carrier, B.IsTruthElement t' → H.rel t ∅ t') := rfl
@[simp, grind =] theorem respectsTruthElements_iff {A B : InfoFrame.{u}} {H : ApproximableMap A B} :
    H.RespectsTruthElements ↔ ∀ t : A.carrier, A.IsTruthElement t →
      ∀ t' : B.carrier, B.IsTruthElement t' → H.rel t ∅ t' := Iff.rfl

end ApproximableMap

/-! ### Stronger Cut and Interpolation Splitting -/

private theorem lem_amstrong3_raw {A B : InfoFrame.{u}}
    (R : A.carrier → Finset A.carrier → B.carrier → Prop)
    (h3 : ∀ {i} {X X' : Finset A.carrier} {b},
      X ∈ A.con i → X' ∈ A.con i → A.entailsFin i X X' → R i X' b → R i X b)
    (h4 : ∀ {i j} {X : Finset A.carrier} {b}, A.accRel i j → R i X b → R j X b)
    {i j : A.carrier} {X Y : Finset A.carrier} {b : B.carrier}
    (hX : X ∈ A.con i) (hY : Y ∈ A.con j) (hXj : A.entails i X j)
    (hXY : A.entailsFin i X Y) (hYb : R j Y b) : R i X b :=
  let hjR := A.accRel_of_entails hXj
  h3 hX (A.con_transfer hjR hY) hXY (h4 hjR hYb)

/-- Lemma `lem-amstrong3`: stronger left cut combining `\label{dn-am-3}` and `\label{dn-am-4}`. -/
theorem lem_amstrong3 {A B : InfoFrame.{u}} (H : ApproximableMap A B)
    {i j : A.carrier} {X Y : Finset A.carrier} {b : B.carrier}
    (hX : X ∈ A.con i) (hY : Y ∈ A.con j) (hXj : A.entails i X j)
    (hXY : A.entailsFin i X Y) (hYb : H.rel j Y b) : H.rel i X b :=
  lem_amstrong3_raw H.rel H.entails_left H.acc_left hX hY hXj hXY hYb

/-- Every approximable mapping automatically respects truth elements when truth elements exist. -/
theorem ApproximableMap.respectsTruthElements_of_truth {A B : InfoFrame.{u}}
    (H : ApproximableMap A B) : H.RespectsTruthElements := by
  intro t _ t' ht'
  obtain ⟨c, e, U, hUc, _, _, htc, htU, hcUe, _, _⟩ :=
    H.interp (A.empty_mem_con t) (F := ∅) fun _ hb ↦ False.elim (Finset.notMem_empty _ hb)
  exact H.entails_right (lem_amstrong3 H (A.empty_mem_con t) hUc htc htU hcUe)
    (fun _ hb ↦ False.elim (Finset.notMem_empty _ hb)) (ht' e)

/-- Converse direction of Lemma `pn-amint`: for any raw relation family `R`, split domain and
codomain interpolation (`\label{pn-amint-1}` and `\label{pn-amint-2}`) imply `\label{dn-am-5}`. -/
theorem pn_amint_of_parts {A B : InfoFrame.{u}}
    (R : A.carrier → Finset A.carrier → B.carrier → Prop)
    (hp1 : ∀ {i} {X : Finset A.carrier} {F : Finset B.carrier}, X ∈ A.con i → (∀ b ∈ F, R i X b) →
      ∃ c, ∃ U ∈ A.con c, A.entails i X c ∧ A.entailsFin i X U ∧ ∀ b ∈ F, R c U b)
    (hp2 : ∀ {i} {X : Finset A.carrier} {F : Finset B.carrier}, X ∈ A.con i → (∀ b ∈ F, R i X b) →
      ∃ e, ∃ V ∈ B.con e, R i X e ∧ (∀ d ∈ V, R i X d) ∧ B.entailsFin e V F) :
    ∀ {i} {X : Finset A.carrier} {F : Finset B.carrier}, X ∈ A.con i → (∀ b ∈ F, R i X b) →
      ∃ c, ∃ e, ∃ U ∈ A.con c, ∃ V ∈ B.con e, A.entails i X c ∧ A.entailsFin i X U ∧
        R c U e ∧ (∀ d ∈ V, R c U d) ∧ B.entailsFin e V F := by
  intro i X F hX hXF
  obtain ⟨c, U, hU, hXc, hXU, hUF⟩ := hp1 hX hXF
  obtain ⟨e, V, hV, hUe, hUV, hVF⟩ := hp2 hU hUF
  exact ⟨c, e, U, hU, V, hV, hXc, hXU, hUe, hUV, hVF⟩

/-- Lemma `pn-amint` for a raw family satisfying Conditions `\label{dn-am-1}`,
and `\label{dn-am-4}`. -/
theorem pn_amint_iff_of_rules {A B : InfoFrame.{u}}
    (R : A.carrier → Finset A.carrier → B.carrier → Prop)
    (h1 : ∀ {i X k Y b}, R i X k → (∀ c ∈ Y, R i X c) → B.entails k Y b → R i X b)
    (h3 : ∀ {i} {X X' : Finset A.carrier} {b},
      X ∈ A.con i → X' ∈ A.con i → A.entailsFin i X X' → R i X' b → R i X b)
    (h4 : ∀ {i j} {X : Finset A.carrier} {b}, A.accRel i j → R i X b → R j X b) :
    (∀ {i} {X : Finset A.carrier} {F : Finset B.carrier}, X ∈ A.con i → (∀ b ∈ F, R i X b) →
      ∃ c, ∃ e, ∃ U ∈ A.con c, ∃ V ∈ B.con e, A.entails i X c ∧ A.entailsFin i X U ∧
        R c U e ∧ (∀ d ∈ V, R c U d) ∧ B.entailsFin e V F) ↔
      ((∀ {i} {X : Finset A.carrier} {F : Finset B.carrier}, X ∈ A.con i → (∀ b ∈ F, R i X b) →
        ∃ c, ∃ U ∈ A.con c, A.entails i X c ∧ A.entailsFin i X U ∧ ∀ b ∈ F, R c U b) ∧
       (∀ {i} {X : Finset A.carrier} {F : Finset B.carrier}, X ∈ A.con i → (∀ b ∈ F, R i X b) →
        ∃ e, ∃ V ∈ B.con e, R i X e ∧ (∀ d ∈ V, R i X d) ∧ B.entailsFin e V F)) := by
  refine ⟨fun h5 ↦ ⟨fun hX hXF ↦ ?_, fun hX hXF ↦ ?_⟩, fun ⟨hp1, hp2⟩ ↦ pn_amint_of_parts R hp1 hp2⟩
  · obtain ⟨c, _, U, hU, V, _, hXc, hXU, hUe, hUV, hVF⟩ := h5 hX hXF
    exact ⟨c, U, hU, hXc, hXU, fun b hb ↦ h1 hUe hUV (hVF b hb)⟩
  · obtain ⟨c, e, U, hU, V, hV, hXc, hXU, hUe, hUV, hVF⟩ := h5 hX hXF
    exact ⟨e, V, hV, lem_amstrong3_raw R h3 h4 hX hU hXc hXU hUe,
      fun d hd ↦ lem_amstrong3_raw R h3 h4 hX hU hXc hXU (hUV d hd), hVF⟩

/-- Lemma `pn-amint` specialized to an `ApproximableMap`. -/
theorem pn_amint {A B : InfoFrame.{u}} (H : ApproximableMap A B) :
    (∀ {i} {X : Finset A.carrier} {F : Finset B.carrier}, X ∈ A.con i → H.relFin i X F →
      ∃ c, ∃ U ∈ A.con c, A.entails i X c ∧ A.entailsFin i X U ∧ H.relFin c U F) ∧
      (∀ {i} {X : Finset A.carrier} {F : Finset B.carrier}, X ∈ A.con i → H.relFin i X F →
        ∃ e, ∃ V ∈ B.con e, H.rel i X e ∧ H.relFin i X V ∧ B.entailsFin e V F) :=
  (pn_amint_iff_of_rules H.rel H.entails_right H.entails_left H.acc_left).mp H.interp

/-- Trivial one-token information frame on `Unit` with all finite sets consistent and universal
entailment, used as a counterexample carrier for raw-family interpolation. -/
@[expose] def unitInfoFrame : InfoFrame.{0} where
  carrier := Unit
  con _ := Set.univ
  entails _ _ _ := True
  entails_con _ := Set.mem_univ _
  self_con _ := Set.mem_univ _
  con_subset _ _ := Set.mem_univ _
  soundness _ _ := Set.mem_univ _
  weakening _ _ _ _ := trivial
  cut _ _ _ := trivial
  con_transfer _ _ := Set.mem_univ _
  entails_transfer _ _ _ := trivial
  interpolation {i _ _} _ _ :=
    ⟨i, ∅, Set.mem_univ _, trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩

/-- Case 1 counterexample refuting the literal raw-family statement of Lemma `\label{pn-amint}`
(`dom-ifr-rough-rev.tex:483--492`): without Conditions `\label{dn-am-1}`, and
`\label{dn-am-4}`, Condition `\label{dn-am-5}` does not imply Condition `\label{pn-amint-2}`. -/
theorem disproof_pn_amint_raw :
    ∃ (A B : InfoFrame.{0}) (R : A.carrier → Finset A.carrier → B.carrier → Prop),
      (∀ {i} {X} {b}, R i X b → X ∈ A.con i) ∧
      (∀ {i} {X : Finset A.carrier} {F : Finset B.carrier},
        X ∈ A.con i → (∀ b ∈ F, R i X b) →
          ∃ c, ∃ e, ∃ U ∈ A.con c, ∃ V ∈ B.con e,
            A.entails i X c ∧ A.entailsFin i X U ∧
            R c U e ∧ (∀ d ∈ V, R c U d) ∧ B.entailsFin e V F) ∧
      ¬ (∀ {i} {X : Finset A.carrier} {F : Finset B.carrier},
        X ∈ A.con i → (∀ b ∈ F, R i X b) →
          ∃ e, ∃ V ∈ B.con e, R i X e ∧ (∀ d ∈ V, R i X d) ∧ B.entailsFin e V F) := by
  refine ⟨unitInfoFrame, unitInfoFrame, fun _ X _ ↦ X = {()}, fun _ ↦ Set.mem_univ _, ?_, ?_⟩
  · intro _ _ _ _ _
    exact ⟨(), (), {()}, Set.mem_univ _, {()}, Set.mem_univ _, trivial, fun _ _ ↦ trivial, rfl,
      fun _ _ ↦ rfl, fun _ _ ↦ trivial⟩
  · intro h
    obtain ⟨_, _, _, hR, _⟩ := h (i := ()) (X := ∅) (F := ∅) (Set.mem_univ _)
      fun _ hb ↦ False.elim (Finset.notMem_empty _ hb)
    exact Finset.empty_ne_singleton () hR

/-! ### Identity and Composition -/

namespace ApproximableMap

private theorem comp_common_witness {A B C : InfoFrame.{u}}
    (G : ApproximableMap A B) (H : ApproximableMap B C)
    {i : A.carrier} {X : Finset A.carrier} (hX : X ∈ A.con i) (S : Finset C.carrier)
    (hS : ∀ s ∈ S, ∃ e : B.carrier, ∃ V ∈ B.con e,
      G.rel i X e ∧ (∀ d ∈ V, G.rel i X d) ∧ H.rel e V s) :
    ∃ e : B.carrier, ∃ V ∈ B.con e,
      G.rel i X e ∧ (∀ d ∈ V, G.rel i X d) ∧ ∀ s ∈ S, H.rel e V s := by
  classical
  choose e_s V_s hVs hGes hGVs hHs using fun s (hs : s ∈ S) ↦ hS s hs
  let M : Finset B.carrier := S.attach.biUnion fun s ↦ insert (e_s s.1 s.2) (V_s s.1 s.2)
  have hGM : ∀ m ∈ M, G.rel i X m := fun m hm ↦ by
    obtain ⟨⟨s, hs⟩, _, hsm⟩ := Finset.mem_biUnion.mp hm
    exact Finset.mem_insert.mp hsm |>.elim (fun h ↦ h ▸ hGes s hs) (fun h ↦ hGVs s hs m h)
  obtain ⟨c, e, U, hUc, V, hVe, hXc, hXU, hGe', hGV', hVM⟩ := G.interp hX hGM
  refine ⟨e, V, hVe, lem_amstrong3 G hX hUc hXc hXU hGe',
    fun d hd ↦ lem_amstrong3 G hX hUc hXc hXU (hGV' d hd), fun s hs ↦ ?_⟩
  exact lem_amstrong3 H hVe (hVs s hs)
    (hVM (e_s s hs) (Finset.mem_biUnion.mpr
      ⟨⟨s, hs⟩, Finset.mem_attach _ _, Finset.mem_insert_self _ _⟩))
    (fun d hd ↦ hVM d (Finset.mem_biUnion.mpr
      ⟨⟨s, hs⟩, Finset.mem_attach _ _, Finset.mem_insert_of_mem hd⟩)) (hHs s hs)

/-- Identity approximable mapping `(⊢_i)_{i ∈ A}` on `A`. -/
def id (A : InfoFrame.{u}) : ApproximableMap A A where
  rel i X a := A.entails i X a
  rel_con := A.entails_con
  entails_right hXk hXY hYb := A.strong_cut (A.entails_con hXk) hXk hXY hYb
  subset_left hX' hsub hXb := A.weakening (A.entails_con hXb) hX' hsub hXb
  entails_left hX _ hXX' hX'b := A.cut hX hXX' hX'b
  acc_left hij hXb := A.entails_transfer hij (A.entails_con hXb) hXb
  interp hX hXF := by
    obtain ⟨c, U, hU, hXc, hXU, hUF⟩ := A.interpolation hX hXF
    obtain ⟨e, V, hV, hUe, hUV, hVF⟩ := A.interpolation hU hUF
    exact ⟨c, e, U, hU, V, hV, hXc, hXU, hUe, hUV, hVF⟩

theorem id_rel_def (A : InfoFrame.{u}) (i : A.carrier) (X : Finset A.carrier) (a : A.carrier) :
    (ApproximableMap.id A).rel i X a = A.entails i X a := by unfold ApproximableMap.id; rfl
@[simp, grind =] theorem id_rel_iff {A : InfoFrame.{u}} {i : A.carrier}
    {X : Finset A.carrier} {a : A.carrier} :
    (ApproximableMap.id A).rel i X a ↔ A.entails i X a := by rw [id_rel_def]

/-- Composition `G ∘ H : A → C` of `G : A → B` and `H : B → C`. -/
def comp {A B C : InfoFrame.{u}} (G : ApproximableMap A B)
    (H : ApproximableMap B C) : ApproximableMap A C where
  rel i X a :=
    ∃ e : B.carrier, ∃ V ∈ B.con e, G.rel i X e ∧ (∀ d ∈ V, G.rel i X d) ∧ H.rel e V a
  rel_con := by rintro i X a ⟨_, _, _, hGe, _, _⟩; exact G.rel_con hGe
  entails_right := by
    classical
    rintro i X k Y b ⟨e₀, V₀, hV₀, hGe₀, hGV₀, hHk⟩ hXY hYb
    obtain ⟨e, V, hVe, hGe, hGV, hHS⟩ :=
      comp_common_witness G H (G.rel_con hGe₀) (insert k Y) fun s hs ↦
        Finset.mem_insert.mp hs |>.elim (fun h ↦ h ▸ ⟨e₀, V₀, hV₀, hGe₀, hGV₀, hHk⟩) (hXY s)
    exact ⟨e, V, hVe, hGe, hGV, H.entails_right (hHS k (Finset.mem_insert_self k Y))
      (fun c hc ↦ hHS c (Finset.mem_insert_of_mem hc)) hYb⟩
  subset_left := by
    rintro i X X' b hX' hsub ⟨e, V, hV, hGe, hGV, hHb⟩
    exact ⟨e, V, hV, G.subset_left hX' hsub hGe, fun d hd ↦ G.subset_left hX' hsub (hGV d hd), hHb⟩
  entails_left := by
    rintro i X X' b hX hX' hXX' ⟨e, V, hV, hGe, hGV, hHb⟩
    exact ⟨e, V, hV, G.entails_left hX hX' hXX' hGe,
      fun d hd ↦ G.entails_left hX hX' hXX' (hGV d hd), hHb⟩
  acc_left := by
    rintro i j X b hij ⟨e, V, hV, hGe, hGV, hHb⟩
    exact ⟨e, V, hV, G.acc_left hij hGe, fun d hd ↦ G.acc_left hij (hGV d hd), hHb⟩
  interp := by
    classical
    intro i X F hX hXF
    choose e_b V_b hVb hGeb hGVb hHb using fun b (hb : b ∈ F) ↦ hXF b hb
    let S : Finset B.carrier := F.attach.biUnion fun b ↦ insert (e_b b.1 b.2) (V_b b.1 b.2)
    have hGS : ∀ s ∈ S, G.rel i X s := fun s hs ↦ by
      obtain ⟨⟨b, hb⟩, _, hsb⟩ := Finset.mem_biUnion.mp hs
      exact Finset.mem_insert.mp hsb |>.elim (fun h ↦ h ▸ hGeb b hb) (fun h ↦ hGVb b hb s h)
    obtain ⟨c, e', U, hUc, V', hV'e, hXc, hXU, hGe', hGV', hV'S⟩ := G.interp hX hGS
    have hHF : ∀ b ∈ F, H.rel e' V' b := fun b hb ↦ lem_amstrong3 H hV'e (hVb b hb)
      (hV'S _ (Finset.mem_biUnion.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, Finset.mem_insert_self _ _⟩))
      (fun d hd ↦ hV'S d (Finset.mem_biUnion.mpr
        ⟨⟨b, hb⟩, Finset.mem_attach _ _, Finset.mem_insert_of_mem hd⟩)) (hHb b hb)
    obtain ⟨e₁, e, V₁, hV₁, V, hV, hV'e₁, hV'V₁, hHe, hHV, hVF⟩ := H.interp hV'e hHF
    have hGe₁ := G.entails_right hGe' hGV' hV'e₁
    have hGV₁ := fun v hv ↦ G.entails_right hGe' hGV' (hV'V₁ v hv)
    exact ⟨c, e, U, hUc, V, hV, hXc, hXU, ⟨e₁, V₁, hV₁, hGe₁, hGV₁, hHe⟩,
      fun d hd ↦ ⟨e₁, V₁, hV₁, hGe₁, hGV₁, hHV d hd⟩, hVF⟩

theorem comp_rel_def {A B C : InfoFrame.{u}} (G : ApproximableMap A B)
    (H : ApproximableMap B C) (i : A.carrier) (X : Finset A.carrier) (a : C.carrier) :
    (G.comp H).rel i X a =
      (∃ e : B.carrier, ∃ V ∈ B.con e, G.rel i X e ∧ (∀ d ∈ V, G.rel i X d) ∧ H.rel e V a) := by
  unfold ApproximableMap.comp; rfl
@[simp, grind =] theorem comp_rel_iff {A B C : InfoFrame.{u}} {G : ApproximableMap A B}
    {H : ApproximableMap B C} {i : A.carrier} {X : Finset A.carrier} {a : C.carrier} :
    (G.comp H).rel i X a ↔ ∃ e : B.carrier, ∃ V ∈ B.con e,
      G.rel i X e ∧ (∀ d ∈ V, G.rel i X d) ∧ H.rel e V a := by rw [comp_rel_def]

/-- Lemma `lem-amprop-4` (left unit): `id A ∘ G = G`. -/
@[simp] theorem id_comp {A B : InfoFrame.{u}} (G : ApproximableMap A B) :
    (ApproximableMap.id A).comp G = G := by
  apply ext_rel; intro i X b; rw [comp_rel_iff]
  refine ⟨fun ⟨e, V, hV, hXe, hXV, hGb⟩ ↦ lem_amstrong3 G (A.entails_con (id_rel_iff.mp hXe))
    hV (id_rel_iff.mp hXe) (fun d hd ↦ id_rel_iff.mp (hXV d hd)) hGb, fun hGb ↦ ?_⟩
  obtain ⟨c, _, U, hU, V, _, hXc, hXU, hGc, hGV, hVb⟩ :=
    G.interp (G.rel_con hGb) (F := {b}) fun y hy ↦ Finset.mem_singleton.mp hy ▸ hGb
  exact ⟨c, U, hU, id_rel_iff.mpr hXc, fun d hd ↦ id_rel_iff.mpr (hXU d hd),
    G.entails_right hGc hGV (hVb b (Finset.mem_singleton_self b))⟩

/-- Lemma `lem-amprop-4` (right unit): `G ∘ id B = G`. -/
@[simp] theorem comp_id {A B : InfoFrame.{u}} (G : ApproximableMap A B) :
    G.comp (ApproximableMap.id B) = G := by
  apply ext_rel; intro i X b; rw [comp_rel_iff]
  refine ⟨fun ⟨_, _, _, hGe, hGV, hVb⟩ ↦ G.entails_right hGe hGV (id_rel_iff.mp hVb), fun hGb ↦ ?_⟩
  obtain ⟨_, e, U, hU, V, hV, hXc, hXU, hGe, hGV, hVb⟩ :=
    G.interp (G.rel_con hGb) (F := {b}) fun y hy ↦ Finset.mem_singleton.mp hy ▸ hGb
  exact ⟨e, V, hV, lem_amstrong3 G (G.rel_con hGb) hU hXc hXU hGe,
    fun d hd ↦ lem_amstrong3 G (G.rel_con hGb) hU hXc hXU (hGV d hd),
    id_rel_iff.mpr (hVb b (Finset.mem_singleton_self b))⟩

/-- Associativity of approximable mapping composition: `(G ∘ H) ∘ K = G ∘ (H ∘ K)`. -/
theorem comp_assoc {A B C D : InfoFrame.{u}} (G : ApproximableMap A B)
    (H : ApproximableMap B C) (K : ApproximableMap C D) :
    (G.comp H).comp K = G.comp (H.comp K) := by
  classical
  apply ext_rel; intro i X a; simp only [comp_rel_iff]
  refine ⟨fun ⟨e₂, V₂, hV₂, hGHe₂, hGHV₂, hKa⟩ ↦ ?_,
    fun ⟨e₁, V₁, hV₁, hGe₁, hGV₁, ⟨e₂, V₂, hV₂, hHe₂, hHV₂, hKa⟩⟩ ↦
      ⟨e₂, V₂, hV₂, ⟨e₁, V₁, hV₁, hGe₁, hGV₁, hHe₂⟩,
        fun d hd ↦ ⟨e₁, V₁, hV₁, hGe₁, hGV₁, hHV₂ d hd⟩, hKa⟩⟩
  have hX : X ∈ A.con i := G.rel_con hGHe₂.choose_spec.choose_spec.2.1
  obtain ⟨e, V, hVe, hGe, hGV, hHS⟩ := comp_common_witness G H hX (insert e₂ V₂) fun s hs ↦
    Finset.mem_insert.mp hs |>.elim (fun h ↦ h ▸ hGHe₂) (fun h ↦ hGHV₂ s h)
  exact ⟨e, V, hVe, hGe, hGV, ⟨e₂, V₂, hV₂, hHS e₂ (Finset.mem_insert_self e₂ V₂),
    fun d hd ↦ hHS d (Finset.mem_insert_of_mem hd), hKa⟩⟩

end ApproximableMap

/-- Lemma `lem-amprop-3`: truth-element preservation is closed under composition. -/
theorem lem_amprop_3 {A B C : InfoFrame.{u}} {G : ApproximableMap A B}
    {H : ApproximableMap B C} (hG : G.RespectsTruthElements) (hH : H.RespectsTruthElements) :
    (G.comp H).RespectsTruthElements := by
  intro t ht t'' ht''; rw [ApproximableMap.comp_rel_iff]
  by_cases hB : ∃ t' : B.carrier, B.IsTruthElement t'
  · obtain ⟨t', ht'⟩ := hB
    exact ⟨t', ∅, B.empty_mem_con t', hG t ht t' ht',
      fun _ hb ↦ False.elim (Finset.notMem_empty _ hb), hH t' ht' t'' ht''⟩
  · exact ApproximableMap.comp_rel_iff.mp ((G.comp H).respectsTruthElements_of_truth t ht t'' ht'')

/-- Lemma `lem-amprop-4`: unit laws for identity and composition of approximable mappings. -/
theorem lem_amprop_4 {A B : InfoFrame.{u}} (G : ApproximableMap A B) :
    (ApproximableMap.id A).comp G = G ∧ G.comp (ApproximableMap.id B) = G :=
  ⟨G.id_comp, G.comp_id⟩

/-! ### Categories of Information Frames (`INF`, `aINF`, `sINF`, `asINF`, `INFT`, `aINFT`,
`sINFT`, `asINFT`) -/

/-- Wrapper structure for the category $\mathbf{INF}$ of information frames and approximable
mappings. -/
structure InfoFrameCat : Type (u + 1) where
  /-- The underlying information frame. -/
  obj : InfoFrame.{u}

/-- Category $\mathbf{INF}$ of information frames and approximable mappings. -/
abbrev INF := InfoFrameCat.{u}

namespace InfoFrameCat

/-- Bundle an `InfoFrame` as an object of `INF`. -/
@[expose] def of (A : InfoFrame.{u}) : INF.{u} := ⟨A⟩
@[simp] theorem of_obj (A : InfoFrame.{u}) : (of A).obj = A := rfl

instance instCategory : Category INF.{u} where
  Hom A B := ApproximableMap A.obj B.obj
  id A := ApproximableMap.id A.obj
  comp G H := ApproximableMap.comp G H
  id_comp G := ApproximableMap.id_comp G
  comp_id G := ApproximableMap.comp_id G
  assoc G H K := ApproximableMap.comp_assoc G H K

@[simp] theorem id_eq (A : INF.{u}) : (𝟙 A : A ⟶ A) = ApproximableMap.id A.obj := rfl
@[simp] theorem comp_eq {A B C : INF.{u}} (G : A ⟶ B) (H : B ⟶ C) :
    (G ≫ H : A ⟶ C) = ApproximableMap.comp G H := rfl
@[ext] theorem hom_ext {A B : INF.{u}} {G H : A ⟶ B}
    (h : ∀ i X b, G.rel i X b ↔ H.rel i X b) : G = H := ApproximableMap.ext_rel h

/-- Construct an isomorphism in `INF` from mutually inverse approximable mappings. -/
@[expose] def isoMk {A B : INF.{u}} (hom : ApproximableMap A.obj B.obj)
    (inv : ApproximableMap B.obj A.obj) (h₁ : hom.comp inv = ApproximableMap.id A.obj)
    (h₂ : inv.comp hom = ApproximableMap.id B.obj) : A ≅ B := ⟨hom, inv, h₁, h₂⟩
@[simp] theorem isoMk_hom {A B : INF.{u}} (hom : ApproximableMap A.obj B.obj)
    (inv : ApproximableMap B.obj A.obj) (h₁ h₂) : (isoMk hom inv h₁ h₂).hom = hom := rfl
@[simp] theorem isoMk_inv {A B : INF.{u}} (hom : ApproximableMap A.obj B.obj)
    (inv : ApproximableMap B.obj A.obj) (h₁ h₂) : (isoMk hom inv h₁ h₂).inv = inv := rfl

end InfoFrameCat

/-- Object property on `INF` cutting out *algebraic* information frames. -/
@[expose] def algebraicInfoFrameProperty : ObjectProperty INF.{u} := fun A ↦ A.obj.IsAlgebraic
theorem algebraicInfoFrameProperty_def (A : INF.{u}) :
    algebraicInfoFrameProperty A = A.obj.IsAlgebraic := rfl
@[simp, grind =] theorem algebraicInfoFrameProperty_apply (A : INF.{u}) :
    algebraicInfoFrameProperty A ↔ A.obj.IsAlgebraic := Iff.rfl

/-- Full subcategory $\mathbf{aINF}$ of algebraic information frames. -/
abbrev aINF := algebraicInfoFrameProperty.{u}.FullSubcategory

/-- Object property on `INF` cutting out *strong* information frames. -/
@[expose] def strongInfoFrameProperty : ObjectProperty INF.{u} := fun A ↦ A.obj.IsStrong
theorem strongInfoFrameProperty_def (A : INF.{u}) :
    strongInfoFrameProperty A = A.obj.IsStrong := rfl
@[simp, grind =] theorem strongInfoFrameProperty_apply (A : INF.{u}) :
    strongInfoFrameProperty A ↔ A.obj.IsStrong := Iff.rfl

/-- Full subcategory $\mathbf{sINF}$ of strong information frames. -/
abbrev sINF := strongInfoFrameProperty.{u}.FullSubcategory

/-- Object property on `INF` cutting out *algebraic strong* information frames. -/
@[expose] def algebraicStrongInfoFrameProperty : ObjectProperty INF.{u} :=
  fun A ↦ A.obj.IsAlgebraic ∧ A.obj.IsStrong
theorem algebraicStrongInfoFrameProperty_def (A : INF.{u}) :
    algebraicStrongInfoFrameProperty A = (A.obj.IsAlgebraic ∧ A.obj.IsStrong) := rfl
@[simp, grind =] theorem algebraicStrongInfoFrameProperty_apply (A : INF.{u}) :
    algebraicStrongInfoFrameProperty A ↔ A.obj.IsAlgebraic ∧ A.obj.IsStrong := Iff.rfl

/-- Full subcategory $\mathbf{asINF}$ of algebraic strong information frames. -/
abbrev asINF := algebraicStrongInfoFrameProperty.{u}.FullSubcategory

/-- Construct an isomorphism in a full subcategory `P.FullSubcategory` of `INF`. -/
@[expose] def fullSubcategoryIsoMk (P : ObjectProperty INF.{u}) {A B : P.FullSubcategory}
    (hom : ApproximableMap A.obj.obj B.obj.obj) (inv : ApproximableMap B.obj.obj A.obj.obj)
    (h₁ : hom.comp inv = ApproximableMap.id A.obj.obj)
    (h₂ : inv.comp hom = ApproximableMap.id B.obj.obj) : A ≅ B :=
  ObjectProperty.isoMk P (InfoFrameCat.isoMk hom inv h₁ h₂)
@[simp] theorem fullSubcategoryIsoMk_hom (P : ObjectProperty INF.{u}) {A B : P.FullSubcategory}
    (hom : ApproximableMap A.obj.obj B.obj.obj) (inv : ApproximableMap B.obj.obj A.obj.obj)
    (h₁ h₂) : (fullSubcategoryIsoMk P hom inv h₁ h₂).hom = ObjectProperty.homMk hom := rfl
@[simp] theorem fullSubcategoryIsoMk_inv (P : ObjectProperty INF.{u}) {A B : P.FullSubcategory}
    (hom : ApproximableMap A.obj.obj B.obj.obj) (inv : ApproximableMap B.obj.obj A.obj.obj)
    (h₁ h₂) : (fullSubcategoryIsoMk P hom inv h₁ h₂).inv = ObjectProperty.homMk inv := rfl
theorem fullSubcategory_ext_rel {P : ObjectProperty INF.{u}} {A B : P.FullSubcategory}
    {G H : A ⟶ B} (h : ∀ i X b, G.hom.rel i X b ↔ H.hom.rel i X b) : G = H :=
  ObjectProperty.hom_ext _ (InfoFrameCat.hom_ext h)

/-- Information frames equipped with a truth element, forming the objects of $\mathbf{INF}_\bt$. -/
structure TruthInfoFrameCat : Type (u + 1) where
  /-- The underlying information frame. -/
  obj : InfoFrame.{u}
  /-- Existence of a truth element in `obj`. -/
  hasTruth : ∃ t : obj.carrier, obj.IsTruthElement t

/-- Category $\mathbf{INF}_\bt$ of information frames with truth elements and
truth-element-respecting approximable mappings. -/
abbrev INFT := TruthInfoFrameCat.{u}

namespace TruthInfoFrameCat

/-- Bundle an `InfoFrame` with a truth-element witness as an object of `INFT`. -/
@[expose] def of (A : InfoFrame.{u}) (hA : ∃ t : A.carrier, A.IsTruthElement t) : INFT.{u} :=
  ⟨A, hA⟩
@[simp] theorem of_obj (A : InfoFrame.{u}) (hA : ∃ t : A.carrier, A.IsTruthElement t) :
    (of A hA).obj = A := rfl

/-- View an object of `INFT` as an object of `INF`. -/
@[expose] def toINF (A : INFT.{u}) : INF.{u} := InfoFrameCat.of A.obj
@[simp] theorem toINF_obj (A : INFT.{u}) : (toINF A).obj = A.obj := rfl

instance instCategory : Category INFT.{u} where
  Hom A B := { H : ApproximableMap A.obj B.obj // H.RespectsTruthElements }
  id A := ⟨ApproximableMap.id A.obj, (ApproximableMap.id A.obj).respectsTruthElements_of_truth⟩
  comp G H := ⟨ApproximableMap.comp G.1 H.1, lem_amprop_3 G.2 H.2⟩
  id_comp G := Subtype.ext (ApproximableMap.id_comp G.1)
  comp_id G := Subtype.ext (ApproximableMap.comp_id G.1)
  assoc G H K := Subtype.ext (ApproximableMap.comp_assoc G.1 H.1 K.1)

/-- Construct a morphism in `INFT` from an `ApproximableMap`. -/
@[expose] def ofHom {A B : INFT.{u}} (H : ApproximableMap A.obj B.obj) : A ⟶ B :=
  ⟨H, H.respectsTruthElements_of_truth⟩
@[simp] theorem ofHom_val {A B : INFT.{u}} (H : ApproximableMap A.obj B.obj) :
    (ofHom H).1 = H := rfl
@[simp] theorem id_val (A : INFT.{u}) : (𝟙 A : A ⟶ A).1 = ApproximableMap.id A.obj := rfl
@[simp] theorem comp_val {A B C : INFT.{u}} (G : A ⟶ B) (H : B ⟶ C) :
    (G ≫ H : A ⟶ C).1 = ApproximableMap.comp G.1 H.1 := rfl
@[ext] theorem hom_ext {A B : INFT.{u}} {G H : A ⟶ B} (h : G.1 = H.1) : G = H := Subtype.ext h
theorem ext_rel {A B : INFT.{u}} {G H : A ⟶ B}
    (h : ∀ i X b, G.1.rel i X b ↔ H.1.rel i X b) : G = H :=
  Subtype.ext (ApproximableMap.ext_rel h)

/-- Construct an isomorphism in `INFT` from mutually inverse approximable mappings. -/
@[expose] def isoMk {A B : INFT.{u}} (hom : ApproximableMap A.obj B.obj)
    (inv : ApproximableMap B.obj A.obj) (h₁ : hom.comp inv = ApproximableMap.id A.obj)
    (h₂ : inv.comp hom = ApproximableMap.id B.obj) : A ≅ B :=
  ⟨ofHom hom, ofHom inv, Subtype.ext h₁, Subtype.ext h₂⟩
@[simp] theorem isoMk_hom {A B : INFT.{u}} (hom : ApproximableMap A.obj B.obj)
    (inv : ApproximableMap B.obj A.obj) (h₁ h₂) : (isoMk hom inv h₁ h₂).hom = ofHom hom := rfl
@[simp] theorem isoMk_inv {A B : INFT.{u}} (hom : ApproximableMap A.obj B.obj)
    (inv : ApproximableMap B.obj A.obj) (h₁ h₂) : (isoMk hom inv h₁ h₂).inv = ofHom inv := rfl

/-- Forgetful functor `INFT ⥤ INF`. -/
@[expose] def forget : INFT.{u} ⥤ INF.{u} where obj A := toINF A; map f := f.1
@[simp] theorem forget_obj (A : INFT.{u}) : forget.obj A = toINF A := rfl
@[simp] theorem forget_map {A B : INFT.{u}} (f : A ⟶ B) : forget.map f = f.1 := rfl

end TruthInfoFrameCat

/-- Object property on `INF` cutting out frames with a truth element. -/
@[expose] def truthInfoFrameProperty : ObjectProperty INF.{u} :=
  fun A ↦ ∃ t : A.obj.carrier, A.obj.IsTruthElement t
theorem truthInfoFrameProperty_def (A : INF.{u}) :
    truthInfoFrameProperty A = ∃ t : A.obj.carrier, A.obj.IsTruthElement t := rfl
@[simp, grind =] theorem truthInfoFrameProperty_apply (A : INF.{u}) :
    truthInfoFrameProperty A ↔ ∃ t : A.obj.carrier, A.obj.IsTruthElement t := Iff.rfl

/-- `INFT` is equivalent to the full subcategory of `INF` on frames admitting a truth element. -/
def truthInfoFrameEquivFullSubcategory :
    INFT.{u} ≌ truthInfoFrameProperty.{u}.FullSubcategory :=
  CategoryTheory.Equivalence.mk
    (truthInfoFrameProperty.lift TruthInfoFrameCat.forget fun A ↦ A.hasTruth)
    { obj := fun A ↦ TruthInfoFrameCat.of A.obj.obj A.property
      map := fun f ↦ TruthInfoFrameCat.ofHom f.hom }
    (NatIso.ofComponents (fun A ↦ TruthInfoFrameCat.isoMk (ApproximableMap.id A.obj)
      (ApproximableMap.id A.obj) (ApproximableMap.id_comp _) (ApproximableMap.id_comp _))
      fun _ ↦ TruthInfoFrameCat.hom_ext
        ((ApproximableMap.comp_id _).trans (ApproximableMap.id_comp _).symm))
    (NatIso.ofComponents (fun A ↦ fullSubcategoryIsoMk truthInfoFrameProperty
      (ApproximableMap.id A.obj.obj) (ApproximableMap.id A.obj.obj)
      (ApproximableMap.id_comp _) (ApproximableMap.id_comp _))
      fun f ↦ ObjectProperty.hom_ext _ (InfoFrameCat.hom_ext fun i X b ↦ by
        dsimp [fullSubcategoryIsoMk, TruthInfoFrameCat.forget]
        change (ApproximableMap.comp f.hom (ApproximableMap.id _)).rel i X b ↔
          (ApproximableMap.comp (ApproximableMap.id _) f.hom).rel i X b
        rw [ApproximableMap.comp_id, ApproximableMap.id_comp]))

/-- Object property on `INFT` cutting out *algebraic* information frames with truth element. -/
@[expose] def algebraicTruthInfoFrameProperty : ObjectProperty INFT.{u} := fun A ↦ A.obj.IsAlgebraic
theorem algebraicTruthInfoFrameProperty_def (A : INFT.{u}) :
    algebraicTruthInfoFrameProperty A = A.obj.IsAlgebraic := rfl
@[simp, grind =] theorem algebraicTruthInfoFrameProperty_apply (A : INFT.{u}) :
    algebraicTruthInfoFrameProperty A ↔ A.obj.IsAlgebraic := Iff.rfl

/-- Full subcategory $\mathbf{aINF}_\bt$ of algebraic information frames with truth element. -/
abbrev aINFT := algebraicTruthInfoFrameProperty.{u}.FullSubcategory

/-- Object property on `INFT` cutting out *strong* information frames with truth element. -/
@[expose] def strongTruthInfoFrameProperty : ObjectProperty INFT.{u} := fun A ↦ A.obj.IsStrong
theorem strongTruthInfoFrameProperty_def (A : INFT.{u}) :
    strongTruthInfoFrameProperty A = A.obj.IsStrong := rfl
@[simp, grind =] theorem strongTruthInfoFrameProperty_apply (A : INFT.{u}) :
    strongTruthInfoFrameProperty A ↔ A.obj.IsStrong := Iff.rfl

/-- Full subcategory $\mathbf{sINF}_\bt$ of strong information frames with truth element. -/
abbrev sINFT := strongTruthInfoFrameProperty.{u}.FullSubcategory

/-- Object property on `INFT` cutting out *algebraic strong* frames with truth element. -/
@[expose] def algebraicStrongTruthInfoFrameProperty : ObjectProperty INFT.{u} :=
  fun A ↦ A.obj.IsAlgebraic ∧ A.obj.IsStrong
theorem algebraicStrongTruthInfoFrameProperty_def (A : INFT.{u}) :
    algebraicStrongTruthInfoFrameProperty A = (A.obj.IsAlgebraic ∧ A.obj.IsStrong) := rfl
@[simp, grind =] theorem algebraicStrongTruthInfoFrameProperty_apply (A : INFT.{u}) :
    algebraicStrongTruthInfoFrameProperty A ↔ A.obj.IsAlgebraic ∧ A.obj.IsStrong := Iff.rfl

/-- Full subcategory $\mathbf{asINF}_\bt$ of algebraic strong frames with truth element. -/
abbrev asINFT := algebraicStrongTruthInfoFrameProperty.{u}.FullSubcategory

/-- Construct an isomorphism in a full subcategory `P.FullSubcategory` of `INFT`. -/
@[expose] def truthFullSubcategoryIsoMk (P : ObjectProperty INFT.{u}) {A B : P.FullSubcategory}
    (hom : ApproximableMap A.obj.obj B.obj.obj) (inv : ApproximableMap B.obj.obj A.obj.obj)
    (h₁ : hom.comp inv = ApproximableMap.id A.obj.obj)
    (h₂ : inv.comp hom = ApproximableMap.id B.obj.obj) : A ≅ B :=
  ObjectProperty.isoMk P (TruthInfoFrameCat.isoMk hom inv h₁ h₂)
@[simp] theorem truthFullSubcategoryIsoMk_hom (P : ObjectProperty INFT.{u})
    {A B : P.FullSubcategory} (hom : ApproximableMap A.obj.obj B.obj.obj)
    (inv : ApproximableMap B.obj.obj A.obj.obj) (h₁ h₂) : (truthFullSubcategoryIsoMk P hom inv
      h₁ h₂).hom = ObjectProperty.homMk (TruthInfoFrameCat.ofHom hom) := rfl
@[simp] theorem truthFullSubcategoryIsoMk_inv (P : ObjectProperty INFT.{u})
    {A B : P.FullSubcategory} (hom : ApproximableMap A.obj.obj B.obj.obj)
    (inv : ApproximableMap B.obj.obj A.obj.obj) (h₁ h₂) : (truthFullSubcategoryIsoMk P hom inv
      h₁ h₂).inv = ObjectProperty.homMk (TruthInfoFrameCat.ofHom inv) := rfl
theorem truthFullSubcategory_ext_rel {P : ObjectProperty INFT.{u}} {A B : P.FullSubcategory}
    {G H : A ⟶ B} (h : ∀ i X b, G.hom.1.rel i X b ↔ H.hom.1.rel i X b) : G = H :=
  ObjectProperty.hom_ext _ (TruthInfoFrameCat.ext_rel h)

/-- Forgetful functor `aINFT ⥤ aINF`. -/
@[expose] def aINFTToAINF : aINFT.{u} ⥤ aINF.{u} :=
  algebraicInfoFrameProperty.lift (algebraicTruthInfoFrameProperty.ι ⋙ TruthInfoFrameCat.forget)
    fun A ↦ A.property

/-- Forgetful functor `sINFT ⥤ sINF`. -/
@[expose] def sINFTToSINF : sINFT.{u} ⥤ sINF.{u} :=
  strongInfoFrameProperty.lift (strongTruthInfoFrameProperty.ι ⋙ TruthInfoFrameCat.forget)
    fun A ↦ A.property

/-- Forgetful functor `asINFT ⥤ asINF`. -/
@[expose] def asINFTToASINF : asINFT.{u} ⥤ asINF.{u} :=
  algebraicStrongInfoFrameProperty.lift
    (algebraicStrongTruthInfoFrameProperty.ι ⋙ TruthInfoFrameCat.forget) fun A ↦ A.property

/-! ### The Functor `DDD : INF ⥤ DOM` -/

private theorem exists_common_witness_in_state {A B : InfoFrame.{u}}
    (H : ApproximableMap A B) {x : GlobalState A} (F : Finset B.carrier)
    (hF : ∀ a ∈ F, ∃ i ∈ x, ∃ X : Finset A.carrier,
      (X : Set A.carrier) ⊆ x ∧ X ∈ A.con i ∧ H.rel i X a) :
    ∃ i ∈ x, ∃ W : Finset A.carrier,
      (W : Set A.carrier) ⊆ x ∧ W ∈ A.con i ∧ ∀ a ∈ F, H.rel i W a := by
  classical
  obtain ⟨i₀, hi₀x⟩ := x.nonempty
  choose idx hidx X hXx hXcon hXa using fun a (ha : a ∈ F) ↦ hF a ha
  let K : Finset A.carrier := insert i₀ (F.attach.image fun a ↦ idx a.1 a.2)
  let U : Finset A.carrier := F.attach.biUnion fun a ↦ X a.1 a.2
  have hKUx : ((K ∪ U : Finset A.carrier) : Set A.carrier) ⊆ x := fun z hz ↦ by
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hzK | hzU
    · exact Finset.mem_insert.mp hzK |>.elim (fun h ↦ h ▸ hi₀x) fun h ↦
        let ⟨⟨a, ha⟩, _, he⟩ := Finset.mem_image.mp h; he ▸ hidx a ha
    · obtain ⟨⟨a, ha⟩, _, hza⟩ := Finset.mem_biUnion.mp hzU; exact hXx a ha hza
  obtain ⟨i, hix, W, hWx, hWcon, hWKU⟩ :=
    pn_stsing.mp ⟨x.isGlobalState.1, x.isGlobalState.2.2⟩ (K ∪ U) hKUx
  exact ⟨i, hix, W, hWx, hWcon, fun a ha ↦ lem_amstrong3 H hWcon (hXcon a ha)
    (hWKU _ (Finset.mem_union_left _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩))))
    (fun z hz ↦ hWKU z (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, hz⟩))) (hXa a ha)⟩

/-- Lemma `lem-apsc`: for an approximable map `H : A → B` and global state `x : GlobalState A`,
`{a : B.carrier | ∃ i ∈ x, ∃ X ⊆ x, X ∈ A.con i ∧ H.rel i X a}` is a global state of `B`. -/
theorem lem_apsc {A B : InfoFrame.{u}} (H : ApproximableMap A B) (x : GlobalState A) :
    IsGlobalState B
      {a : B.carrier | ∃ i ∈ x, ∃ X : Finset A.carrier,
        (X : Set A.carrier) ⊆ x ∧ X ∈ A.con i ∧ H.rel i X a} := by
  classical
  refine ⟨fun F hFS ↦ ?_, fun e heS Y hYS b _ hYb ↦ ?_, fun a haS ↦ ?_⟩
  · obtain ⟨i, hix, W, hWx, hWcon, hWF⟩ := exists_common_witness_in_state H F fun a ha ↦ hFS ha
    obtain ⟨c, e, U', hUc, V', hVe, hWc, hWU', hHe, _, hVF⟩ := H.interp hWcon hWF
    exact ⟨e, ⟨i, hix, W, hWx, hWcon, lem_amstrong3 H hWcon hUc hWc hWU' hHe⟩,
      B.soundness hVe hVF⟩
  · obtain ⟨i, hix, W, hWx, hWcon, hWEY⟩ := exists_common_witness_in_state H (insert e Y)
      fun z hz ↦ Finset.mem_insert.mp hz |>.elim (fun h ↦ h ▸ heS) (fun h ↦ hYS h)
    exact ⟨i, hix, W, hWx, hWcon, H.entails_right (hWEY e (Finset.mem_insert_self e Y))
      (fun c hc ↦ hWEY c (Finset.mem_insert_of_mem hc)) hYb⟩
  · obtain ⟨i, hix, X, hXx, hXcon, hXa⟩ := haS
    obtain ⟨c, e, U, hUc, V, hVe, hXc, hXU, hHe, hHV, hVa⟩ :=
      H.interp hXcon (F := {a}) fun y hy ↦ Finset.mem_singleton.mp hy ▸ hXa
    exact ⟨e, ⟨i, hix, X, hXx, hXcon, lem_amstrong3 H hXcon hUc hXc hXU hHe⟩,
      V, fun d hd ↦ ⟨i, hix, X, hXx, hXcon, lem_amstrong3 H hXcon hUc hXc hXU (hHV d hd)⟩,
      hVe, hVa a (Finset.mem_singleton_self a)⟩

/-- Action of an approximable mapping `H : A → B` on global states, `\DDD(H) : |A| → |B|`. -/
def mapStateOfAppMap {A B : InfoFrame.{u}} (H : ApproximableMap A B)
    (x : GlobalState A) : GlobalState B where
  carrier := {a : B.carrier | ∃ i ∈ x, ∃ X : Finset A.carrier,
    (X : Set A.carrier) ⊆ x ∧ X ∈ A.con i ∧ H.rel i X a}
  isGlobalState := lem_apsc H x

theorem mapStateOfAppMap_def {A B : InfoFrame.{u}} (H : ApproximableMap A B) (x : GlobalState A) :
    (mapStateOfAppMap H x : Set B.carrier) = {a : B.carrier | ∃ i ∈ x, ∃ X : Finset A.carrier,
      (X : Set A.carrier) ⊆ x ∧ X ∈ A.con i ∧ H.rel i X a} := by unfold mapStateOfAppMap; rfl

@[simp, grind =] theorem mem_mapStateOfAppMap_iff {A B : InfoFrame.{u}} {H : ApproximableMap A B}
    {x : GlobalState A} {a : B.carrier} :
    a ∈ mapStateOfAppMap H x ↔ ∃ i ∈ x, ∃ X : Finset A.carrier,
      (X : Set A.carrier) ⊆ x ∧ X ∈ A.con i ∧ H.rel i X a := by
  change a ∈ (mapStateOfAppMap H x : Set B.carrier) ↔ _; rw [mapStateOfAppMap_def]; rfl

/-- Lemma `lem-apmapst`: `\DDD(H) : GlobalState A → GlobalState B` is Scott continuous. -/
theorem lem_apmapst {A B : InfoFrame.{u}} (H : ApproximableMap A B) :
    ScottContinuous (mapStateOfAppMap H) := by
  classical
  intro D hDne hDdir u hDlub
  refine ⟨?_, fun b hb a ha ↦ ?_⟩
  · rintro _ ⟨x, hxD, rfl⟩ a ha
    obtain ⟨i, hix, X, hXx, hXcon, hXa⟩ := mem_mapStateOfAppMap_iff.mp ha
    exact mem_mapStateOfAppMap_iff.mpr
      ⟨i, hDlub.1 hxD hix, X, Subset.trans hXx (hDlub.1 hxD), hXcon, hXa⟩
  · obtain ⟨i, hiu, X, hXu, hXcon, hXa⟩ := mem_mapStateOfAppMap_iff.mp ha
    have heq := hDlub.unique (GlobalState.isLUB_directedUnion D hDne hDdir)
    obtain ⟨x, hxD, hxd⟩ := GlobalState.finset_subset_directed_union hDne hDdir (insert i X)
      (by rw [← GlobalState.coe_directedUnion D hDne hDdir, ← heq]
          exact fun z hz ↦ Finset.mem_insert.mp (Finset.mem_coe.mp hz) |>.elim
            (fun h ↦ h ▸ hiu) (fun h ↦ hXu h))
    exact hb (Set.mem_image_of_mem _ hxD) (mem_mapStateOfAppMap_iff.mpr
      ⟨i, hxd (Finset.mem_coe.mpr (Finset.mem_insert_self i X)), X,
        fun z hz ↦ hxd (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hz)), hXcon, hXa⟩)

theorem mapStateOfAppMap_id (A : InfoFrame.{u}) (x : GlobalState A) :
    mapStateOfAppMap (ApproximableMap.id A) x = x := by
  apply SetLike.ext; intro a; rw [mem_mapStateOfAppMap_iff]
  refine ⟨fun ⟨i, hix, X, hXx, hXcon, hXa⟩ ↦
      x.isGlobalState.2.1 i hix X hXx a hXcon (ApproximableMap.id_rel_iff.mp hXa), fun ha ↦ ?_⟩
  obtain ⟨i, hix, X, hXx, hXcon, hXa⟩ := x.isGlobalState.2.2 a ha
  exact ⟨i, hix, X, hXx, hXcon, ApproximableMap.id_rel_iff.mpr hXa⟩

theorem mapStateOfAppMap_comp {A B C : InfoFrame.{u}} (G : ApproximableMap A B)
    (H : ApproximableMap B C) (x : GlobalState A) :
    mapStateOfAppMap (G.comp H) x = mapStateOfAppMap H (mapStateOfAppMap G x) := by
  classical
  apply SetLike.ext; intro a; simp only [mem_mapStateOfAppMap_iff, ApproximableMap.comp_rel_iff]
  refine ⟨fun ⟨i, hix, X, hXx, _, e, V, hVe, hGe, hGV, hHa⟩ ↦
      ⟨e, ⟨i, hix, X, hXx, G.rel_con hGe, hGe⟩, V,
        fun d hd ↦ ⟨i, hix, X, hXx, G.rel_con (hGV d hd), hGV d hd⟩, hVe, hHa⟩,
    fun ⟨e, heG, V, hVG, hVe, hHa⟩ ↦ ?_⟩
  obtain ⟨i, hix, W, hWx, hWcon, hWEV⟩ := exists_common_witness_in_state G (insert e V)
    fun z hz ↦ Finset.mem_insert.mp hz |>.elim (fun h ↦ h ▸ heG) (fun h ↦ hVG h)
  exact ⟨i, hix, W, hWx, hWcon, e, V, hVe, hWEV e (Finset.mem_insert_self e V),
    fun d hd ↦ hWEV d (Finset.mem_insert_of_mem hd), hHa⟩

/-- The domain functor `\DDD : INF ⥤ DOM`. -/
@[expose] def DDD : INF.{u} ⥤ DOM.{u} where
  obj A := Order.DomainCat.of (GlobalState A.obj)
  map H := Order.DomainCat.ofHom ⟨mapStateOfAppMap H, lem_apmapst H⟩
  map_id A := Order.DomainCat.hom_ext fun x ↦ mapStateOfAppMap_id A.obj x
  map_comp G H := Order.DomainCat.hom_ext fun x ↦ mapStateOfAppMap_comp G H x
theorem DDD_obj (A : INF.{u}) : DDD.obj A = Order.DomainCat.of (GlobalState A.obj) := rfl
theorem DDD_map {A B : INF.{u}} (H : A ⟶ B) :
    DDD.map H = Order.DomainCat.ofHom ⟨mapStateOfAppMap H, lem_apmapst H⟩ := rfl
@[simp] theorem DDD_map_apply {A B : INF.{u}} (H : A ⟶ B) (x : GlobalState A.obj) :
    (DDD.map H).hom x = mapStateOfAppMap H x := rfl

/-- `\DDD[\aINF] ⊆ \aDOM`. -/
theorem DDD_alg (A : aINF.{u}) : Order.algebraicDomainProperty (DDD.obj A.obj) :=
  thm_infdom_AL A.property

/-- `\DDD[\INF_\bt] ⊆ \DOM_\bot`. -/
theorem DDD_truth (A : INFT.{u}) :
    Order.pointedDomainProperty (DDD.obj (TruthInfoFrameCat.forget.obj A)) := by
  obtain ⟨t, ht⟩ := A.hasTruth
  exact ⟨GlobalState.canonicalState A.obj t ∅ (A.obj.empty_mem_con t), thm_infdom_T ht⟩

/-- `\DDD[\aINF_\bt] ⊆ \aDOM_\bot`. -/
theorem DDD_alg_truth (A : aINFT.{u}) :
    Order.algebraicPointedDomainProperty (DDD.obj (TruthInfoFrameCat.forget.obj A.obj)) :=
  ⟨thm_infdom_AL A.property, DDD_truth A.obj⟩

/-- Restriction of `\DDD` to `\aINF ⥤ \aDOM`. -/
@[expose] def DDD_a : aINF.{u} ⥤ aDOM.{u} :=
  Order.algebraicDomainProperty.lift (algebraicInfoFrameProperty.ι ⋙ DDD) DDD_alg
/-- Restriction of `\DDD` to `\INF_\bt ⥤ \DOM_\bot`. -/
@[expose] def DDD_t : INFT.{u} ⥤ DOMBot.{u} :=
  Order.pointedDomainProperty.lift (TruthInfoFrameCat.forget ⋙ DDD) DDD_truth
/-- Restriction of `\DDD` to `\aINF_\bt ⥤ \aDOM_\bot`. -/
@[expose] def DDD_at : aINFT.{u} ⥤ aDOMBot.{u} :=
  Order.algebraicPointedDomainProperty.lift
    (algebraicTruthInfoFrameProperty.ι ⋙ TruthInfoFrameCat.forget ⋙ DDD) DDD_alg_truth
/-- Restriction of `\DDD` to `\sINF ⥤ \DOM`. -/
@[expose] def DDD_s : sINF.{u} ⥤ DOM.{u} := strongInfoFrameProperty.ι ⋙ DDD
/-- Restriction of `\DDD` to `\asINF ⥤ \aDOM`. -/
@[expose] def DDD_as : asINF.{u} ⥤ aDOM.{u} :=
  Order.algebraicDomainProperty.lift (algebraicStrongInfoFrameProperty.ι ⋙ DDD)
    fun A ↦ thm_infdom_AL A.property.1
/-- Restriction of `\DDD` to `\sINF_\bt ⥤ \DOM_\bot`. -/
@[expose] def DDD_st : sINFT.{u} ⥤ DOMBot.{u} :=
  Order.pointedDomainProperty.lift
    (strongTruthInfoFrameProperty.ι ⋙ TruthInfoFrameCat.forget ⋙ DDD) fun A ↦ DDD_truth A.obj
/-- Restriction of `\DDD` to `\asINF_\bt ⥤ \aDOM_\bot`. -/
@[expose] def DDD_ast : asINFT.{u} ⥤ aDOMBot.{u} :=
  Order.algebraicPointedDomainProperty.lift
    (algebraicStrongTruthInfoFrameProperty.ι ⋙ TruthInfoFrameCat.forget ⋙ DDD)
    fun A ↦ ⟨thm_infdom_AL A.property.1, DDD_truth A.obj⟩

/-- Lemma `lem-funcl` summary: `\DDD` sends `aINF` into `aDOM`, `INFT` into `DOMBot`, and
`aINFT` into `aDOMBot`. -/
theorem lem_funcl :
    (∀ A : aINF.{u}, Order.algebraicDomainProperty (DDD.obj A.obj)) ∧
      (∀ A : INFT.{u},
        Order.pointedDomainProperty (DDD.obj (TruthInfoFrameCat.forget.obj A))) ∧
      (∀ A : aINFT.{u},
        Order.algebraicPointedDomainProperty (DDD.obj (TruthInfoFrameCat.forget.obj A.obj))) :=
  ⟨DDD_alg, DDD_truth, DDD_alg_truth⟩

/-! ### The Functor `FFF : DOM ⥤ sINF` -/

private theorem frameOfDomain_con_le {D : Type u} [Preorder D] {B : Set D}
    {hB : Order.IsDomainBasis B} {i : B} {XF : Finset B}
    (hXF : XF ∈ (frameOfDomain D B hB).con i) {c : B} (hc : c ∈ XF) : c.1 ≤ i.1 := by
  rcases hXF with rfl | hXF
  · rw [Finset.mem_singleton.mp hc]
  · exact (hXF c hc).le_of_preorder

private theorem directedOn_image_of_monotone {D D' : Type u} [Preorder D] [Preorder D']
    {T : Set D} (hT : DirectedOn (· ≤ ·) T) {f : D → D'} (hf : Monotone f) :
    DirectedOn (· ≤ ·) (f '' T) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz, hxz, hyz⟩ := hT x hx y hy
  exact ⟨f z, ⟨z, hz, rfl⟩, hf hxz, hf hyz⟩

/-- Lemma `lem-scam`: a Scott-continuous map `f : D → D'` between continuous preorders with
domain bases `B` and `B'` induces an approximable mapping `frameOfDomain D B hB →
frameOfDomain D' B' hB'`. -/
def appMapOfScottContinuous {D D' : Type u} [Preorder D] [Preorder D']
    {B : Set D} {B' : Set D'} (hB : Order.IsDomainBasis B) (hB' : Order.IsDomainBasis B')
    (f : Order.ScottContinuousHom D D') :
    ApproximableMap (frameOfDomain D B hB) (frameOfDomain D' B' hB') where
  rel i XF a := XF ∈ (frameOfDomain D B hB).con i ∧
    (Order.WayBelow a.1 (f i.1) ∨ ∃ c ∈ XF, Order.WayBelow a.1 (f c.1))
  rel_con h := h.1
  entails_right := by
    rintro i XF k Y b ⟨hXF, hk⟩ hXY ⟨_, hbk | ⟨d, hdY, hbd⟩⟩
    · exact ⟨hXF, hk.elim (fun h ↦ Or.inl (hbk.trans h))
        fun ⟨c, hcX, h⟩ ↦ Or.inr ⟨c, hcX, hbk.trans h⟩⟩
    · exact ⟨hXF, (hXY d hdY).2.elim (fun h ↦ Or.inl (hbd.trans h))
        fun ⟨c, hcX, h⟩ ↦ Or.inr ⟨c, hcX, hbd.trans h⟩⟩
  subset_left := by
    rintro i XF XF' b hXF' hsub ⟨_, hbi | ⟨c, hcX, hbc⟩⟩
    · exact ⟨hXF', Or.inl hbi⟩
    · exact ⟨hXF', Or.inr ⟨c, hsub hcX, hbc⟩⟩
  entails_left := by
    rintro i XF XF' b hXF _ hXX' ⟨_, hbi | ⟨d, hdX', hbd⟩⟩
    · exact ⟨hXF, Or.inl hbi⟩
    · obtain ⟨_, hdi | ⟨c, hcX, hdc⟩⟩ := hXX' d hdX'
      · exact ⟨hXF, Or.inl (hbd.mono le_rfl (f.monotone hdi.le_of_preorder))⟩
      · exact ⟨hXF, Or.inr ⟨c, hcX, hbd.mono le_rfl (f.monotone hdc.le_of_preorder)⟩⟩
  acc_left := by
    rintro i j XF b hij ⟨hXF, hrel⟩
    have hXF' := (frameOfDomain D B hB).con_transfer hij hXF
    rcases hij with hij_eq | hij_wb
    · obtain rfl := Finset.singleton_injective hij_eq; exact ⟨hXF', hrel⟩
    · have hij_le := (hij_wb i (Finset.mem_singleton_self i)).le_of_preorder
      exact ⟨hXF', Or.inl (hrel.elim (fun h ↦ h.mono le_rfl (f.monotone hij_le))
        fun ⟨c, hcX, h⟩ ↦ h.mono le_rfl (f.monotone ((frameOfDomain_con_le hXF hcX).trans hij_le)))⟩
  interp := by
    classical
    intro i XF S hXF hXS
    have hSfi : ∀ s ∈ S.image Subtype.val, Order.WayBelow s (f i.1) := fun s hs ↦ by
      obtain ⟨s', hs'S, rfl⟩ := Finset.mem_image.mp hs
      exact (hXS s' hs'S).2.elim (fun h ↦ h)
        fun ⟨c, hcX, h⟩ ↦ h.mono le_rfl (f.monotone (frameOfDomain_con_le hXF hcX))
    obtain ⟨e₀, he₀B', hSe₀, he₀fi⟩ := hB'.exists_between_finset hSfi
    have : Order.IsContinuousPreorder D' := hB'.isContinuousPreorder
    obtain ⟨e', he₀e', he'fi⟩ := he₀fi.exists_between
    obtain ⟨hTne, hTdir, hTlub⟩ := hB i.1
    obtain ⟨_, ⟨d, ⟨hdB, hdi⟩, rfl⟩, he'fd⟩ := (Order.wayBelow_iff.mp he'fi) (f i.1)
      (hTne.image f) (directedOn_image_of_monotone hTdir f.monotone)
      (f.scottContinuous hTne hTdir hTlub) le_rfl
    let dB : B := ⟨d, hdB⟩; let eB : B' := ⟨e₀, he₀B'⟩
    exact ⟨dB, eB, {dB}, Or.inl rfl, {eB}, Or.inl rfl, ⟨hXF, Or.inl hdi⟩,
      fun _ hdU ↦ Finset.mem_singleton.mp hdU ▸ ⟨hXF, Or.inl hdi⟩,
      ⟨Or.inl rfl, Or.inl (he₀e'.mono le_rfl he'fd)⟩,
      fun _ hvV ↦ Finset.mem_singleton.mp hvV ▸ ⟨Or.inl rfl, Or.inl (he₀e'.mono le_rfl he'fd)⟩,
      fun s hs ↦ ⟨Or.inl rfl, Or.inl (hSe₀ s.1 (Finset.mem_image_of_mem _ hs))⟩⟩

theorem appMapOfScottContinuous_rel_def {D D' : Type u} [Preorder D] [Preorder D']
    {B : Set D} {B' : Set D'} (hB : Order.IsDomainBasis B) (hB' : Order.IsDomainBasis B')
    (f : Order.ScottContinuousHom D D') (i : B) (XF : Finset B) (a : B') :
    (appMapOfScottContinuous hB hB' f).rel i XF a = (XF ∈ (frameOfDomain D B hB).con i ∧
      (Order.WayBelow a.1 (f i.1) ∨ ∃ c ∈ XF, Order.WayBelow a.1 (f c.1))) := by
  unfold appMapOfScottContinuous; rfl

@[simp, grind =] theorem appMapOfScottContinuous_rel_iff {D D' : Type u} [Preorder D]
    [Preorder D'] {B : Set D} {B' : Set D'} {hB : Order.IsDomainBasis B}
    {hB' : Order.IsDomainBasis B'} {f : Order.ScottContinuousHom D D'}
    {i : B} {XF : Finset B} {a : B'} :
    (appMapOfScottContinuous hB hB' f).rel i XF a ↔ XF ∈ (frameOfDomain D B hB).con i ∧
      (Order.WayBelow a.1 (f i.1) ∨ ∃ c ∈ XF, Order.WayBelow a.1 (f c.1)) := by
  rw [appMapOfScottContinuous_rel_def]

/-- Second part of Lemma `lem-scam`: `appMapOfScottContinuous` respects truth elements. -/
theorem lem_scam_respectsTruthElements {D D' : Type u} [Preorder D] [Preorder D']
    {B : Set D} {B' : Set D'} (hB : Order.IsDomainBasis B) (hB' : Order.IsDomainBasis B')
    (f : Order.ScottContinuousHom D D') :
    (appMapOfScottContinuous hB hB' f).RespectsTruthElements :=
  (appMapOfScottContinuous hB hB' f).respectsTruthElements_of_truth

theorem appMapOfScottContinuous_id {D : Type u} [Preorder D] {B : Set D}
    (hB : Order.IsDomainBasis B) :
    appMapOfScottContinuous hB hB (Order.ScottContinuousHom.id D) =
      ApproximableMap.id (frameOfDomain D B hB) := by
  apply ApproximableMap.ext_rel; intro i XF a; rw [ApproximableMap.id_rel_iff]
  exact (@appMapOfScottContinuous_rel_iff D D _ _ B B hB hB
    (Order.ScottContinuousHom.id D) i XF a).trans (frameOfDomain_entails_iff hB).symm

theorem appMapOfScottContinuous_comp {D₁ D₂ D₃ : Type u}
    [Preorder D₁] [Preorder D₂] [Preorder D₃] {B₁ : Set D₁} {B₂ : Set D₂} {B₃ : Set D₃}
    (hB₁ : Order.IsDomainBasis B₁) (hB₂ : Order.IsDomainBasis B₂) (hB₃ : Order.IsDomainBasis B₃)
    (f : Order.ScottContinuousHom D₁ D₂) (g : Order.ScottContinuousHom D₂ D₃) :
    appMapOfScottContinuous hB₁ hB₃ (g.comp f) =
      (appMapOfScottContinuous hB₁ hB₂ f).comp (appMapOfScottContinuous hB₂ hB₃ g) := by
  apply ApproximableMap.ext_rel; intro i XF a; constructor
  · intro h; obtain ⟨hXF, ha⟩ := appMapOfScottContinuous_rel_iff.mp h
    have hafi : Order.WayBelow a.1 (g (f i.1)) := ha.elim (fun h ↦ h) fun ⟨c, hcX, h⟩ ↦
      h.mono le_rfl (g.monotone (f.monotone (frameOfDomain_con_le hXF hcX)))
    have : Order.IsContinuousPreorder D₃ := hB₃.isContinuousPreorder
    obtain ⟨a', haa', ha'gfi⟩ := hafi.exists_between
    obtain ⟨hTne, hTdir, hTlub⟩ := hB₂ (f i.1)
    obtain ⟨_, ⟨e, ⟨heB₂, hefi⟩, rfl⟩, ha'ge⟩ := (Order.wayBelow_iff.mp ha'gfi) (g (f i.1))
      (hTne.image g) (directedOn_image_of_monotone hTdir g.monotone)
      (g.scottContinuous hTne hTdir hTlub) le_rfl
    let eB : B₂ := ⟨e, heB₂⟩
    exact ApproximableMap.comp_rel_iff.mpr ⟨eB, {eB}, Or.inl rfl,
      appMapOfScottContinuous_rel_iff.mpr ⟨hXF, Or.inl hefi⟩,
      fun _ hd ↦ Finset.mem_singleton.mp hd ▸
        appMapOfScottContinuous_rel_iff.mpr ⟨hXF, Or.inl hefi⟩,
      appMapOfScottContinuous_rel_iff.mpr ⟨Or.inl rfl, Or.inl (haa'.mono le_rfl ha'ge)⟩⟩
  · intro h
    obtain ⟨_, _, _, hfe, hfV, hga⟩ := ApproximableMap.comp_rel_iff.mp h
    obtain ⟨hXF, hefi⟩ := appMapOfScottContinuous_rel_iff.mp hfe
    obtain ⟨_, hage⟩ := appMapOfScottContinuous_rel_iff.mp hga
    refine appMapOfScottContinuous_rel_iff.mpr ⟨hXF, ?_⟩
    rcases hage with hage | ⟨d, hdV, hagd⟩
    · exact hefi.elim (fun h ↦ Or.inl (hage.mono le_rfl (g.monotone h.le_of_preorder)))
        fun ⟨c, hcX, h⟩ ↦ Or.inr ⟨c, hcX, hage.mono le_rfl (g.monotone h.le_of_preorder)⟩
    · exact (appMapOfScottContinuous_rel_iff.mp (hfV d hdV)).2.elim
        (fun h ↦ Or.inl (hagd.mono le_rfl (g.monotone h.le_of_preorder)))
        fun ⟨c, hcX, h⟩ ↦ Or.inr ⟨c, hcX, hagd.mono le_rfl (g.monotone h.le_of_preorder)⟩

/-- Canonical domain basis on a continuous preorder `D`: compact elements if `D` is algebraic,
and `Set.univ` otherwise. -/
noncomputable def domainBasis (D : Type u) [Preorder D] : Set D :=
  @ite (Set D) (Order.IsAlgebraicPreorder D) (Classical.propDecidable _)
    {k : D | IsCompactElement k} Set.univ

theorem domainBasis_def (D : Type u) [Preorder D] : domainBasis D =
    @ite (Set D) (Order.IsAlgebraicPreorder D) (Classical.propDecidable _)
      {k : D | IsCompactElement k} Set.univ := by unfold domainBasis; rfl

theorem domainBasis_eq_of_isAlgebraic {D : Type u} [Preorder D]
    (hAlg : Order.IsAlgebraicPreorder D) : domainBasis D = {k : D | IsCompactElement k} := by
  classical
  rw [domainBasis_def, ite_eq_left_iff]; exact fun h ↦ absurd hAlg h

theorem domainBasis_eq_of_not_isAlgebraic {D : Type u} [Preorder D]
    (hNAlg : ¬ Order.IsAlgebraicPreorder D) : domainBasis D = Set.univ := by
  classical
  rw [domainBasis_def, ite_eq_right_iff]; exact fun h ↦ absurd h hNAlg

/-- `domainBasis D` is always a domain basis of `D`. -/
theorem isDomainBasis_domainBasis (D : Type u) [Preorder D] [Order.IsContinuousPreorder D] :
    Order.IsDomainBasis (domainBasis D) := by
  by_cases hAlg : Order.IsAlgebraicPreorder D
  · rw [domainBasis_eq_of_isAlgebraic hAlg]
    exact @Order.IsAlgebraicPreorder.isDomainBasis_compact D _ hAlg
  · rw [domainBasis_eq_of_not_isAlgebraic hAlg]; exact Order.IsContinuousPreorder.isDomainBasis_univ

/-- When `D` is algebraic, every element of `domainBasis D` is compact. -/
theorem domainBasis_compact_of_isAlgebraic {D : Type u} [Preorder D]
    (hAlg : Order.IsAlgebraicPreorder D) : ∀ z ∈ domainBasis D, IsCompactElement z := by
  rw [domainBasis_eq_of_isAlgebraic hAlg]; exact fun _ hz ↦ hz

/-- Canonical information frame `\FFF(D)` associated with `D : DOM` using `domainBasis D.obj`. -/
@[expose] noncomputable def FFF_obj (D : DOM.{u}) : InfoFrame.{u} :=
  frameOfDomain D.obj (domainBasis D.obj) (@isDomainBasis_domainBasis D.obj _ D.property)

/-- Functor `\FFF_inf : DOM ⥤ INF` sending a domain `D` to `FFF_obj D`. -/
@[expose] noncomputable def FFF_inf : DOM.{u} ⥤ INF.{u} where
  obj D := InfoFrameCat.of (FFF_obj D)
  map {D₁ D₂} f := appMapOfScottContinuous (@isDomainBasis_domainBasis D₁.obj _ D₁.property)
    (@isDomainBasis_domainBasis D₂.obj _ D₂.property) f.hom.hom
  map_id D := appMapOfScottContinuous_id (@isDomainBasis_domainBasis D.obj _ D.property)
  map_comp {D₁ D₂ D₃} f g := appMapOfScottContinuous_comp
    (@isDomainBasis_domainBasis D₁.obj _ D₁.property)
    (@isDomainBasis_domainBasis D₂.obj _ D₂.property)
    (@isDomainBasis_domainBasis D₃.obj _ D₃.property) f.hom.hom g.hom.hom
@[simp] theorem FFF_inf_obj (D : DOM.{u}) : FFF_inf.obj D = InfoFrameCat.of (FFF_obj D) := rfl

/-- `\FFF[\DOM] ⊆ \sINF`. -/
theorem FFF_strong (D : DOM.{u}) : strongInfoFrameProperty (FFF_inf.obj D) :=
  (thm_dominf D.obj (domainBasis D.obj) (@isDomainBasis_domainBasis D.obj _ D.property)).1

/-- `\FFF[\aDOM] ⊆ \asINF`. -/
theorem FFF_alg_strong (D : aDOM.{u}) : algebraicStrongInfoFrameProperty (FFF_inf.obj D.obj) :=
  let h := thm_dominf D.obj.obj (domainBasis D.obj.obj)
    (@isDomainBasis_domainBasis D.obj.obj _ D.obj.property)
  ⟨h.2.1 (domainBasis_compact_of_isAlgebraic D.property), h.1⟩

/-- `\FFF[\DOM_\bot]` consists of frames admitting truth elements. -/
theorem FFF_truth (D : DOMBot.{u}) :
    ∃ t : (FFF_obj D.obj).carrier, (FFF_obj D.obj).IsTruthElement t := by
  obtain ⟨b, hb⟩ := D.property
  obtain ⟨hbB, htb⟩ := (thm_dominf D.obj.obj (domainBasis D.obj.obj)
    (@isDomainBasis_domainBasis D.obj.obj _ D.obj.property)).2.2 b hb
  exact ⟨⟨b, hbB⟩, htb⟩

/-- Functor `DOMBot ⥤ INFT` equipping `FFF_obj D` with its bottom-element truth witness. -/
@[expose] noncomputable def FFF_toINFT : DOMBot.{u} ⥤ INFT.{u} where
  obj D := TruthInfoFrameCat.of (FFF_obj D.obj) (FFF_truth D)
  map f := TruthInfoFrameCat.ofHom (FFF_inf.map f.hom)
  map_id D := TruthInfoFrameCat.hom_ext (FFF_inf.map_id D.obj)
  map_comp f g := TruthInfoFrameCat.hom_ext (FFF_inf.map_comp f.hom g.hom)
@[simp] theorem FFF_toINFT_obj (D : DOMBot.{u}) :
    FFF_toINFT.obj D = TruthInfoFrameCat.of (FFF_obj D.obj) (FFF_truth D) := rfl
@[simp] theorem FFF_toINFT_map {D₁ D₂ : DOMBot.{u}} (f : D₁ ⟶ D₂) :
    FFF_toINFT.map f = TruthInfoFrameCat.ofHom (FFF_inf.map f.hom) := rfl

/-- The functor `\FFF : DOM ⥤ sINF`. -/
@[expose] noncomputable def FFF : DOM.{u} ⥤ sINF.{u} :=
  strongInfoFrameProperty.lift FFF_inf FFF_strong
/-- Restriction `\FFF_a : aDOM ⥤ asINF`. -/
@[expose] noncomputable def FFF_a : aDOM.{u} ⥤ asINF.{u} :=
  algebraicStrongInfoFrameProperty.lift (Order.algebraicDomainProperty.ι ⋙ FFF_inf) FFF_alg_strong
/-- Restriction `\FFF_t : DOMBot ⥤ sINFT`. -/
@[expose] noncomputable def FFF_t : DOMBot.{u} ⥤ sINFT.{u} :=
  strongTruthInfoFrameProperty.lift FFF_toINFT fun D ↦ FFF_strong D.obj
/-- Restriction `\FFF_at : aDOMBot ⥤ asINFT`. -/
@[expose] noncomputable def FFF_at : aDOMBot.{u} ⥤ asINFT.{u} :=
  algebraicStrongTruthInfoFrameProperty.lift
    (({ obj := fun D ↦ ⟨D.obj, D.property.2⟩, map := fun f ↦ ObjectProperty.homMk f.hom
        map_id := fun _ ↦ rfl, map_comp := fun _ _ ↦ rfl } :
        aDOMBot.{u} ⥤ DOMBot.{u}) ⋙ FFF_toINFT)
    fun D ↦ FFF_alg_strong ⟨D.obj, D.property.1⟩

/-- Lemma `lem-funci` summary: `FFF_inf` takes values in `sINF`, sends algebraic domains into
`asINF`, pointed domains into `sINFT`, and pointed algebraic domains into `asINFT`. -/
theorem lem_funci :
    (∀ D : DOM.{u}, strongInfoFrameProperty (FFF_inf.obj D)) ∧
      (∀ D : aDOM.{u}, algebraicStrongInfoFrameProperty (FFF_inf.obj D.obj)) ∧
      (∀ D : DOMBot.{u}, ∃ t : (FFF_obj D.obj).carrier, (FFF_obj D.obj).IsTruthElement t) ∧
      (∀ D : aDOMBot.{u}, algebraicStrongInfoFrameProperty (FFF_inf.obj D.obj) ∧
        ∃ t : (FFF_obj D.obj).carrier, (FFF_obj D.obj).IsTruthElement t) :=
  ⟨FFF_strong, FFF_alg_strong, FFF_truth, fun D ↦
    ⟨FFF_alg_strong ⟨D.obj, D.property.1⟩, FFF_truth ⟨D.obj, D.property.2⟩⟩⟩

end Papers.arxiv_2502_20991
