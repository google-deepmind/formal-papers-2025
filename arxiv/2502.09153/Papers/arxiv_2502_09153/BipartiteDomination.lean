module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Anil, Manoj Changat, Tanja Dravec,
   Jeny Jacob, Lekshmi Kamal K. Sheela, Iztok Peterin, Polona Repolusk, Rishi Ranjan Singh, "On
   the stress transit function", arXiv:2502.09153, https://arxiv.org/abs/2502.09153. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09153.PolyIntervals
public import PaperLib.Computability.Complexity.SetCover

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# $\mathrm{NP}$-Hardness of Bipartite Dominating Set

Formalizes Bertossi's (1984) polynomial-time reduction from Set Cover to Bipartite Dominating
Set (`bipartiteDominatingSetLanguage_isNPHard`), used in Section 4 of Arun Anil, Manoj Changat,
Tanja Dravec, Jeny Jacob, Lekshmi Kamal K. Sheela, Iztok Peterin, Polona Repolusk, and Rishi
Ranjan Singh, *On the stress transit function* (`arXiv:2502.09153`).

## Source correspondence

- `main.tex`, Section 4 (`\label{sec4}`): Bertossi's reduction
  (`\cite{bert84}`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_09153

open SimpleGraph Computability

/-! ### Bertossi's Reduction: $\mathrm{NP}$-Hardness of Bipartite Dominating Set -/

section BertossiReduction

/-- Construct a `SimpleGraph.FinGraph` on `n` vertices from a symmetric, irreflexive boolean
adjacency predicate. -/
@[reducible]
def mkFinGraph (n : ℕ) (adj : ℕ → ℕ → Bool)
    (hsymm : ∀ u v, u < n → v < n → adj u v = true → adj v u = true)
    (hloopless : ∀ u, u < n → adj u u = false) : SimpleGraph.FinGraph :=
  ⟨n,
    { Adj := fun u v ↦ adj u.1 v.1 = true
      symm := ⟨fun u v h ↦ hsymm u.1 v.1 u.2 v.2 h⟩
      loopless := ⟨fun u h ↦ Bool.noConfusion ((hloopless u.1 u.2).symm.trans h)⟩ }⟩

@[simp]
lemma mkFinGraph_fst (n : ℕ) (adj : ℕ → ℕ → Bool)
    (hsymm : ∀ u v, u < n → v < n → adj u v = true → adj v u = true)
    (hloopless : ∀ u, u < n → adj u u = false) :
    (mkFinGraph n adj hsymm hloopless).1 = n := rfl

lemma mkFinGraph_def (n : ℕ) (adj : ℕ → ℕ → Bool)
    (hsymm : ∀ u v, u < n → v < n → adj u v = true → adj v u = true)
    (hloopless : ∀ u, u < n → adj u u = false) :
    mkFinGraph n adj hsymm hloopless = ⟨n,
      { Adj := fun u v ↦ adj u.1 v.1 = true
        symm := ⟨fun u v h ↦ hsymm u.1 v.1 u.2 v.2 h⟩
        loopless := ⟨fun u h ↦ Bool.noConfusion ((hloopless u.1 u.2).symm.trans h)⟩ }⟩ := rfl

/-- Row-major boolean adjacency encoding of `mkFinGraph n adj hsymm hloopless`. -/
lemma encodeFinGraph_mkFinGraph (n : ℕ) (adj : ℕ → ℕ → Bool)
    (hsymm : ∀ u v, u < n → v < n → adj u v = true → adj v u = true)
    (hloopless : ∀ u, u < n → adj u u = false) :
    SimpleGraph.encodeFinGraph (mkFinGraph n adj hsymm hloopless) =
      (List.range n).flatMap fun u ↦ (List.range n).map fun v ↦ adj u v := by
  classical
  rw [SimpleGraph.encodeFinGraph_def]
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]
  refine List.flatMap_congr fun u _ ↦ ?_
  rw [List.map_map]
  refine List.map_congr_left fun v _ ↦ ?_
  by_cases h : adj u.1 v.1 = true
  · have h' : (mkFinGraph n adj hsymm hloopless).2.Adj u v := h
    exact (@decide_eq_true_iff _ (Classical.propDecidable _) |>.mpr h').trans h.symm
  · have h' : ¬ (mkFinGraph n adj hsymm hloopless).2.Adj u v := h
    exact (@decide_eq_false_iff_not _ (Classical.propDecidable _) |>.mpr h').trans
      (Bool.eq_false_iff.mpr h).symm

/-- Boolean check that every element `v < H.numElems` belongs to at least one `H.sets j`. -/
def everyElemCoveredBool (H : SetCoverInstance) : Bool :=
  (List.range H.numElems).all fun v ↦
    (List.range H.numSets).any fun j ↦
      (setCoverBits H).getD (j * H.numElems + v) false

private lemma everyElemCoveredBool_eq_true_iff (H : SetCoverInstance) :
    everyElemCoveredBool H = true ↔
      ∀ v : Fin H.numElems, ∃ j : Fin H.numSets, v ∈ H.sets j := by
  simp only [everyElemCoveredBool, List.all_eq_true, List.any_eq_true, List.mem_range]
  constructor
  · intro hall v
    obtain ⟨j, hj, hbit⟩ := hall v.1 v.2
    rw [setCoverBits_getD_entry H ⟨j, hj⟩ v, decide_eq_true_eq] at hbit
    exact ⟨⟨j, hj⟩, hbit⟩
  · intro hall v hv
    obtain ⟨j, hvj⟩ := hall ⟨v, hv⟩
    refine ⟨j.1, j.2, ?_⟩
    rw [setCoverBits_getD_entry H j ⟨v, hv⟩, decide_eq_true_eq]
    exact hvj

/-- Adjacency predicate for Bertossi's (1984) bipartite graph on `N + M + 2` vertices:
element vertices `0 .. N - 1`, set vertices `N .. N + M - 1`, and pendant-guard pair
`g₁ = N + M`, `g₂ = N + M + 1`. -/
def setCoverDomAdj (H : SetCoverInstance) (u w : ℕ) : Bool :=
  let N := H.numElems
  let M := H.numSets
  (decide (u < N) && decide (N ≤ w) && decide (w < N + M) &&
    (setCoverBits H).getD ((w - N) * N + u) false) ||
  (decide (w < N) && decide (N ≤ u) && decide (u < N + M) &&
    (setCoverBits H).getD ((u - N) * N + w) false) ||
  (decide (u = N + M) && decide (N ≤ w) && decide (w < N + M)) ||
  (decide (w = N + M) && decide (N ≤ u) && decide (u < N + M)) ||
  (decide (u = N + M) && decide (w = N + M + 1)) ||
  (decide (w = N + M) && decide (u = N + M + 1))

/-- Symmetry of `setCoverDomAdj H`. -/
lemma setCoverDomAdj_symm (H : SetCoverInstance) (u w : ℕ) :
    setCoverDomAdj H u w = true → setCoverDomAdj H w u = true := by
  simp only [setCoverDomAdj, Bool.or_eq_true]
  tauto

/-- Irreflexivity of `setCoverDomAdj H`. -/
lemma setCoverDomAdj_loopless (H : SetCoverInstance) (u : ℕ) :
    setCoverDomAdj H u u = false := by
  apply Bool.eq_false_iff.mpr
  dsimp [setCoverDomAdj]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Bertossi's (1984) polynomial-time Karp reduction from Set Cover to Bipartite Dominating
Set. -/
def setCoverToBipartiteDom (I : SetCoverDecisionInstance) : SimpleGraph.FinGraph × ℕ :=
  let H := I.1
  let k := I.2
  if everyElemCoveredBool H then
    (mkFinGraph (H.numElems + H.numSets + 2) (setCoverDomAdj H)
      (fun u v _ _ h ↦ setCoverDomAdj_symm H u v h)
      (fun u _ ↦ setCoverDomAdj_loopless H u), k + 1)
  else
    (⟨2, ⊥⟩, 0)

lemma setCoverToBipartiteDom_def (I : SetCoverDecisionInstance) :
    setCoverToBipartiteDom I =
      (let H := I.1
       let k := I.2
       if everyElemCoveredBool H then
         (mkFinGraph (H.numElems + H.numSets + 2) (setCoverDomAdj H)
           (fun u v _ _ h ↦ setCoverDomAdj_symm H u v h)
           (fun u _ ↦ setCoverDomAdj_loopless H u), k + 1)
       else
         (⟨2, ⊥⟩, 0)) := rfl

private lemma isBipartite_setCoverDomGraph (H : SetCoverInstance) :
    (mkFinGraph (H.numElems + H.numSets + 2) (setCoverDomAdj H)
      (fun u v _ _ h ↦ setCoverDomAdj_symm H u v h)
      (fun u _ ↦ setCoverDomAdj_loopless H u)).2.IsBipartite := by
  let N := H.numElems
  let M := H.numSets
  refine ⟨SimpleGraph.Coloring.mk
    (fun x : Fin (N + M + 2) ↦ if x.1 < N ∨ x.1 = N + M then (0 : Fin 2) else 1) ?_⟩
  intro u v hadj heq
  change setCoverDomAdj H u.1 v.1 = true at hadj
  simp only [setCoverDomAdj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hadj
  have hcol : (u.1 < N ∨ u.1 = N + M) ↔ (v.1 < N ∨ v.1 = N + M) := by
    by_cases hu : u.1 < N ∨ u.1 = N + M <;> by_cases hv : v.1 < N ∨ v.1 = N + M <;>
      simp [hu, hv] at heq ⊢
  rcases hadj with (((((⟨⟨⟨h1, h2⟩, _⟩, _⟩ | ⟨⟨⟨h1, h2⟩, _⟩, _⟩) |
    ⟨⟨h1, h2⟩, _⟩) | ⟨⟨h1, h2⟩, _⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> omega

/-- Exact soundness and completeness of Bertossi's reduction `setCoverToBipartiteDom`. -/
theorem setCoverToBipartiteDom_mem_iff (I : SetCoverDecisionInstance) :
    setCoverToBipartiteDom I ∈ bipartiteDominatingSetLanguage ↔ I ∈ setCoverLanguage := by
  rcases I with ⟨H, k⟩
  dsimp only [setCoverToBipartiteDom]
  by_cases hcov : everyElemCoveredBool H = true
  · simp only [hcov, ↓reduceIte, mem_bipartiteDominatingSetLanguage_iff,
      mem_dominatingSetLanguage_iff, mem_setCoverLanguage_iff, mkFinGraph_fst]
    refine (and_iff_right (isBipartite_setCoverDomGraph H)).trans ?_
    constructor
    · rintro ⟨D, hDdom, hDcard⟩
      let g₂ : Fin (H.numElems + H.numSets + 2) := ⟨H.numElems + H.numSets + 1, by omega⟩
      have hg_nonempty :
          (D.filter fun x : Fin (H.numElems + H.numSets + 2) ↦
            H.numElems + H.numSets ≤ x.1).Nonempty := by
        by_cases hg2 : g₂ ∈ D
        · exact ⟨g₂, Finset.mem_filter.mpr ⟨hg2, by dsimp [g₂]; omega⟩⟩
        · obtain ⟨w, hwD, hadj⟩ := hDdom g₂ hg2
          change setCoverDomAdj H g₂.1 w.1 = true at hadj
          simp only [setCoverDomAdj, g₂, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq] at hadj
          have hw_ge : H.numElems + H.numSets ≤ w.1 := by
            rcases hadj with (((((⟨⟨⟨_, _⟩, _⟩, _⟩ | ⟨⟨⟨_, _⟩, _⟩, _⟩) |
              ⟨⟨_, _⟩, _⟩) | ⟨⟨_, _⟩, _⟩) | ⟨_, _⟩) | ⟨_, _⟩) <;> omega
          exact ⟨w, Finset.mem_filter.mpr ⟨hwD, hw_ge⟩⟩
      let Dlt := D.filter fun x : Fin (H.numElems + H.numSets + 2) ↦ x.1 < H.numElems + H.numSets
      have hDlt_card : Dlt.card ≤ k := by
        let Dge :=
          D.filter fun x : Fin (H.numElems + H.numSets + 2) ↦ H.numElems + H.numSets ≤ x.1
        have hpart : Dlt.card + Dge.card = D.card := by
          rw [← Finset.card_union_of_disjoint
            (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
          congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]
          refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
          by_cases hlt : x.1 < H.numElems + H.numSets
          · exact Or.inl ⟨hx, hlt⟩
          · exact Or.inr ⟨hx, by omega⟩
        have hpos : 1 ≤ Dge.card := Finset.card_pos.mpr hg_nonempty
        omega
      have hex : ∀ v : Fin H.numElems, ∃ j : Fin H.numSets, v ∈ H.sets j :=
        (everyElemCoveredBool_eq_true_iff H).mp hcov
      let witSet : Fin H.numElems → Fin H.numSets := fun v ↦ Classical.choose (hex v)
      have hwitSet : ∀ v : Fin H.numElems, v ∈ H.sets (witSet v) :=
        fun v ↦ Classical.choose_spec (hex v)
      let fromDlt : Fin (H.numElems + H.numSets + 2) → Finset (Fin H.numSets) := fun x ↦
        if hx : x.1 < H.numElems then {witSet ⟨x.1, hx⟩}
        else if hx2 : x.1 < H.numElems + H.numSets then {⟨x.1 - H.numElems, by omega⟩}
        else ∅
      let C : Finset (Fin H.numSets) := Dlt.biUnion fromDlt
      have hCcard : C.card ≤ k := by
        have hle : C.card ≤ ∑ x ∈ Dlt, (fromDlt x).card := Finset.card_biUnion_le
        have h1 : ∀ x ∈ Dlt, (fromDlt x).card ≤ 1 := fun x _ ↦ by
          dsimp only [fromDlt]
          split_ifs <;> simp
        have hsum : ∑ x ∈ Dlt, (fromDlt x).card ≤ ∑ _x ∈ Dlt, 1 := Finset.sum_le_sum h1
        simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
        omega
      refine ⟨C, fun v ↦ ?_, hCcard⟩
      let ev : Fin (H.numElems + H.numSets + 2) := ⟨v.1, by omega⟩
      by_cases hev : ev ∈ D
      · have hev_lt : ev ∈ Dlt := Finset.mem_filter.mpr ⟨hev, by dsimp [ev]; omega⟩
        refine ⟨witSet v, Finset.mem_biUnion.mpr ⟨ev, hev_lt, ?_⟩, hwitSet v⟩
        dsimp only [fromDlt, ev]
        simp only [v.2, ↓reduceDIte, Finset.mem_singleton]
      · obtain ⟨w, hwD, hadj⟩ := hDdom ev hev
        change setCoverDomAdj H ev.1 w.1 = true at hadj
        simp only [setCoverDomAdj, ev, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq] at hadj
        have hw_bounds : H.numElems ≤ w.1 ∧ w.1 < H.numElems + H.numSets ∧
            (setCoverBits H).getD ((w.1 - H.numElems) * H.numElems + v.1) false = true := by
          rcases hadj with (((((⟨⟨⟨_, h1⟩, h2⟩, h3⟩ | ⟨⟨⟨_, h1⟩, _⟩, _⟩) |
            ⟨⟨_, _⟩, _⟩) | ⟨⟨_, _⟩, _⟩) | ⟨_, _⟩) | ⟨_, _⟩)
          · exact ⟨h1, h2, h3⟩
          all_goals omega
        let j : Fin H.numSets := ⟨w.1 - H.numElems, by omega⟩
        have hw_lt : w ∈ Dlt := Finset.mem_filter.mpr ⟨hwD, hw_bounds.2.1⟩
        have hj_mem : j ∈ fromDlt w := by
          have hnot_lt : ¬ w.1 < H.numElems := by omega
          dsimp only [fromDlt, j]
          simp only [hnot_lt, hw_bounds.2.1, ↓reduceDIte, Finset.mem_singleton]
        have hvj : v ∈ H.sets j := by
          have hbit := hw_bounds.2.2
          rw [setCoverBits_getD_entry H j v, decide_eq_true_eq] at hbit
          exact hbit
        exact ⟨j, Finset.mem_biUnion.mpr ⟨w, hw_lt, hj_mem⟩, hvj⟩
    · rintro ⟨C, hC, hCcard⟩
      let embFn : Fin H.numSets → Fin (H.numElems + H.numSets + 2) :=
        fun j ↦ ⟨H.numElems + j.1, by omega⟩
      let g₁ : Fin (H.numElems + H.numSets + 2) := ⟨H.numElems + H.numSets, by omega⟩
      let D : Finset (Fin (H.numElems + H.numSets + 2)) := insert g₁ (C.image embFn)
      have hDcard : D.card ≤ k + 1 := by
        have h1 : D.card ≤ (C.image embFn).card + 1 := Finset.card_insert_le g₁ (C.image embFn)
        have h2 : (C.image embFn).card ≤ C.card := Finset.card_image_le
        omega
      refine ⟨D, fun x hx ↦ ?_, hDcard⟩
      have hne_g1 : x ≠ g₁ := fun h ↦ hx (h ▸ Finset.mem_insert_self g₁ _)
      have hx_ne : x.1 ≠ H.numElems + H.numSets := fun h ↦ hne_g1 (Fin.ext h)
      by_cases hxN : x.1 < H.numElems
      · obtain ⟨j, hjC, hvj⟩ := hC ⟨x.1, hxN⟩
        refine ⟨embFn j, Finset.mem_insert_of_mem (Finset.mem_image_of_mem embFn hjC), ?_⟩
        change setCoverDomAdj H x.1 (embFn j).1 = true
        dsimp only [embFn]
        simp only [setCoverDomAdj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        left; left; left; left; left
        refine ⟨⟨⟨hxN, by omega⟩, by omega⟩, ?_⟩
        have hsub : H.numElems + j.1 - H.numElems = j.1 := by omega
        rw [hsub, setCoverBits_getD_entry H j ⟨x.1, hxN⟩, decide_eq_true_eq]
        exact hvj
      · refine ⟨g₁, Finset.mem_insert_self g₁ _, ?_⟩
        change setCoverDomAdj H x.1 g₁.1 = true
        have hg1 : g₁.1 = H.numElems + H.numSets := rfl
        simp only [setCoverDomAdj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        by_cases hxNM : x.1 < H.numElems + H.numSets
        · left; left; right
          exact ⟨⟨hg1, by omega⟩, hxNM⟩
        · right
          have hx_last : x.1 = H.numElems + H.numSets + 1 := by have := x.2; omega
          exact ⟨hg1, hx_last⟩
  · have hcovF : everyElemCoveredBool H = false := Bool.eq_false_iff.mpr hcov
    simp only [hcovF, Bool.false_eq_true, ↓reduceIte, mem_bipartiteDominatingSetLanguage_iff,
      mem_dominatingSetLanguage_iff, mem_setCoverLanguage_iff]
    constructor
    · rintro ⟨_, D, hDdom, hDcard⟩
      have hD0 : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hDcard)
      subst hD0
      obtain ⟨w, hw, _⟩ := hDdom ⟨0, by decide⟩ (Finset.notMem_empty _)
      exact (Finset.notMem_empty w hw).elim
    · rintro ⟨C, hC, _⟩
      exact False.elim (hcov (by
        rw [everyElemCoveredBool_eq_true_iff]
        intro v
        obtain ⟨j, _, hvj⟩ := hC v
        exact ⟨j, hvj⟩))

section PolyTimeHelpers

variable {α αΓ : Type} {ea : α → List αΓ}

private lemma c_fst [Finite αΓ] {β βΓ : Type} [Finite βΓ] {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma c_snd [Finite αΓ] {β βΓ : Type} [Finite βΓ] {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma c_const [Finite αΓ] {β βΓ : Type} {eb : β → List βΓ} (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma c_add {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma c_mul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma c_sub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma c_lt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma c_le {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma c_eq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma c_getD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma c_numVertices :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun I ↦ I.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]
    rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

private lemma c_graphBits :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

end PolyTimeHelpers

/-- `setCoverToBipartiteDom` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_setCoverToBipartiteDom :
    ComputableInPolyTime encodeSetCoverDecision encodeFinGraphNat
      setCoverToBipartiteDom := by
  let enc0 := encodeSetCoverDecision
  let encU := encodeProdList enc0 unaryUnit
  let encUW := encodeProdList encU unaryUnit
  have hH0 : ComputableInPolyTime enc0 encodeSetCover (fun I : SetCoverDecisionInstance ↦ I.1) :=
    c_fst
  have hk0 : ComputableInPolyTime enc0 unaryUnit (fun I : SetCoverDecisionInstance ↦ I.2) :=
    c_snd
  have hn0 := hH0.comp computableInPolyTime_numElems_setCover
  have hm0 := hH0.comp computableInPolyTime_numSets_setCover
  have hbits0 := hH0.comp computableInPolyTime_bits_setCover
  have hbitsUW : ComputableInPolyTime encUW (id : List Bool → List Bool)
      (fun r : (SetCoverDecisionInstance × ℕ) × ℕ ↦ setCoverBits r.1.1.1) :=
    (c_fst.comp c_fst).comp hbits0
  have hnUW : ComputableInPolyTime encUW unaryUnit
      (fun r : (SetCoverDecisionInstance × ℕ) × ℕ ↦ r.1.1.1.numElems) :=
    (c_fst.comp c_fst).comp hn0
  have hmUW : ComputableInPolyTime encUW unaryUnit
      (fun r : (SetCoverDecisionInstance × ℕ) × ℕ ↦ r.1.1.1.numSets) :=
    (c_fst.comp c_fst).comp hm0
  have huUW : ComputableInPolyTime encUW unaryUnit
      (fun r : (SetCoverDecisionInstance × ℕ) × ℕ ↦ r.1.2) := c_fst.comp c_snd
  have hwUW : ComputableInPolyTime encUW unaryUnit
      (fun r : (SetCoverDecisionInstance × ℕ) × ℕ ↦ r.2) := c_snd
  have hNM_UW := c_add hnUW hmUW
  have hNM1_UW := c_add hNM_UW (c_const 1)
  have h1 := (((c_lt huUW hnUW).and (c_le hnUW hwUW)).and (c_lt hwUW hNM_UW)).and
    (c_getD hbitsUW (c_add (c_mul (c_sub hwUW hnUW) hnUW) huUW))
  have h2 := (((c_lt hwUW hnUW).and (c_le hnUW huUW)).and (c_lt huUW hNM_UW)).and
    (c_getD hbitsUW (c_add (c_mul (c_sub huUW hnUW) hnUW) hwUW))
  have h3 := ((c_eq huUW hNM_UW).and (c_le hnUW hwUW)).and (c_lt hwUW hNM_UW)
  have h4 := ((c_eq hwUW hNM_UW).and (c_le hnUW huUW)).and (c_lt huUW hNM_UW)
  have h5 := (c_eq huUW hNM_UW).and (c_eq hwUW hNM1_UW)
  have h6 := (c_eq hwUW hNM_UW).and (c_eq huUW hNM1_UW)
  have hadjUW := ((((h1.or h2).or h3).or h4).or h5).or h6
  have hnU : ComputableInPolyTime encU unaryUnit
      (fun q : SetCoverDecisionInstance × ℕ ↦ q.1.1.numElems + q.1.1.numSets + 2) :=
    c_add (c_add (c_fst.comp hn0) (c_fst.comp hm0)) (c_const 2)
  have hdim0 : ComputableInPolyTime enc0 unaryUnit
      (fun I : SetCoverDecisionInstance ↦ I.1.numElems + I.1.numSets + 2) :=
    c_add (c_add hn0 hm0) (c_const 2)
  have hgbits0 := hdim0.build_flatMap_bool (hnU.build_bool_list hadjUW)
  have hcond : ComputableInPolyTime enc0 encodeBool
      (fun I : SetCoverDecisionInstance ↦ everyElemCoveredBool I.1) := by
    have hentry := c_getD hbitsUW (c_add (c_mul hwUW hnUW) huUW)
    exact hn0.forall_lt ((c_fst.comp hm0).exists_lt hentry)
  let rawEnc := encodeProdList (id : List Bool → List Bool) unaryUnit
  have hyes : ComputableInPolyTime enc0 rawEnc
      (fun I : SetCoverDecisionInstance ↦
        ((List.range (I.1.numElems + I.1.numSets + 2)).flatMap fun u ↦
          (List.range (I.1.numElems + I.1.numSets + 2)).map fun w ↦ setCoverDomAdj I.1 u w,
         I.2 + 1)) :=
    hgbits0.prodMk (c_add hk0 (c_const 1))
  have hno : ComputableInPolyTime enc0 rawEnc
      (fun _ : SetCoverDecisionInstance ↦ ([false, false, false, false], 0)) :=
    c_const ([false, false, false, false], 0)
  have hraw := ComputableInPolyTime.ite hcond hyes hno
  rcases computableInPolyTime_iff.mp hraw with ⟨M⟩
  refine computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun I ↦ ?_ }⟩
  have hout := M.outputsFun I
  have henc_bot : SimpleGraph.encodeFinGraph ⟨2, (⊥ : SimpleGraph (Fin 2))⟩ =
      [false, false, false, false] := by
    classical
    simp [SimpleGraph.encodeFinGraph_def, List.finRange]
  have heq_enc : encodeFinGraphNat (setCoverToBipartiteDom I) =
      rawEnc
        (if everyElemCoveredBool I.1 then
          ((List.range (I.1.numElems + I.1.numSets + 2)).flatMap fun u ↦
            (List.range (I.1.numElems + I.1.numSets + 2)).map fun w ↦ setCoverDomAdj I.1 u w,
           I.2 + 1)
        else ([false, false, false, false], 0)) := by
    change encodeProdList SimpleGraph.encodeFinGraph unaryUnit (setCoverToBipartiteDom I) = _
    dsimp only [setCoverToBipartiteDom, rawEnc]
    by_cases hcov : everyElemCoveredBool I.1 = true
    · simp only [hcov, ↓reduceIte]
      rw [encodeProdList_apply, encodeProdList_apply, encodeFinGraph_mkFinGraph]
      rfl
    · have hcovF : everyElemCoveredBool I.1 = false := Bool.eq_false_iff.mpr hcov
      simp only [hcovF, Bool.false_eq_true, ↓reduceIte]
      rw [encodeProdList_apply, encodeProdList_apply, henc_bot]
      rfl
  exact heq_enc ▸ hout

private lemma getElem?_flatMap_const_bd {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const_bd hf as k j hj

private lemma adjBit_eq_true_iff_bd (I : SimpleGraph.FinGraph) {u v : ℕ} (hu : u < I.1)
    (hv : v < I.1) :
    (SimpleGraph.encodeFinGraph I).getD (u * I.1 + v) false = true ↔
      I.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const_bd (m := I.1) (fun _ ↦ by simp) _ u v hv]
  simp [hu, hv]

private noncomputable def finGraphToSetCover (p : SimpleGraph.FinGraph × ℕ) :
    SetCoverDecisionInstance :=
  ({ numElems := p.1.1 * p.1.1
     numSets := 1
     sets := fun _ ↦
       Finset.univ.filter fun idx : Fin (p.1.1 * p.1.1) ↦
         (SimpleGraph.encodeFinGraph p.1).getD idx.1 false = true },
   p.2)

private def setCoverToFinGraph (I : SetCoverDecisionInstance) : SimpleGraph.FinGraph × ℕ :=
  let n := Nat.sqrt I.1.numElems
  let adj : ℕ → ℕ → Bool := fun u w ↦
    decide (u ≠ w) &&
      ((setCoverBits I.1).getD (u * n + w) false && (setCoverBits I.1).getD (w * n + u) false)
  (mkFinGraph n adj
    (fun u w _ _ h ↦ by
      simp only [adj, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨h.1.symm, h.2.2, h.2.1⟩)
    (fun u _ ↦ by simp [adj]),
   I.2)

private lemma mkFinGraph_eq_finGraph {m n : ℕ} (hmn : m = n) (G : SimpleGraph (Fin n))
    (adj : ℕ → ℕ → Bool)
    (hadj : ∀ (u w : Fin n), adj u.1 w.1 = true ↔ G.Adj u w)
    (hs : ∀ u w, u < m → w < m → adj u w = true → adj w u = true)
    (hl : ∀ u, u < m → adj u u = false) :
    mkFinGraph m adj hs hl = ⟨n, G⟩ := by
  subst hmn
  refine Sigma.ext rfl (heq_of_eq (SimpleGraph.ext (funext fun u ↦ funext fun w ↦ propext ?_)))
  exact hadj u w

private lemma setCoverToFinGraph_finGraphToSetCover (p : SimpleGraph.FinGraph × ℕ) :
    setCoverToFinGraph (finGraphToSetCover p) = p := by
  have hg : (setCoverToFinGraph (finGraphToSetCover p)).1 = p.1 := by
    rcases p with ⟨⟨n, G⟩, k⟩
    dsimp only [setCoverToFinGraph, finGraphToSetCover]
    refine mkFinGraph_eq_finGraph (Nat.sqrt_eq n) G _ (fun u w ↦ ?_) _ _
    have hsqrt : (n * n).sqrt = n := Nat.sqrt_eq n
    have huw : u.1 * (n * n).sqrt + w.1 < n * n := by rw [hsqrt]; nlinarith [u.2, w.2]
    have hwu : w.1 * (n * n).sqrt + u.1 < n * n := by rw [hsqrt]; nlinarith [u.2, w.2]
    have hbit1 : (setCoverBits
        { numElems := n * n, numSets := 1,
          sets := fun _ ↦ Finset.univ.filter fun idx : Fin (n * n) ↦
            (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD idx.1 false = true }).getD
        (u.1 * (n * n).sqrt + w.1) false = true ↔ G.Adj u w := by
      have h1 := setCoverBits_getD_entry
        { numElems := n * n, numSets := 1,
          sets := fun _ ↦ Finset.univ.filter fun idx : Fin (n * n) ↦
            (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD idx.1 false = true }
        ⟨0, Nat.zero_lt_one⟩ ⟨u.1 * (n * n).sqrt + w.1, huw⟩
      simp only [zero_mul, zero_add] at h1
      rw [h1, decide_eq_true_eq, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      simpa [hsqrt] using adjBit_eq_true_iff_bd ⟨n, G⟩ u.2 w.2
    have hbit2 : (setCoverBits
        { numElems := n * n, numSets := 1,
          sets := fun _ ↦ Finset.univ.filter fun idx : Fin (n * n) ↦
            (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD idx.1 false = true }).getD
        (w.1 * (n * n).sqrt + u.1) false = true ↔ G.Adj w u := by
      have h2 := setCoverBits_getD_entry
        { numElems := n * n, numSets := 1,
          sets := fun _ ↦ Finset.univ.filter fun idx : Fin (n * n) ↦
            (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD idx.1 false = true }
        ⟨0, Nat.zero_lt_one⟩ ⟨w.1 * (n * n).sqrt + u.1, hwu⟩
      simp only [zero_mul, zero_add] at h2
      rw [h2, decide_eq_true_eq, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      simpa [hsqrt] using adjBit_eq_true_iff_bd ⟨n, G⟩ w.2 u.2
    simp only [Bool.and_eq_true, decide_eq_true_eq, hbit1, hbit2]
    exact ⟨fun ⟨_, h, _⟩ ↦ h,
      fun h ↦ ⟨fun heq ↦ G.loopless.irrefl u (Fin.ext heq ▸ h), h, h.symm⟩⟩
  exact Prod.ext hg rfl

private lemma computableInPolyTime_finGraphToSetCover :
    ComputableInPolyTime encodeFinGraphNat encodeSetCoverDecision
      finGraphToSetCover := by
  let enc0 := encodeFinGraphNat
  have hI0 : ComputableInPolyTime enc0 SimpleGraph.encodeFinGraph
      (fun p : SimpleGraph.FinGraph × ℕ ↦ p.1) := c_fst
  have hk0 : ComputableInPolyTime enc0 unaryUnit (fun p : SimpleGraph.FinGraph × ℕ ↦ p.2) := c_snd
  have hn0 := hI0.comp c_numVertices
  have hbits0 := hI0.comp c_graphBits
  have hone : ComputableInPolyTime enc0 unaryUnit (fun _ : SimpleGraph.FinGraph × ℕ ↦ 1) :=
    c_const 1
  have hcomp := (((c_mul hn0 hn0).prodMk hone).prodMk hbits0).prodMk hk0
  rcases computableInPolyTime_iff.mp hcomp with ⟨M⟩
  refine computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun p ↦ ?_ }⟩
  have hout := M.outputsFun p
  have heq_enc : encodeSetCoverDecision (finGraphToSetCover p) =
      encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) id) unaryUnit
        (((p.1.1 * p.1.1, 1), SimpleGraph.encodeFinGraph p.1), p.2) := by
    rw [encodeSetCoverDecision_def, encodeProdList_apply, encodeSetCover_def]
    simp only [finGraphToSetCover, encodeProdList_apply]
    congr 1; congr 1; congr 1; congr 1
    dsimp only [id_eq]
    refine List.ext_getElem ?_ fun idx hidx1 hidx2 ↦ ?_
    · rw [SimpleGraph.length_encodeFinGraph]
      simp only [setCoverBits_def, List.length_flatMap, List.length_map, List.length_finRange,
        List.map_const', List.sum_replicate, smul_eq_mul, one_mul]
    · have hidx : idx < p.1.1 * p.1.1 := by
        rwa [SimpleGraph.length_encodeFinGraph] at hidx2
      have hget : (setCoverBits (finGraphToSetCover p).1).getD idx false =
          (SimpleGraph.encodeFinGraph p.1).getD idx false := by
        dsimp only [finGraphToSetCover]
        have h1 := setCoverBits_getD_entry
          { numElems := p.1.1 * p.1.1, numSets := 1,
            sets := fun _ ↦ Finset.univ.filter fun idx : Fin (p.1.1 * p.1.1) ↦
              (SimpleGraph.encodeFinGraph p.1).getD idx.1 false = true }
          ⟨0, Nat.zero_lt_one⟩ ⟨idx, hidx⟩
        simp only [zero_mul, zero_add] at h1
        rw [h1]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.decide_eq_true]
      dsimp only [finGraphToSetCover] at hget
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hidx1, List.getElem?_eq_getElem hidx2] at hget
      simpa using hget
  exact heq_enc ▸ hout

private lemma computableInPolyTime_setCoverToFinGraph :
    ComputableInPolyTime encodeSetCoverDecision encodeFinGraphNat
      setCoverToFinGraph := by
  let enc0 := encodeSetCoverDecision
  let encU := encodeProdList enc0 unaryUnit
  let encUW := encodeProdList encU unaryUnit
  have hH0 : ComputableInPolyTime enc0 encodeSetCover (fun I : SetCoverDecisionInstance ↦ I.1) :=
    c_fst
  have hk0 : ComputableInPolyTime enc0 unaryUnit (fun I : SetCoverDecisionInstance ↦ I.2) :=
    c_snd
  have hn0 :=
    (hH0.comp computableInPolyTime_numElems_setCover).comp computableInPolyTime_isqrt_unary
  have hbits0 := hH0.comp computableInPolyTime_bits_setCover
  have hnU : ComputableInPolyTime encU unaryUnit
      (fun q : SetCoverDecisionInstance × ℕ ↦ Nat.sqrt q.1.1.numElems) := c_fst.comp hn0
  have hnUW : ComputableInPolyTime encUW unaryUnit
      (fun r : (SetCoverDecisionInstance × ℕ) × ℕ ↦ Nat.sqrt r.1.1.1.numElems) :=
    c_fst.comp hnU
  have hbitsUW : ComputableInPolyTime encUW (id : List Bool → List Bool)
      (fun r : (SetCoverDecisionInstance × ℕ) × ℕ ↦ setCoverBits r.1.1.1) :=
    (c_fst.comp c_fst).comp hbits0
  have huUW : ComputableInPolyTime encUW unaryUnit
      (fun r : (SetCoverDecisionInstance × ℕ) × ℕ ↦ r.1.2) := c_fst.comp c_snd
  have hwUW : ComputableInPolyTime encUW unaryUnit
      (fun r : (SetCoverDecisionInstance × ℕ) × ℕ ↦ r.2) := c_snd
  have hadjUW := (c_eq huUW hwUW).not.and
    ((c_getD hbitsUW (c_add (c_mul huUW hnUW) hwUW)).and
      (c_getD hbitsUW (c_add (c_mul hwUW hnUW) huUW)))
  have hgbits0 := hn0.build_flatMap_bool (hnU.build_bool_list hadjUW)
  rcases computableInPolyTime_iff.mp (hgbits0.prodMk hk0) with ⟨M⟩
  refine computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun I ↦ ?_ }⟩
  have hout := M.outputsFun I
  have heq_enc : encodeFinGraphNat (setCoverToFinGraph I) =
      encodeProdList (id : List Bool → List Bool) unaryUnit
        ((List.range (Nat.sqrt I.1.numElems)).flatMap fun u ↦
          (List.range (Nat.sqrt I.1.numElems)).map fun w ↦
            decide (u ≠ w) &&
              ((setCoverBits I.1).getD (u * Nat.sqrt I.1.numElems + w) false &&
                (setCoverBits I.1).getD (w * Nat.sqrt I.1.numElems + u) false),
         I.2) := by
    change encodeProdList SimpleGraph.encodeFinGraph unaryUnit (setCoverToFinGraph I) = _
    dsimp only [setCoverToFinGraph]
    rw [encodeProdList_apply, encodeProdList_apply, encodeFinGraph_mkFinGraph]
    rfl
  exact heq_enc ▸ hout

/-- `bipartiteDominatingSetLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeFinGraphNat` (Bertossi 1984). -/
theorem bipartiteDominatingSetLanguage_isNPHard :
    IsNPHard encodeFinGraphNat bipartiteDominatingSetLanguage :=
  setCoverLanguage_isNPHard.of_retract_manyOneReducible
    (polyTimeManyOneReducible_iff.mpr
      ⟨setCoverToBipartiteDom, computableInPolyTime_setCoverToBipartiteDom,
       fun I ↦ (setCoverToBipartiteDom_mem_iff I).symm⟩)
    finGraphToSetCover setCoverToFinGraph
    computableInPolyTime_finGraphToSetCover computableInPolyTime_setCoverToFinGraph
    setCoverToFinGraph_finGraphToSetCover

end BertossiReduction

end Papers.arxiv_2502_09153
