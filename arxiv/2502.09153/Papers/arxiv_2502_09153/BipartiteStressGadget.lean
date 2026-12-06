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
public import Papers.arxiv_2502_09153.BipartiteDomination
public import PaperLib.Computability.Complexity.Bipartite
/-!
# Stress-Set Reduction Gadget and Correctness for Bipartite Graphs

Formalizes the graph gadget construction and reduction correctness
(`bipartiteDomToBipartiteStress`, `bipartiteDomToBipartiteStress_mem_iff`) for Theorem 30 of
Arun Anil, Manoj Changat, Tanja Dravec, Jeny Jacob, Lekshmi Kamal K. Sheela, Iztok Peterin,
Polona Repolusk, and Rishi Ranjan Singh, *On the stress transit function* (`arXiv:2502.09153`).

## Source correspondence

- `main.tex`, Section 4 (`\label{sec4}`): Theorem 30
  (`\label{fig:bipartite}`, line 665).

## Formalization notes

None.
-/
@[expose] public section
namespace Papers.arxiv_2502_09153
open SimpleGraph Computability
/-! ### Stress Gadget Construction and Reduction Correctness -/

section StressGadget

/-- Deterministic `I.1`-round 2-coloring trace from `bipartiteColorStep`. -/
noncomputable def bipColorRun (I : SimpleGraph.FinGraph) : List Bool :=
  iterUnary bipartiteColorStep (fun G : SimpleGraph.FinGraph ↦ List.replicate (2 * G.1) false)
    I I.1
/-- Deterministic 2-coloring assigned to vertex `u < I.1` by `bipColorRun I`. -/
noncomputable def bipColor (I : SimpleGraph.FinGraph) (u : ℕ) : Bool :=
  (bipColorRun I).getD (I.1 + u) false
/-- Number of vertices in color class `A = {u < I.1 | bipColor I u = false}`. -/
noncomputable def countClassA (I : SimpleGraph.FinGraph) : ℕ :=
  ((List.range I.1).filter fun u ↦ !(bipColor I u)).length
/-- Number of vertices in color class `B = {u < I.1 | bipColor I u = true}`. -/
noncomputable def countClassB (I : SimpleGraph.FinGraph) : ℕ :=
  ((List.range I.1).filter fun u ↦ bipColor I u).length

/-- Exact polynomial-time dominating-set decider for bipartite graphs where one color class
has cardinality `< 2`. -/
noncomputable def smallClassDomDecider (I : SimpleGraph.FinGraph) (k : ℕ) : Bool :=
  if decide (countClassA I < 2) then
    decide (countClassA I +
      ((List.range I.1).filter fun b ↦
        bipColor I b && (List.range I.1).all fun a ↦
          !(!(bipColor I a) &&
            (SimpleGraph.encodeFinGraph I).getD (a * I.1 + b) false)).length ≤ k)
  else
    decide (countClassB I +
      ((List.range I.1).filter fun a ↦
        !(bipColor I a) && (List.range I.1).all fun b ↦
          !(bipColor I b &&
            (SimpleGraph.encodeFinGraph I).getD (a * I.1 + b) false)).length ≤ k)

/-- Adjacency predicate for the `3 * I.1 + 2`-vertex bipartite graph `G'` (`main.tex` line 675,
`Figure \ref{fig:bipartite}`). -/
noncomputable def stressGadgetAdj (I : SimpleGraph.FinGraph) (u w : ℕ) : Bool :=
  let n := I.1
  (decide (u < n) && decide (w < n) &&
    (SimpleGraph.encodeFinGraph I).getD (u * n + w) false) ||
  (decide (u < n) && decide (w = n + u)) ||
  (decide (w < n) && decide (u = n + w)) ||
  (decide (n ≤ u) && decide (u < 2 * n) && decide (w = n + u)) ||
  (decide (n ≤ w) && decide (w < 2 * n) && decide (u = n + w)) ||
  (decide (n ≤ u) && decide (u < 2 * n) && !(bipColor I (u - n)) && decide (w = 3 * n)) ||
  (decide (n ≤ w) && decide (w < 2 * n) && !(bipColor I (w - n)) && decide (u = 3 * n)) ||
  (decide (n ≤ u) && decide (u < 2 * n) && bipColor I (u - n) && decide (w = 3 * n + 1)) ||
  (decide (n ≤ w) && decide (w < 2 * n) && bipColor I (w - n) && decide (u = 3 * n + 1)) ||
  (decide (u = 3 * n) && decide (w = 3 * n + 1)) ||
  (decide (w = 3 * n) && decide (u = 3 * n + 1))

private lemma getElem?_flatMap_const_cx {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const_cx hf as k j hj
private lemma adjBit_eq_true_iff_cx (I : SimpleGraph.FinGraph) {u v : ℕ} (hu : u < I.1)
    (hv : v < I.1) :
    (SimpleGraph.encodeFinGraph I).getD (u * I.1 + v) false = true ↔
      I.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const_cx (m := I.1) (fun _ ↦ by simp) _ u v hv]
  simp [hu, hv]
private lemma stressGadgetAdj_eq_true_iff (I : SimpleGraph.FinGraph) (u w : ℕ) :
    stressGadgetAdj I u w = true ↔
      (u < I.1 ∧ w < I.1 ∧ (SimpleGraph.encodeFinGraph I).getD (u * I.1 + w) false = true) ∨
      (u < I.1 ∧ w = I.1 + u) ∨ (w < I.1 ∧ u = I.1 + w) ∨
      (I.1 ≤ u ∧ u < 2 * I.1 ∧ w = I.1 + u) ∨ (I.1 ≤ w ∧ w < 2 * I.1 ∧ u = I.1 + w) ∨
      (I.1 ≤ u ∧ u < 2 * I.1 ∧ bipColor I (u - I.1) = false ∧ w = 3 * I.1) ∨
      (I.1 ≤ w ∧ w < 2 * I.1 ∧ bipColor I (w - I.1) = false ∧ u = 3 * I.1) ∨
      (I.1 ≤ u ∧ u < 2 * I.1 ∧ bipColor I (u - I.1) = true ∧ w = 3 * I.1 + 1) ∨
      (I.1 ≤ w ∧ w < 2 * I.1 ∧ bipColor I (w - I.1) = true ∧ u = 3 * I.1 + 1) ∨
      (u = 3 * I.1 ∧ w = 3 * I.1 + 1) ∨ (w = 3 * I.1 ∧ u = 3 * I.1 + 1) := by
  dsimp [stressGadgetAdj]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    and_assoc, or_assoc]

/-- Symmetry of `stressGadgetAdj I`. -/
lemma stressGadgetAdj_symm (I : SimpleGraph.FinGraph) (u w : ℕ) :
    stressGadgetAdj I u w = true → stressGadgetAdj I w u = true := by
  rw [stressGadgetAdj_eq_true_iff, stressGadgetAdj_eq_true_iff]
  rintro (⟨h1, h2, h3⟩ | h | h | h | h | h | h | h | h | h | h)
  · exact Or.inl ⟨h2, h1, (adjBit_eq_true_iff_cx I h2 h1).mpr
      ((adjBit_eq_true_iff_cx I h1 h2).mp h3).symm⟩
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl h)))))))))

/-- Irreflexivity of `stressGadgetAdj I`. -/
lemma stressGadgetAdj_loopless (I : SimpleGraph.FinGraph) (u : ℕ) :
    stressGadgetAdj I u u = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [stressGadgetAdj_eq_true_iff] at h
  rcases h with ⟨h1, _, h3⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · exact I.2.loopless.irrefl ⟨u, h1⟩ ((adjBit_eq_true_iff_cx I h1 h1).mp h3)
  all_goals omega

/-- The `3 * I.1 + 2`-vertex bipartite graph `G'` (`main.tex` line 675). -/
@[reducible]
noncomputable def stressGadgetGraph (I : SimpleGraph.FinGraph) : SimpleGraph.FinGraph :=
  mkFinGraph (3 * I.1 + 2) (stressGadgetAdj I)
    (fun u v _ _ h ↦ stressGadgetAdj_symm I u v h)
    (fun u _ ↦ stressGadgetAdj_loopless I u)

lemma stressGadgetGraph_def (I : SimpleGraph.FinGraph) :
    stressGadgetGraph I = mkFinGraph (3 * I.1 + 2) (stressGadgetAdj I)
      (fun u v _ _ h ↦ stressGadgetAdj_symm I u v h)
      (fun u _ ↦ stressGadgetAdj_loopless I u) := rfl
private lemma gadget_dist_le {I : SimpleGraph.FinGraph} {u v : Fin (3 * I.1 + 2)}
    (p : (stressGadgetGraph I).2.Walk u v) :
    (stressGadgetGraph I).2.dist u v ≤ p.length :=
  SimpleGraph.dist_le p

/-- Polynomial-time Karp reduction from Bipartite Dominating Set to Bipartite Stress Set
(`main.tex` line 675, `Figure \ref{fig:bipartite}`). -/
noncomputable def bipartiteDomToBipartiteStress
    (p : SimpleGraph.FinGraph × ℕ) : SimpleGraph.FinGraph × ℕ :=
  let I := p.1; let k := p.2
  if isBipartiteFinGraphDecider I && decide (2 ≤ countClassA I) &&
      decide (2 ≤ countClassB I) then (stressGadgetGraph I, k + I.1)
  else if isBipartiteFinGraphDecider I && smallClassDomDecider I k then (⟨2, ⊤⟩, 2)
  else (⟨2, ⊤⟩, 0)

lemma bipartiteDomToBipartiteStress_def (p : SimpleGraph.FinGraph × ℕ) :
    bipartiteDomToBipartiteStress p =
      (if isBipartiteFinGraphDecider p.1 && decide (2 ≤ countClassA p.1) &&
          decide (2 ≤ countClassB p.1) then (stressGadgetGraph p.1, p.2 + p.1.1)
       else if isBipartiteFinGraphDecider p.1 && smallClassDomDecider p.1 p.2 then (⟨2, ⊤⟩, 2)
       else (⟨2, ⊤⟩, 0)) := rfl
private lemma count_range_bool (n : ℕ) (f : ℕ → Bool) :
    ((List.range n).filter f).length =
      ((Finset.univ : Finset (Fin n)).filter fun u ↦ f u.1 = true).card := by
  let p : Fin n → Bool := fun u ↦ f u.1
  have hlen : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)]; congr 1; ext x; simp
  rw [← hlen]
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]; rfl
private lemma bipColor_adj_ne {I : SimpleGraph.FinGraph}
    (hbip : isBipartiteFinGraphDecider I = true) {u v : Fin I.1} (hadj : I.2.Adj u v) :
    bipColor I u.1 ≠ bipColor I v.1 := by
  rw [isBipartiteFinGraphDecider_def] at hbip
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne] at hbip
  rcases hbip u.1 u.2 v.1 v.2 with hno | hne
  · exact absurd ((adjBit_eq_true_iff_cx I u.2 v.2).mpr hadj) (by rw [hno]; simp)
  · exact hne
private lemma domination_iff_of_small_class {n : ℕ} {G : SimpleGraph (Fin n)}
    {c : Fin n → Bool}
    [DecidablePred fun b : Fin n ↦ c b = true ∧ ∀ a : Fin n, c a = false → ¬ G.Adj a b]
    (hc : ∀ {u v : Fin n}, G.Adj u v → c u ≠ c v)
    (hsmall : (Finset.univ.filter fun u : Fin n ↦ c u = false).card ≤ 1) (k : ℕ) :
    (∃ D : Finset (Fin n), G.IsDominatingSet (D : Set (Fin n)) ∧ D.card ≤ k) ↔
      (Finset.univ.filter fun u : Fin n ↦ c u = false).card +
        (Finset.univ.filter fun b : Fin n ↦
          c b = true ∧ ∀ a : Fin n, c a = false → ¬ G.Adj a b).card ≤ k := by
  classical
  let A := Finset.univ.filter fun u : Fin n ↦ c u = false
  let IsoB := Finset.univ.filter fun b : Fin n ↦
    c b = true ∧ ∀ a : Fin n, c a = false → ¬ G.Adj a b
  have hdisj : Disjoint A IsoB := Finset.disjoint_left.mpr fun x hxA hxB ↦ by
    have h1 := (Finset.mem_filter.mp hxA).2; have h2 := (Finset.mem_filter.mp hxB).2.1
    rw [h1] at h2; exact Bool.noConfusion h2
  constructor
  · rintro ⟨D, hDdom, hDcard⟩
    have hiso_sub : IsoB ⊆ D := by
      intro b hb; by_contra hbD
      obtain ⟨w, hwD, hadj⟩ := hDdom b hbD
      obtain ⟨hcb, hnoA⟩ := (Finset.mem_filter.mp hb).2
      have hcw_ne := hc hadj.symm
      have hcw : c w = false := by cases h : c w <;> simp_all
      exact hnoA w hcw hadj.symm
    rcases Nat.eq_zero_or_pos A.card with hA0 | hApos
    · have hle := (Finset.card_le_card hiso_sub).trans hDcard; dsimp [A, IsoB] at *; omega
    · have hA1 : A.card = 1 := by dsimp [A] at *; omega
      obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hA1
      have ha₀A : a₀ ∈ A := ha₀ ▸ Finset.mem_singleton_self a₀
      have hca₀ : c a₀ = false := (Finset.mem_filter.mp ha₀A).2
      have hex_dom : ∃ w ∈ D, w ∉ IsoB := by
        by_cases ha₀D : a₀ ∈ D
        · exact ⟨a₀, ha₀D, fun h ↦ Finset.disjoint_left.mp hdisj ha₀A h⟩
        · obtain ⟨w, hwD, hadj⟩ := hDdom a₀ ha₀D
          exact ⟨w, hwD, fun hwIso ↦ (Finset.mem_filter.mp hwIso).2.2 a₀ hca₀ hadj⟩
      obtain ⟨w, hwD, hwNotIso⟩ := hex_dom
      have hcard_ins := (Finset.card_le_card (Finset.insert_subset hwD hiso_sub)).trans hDcard
      rw [Finset.card_insert_of_notMem hwNotIso] at hcard_ins; dsimp [A, IsoB] at *; omega
  · intro hle
    refine ⟨A ∪ IsoB, fun x hx ↦ ?_, ?_⟩
    · have hxA : x ∉ A := fun h ↦ hx (Finset.mem_union_left _ h)
      have hxB : x ∉ IsoB := fun h ↦ hx (Finset.mem_union_right _ h)
      have hcx : c x = true := by cases h : c x <;> simp_all [A]
      have hnot_all : ¬ ∀ a : Fin n, c a = false → ¬ G.Adj a x :=
        fun hall ↦ hxB (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hcx, hall⟩)
      push Not at hnot_all; obtain ⟨a, hca, hadj⟩ := hnot_all
      exact ⟨a, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hca⟩),
        hadj.symm⟩
    · rw [Finset.card_union_of_disjoint hdisj]; exact hle
private lemma smallClass_filter_card_eq (I : SimpleGraph.FinGraph) (neg : Bool)
    [DecidablePred fun b : Fin I.1 ↦
      (bipColor I b.1 ^^ neg) = true ∧
        ∀ a : Fin I.1, (bipColor I a.1 ^^ neg) = false → ¬ I.2.Adj a b] :
    ((List.range I.1).filter fun b ↦
      (bipColor I b ^^ neg) && (List.range I.1).all fun a ↦
        !(!(bipColor I a ^^ neg) &&
          (SimpleGraph.encodeFinGraph I).getD (a * I.1 + b) false)).length =
      (Finset.univ.filter fun b : Fin I.1 ↦
        (bipColor I b.1 ^^ neg) = true ∧
          ∀ a : Fin I.1, (bipColor I a.1 ^^ neg) = false → ¬ I.2.Adj a b).card := by
  classical
  rw [count_range_bool]; congr 1; ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff]
  refine and_congr_right fun _ ↦ ⟨fun hall a hca hadj ↦ ?_, fun hall a ha ↦ ?_⟩
  · rcases hall a.1 a.2 with h1 | h2
    · rw [hca] at h1; exact Bool.noConfusion h1
    · exact absurd ((adjBit_eq_true_iff_cx I a.2 b.2).mpr hadj) (by rw [h2]; simp)
  · by_cases hca : (bipColor I a ^^ neg) = false
    · right; exact Bool.eq_false_iff.mpr fun hadj ↦
        hall ⟨a, ha⟩ hca ((adjBit_eq_true_iff_cx I ha b.2).mp hadj)
    · left; cases h : bipColor I a ^^ neg <;> simp_all
private lemma smallClassDomDecider_eq_true_iff {I : SimpleGraph.FinGraph}
    (hbip : isBipartiteFinGraphDecider I = true)
    (hsmall : countClassA I < 2 ∨ countClassB I < 2) (k : ℕ) :
    smallClassDomDecider I k = true ↔ (I, k) ∈ dominatingSetLanguage := by
  classical
  have hcntA : countClassA I =
      (Finset.univ.filter fun u : Fin I.1 ↦ bipColor I u.1 = false).card := by
    rw [countClassA, count_range_bool]; congr 1
  have hcntB : countClassB I =
      (Finset.univ.filter fun u : Fin I.1 ↦ bipColor I u.1 = true).card := by
    rw [countClassB, count_range_bool]
  rw [smallClassDomDecider, mem_dominatingSetLanguage_iff]
  by_cases hA2 : countClassA I < 2
  · simp only [hA2, decide_true, ↓reduceIte, decide_eq_true_eq]
    have hiso := smallClass_filter_card_eq I false; simp only [Bool.xor_false] at hiso
    rw [hcntA, hiso]
    exact (domination_iff_of_small_class (bipColor_adj_ne hbip) (by omega) k).symm
  · have hB2 : countClassB I < 2 := hsmall.resolve_left hA2
    simp only [hA2, decide_false, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
    have hcntB' : countClassB I =
        (Finset.univ.filter fun u : Fin I.1 ↦ !(bipColor I u.1) = false).card := by
      rw [hcntB]; congr 1; exact Finset.filter_congr fun u _ ↦ by cases bipColor I u.1 <;> rfl
    have hiso := smallClass_filter_card_eq I true; simp only [Bool.xor_true, Bool.not_not] at hiso
    have hsw : ((List.range I.1).filter fun a ↦
        !(bipColor I a) && (List.range I.1).all fun b ↦
          !(bipColor I b && (SimpleGraph.encodeFinGraph I).getD (a * I.1 + b) false)).length =
        ((List.range I.1).filter fun b ↦
          !(bipColor I b) && (List.range I.1).all fun a ↦
            !(bipColor I a && (SimpleGraph.encodeFinGraph I).getD (a * I.1 + b) false)).length := by
      congr 1; refine List.filter_congr fun a ha ↦ ?_
      rw [List.mem_range] at ha; congr 1; apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff]
      refine ⟨fun hall b hb ↦ ?_, fun hall b hb ↦ ?_⟩
      · rcases hall b hb with h | h
        · exact Or.inl h
        · right; apply Bool.eq_false_iff.mpr fun hadj ↦ Bool.noConfusion
            (h.symm.trans ((adjBit_eq_true_iff_cx I ha hb).mpr
              ((adjBit_eq_true_iff_cx I hb ha).mp hadj).symm))
      · rcases hall b hb with h | h
        · exact Or.inl h
        · right; apply Bool.eq_false_iff.mpr fun hadj ↦ Bool.noConfusion
            (h.symm.trans ((adjBit_eq_true_iff_cx I hb ha).mpr
              ((adjBit_eq_true_iff_cx I ha hb).mp hadj).symm))
    rw [hcntB', hsw, hiso]; rw [hcntB'] at hB2
    exact (domination_iff_of_small_class (c := fun u ↦ !(bipColor I u.1))
      (fun {u v} hadj h ↦ bipColor_adj_ne hbip hadj (Bool.not_inj h))
      (by simpa using Nat.lt_succ_iff.mp hB2) k).symm
private def vVert (n : ℕ) (i : Fin n) : Fin (3 * n + 2) := ⟨i.1, by omega⟩
private def aVert (n : ℕ) (i : Fin n) : Fin (3 * n + 2) := ⟨n + i.1, by omega⟩
private def bVert (n : ℕ) (i : Fin n) : Fin (3 * n + 2) := ⟨2 * n + i.1, by omega⟩
private def cVert (n : ℕ) : Fin (3 * n + 2) := ⟨3 * n, by omega⟩
private def dVert (n : ℕ) : Fin (3 * n + 2) := ⟨3 * n + 1, by omega⟩
private def guardVert (n : ℕ) (b : Bool) : Fin (3 * n + 2) := if b then dVert n else cVert n
private lemma vVert_inj {n : ℕ} {i j : Fin n} (h : vVert n i = vVert n j) : i = j :=
  Fin.ext (by have := congrArg Fin.val h; dsimp [vVert] at this; exact this)
private lemma aVert_inj {n : ℕ} {i j : Fin n} (h : aVert n i = aVert n j) : i = j :=
  Fin.ext (by have := congrArg Fin.val h; dsimp [aVert] at this; omega)
private lemma bVert_inj {n : ℕ} {i j : Fin n} (h : bVert n i = bVert n j) : i = j :=
  Fin.ext (by have := congrArg Fin.val h; dsimp [bVert] at this; omega)
private lemma walk_cons_of_ne {W : Type*} {H : SimpleGraph W} {x y : W} (hne : x ≠ y)
    (p : H.Walk x y) : ∃ (z : W) (hadj : H.Adj x z) (q : H.Walk z y), p = Walk.cons hadj q := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons h q => exact ⟨_, h, q, rfl⟩
private lemma walk_concat_of_ne {W : Type*} {H : SimpleGraph W} {x y : W} (hne : x ≠ y)
    (p : H.Walk x y) :
    ∃ (z : W) (q : H.Walk x z) (hadj : H.Adj z y), p = q.concat hadj := by
  cases p using Walk.concatRec with
  | Hnil => exact (hne rfl).elim
  | Hconcat q h => exact ⟨_, q, h, rfl⟩
private lemma gadget_fin_cases (n : ℕ) (z : Fin (3 * n + 2)) :
    (∃ r, z = vVert n r) ∨ (∃ r, z = aVert n r) ∨
      (∃ r, z = bVert n r) ∨ z = cVert n ∨ z = dVert n := by
  by_cases h1 : z.1 < n
  · exact Or.inl ⟨⟨z.1, h1⟩, Fin.ext rfl⟩
  · by_cases h2 : z.1 < 2 * n
    · exact Or.inr (Or.inl ⟨⟨z.1 - n, by omega⟩, Fin.ext (by dsimp [aVert]; omega)⟩)
    · by_cases h3 : z.1 < 3 * n
      · exact Or.inr (Or.inr (Or.inl ⟨⟨z.1 - 2 * n, by omega⟩,
          Fin.ext (by dsimp [bVert]; omega)⟩))
      · by_cases h4 : z.1 = 3 * n
        · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext h4))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext (by dsimp [dVert]; omega)))))
private lemma gadget_adj_vVert_vVert (I : SimpleGraph.FinGraph) (i j : Fin I.1) :
    (stressGadgetGraph I).2.Adj (vVert I.1 i) (vVert I.1 j) ↔ I.2.Adj i j := by
  change stressGadgetAdj I i.1 j.1 = true ↔ I.2.Adj i j
  rw [stressGadgetAdj_eq_true_iff]
  constructor
  · rintro (⟨_, _, hbit⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _)
    · exact (adjBit_eq_true_iff_cx I i.2 j.2).mp hbit
    all_goals omega
  · intro hadj; exact Or.inl ⟨i.2, j.2, (adjBit_eq_true_iff_cx I i.2 j.2).mpr hadj⟩
private lemma gadget_adj_vVert_aVert (I : SimpleGraph.FinGraph) (i : Fin I.1) :
    (stressGadgetGraph I).2.Adj (vVert I.1 i) (aVert I.1 i) := by
  change stressGadgetAdj I i.1 (I.1 + i.1) = true
  rw [stressGadgetAdj_eq_true_iff]; exact Or.inr (Or.inl ⟨i.2, rfl⟩)
private lemma gadget_adj_aVert_bVert (I : SimpleGraph.FinGraph) (i : Fin I.1) :
    (stressGadgetGraph I).2.Adj (aVert I.1 i) (bVert I.1 i) := by
  change stressGadgetAdj I (I.1 + i.1) (2 * I.1 + i.1) = true; rw [stressGadgetAdj_eq_true_iff]
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)))
private lemma gadget_adj_aVert_guardVert {I : SimpleGraph.FinGraph} {i : Fin I.1} {b : Bool}
    (hb : bipColor I i.1 = b) :
    (stressGadgetGraph I).2.Adj (aVert I.1 i) (guardVert I.1 b) := by
  have hsub : I.1 + i.1 - I.1 = i.1 := by omega
  cases b
  · change stressGadgetAdj I (I.1 + i.1) (3 * I.1) = true; rw [stressGadgetAdj_eq_true_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by omega, by omega, by rwa [hsub], rfl⟩)))))
  · change stressGadgetAdj I (I.1 + i.1) (3 * I.1 + 1) = true; rw [stressGadgetAdj_eq_true_iff]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by omega, by omega, by rwa [hsub], rfl⟩)))))))
private lemma gadget_adj_guardVert_opp (I : SimpleGraph.FinGraph) (b : Bool) :
    (stressGadgetGraph I).2.Adj (guardVert I.1 b) (guardVert I.1 (!b)) := by
  cases b <;> change stressGadgetAdj I _ _ = true <;>
    simp [stressGadgetAdj, guardVert, cVert, dVert]

private lemma gadget_adj_bVert_iff (I : SimpleGraph.FinGraph) (i : Fin I.1)
    (x : Fin (3 * I.1 + 2)) :
    (stressGadgetGraph I).2.Adj (bVert I.1 i) x ↔ x = aVert I.1 i := by
  refine ⟨fun hadj ↦ ?_, fun h ↦ h ▸ (gadget_adj_aVert_bVert I i).symm⟩
  change stressGadgetAdj I (2 * I.1 + i.1) x.1 = true at hadj
  rw [stressGadgetAdj_eq_true_iff] at hadj
  rcases hadj with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals first | omega | (apply Fin.ext; dsimp [aVert]; omega)
private lemma gadget_adj_aVert_iff (I : SimpleGraph.FinGraph) (i : Fin I.1)
    (x : Fin (3 * I.1 + 2)) :
    (stressGadgetGraph I).2.Adj (aVert I.1 i) x ↔
      x = vVert I.1 i ∨ x = bVert I.1 i ∨
        (bipColor I i.1 = false ∧ x = cVert I.1) ∨
        (bipColor I i.1 = true ∧ x = dVert I.1) := by
  constructor
  · intro hadj; change stressGadgetAdj I (I.1 + i.1) x.1 = true at hadj
    rw [stressGadgetAdj_eq_true_iff] at hadj; have hsub : I.1 + i.1 - I.1 = i.1 := by omega
    rcases hadj with _ | _ | _ | _ | _ | ⟨_, _, h3, _⟩ | _ | ⟨_, _, h3, _⟩ | _ | _ | _
    all_goals first
      | omega
      | (left; apply Fin.ext; dsimp [vVert]; omega)
      | (right; left; apply Fin.ext; dsimp [bVert]; omega)
      | (right; right; left; exact ⟨by rwa [hsub] at h3, Fin.ext (by dsimp [cVert]; omega)⟩)
      | (right; right; right; exact ⟨by rwa [hsub] at h3, Fin.ext (by dsimp [dVert]; omega)⟩)
  · rintro (rfl | rfl | ⟨hc, rfl⟩ | ⟨hd, rfl⟩)
    · exact (gadget_adj_vVert_aVert I i).symm
    · exact gadget_adj_aVert_bVert I i
    · exact gadget_adj_aVert_guardVert hc
    · exact gadget_adj_aVert_guardVert hd
private lemma gadget_adj_vVert_iff (I : SimpleGraph.FinGraph) (i : Fin I.1)
    (x : Fin (3 * I.1 + 2)) :
    (stressGadgetGraph I).2.Adj (vVert I.1 i) x ↔
      x = aVert I.1 i ∨ ∃ j : Fin I.1, I.2.Adj i j ∧ x = vVert I.1 j := by
  constructor
  · intro hadj; change stressGadgetAdj I i.1 x.1 = true at hadj
    rw [stressGadgetAdj_eq_true_iff] at hadj
    rcases hadj with ⟨_, hx, hbit⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
    all_goals first
      | omega
      | (left; apply Fin.ext; dsimp [aVert]; omega)
      | (right; exact ⟨⟨x.1, hx⟩, (adjBit_eq_true_iff_cx I i.2 hx).mp hbit, Fin.ext rfl⟩)
  · rintro (rfl | ⟨j, hadj, rfl⟩)
    · exact gadget_adj_vVert_aVert I i
    · exact (gadget_adj_vVert_vVert I i j).mpr hadj
private lemma gadget_adj_guardVert_iff (I : SimpleGraph.FinGraph) (b : Bool)
    (x : Fin (3 * I.1 + 2)) :
    (stressGadgetGraph I).2.Adj (guardVert I.1 b) x ↔
      x = guardVert I.1 (!b) ∨ ∃ i : Fin I.1, bipColor I i.1 = b ∧ x = aVert I.1 i := by
  constructor
  · intro hadj
    cases b
    · change stressGadgetAdj I (3 * I.1) x.1 = true at hadj
      rw [stressGadgetAdj_eq_true_iff] at hadj
      rcases hadj with _ | _ | _ | _ | _ | _ | ⟨_, _, h3, _⟩ | _ | _ | _ | _
      all_goals first
        | omega
        | (left; exact Fin.ext (by dsimp [guardVert, dVert]; omega))
        | (right; refine ⟨⟨x.1 - I.1, by omega⟩, h3, Fin.ext (by dsimp [aVert]; omega)⟩)
    · change stressGadgetAdj I (3 * I.1 + 1) x.1 = true at hadj
      rw [stressGadgetAdj_eq_true_iff] at hadj
      rcases hadj with _ | _ | _ | _ | _ | _ | _ | _ | ⟨_, _, h3, _⟩ | _ | _
      all_goals first
        | omega
        | (left; exact Fin.ext (by dsimp [guardVert, cVert]; omega))
        | (right; refine ⟨⟨x.1 - I.1, by omega⟩, h3, Fin.ext (by dsimp [aVert]; omega)⟩)
  · rintro (rfl | ⟨i, hb, rfl⟩)
    · exact gadget_adj_guardVert_opp I b
    · exact (gadget_adj_aVert_guardVert hb).symm
private noncomputable def gadgetCol (I : SimpleGraph.FinGraph) (x : ℕ) : Fin 2 :=
  if x < I.1 then (if bipColor I x then 1 else 0)
  else if x < 2 * I.1 then (if bipColor I (x - I.1) then 0 else 1)
  else if x < 3 * I.1 then (if bipColor I (x - 2 * I.1) then 1 else 0)
  else if x = 3 * I.1 then 0
  else 1
private lemma gadgetCol_lt {I : SimpleGraph.FinGraph} {x : ℕ} (hx : x < I.1) :
    gadgetCol I x = if bipColor I x then 1 else 0 := by simp [gadgetCol, hx]
private lemma gadgetCol_add_n {I : SimpleGraph.FinGraph} {x : ℕ} (hx : x < I.1) :
    gadgetCol I (I.1 + x) = if bipColor I x then 0 else 1 := by
  simp [gadgetCol, show ¬ I.1 + x < I.1 by omega, show I.1 + x < 2 * I.1 by omega]
private lemma gadgetCol_add_2n {I : SimpleGraph.FinGraph} {x : ℕ} (hx : x < I.1) :
    gadgetCol I (2 * I.1 + x) = if bipColor I x then 1 else 0 := by
  simp [gadgetCol, show ¬ 2 * I.1 + x < I.1 by omega, show ¬ 2 * I.1 + x < 2 * I.1 by omega,
    show 2 * I.1 + x < 3 * I.1 by omega]
private lemma gadgetCol_3n (I : SimpleGraph.FinGraph) : gadgetCol I (3 * I.1) = 0 := by
  simp [gadgetCol, show ¬ 3 * I.1 < I.1 by omega, show ¬ 3 * I.1 < 2 * I.1 by omega]
private lemma gadgetCol_3n1 (I : SimpleGraph.FinGraph) : gadgetCol I (3 * I.1 + 1) = 1 := by
  simp [gadgetCol, show ¬ 3 * I.1 + 1 < I.1 by omega, show ¬ 3 * I.1 + 1 < 2 * I.1 by omega,
    show ¬ 3 * I.1 + 1 < 3 * I.1 by omega]
private noncomputable def gadgetColoring {I : SimpleGraph.FinGraph}
    (hbip : isBipartiteFinGraphDecider I = true) :
    (stressGadgetGraph I).2.Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (fun x : Fin (3 * I.1 + 2) ↦ gadgetCol I x.1) fun {u v} hadj heq ↦ by
    change stressGadgetAdj I u.1 v.1 = true at hadj
    rw [stressGadgetAdj_eq_true_iff] at hadj
    rcases hadj with ⟨hu, hv, hbit⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩ | ⟨hu1, hu2, hv⟩ |
      ⟨hv1, hv2, hu⟩ | ⟨hu1, hu2, hc, hv⟩ | ⟨hv1, hv2, hc, hu⟩ |
      ⟨hu1, hu2, hd, hv⟩ | ⟨hv1, hv2, hd, hu⟩ | ⟨hu, hv⟩ | ⟨hv, hu⟩
    · have hne := bipColor_adj_ne hbip ((adjBit_eq_true_iff_cx I hu hv).mp hbit)
      rw [gadgetCol_lt hu, gadgetCol_lt hv] at heq
      cases hb1 : bipColor I u.1 <;> cases hb2 : bipColor I v.1 <;> simp_all
    · rw [hv, gadgetCol_lt hu, gadgetCol_add_n hu] at heq
      cases hb : bipColor I u.1 <;> simp [hb] at heq
    · rw [hu, gadgetCol_add_n hv, gadgetCol_lt hv] at heq
      cases hb : bipColor I v.1 <;> simp [hb] at heq
    · have h1 : u.1 = I.1 + (u.1 - I.1) := by omega
      have h2 : v.1 = 2 * I.1 + (u.1 - I.1) := by omega
      rw [h1, h2, gadgetCol_add_n (by omega), gadgetCol_add_2n (by omega)] at heq
      cases hb : bipColor I (u.1 - I.1) <;> simp [hb] at heq
    · have h1 : v.1 = I.1 + (v.1 - I.1) := by omega
      have h2 : u.1 = 2 * I.1 + (v.1 - I.1) := by omega
      rw [h1, h2, gadgetCol_add_2n (by omega), gadgetCol_add_n (by omega)] at heq
      cases hb : bipColor I (v.1 - I.1) <;> simp [hb] at heq
    · have h1 : u.1 = I.1 + (u.1 - I.1) := by omega
      rw [h1, hv, gadgetCol_add_n (by omega), gadgetCol_3n, hc] at heq; simp at heq
    · have h1 : v.1 = I.1 + (v.1 - I.1) := by omega
      rw [hu, h1, gadgetCol_3n, gadgetCol_add_n (by omega), hc] at heq; simp at heq
    · have h1 : u.1 = I.1 + (u.1 - I.1) := by omega
      rw [h1, hv, gadgetCol_add_n (by omega), gadgetCol_3n1, hd] at heq; simp at heq
    · have h1 : v.1 = I.1 + (v.1 - I.1) := by omega
      rw [hu, h1, gadgetCol_3n1, gadgetCol_add_n (by omega), hd] at heq; simp at heq
    · rw [hu, hv, gadgetCol_3n, gadgetCol_3n1] at heq; simp at heq
    · rw [hu, hv, gadgetCol_3n1, gadgetCol_3n] at heq; simp at heq
private lemma isBipartite_stressGadgetGraph {I : SimpleGraph.FinGraph}
    (hbip : isBipartiteFinGraphDecider I = true) : (stressGadgetGraph I).2.IsBipartite :=
  ⟨gadgetColoring hbip⟩
private lemma walk_parity_of_coloring {W : Type*} {H : SimpleGraph W} (c : H.Coloring (Fin 2))
    {x y : W} (p : H.Walk x y) : ((c y).1 + p.length) % 2 = (c x).1 % 2 := by
  induction p with
  | nil => simp
  | @cons u v w huv q ih =>
    have hne : (c u).1 ≠ (c v).1 := fun h ↦ c.valid huv (Fin.ext h)
    have hu2 := (c u).2; have hv2 := (c v).2; rw [Walk.length_cons]; omega
private lemma bVert_mem_of_isStressSet {I : SimpleGraph.FinGraph} {X : Set (Fin (3 * I.1 + 2))}
    (hX : IsStressSet (stressGadgetGraph I).2 X) (i : Fin I.1) : bVert I.1 i ∈ X := by
  obtain ⟨x, hx, y, hy, hmem⟩ := isStressSet_iff.mp hX (bVert I.1 i)
  obtain ⟨hxy, hall⟩ := mem_stressInterval.mp hmem
  by_cases hbx : bVert I.1 i = x
  · exact hbx ▸ hx
  · by_cases hby : bVert I.1 i = y
    · exact hby ▸ hy
    · obtain ⟨p, hp⟩ := hxy.exists_walk_length_eq_dist
      obtain ⟨p₁, p₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp (hall p hp)
      obtain ⟨z₁, q₁, hadj₁, rfl⟩ := walk_concat_of_ne (Ne.symm hbx) p₁
      obtain ⟨z₂, hadj₂, q₂, rfl⟩ := walk_cons_of_ne hby p₂
      have hz₁ : z₁ = aVert I.1 i := (gadget_adj_bVert_iff I i z₁).mp hadj₁.symm
      have hz₂ : z₂ = aVert I.1 i := (gadget_adj_bVert_iff I i z₂).mp hadj₂
      subst hz₁; subst hz₂
      have hnodup := (Walk.IsGeodesic.isPath hp).support_nodup
      rw [Walk.support_append, List.nodup_append] at hnodup
      have ha_mem1 : aVert I.1 i ∈ (q₁.concat hadj₁).support := by
        rw [Walk.support_concat]; exact List.mem_append_left _ (Walk.end_mem_support q₁)
      have ha_mem2 : aVert I.1 i ∈ (Walk.cons hadj₂ q₂).support.tail := by
        rw [Walk.support_cons, List.tail_cons]; exact Walk.start_mem_support q₂
      exact (hnodup.2.2 (aVert I.1 i) ha_mem1 (aVert I.1 i) ha_mem2 rfl).elim
private lemma stressInterval_aVert_subset_bVert (I : SimpleGraph.FinGraph) (i : Fin I.1)
    {x : Fin (3 * I.1 + 2)} (hne : x ≠ bVert I.1 i) :
    stressInterval (stressGadgetGraph I).2 (aVert I.1 i) x ⊆
      stressInterval (stressGadgetGraph I).2 (bVert I.1 i) x := by
  intro z hz
  obtain ⟨hax, hall⟩ := mem_stressInterval.mp hz
  refine mem_stressInterval.mpr
    ⟨(gadget_adj_aVert_bVert I i).symm.reachable.trans hax, fun p hp ↦ ?_⟩
  obtain ⟨w, hadj, q, rfl⟩ := walk_cons_of_ne hne.symm p
  have hw : w = aVert I.1 i := (gadget_adj_bVert_iff I i w).mp hadj; subst hw
  have hq_geo : q.IsGeodesic := Walk.IsGeodesic.of_append_right (p := hadj.toWalk) hp
  exact List.mem_cons_of_mem _ (hall q hq_geo)
private lemma exists_aWalk_avoid_vVert (I : SimpleGraph.FinGraph) (i j : Fin I.1) :
    ∃ p : (stressGadgetGraph I).2.Walk (aVert I.1 i) (aVert I.1 j),
      p.length = (if bipColor I i.1 = bipColor I j.1 then 2 else 3) ∧
        ∀ w : Fin I.1, vVert I.1 w ∉ p.support := by
  by_cases hcol : bipColor I i.1 = bipColor I j.1
  · simp only [hcol, ↓reduceIte]
    refine ⟨Walk.cons (gadget_adj_aVert_guardVert rfl)
      (Walk.cons (gadget_adj_aVert_guardVert hcol.symm).symm Walk.nil), rfl, fun w hw ↦ ?_⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    rcases hw with h | h | h <;> cases hc : bipColor I i.1 <;>
      exact absurd (congrArg Fin.val (by simpa [hc] using h))
        (by dsimp [guardVert, vVert, aVert, cVert, dVert]; omega)
  · simp only [hcol, ↓reduceIte]
    have hc' : bipColor I j.1 = !(bipColor I i.1) := by
      cases h1 : bipColor I i.1 <;> cases h2 : bipColor I j.1 <;> simp_all
    refine ⟨Walk.cons (gadget_adj_aVert_guardVert rfl)
      (Walk.cons (gadget_adj_guardVert_opp I (bipColor I i.1))
        (Walk.cons (gadget_adj_aVert_guardVert hc').symm Walk.nil)), rfl, fun w hw ↦ ?_⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    rcases hw with h | h | h | h <;> cases hc : bipColor I i.1 <;>
      exact absurd (congrArg Fin.val (by simpa [hc] using h))
        (by dsimp [guardVert, vVert, aVert, cVert, dVert]; omega)
private lemma dist_aVert_same_color (I : SimpleGraph.FinGraph) {i j : Fin I.1} (hij : i ≠ j)
    (hcol : bipColor I i.1 = bipColor I j.1) :
    (stressGadgetGraph I).2.dist (aVert I.1 i) (aVert I.1 j) = 2 := by
  obtain ⟨p, hlen, _⟩ := exists_aWalk_avoid_vVert I i j; simp only [hcol, ↓reduceIte] at hlen
  have hle : (stressGadgetGraph I).2.dist (aVert I.1 i) (aVert I.1 j) ≤ 2 :=
    (gadget_dist_le p).trans (by omega)
  have hnot_adj : ¬ (stressGadgetGraph I).2.Adj (aVert I.1 i) (aVert I.1 j) := by
    rw [gadget_adj_aVert_iff]
    rintro (h | h | ⟨_, h⟩ | ⟨_, h⟩) <;>
      exact absurd (congrArg Fin.val h) (by dsimp [vVert, aVert, bVert, cVert, dVert]; omega)
  have hreach : (stressGadgetGraph I).2.Reachable (aVert I.1 i) (aVert I.1 j) := ⟨p⟩
  have hne0 : (stressGadgetGraph I).2.dist (aVert I.1 i) (aVert I.1 j) ≠ 0 := fun h ↦
    hij (aVert_inj ((hreach.dist_eq_zero_iff).mp h))
  have hne1 : (stressGadgetGraph I).2.dist (aVert I.1 i) (aVert I.1 j) ≠ 1 := fun h ↦
    hnot_adj (dist_eq_one_iff_adj.mp h)
  omega
private lemma dist_aVert_diff_color (I : SimpleGraph.FinGraph) {i j : Fin I.1}
    (hcol : bipColor I i.1 ≠ bipColor I j.1) :
    (stressGadgetGraph I).2.dist (aVert I.1 i) (aVert I.1 j) = 3 := by
  obtain ⟨p₀, hlen₀, _⟩ := exists_aWalk_avoid_vVert I i j; simp only [hcol, ↓reduceIte] at hlen₀
  have hle : (stressGadgetGraph I).2.dist (aVert I.1 i) (aVert I.1 j) ≤ 3 :=
    (gadget_dist_le p₀).trans (by omega)
  have hreach₀ : (stressGadgetGraph I).2.Reachable (aVert I.1 i) (aVert I.1 j) := ⟨p₀⟩
  obtain ⟨p, hp⟩ := hreach₀.exists_walk_length_eq_dist
  have hne_a : aVert I.1 i ≠ aVert I.1 j := fun h ↦ hcol (by rw [aVert_inj h])
  obtain ⟨x₁, h₁, p₁, rfl⟩ := walk_cons_of_ne hne_a p
  have hx₁_ne : x₁ ≠ aVert I.1 j := by
    rw [gadget_adj_aVert_iff] at h₁
    rcases h₁ with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact fun h ↦ absurd (congrArg Fin.val h)
        (by dsimp [vVert, aVert, bVert, cVert, dVert]; omega)
  obtain ⟨x₂, h₂, p₂, rfl⟩ := walk_cons_of_ne hx₁_ne p₁
  cases p₂ with
  | nil =>
    rw [gadget_adj_aVert_iff] at h₁
    have h₂' := (gadget_adj_aVert_iff I j x₁).mp h₂.symm
    rcases h₁ with rfl | rfl | ⟨hc₁, rfl⟩ | ⟨hd₁, rfl⟩ <;>
      rcases h₂' with h | h | ⟨hc₂, h⟩ | ⟨hd₂, h⟩ <;>
      first
      | exact absurd (congrArg Fin.val h) (by dsimp [vVert, aVert, bVert, cVert, dVert]; omega)
      | exact absurd (hc₁.trans hc₂.symm) hcol
      | exact absurd (hd₁.trans hd₂.symm) hcol
      | (have hij := vVert_inj h; subst hij; exact absurd rfl hcol)
      | (have hij := bVert_inj h; subst hij; exact absurd rfl hcol)
  | cons _ _ =>
    simp only [Walk.length_cons] at hp
    change _ = (stressGadgetGraph I).2.dist (aVert I.1 i) (aVert I.1 j) at hp
    omega
private lemma dist_bVert_bVert_eq (I : SimpleGraph.FinGraph) {i j : Fin I.1} (hij : i ≠ j) :
    (stressGadgetGraph I).2.dist (bVert I.1 i) (bVert I.1 j) =
      (stressGadgetGraph I).2.dist (aVert I.1 i) (aVert I.1 j) + 2 ∧
      (stressGadgetGraph I).2.Reachable (bVert I.1 i) (bVert I.1 j) := by
  obtain ⟨pa, _, _⟩ := exists_aWalk_avoid_vVert I i j
  have hreach : (stressGadgetGraph I).2.Reachable (bVert I.1 i) (bVert I.1 j) :=
    (gadget_adj_aVert_bVert I i).symm.reachable.trans
      (SimpleGraph.Reachable.trans ⟨pa⟩ (gadget_adj_aVert_bVert I j).reachable)
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  obtain ⟨x₁, h₁, p₁, rfl⟩ := walk_cons_of_ne (fun h ↦ hij (bVert_inj h)) p
  have hx₁ := (gadget_adj_bVert_iff I i x₁).mp h₁; subst hx₁
  have hne_ab : aVert I.1 i ≠ bVert I.1 j := fun h ↦
    absurd (congrArg Fin.val h) (by dsimp [aVert, bVert]; omega)
  obtain ⟨x₂, q, h₂, rfl⟩ := walk_concat_of_ne hne_ab p₁
  have hx₂ := (gadget_adj_bVert_iff I j x₂).mp h₂.symm; subst hx₂
  have hq_geo : q.IsGeodesic :=
    Walk.IsGeodesic.of_append_left (Walk.IsGeodesic.of_append_right (p := h₁.toWalk) hp)
  have hp_len : (Walk.cons h₁ (q.concat h₂)).length =
      (stressGadgetGraph I).2.dist (bVert I.1 i) (bVert I.1 j) := hp
  have hq_len : q.length =
      (stressGadgetGraph I).2.dist (aVert I.1 i) (aVert I.1 j) := hq_geo
  refine ⟨?_, hreach⟩
  rw [Walk.length_cons, Walk.length_concat, hq_len] at hp_len; omega
private lemma bVert_same_color_props (I : SimpleGraph.FinGraph) {i j : Fin I.1} (hij : i ≠ j)
    (hcol : bipColor I i.1 = bipColor I j.1) :
    aVert I.1 i ∈ stressInterval (stressGadgetGraph I).2 (bVert I.1 i) (bVert I.1 j) ∧
      (bipColor I i.1 = false →
        cVert I.1 ∈ stressInterval (stressGadgetGraph I).2 (bVert I.1 i) (bVert I.1 j)) ∧
      (bipColor I i.1 = true →
        dVert I.1 ∈ stressInterval (stressGadgetGraph I).2 (bVert I.1 i) (bVert I.1 j)) := by
  obtain ⟨hdist_b, hreach⟩ := dist_bVert_bVert_eq I hij
  rw [dist_aVert_same_color I hij hcol] at hdist_b
  have hne_b : bVert I.1 i ≠ bVert I.1 j := fun h ↦ hij (bVert_inj h)
  have hmid : ∀ (p : (stressGadgetGraph I).2.Walk (bVert I.1 i) (bVert I.1 j)), p.IsGeodesic →
      ∃ (x₂ : Fin (3 * I.1 + 2)) (h₂ : (stressGadgetGraph I).2.Adj (aVert I.1 i) x₂)
        (h₃ : (stressGadgetGraph I).2.Adj x₂ (aVert I.1 j)),
        p = Walk.cons (gadget_adj_aVert_bVert I i).symm
          (Walk.cons h₂ (Walk.cons h₃ (Walk.cons (gadget_adj_aVert_bVert I j) Walk.nil))) := by
    intro p hp
    have hp_len : p.length = 4 := by
      have h : p.length = (stressGadgetGraph I).2.dist (bVert I.1 i) (bVert I.1 j) := hp; omega
    obtain ⟨x₁, h₁, p₁, rfl⟩ := walk_cons_of_ne hne_b p
    have hx₁ := (gadget_adj_bVert_iff I i x₁).mp h₁; subst hx₁
    have hne_ab : aVert I.1 i ≠ bVert I.1 j := fun h ↦
      absurd (congrArg Fin.val h) (by dsimp [aVert, bVert]; omega)
    obtain ⟨x₂, h₂, p₂, rfl⟩ := walk_cons_of_ne hne_ab p₁
    have hx₂_ne : x₂ ≠ bVert I.1 j := by
      rw [gadget_adj_aVert_iff] at h₂
      rcases h₂ with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
        exact fun h ↦ absurd (congrArg Fin.val h)
          (by dsimp [vVert, aVert, bVert, cVert, dVert]; omega)
    obtain ⟨x₃, h₃, p₃, rfl⟩ := walk_cons_of_ne hx₂_ne p₂
    cases p₃ with
    | nil => simp at hp_len
    | @cons _ _ _ h₄ p₄ =>
      cases p₄ with
      | nil =>
        have hx₃ := (gadget_adj_bVert_iff I j x₃).mp h₄.symm; subst hx₃
        exact ⟨x₂, h₂, h₃, rfl⟩
      | cons _ _ => simp at hp_len
  have hguard : ∀ b : Bool, bipColor I i.1 = b →
      guardVert I.1 b ∈ stressInterval (stressGadgetGraph I).2 (bVert I.1 i) (bVert I.1 j) := by
    intro b hb
    refine mem_stressInterval.mpr ⟨hreach, fun p hp ↦ ?_⟩
    obtain ⟨x₂, h₂, h₃, rfl⟩ := hmid p hp
    rw [gadget_adj_aVert_iff] at h₂
    rcases h₂ with rfl | rfl | ⟨hc, rfl⟩ | ⟨hd, rfl⟩
    · rw [gadget_adj_vVert_iff] at h₃
      rcases h₃ with h | ⟨_, _, h⟩ <;>
        exact absurd (congrArg Fin.val h) (by dsimp [vVert, aVert]; omega)
    · exact absurd (aVert_inj ((gadget_adj_bVert_iff I i _).mp h₃)) hij.symm
    · cases b
      · simp [guardVert]
      · rw [hb] at hc; exact Bool.noConfusion hc
    · cases b
      · rw [hb] at hd; exact Bool.noConfusion hd
      · simp [guardVert]
  refine ⟨?_, hguard false, hguard true⟩
  refine mem_stressInterval.mpr ⟨hreach, fun p _ ↦ ?_⟩
  obtain ⟨x₁, h₁, _, rfl⟩ := walk_cons_of_ne hne_b p
  have hx₁ := (gadget_adj_bVert_iff I i x₁).mp h₁; subst hx₁; simp
private lemma vVert_notMem_stressInterval_bVert (I : SimpleGraph.FinGraph)
    {i j w : Fin I.1} (hij : i ≠ j) :
    vVert I.1 w ∉ stressInterval (stressGadgetGraph I).2 (bVert I.1 i) (bVert I.1 j) := by
  obtain ⟨hdist_b, _⟩ := dist_bVert_bVert_eq I hij; intro hw
  obtain ⟨_, hall⟩ := mem_stressInterval.mp hw
  obtain ⟨q, hqlen, hqno⟩ := exists_aWalk_avoid_vVert I i j
  let p := Walk.cons (gadget_adj_aVert_bVert I i).symm
    (q.append (Walk.cons (gadget_adj_aVert_bVert I j) Walk.nil))
  have hdist_eq : (stressGadgetGraph I).2.dist (bVert I.1 i) (bVert I.1 j) = p.length := by
    simp only [p, Walk.length_cons, Walk.length_append, Walk.length_nil, hqlen, hdist_b]
    by_cases hcol : bipColor I i.1 = bipColor I j.1
    · simp [hcol, dist_aVert_same_color I hij hcol]
    · simp [hcol, dist_aVert_diff_color I hcol]
  have hmem := hall p hdist_eq.symm
  simp only [p, Walk.support_cons, Walk.support_append, Walk.support_nil, List.tail_cons,
    List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hmem
  rcases hmem with h1 | h2 | h3
  · exact absurd (congrArg Fin.val h1) (by dsimp [vVert, bVert]; omega)
  · exact hqno w h2
  · exact absurd (congrArg Fin.val h3) (by dsimp [vVert, bVert]; omega)
private lemma dist_bVert_vVert_ge4_of_not_adj (I : SimpleGraph.FinGraph) {i j : Fin I.1}
    (hij : i ≠ j) (hnot : ¬ I.2.Adj i j)
    (q : (stressGadgetGraph I).2.Walk (bVert I.1 i) (vVert I.1 j)) :
    4 ≤ q.length := by
  have hne1 : bVert I.1 i ≠ vVert I.1 j := fun h ↦
    absurd (congrArg Fin.val h) (by dsimp [bVert, vVert]; omega)
  obtain ⟨x₁, h₁, q₁, rfl⟩ := walk_cons_of_ne hne1 q
  have hx₁ := (gadget_adj_bVert_iff I i x₁).mp h₁; subst hx₁
  have hne2 : aVert I.1 i ≠ vVert I.1 j := fun h ↦
    absurd (congrArg Fin.val h) (by dsimp [aVert, vVert]; omega)
  obtain ⟨x₂, h₂, q₂, rfl⟩ := walk_cons_of_ne hne2 q₁
  have hx₂_ne : x₂ ≠ vVert I.1 j := by
    rw [gadget_adj_aVert_iff] at h₂
    rcases h₂ with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      first | exact fun h ↦ hij (vVert_inj h)
            | exact fun h ↦ absurd (congrArg Fin.val h)
                (by dsimp [vVert, bVert, cVert, dVert]; omega)
  obtain ⟨x₃, h₃, q₃, rfl⟩ := walk_cons_of_ne hx₂_ne q₂
  cases q₃ with
  | nil =>
    rw [gadget_adj_aVert_iff] at h₂
    rcases h₂ with rfl | rfl | ⟨_, hx₂⟩ | ⟨_, hx₂⟩
    · rw [gadget_adj_vVert_iff] at h₃
      rcases h₃ with h | ⟨_, hadj_ir, h⟩
      · exact absurd (congrArg Fin.val h) (by dsimp [vVert, aVert]; omega)
      · obtain rfl := vVert_inj h; exact (hnot hadj_ir).elim
    · rw [gadget_adj_bVert_iff] at h₃
      exact absurd (congrArg Fin.val h₃) (by dsimp [vVert, aVert]; omega)
    · rw [hx₂] at h₃; change (stressGadgetGraph I).2.Adj (guardVert I.1 false) (vVert I.1 j) at h₃
      rw [gadget_adj_guardVert_iff] at h₃
      rcases h₃ with h | ⟨_, _, h⟩ <;>
        exact absurd (congrArg Fin.val h) (by dsimp [guardVert, vVert, dVert, aVert]; omega)
    · rw [hx₂] at h₃; change (stressGadgetGraph I).2.Adj (guardVert I.1 true) (vVert I.1 j) at h₃
      rw [gadget_adj_guardVert_iff] at h₃
      rcases h₃ with h | ⟨_, _, h⟩ <;>
        exact absurd (congrArg Fin.val h) (by dsimp [guardVert, vVert, cVert, aVert]; omega)
  | cons _ _ => simp
private lemma vVert_mem_stressInterval_vVert_bVert_of_adj (I : SimpleGraph.FinGraph)
    {i j : Fin I.1} (hadj : I.2.Adj i j) :
    vVert I.1 j ∈ stressInterval (stressGadgetGraph I).2 (vVert I.1 i) (bVert I.1 j) := by
  have hreach : (stressGadgetGraph I).2.Reachable (vVert I.1 i) (bVert I.1 j) :=
    ((gadget_adj_vVert_vVert I i j).mpr hadj).reachable.trans
      ((gadget_adj_vVert_aVert I j).reachable.trans (gadget_adj_aVert_bVert I j).reachable)
  have hle3 : (stressGadgetGraph I).2.dist (vVert I.1 i) (bVert I.1 j) ≤ 3 :=
    (gadget_dist_le (Walk.cons ((gadget_adj_vVert_vVert I i j).mpr hadj)
      (Walk.cons (gadget_adj_vVert_aVert I j)
        (Walk.cons (gadget_adj_aVert_bVert I j) Walk.nil)))).trans (by simp)
  refine mem_stressInterval.mpr ⟨hreach, fun p hp ↦ ?_⟩
  have hne1 : vVert I.1 i ≠ bVert I.1 j := fun h ↦
    absurd (congrArg Fin.val h) (by dsimp [vVert, bVert]; omega)
  obtain ⟨x₂, q, h₂, rfl⟩ := walk_concat_of_ne hne1 p
  have hx₂ := (gadget_adj_bVert_iff I j x₂).mp h₂.symm; subst hx₂
  have hne2 : vVert I.1 i ≠ aVert I.1 j := fun h ↦
    absurd (congrArg Fin.val h) (by dsimp [vVert, aVert]; omega)
  obtain ⟨x₁, q₁, h₁, rfl⟩ := walk_concat_of_ne hne2 q
  have hp_len : ((q₁.concat h₁).concat h₂).length =
      (stressGadgetGraph I).2.dist (vVert I.1 i) (bVert I.1 j) := hp
  have hq_le : q₁.length + 1 + 1 ≤ 3 := by
    have h := (Nat.le_of_eq hp_len).trans hle3
    rw [Walk.length_concat, Walk.length_concat] at h; exact h
  have hguard_absurd : ∀ (b : Bool) (q₁ : (stressGadgetGraph I).2.Walk (vVert I.1 i)
      (guardVert I.1 b)), q₁.length + 2 ≤ 3 → False := by
    intro b q₁ hqlen
    have hne3 : vVert I.1 i ≠ guardVert I.1 b := fun h ↦ by
      cases b <;> exact absurd (congrArg Fin.val h)
        (by dsimp [guardVert, vVert, cVert, dVert]; omega)
    revert hqlen
    obtain ⟨x₀, q₀, h₀, rfl⟩ := walk_concat_of_ne hne3 q₁
    intro hqlen; rw [Walk.length_concat] at hqlen
    rcases (gadget_adj_guardVert_iff I b x₀).mp h₀.symm with rfl | ⟨_, _, rfl⟩
    · have hne4 : vVert I.1 i ≠ guardVert I.1 (!b) := fun h ↦ by
        cases b <;> exact absurd (congrArg Fin.val h)
          (by dsimp [guardVert, vVert, cVert, dVert]; omega)
      revert hqlen
      obtain ⟨_, _, _, rfl⟩ := walk_concat_of_ne hne4 q₀
      intro hqlen; rw [Walk.length_concat] at hqlen; omega
    · rename_i r _
      have hne4 : vVert I.1 i ≠ aVert I.1 r := fun h ↦
        absurd (congrArg Fin.val h) (by dsimp [vVert, aVert]; omega)
      revert hqlen
      obtain ⟨_, _, _, rfl⟩ := walk_concat_of_ne hne4 q₀
      intro hqlen; rw [Walk.length_concat] at hqlen; omega
  rcases (gadget_adj_aVert_iff I j x₁).mp h₁.symm with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · simp [Walk.support_concat]
  · revert hq_le
    obtain ⟨x₀, q₀, h₀, rfl⟩ := walk_concat_of_ne hne1 q₁
    have hx₀ := (gadget_adj_bVert_iff I j x₀).mp h₀.symm; subst hx₀
    obtain ⟨_, _, _, rfl⟩ := walk_concat_of_ne hne2 q₀
    intro hq_le; rw [Walk.length_concat, Walk.length_concat] at hq_le; omega
  · have hq2 : q₁.length + 2 ≤ 3 := by omega
    exact (hguard_absurd false q₁ hq2).elim
  · have hq2 : q₁.length + 2 ≤ 3 := by omega
    exact (hguard_absurd true q₁ hq2).elim
private lemma dist_eq_of_ge4_and_bipartite {I : SimpleGraph.FinGraph}
    (hbip : isBipartiteFinGraphDecider I = true) {x y : Fin (3 * I.1 + 2)} {i j : Fin I.1}
    (hx_col : (gadgetCol I x.1).1 % 2 = (if bipColor I i.1 then 1 else 0))
    (hy_col : (gadgetCol I y.1).1 % 2 = (if bipColor I j.1 then 1 else 0))
    {p : (stressGadgetGraph I).2.Walk x y}
    (hplen : p.length = if bipColor I i.1 = bipColor I j.1 then 4 else 5)
    (hge4 : 4 ≤ (stressGadgetGraph I).2.dist x y) :
    (stressGadgetGraph I).2.dist x y = p.length := by
  by_cases hcol : bipColor I i.1 = bipColor I j.1
  · simp only [hcol, ↓reduceIte] at hplen
    have hle := (gadget_dist_le p).trans (by omega : p.length ≤ 4); omega
  · simp only [hcol, ↓reduceIte] at hplen
    have hle := (gadget_dist_le p).trans (by omega : p.length ≤ 5)
    have hreach : (stressGadgetGraph I).2.Reachable x y := ⟨p⟩
    obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
    have hpar := walk_parity_of_coloring (gadgetColoring hbip) q
    change ((gadgetCol I y.1).1 + q.length) % 2 = (gadgetCol I x.1).1 % 2 at hpar
    have hne4 : (stressGadgetGraph I).2.dist x y ≠ 4 := by
      intro h4; rw [hq, h4] at hpar
      cases hb1 : bipColor I i.1 <;> cases hb2 : bipColor I j.1 <;> simp_all <;> omega
    omega
private lemma vVert_notMem_stressInterval_bVert_vVert_of_not_adj
    {I : SimpleGraph.FinGraph} (hbip : isBipartiteFinGraphDecider I = true)
    {i j w : Fin I.1} (hnot : ¬ I.2.Adj i j) (hwj : w ≠ j) :
    vVert I.1 w ∉ stressInterval (stressGadgetGraph I).2 (bVert I.1 i) (vVert I.1 j) := by
  intro hw
  obtain ⟨hreach, hall⟩ := mem_stressInterval.mp hw
  by_cases hij : i = j
  · subst hij
    let p := Walk.cons (gadget_adj_aVert_bVert I i).symm
      (Walk.cons (gadget_adj_vVert_aVert I i).symm Walk.nil)
    have hdist2 : (stressGadgetGraph I).2.dist (bVert I.1 i) (vVert I.1 i) = 2 := by
      have hle : (stressGadgetGraph I).2.dist (bVert I.1 i) (vVert I.1 i) ≤ 2 :=
        (gadget_dist_le p).trans (by simp [p])
      have hne0 : (stressGadgetGraph I).2.dist (bVert I.1 i) (vVert I.1 i) ≠ 0 := fun h ↦
        absurd (congrArg Fin.val ((hreach.dist_eq_zero_iff).mp h)) (by dsimp [bVert, vVert]; omega)
      have hne1 : (stressGadgetGraph I).2.dist (bVert I.1 i) (vVert I.1 i) ≠ 1 := fun h ↦ by
        rw [dist_eq_one_iff_adj, gadget_adj_bVert_iff] at h
        exact absurd (congrArg Fin.val h) (by dsimp [vVert, aVert]; omega)
      omega
    have hmem := hall p (by change p.length = _; rw [hdist2]; rfl)
    simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hmem
    rcases hmem with h1 | h2 | h3
    · exact absurd (congrArg Fin.val h1) (by dsimp [vVert, bVert]; omega)
    · exact absurd (congrArg Fin.val h2) (by dsimp [vVert, aVert]; omega)
    · exact hwj (vVert_inj h3)
  · obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
    have hge4 : 4 ≤ (stressGadgetGraph I).2.dist (bVert I.1 i) (vVert I.1 j) :=
      hq ▸ dist_bVert_vVert_ge4_of_not_adj I hij hnot q
    obtain ⟨qa, hqalen, hqano⟩ := exists_aWalk_avoid_vVert I i j
    let p := Walk.cons (gadget_adj_aVert_bVert I i).symm
      (qa.append (Walk.cons (gadget_adj_vVert_aVert I j).symm Walk.nil))
    have hplen : p.length = if bipColor I i.1 = bipColor I j.1 then 4 else 5 := by
      simp only [p, Walk.length_cons, Walk.length_append, Walk.length_nil, hqalen]; split <;> omega
    have hdist_eq := dist_eq_of_ge4_and_bipartite hbip
      (by dsimp [bVert]; rw [gadgetCol_add_2n i.2]; cases bipColor I i.1 <;> simp)
      (by dsimp [vVert]; rw [gadgetCol_lt j.2]; cases bipColor I j.1 <;> simp) hplen hge4
    have hmem := hall p hdist_eq.symm
    simp only [p, Walk.support_cons, Walk.support_append, Walk.support_nil, List.tail_cons,
      List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hmem
    rcases hmem with h1 | h2 | h3
    · exact absurd (congrArg Fin.val h1) (by dsimp [vVert, bVert]; omega)
    · exact hqano w h2
    · exact hwj (vVert_inj h3)
private lemma vVert_notMem_stressInterval_vVert_of_not_adj
    {I : SimpleGraph.FinGraph} (hbip : isBipartiteFinGraphDecider I = true)
    {i j w : Fin I.1} (hwi : w ≠ i) (hwj : w ≠ j)
    (hni : ¬ I.2.Adj i w) (hnj : ¬ I.2.Adj j w) :
    vVert I.1 w ∉ stressInterval (stressGadgetGraph I).2 (vVert I.1 i) (vVert I.1 j) := by
  intro hw
  obtain ⟨hreach, hall⟩ := mem_stressInterval.mp hw
  obtain ⟨p₀, hp₀⟩ := hreach.exists_walk_length_eq_dist
  obtain ⟨p₁, p₂, hp₀_eq⟩ := Walk.mem_support_iff_exists_append.mp (hall p₀ hp₀)
  have hge2 : ∀ {u r : Fin I.1}, r ≠ u → ¬ I.2.Adj u r →
      ∀ q : (stressGadgetGraph I).2.Walk (vVert I.1 u) (vVert I.1 r), 2 ≤ q.length := by
    intro u r hru hnur q
    obtain ⟨x, hadj, q', rfl⟩ := walk_cons_of_ne (fun h ↦ hru.symm (vVert_inj h)) q
    cases q' with
    | nil =>
      rw [gadget_adj_vVert_iff] at hadj
      rcases hadj with h | ⟨_, hadj_us, h⟩
      · exact absurd (congrArg Fin.val h) (by dsimp [vVert, aVert]; omega)
      · obtain rfl := vVert_inj h; exact (hnur hadj_us).elim
    | cons _ _ => simp
  have hlen1 := hge2 hwi hni p₁
  have hlen2 : 2 ≤ p₂.length := by simpa using hge2 hwj hnj p₂.reverse
  have hdist_ge4 : 4 ≤ (stressGadgetGraph I).2.dist (vVert I.1 i) (vVert I.1 j) := by
    rw [← hp₀, hp₀_eq, Walk.length_append]; omega
  obtain ⟨qa, hqalen, hqano⟩ := exists_aWalk_avoid_vVert I i j
  let pg := Walk.cons (gadget_adj_vVert_aVert I i)
    (qa.append (Walk.cons (gadget_adj_vVert_aVert I j).symm Walk.nil))
  have hpglen : pg.length = if bipColor I i.1 = bipColor I j.1 then 4 else 5 := by
    simp only [pg, Walk.length_cons, Walk.length_append, Walk.length_nil, hqalen]; split <;> omega
  have hdist_eq := dist_eq_of_ge4_and_bipartite hbip
    (by dsimp [vVert]; rw [gadgetCol_lt i.2]; cases bipColor I i.1 <;> simp)
    (by dsimp [vVert]; rw [gadgetCol_lt j.2]; cases bipColor I j.1 <;> simp) hpglen hdist_ge4
  have hmem := hall pg hdist_eq.symm
  simp only [pg, Walk.support_cons, Walk.support_append, Walk.support_nil, List.tail_cons,
    List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hmem
  rcases hmem with h1 | h2 | h3
  · exact hwi (vVert_inj h1)
  · exact hqano w h2
  · exact hwj (vVert_inj h3)
private lemma vVert_notMem_stressInterval_guardVert {I : SimpleGraph.FinGraph}
    (hbip : isBipartiteFinGraphDecider I = true)
    (b : Bool) (x : Fin (3 * I.1 + 2)) (w : Fin I.1) (hne : vVert I.1 w ≠ x) :
    vVert I.1 w ∉ stressInterval (stressGadgetGraph I).2 (guardVert I.1 b) x := by
  intro hw
  obtain ⟨hreach, hall⟩ := mem_stressInterval.mp hw
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  obtain ⟨p₁, p₂, hp_eq⟩ := Walk.mem_support_iff_exists_append.mp (hall p hp)
  have hne_gw : guardVert I.1 b ≠ vVert I.1 w := fun h ↦ by
    cases b <;> exact absurd (congrArg Fin.val h)
      (by dsimp [guardVert, cVert, dVert, vVert]; omega)
  have hp₁_ge2 : 2 ≤ p₁.length := by
    obtain ⟨z, hadj, q, rfl⟩ := walk_cons_of_ne hne_gw p₁
    cases q with
    | nil =>
      rw [gadget_adj_guardVert_iff] at hadj
      rcases hadj with h | ⟨_, _, h⟩ <;> cases b <;>
        exact absurd (congrArg Fin.val h)
          (by dsimp [guardVert, cVert, dVert, aVert, vVert]; omega)
    | cons _ _ => simp
  obtain ⟨y, hadj, p₂', rfl⟩ := walk_cons_of_ne hne p₂
  have h1 : (p₁.append (Walk.cons hadj p₂')).IsGeodesic := hp_eq ▸ hp
  have hy_geo : (p₁.append (Walk.cons hadj Walk.nil)).IsGeodesic :=
    Walk.IsGeodesic.of_append_left (p := p₁.append (Walk.cons hadj Walk.nil)) (q := p₂')
      (by rw [← Walk.append_assoc]; exact h1)
  have hy_len : (p₁.append (Walk.cons hadj Walk.nil)).length =
      (stressGadgetGraph I).2.dist (guardVert I.1 b) y := hy_geo
  simp only [Walk.length_append, Walk.length_cons, Walk.length_nil] at hy_len
  have hvw_not_p₂' : vVert I.1 w ∉ p₂'.support := by
    have hnodup := (Walk.IsGeodesic.isPath h1).support_nodup
    rw [Walk.support_append, Walk.support_cons, List.tail_cons, List.nodup_append] at hnodup
    exact fun hmem ↦ hnodup.2.2 (vVert I.1 w) (Walk.end_mem_support p₁) (vVert I.1 w) hmem rfl
  rw [gadget_adj_vVert_iff] at hadj
  rcases hadj with rfl | ⟨r, hadj_wr, rfl⟩
  · have hle2 : (stressGadgetGraph I).2.dist (guardVert I.1 b) (aVert I.1 w) ≤ 2 := by
      by_cases hcb : bipColor I w.1 = b
      · exact (gadget_dist_le (Walk.cons (gadget_adj_aVert_guardVert hcb).symm Walk.nil)).trans
          (by simp)
      · have hcb' : bipColor I w.1 = !b := by cases b <;> cases h : bipColor I w.1 <;> simp_all
        exact (gadget_dist_le (Walk.cons (gadget_adj_guardVert_opp I b)
          (Walk.cons (gadget_adj_aVert_guardVert hcb').symm Walk.nil))).trans (by simp)
    change p₁.length + 1 = (stressGadgetGraph I).2.dist (guardVert I.1 b) (aVert I.1 w) at hy_len
    omega
  · have hcol_ne := bipColor_adj_ne hbip hadj_wr
    by_cases hcb : bipColor I w.1 = b
    · have hcr : bipColor I r.1 = !b := by
        cases b <;> cases h1 : bipColor I w.1 <;> cases h2 : bipColor I r.1 <;> simp_all
      let palt := Walk.cons (gadget_adj_guardVert_opp I b)
        (Walk.cons (gadget_adj_aVert_guardVert hcr).symm
          (Walk.cons (gadget_adj_vVert_aVert I r).symm Walk.nil))
      have hpalt_geo : (palt.append p₂').IsGeodesic := by
        have hle := gadget_dist_le (palt.append p₂')
        have hlen_p : p.length = p₁.length + 1 + p₂'.length := by
          rw [hp_eq, Walk.length_append, Walk.length_cons]; omega
        have hlen_alt : (palt.append p₂').length = 3 + p₂'.length := by
          simp only [palt, Walk.length_append, Walk.length_cons, Walk.length_nil]
        change (palt.append p₂').length = (stressGadgetGraph I).2.dist (guardVert I.1 b) x; omega
      have hmem := hall (palt.append p₂') hpalt_geo
      rw [Walk.support_append] at hmem
      have hmem1 : vVert I.1 w ∈ palt.support :=
        (List.mem_append.mp hmem).resolve_right fun h ↦ hvw_not_p₂' (List.mem_of_mem_tail h)
      simp only [palt, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hmem1
      rcases hmem1 with h1 | h2 | h3 | h4
      · cases b <;> exact absurd (congrArg Fin.val h1)
          (by dsimp [guardVert, cVert, dVert, vVert]; omega)
      · cases b <;> exact absurd (congrArg Fin.val h2)
          (by dsimp [guardVert, cVert, dVert, vVert]; omega)
      · exact absurd (congrArg Fin.val h3) (by dsimp [vVert, aVert]; omega)
      · exact I.2.ne_of_adj hadj_wr (vVert_inj h4)
    · have hcr : bipColor I r.1 = b := by
        cases b <;> cases h1 : bipColor I w.1 <;> cases h2 : bipColor I r.1 <;> simp_all
      have hle2 : (stressGadgetGraph I).2.dist (guardVert I.1 b) (vVert I.1 r) ≤ 2 :=
        (gadget_dist_le (Walk.cons (gadget_adj_aVert_guardVert hcr).symm
          (Walk.cons (gadget_adj_vVert_aVert I r).symm Walk.nil))).trans (by simp)
      have hp₁_ge3 : 3 ≤ p₁.length := by
        obtain ⟨z₁, h₁, q₁, rfl⟩ := walk_cons_of_ne hne_gw p₁
        have hz₁_ne : z₁ ≠ vVert I.1 w := by
          rw [gadget_adj_guardVert_iff] at h₁
          rcases h₁ with rfl | ⟨_, _, rfl⟩ <;> cases b <;>
            exact fun h ↦ absurd (congrArg Fin.val h)
              (by dsimp [guardVert, cVert, dVert, aVert, vVert]; omega)
        obtain ⟨z₂, h₂, q₂, rfl⟩ := walk_cons_of_ne hz₁_ne q₁
        cases q₂ with
        | nil =>
          rw [gadget_adj_guardVert_iff] at h₁
          rcases h₁ with rfl | ⟨_, hcu, rfl⟩
          · rw [gadget_adj_guardVert_iff] at h₂
            rcases h₂ with h | ⟨_, _, h⟩ <;> cases b <;>
              exact absurd (congrArg Fin.val h)
                (by dsimp [guardVert, cVert, dVert, aVert, vVert]; omega)
          · rw [gadget_adj_aVert_iff] at h₂
            rcases h₂ with h | h | ⟨_, h⟩ | ⟨_, h⟩
            · obtain rfl := vVert_inj h; exact absurd hcu hcb
            all_goals exact absurd (congrArg Fin.val h)
                        (by dsimp [vVert, bVert, cVert, dVert]; omega)
        | cons _ _ => simp
      change p₁.length + 1 = (stressGadgetGraph I).2.dist (guardVert I.1 b) (vVert I.1 r) at hy_len
      omega
private lemma exists_other_same_color {I : SimpleGraph.FinGraph}
    (hA : 2 ≤ countClassA I) (hB : 2 ≤ countClassB I) (i : Fin I.1) :
    ∃ j : Fin I.1, i ≠ j ∧ bipColor I i.1 = bipColor I j.1 := by
  classical
  let S := (Finset.univ : Finset (Fin I.1)).filter fun u ↦ bipColor I u.1 = bipColor I i.1
  have hcard : 2 ≤ S.card := by
    cases hc : bipColor I i.1
    · rw [countClassA, count_range_bool] at hA; convert hA using 2; ext u; simp [S, hc]
    · rw [countClassB, count_range_bool] at hB; convert hB using 2; ext u; simp [S, hc]
  obtain ⟨j, hjS, hji⟩ := Finset.exists_mem_ne hcard i
  exact ⟨j, hji.symm, (Finset.mem_filter.mp hjS).2.symm⟩
private lemma exists_in_class {I : SimpleGraph.FinGraph} {b : Bool}
    (hb : 2 ≤ ((List.range I.1).filter fun u ↦ bipColor I u == b).length) :
    ∃ i : Fin I.1, bipColor I i.1 = b := by
  have hpos : 0 < ((List.range I.1).filter fun u ↦ bipColor I u == b).length := by omega
  obtain ⟨u, hu⟩ := List.length_pos_iff_exists_mem.mp hpos
  rw [List.mem_filter, List.mem_range, beq_iff_eq] at hu
  exact ⟨⟨u, hu.1⟩, hu.2⟩
private lemma vVert_eq_of_mem_stressInterval_bVert_vVert_of_adj (I : SimpleGraph.FinGraph)
    {i j w : Fin I.1} (hadj : I.2.Adj i j) (hwj : w ≠ j)
    (hmem : vVert I.1 w ∈ stressInterval (stressGadgetGraph I).2 (bVert I.1 i) (vVert I.1 j)) :
    w = i := by
  obtain ⟨hreach, hall⟩ := mem_stressInterval.mp hmem
  let p := Walk.cons (gadget_adj_aVert_bVert I i).symm
    (Walk.cons (gadget_adj_vVert_aVert I i).symm
      (Walk.cons ((gadget_adj_vVert_vVert I i j).mpr hadj) Walk.nil))
  have hle3 : (stressGadgetGraph I).2.dist (bVert I.1 i) (vVert I.1 j) ≤ 3 :=
    (gadget_dist_le p).trans (by simp [p])
  obtain ⟨q, hq⟩ := hreach.exists_walk_length_eq_dist
  have hne1 : bVert I.1 i ≠ vVert I.1 j := fun h ↦
    absurd (congrArg Fin.val h) (by dsimp [bVert, vVert]; omega)
  obtain ⟨x₁, h₁, q₁, rfl⟩ := walk_cons_of_ne hne1 q
  have hx₁ := (gadget_adj_bVert_iff I i x₁).mp h₁; subst hx₁
  have hne2 : aVert I.1 i ≠ vVert I.1 j := fun h ↦
    absurd (congrArg Fin.val h) (by dsimp [aVert, vVert]; omega)
  obtain ⟨x₂, h₂, q₂, rfl⟩ := walk_cons_of_ne hne2 q₁
  cases q₂ with
  | nil =>
    rw [gadget_adj_aVert_iff] at h₂
    rcases h₂ with h | h | ⟨_, h⟩ | ⟨_, h⟩
    · obtain rfl := vVert_inj h; exact (I.2.loopless.irrefl j hadj).elim
    all_goals have hv := congrArg Fin.val h
              dsimp [aVert, vVert, bVert, cVert, dVert] at hv; have := j.2; omega
  | cons h₃ q₃ =>
    have hlen_le3 : (Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃ q₃))).length ≤ 3 :=
      (Nat.le_of_eq hq).trans hle3
    have hge3 : 3 ≤ (Walk.cons h₁ (Walk.cons h₂ (Walk.cons h₃ q₃))).length := by
      simp only [Walk.length_cons]; omega
    have hdist3 : (stressGadgetGraph I).2.dist (bVert I.1 i) (vVert I.1 j) = 3 := by
      rw [← hq]; omega
    have hsup := hall p (by change p.length = _; rw [hdist3]; rfl)
    simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hsup
    rcases hsup with h1 | h2 | h3 | h4
    · exact absurd (congrArg Fin.val h1) (by dsimp [vVert, bVert]; omega)
    · exact absurd (congrArg Fin.val h2) (by dsimp [vVert, aVert]; omega)
    · exact vVert_inj h3
    · exact (hwj (vVert_inj h4)).elim
private lemma guardVert_notMem_minStressSet {I : SimpleGraph.FinGraph}
    (hbip : isBipartiteFinGraphDecider I = true)
    {X : Finset (Fin (stressGadgetGraph I).1)}
    (hmin : ∀ Y : Finset (Fin (stressGadgetGraph I).1),
      IsStressSet (stressGadgetGraph I).2 (Y : Set (Fin (stressGadgetGraph I).1)) →
        X.card ≤ Y.card)
    (hX : IsStressSet (stressGadgetGraph I).2 (X : Set (Fin (stressGadgetGraph I).1)))
    (hbX : ∀ i : Fin I.1, (bVert I.1 i : Fin (stressGadgetGraph I).1) ∈ X)
    (b : Bool)
    (h_b_covers : ∀ (Y : Finset (Fin (stressGadgetGraph I).1)),
      (∀ i : Fin I.1, (bVert I.1 i : Fin (stressGadgetGraph I).1) ∈ Y) →
      (∀ i : Fin I.1, (aVert I.1 i : Fin (stressGadgetGraph I).1) ∈
        stressClosure (stressGadgetGraph I).2 (Y : Set (Fin (stressGadgetGraph I).1))) ∧
      (cVert I.1 : Fin (stressGadgetGraph I).1) ∈
        stressClosure (stressGadgetGraph I).2 (Y : Set (Fin (stressGadgetGraph I).1)) ∧
      (dVert I.1 : Fin (stressGadgetGraph I).1) ∈
        stressClosure (stressGadgetGraph I).2 (Y : Set (Fin (stressGadgetGraph I).1))) :
    (guardVert I.1 b : Fin (stressGadgetGraph I).1) ∉ X := by
  intro hgX
  let X' : Finset (Fin (stressGadgetGraph I).1) := X.erase (guardVert I.1 b)
  have hg_ne_b : ∀ r : Fin I.1, (bVert I.1 r : Fin (stressGadgetGraph I).1) ≠ guardVert I.1 b :=
    fun r h ↦ by
      have hv := congrArg Fin.val h
      cases b <;> simp [guardVert, bVert, cVert, dVert] at hv <;> omega
  have hg_ne_v : ∀ r : Fin I.1, (vVert I.1 r : Fin (stressGadgetGraph I).1) ≠ guardVert I.1 b :=
    fun r h ↦ by
      have hv := congrArg Fin.val h
      cases b <;> simp [guardVert, vVert, cVert, dVert] at hv <;> omega
  have hbX' : ∀ r : Fin I.1, (bVert I.1 r : Fin (stressGadgetGraph I).1) ∈ X' := fun r ↦
    Finset.mem_erase.mpr ⟨hg_ne_b r, hbX r⟩
  obtain ⟨ha_cov, hc_cov, hd_cov⟩ := h_b_covers X' hbX'
  have hX'stress :
      IsStressSet (stressGadgetGraph I).2 (X' : Set (Fin (stressGadgetGraph I).1)) := by
    refine isStressSet_iff.mpr fun z ↦ ?_
    rcases gadget_fin_cases I.1 z with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | rfl | rfl
    · by_cases hrX : (vVert I.1 r : Fin (stressGadgetGraph I).1) ∈ X
      · have hrX' : (vVert I.1 r : Fin (stressGadgetGraph I).1) ∈ X' :=
          Finset.mem_erase.mpr ⟨hg_ne_v r, hrX⟩
        exact ⟨vVert I.1 r, hrX', vVert I.1 r, hrX', left_mem_stressInterval (Reachable.refl _)⟩
      · obtain ⟨x, hxX, y, hyX, hzxy⟩ := isStressSet_iff.mp hX (vVert I.1 r)
        have hne_g : ∀ u w, w ∈ X →
            vVert I.1 r ∈ stressInterval (stressGadgetGraph I).2 u w →
            u ≠ guardVert I.1 b := by
          rintro u w hwX hmem rfl
          exact vVert_notMem_stressInterval_guardVert hbip b w r (fun h ↦ hrX (h ▸ hwX)) hmem
        have hx_ne : x ≠ guardVert I.1 b := hne_g x y hyX hzxy
        have hy_ne : y ≠ guardVert I.1 b := hne_g y x hxX (stressInterval_comm _ x y ▸ hzxy)
        exact ⟨x, Finset.mem_erase.mpr ⟨hx_ne, hxX⟩, y, Finset.mem_erase.mpr ⟨hy_ne, hyX⟩, hzxy⟩
    · exact mem_stressClosure.mp (ha_cov r)
    · exact ⟨bVert I.1 r, hbX' r, bVert I.1 r, hbX' r, left_mem_stressInterval (Reachable.refl _)⟩
    · exact mem_stressClosure.mp hc_cov
    · exact mem_stressClosure.mp hd_cov
  have hlt := Finset.card_erase_lt_of_mem hgX
  have hle := hmin X' hX'stress; dsimp [X'] at hle; omega
private lemma notMem_bipartiteStress_top_zero :
    ((⟨2, ⊤⟩, 0) : SimpleGraph.FinGraph × ℕ) ∉ bipartiteStressSetLanguage := by
  rw [mem_bipartiteStressSetLanguage_iff, mem_stressSetLanguage_iff]
  rintro ⟨_, U, hU, hUcard⟩
  have hU0 : U = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hUcard); subst hU0
  obtain ⟨u, hu, _, _, _⟩ := isStressSet_iff.mp hU ⟨0, by decide⟩
  exact (Finset.notMem_empty u hu).elim

/-- Exact soundness and completeness of the polynomial-time reduction
`bipartiteDomToBipartiteStress` from Bipartite Dominating Set to Bipartite Stress Set. -/
theorem bipartiteDomToBipartiteStress_mem_iff (p : SimpleGraph.FinGraph × ℕ) :
    bipartiteDomToBipartiteStress p ∈ bipartiteStressSetLanguage ↔
      p ∈ bipartiteDominatingSetLanguage := by
  classical
  rcases p with ⟨I, k⟩
  dsimp only [bipartiteDomToBipartiteStress]
  by_cases hbip : isBipartiteFinGraphDecider I = true
  · have hI_bip : I.2.IsBipartite := (isBipartiteFinGraphDecider_eq_true_iff I).mp hbip
    by_cases hAB : 2 ≤ countClassA I ∧ 2 ≤ countClassB I
    · simp only [hbip, hAB.1, hAB.2, decide_true, Bool.and_self, ↓reduceIte,
        mem_bipartiteStressSetLanguage_iff, isBipartite_stressGadgetGraph hbip, true_and,
        mem_bipartiteDominatingSetLanguage_iff, hI_bip, mem_stressSetLanguage_iff,
        mem_dominatingSetLanguage_iff]
      let Bset : Finset (Fin (stressGadgetGraph I).1) := Finset.univ.image (bVert I.1)
      have hBcard : Bset.card = I.1 := by
        dsimp only [Bset]
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ bVert_inj h), Finset.card_univ,
          Fintype.card_fin]
      have h_b_covers_acd : ∀ (X : Finset (Fin (stressGadgetGraph I).1)),
          (∀ i : Fin I.1, (bVert I.1 i : Fin (stressGadgetGraph I).1) ∈ X) →
          (∀ i : Fin I.1, (aVert I.1 i : Fin (stressGadgetGraph I).1) ∈
            stressClosure (stressGadgetGraph I).2 (X : Set (Fin (stressGadgetGraph I).1))) ∧
          (cVert I.1 : Fin (stressGadgetGraph I).1) ∈
            stressClosure (stressGadgetGraph I).2 (X : Set (Fin (stressGadgetGraph I).1)) ∧
          (dVert I.1 : Fin (stressGadgetGraph I).1) ∈
            stressClosure (stressGadgetGraph I).2 (X : Set (Fin (stressGadgetGraph I).1)) := by
        intro X hbX
        refine ⟨fun i ↦ ?_, ?_, ?_⟩
        · obtain ⟨j, hij, hcol⟩ := exists_other_same_color hAB.1 hAB.2 i
          exact mem_stressClosure.mpr
            ⟨bVert I.1 i, hbX i, bVert I.1 j, hbX j, (bVert_same_color_props I hij hcol).1⟩
        · obtain ⟨i, hci⟩ := exists_in_class (b := false)
            (by rw [show ((List.range I.1).filter fun u ↦ bipColor I u == false) =
              (List.range I.1).filter fun u ↦ !(bipColor I u) from
              List.filter_congr fun u _ ↦ by cases bipColor I u <;> rfl]; exact hAB.1)
          obtain ⟨j, hij, hcol⟩ := exists_other_same_color hAB.1 hAB.2 i
          exact mem_stressClosure.mpr
            ⟨bVert I.1 i, hbX i, bVert I.1 j, hbX j, (bVert_same_color_props I hij hcol).2.1 hci⟩
        · obtain ⟨i, hdi⟩ := exists_in_class (b := true)
            (by rw [show ((List.range I.1).filter fun u ↦ bipColor I u == true) =
              (List.range I.1).filter fun u ↦ bipColor I u from
              List.filter_congr fun u _ ↦ by cases bipColor I u <;> rfl]; exact hAB.2)
          obtain ⟨j, hij, hcol⟩ := exists_other_same_color hAB.1 hAB.2 i
          exact mem_stressClosure.mpr
            ⟨bVert I.1 i, hbX i, bVert I.1 j, hbX j,
              (bVert_same_color_props I hij hcol).2.2 hdi⟩
      constructor
      · rintro ⟨U₀, hU₀, hU₀card⟩
        obtain ⟨X, hX, hXcard_eq⟩ := exists_isStressSet_card_eq_stressNumber (stressGadgetGraph I).2
        have hmin : ∀ Y : Finset (Fin (stressGadgetGraph I).1),
            IsStressSet (stressGadgetGraph I).2 (Y : Set (Fin (stressGadgetGraph I).1)) →
              X.card ≤ Y.card := fun Y hY ↦ hXcard_eq ▸ stressNumber_le_card_of_isStressSet hY
        have hXcard : X.card ≤ k + I.1 := hXcard_eq ▸ (hmin U₀ hU₀).trans hU₀card
        have hbX : ∀ i : Fin I.1, (bVert I.1 i : Fin (stressGadgetGraph I).1) ∈ X :=
          fun i ↦ bVert_mem_of_isStressSet hX i
        have ha_not : ∀ i : Fin I.1, (aVert I.1 i : Fin (stressGadgetGraph I).1) ∉ X := by
          intro i hai
          let X' : Finset (Fin (stressGadgetGraph I).1) := X.erase (aVert I.1 i)
          have hbX' : ∀ r : Fin I.1, (bVert I.1 r : Fin (stressGadgetGraph I).1) ∈ X' := fun r ↦
            Finset.mem_erase.mpr ⟨fun h ↦ absurd (congrArg Fin.val h)
              (by dsimp [bVert, aVert]; omega), hbX r⟩
          obtain ⟨ha_cov, _, _⟩ := h_b_covers_acd X' hbX'
          have hX'stress :
              IsStressSet (stressGadgetGraph I).2 (X' : Set (Fin (stressGadgetGraph I).1)) := by
            refine isStressSet_iff.mpr fun z ↦ ?_
            by_cases hza : z = aVert I.1 i
            · subst hza; exact mem_stressClosure.mp (ha_cov i)
            · obtain ⟨x, hxX, y, hyX, hzxy⟩ := isStressSet_iff.mp hX z
              have hrepl : ∀ u ∈ X, ∃ u' ∈ X',
                  ∀ w, z ∈ stressInterval (stressGadgetGraph I).2 u w →
                    z ∈ stressInterval (stressGadgetGraph I).2 u' w := by
                intro u huX
                by_cases hua : u = aVert I.1 i
                · subst hua
                  refine ⟨bVert I.1 i, hbX' i, fun w hzuw ↦ ?_⟩
                  by_cases hwb : w = bVert I.1 i
                  · subst hwb
                    have hab : (stressGadgetGraph I).2.Adj (aVert I.1 i) (bVert I.1 i) :=
                      gadget_adj_aVert_bVert I i
                    have hsup := (mem_stressInterval.mp hzuw).2 (Walk.cons hab Walk.nil)
                      (dist_eq_one_iff_adj.mpr hab).symm
                    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                      List.not_mem_nil, or_false] at hsup
                    have hzb : z = bVert I.1 i := hsup.resolve_left hza
                    subst hzb; exact left_mem_stressInterval (Reachable.refl _)
                  · exact stressInterval_aVert_subset_bVert I i hwb hzuw
                · exact ⟨u, Finset.mem_erase.mpr ⟨hua, huX⟩, fun _ h ↦ h⟩
              obtain ⟨x', hx', hx_imp⟩ := hrepl x hxX
              obtain ⟨y', hy', hy_imp⟩ := hrepl y hyX
              have h1 := hx_imp y hzxy; rw [stressInterval_comm] at h1
              have h2 := hy_imp x' h1; rw [stressInterval_comm] at h2
              exact ⟨x', hx', y', hy', h2⟩
          have hcard_er : X'.card + 1 = X.card := Finset.card_erase_add_one hai
          have hle := hmin X' hX'stress; omega
        have hc_not : (cVert I.1 : Fin (stressGadgetGraph I).1) ∉ X :=
          guardVert_notMem_minStressSet hbip hmin hX hbX false h_b_covers_acd
        have hd_not : (dVert I.1 : Fin (stressGadgetGraph I).1) ∉ X :=
          guardVert_notMem_minStressSet hbip hmin hX hbX true h_b_covers_acd
        let D : Finset (Fin I.1) :=
          Finset.univ.filter fun i : Fin I.1 ↦ (vVert I.1 i : Fin (stressGadgetGraph I).1) ∈ X
        let Dset : Finset (Fin (stressGadgetGraph I).1) := D.image (vVert I.1)
        have hX_eq : X = Bset ∪ Dset := by
          ext z; dsimp only [Bset, Dset, D]
          rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
          refine ⟨fun hzX ↦ ?_, ?_⟩
          · rcases gadget_fin_cases I.1 z with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | rfl | rfl
            · exact Or.inr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hzX⟩, rfl⟩
            · exact absurd hzX (ha_not r)
            · exact Or.inl ⟨r, Finset.mem_univ r, rfl⟩
            · exact absurd hzX hc_not
            · exact absurd hzX hd_not
          · rintro (⟨i, _, rfl⟩ | ⟨i, hi, rfl⟩)
            · exact hbX i
            · exact (Finset.mem_filter.mp hi).2
        have hdisjBD : Disjoint Bset Dset := Finset.disjoint_left.mpr fun z hzB hzD ↦ by
          dsimp only [Bset, Dset] at hzB hzD
          rcases Finset.mem_image.mp hzB with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hzD with ⟨_, _, h⟩
          exact absurd (congrArg Fin.val h) (by dsimp [vVert, bVert]; omega)
        have hDcard : D.card ≤ k := by
          have hDscard : Dset.card = D.card :=
            Finset.card_image_of_injective _ (fun _ _ h ↦ vVert_inj h)
          rw [hX_eq, Finset.card_union_of_disjoint hdisjBD, hBcard, hDscard] at hXcard; omega
        refine ⟨D, fun w hwD ↦ ?_, hDcard⟩
        obtain ⟨x, hxX, y, hyX, hvw_xy⟩ := isStressSet_iff.mp hX (vVert I.1 w)
        rw [hX_eq] at hxX hyX; dsimp only [Bset, Dset] at hxX hyX
        rw [Finset.mem_coe, Finset.mem_union] at hxX hyX
        have hcross : ∀ {i j : Fin I.1}, j ∈ D →
            vVert I.1 w ∈ stressInterval (stressGadgetGraph I).2 (bVert I.1 i) (vVert I.1 j) →
            ∃ u ∈ D, I.2.Adj w u := by
          intro i j hjD hmem
          have hwj : w ≠ j := fun h ↦ hwD (h ▸ hjD)
          by_cases hadj : I.2.Adj i j
          · exact ⟨j, hjD,
              (vVert_eq_of_mem_stressInterval_bVert_vVert_of_adj I hadj hwj hmem) ▸ hadj⟩
          · exact (vVert_notMem_stressInterval_bVert_vVert_of_not_adj hbip hadj hwj hmem).elim
        rcases hxX with hxB | hxD <;> rcases hyX with hyB | hyD
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxB
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hyB
          by_cases hij : i = j
          · subst hij
            have hveq : vVert I.1 w = bVert I.1 i := by simpa [stressInterval_self] using hvw_xy
            exact absurd (congrArg Fin.val hveq) (by dsimp [vVert, bVert]; omega)
          · exact (vVert_notMem_stressInterval_bVert I hij hvw_xy).elim
        · obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hxB
          obtain ⟨_, hjD, rfl⟩ := Finset.mem_image.mp hyD
          exact hcross hjD hvw_xy
        · obtain ⟨_, hiD, rfl⟩ := Finset.mem_image.mp hxD
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hyB
          exact hcross hiD (by simpa [stressInterval_comm] using hvw_xy)
        · obtain ⟨i, hiD, rfl⟩ := Finset.mem_image.mp hxD
          obtain ⟨j, hjD, rfl⟩ := Finset.mem_image.mp hyD
          have hwi : w ≠ i := fun h ↦ hwD (h ▸ hiD)
          have hwj : w ≠ j := fun h ↦ hwD (h ▸ hjD)
          by_cases hadj_iw : I.2.Adj w i
          · exact ⟨i, hiD, hadj_iw⟩
          · by_cases hadj_jw : I.2.Adj w j
            · exact ⟨j, hjD, hadj_jw⟩
            · exact (vVert_notMem_stressInterval_vVert_of_not_adj hbip hwi hwj
                (fun h ↦ hadj_iw h.symm) (fun h ↦ hadj_jw h.symm) hvw_xy).elim
      · rintro ⟨D, hDdom, hDcard⟩
        let X : Finset (Fin (stressGadgetGraph I).1) := Bset ∪ D.image (vVert I.1)
        have hXcard : X.card ≤ k + I.1 := by
          calc X.card ≤ Bset.card + (D.image (vVert I.1)).card := Finset.card_union_le _ _
            _ ≤ I.1 + D.card := Nat.add_le_add (le_of_eq hBcard) Finset.card_image_le
            _ ≤ k + I.1 := by omega
        have hbX : ∀ i : Fin I.1, (bVert I.1 i : Fin (stressGadgetGraph I).1) ∈ X := fun i ↦
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        obtain ⟨ha_cov, hc_cov, hd_cov⟩ := h_b_covers_acd X hbX
        refine ⟨X, isStressSet_iff.mpr fun z ↦ ?_, hXcard⟩
        rcases gadget_fin_cases I.1 z with ⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | rfl | rfl
        · by_cases hrD : r ∈ D
          · have hvrX : (vVert I.1 r : Fin (stressGadgetGraph I).1) ∈ X :=
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ hrD)
            exact ⟨vVert I.1 r, hvrX, vVert I.1 r, hvrX, left_mem_stressInterval (Reachable.refl _)⟩
          · obtain ⟨i, hiD, hadj_ri⟩ := hDdom r hrD
            have hviX : (vVert I.1 i : Fin (stressGadgetGraph I).1) ∈ X :=
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ hiD)
            exact ⟨vVert I.1 i, hviX, bVert I.1 r, hbX r,
              vVert_mem_stressInterval_vVert_bVert_of_adj I hadj_ri.symm⟩
        · exact mem_stressClosure.mp (ha_cov r)
        · exact ⟨bVert I.1 r, hbX r, bVert I.1 r, hbX r, left_mem_stressInterval (Reachable.refl _)⟩
        · exact mem_stressClosure.mp hc_cov
        · exact mem_stressClosure.mp hd_cov
    · have hsmall : countClassA I < 2 ∨ countClassB I < 2 := by omega
      have hcondF : (decide (2 ≤ countClassA I) && decide (2 ≤ countClassB I)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hbip, Bool.true_and, hcondF, Bool.false_eq_true, ↓reduceIte,
        mem_bipartiteDominatingSetLanguage_iff, hI_bip, true_and]
      by_cases hsm : smallClassDomDecider I k = true
      · simp only [hsm, ↓reduceIte, mem_bipartiteStressSetLanguage_iff, mem_stressSetLanguage_iff]
        rw [smallClassDomDecider_eq_true_iff hbip hsmall k] at hsm
        refine iff_of_true ⟨⟨SimpleGraph.selfColoring ⊤⟩, Finset.univ, ?_, by simp⟩ hsm
        rw [Finset.coe_univ]; exact isStressSet_univ _
      · have hsmF : smallClassDomDecider I k = false := Bool.eq_false_iff.mpr hsm
        simp only [hsmF, Bool.false_eq_true, ↓reduceIte]
        rw [smallClassDomDecider_eq_true_iff hbip hsmall k] at hsm
        exact iff_of_false notMem_bipartiteStress_top_zero hsm
  · have hbipF : isBipartiteFinGraphDecider I = false := Bool.eq_false_iff.mpr hbip
    have hnot_bip : ¬ I.2.IsBipartite := fun h ↦
      hbip ((isBipartiteFinGraphDecider_eq_true_iff I).mpr h)
    simp only [hbipF, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      mem_bipartiteDominatingSetLanguage_iff, hnot_bip, false_and]
    exact iff_of_false notMem_bipartiteStress_top_zero not_false

end StressGadget

end Papers.arxiv_2502_09153
