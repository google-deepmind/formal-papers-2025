module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Dougherty-Bliss, Natalya Ter-Saakov,
   Doron Zeilberger, "Cutting 4 by $n$ grids into two congruent pieces", arXiv:2510.16153 (v2),
   https://arxiv.org/abs/2510.16153. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16153.WalkReconstruction

import Mathlib.Tactic.FinCases

/-!
# Bijection Between Stipulated $4 \times n$ Graham Matrices and $9$-State Automaton Walks

Proves planar lattice path-separation lemmas, surjectivity of `matrixOfWalk` onto stipulated
$4 \times n$ Graham matrices (`exists_validWalk_matrixOfWalk_eq`), and the exact count equality
`stipulatedGrahamCount n = fsmWalkCount n` under standard Lean axioms.

## Main declarations
- `Papers.arxiv_2510_16153.exists_validWalk_matrixOfWalk_eq`: surjectivity of `matrixOfWalk` onto
  stipulated $4 \times (n + 1)$ Graham matrices via planar lattice ray-parity separation.
- `Papers.arxiv_2510_16153.stipulatedGrahamCount_succ_eq_card_validWalks`: cardinality bijection
  between stipulated $4 \times (n + 1)$ Graham matrices and valid accepting automaton walks.
- `Papers.arxiv_2510_16153.stipulatedGrahamCount_eq_fsmWalkCount`: exact equality
  `stipulatedGrahamCount n = fsmWalkCount n` for all $n \in \mathbb{N}$.

## Source correspondence
- `decoupage.tex` (`arXiv:2510.16153v2`): Subsection "How did we find this beautiful
  generating function?" (lines 284–327) and Section "The grammar" (lines 331–511).
-/

public section

namespace Papers.arxiv_2510_16153

open Combinatorics.Grid
open scoped Finset Matrix

section PlanarSeparationHelpers

private lemma fin2_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma prefixMatrix_succ {n t : ℕ} (ht : t + 1 ≤ n)
    (M : Matrix (Fin 4) (Fin (n + 1)) (Fin 2)) : prefixMatrix (t + 1) ht M =
      snocCol (prefixMatrix t (by omega) M) (colOfMatrix M ⟨t + 1, by omega⟩) := by
  ext i j; refine Fin.lastCases ?_ ?_ j <;> simp

private abbrev entrySet {m n : ℕ} (M : Matrix (Fin m) (Fin n) (Fin 2)) (val : Fin 2) :
    Finset (Fin m × Fin n) := Finset.univ.filter fun u : Fin m × Fin n ↦ M u.1 u.2 = val

private lemma mem_entrySet {m n : ℕ} {M : Matrix (Fin m) (Fin n) (Fin 2)} {val : Fin 2}
    {u : Fin m × Fin n} : u ∈ entrySet M val ↔ M u.1 u.2 = val := by simp

private def induceHomOfDistLe {m₁ n₁ m₂ n₂ : ℕ} {S₁ : Finset (Fin m₁ × Fin n₁)}
    {S₂ : Finset (Fin m₂ × Fin n₂)} (f : Fin m₁ × Fin n₁ → Fin m₂ × Fin n₂)
    (hf_mem : ∀ x ∈ S₁, f x ∈ S₂)
    (hf_dist : ∀ x y, rectGridDist x y = 1 → rectGridDist (f x) (f y) = 1) :
    (rectGridGraph m₁ n₁).induce (S₁ : Set _) →g (rectGridGraph m₂ n₂).induce (S₂ : Set _) where
  toFun u := ⟨f u.1, hf_mem u.1 u.2⟩
  map_rel' hadj := by
    rw [SimpleGraph.comap_adj, rectGridGraph_adj] at hadj ⊢; exact hf_dist _ _ hadj

private def prefixEntryHom {n t : ℕ} (val : Fin 2) (ht : t ≤ n)
    (M : Matrix (Fin 4) (Fin (n + 1)) (Fin 2)) :
    (rectGridGraph 4 (t + 1)).induce (entrySet (prefixMatrix t ht M) val : Set _) →g
      (rectGridGraph 4 (n + 1)).induce (entrySet M val : Set _) :=
  induceHomOfDistLe (fun u ↦ (u.1, ⟨(u.2 : ℕ), by omega⟩))
    (fun _ hu ↦ mem_entrySet.mpr (by simpa using mem_entrySet.mp hu))
    (fun x y h ↦ by simpa [rectGridDist_def] using h)

private abbrev GridConn {m n : ℕ} (S : Finset (Fin m × Fin n)) : Prop :=
  ((rectGridGraph m n).induce (S : Set _)).Connected

end PlanarSeparationHelpers

section SurjectivityAndCounting

private def IsStep8 (p p' : ℤ × ℤ) : Prop := (p.1 - p'.1).natAbs ≤ 1 ∧ (p.2 - p'.2).natAbs ≤ 1
private def IsChain8 : List (ℤ × ℤ) → Prop
  | [] | [_] => True
  | p :: p' :: rest => IsStep8 p p' ∧ IsChain8 (p' :: rest)
private def leftRayCross (e : (ℤ × ℤ) × (ℤ × ℤ)) (q : ℤ × ℤ) : Bool :=
  decide (e.1.1 ≤ q.1 ∧ e.2.1 ≤ q.1 ∧
    ((e.1.2 = q.2 ∧ e.2.2 = q.2 + 1) ∨ (e.2.2 = q.2 ∧ e.1.2 = q.2 + 1)))
private def pathLeftRayCross : List (ℤ × ℤ) → ℤ × ℤ → Bool
  | [], _ | [_], _ => false
  | p :: p' :: rest, q => leftRayCross (p, p') q ^^ pathLeftRayCross (p' :: rest) q
private def chain8Last : ℤ × ℤ → List (ℤ × ℤ) → ℤ × ℤ
  | x₀, [] => x₀
  | _, x₁ :: rest => chain8Last x₁ rest
private lemma chain8Last_append_cons (y : ℤ × ℤ) (tail : List (ℤ × ℤ)) :
    ∀ (pref : List (ℤ × ℤ)) (x₀ : ℤ × ℤ), chain8Last x₀ (pref ++ y :: tail) = chain8Last y tail
  | [], _ => rfl
  | _ :: rest, _ => chain8Last_append_cons y tail rest _
private lemma split_at_chain8Last :
    ∀ (x₀ : ℤ × ℤ) (l : List (ℤ × ℤ)), ∃ pref : List (ℤ × ℤ), x₀ :: l = pref ++ [chain8Last x₀ l]
  | _, [] => ⟨[], rfl⟩
  | x₀, x₁ :: rest => let ⟨pref, hp⟩ := split_at_chain8Last x₁ rest
    ⟨x₀ :: pref, by simp only [List.cons_append]; exact congrArg (x₀ :: ·) hp⟩
private lemma pathLeftRayCross_append {p : ℤ × ℤ} :
    ∀ (l₁ l₂ : List (ℤ × ℤ)) (q : ℤ × ℤ), pathLeftRayCross (l₁ ++ p :: l₂) q =
      Bool.xor (pathLeftRayCross (l₁ ++ [p]) q) (pathLeftRayCross (p :: l₂) q)
  | [], _, _ | [_], _, _ => by simp [pathLeftRayCross]
  | head :: y :: rest, l₂, q => by
    change Bool.xor _ (pathLeftRayCross (y :: rest ++ p :: l₂) q) =
      Bool.xor (Bool.xor _ (pathLeftRayCross (y :: rest ++ [p]) q)) _
    rw [pathLeftRayCross_append (y :: rest) l₂ q, Bool.xor_assoc]
private lemma isChain8_append {p : ℤ × ℤ} :
    ∀ (l₁ l₂ : List (ℤ × ℤ)), IsChain8 (l₁ ++ [p]) → IsChain8 (p :: l₂) → IsChain8 (l₁ ++ p :: l₂)
  | [], _, _, h2 => h2
  | [_], _, h1, h2 => ⟨h1.1, h2⟩
  | _ :: y :: rest, l₂, h1, h2 => ⟨h1.1, isChain8_append (y :: rest) l₂ h1.2 h2⟩
private lemma isChain8_map (f : ℤ × ℤ → ℤ × ℤ) (hf : ∀ {x y}, IsStep8 x y → IsStep8 (f x) (f y)) :
    ∀ {l : List (ℤ × ℤ)}, IsChain8 l → IsChain8 (l.map f)
  | [], _ | [_], _ => trivial
  | _ :: _ :: _, ⟨h1, h2⟩ => ⟨hf h1, isChain8_map f hf h2⟩
private lemma bool_xor4 (a b c d : Bool) : ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl
private lemma bool_xor_cancel (a b c : Bool) : ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> rfl
private lemma prod_ne_iff {a b c d : ℤ} (h : (a, b) ≠ (c, d)) : a ≠ c ∨ b ≠ d :=
  by_cases (fun ha : a = c ↦ Or.inr fun hb ↦ h (Prod.ext ha hb)) Or.inl
private lemma finProd_eq_of_int {m n : ℕ} {x y : Fin m × Fin n}
    (h : ((x.1 : ℤ), (x.2 : ℤ)) = ((y.1 : ℤ), (y.2 : ℤ))) : x = y := by
  simp only [Prod.mk.injEq, Nat.cast_inj] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
private lemma leftRayCross_step_horiz {p p' q : ℤ × ℤ} (hp : IsStep8 p p')
    (hpq : p ≠ q) (hp'q : p' ≠ q) (hpq' : p ≠ (q.1 + 1, q.2)) (hp'q' : p' ≠ (q.1 + 1, q.2)) :
    leftRayCross (p, p') q = leftRayCross (p, p') (q.1 + 1, q.2) := by
  have := prod_ne_iff hpq; have := prod_ne_iff hp'q
  have := prod_ne_iff hpq'; have := prod_ne_iff hp'q'
  simp only [IsStep8, leftRayCross, decide_eq_decide] at hp ⊢; grind
private lemma leftRayCross_step_vert {p p' q : ℤ × ℤ} (hp : IsStep8 p p')
    (hpq : p ≠ q) (hp'q : p' ≠ q) (hpq' : p ≠ (q.1, q.2 + 1)) (hp'q' : p' ≠ (q.1, q.2 + 1)) :
    (leftRayCross (p, p') q ^^ leftRayCross (p, p') (q.1, q.2 + 1)) =
      (decide (p.1 ≤ q.1 ∧ p.2 = q.2 + 1) ^^ decide (p'.1 ≤ q.1 ∧ p'.2 = q.2 + 1)) := by
  have := prod_ne_iff hpq; have := prod_ne_iff hp'q
  have := prod_ne_iff hpq'; have := prod_ne_iff hp'q'
  simp only [IsStep8, leftRayCross] at hp ⊢
  by_cases h1 : p.1 ≤ q.1 <;> by_cases h2 : p'.1 ≤ q.1 <;>
    simp only [h1, h2, decide_false, true_and, false_and, Bool.false_xor] <;>
    (by_cases h3 : p.2 = q.2 <;> by_cases h4 : p'.2 = q.2 <;>
     by_cases h5 : p.2 = q.2 + 1 <;> by_cases h6 : p'.2 = q.2 + 1 <;>
     simp [h3, h4, h5, h6] <;> omega)
private lemma pathLeftRayCross_closed_step {q q' : ℤ × ℤ} (hq : IsStep8 q q')
    (hq_orth : q.1 = q'.1 ∨ q.2 = q'.2) : ∀ (pts : List (ℤ × ℤ)) (p₀ : ℤ × ℤ),
      IsChain8 (p₀ :: pts) → chain8Last p₀ pts = p₀ → (∀ z ∈ p₀ :: pts, z ≠ q ∧ z ≠ q') →
      pathLeftRayCross (p₀ :: pts) q = pathLeftRayCross (p₀ :: pts) q' := by
  have hhoriz : ∀ (a : ℤ × ℤ) (pts : List (ℤ × ℤ)) (p₀ : ℤ × ℤ),
      IsChain8 (p₀ :: pts) → (∀ z ∈ p₀ :: pts, z ≠ a ∧ z ≠ (a.1 + 1, a.2)) →
      pathLeftRayCross (p₀ :: pts) a = pathLeftRayCross (p₀ :: pts) (a.1 + 1, a.2) := by
    intro a pts; induction pts with
    | nil => intro _ _ _; rfl
    | cons p₁ rest ih =>
      intro p₀ ⟨hstep, hc'⟩ hav
      have hp₀ := hav p₀ List.mem_cons_self
      have hp₁ := hav p₁ (List.mem_cons_of_mem p₀ List.mem_cons_self)
      simp only [pathLeftRayCross]
      rw [leftRayCross_step_horiz hstep hp₀.1 hp₁.1 hp₀.2 hp₁.2,
        ih p₁ hc' (fun z hz ↦ hav z (List.mem_cons_of_mem p₀ hz))]
  have hvert : ∀ (a : ℤ × ℤ) (pts : List (ℤ × ℤ)) (p₀ : ℤ × ℤ),
      IsChain8 (p₀ :: pts) → chain8Last p₀ pts = p₀ →
      (∀ z ∈ p₀ :: pts, z ≠ a ∧ z ≠ (a.1, a.2 + 1)) →
      pathLeftRayCross (p₀ :: pts) a = pathLeftRayCross (p₀ :: pts) (a.1, a.2 + 1) := by
    intro a pts p₀ hc hlast hav
    let f : ℤ × ℤ → Bool := fun x ↦ decide (x.1 ≤ a.1 ∧ x.2 = a.2 + 1)
    have htele : ∀ (l : List (ℤ × ℤ)) (x₀ : ℤ × ℤ),
        IsChain8 (x₀ :: l) → (∀ z ∈ x₀ :: l, z ≠ a ∧ z ≠ (a.1, a.2 + 1)) →
        (pathLeftRayCross (x₀ :: l) a ^^ pathLeftRayCross (x₀ :: l) (a.1, a.2 + 1)) =
          (f x₀ ^^ f (chain8Last x₀ l)) := by
      intro l; induction l with
      | nil => intro x₀ _ _; simp [pathLeftRayCross, chain8Last]
      | cons x₁ rest ih =>
        intro x₀ ⟨hstep, hc'⟩ hav'
        have hx₀ := hav' x₀ List.mem_cons_self
        have hx₁ := hav' x₁ (List.mem_cons_of_mem x₀ List.mem_cons_self)
        simp only [pathLeftRayCross]; rw [bool_xor4, leftRayCross_step_vert hstep hx₀.1 hx₁.1
          hx₀.2 hx₁.2, ih x₁ hc' (fun z hz ↦ hav' z (List.mem_cons_of_mem x₀ hz))]
        exact bool_xor_cancel _ _ _
    have hres := htele pts p₀ hc hav; rw [hlast, Bool.xor_self] at hres
    cases hA : pathLeftRayCross (p₀ :: pts) a <;>
      cases hB : pathLeftRayCross (p₀ :: pts) (a.1, a.2 + 1) <;> simp_all
  intro pts p₀ hc hl hav; rcases hq with ⟨hx1, hy1⟩; rcases hq_orth with hx0 | hy0
  · rcases (by grind : q = q' ∨ q = (q'.1, q'.2 + 1) ∨ q' = (q.1, q.2 + 1)) with rfl | hq' | hq'
    exacts [rfl, (hq' ▸ hvert q' _ _ hc hl fun z hz ↦ ⟨(hav z hz).2, hq' ▸ (hav z hz).1⟩).symm,
      hq' ▸ hvert q _ _ hc hl fun z hz ↦ ⟨(hav z hz).1, hq' ▸ (hav z hz).2⟩]
  · rcases (by grind : q = q' ∨ q = (q'.1 + 1, q'.2) ∨ q' = (q.1 + 1, q.2)) with rfl | hq' | hq'
    exacts [rfl, (hq' ▸ hhoriz q' _ _ hc fun z hz ↦ ⟨(hav z hz).2, hq' ▸ (hav z hz).1⟩).symm,
      hq' ▸ hhoriz q _ _ hc fun z hz ↦ ⟨(hav z hz).1, hq' ▸ (hav z hz).2⟩]
private def walkToZ2List {m n : ℕ} {S : Finset (Fin m × Fin n)} :
    ∀ {u v : (S : Set (Fin m × Fin n))},
      ((rectGridGraph m n).induce (S : Set (Fin m × Fin n))).Walk u v → List (ℤ × ℤ)
  | u, _, .nil => [((u.1.1 : ℤ), (u.1.2 : ℤ))]
  | u, _, .cons _ w => ((u.1.1 : ℤ), (u.1.2 : ℤ)) :: walkToZ2List w
private lemma walkToZ2List_props {m n : ℕ} {S : Finset (Fin m × Fin n)}
    {u v : (S : Set (Fin m × Fin n))}
    (w : ((rectGridGraph m n).induce (S : Set (Fin m × Fin n))).Walk u v) :
    ∃ (p₀ : ℤ × ℤ) (rest : List (ℤ × ℤ)),
      walkToZ2List w = p₀ :: rest ∧ p₀ = ((u.1.1 : ℤ), (u.1.2 : ℤ)) ∧
      chain8Last p₀ rest = ((v.1.1 : ℤ), (v.1.2 : ℤ)) ∧ IsChain8 (p₀ :: rest) ∧
      ∀ z ∈ p₀ :: rest, ∃ x ∈ S, ((x.1 : ℤ), (x.2 : ℤ)) = z := by
  induction w with
  | @nil u => exact ⟨((u.1.1 : ℤ), (u.1.2 : ℤ)), [], rfl, rfl, rfl, trivial,
      fun z hz ↦ List.mem_singleton.mp hz ▸ ⟨u.1, u.2, rfl⟩⟩
  | @cons a b c hadj q ih =>
    rcases ih with ⟨p₁, rest, hq, hp₁, hlast, hc, hmem⟩
    subst hp₁
    change (rectGridGraph m n).Adj a.1 b.1 at hadj
    rw [rectGridGraph_adj, rectGridDist_def] at hadj
    exact ⟨((a.1.1 : ℤ), (a.1.2 : ℤ)), ((b.1.1 : ℤ), (b.1.2 : ℤ)) :: rest,
      by simp [walkToZ2List, hq], rfl, hlast,
      ⟨⟨by omega, by omega⟩, hc⟩,
      fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ h ▸ ⟨a.1, a.2, rfl⟩) (hmem z)⟩
private lemma walkToZ2List_map_split {m n : ℕ} {S : Finset (Fin m × Fin n)}
    (phi : ℤ × ℤ → ℤ × ℤ) {a b : Fin m × Fin n} (ha : a ∈ S) (hb : b ∈ S)
    (w : ((rectGridGraph m n).induce (S : Set _)).Walk ⟨a, ha⟩ ⟨b, hb⟩) : ∃ pref : List (ℤ × ℤ),
      (walkToZ2List w).map phi = pref ++ [phi ((b.1 : ℤ), (b.2 : ℤ))] := by
  obtain ⟨p₀, rest, hw, hp₀, hlast, _, _⟩ := walkToZ2List_props w; rw [hp₀] at hw hlast
  obtain ⟨pref, hpref⟩ := split_at_chain8Last ((a.1 : ℤ), (a.2 : ℤ)) rest; rw [hlast] at hpref
  exact ⟨pref.map phi, by simpa [hw] using congrArg (List.map phi) hpref⟩
private lemma pathLeftRayCross_false_of_edge : ∀ {l : List (ℤ × ℤ)} {q : ℤ × ℤ},
      (∀ p p', p ∈ l → p' ∈ l → leftRayCross (p, p') q = false) → pathLeftRayCross l q = false
  | [], _, _ | [_], _, _ => rfl
  | a :: b :: rest', q, hedge => by
    simp [pathLeftRayCross,
      hedge a b List.mem_cons_self (List.mem_cons_of_mem a List.mem_cons_self),
      pathLeftRayCross_false_of_edge (fun p p' hp hp' ↦
        hedge p p' (List.mem_cons_of_mem a hp) (List.mem_cons_of_mem a hp'))]
private lemma pathLeftRayCross_false_of_all {l : List (ℤ × ℤ)} {q : ℤ × ℤ}
    (hall : ∀ z ∈ l, ¬ (z.1 ≤ q.1 ∧ (z.2 = q.2 ∨ z.2 = q.2 + 1))) :
    pathLeftRayCross l q = false :=
  pathLeftRayCross_false_of_edge fun p p' hp hp' ↦ by
    have hp0 := hall p hp; have hp'0 := hall p' hp'
    simp only [leftRayCross, decide_eq_false_iff_not]; omega
private lemma not_connected_of_walk_tail {m n : ℕ} {S₀ S₁ : Finset (Fin m × Fin n)}
    (hdisj : Disjoint S₀ S₁) (phi : ℤ × ℤ → ℤ × ℤ)
    (hphi_step : ∀ {x y : ℤ × ℤ}, IsStep8 x y → IsStep8 (phi x) (phi y))
    (hphi_orth : ∀ {x y : ℤ × ℤ}, x.1 = y.1 ∨ x.2 = y.2 →
      (phi x).1 = (phi y).1 ∨ (phi x).2 = (phi y).2) (hphi_inj : ∀ x y : Fin m × Fin n,
      phi ((x.1 : ℤ), (x.2 : ℤ)) = phi ((y.1 : ℤ), (y.2 : ℤ)) → x = y)
    {a b : Fin m × Fin n} (ha : a ∈ S₀) (hb : b ∈ S₀)
    (w₀ : ((rectGridGraph m n).induce (S₀ : Set _)).Walk ⟨a, ha⟩ ⟨b, hb⟩) (tail : List (ℤ × ℤ))
    (htail_chain : IsChain8 (phi ((b.1 : ℤ), (b.2 : ℤ)) :: tail))
    (htail_last : chain8Last (phi ((b.1 : ℤ), (b.2 : ℤ))) tail = phi ((a.1 : ℤ), (a.2 : ℤ)))
    (havoid_tail : ∀ z ∈ tail, ∀ x ∈ S₁, z ≠ phi ((x.1 : ℤ), (x.2 : ℤ)))
    {u v : Fin m × Fin n} (hu : u ∈ S₁) (hv : v ∈ S₁)
    (hdiff : pathLeftRayCross ((walkToZ2List w₀).map phi ++ tail) (phi ((u.1 : ℤ), (u.2 : ℤ))) ≠
      pathLeftRayCross ((walkToZ2List w₀).map phi ++ tail) (phi ((v.1 : ℤ), (v.2 : ℤ)))) :
    ¬ GridConn S₁ := by
  obtain ⟨p₀, rest₀, hwalk₀, hp₀, _, hc₀_chain, hmem₀⟩ := walkToZ2List_props w₀
  dsimp only at hp₀; rw [hp₀] at hwalk₀ hc₀_chain hmem₀
  obtain ⟨pref, hpref⟩ := walkToZ2List_map_split phi ha hb w₀
  let loop := rest₀.map phi ++ tail
  have hloop_eq : (walkToZ2List w₀).map phi ++ tail = phi ((a.1 : ℤ), (a.2 : ℤ)) :: loop := by
    simp [hwalk₀, loop]
  have hjoin : phi ((a.1 : ℤ), (a.2 : ℤ)) :: loop = pref ++ phi ((b.1 : ℤ), (b.2 : ℤ)) :: tail := by
    rw [← hloop_eq, hpref, List.append_assoc, List.singleton_append]
  have hloop : IsChain8 (phi ((a.1 : ℤ), (a.2 : ℤ)) :: loop) := hjoin ▸
    isChain8_append pref tail (hpref ▸ hwalk₀ ▸ isChain8_map phi hphi_step hc₀_chain) htail_chain
  have hlast : chain8Last (phi ((a.1 : ℤ), (a.2 : ℤ))) loop = phi ((a.1 : ℤ), (a.2 : ℤ)) :=
    (congrArg (chain8Last (phi ((a.1 : ℤ), (a.2 : ℤ)))) hjoin).trans
      ((chain8Last_append_cons (phi ((b.1 : ℤ), (b.2 : ℤ))) tail pref
        (phi ((a.1 : ℤ), (a.2 : ℤ)))).trans htail_last)
  have havoid : ∀ z ∈ phi ((a.1 : ℤ), (a.2 : ℤ)) :: loop,
      ∀ x ∈ S₁, z ≠ phi ((x.1 : ℤ), (x.2 : ℤ)) := fun z hz x hx heq ↦ by
    rw [← hloop_eq] at hz; rcases List.mem_append.mp hz with hz1 | hz2
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz1; rw [hwalk₀] at hw
      obtain ⟨y, hy, hyz⟩ := hmem₀ w hw
      exact Finset.disjoint_left.mp hdisj hy (hphi_inj y x ((congrArg phi hyz).trans heq) ▸ hx)
    · exact havoid_tail z hz2 x hx heq
  intro hconn; obtain ⟨w⟩ := hconn ⟨u, hu⟩ ⟨v, hv⟩
  have hinv : ∀ {x y : {w // w ∈ S₁}}, ((rectGridGraph m n).induce (S₁ : Set _)).Walk x y →
      pathLeftRayCross (phi ((a.1 : ℤ), (a.2 : ℤ)) :: loop) (phi ((x.1.1 : ℤ), (x.1.2 : ℤ))) =
        pathLeftRayCross (phi ((a.1 : ℤ), (a.2 : ℤ)) :: loop) (phi ((y.1.1 : ℤ), (y.1.2 : ℤ))) := by
    intro x y p; induction p with
    | nil => rfl
    | @cons x y z hadj q ih =>
      change (rectGridGraph m n).Adj x.1 y.1 at hadj
      rw [rectGridGraph_adj_iff] at hadj
      have hstep : IsStep8 ((x.1.1 : ℤ), (x.1.2 : ℤ)) ((y.1.1 : ℤ), (y.1.2 : ℤ)) := by
        dsimp only [IsStep8]; rcases hadj with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
          rw [Fin.ext_iff] at h1 <;> exact ⟨by omega, by omega⟩
      have horth : (x.1.1 : ℤ) = (y.1.1 : ℤ) ∨ (x.1.2 : ℤ) = (y.1.2 : ℤ) :=
        hadj.elim (fun h ↦ Or.inl (by simp [h.1])) (fun h ↦ Or.inr (by simp [h.1]))
      exact (pathLeftRayCross_closed_step (hphi_step hstep) (hphi_orth horth) loop _ hloop hlast
        (fun w' hw' ↦ ⟨havoid w' hw' x.1 x.2, havoid w' hw' y.1 y.2⟩)).trans ih
  exact (hloop_eq ▸ hdiff) (hinv w)
private lemma pathLeftRayCross_walk_append {m n : ℕ} {S : Finset (Fin m × Fin n)}
    (phi : ℤ × ℤ → ℤ × ℤ) {a b : Fin m × Fin n} (ha : a ∈ S) (hb : b ∈ S)
    (w : ((rectGridGraph m n).induce (S : Set _)).Walk ⟨a, ha⟩ ⟨b, hb⟩)
    (tail : List (ℤ × ℤ)) (q : ℤ × ℤ) : pathLeftRayCross ((walkToZ2List w).map phi ++ tail) q =
      (pathLeftRayCross ((walkToZ2List w).map phi) q ^^
        pathLeftRayCross (phi ((b.1 : ℤ), (b.2 : ℤ)) :: tail) q) := by
  obtain ⟨pref, hpref⟩ := walkToZ2List_map_split phi ha hb w
  rw [hpref, List.append_assoc, List.singleton_append, pathLeftRayCross_append]
private lemma pathLeftRayCross_parity_of_le (x_max y₀ : ℤ) : ∀ (l : List (ℤ × ℤ)) (x₀ : ℤ × ℤ),
      IsChain8 (x₀ :: l) → (∀ z ∈ x₀ :: l, z.1 ≤ x_max) → pathLeftRayCross (x₀ :: l) (x_max, y₀) =
        (decide (x₀.2 ≤ y₀) ^^ decide ((chain8Last x₀ l).2 ≤ y₀))
  | [], x₀, _, _ => by simp [pathLeftRayCross, chain8Last]; rfl
  | x₁ :: rest, x₀, ⟨hstep, hc'⟩, hle => by
    have h1' : leftRayCross (x₀, x₁) (x_max, y₀) =
        (decide (x₀.2 ≤ y₀) ^^ decide (x₁.2 ≤ y₀)) := by
      have := hle x₀ List.mem_cons_self; have := hle x₁ (List.mem_cons_of_mem x₀ List.mem_cons_self)
      by_cases h0 : x₀.2 ≤ y₀ <;> by_cases h1 : x₁.2 ≤ y₀ <;>
        simp [IsStep8, leftRayCross, h0, h1] at hstep ⊢ <;> omega
    simp only [pathLeftRayCross, h1', pathLeftRayCross_parity_of_le x_max y₀ rest x₁ hc'
        (fun z hz ↦ hle z (List.mem_cons_of_mem x₀ hz)), chain8Last]
    exact bool_xor_cancel _ _ _
private lemma pathLeftRayCross_map_parity_of_le {m n : ℕ} {S : Finset (Fin m × Fin n)}
    (phi : ℤ × ℤ → ℤ × ℤ) (hphi_step : ∀ {x y : ℤ × ℤ}, IsStep8 x y → IsStep8 (phi x) (phi y))
    {a b : Fin m × Fin n} (ha : a ∈ S) (hb : b ∈ S)
    (w : ((rectGridGraph m n).induce (S : Set _)).Walk ⟨a, ha⟩ ⟨b, hb⟩) (x_max y₀ : ℤ)
    (hle : ∀ u ∈ walkToZ2List w, (phi u).1 ≤ x_max) :
    pathLeftRayCross ((walkToZ2List w).map phi) (x_max, y₀) =
      (decide ((phi ((a.1 : ℤ), (a.2 : ℤ))).2 ≤ y₀) ^^
        decide ((phi ((b.1 : ℤ), (b.2 : ℤ))).2 ≤ y₀)) := by
  obtain ⟨p₀, rest, hw, hp₀, _, hc, _⟩ := walkToZ2List_props w; dsimp only at hp₀; rw [hp₀] at hw hc
  obtain ⟨pref, hpref⟩ := walkToZ2List_map_split phi ha hb w
  have hlast' : chain8Last (phi ((a.1 : ℤ), (a.2 : ℤ))) (rest.map phi) =
      phi ((b.1 : ℤ), (b.2 : ℤ)) := by
    change chain8Last (0, 0) (phi ((a.1 : ℤ), (a.2 : ℤ)) :: rest.map phi) = _
    rw [← List.map_cons, ← hw, hpref]
    exact chain8Last_append_cons (phi ((b.1 : ℤ), (b.2 : ℤ))) [] pref (0, 0)
  rw [hw, List.map_cons, pathLeftRayCross_parity_of_le x_max y₀ (rest.map phi) _
    (isChain8_map phi hphi_step hc) (fun z hz ↦ by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hle _ (hw ▸ List.mem_cons_self)
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz'; exact hle u (hw ▸ List.mem_cons_of_mem _ hu)),
    hlast']
private def lineSeg (dx dy : ℤ) : ℕ → ℤ × ℤ → List (ℤ × ℤ)
  | 0, _ => []
  | k + 1, p => (p.1 + dx, p.2 + dy) :: lineSeg dx dy k (p.1 + dx, p.2 + dy)
private lemma isChain8_lineSeg {dx dy : ℤ} (hdx : dx.natAbs ≤ 1) (hdy : dy.natAbs ≤ 1) :
    ∀ (k : ℕ) (p : ℤ × ℤ), IsChain8 (p :: lineSeg dx dy k p)
  | 0, _ => trivial
  | k + 1, p => ⟨⟨by simpa using hdx, by simpa using hdy⟩,
      isChain8_lineSeg hdx hdy k (p.1 + dx, p.2 + dy)⟩
private lemma chain8Last_lineSeg (dx dy : ℤ) : ∀ (k : ℕ) (p : ℤ × ℤ),
    chain8Last p (lineSeg dx dy k p) = (p.1 + (k : ℤ) * dx, p.2 + (k : ℤ) * dy)
  | 0, p => by simp [lineSeg, chain8Last]
  | k + 1, p => by
    simp only [lineSeg, chain8Last, chain8Last_lineSeg, Nat.cast_add, Nat.cast_one]
    exact Prod.ext (by ring) (by ring)
private lemma mem_lineSeg_bounds {dx dy : ℤ} (hdx : -1 ≤ dx ∧ dx ≤ 1) (hdy : -1 ≤ dy ∧ dy ≤ 1) :
    ∀ {k : ℕ} {p z : ℤ × ℤ}, z ∈ p :: lineSeg dx dy k p →
      let q := chain8Last p (lineSeg dx dy k p)
      min p.1 q.1 ≤ z.1 ∧ z.1 ≤ max p.1 q.1 ∧ min p.2 q.2 ≤ z.2 ∧ z.2 ≤ max p.2 q.2
  | 0, p, z, hz => by rw [List.mem_singleton.mp hz]; simp
  | k + 1, p, z, hz => by
    rcases List.mem_cons.mp hz with rfl | hz'
    · simp only [le_max_iff, min_le_iff]; omega
    · obtain ⟨h1, h2, h3, h4⟩ := mem_lineSeg_bounds hdx hdy hz'
      have hq' := chain8Last_lineSeg dx dy k (p.1 + dx, p.2 + dy)
      have hq1 : min p.1 (chain8Last (p.1 + dx, p.2 + dy)
          (lineSeg dx dy k (p.1 + dx, p.2 + dy))).1 ≤ p.1 + dx ∧
          p.1 + dx ≤ max p.1 (chain8Last (p.1 + dx, p.2 + dy)
            (lineSeg dx dy k (p.1 + dx, p.2 + dy))).1 := by
        rw [hq']; simp only [le_max_iff, min_le_iff]
        rcases (by omega : dx = -1 ∨ dx = 0 ∨ dx = 1) with rfl | rfl | rfl <;> omega
      have hq2 : min p.2 (chain8Last (p.1 + dx, p.2 + dy)
          (lineSeg dx dy k (p.1 + dx, p.2 + dy))).2 ≤ p.2 + dy ∧
          p.2 + dy ≤ max p.2 (chain8Last (p.1 + dx, p.2 + dy)
            (lineSeg dx dy k (p.1 + dx, p.2 + dy))).2 := by
        rw [hq']; simp only [le_max_iff, min_le_iff]
        rcases (by omega : dy = -1 ∨ dy = 0 ∨ dy = 1) with rfl | rfl | rfl <;> omega
      simp only [lineSeg, chain8Last, le_max_iff, min_le_iff] at *; omega
private def orthSeg (p q : ℤ × ℤ) : List (ℤ × ℤ) :=
  if p.1 = q.1 then lineSeg 0 (if p.2 ≤ q.2 then 1 else -1) (q.2 - p.2).natAbs p
  else lineSeg (if p.1 ≤ q.1 then 1 else -1) 0 (q.1 - p.1).natAbs p
private lemma isChain8_orthSeg (p q : ℤ × ℤ) : IsChain8 (p :: orthSeg p q) := by
  dsimp only [orthSeg]; split_ifs
  all_goals exact isChain8_lineSeg (by decide) (by decide) _ _
private lemma chain8Last_orthSeg {p q : ℤ × ℤ} (hpq : p.1 = q.1 ∨ p.2 = q.2) :
    chain8Last p (orthSeg p q) = q := by
  dsimp only [orthSeg]
  by_cases h1 : p.1 = q.1
  · simp only [h1, ↓reduceIte]
    by_cases h2 : p.2 ≤ q.2
    · simp only [h2, ↓reduceIte]; rw [chain8Last_lineSeg]; ext
      · simp [h1]
      · simp [abs_of_nonneg (by omega : 0 ≤ q.2 - p.2)]
    · simp only [h2, ↓reduceIte]; rw [chain8Last_lineSeg]; ext
      · simp [h1]
      · simp [abs_of_neg (by omega : q.2 - p.2 < 0)]
  · simp only [h1, ↓reduceIte]
    have h2 : p.2 = q.2 := hpq.resolve_left h1
    by_cases h3 : p.1 ≤ q.1
    · simp only [h3, ↓reduceIte]; rw [chain8Last_lineSeg]; ext
      · simp [abs_of_nonneg (by omega : 0 ≤ q.1 - p.1)]
      · simp [h2]
    · simp only [h3, ↓reduceIte]; rw [chain8Last_lineSeg]; ext
      · simp [abs_of_neg (by omega : q.1 - p.1 < 0)]
      · simp [h2]
private lemma mem_orthSeg {p q z : ℤ × ℤ} (hpq : p.1 = q.1 ∨ p.2 = q.2)
    (hz : z ∈ p :: orthSeg p q) :
    min p.1 q.1 ≤ z.1 ∧ z.1 ≤ max p.1 q.1 ∧ min p.2 q.2 ≤ z.2 ∧ z.2 ≤ max p.2 q.2 := by
  have hcl := chain8Last_orthSeg hpq
  dsimp only [orthSeg] at hz hcl; split_ifs at hz hcl
  all_goals first
    | have h := mem_lineSeg_bounds (dx := 0) (dy := 1) (by omega) (by omega) hz; rwa [hcl] at h
    | have h := mem_lineSeg_bounds (dx := 0) (dy := -1) (by omega) (by omega) hz; rwa [hcl] at h
    | have h := mem_lineSeg_bounds (dx := 1) (dy := 0) (by omega) (by omega) hz; rwa [hcl] at h
    | have h := mem_lineSeg_bounds (dx := -1) (dy := 0) (by omega) (by omega) hz; rwa [hcl] at h
private lemma mem_orthSeg_tail {p q z : ℤ × ℤ} (hpq : p.1 = q.1 ∨ p.2 = q.2)
    (hz : z ∈ orthSeg p q) :
    min p.1 q.1 ≤ z.1 ∧ z.1 ≤ max p.1 q.1 ∧ min p.2 q.2 ≤ z.2 ∧ z.2 ≤ max p.2 q.2 :=
  mem_orthSeg hpq (List.mem_cons_of_mem _ hz)
private lemma pathLeftRayCross_orthSeg_vert {p q pt : ℤ × ℤ} (hpq : p.1 = q.1) (hx : p.1 ≤ pt.1) :
    pathLeftRayCross (p :: orthSeg p q) pt = (decide (p.2 ≤ pt.2) ^^ decide (q.2 ≤ pt.2)) := by
  have h := pathLeftRayCross_parity_of_le pt.1 pt.2 (orthSeg p q) p (isChain8_orthSeg p q)
    (fun z hz ↦ by have := (mem_orthSeg (Or.inl hpq) hz).2.1; simp only [le_max_iff] at this; omega)
  rwa [chain8Last_orthSeg (Or.inl hpq)] at h
private lemma pathLeftRayCross_orthSeg_horiz {p q pt : ℤ × ℤ} (hpq : p.2 = q.2) :
    pathLeftRayCross (p :: orthSeg p q) pt = false :=
  pathLeftRayCross_false_of_edge fun a b ha hb ↦ by
    have ha2 := (mem_orthSeg (Or.inr hpq) ha).2.2; have hb2 := (mem_orthSeg (Or.inr hpq) hb).2.2
    simp only [hpq, min_self, max_self] at ha2 hb2
    simp only [leftRayCross, decide_eq_false_iff_not]; omega
private lemma pathLeftRayCross_orthSeg_all {p q pt : ℤ × ℤ} (hpq : p.1 = q.1 ∨ p.2 = q.2)
    (hall : ∀ z : ℤ × ℤ, min p.1 q.1 ≤ z.1 → z.1 ≤ max p.1 q.1 →
      min p.2 q.2 ≤ z.2 → z.2 ≤ max p.2 q.2 → ¬ (z.1 ≤ pt.1 ∧ (z.2 = pt.2 ∨ z.2 = pt.2 + 1))) :
    pathLeftRayCross (p :: orthSeg p q) pt = false :=
  pathLeftRayCross_false_of_all fun z hz ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := mem_orthSeg hpq hz; exact hall z h1 h2 h3 h4
private lemma isChain8_trans {p₀ p₁ : ℤ × ℤ} {t₁ t₂ : List (ℤ × ℤ)}
    (hc₁ : IsChain8 (p₀ :: t₁)) (hl₁ : chain8Last p₀ t₁ = p₁) (hc₂ : IsChain8 (p₁ :: t₂)) :
    IsChain8 (p₀ :: (t₁ ++ t₂)) := by
  obtain ⟨pref, hpref⟩ := split_at_chain8Last p₀ t₁; rw [hl₁] at hpref
  exact (by rw [← List.cons_append, hpref, List.append_assoc, List.singleton_append] :
    p₀ :: (t₁ ++ t₂) = pref ++ (p₁ :: t₂)) ▸ isChain8_append pref t₂ (hpref ▸ hc₁) hc₂
private lemma chain8Last_trans (p₀ p₁ : ℤ × ℤ) (t₁ t₂ : List (ℤ × ℤ))
    (hl₁ : chain8Last p₀ t₁ = p₁) : chain8Last p₀ (t₁ ++ t₂) = chain8Last p₁ t₂ := by
  obtain ⟨pref, hpref⟩ := split_at_chain8Last p₀ t₁; rw [hl₁] at hpref
  change chain8Last p₀ ((p₀ :: t₁) ++ t₂) = _
  rw [hpref, List.append_assoc, List.singleton_append, chain8Last_append_cons]
private lemma pathLeftRayCross_cons_append (p₀ p₁ : ℤ × ℤ) (t₁ t₂ : List (ℤ × ℤ))
    (hl₁ : chain8Last p₀ t₁ = p₁) (q : ℤ × ℤ) :
    pathLeftRayCross (p₀ :: (t₁ ++ t₂)) q =
      (pathLeftRayCross (p₀ :: t₁) q ^^ pathLeftRayCross (p₁ :: t₂) q) := by
  obtain ⟨pref, hpref⟩ := split_at_chain8Last p₀ t₁; rw [hl₁] at hpref
  rw [← List.cons_append, hpref, List.append_assoc, List.singleton_append, pathLeftRayCross_append]
private def orthPoly : ℤ × ℤ → List (ℤ × ℤ) → List (ℤ × ℤ)
  | _, [] => []
  | p, q :: qs => orthSeg p q ++ orthPoly q qs
private def IsOrthPts : ℤ × ℤ → List (ℤ × ℤ) → Prop
  | _, [] => True
  | p, q :: qs => (p.1 = q.1 ∨ p.2 = q.2) ∧ IsOrthPts q qs
private lemma isChain8_orthPoly : ∀ (p : ℤ × ℤ) (qs : List (ℤ × ℤ)),
    IsOrthPts p qs → IsChain8 (p :: orthPoly p qs)
  | _, [], _ => trivial
  | p, q :: qs, ⟨hpq, hqs⟩ => isChain8_trans (isChain8_orthSeg p q) (chain8Last_orthSeg hpq)
      (isChain8_orthPoly q qs hqs)
private lemma chain8Last_orthPoly : ∀ (p : ℤ × ℤ) (qs : List (ℤ × ℤ)),
    IsOrthPts p qs → chain8Last p (orthPoly p qs) = chain8Last p qs
  | _, [], _ => rfl
  | p, q :: qs, ⟨hpq, hqs⟩ => (chain8Last_trans p q _ _ (chain8Last_orthSeg hpq)).trans
      (chain8Last_orthPoly q qs hqs)
private lemma mem_orthPoly : ∀ {p z : ℤ × ℤ} {qs : List (ℤ × ℤ)},
    IsOrthPts p qs → z ∈ orthPoly p qs →
    ∃ a b, (a.1 = b.1 ∨ a.2 = b.2) ∧ (a, b) ∈ List.zip (p :: qs) qs ∧ z ∈ orthSeg a b
  | _, _, [], _, hz => nomatch hz
  | p, z, q :: qs, ⟨hpq, hqs⟩, hz => by
    rcases List.mem_append.mp hz with h1 | h2
    · exact ⟨p, q, hpq, List.mem_cons_self, h1⟩
    · obtain ⟨a, b, hab, hmem, hseg⟩ := mem_orthPoly hqs h2
      exact ⟨a, b, hab, List.mem_cons_of_mem _ hmem, hseg⟩
private lemma pathLeftRayCross_orthPoly_cons {p q pt : ℤ × ℤ} (hpq : p.1 = q.1 ∨ p.2 = q.2)
    (qs : List (ℤ × ℤ)) : pathLeftRayCross (p :: orthPoly p (q :: qs)) pt =
      (pathLeftRayCross (p :: orthSeg p q) pt ^^ pathLeftRayCross (q :: orthPoly q qs) pt) :=
  pathLeftRayCross_cons_append p q (orthSeg p q) (orthPoly q qs) (chain8Last_orthSeg hpq) pt
private lemma grid_no_crossing_bottom_to_top {n : ℕ} {S₀ S₁ : Finset (Fin 4 × Fin (n + 1))}
    (hdisj : Disjoint S₀ S₁) {c₀ c₁ : Fin (n + 1)} (hc0 : (3, c₀) ∈ S₀) (hc1 : (0, c₁) ∈ S₀)
    {a b : Fin (n + 1)} (ha : (0, a) ∈ S₁) (hb : (0, b) ∈ S₁)
    (hac1 : (a : ℕ) < (c₁ : ℕ)) (hc1b : (c₁ : ℕ) < (b : ℕ)) : ¬ (GridConn S₀ ∧ GridConn S₁) := by
  rintro ⟨hconn0, hconn1⟩; obtain ⟨w₀⟩ := hconn0 ⟨(3, c₀), hc0⟩ ⟨(0, c₁), hc1⟩
  obtain ⟨p₀, rest₀, hw₀, hp₀, _, _, hmem₀⟩ := walkToZ2List_props w₀
  dsimp only at hp₀; rw [hp₀] at hw₀ hmem₀
  let pts : List (ℤ × ℤ) := [(-1, (c₁ : ℤ)), (-1, -1), (4, -1), (4, (c₀ : ℤ)), (3, (c₀ : ℤ))]
  let tail := orthPoly (0, (c₁ : ℤ)) pts
  have horth : IsOrthPts (0, (c₁ : ℤ)) pts := by simp [pts, IsOrthPts]
  have hfront : ∀ c : Fin (n + 1), (0, c) ∈ S₁ →
      pathLeftRayCross ((walkToZ2List w₀).map id ++ tail) (0, (c : ℤ)) =
        (decide ((c₁ : ℤ) ≤ c) ^^ decide ((-1 : ℤ) ≤ c)) := fun c hcS1 ↦ by
    rw [pathLeftRayCross_walk_append id hc0 hc1 w₀]; simp only [id_eq]
    rw [pathLeftRayCross_false_of_edge (fun p p' hp hp' ↦ by
      rw [List.map_id, hw₀] at hp hp'
      obtain ⟨y₁, hy₁S0, rfl⟩ := hmem₀ p hp; obtain ⟨y₂, hy₂S0, rfl⟩ := hmem₀ p' hp'
      simp only [leftRayCross, decide_eq_false_iff_not]; rintro ⟨h1, h2, h3⟩
      have := Int.natCast_nonneg (y₁.1 : ℕ); have := Int.natCast_nonneg (y₂.1 : ℕ)
      rcases h3 with ⟨hy1, _⟩ | ⟨hy2, _⟩
      · have hy1' : y₁ = (0, c) := finProd_eq_of_int
          (Prod.ext (by simp only [Fin.val_zero, Nat.cast_zero]; omega) hy1)
        exact Finset.disjoint_left.mp hdisj hy₁S0 (hy1' ▸ hcS1)
      · have hy2' : y₂ = (0, c) := finProd_eq_of_int
          (Prod.ext (by simp only [Fin.val_zero, Nat.cast_zero]; omega) hy2)
        exact Finset.disjoint_left.mp hdisj hy₂S0 (hy2' ▸ hcS1)), Bool.false_xor]
    dsimp only [tail, pts]; simp only [Fin.val_zero, Nat.cast_zero]
    repeat rw [pathLeftRayCross_orthPoly_cons (by simp)]
    rw [pathLeftRayCross_orthSeg_horiz (p := (0, (c₁ : ℤ))) (q := (-1, (c₁ : ℤ))) rfl,
      pathLeftRayCross_orthSeg_vert (p := (-1, (c₁ : ℤ))) (q := (-1, -1)) rfl (by omega),
      pathLeftRayCross_orthSeg_horiz (p := (-1, -1)) (q := (4, -1)) rfl,
      pathLeftRayCross_orthSeg_all (p := (4, -1)) (q := (4, (c₀ : ℤ))) (Or.inl rfl)
        (fun z h1 _ _ _ ↦ by simp at h1; omega),
      pathLeftRayCross_orthSeg_horiz (p := (4, (c₀ : ℤ))) (q := (3, (c₀ : ℤ))) rfl]
    simp [orthPoly, pathLeftRayCross]
  refine not_connected_of_walk_tail hdisj id (fun h ↦ h) (fun h ↦ h)
    (fun _ _ h ↦ finProd_eq_of_int h) hc0 hc1 w₀ tail (isChain8_orthPoly _ _ horth)
    (chain8Last_orthPoly _ _ horth) (fun z hz x hx heq ↦ by
      have := Int.natCast_nonneg (x.1 : ℕ); have := Int.natCast_nonneg (x.2 : ℕ)
      have := x.1.isLt
      simp only [id_eq] at heq; subst heq
      obtain ⟨u, v, huv, hmem, hseg⟩ := mem_orthPoly horth hz
      have hb := mem_orthSeg_tail huv hseg
      simp only [pts, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;>
        simp only [le_max_iff, min_le_iff] at hb
      · have hx' : x = (0, c₁) := Prod.ext
          (Fin.ext (by simp only [Fin.val_zero]; omega)) (Fin.ext (by dsimp only; omega))
        exact Finset.disjoint_left.mp hdisj hc1 (hx' ▸ hx)
      · omega
      · omega
      · omega
      · have hx' : x = (3, c₀) := Prod.ext
          (Fin.ext (by change (x.1 : ℕ) = 3; omega)) (Fin.ext (by dsimp only; omega))
        exact Finset.disjoint_left.mp hdisj hc0 (hx' ▸ hx))
    ha hb (by
      dsimp only; simp only [id_eq, Fin.val_zero, Nat.cast_zero]
      rw [hfront a ha, hfront b hb]
      have h1 : ¬ ((c₁ : ℤ) ≤ (a : ℤ)) := by omega
      have h2 : (c₁ : ℤ) ≤ (b : ℤ) := by omega
      have h3 : (-1 : ℤ) ≤ (a : ℤ) := by omega
      have h4 : (-1 : ℤ) ≤ (b : ℤ) := by omega
      simp [h1, h2, h3, h4]) hconn1
private lemma grid_no_crossing_col0_arc {n : ℕ} {A B : Finset (Fin 4 × Fin (n + 1))}
    (hdisj : Disjoint A B) (h00 : (0, 0) ∈ A)
    {r_bot : Fin 4} (hr_bot : (r_bot : ℕ) = 2 ∨ (r_bot : ℕ) = 3) (hbot : (r_bot, 0) ∈ A)
    {r_in : Fin 4} (hr_in : (r_in : ℕ) = 1 ∨ ((r_in : ℕ) = 2 ∧ (r_bot : ℕ) = 3))
    (hin : (r_in, 0) ∈ B) {q_out : Fin 4 × Fin (n + 1)} (houtB : q_out ∈ B)
    (hq_out : q_out = (0, Fin.last n) ∨ (q_out = (3, 0) ∧ (r_bot : ℕ) = 2)) :
    ¬ (GridConn A ∧ GridConn B) := by
  rintro ⟨hconnA, hconnB⟩; obtain ⟨wA⟩ := hconnA ⟨(0, 0), h00⟩ ⟨(r_bot, 0), hbot⟩
  obtain ⟨p₀, restA, hwA, hp₀, _, _, hmemA⟩ := walkToZ2List_props wA
  dsimp only at hp₀; rw [hp₀] at hwA hmemA
  let phi : ℤ × ℤ → ℤ × ℤ := fun p ↦ (-p.2, -p.1)
  have hphi_s : ∀ {x y : ℤ × ℤ}, IsStep8 x y → IsStep8 (phi x) (phi y) := fun {x y} h ↦
    ⟨by have := h.2; dsimp only [phi]; omega, by have := h.1; dsimp only [phi]; omega⟩
  let pts : List (ℤ × ℤ) := [(1, -(r_bot : ℤ)), (1, 0), (0, 0)]
  let tail := orthPoly (0, -(r_bot : ℤ)) pts
  have horth : IsOrthPts (0, -(r_bot : ℤ)) pts := by simp [pts, IsOrthPts]
  have := Int.natCast_nonneg (r_bot : ℕ)
  have htail_false : ∀ q : ℤ × ℤ, q.1 ≤ 0 →
      pathLeftRayCross (phi ((r_bot : ℤ), 0) :: tail) q = false := fun q hq ↦ by
    dsimp only [phi, tail, pts]; rw [neg_zero]
    repeat rw [pathLeftRayCross_orthPoly_cons (by simp)]
    rw [pathLeftRayCross_orthSeg_horiz (p := (0, -(r_bot : ℤ))) (q := (1, -(r_bot : ℤ))) rfl,
      pathLeftRayCross_orthSeg_all (p := (1, -(r_bot : ℤ))) (q := (1, 0)) (Or.inl rfl)
        (fun z h1 _ _ _ ↦ by simp at h1; omega),
      pathLeftRayCross_orthSeg_horiz (p := (1, 0)) (q := (0, 0)) rfl]
    simp [orthPoly, pathLeftRayCross]
  have hpar : ∀ y₀ : ℤ, pathLeftRayCross ((walkToZ2List wA).map phi) (0, y₀) =
      (decide ((0 : ℤ) ≤ y₀) ^^ decide ((-(r_bot : ℤ)) ≤ y₀)) := fun y₀ ↦ by
    simpa [phi] using pathLeftRayCross_map_parity_of_le phi hphi_s h00 hbot wA 0 y₀
      (fun u hu ↦ by rw [hwA] at hu; obtain ⟨y, _, rfl⟩ := hmemA u hu
                     simp only [phi, neg_nonpos]; exact Int.natCast_nonneg _)
  have hA : pathLeftRayCross ((walkToZ2List wA).map phi ++ tail) (phi ((r_in : ℤ), 0)) = true := by
    rw [pathLeftRayCross_walk_append phi h00 hbot wA]
    dsimp only; simp only [Fin.val_zero, Nat.cast_zero]
    rw [htail_false _ (by dsimp only [phi]; simp), Bool.xor_false]
    dsimp only [phi]; rw [neg_zero, hpar]
    rcases hr_in with hr1 | ⟨hr2, hr3⟩ <;> rcases hr_bot with hb2 | hb3
    · simp [hr1, hb2]
    · simp [hr1, hb3]
    · simp [hr2, hr3]
    · simp [hr2, hr3]
  have hB : pathLeftRayCross ((walkToZ2List wA).map phi ++ tail)
      (phi ((q_out.1 : ℤ), (q_out.2 : ℤ))) = false := by
    have := Int.natCast_nonneg (q_out.2 : ℕ)
    rw [pathLeftRayCross_walk_append phi h00 hbot wA]
    dsimp only; simp only [Fin.val_zero, Nat.cast_zero]
    rw [htail_false _ (by dsimp only [phi]; simp only [neg_nonpos]; exact Int.natCast_nonneg _),
      Bool.xor_false]
    rcases hq_out with rfl | ⟨rfl, hb2⟩
    · refine pathLeftRayCross_false_of_all fun z hz hle ↦ ?_
      rcases hle with ⟨hx, hy⟩; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      rw [hwA] at hw; obtain ⟨y, hyA, rfl⟩ := hmemA w hw
      have := Int.natCast_nonneg (y.1 : ℕ); have := y.2.isLt
      simp only [phi, Fin.val_zero, Nat.cast_zero, Fin.val_last] at hx hy
      have hy' : y = (0, Fin.last n) := Prod.ext (Fin.ext (by simp only [Fin.val_zero]; omega))
        (Fin.ext (by simp only [Fin.val_last]; omega))
      exact Finset.disjoint_left.mp hdisj hyA (hy' ▸ houtB)
    · dsimp only [phi]; simp only [Fin.val_zero, Nat.cast_zero, neg_zero]
      rw [hpar]; simp [hb2]
  refine not_connected_of_walk_tail hdisj phi hphi_s
    (fun h ↦ h.symm.imp (fun h2 ↦ by simp [phi, h2]) (fun h1 ↦ by simp [phi, h1]))
    (fun x y h ↦ by simp only [phi, Prod.mk.injEq, neg_inj, Nat.cast_inj] at h
                    exact Prod.ext (Fin.ext h.2) (Fin.ext h.1))
    h00 hbot wA tail
    (by simp only [phi, Fin.val_zero, Nat.cast_zero, neg_zero]
        exact isChain8_orthPoly _ _ horth)
    (by simp only [phi, Fin.val_zero, Nat.cast_zero, neg_zero]
        exact chain8Last_orthPoly _ _ horth)
    (fun z hz x hx heq ↦ by
      have := Int.natCast_nonneg (x.1 : ℕ); have := Int.natCast_nonneg (x.2 : ℕ)
      dsimp only [phi] at heq; subst heq
      obtain ⟨u, v, huv, hmem, hseg⟩ := mem_orthPoly horth hz
      have hb := mem_orthSeg_tail huv hseg
      simp only [pts, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
        List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;>
        simp only [le_max_iff, min_le_iff] at hb
      · have hx' : x = (r_bot, 0) := Prod.ext
          (Fin.ext (by dsimp only; omega)) (Fin.ext (by simp only [Fin.val_zero]; omega))
        exact Finset.disjoint_left.mp hdisj hbot (hx' ▸ hx)
      · omega
      · have hx' : x = (0, 0) := Prod.ext
          (Fin.ext (by simp only [Fin.val_zero]; omega))
          (Fin.ext (by simp only [Fin.val_zero]; omega))
        exact Finset.disjoint_left.mp hdisj h00 (hx' ▸ hx))
    hin houtB (by
      dsimp only; simp only [Fin.val_zero, Nat.cast_zero]; rw [hA, hB]; decide) hconnB
private lemma grid_no_crossing_checkerboard {n t : ℕ} (ht : t + 1 ≤ n)
    {S₀ S₁ : Finset (Fin 4 × Fin (n + 1))} (hdisj : Disjoint S₀ S₁) (hconn0 : GridConn S₀)
    (r : Fin 4) (hr : (r : ℕ) + 1 < 4)
    (h00 : (r, ⟨t, by omega⟩) ∈ S₀) (h11 : (⟨(r : ℕ) + 1, hr⟩, ⟨t + 1, by omega⟩) ∈ S₀)
    (h10 : (⟨(r : ℕ) + 1, hr⟩, ⟨t, by omega⟩) ∈ S₁) (h01 : (r, ⟨t + 1, by omega⟩) ∈ S₁) :
    ¬ GridConn S₁ := by
  intro hconn1
  obtain ⟨w₀⟩ := hconn0 ⟨(⟨(r : ℕ) + 1, hr⟩, ⟨t + 1, by omega⟩), h11⟩ ⟨(r, ⟨t, by omega⟩), h00⟩
  let phi : ℤ × ℤ → ℤ × ℤ := fun p ↦ (p.2, -p.1)
  have hphi_s : ∀ {x y : ℤ × ℤ}, IsStep8 x y → IsStep8 (phi x) (phi y) :=
    fun {x y} h ↦ ⟨h.2, by have := h.1; dsimp only [phi]; omega⟩
  let tail : List (ℤ × ℤ) := [((t : ℤ) + 1, -((r : ℕ) + 1 : ℤ))]
  let A : ℤ × ℤ := ((t : ℤ), -((r : ℕ) + 1 : ℤ))
  let B : ℤ × ℤ := ((t : ℤ) + 1, -(r : ℤ))
  let f : {u // u ∈ S₀} → Bool := fun u ↦ decide ((u.1.2 : ℕ) ≤ t ∧ u.1.1 = r)
  have htele : ∀ {a b : {u // u ∈ S₀}}
      (p : ((rectGridGraph 4 (n + 1)).induce (S₀ : Set _)).Walk a b),
      (pathLeftRayCross ((walkToZ2List p).map phi) A ^^
        pathLeftRayCross ((walkToZ2List p).map phi) B) = (f a ^^ f b) := by
    intro a b p; induction p with
    | nil => simp [walkToZ2List, pathLeftRayCross]
    | @cons u v w hadj q ih =>
      have hstep :
          (leftRayCross (phi ((u.1.1 : ℤ), (u.1.2 : ℤ)), phi ((v.1.1 : ℤ), (v.1.2 : ℤ))) A ^^
           leftRayCross (phi ((u.1.1 : ℤ), (u.1.2 : ℤ)), phi ((v.1.1 : ℤ), (v.1.2 : ℤ))) B) =
          (f u ^^ f v) := by
        have hadj' : (rectGridGraph 4 (n + 1)).Adj u.1 v.1 := hadj
        rw [rectGridGraph_adj_iff] at hadj'
        have hu_ne01 : u.1 ≠ (r, ⟨t + 1, by omega⟩) :=
          fun h ↦ Finset.disjoint_left.mp hdisj (h ▸ u.2) h01
        have hv_ne01 : v.1 ≠ (r, ⟨t + 1, by omega⟩) :=
          fun h ↦ Finset.disjoint_left.mp hdisj (h ▸ v.2) h01
        rcases u with ⟨⟨ui, uj⟩, huS⟩; rcases v with ⟨⟨vi, vj⟩, hvS⟩
        dsimp only [phi, f, A, B, leftRayCross] at hadj' hu_ne01 hv_ne01 ⊢
        rcases hadj' with ⟨hr_eq, hc | hc⟩ | ⟨hc_eq, hr_step | hr_step⟩
        · subst hr_eq
          have hnot : ¬ (ui = r ∧ (uj : ℕ) = t) := by
            rintro ⟨rfl, hcu⟩; apply hv_ne01; ext
            · rfl
            · dsimp only; omega
          by_cases hru : ui = r
          · subst hru; simp at hnot; by_cases h1 : (uj : ℕ) ≤ t <;>
              by_cases h2 : (vj : ℕ) ≤ t <;> simp [h1, h2] <;> omega
          · have hru' : (ui : ℕ) ≠ (r : ℕ) := fun h ↦ hru (Fin.ext h)
            simp [hru, hru']
        · subst hr_eq
          have hnot : ¬ (ui = r ∧ (vj : ℕ) = t) := by
            rintro ⟨rfl, hcv⟩; apply hu_ne01; ext
            · rfl
            · dsimp only; omega
          by_cases hru : ui = r
          · subst hru; simp at hnot; by_cases h1 : (uj : ℕ) ≤ t <;>
              by_cases h2 : (vj : ℕ) ≤ t <;> simp [h1, h2] <;> omega
          · have hru' : (ui : ℕ) ≠ (r : ℕ) := fun h ↦ hru (Fin.ext h)
            simp [hru, hru']
        · subst hc_eq
          have hnot : (vi : ℕ) ≠ (r : ℕ) ∨ (uj : ℕ) ≠ t + 1 := by
            by_contra h; rw [not_or, not_ne_iff, not_ne_iff] at h
            exact hv_ne01 (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
          congr 1 <;> rw [decide_eq_decide, Fin.ext_iff] <;> omega
        · subst hc_eq
          have hnot : (ui : ℕ) ≠ (r : ℕ) ∨ (uj : ℕ) ≠ t + 1 := by
            by_contra h; rw [not_or, not_ne_iff, not_ne_iff] at h
            exact hu_ne01 (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
          rw [Bool.xor_comm (decide ((uj : ℕ) ≤ t ∧ ui = r))]
          congr 1 <;> rw [decide_eq_decide, Fin.ext_iff] <;> omega
      cases q with
      | nil =>
        simp only [walkToZ2List, List.map_cons, List.map_nil, pathLeftRayCross, Bool.xor_false]
        exact hstep
      | cons hadj2 q2 =>
        simp only [walkToZ2List, List.map_cons, pathLeftRayCross] at ih ⊢
        rw [bool_xor4, hstep, ih]; exact bool_xor_cancel _ _ _
  have hwalk_xor := htele w₀
  have htail_A : pathLeftRayCross (phi ((r : ℤ), (t : ℤ)) :: tail) A = false := by
    simp only [phi, tail, A, pathLeftRayCross, leftRayCross,
      Bool.xor_false, decide_eq_false_iff_not]; omega
  have htail_B : pathLeftRayCross (phi ((r : ℤ), (t : ℤ)) :: tail) B = false := by
    simp only [phi, tail, B, pathLeftRayCross, leftRayCross,
      Bool.xor_false, decide_eq_false_iff_not]; omega
  have hdiff : pathLeftRayCross ((walkToZ2List w₀).map phi ++ tail)
      (phi ((((⟨(r : ℕ) + 1, hr⟩ : Fin 4) : ℤ), (t : ℤ)))) ≠
      pathLeftRayCross ((walkToZ2List w₀).map phi ++ tail) (phi ((r : ℤ), (t + 1 : ℤ))) := by
    rw [pathLeftRayCross_walk_append phi h11 h00 w₀, pathLeftRayCross_walk_append phi h11 h00 w₀]
    change (pathLeftRayCross ((walkToZ2List w₀).map phi) A ^^
        pathLeftRayCross (phi ((r : ℤ), (t : ℤ)) :: tail) A) ≠
      (pathLeftRayCross ((walkToZ2List w₀).map phi) B ^^
        pathLeftRayCross (phi ((r : ℤ), (t : ℤ)) :: tail) B)
    rw [htail_A, htail_B, Bool.xor_false, Bool.xor_false]
    have hfa : f ⟨(⟨(r : ℕ) + 1, hr⟩, ⟨t + 1, by omega⟩), h11⟩ = false := by
      simp [f, Fin.ext_iff]
    have hfb : f ⟨(r, ⟨t, by omega⟩), h00⟩ = true := by simp [f]
    rw [hfa, hfb, Bool.false_xor] at hwalk_xor
    cases h1 : pathLeftRayCross ((walkToZ2List w₀).map phi) A <;>
      cases h2 : pathLeftRayCross ((walkToZ2List w₀).map phi) B <;> simp_all
  refine not_connected_of_walk_tail hdisj phi hphi_s
    (fun h ↦ h.symm.imp (fun h2' ↦ by simp [phi, h2']) (fun h1' ↦ by simp [phi, h1']))
    (fun x y h ↦ by simp only [phi, Prod.mk.injEq, neg_inj, Nat.cast_inj] at h
                    exact Prod.ext (Fin.ext h.2) (Fin.ext h.1))
    h11 h00 w₀ tail
    (by simp [tail, phi, IsChain8, IsStep8])
    (by simp [tail, phi, chain8Last])
    (fun z hz x hx heq ↦ by
      simp only [tail, List.mem_singleton] at hz; subst hz
      simp only [phi, Prod.mk.injEq, neg_inj] at heq
      exact Finset.disjoint_left.mp hdisj h11
        ((Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)) :
          x = (⟨(r : ℕ) + 1, hr⟩, ⟨t + 1, by omega⟩)) ▸ hx))
    h10 h01 hdiff hconn1
private lemma grid_no_crossing_diag_cap {n t : ℕ} (ht : t + 1 ≤ n)
    {S₀ S₁ : Finset (Fin 4 × Fin (n + 1))} (hdisj : Disjoint S₀ S₁)
    (h0t : (0, ⟨t, by omega⟩) ∈ S₀) (h2t : (2, ⟨t, by omega⟩) ∈ S₀)
    (h0t1 : (0, ⟨t + 1, by omega⟩) ∈ S₀) (h1t1 : (1, ⟨t + 1, by omega⟩) ∈ S₀)
    (hreach0 : ∀ (ha' : (0, ⟨t, by omega⟩) ∈ S₀) (hb' : (2, ⟨t, by omega⟩) ∈ S₀),
      ∃ w : ((rectGridGraph 4 (n + 1)).induce (S₀ : Set _)).Walk
        ⟨(0, ⟨t, by omega⟩), ha'⟩ ⟨(2, ⟨t, by omega⟩), hb'⟩, ∀ z ∈ walkToZ2List w, z.2 ≤ (t : ℤ))
    (h1t : (1, ⟨t, by omega⟩) ∈ S₁) (h3t : (3, ⟨t, by omega⟩) ∈ S₁) : ¬ GridConn S₁ := by
  intro hconn1; obtain ⟨w₀, hw₀_le⟩ := hreach0 h0t h2t
  let sw : ℤ × ℤ → ℤ × ℤ := fun p ↦ (p.2, p.1)
  have hsw_s : ∀ {x y : ℤ × ℤ}, IsStep8 x y → IsStep8 (sw x) (sw y) := fun h ↦ ⟨h.2, h.1⟩
  let tail : List (ℤ × ℤ) := [((t + 1 : ℤ), 1), ((t + 1 : ℤ), 0), ((t : ℤ), 0)]
  have hA : pathLeftRayCross ((walkToZ2List w₀).map sw ++ tail) (sw (1, (t : ℤ))) = true := by
    rw [pathLeftRayCross_walk_append sw h0t h2t w₀,
      pathLeftRayCross_map_parity_of_le sw hsw_s h0t h2t w₀ (t : ℤ) 1 hw₀_le]
    simp [sw, tail, pathLeftRayCross, leftRayCross]
  have hB : pathLeftRayCross ((walkToZ2List w₀).map sw ++ tail) (sw (3, (t : ℤ))) = false := by
    rw [pathLeftRayCross_walk_append sw h0t h2t w₀,
      pathLeftRayCross_map_parity_of_le sw hsw_s h0t h2t w₀ (t : ℤ) 3 hw₀_le,
      pathLeftRayCross_false_of_all fun z hz hle ↦ by
        rcases hle with ⟨_, hy⟩
        simp only [sw, tail, List.mem_cons, List.not_mem_nil, or_false] at hz hy
        rcases hz with rfl | rfl | rfl | rfl <;> (dsimp only at hy; omega)]
    simp [sw]
  refine not_connected_of_walk_tail hdisj sw hsw_s
    (fun h ↦ h.symm.imp (fun h2' ↦ by simp [sw, h2']) (fun h1' ↦ by simp [sw, h1']))
    (fun x y h ↦ by simp only [sw, Prod.mk.injEq, Nat.cast_inj] at h
                    exact Prod.ext (Fin.ext h.2) (Fin.ext h.1))
    h0t h2t w₀ tail (by simp [tail, sw, IsChain8, IsStep8]) rfl (fun z hz x hx heq ↦ by
      simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · simp only [sw, Prod.mk.injEq] at heq
        exact Finset.disjoint_left.mp hdisj h1t1
          ((Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)) :
            x = (1, ⟨t + 1, by omega⟩)) ▸ hx)
      · simp only [sw, Prod.mk.injEq] at heq
        exact Finset.disjoint_left.mp hdisj h0t1
          ((Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)) :
            x = (0, ⟨t + 1, by omega⟩)) ▸ hx)
      · simp only [sw, Prod.mk.injEq, Nat.cast_inj] at heq
        exact Finset.disjoint_left.mp hdisj h0t
          ((Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)) :
            x = (0, ⟨t, by omega⟩)) ▸ hx))
    h1t h3t
    (by change pathLeftRayCross _ (sw (1, (t : ℤ))) ≠ pathLeftRayCross _ (sw (3, (t : ℤ)))
        rw [hA, hB]; decide) hconn1
private lemma stipulatedGraham_row0_mono {n : ℕ} {M : Matrix (Fin 4) (Fin (n + 1)) (Fin 2)}
    (hM : IsStipulatedGrahamMatrix M) {j₁ j₂ : Fin (n + 1)} (hj : j₁ ≤ j₂)
    (h1 : M 0 j₁ = 1) : M 0 j₂ = 1 := by
  by_contra hnot1; have h0 : M 0 j₂ = 0 := (fin2_zero_or_one (M 0 j₂)).resolve_right hnot1
  obtain ⟨⟨hcs, hconn0, hconn1⟩, hbot, _⟩ := hM
  have h3 : (Fin.last 3 : Fin 4) = 3 := rfl
  have hj2_half : 2 * (j₂ : ℕ) < n + 1 := by
    by_contra hge; have hcomp := hcs 0 j₂; simp only [Fin.rev_zero] at hcomp
    rw [h3, hbot j₂.rev (by simp; omega), h0] at hcomp; revert hcomp; decide
  have hj1_lt_j2 : (j₁ : ℕ) < (j₂ : ℕ) :=
    (Nat.eq_or_lt_of_le (hj : (j₁ : ℕ) ≤ (j₂ : ℕ))).resolve_left fun heq ↦ by
      cases Fin.ext heq; rw [h1] at h0; revert h0; decide
  have hm0_n : M 0 (Fin.last n) = 1 := by
    have hcomp := hcs 0 (Fin.last n); have hrevn : (Fin.last n).rev = 0 := by ext; simp
    simp only [Fin.rev_zero] at hcomp; rw [h3, hrevn, hbot 0 (by simp)] at hcomp; simpa using hcomp
  have := j₁.isLt; have := j₂.isLt
  exact grid_no_crossing_bottom_to_top (disjoint_zeroCells_oneCells M)
    (mem_zeroCells.mpr (hbot j₁ (by omega))) (mem_zeroCells.mpr h0)
    (mem_oneCells.mpr h1) (mem_oneCells.mpr hm0_n) hj1_lt_j2 (by simp only; omega) ⟨hconn0, hconn1⟩
private lemma exists_stateCol_of_bottom_zero (c : Fin 4 → Fin 2) (hc3 : c 3 = 0) :
    ∃ s : Fin 9, stateCol s = c := by
  have hfin : ∀ c0 c1 c2 : Fin 2, ∃ s : Fin 9, stateCol s = ![c0, c1, c2, 0] := by decide
  obtain ⟨s, hs⟩ := hfin (c 0) (c 1) (c 2); exact ⟨s, by rw [hs]; ext i; fin_cases i <;> simp [hc3]⟩
private lemma stipulatedGraham_col0_start_state {n : ℕ} {M : Matrix (Fin 4) (Fin (n + 1)) (Fin 2)}
    (hM : IsStipulatedGrahamMatrix M) :
    ∃ s : Fin 9, isStartState s ∧ stateCol s = colOfMatrix M 0 := by
  obtain ⟨⟨hcs, hconn0, hconn1⟩, hbot, hmaj⟩ := hM
  have hm30 : M 3 0 = 0 := hbot 0 (by simp)
  have hm0n : M 0 (Fin.last n) = 1 := by
    have h := hcs 0 (Fin.last n); have hrevn : (Fin.last n).rev = 0 := by ext; simp
    have h3 : (Fin.last 3 : Fin 4) = 3 := rfl
    simp only [Fin.rev_zero] at h; rw [h3, hrevn, hm30] at h; simpa using h
  have hdisj := disjoint_zeroCells_oneCells M
  have mk_start : ∀ s : Fin 9, isStartState s → stateCol s = ![M 0 0, M 1 0, M 2 0, 0] →
      ∃ s : Fin 9, isStartState s ∧ stateCol s = colOfMatrix M 0 := fun s hs hsc ↦
    ⟨s, hs, by rw [hsc]; ext i; fin_cases i <;> simp [hm30]⟩
  rcases fin2_zero_or_one (M 0 0) with h0 | h0 <;> rcases fin2_zero_or_one (M 1 0) with h1 | h1 <;>
    rcases fin2_zero_or_one (M 2 0) with h2 | h2
  · exact mk_start 0 (by decide) (by ext i; fin_cases i <;> rw [h0, h1, h2] <;> decide)
  · exact False.elim (grid_no_crossing_col0_arc hdisj (mem_zeroCells.mpr h0) (r_bot := 3)
      (Or.inr rfl) (mem_zeroCells.mpr hm30) (r_in := 2) (Or.inr ⟨rfl, rfl⟩)
      (mem_oneCells.mpr h2) (mem_oneCells.mpr hm0n) (Or.inl rfl) ⟨hconn0, hconn1⟩)
  · exact False.elim (grid_no_crossing_col0_arc hdisj (mem_zeroCells.mpr h0) (r_bot := 3)
      (Or.inr rfl) (mem_zeroCells.mpr hm30) (r_in := 1) (Or.inl rfl)
      (mem_oneCells.mpr h1) (mem_oneCells.mpr hm0n) (Or.inl rfl) ⟨hconn0, hconn1⟩)
  · exact False.elim (grid_no_crossing_col0_arc hdisj (mem_zeroCells.mpr h0) (r_bot := 3)
      (Or.inr rfl) (mem_zeroCells.mpr hm30) (r_in := 1) (Or.inl rfl)
      (mem_oneCells.mpr h1) (mem_oneCells.mpr hm0n) (Or.inl rfl) ⟨hconn0, hconn1⟩)
  · exact mk_start 4 (by decide) (by ext i; fin_cases i <;> rw [h0, h1, h2] <;> decide)
  · exact False.elim (grid_no_crossing_col0_arc hdisj.symm (mem_oneCells.mpr h0) (r_bot := 2)
      (Or.inl rfl) (mem_oneCells.mpr h2) (r_in := 1) (Or.inl rfl)
      (mem_zeroCells.mpr h1) (mem_zeroCells.mpr hm30) (Or.inr ⟨rfl, rfl⟩) ⟨hconn1, hconn0⟩)
  · exact mk_start 6 (by decide) (by ext i; fin_cases i <;> rw [h0, h1, h2] <;> decide)
  · exfalso
    have h0_set : Finset.univ.filter (fun i : Fin 4 ↦ M i 0 = 0) = {3} := by
      ext i; fin_cases i <;> simp [h0, h1, h2, hm30]
    have h1_set : Finset.univ.filter (fun i : Fin 4 ↦ M i 0 = 1) = {0, 1, 2} := by
      ext i; fin_cases i <;> simp [h0, h1, h2, hm30]
    have hm := hmaj 0 rfl; rw [h0_set, h1_set] at hm; revert hm; decide
private lemma no_col_split_cells {n t : ℕ} (ht : t + 1 ≤ n)
    {S : Finset (Fin 4 × Fin (n + 1))} (hconn : GridConn S)
    {uL uR : Fin 4 × Fin (n + 1)} (huL : uL ∈ S) (huR : uR ∈ S)
    (huL_le : (uL.2 : ℕ) ≤ t) (huR_gt : t < (uR.2 : ℕ))
    (hno_bridge : ∀ r : Fin 4, ¬ ((r, ⟨t, by omega⟩) ∈ S ∧ (r, ⟨t + 1, by omega⟩) ∈ S)) :
    False := by
  obtain ⟨w⟩ := hconn ⟨uL, huL⟩ ⟨uR, huR⟩
  have hcross : ∀ {a b : {u // u ∈ S}},
      ((rectGridGraph 4 (n + 1)).induce (S : Set _)).Walk a b →
      (a.1.2 : ℕ) ≤ t → t < (b.1.2 : ℕ) → False := by
    intro a b p; induction p with
    | nil => intro h1 h2; omega
    | @cons x y z hadj q ih =>
      intro hx hz; by_cases hy : (y.1.2 : ℕ) ≤ t; · exact ih hy hz
      · have hx_le : (x.1.2 : ℕ) ≤ t := hx
        have hy_gt : t < (y.1.2 : ℕ) := Nat.lt_of_not_ge hy
        rw [SimpleGraph.comap_adj] at hadj; change (rectGridGraph 4 (n + 1)).Adj x.1 y.1 at hadj
        rw [rectGridGraph_adj_iff] at hadj
        rcases hadj with ⟨hr, hc | hc⟩ | ⟨hc, _⟩
        · exact hno_bridge x.1.1
            ⟨(Prod.ext rfl (Fin.ext (by dsimp only; omega)) : x.1 = (x.1.1, ⟨t, by omega⟩)) ▸ x.2,
             (Prod.ext hr.symm (Fin.ext (by dsimp only; omega)) :
               y.1 = (x.1.1, ⟨t + 1, by omega⟩)) ▸ y.2⟩
        · omega
        · have hceq : (x.1.2 : ℕ) = (y.1.2 : ℕ) := congrArg Fin.val hc; omega
  exact hcross w huL_le huR_gt
private lemma prefix_walk_le_of_hom {n t : ℕ} (ht : t ≤ n)
    {S_L : Finset (Fin 4 × Fin (t + 1))} {S_M : Finset (Fin 4 × Fin (n + 1))}
    (g : (rectGridGraph 4 (t + 1)).induce (S_L : Set _) →g
      (rectGridGraph 4 (n + 1)).induce (S_M : Set _))
    (hg : ∀ x : {u // u ∈ S_L}, ((g x).1.2 : ℕ) = (x.1.2 : ℕ)) (hconn : GridConn S_L)
    {r_a r_b : Fin 4} (ha' : (r_a, ⟨t, by omega⟩) ∈ S_M) (hb' : (r_b, ⟨t, by omega⟩) ∈ S_M)
    (haL : (r_a, Fin.last t) ∈ S_L) (hbL : (r_b, Fin.last t) ∈ S_L)
    (hga : g ⟨(r_a, Fin.last t), haL⟩ = ⟨(r_a, ⟨t, by omega⟩), ha'⟩)
    (hgb : g ⟨(r_b, Fin.last t), hbL⟩ = ⟨(r_b, ⟨t, by omega⟩), hb'⟩) :
    ∃ w : ((rectGridGraph 4 (n + 1)).induce (S_M : Set _)).Walk
      ⟨(r_a, ⟨t, by omega⟩), ha'⟩ ⟨(r_b, ⟨t, by omega⟩), hb'⟩,
    ∀ z ∈ walkToZ2List w, z.2 ≤ (t : ℤ) := by
  obtain ⟨wL⟩ := hconn ⟨(r_a, Fin.last t), haL⟩ ⟨(r_b, Fin.last t), hbL⟩
  have hmap : ∀ {u v : {w // w ∈ S_L}}
      (p : ((rectGridGraph 4 (t + 1)).induce (S_L : Set _)).Walk u v),
      ∀ z ∈ walkToZ2List (p.map g), z.2 ≤ (t : ℤ) := by
    intro u v p; induction p with
    | @nil u =>
      intro z hz; simp only [SimpleGraph.Walk.map_nil, walkToZ2List, List.mem_singleton] at hz
      subst hz; dsimp only
      have h1 : ((g u).1.2 : ℕ) = (u.1.2 : ℕ) := hg u
      have h2 : (u.1.2 : ℕ) < t + 1 := u.1.2.isLt
      exact Int.ofNat_le.mpr (by omega)
    | @cons a b c _ q ih =>
      intro z hz; simp only [SimpleGraph.Walk.map_cons, walkToZ2List, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · dsimp only
        have h1 : ((g a).1.2 : ℕ) = (a.1.2 : ℕ) := hg a
        have h2 : (a.1.2 : ℕ) < t + 1 := a.1.2.isLt
        exact Int.ofNat_le.mpr (by omega)
      · exact ih z hz'
  refine ⟨(wL.map g).copy hga hgb, fun z hz ↦ ?_⟩
  rw [(by rintro _ _ _ _ p rfl rfl; rfl :
    ∀ {u₁ u₂ v₁ v₂ : {w // w ∈ S_M}}
      (p : ((rectGridGraph 4 (n + 1)).induce (S_M : Set _)).Walk u₁ v₁)
      (hu : u₁ = u₂) (hv : v₁ = v₂), walkToZ2List (p.copy hu hv) = walkToZ2List p)] at hz
  exact hmap wL z hz
private lemma prefix_entry_walk_le {n t : ℕ} (val : Fin 2) (ht : t ≤ n)
    {M : Matrix (Fin 4) (Fin (n + 1)) (Fin 2)}
    (hconn : GridConn (entrySet (prefixMatrix t ht M) val)) {r_a r_b : Fin 4}
    (ha' : (r_a, ⟨t, by omega⟩) ∈ entrySet M val) (hb' : (r_b, ⟨t, by omega⟩) ∈ entrySet M val) :
    ∃ w : ((rectGridGraph 4 (n + 1)).induce (entrySet M val : Set _)).Walk
      ⟨(r_a, ⟨t, by omega⟩), ha'⟩ ⟨(r_b, ⟨t, by omega⟩), hb'⟩,
    ∀ z ∈ walkToZ2List w, z.2 ≤ (t : ℤ) :=
  prefix_walk_le_of_hom ht (prefixEntryHom val ht M) (fun _ ↦ rfl) hconn ha' hb'
    (mem_entrySet.mpr (by simpa using mem_entrySet.mp ha'))
    (mem_entrySet.mpr (by simpa using mem_entrySet.mp hb')) (Subtype.ext rfl) (Subtype.ext rfl)
private abbrev validStepProp (s s₀ : Fin 9) : Prop :=
  (∃ s' : Fin 9, transferMatrixNat s s' = 1 ∧ ∀ i : Fin 4, stateCol s' i = stateCol s₀ i) ∨
  (stateCol s 0 = 1 ∧ stateCol s₀ 0 = 0) ∨
  (stateCol s 1 = 1 ∧ ∀ r : Fin 4, ¬ (stateCol s r = 1 ∧ stateCol s₀ r = 1)) ∨
  (stateCol s 2 = 1 ∧ ∀ r : Fin 4, ¬ (stateCol s r = 1 ∧ stateCol s₀ r = 1)) ∨
  (s = 3 ∧ stateCol s₀ = ![1, 0, 1, 0]) ∨
  (s = 6 ∧ stateCol s₀ = ![1, 0, 1, 0]) ∨
  (s = 7 ∧ (s₀ = 5 ∨ s₀ = 6)) ∨
  (s = 8 ∧ (s₀ = 4 ∨ s₀ = 6))

private lemma validStepProp_holds : ∀ s s₀ : Fin 9, validStepProp s s₀ := by
  intro s s₀; fin_cases s <;> fin_cases s₀ <;> dsimp only [validStepProp] <;> decide

private lemma stipulatedGraham_next_state {n t : ℕ} (ht : t + 1 ≤ n / 2)
    {M : Matrix (Fin 4) (Fin (n + 1)) (Fin 2)} (hM : IsStipulatedGrahamMatrix M)
    {s : Fin 9} (hinv : PrefixStateInv t (prefixMatrix t (by omega) M) s) :
    ∃ s' : Fin 9, transferMatrixNat s s' = 1 ∧ stateCol s' = colOfMatrix M ⟨t + 1, by omega⟩ := by
  have hm3 : colOfMatrix M ⟨t + 1, by omega⟩ 3 = 0 := hM.2.1 ⟨t + 1, by omega⟩ (by simp; omega)
  obtain ⟨s₀, hs₀⟩ := exists_stateCol_of_bottom_zero (colOfMatrix M ⟨t + 1, by omega⟩) hm3
  have hm0n : M 0 (Fin.last n) = 1 := by
    have hcomp := hM.1.1 0 (Fin.last n); have hrevn : (Fin.last n).rev = 0 := by ext; simp
    have h3 : (Fin.last 3 : Fin 4) = 3 := rfl
    simp only [Fin.rev_zero] at hcomp; rw [h3, hrevn, hM.2.1 0 (by simp)] at hcomp
    simpa using hcomp
  have hcol_t : ∀ i : Fin 4, M i ⟨t, by omega⟩ = stateCol s i := fun i ↦ congrFun hinv.1 i
  have hcol_t1 : ∀ i : Fin 4, M i ⟨t + 1, by omega⟩ = stateCol s₀ i := fun i ↦ congrFun hs₀.symm i
  have hmono0 : stateCol s 0 = 1 → stateCol s₀ 0 = 0 → False := fun h1 h0 ↦ by
    have hmono := stipulatedGraham_row0_mono hM (j₁ := ⟨t, by omega⟩) (j₂ := ⟨t + 1, by omega⟩)
      (Fin.le_def.mpr (by simp)) (by rw [hcol_t]; exact h1)
    rw [hcol_t1, h0] at hmono; revert hmono; decide
  have hsplit1 : ∀ r₁ : Fin 4, stateCol s r₁ = 1 →
      (∀ r : Fin 4, ¬ (stateCol s r = 1 ∧ stateCol s₀ r = 1)) → False := fun r₁ hr₁ hno ↦
    no_col_split_cells (t := t) (by omega) hM.1.2.2 (uL := (r₁, ⟨t, by omega⟩))
      (uR := (0, Fin.last n)) (mem_oneCells.mpr (by rw [hcol_t]; exact hr₁))
      (mem_oneCells.mpr hm0n) (by simp) (by simp; omega)
      (fun r ⟨h1, h2⟩ ↦ hno r ⟨by rw [← hcol_t]; exact mem_oneCells.mp h1,
        by rw [← hcol_t1]; exact mem_oneCells.mp h2⟩)
  rcases validStepProp_holds s s₀ with
    ⟨s', htr', hc'⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
    ⟨rfl, hs₀_eq⟩ | ⟨rfl, hs₀_eq⟩ | ⟨rfl, hs₀_or⟩ | ⟨rfl, hs₀_or⟩
  · exact ⟨s', htr', (funext hc').trans hs₀⟩
  · exact False.elim (hmono0 h1 h2)
  · exact False.elim (hsplit1 1 h1 h2)
  · exact False.elim (hsplit1 2 h1 h2)
  · exact False.elim (grid_no_crossing_checkerboard (n := n) (t := t) (by omega)
      (disjoint_zeroCells_oneCells M) hM.1.2.1 0 (by decide)
      (mem_zeroCells.mpr (by dsimp only; rw [hcol_t]; decide))
      (mem_zeroCells.mpr (by dsimp only; rw [hcol_t1, hs₀_eq]; decide))
      (mem_oneCells.mpr (by dsimp only; rw [hcol_t]; decide))
      (mem_oneCells.mpr (by dsimp only; rw [hcol_t1, hs₀_eq]; decide)) hM.1.2.2)
  · exact False.elim (grid_no_crossing_checkerboard (n := n) (t := t) (by omega)
      (disjoint_zeroCells_oneCells M).symm hM.1.2.2 1 (by decide)
      (mem_oneCells.mpr (by dsimp only; rw [hcol_t]; decide))
      (mem_oneCells.mpr (by dsimp only; rw [hcol_t1, hs₀_eq]; decide))
      (mem_zeroCells.mpr (by dsimp only; rw [hcol_t]; decide))
      (mem_zeroCells.mpr (by dsimp only; rw [hcol_t1, hs₀_eq]; decide)) hM.1.2.1)
  · rw [prefixStateInv_def] at hinv
    have hs₀_0 : stateCol s₀ 0 = 1 := by rcases hs₀_or with rfl | rfl <;> decide
    have hs₀_1 : stateCol s₀ 1 = 1 := by rcases hs₀_or with rfl | rfl <;> decide
    exact False.elim (grid_no_crossing_diag_cap (n := n) (t := t) (by omega)
      (disjoint_zeroCells_oneCells M).symm
      (mem_oneCells.mpr (by dsimp only; rw [hcol_t]; decide))
      (mem_oneCells.mpr (by dsimp only; rw [hcol_t]; decide))
      (mem_oneCells.mpr (by dsimp only; rw [hcol_t1, hs₀_0]))
      (mem_oneCells.mpr (by dsimp only; rw [hcol_t1, hs₀_1]))
      (prefix_entry_walk_le (n := n) (t := t) 1 (by omega) hinv.2.1)
      (mem_zeroCells.mpr (by dsimp only; rw [hcol_t]; decide))
      (mem_zeroCells.mpr (by dsimp only; rw [hcol_t]; decide)) hM.1.2.1)
  · rw [prefixStateInv_def] at hinv
    have hs₀_2 : stateCol s₀ 2 = 0 := by rcases hs₀_or with rfl | rfl <;> decide
    have hs₀_3 : stateCol s₀ 3 = 0 := by rcases hs₀_or with rfl | rfl <;> decide
    let flipIso := rectFlipVIso 4 (n + 1); let emb := flipIso.toEquiv.toEmbedding
    have h1c : GridConn ((oneCells M).map emb) := by
      have h1_orig := hM.1.2.2
      dsimp only [GridConn] at h1_orig ⊢
      rw [SimpleGraph.connected_iff_exists_forall_reachable] at h1_orig ⊢
      obtain ⟨u₀, hu₀⟩ := h1_orig
      let f : (rectGridGraph 4 (n + 1)).induce (oneCells M : Set _) →g
          (rectGridGraph 4 (n + 1)).induce ((oneCells M).map emb : Set _) :=
        { toFun := fun x ↦ ⟨flipIso x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩,
          map_rel' := fun hadj ↦ flipIso.map_rel_iff.mpr hadj }
      refine ⟨f u₀, fun ⟨v, hv⟩ ↦ ?_⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv; exact (hu₀ ⟨u, hu⟩).map f
    have hmap0 : ∀ r c (hc : c < n + 1), M r ⟨c, hc⟩ = 0 →
        flipIso (r, ⟨c, hc⟩) ∈ (zeroCells M).map emb :=
      fun r c hc hr ↦ Finset.mem_map.mpr ⟨(r, ⟨c, hc⟩), mem_zeroCells.mpr hr, rfl⟩
    have hmap1 : ∀ r c (hc : c < n + 1), M r ⟨c, hc⟩ = 1 →
        flipIso (r, ⟨c, hc⟩) ∈ (oneCells M).map emb :=
      fun r c hc hr ↦ Finset.mem_map.mpr ⟨(r, ⟨c, hc⟩), mem_oneCells.mpr hr, rfl⟩
    exact False.elim (grid_no_crossing_diag_cap (n := n) (t := t) (by omega)
      ((Finset.disjoint_map emb).mpr (disjoint_zeroCells_oneCells M))
      (hmap0 3 t (by omega) (by rw [hcol_t]; decide))
      (hmap0 1 t (by omega) (by rw [hcol_t]; decide))
      (hmap0 3 (t + 1) (by omega) (by rw [hcol_t1, hs₀_3]))
      (hmap0 2 (t + 1) (by omega) (by rw [hcol_t1, hs₀_2]))
      (fun ha' hb' ↦ by
        obtain ⟨p, hp⟩ := prefix_entry_walk_le (n := n) (t := t) (r_a := 3) (r_b := 1)
          0 (by omega) hinv.2.1
          (mem_zeroCells.mpr (by dsimp only; rw [hcol_t]; decide))
          (mem_zeroCells.mpr (by dsimp only; rw [hcol_t]; decide))
        let gFlip : (rectGridGraph 4 (n + 1)).induce (zeroCells M : Set _) →g
            (rectGridGraph 4 (n + 1)).induce ((zeroCells M).map emb : Set _) :=
          { toFun := fun x ↦ ⟨flipIso x.1, Finset.mem_map.mpr ⟨x.1, x.2, rfl⟩⟩,
            map_rel' := fun hadj ↦ flipIso.map_rel_iff.mpr hadj }
        have hga : gFlip ⟨(3, ⟨t, by omega⟩),
            mem_zeroCells.mpr (by dsimp only; rw [hcol_t]; decide)⟩ =
            ⟨(0, ⟨t, by omega⟩), ha'⟩ := Subtype.ext (by dsimp only [gFlip, flipIso]; simp)
        have hgb : gFlip ⟨(1, ⟨t, by omega⟩),
            mem_zeroCells.mpr (by dsimp only; rw [hcol_t]; decide)⟩ =
            ⟨(2, ⟨t, by omega⟩), hb'⟩ := Subtype.ext (by dsimp only [gFlip, flipIso]; simp)
        refine ⟨(p.map gFlip).copy hga hgb, fun z hz ↦ ?_⟩
        rw [(by rintro _ _ _ _ q rfl rfl; rfl :
          ∀ {u₁ u₂ v₁ v₂ : {w // w ∈ (zeroCells M).map emb}}
            (q : ((rectGridGraph 4 (n + 1)).induce ((zeroCells M).map emb : Set _)).Walk u₁ v₁)
            (hu : u₁ = u₂) (hv : v₁ = v₂), walkToZ2List (q.copy hu hv) = walkToZ2List q)] at hz
        have hmap_flip : ∀ {u v : {w // w ∈ zeroCells M}}
            (q : ((rectGridGraph 4 (n + 1)).induce (zeroCells M : Set _)).Walk u v),
            (∀ w ∈ walkToZ2List q, w.2 ≤ (t : ℤ)) →
            ∀ w ∈ walkToZ2List (q.map gFlip), w.2 ≤ (t : ℤ) := by
          intro u v q; induction q with
          | nil =>
            intro hq w hw
            simp only [SimpleGraph.Walk.map_nil, walkToZ2List, List.mem_singleton] at hw
            subst hw; have h0 := hq _ (List.mem_singleton.mpr rfl)
            dsimp only [gFlip, flipIso] at h0 ⊢; exact h0
          | @cons a b c _ q ih =>
            intro hq w hw
            simp only [SimpleGraph.Walk.map_cons, walkToZ2List, List.mem_cons] at hw
            rcases hw with rfl | hw'
            · have h0 := hq _ (List.mem_cons_self ..)
              dsimp only [gFlip, flipIso] at h0 ⊢; exact h0
            · exact ih (fun x hx ↦ hq x (List.mem_cons_of_mem _ hx)) w hw'
        exact hmap_flip p hp z hz)
      (hmap1 2 t (by omega) (by rw [hcol_t]; decide))
      (hmap1 0 t (by omega) (by rw [hcol_t]; decide)) h1c)

/-- Every stipulated $4 \times (n + 1)$ Graham matrix `M` is reconstructed by some valid accepting
automaton walk `w : Fin (n / 2 + 1) → Fin 9`. -/
theorem exists_validWalk_matrixOfWalk_eq {n : ℕ} {M : Matrix (Fin 4) (Fin (n + 1)) (Fin 2)}
    (hM : IsStipulatedGrahamMatrix M) :
    ∃ w : Fin (n / 2 + 1) → Fin 9, IsValidWalk n w ∧ matrixOfWalk n w = M := by
  have hbuild : ∀ (t : ℕ) (ht : t ≤ n / 2),
      ∃ w : Fin (t + 1) → Fin 9, isStartState (w 0) ∧ IsTransferWalk w ∧
        PrefixStateInv t (prefixMatrix t (by omega) M) (w (Fin.last t)) ∧
        ∀ j : Fin (t + 1), stateCol (w j) = colOfMatrix M ⟨(j : ℕ), by omega⟩ := by
    intro t; induction t with
    | zero =>
      intro _; obtain ⟨s₀, hstart, hcol⟩ := stipulatedGraham_col0_start_state hM
      refine ⟨fun _ ↦ s₀, hstart, fun i ↦ Fin.elim0 i, ?_, fun j ↦ by fin_cases j; exact hcol⟩
      rw [show prefixMatrix 0 (by omega) M =
        Matrix.of fun (i : Fin 4) (_ : Fin 1) ↦ stateCol s₀ i by
          refine Matrix.ext fun i j ↦ ?_; fin_cases j; exact (congrFun hcol i).symm]
      exact prefixStateInv_base hstart
    | succ t ih =>
      intro ht; obtain ⟨w₀, hstart, htr₀, hinv₀, hcols₀⟩ := ih (by omega)
      obtain ⟨s', hstep, hcol'⟩ := stipulatedGraham_next_state ht hM hinv₀
      let w : Fin (t + 2) → Fin 9 := fun j ↦ if h : (j : ℕ) < t + 1 then w₀ ⟨(j : ℕ), h⟩ else s'
      have hw_cast : ∀ j : Fin (t + 1), w j.castSucc = w₀ j := fun j ↦ by
        dsimp only [w]
        rw [dite_eq_left_of_eq_true (eq_true (Fin.val_castSucc j ▸ j.isLt))]
        exact congrArg w₀ (Fin.ext (Fin.val_castSucc j))
      have hw_last : w (Fin.last (t + 1)) = s' := by simp [w]
      refine ⟨w, hw_cast 0 ▸ hstart, fun j ↦ Fin.lastCases
        (by rw [Fin.succ_last, hw_last, hw_cast]; exact hstep)
        (fun j₀ ↦ by have hsc : (j₀.castSucc.succ : Fin (t + 2)) = j₀.succ.castSucc := rfl
                     rw [hw_cast, hsc, hw_cast]; exact htr₀ j₀) j, ?_, ?_⟩
      · rw [hw_last, prefixMatrix_succ (by omega), ← hcol']; exact prefixStateInv_step hinv₀ hstep
      · intro j; refine Fin.lastCases (by rw [hw_last]; exact hcol') (fun j₀ ↦ ?_) j
        rw [hw_cast]; exact hcols₀ j₀
  obtain ⟨w, hstart, hwalk, _, hcols⟩ := hbuild (n / 2) le_rfl
  have hmat : matrixOfWalk n w = M := by
    refine Matrix.ext fun i j ↦ ?_; by_cases hj : (j : ℕ) ≤ n / 2
    · rw [matrixOfWalk_apply_le w i j hj, congrFun (hcols ⟨(j : ℕ), Nat.lt_succ_of_le hj⟩) i,
        colOfMatrix_apply]
    · rw [matrixOfWalk_apply_gt w i j (Nat.lt_of_not_ge hj),
        congrFun (hcols ⟨n - (j : ℕ), by omega⟩) i.rev, colOfMatrix_apply,
        show (⟨n - (j : ℕ), by omega⟩ : Fin (n + 1)) = j.rev by ext; simp]
      exact (hM.1.1 i j).symm
  refine ⟨w, ⟨hstart, hwalk, ?_⟩, hmat⟩
  by_cases hev : Even (n + 1)
  · simp only [hev, ↓reduceIte]; rw [isEvenAcceptState_iff_ne_three]; intro hs3
    rcases hev with ⟨m, hm⟩; let k := n / 2
    have hlk : (⟨k, Nat.lt_succ_of_le le_rfl⟩ : Fin (n / 2 + 1)) = Fin.last (n / 2) := rfl
    have hcol_k : ∀ i : Fin 4, M i ⟨k, by omega⟩ = stateCol 3 i := fun i ↦ by
      rw [← hmat, matrixOfWalk_apply_le w i ⟨k, by omega⟩ le_rfl, hlk, hs3]
    have hcol_k1 : ∀ i : Fin 4, M i ⟨k + 1, by omega⟩ = 1 - stateCol 3 i.rev := fun i ↦ by
      rw [← hmat, matrixOfWalk_apply_gt w i ⟨k + 1, by omega⟩ (by dsimp only [k]; omega),
        show (⟨n - (k + 1), by omega⟩ : Fin (n / 2 + 1)) = Fin.last (n / 2) by
          ext; simp [k]; omega, hs3]
    exact no_col_split_cells (t := k) (by omega) hM.1.2.1 (uL := (0, ⟨k, by omega⟩))
      (uR := (1, ⟨k + 1, by omega⟩)) (mem_zeroCells.mpr (by dsimp only; rw [hcol_k]; decide))
      (mem_zeroCells.mpr (by dsimp only; rw [hcol_k1]; decide)) (by simp) (by simp)
      (fun r ⟨h1, h2⟩ ↦ by
        have h1' := mem_zeroCells.mp h1; have h2' := mem_zeroCells.mp h2
        rw [hcol_k] at h1'; rw [hcol_k1] at h2'; revert h1' h2'
        fin_cases r <;> simp only [Fin.isValue, Fin.zero_eta, Fin.rev_zero, Fin.reduceLast,
          stateCol_bottom] <;> decide)
  · simp only [hev, ↓reduceIte]; rw [← stateCol_complement_rev_iff_isGreenState]; intro i
    rw [Nat.even_add_one, not_not] at hev; rcases hev with ⟨m, hm⟩
    have hrev : (⟨n / 2, by omega⟩ : Fin (n + 1)).rev = ⟨n / 2, by omega⟩ := by ext; simp; omega
    have h1 : ∀ r, M r ⟨n / 2, by omega⟩ = stateCol (w (Fin.last (n / 2))) r := fun r ↦ by
      rw [← hmat, matrixOfWalk_apply_le w r ⟨n / 2, by omega⟩ le_rfl]; rfl
    have hc1 := hM.1.1 i ⟨n / 2, by omega⟩
    rw [hrev, h1, h1] at hc1; exact hc1

/-- For every $n \in \mathbb{N}$, the number of stipulated $4 \times (n + 1)$ Graham matrices equals
the number of valid accepting walks in the $9$-state automaton. -/
theorem stipulatedGrahamCount_succ_eq_card_validWalks (n : ℕ) :
    stipulatedGrahamCount (n + 1) = #(Finset.univ.filter (IsValidWalk n)) := by
  rw [stipulatedGrahamCount_def, Eq.comm]
  refine Finset.card_bij (fun (w : Fin (n / 2 + 1) → Fin 9) _ ↦ matrixOfWalk n w)
    (fun w hw ↦ mem_stipulatedGrahamMatrices.mpr
      (isStipulatedGrahamMatrix_matrixOfWalk (Finset.mem_filter.mp hw).2))
    (fun w₁ hw₁ w₂ hw₂ ↦ matrixOfWalk_injective_on_validWalk
      (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2)
    (fun M hM ↦ let ⟨w, hw, hmat⟩ :=
      exists_validWalk_matrixOfWalk_eq (mem_stipulatedGrahamMatrices.mp hM);
      ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩, hmat⟩)

/-- **Main Bijection Theorem**: for every $n \in \mathbb{N}$, the number of stipulated $4 \times n$
Graham matrices equals the walk count `fsmWalkCount n` of the $9$-state transfer automaton. -/
theorem stipulatedGrahamCount_eq_fsmWalkCount (n : ℕ) :
    stipulatedGrahamCount n = fsmWalkCount n := by
  cases n with
  | zero =>
    rw [fsmWalkCount_zero, stipulatedGrahamCount_def, Finset.card_eq_zero,
      Finset.eq_empty_iff_forall_notMem]
    intro M hM
    rw [mem_stipulatedGrahamMatrices, isStipulatedGrahamMatrix_def, isGrahamMatrix_def] at hM
    rcases hM.1.2.1.nonempty with ⟨⟨u, _⟩⟩; exact Fin.elim0 u.2
  | succ n =>
    exact (stipulatedGrahamCount_succ_eq_card_validWalks n).trans
      (fsmWalkCount_succ_eq_card_validWalks n).symm

end SurjectivityAndCounting
end Papers.arxiv_2510_16153
