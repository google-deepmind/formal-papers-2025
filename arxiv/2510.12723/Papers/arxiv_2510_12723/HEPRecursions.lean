module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Khanna, "Transition Matrices between
   Plethystic Bases of Polysymmetric Functions via Bijective Methods", arXiv:2510.12723v1,
   https://arxiv.org/abs/2510.12723. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12723.BarTableaux
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.TakeWhile

/-!
# Recursions Among the Plethystic Bases H, E, and P

Formalizes Section 3.1 (`ssec:HEP-rec`, `psymTM_draft7.tex`, lines 425-491) of `arXiv:2510.12723v1`
on `PSym R` under standard Lean axioms via bijections and sign-reversing involutions on single bar
tableaux:

- `sum_HGen_mul_EGen`: `∑_{k=0}^d H_k E_{d-k} = δ_{d, 0}` via a sign-reversing involution on
  `(k : Fin (d + 1)) × WBT k.1 × SBT (d - k.1)` moving the smaller/shorter top bar.
- `nsmul_HGen_eq_sum_HGen_mul_PGen`: `d • H_d = ∑_{i=1}^d H_{d-i} P_i` via the bar-insertion
  bijection with `MarkedWBT d`.
- `nsmul_EGen_eq_neg_sum_EGen_mul_PGen`: `d • E_d = -∑_{i=1}^d E_{d-i} P_i` via the bar-transfer
  sign-reversing involution whose fixed points biject with `MarkedSBT d`.
-/

public section

namespace Papers.arxiv_2510_12723

open Finset

/-! ### Generic Product-Fiber Coefficient Helper -/

private theorem prodFiber_pairwiseDisjoint {α β : Type*} {m₁ : α → MonoExp} {m₂ : β → MonoExp}
    {fib₁ : MonoExp → Finset α} {fib₂ : MonoExp → Finset β}
    (h₁ : ∀ a e, a ∈ fib₁ e ↔ m₁ a = e) (h₂ : ∀ b e, b ∈ fib₂ e ↔ m₂ b = e) (e : MonoExp) :
    (Finset.antidiagonal e : Set (MonoExp × MonoExp)).PairwiseDisjoint
      fun x ↦ fib₁ x.1 ×ˢ fib₂ x.2 :=
  fun _ _ _ _ hxy ↦ Finset.disjoint_left.mpr fun _ hx hy ↦ by
    rw [Finset.mem_product, h₁, h₂] at hx hy
    exact hxy (Prod.ext (hx.1.symm.trans hy.1) (hx.2.symm.trans hy.2))

private noncomputable def prodFiber {ι : Type*} (s : Finset ι) {α β : ι → Type*}
    (fib₁ : (i : ι) → MonoExp → Finset (α i)) (fib₂ : (i : ι) → MonoExp → Finset (β i))
    (m₁ : (i : ι) → α i → MonoExp) (m₂ : (i : ι) → β i → MonoExp)
    (h₁ : ∀ i a e, a ∈ fib₁ i e ↔ m₁ i a = e) (h₂ : ∀ i b e, b ∈ fib₂ i e ↔ m₂ i b = e)
    (e : MonoExp) : Finset (Σ i : ι, α i × β i) :=
  s.sigma fun i ↦ (Finset.antidiagonal e).disjiUnion
    (fun x ↦ fib₁ i x.1 ×ˢ fib₂ i x.2) (prodFiber_pairwiseDisjoint (h₁ i) (h₂ i) e)

private theorem mem_prodFiber_iff {ι : Type*} (s : Finset ι) {α β : ι → Type*}
    (fib₁ : (i : ι) → MonoExp → Finset (α i)) (fib₂ : (i : ι) → MonoExp → Finset (β i))
    (m₁ : (i : ι) → α i → MonoExp) (m₂ : (i : ι) → β i → MonoExp)
    (h₁ : ∀ i a e, a ∈ fib₁ i e ↔ m₁ i a = e) (h₂ : ∀ i b e, b ∈ fib₂ i e ↔ m₂ i b = e)
    {e : MonoExp} {p : Σ i : ι, α i × β i} :
    p ∈ prodFiber s fib₁ fib₂ m₁ m₂ h₁ h₂ e ↔ p.1 ∈ s ∧ m₁ p.1 p.2.1 + m₂ p.1 p.2.2 = e := by
  classical
  rw [prodFiber, Finset.mem_sigma]; refine and_congr_right fun _ ↦ ?_
  rw [Finset.mem_disjiUnion]; simp only [mem_antidiagonal, mem_product, h₁, h₂, Prod.exists]
  exact ⟨fun ⟨_, _, he, ha, hb⟩ ↦ by rw [← he, ← ha, ← hb], fun h ↦ ⟨_, _, h, rfl, rfl⟩⟩

private theorem coeff_sum_mul_eq_sum_prodFiber {R ι : Type*} [CommRing R]
    (s : Finset ι) (F G : ι → PSym R) {α β : ι → Type*}
    (fib₁ : (i : ι) → MonoExp → Finset (α i)) (fib₂ : (i : ι) → MonoExp → Finset (β i))
    (m₁ : (i : ι) → α i → MonoExp) (m₂ : (i : ι) → β i → MonoExp)
    (h₁ : ∀ i a e, a ∈ fib₁ i e ↔ m₁ i a = e) (h₂ : ∀ i b e, b ∈ fib₂ i e ↔ m₂ i b = e)
    (w₁ : (i : ι) → α i → R) (w₂ : (i : ι) → β i → R)
    (hF : ∀ i e, (F i).1.coeff e = ∑ a ∈ fib₁ i e, w₁ i a)
    (hG : ∀ i e, (G i).1.coeff e = ∑ b ∈ fib₂ i e, w₂ i b) (e : MonoExp) :
    (∑ i ∈ s, F i * G i).1.coeff e =
      ∑ p ∈ prodFiber s fib₁ fib₂ m₁ m₂ h₁ h₂ e, w₁ p.1 p.2.1 * w₂ p.1 p.2.2 := by
  classical
  rw [show (∑ i ∈ s, F i * G i).1 = ∑ i ∈ s, (F i * G i).1 from map_sum (PSym R).val _ s,
    map_sum (MvPowerSeries.coeff e), prodFiber, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Subalgebra.coe_mul, MvPowerSeries.coeff_mul, Finset.sum_disjiUnion]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show MvPowerSeries.coeff x.1 (F i : MvPowerSeries (ℕ+ × ℕ+) R) =
      ∑ a ∈ fib₁ i x.1, w₁ i a from hF i x.1,
    show MvPowerSeries.coeff x.2 (G i : MvPowerSeries (ℕ+ × ℕ+) R) =
      ∑ b ∈ fib₂ i x.2, w₂ i b from hG i x.2, Finset.sum_mul_sum, ← Finset.sum_product']

/-! ### Sorted List and Bar Helpers -/

private theorem sum_len_pos_of_mem {l : List Bar} {b : Bar} (hb : b ∈ l) :
    0 < (l.map Bar.lenNat).sum := by
  cases l with
  | nil => exact absurd hb List.not_mem_nil
  | cons x _ => rw [List.map_cons, List.sum_cons]; exact Nat.add_pos_left x.lenNat_pos _

private theorem getElem_append_head {α : Type*} (u v : List α) (hv : v ≠ [])
    (h : u.length < (u ++ v).length) : (u ++ v)[u.length]'h = v.head hv := by
  rw [List.getElem_append_right (Nat.le_refl _)]; simp [List.head_eq_getElem hv]

private theorem pairwise_take_getElem {α : Type*} {R : α → α → Prop} {l : List α}
    (hl : l.Pairwise R) {r : ℕ} (hr : r < l.length) : ∀ x ∈ l.take r, R x (l[r]'hr) := by
  intro x hx; rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
  have hjr : j < r := lt_of_lt_of_le (by simpa using hj) (Nat.min_le_left _ _)
  rw [List.getElem_take]; exact (List.pairwise_iff_getElem.mp hl) j r (lt_trans hjr hr) hr hjr

private theorem pairwise_getElem_drop_succ {α : Type*} {R : α → α → Prop} {l : List α}
    (hl : l.Pairwise R) {r : ℕ} (hr : r < l.length) : ∀ x ∈ l.drop (r + 1), R (l[r]'hr) x := by
  intro x hx; rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩; rw [List.getElem_drop]
  have hj' : r + 1 + j < l.length := by simp only [List.length_drop] at hj; omega
  exact (List.pairwise_iff_getElem.mp hl) r (r + 1 + j) hr hj' (by omega)

private theorem takeWhile_append_of_forall {α : Type*} (p : α → Bool) {l₁ l₂ : List α}
    (h₁ : ∀ x ∈ l₁, p x = true) (h₂ : ∀ x ∈ l₂, p x = false) : (l₁ ++ l₂).takeWhile p = l₁ := by
  induction l₁ with
  | nil => cases l₂ with | nil => rfl | cons y _ =>
    rw [List.nil_append, List.takeWhile_cons_of_neg (by simp [h₂ y List.mem_cons_self])]
  | cons x _ ih => rw [List.cons_append, List.takeWhile_cons_of_pos (h₁ x List.mem_cons_self),
      ih fun z hz ↦ h₁ z (List.mem_cons_of_mem x hz)]

private theorem dropWhile_append_of_forall {α : Type*} (p : α → Bool) {l₁ l₂ : List α}
    (h₁ : ∀ x ∈ l₁, p x = true) (h₂ : ∀ x ∈ l₂, p x = false) : (l₁ ++ l₂).dropWhile p = l₂ := by
  induction l₁ with
  | nil => cases l₂ with | nil => rfl | cons y _ =>
    rw [List.nil_append, List.dropWhile_cons_of_neg (by simp [h₂ y List.mem_cons_self])]
  | cons x _ ih => rw [List.cons_append, List.dropWhile_cons_of_pos (h₁ x List.mem_cons_self),
      ih fun z hz ↦ h₁ z (List.mem_cons_of_mem x hz)]

private theorem mem_takeWhile_le {l : List Bar} (b : Bar) {x : Bar}
    (hx : x ∈ l.takeWhile fun y ↦ decide (y ≤ b)) : x ≤ b :=
  decide_eq_true_iff.mp (List.mem_takeWhile_imp (p := fun y ↦ decide (y ≤ b)) hx)
private theorem mem_takeWhile_lt {l : List Bar} (b : Bar) {x : Bar}
    (hx : x ∈ l.takeWhile fun y ↦ decide (y < b)) : x < b :=
  decide_eq_true_iff.mp (List.mem_takeWhile_imp (p := fun y ↦ decide (y < b)) hx)

private theorem gt_of_mem_dropWhile {l : List Bar} (hl : l.Pairwise (· ≤ ·)) {b : Bar}
    (p : Bar → Bool) (hp : ∀ y ∈ l, p y = false → b < y) {x : Bar}
    (hx : x ∈ l.dropWhile p) : b < x := by
  induction l with
  | nil => exact absurd hx List.not_mem_nil
  | cons y _ ih =>
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hl
    cases hpy : p y <;> simp only [List.dropWhile, hpy] at hx
    · have hby : b < y := hp y List.mem_cons_self hpy
      exact (List.mem_cons.mp hx).elim (· ▸ hby) fun hxs ↦ lt_of_lt_of_le hby (hy x hxs)
    · exact ih hys (fun z hz ↦ hp z (List.mem_cons_of_mem y hz)) hx
private theorem gt_of_mem_dropWhile_le {l : List Bar} (hl : l.Pairwise (· ≤ ·)) (b : Bar)
    {x : Bar} (hx : x ∈ l.dropWhile fun y ↦ decide (y ≤ b)) : b < x :=
  gt_of_mem_dropWhile hl _ (fun _ _ hpy ↦ lt_of_not_ge (of_decide_eq_false hpy)) hx

private theorem takeWhile_drop_getElem {l : List Bar} {r : ℕ} (hr : r < l.length) :
    (l.drop r).takeWhile (fun y ↦ decide (y = l[r]'hr)) =
      l[r]'hr :: (l.drop (r + 1)).takeWhile fun y ↦ decide (y = l[r]'hr) := by
  rw [List.drop_eq_getElem_cons hr,
    List.takeWhile_cons_of_pos (p := fun y ↦ decide (y = l[r]'hr)) (decide_eq_true rfl)]

private theorem dropWhile_drop_getElem_gt {l : List Bar} (hl : l.Pairwise (· ≤ ·)) {r : ℕ}
    (hr : r < l.length) {x : Bar}
    (hx : x ∈ (l.drop r).dropWhile fun y ↦ decide (y = l[r]'hr)) : l[r]'hr < x := by
  refine gt_of_mem_dropWhile (hl.sublist (List.drop_sublist r l)) _ (fun y hy hpy ↦ ?_) hx
  have hy' : y ∈ l[r]'hr :: l.drop (r + 1) := List.drop_eq_getElem_cons hr ▸ hy
  have hle : l[r]'hr ≤ y :=
    (List.mem_cons.mp hy').elim (· ▸ le_rfl) (pairwise_getElem_drop_succ hl hr y)
  exact lt_of_le_of_ne hle (Ne.symm (of_decide_eq_false hpy))

private theorem insertSorted_lt_pairwise {l : List Bar} (hl : l.Pairwise (· < ·)) {b : Bar}
    (hb : b ∉ l) : (l.takeWhile (fun y ↦ decide (y < b)) ++
      b :: l.dropWhile (fun y ↦ decide (y < b))).Pairwise (· < ·) := by
  have hdrop : ∀ x ∈ l.dropWhile fun y ↦ decide (y < b), b < x := fun _ hx ↦
    gt_of_mem_dropWhile (hl.imp le_of_lt) (b := b) _ (fun y hy hpy ↦
      lt_of_le_of_ne (not_lt.mp (of_decide_eq_false hpy)) fun (h : b = y) ↦ hb (h.symm ▸ hy)) hx
  exact List.pairwise_append.mpr ⟨hl.sublist (List.takeWhile_prefix _).sublist,
    List.pairwise_cons.mpr ⟨hdrop, hl.sublist (List.dropWhile_suffix _).sublist⟩,
    fun _ hx _ hy ↦ (List.mem_cons.mp hy).elim (· ▸ mem_takeWhile_lt b hx) fun hyd ↦
      lt_trans (mem_takeWhile_lt b hx) (hdrop _ hyd)⟩
private theorem insertSorted_lt_map_sum {α : Type*} [AddCommMonoid α] (f : Bar → α)
    {l : List Bar} {b : Bar} : ((l.takeWhile (fun y ↦ decide (y < b)) ++
      b :: l.dropWhile (fun y ↦ decide (y < b))).map f).sum = (l.map f).sum + f b := by
  rw [List.map_append, List.sum_append, List.map_cons, List.sum_cons, add_left_comm,
    ← List.sum_append, ← List.map_append, List.takeWhile_append_dropWhile, add_comm]
private theorem insertSorted_lt_length {l : List Bar} {b : Bar} :
    (l.takeWhile (fun y ↦ decide (y < b)) ++
      b :: l.dropWhile (fun y ↦ decide (y < b))).length = l.length + 1 := by
  have h12 : (l.takeWhile (fun y ↦ decide (y < b))).length +
      (l.dropWhile (fun y ↦ decide (y < b))).length = l.length := by
    rw [← List.length_append, List.takeWhile_append_dropWhile]
  rw [List.length_append, List.length_cons]; omega

private theorem notMem_erase_of_pairwise {l : List Bar} (hl : l.Pairwise (· < ·)) (b : Bar) :
    b ∉ l.erase b := by
  induction l with
  | nil => simp
  | cons y _ ih =>
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hl; by_cases hyb : y = b
    · subst hyb; rw [List.erase_cons_head]; exact fun h ↦ (lt_irrefl y) (hy y h)
    · rw [List.erase_cons_tail (by simp [hyb]), List.mem_cons]
      rintro (rfl | h); exacts [hyb rfl, ih hys h]
private theorem insertSorted_erase_eq {l : List Bar} (hl : l.Pairwise (· < ·)) {b : Bar}
    (hb : b ∈ l) : (l.erase b).takeWhile (fun y ↦ decide (y < b)) ++
      b :: (l.erase b).dropWhile (fun y ↦ decide (y < b)) = l := by
  induction l with
  | nil => exact absurd hb List.not_mem_nil
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hl; by_cases hyb : y = b
    · subst hyb; rw [List.erase_cons_head]; cases ys with | nil => simp | cons z _ =>
      simp only [List.takeWhile, List.dropWhile,
        decide_eq_false (not_lt.mpr (hy z List.mem_cons_self).le), List.nil_append]
    · have hbys : b ∈ ys := (List.mem_cons.mp hb).resolve_left (Ne.symm hyb)
      rw [List.erase_cons_tail (by simp [hyb])]
      simp only [List.takeWhile, List.dropWhile, decide_eq_true (hy b hbys)]
      rw [List.cons_append, ih hys hbys]
private theorem erase_insertSorted_eq {l : List Bar} {b : Bar} :
    (l.takeWhile (fun y ↦ decide (y < b)) ++
      b :: l.dropWhile (fun y ↦ decide (y < b))).erase b = l := by
  have hnb : b ∉ l.takeWhile fun y ↦ decide (y < b) :=
    fun h ↦ (lt_irrefl b) (mem_takeWhile_lt b h)
  rw [List.erase_append_right _ hnb, List.erase_cons_head, List.takeWhile_append_dropWhile]

/-! ### Proposition 1: `∑_{k=0}^d H_k E_{d-k} = δ_{d, 0}` -/

private abbrev HEPair (d : ℕ) : Type := Σ k : Fin (d + 1), WBT k.1 × SBT (d - k.1)
private noncomputable def heMonom {d : ℕ} (p : HEPair d) : MonoExp := p.2.1.monom + p.2.2.monom
private noncomputable def heFiber (d : ℕ) (e : MonoExp) : Finset (HEPair d) :=
  prodFiber (Finset.univ : Finset (Fin (d + 1))) (fun k ↦ wbtFiber k.1)
    (fun k ↦ sbtFiber (d - k.1)) (fun _ ↦ WBT.monom) (fun _ ↦ SBT.monom)
    (fun _ _ _ ↦ mem_wbtFiber_iff) (fun _ _ _ ↦ mem_sbtFiber_iff) e
private theorem mem_heFiber_iff {d : ℕ} {p : HEPair d} {e : MonoExp} :
    p ∈ heFiber d e ↔ heMonom p = e := by
  rw [heFiber, mem_prodFiber_iff]; exact ⟨(·.2), fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

private theorem coeff_sum_HGen_mul_EGen (R : Type*) [CommRing R] (d : ℕ) (e : MonoExp) :
    (∑ k ∈ Finset.range (d + 1), HGen R k * EGen R (d - k)).1.coeff e =
      ∑ p ∈ heFiber d e, p.2.2.sgn R := by
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ HGen R k * EGen R (d - k)), heFiber,
    coeff_sum_mul_eq_sum_prodFiber Finset.univ (fun k : Fin (d + 1) ↦ HGen R k.1)
      (fun k : Fin (d + 1) ↦ EGen R (d - k.1)) (fun k ↦ wbtFiber k.1)
      (fun k ↦ sbtFiber (d - k.1)) (fun _ ↦ WBT.monom) (fun _ ↦ SBT.monom)
      (fun _ _ _ ↦ mem_wbtFiber_iff) (fun _ _ _ ↦ mem_sbtFiber_iff) (fun _ _ ↦ (1 : R))
      (fun _ U ↦ U.sgn R) (fun k e' ↦ coeff_HGen_eq_sum_wbtFiber k.1 e')
      (fun k e' ↦ coeff_EGen_eq_sum_sbtFiber (d - k.1) e') e]
  exact Finset.sum_congr rfl fun _ _ ↦ one_mul _

private theorem hePair_ext {d : ℕ} {p q : HEPair d}
    (hT : p.2.1.bars = q.2.1.bars) (hU : p.2.2.toWBT.bars = q.2.2.toWBT.bars) : p = q := by
  rcases p with ⟨k₁, T₁, U₁⟩; rcases q with ⟨k₂, T₂, U₂⟩; dsimp only at hT hU
  have hk : k₁ = k₂ := Fin.ext (by rw [← T₁.sum_len, ← T₂.sum_len, hT])
  subst hk; congr 1; exact Prod.ext (WBT.ext hT) (SBT.ext (WBT.ext hU))

private def heMoveTtoU {d : ℕ} (p : HEPair d) (hT : p.2.1.bars ≠ [])
    (hlt : ∀ x ∈ p.2.2.toWBT.bars, p.2.1.bars.head hT < x) : HEPair d :=
  let a := p.2.1.bars.head hT; let as := p.2.1.bars.tail; let sumAs := (as.map Bar.lenNat).sum
  have hkT : a.lenNat + sumAs = p.1.1 := by
    have hs := p.2.1.sum_len; rwa [← List.cons_head_tail hT, List.map_cons, List.sum_cons] at hs
  have hsumU : ((a :: p.2.2.toWBT.bars).map Bar.lenNat).sum = d - sumAs := by
    rw [List.map_cons, List.sum_cons, p.2.2.toWBT.sum_len]; have := p.1.2; omega
  ⟨⟨sumAs, by have := p.1.2; omega⟩, ⟨as, p.2.1.sorted.sublist (List.tail_sublist _), rfl⟩,
    ⟨⟨a :: p.2.2.toWBT.bars, List.pairwise_cons.mpr ⟨fun x hx ↦ (hlt x hx).le,
      p.2.2.toWBT.sorted⟩, hsumU⟩, (WBT.isStrict_iff _).mpr (List.pairwise_cons.mpr
        ⟨hlt, (WBT.isStrict_iff _).mp p.2.2.strict⟩)⟩⟩

private def heMoveUtoT {d : ℕ} (p : HEPair d) (hU : p.2.2.toWBT.bars ≠ [])
    (hle : ∀ x ∈ p.2.1.bars, p.2.2.toWBT.bars.head hU ≤ x) : HEPair d :=
  let c := p.2.2.toWBT.bars.head hU; let cs := p.2.2.toWBT.bars.tail
  have hcU : c.lenNat + (cs.map Bar.lenNat).sum = d - p.1.1 := by
    have hs := p.2.2.toWBT.sum_len
    rwa [← List.cons_head_tail hU, List.map_cons, List.sum_cons] at hs
  have hsumT : ((c :: p.2.1.bars).map Bar.lenNat).sum = p.1.1 + c.lenNat := by
    rw [List.map_cons, List.sum_cons, p.2.1.sum_len, Nat.add_comm]
  have hsumCs : (cs.map Bar.lenNat).sum = d - (p.1.1 + c.lenNat) := by have := p.1.2; omega
  ⟨⟨p.1.1 + c.lenNat, by have := p.1.2; omega⟩,
    ⟨c :: p.2.1.bars, List.pairwise_cons.mpr ⟨hle, p.2.1.sorted⟩, hsumT⟩,
    ⟨⟨cs, p.2.2.toWBT.sorted.sublist (List.tail_sublist _), hsumCs⟩,
      (WBT.isStrict_iff _).mpr (((WBT.isStrict_iff _).mp p.2.2.strict).sublist
        (List.tail_sublist _))⟩⟩

private theorem he_head_lt_of {d : ℕ} {p : HEPair d} {hT : p.2.1.bars ≠ []}
    {hU : p.2.2.toWBT.bars ≠ []} (hac : p.2.1.bars.head hT < p.2.2.toWBT.bars.head hU) :
    ∀ x ∈ p.2.2.toWBT.bars, p.2.1.bars.head hT < x := fun x hx ↦ by
  have hstr : (p.2.2.toWBT.bars.head hU :: p.2.2.toWBT.bars.tail).Pairwise (· < ·) := by
    rw [List.cons_head_tail hU]; exact (WBT.isStrict_iff _).mp p.2.2.strict
  rw [← List.cons_head_tail hU] at hx
  exact (List.mem_cons.mp hx).elim (· ▸ hac) fun hxs ↦
    lt_trans hac ((List.pairwise_cons.mp hstr).1 x hxs)

private theorem he_head_le_of {d : ℕ} {p : HEPair d} {hT : p.2.1.bars ≠ []}
    {hU : p.2.2.toWBT.bars ≠ []} (hca : ¬ p.2.1.bars.head hT < p.2.2.toWBT.bars.head hU) :
    ∀ x ∈ p.2.1.bars, p.2.2.toWBT.bars.head hU ≤ x := fun x hx ↦ by
  have hsrt : (p.2.1.bars.head hT :: p.2.1.bars.tail).Pairwise (· ≤ ·) := by
    rw [List.cons_head_tail hT]; exact p.2.1.sorted
  rw [← List.cons_head_tail hT] at hx
  exact (List.mem_cons.mp hx).elim (· ▸ not_lt.mp hca) fun hxs ↦
    le_trans (not_lt.mp hca) ((List.pairwise_cons.mp hsrt).1 x hxs)

private def heInv {d : ℕ} (p : HEPair d) : HEPair d :=
  if hT : p.2.1.bars = [] then
    if hU : p.2.2.toWBT.bars = [] then p
    else heMoveUtoT p hU fun _ h ↦ absurd h (hT ▸ List.not_mem_nil)
  else if hU : p.2.2.toWBT.bars = [] then
    heMoveTtoU p hT fun _ h ↦ absurd h (hU ▸ List.not_mem_nil)
  else if hac : p.2.1.bars.head hT < p.2.2.toWBT.bars.head hU then
    heMoveTtoU p hT (he_head_lt_of hac)
  else heMoveUtoT p hU (he_head_le_of hac)

private theorem heInv_of_T {d : ℕ} (p : HEPair d) (hT : p.2.1.bars ≠ [])
    (hlt : ∀ x ∈ p.2.2.toWBT.bars, p.2.1.bars.head hT < x) : heInv p = heMoveTtoU p hT hlt := by
  dsimp only [heInv]; rw [dite_eq_right hT]
  by_cases hU : p.2.2.toWBT.bars = []
  · rw [dite_eq_left hU]
  · rw [dite_eq_right hU, dite_eq_left (hlt _ (List.head_mem hU))]
private theorem heInv_of_U {d : ℕ} (p : HEPair d) (hU : p.2.2.toWBT.bars ≠ [])
    (hle : ∀ x ∈ p.2.1.bars, p.2.2.toWBT.bars.head hU ≤ x) : heInv p = heMoveUtoT p hU hle := by
  dsimp only [heInv]; by_cases hT : p.2.1.bars = []
  · rw [dite_eq_left hT, dite_eq_right hU]
  · rw [dite_eq_right hT, dite_eq_right hU, dite_eq_right (not_lt.mpr (hle _ (List.head_mem hT)))]

private theorem heInv_cases {d : ℕ} (p : HEPair d) :
    (p.2.1.bars = [] ∧ p.2.2.toWBT.bars = [] ∧ heInv p = p) ∨
    (∃ (hT : p.2.1.bars ≠ []) (hlt : ∀ x ∈ p.2.2.toWBT.bars, p.2.1.bars.head hT < x),
      heInv p = heMoveTtoU p hT hlt) ∨
    (∃ (hU : p.2.2.toWBT.bars ≠ []) (hle : ∀ x ∈ p.2.1.bars, p.2.2.toWBT.bars.head hU ≤ x),
      heInv p = heMoveUtoT p hU hle) := by
  by_cases hT : p.2.1.bars = []
  · by_cases hU : p.2.2.toWBT.bars = []
    · left; refine ⟨hT, hU, ?_⟩; dsimp only [heInv]; rw [dite_eq_left hT, dite_eq_left hU]
    · exact Or.inr (Or.inr ⟨hU, _, heInv_of_U p hU fun _ h ↦ absurd h (hT ▸ List.not_mem_nil)⟩)
  · by_cases hU : p.2.2.toWBT.bars = []
    · exact Or.inr (Or.inl ⟨hT, _, heInv_of_T p hT fun _ h ↦ absurd h (hU ▸ List.not_mem_nil)⟩)
    · by_cases hac : p.2.1.bars.head hT < p.2.2.toWBT.bars.head hU
      · exact Or.inr (Or.inl ⟨hT, he_head_lt_of hac, heInv_of_T p hT (he_head_lt_of hac)⟩)
      · exact Or.inr (Or.inr ⟨hU, he_head_le_of hac, heInv_of_U p hU (he_head_le_of hac)⟩)

private theorem heInv_invol {d : ℕ} (p : HEPair d) : heInv (heInv p) = p := by
  rcases heInv_cases p with ⟨_, _, hfix⟩ | ⟨hT, hlt, heq⟩ | ⟨hU, hle, heq⟩
  · rw [hfix, hfix]
  · rw [heq]; set q := heMoveTtoU p hT hlt
    have hsrt : (p.2.1.bars.head hT :: p.2.1.bars.tail).Pairwise (· ≤ ·) := by
      rw [List.cons_head_tail hT]; exact p.2.1.sorted
    rw [heInv_of_U q (List.cons_ne_nil _ _) fun x hx ↦ (List.pairwise_cons.mp hsrt).1 x hx]
    exact hePair_ext (List.cons_head_tail hT) rfl
  · rw [heq]; set q := heMoveUtoT p hU hle
    have hstr : (p.2.2.toWBT.bars.head hU :: p.2.2.toWBT.bars.tail).Pairwise (· < ·) := by
      rw [List.cons_head_tail hU]; exact (WBT.isStrict_iff _).mp p.2.2.strict
    rw [heInv_of_T q (List.cons_ne_nil _ _) fun x hx ↦ (List.pairwise_cons.mp hstr).1 x hx]
    exact hePair_ext rfl (List.cons_head_tail hU)

private theorem heInv_monom {d : ℕ} (p : HEPair d) : heMonom (heInv p) = heMonom p := by
  simp only [heMonom, WBT.monom_def, SBT.monom_def]
  rcases heInv_cases p with ⟨_, _, hfix⟩ | ⟨hT, _, heq⟩ | ⟨hU, _, heq⟩
  · rw [hfix]
  · rw [heq]; change (p.2.1.bars.tail.map Bar.monom).sum +
      ((p.2.1.bars.head hT :: p.2.2.toWBT.bars).map Bar.monom).sum = _
    conv_rhs => rw [← List.cons_head_tail hT]
    simp only [List.map_cons, List.sum_cons]
    rw [add_left_comm (p.2.1.bars.tail.map Bar.monom).sum, ← add_assoc]
  · rw [heq]; change ((p.2.2.toWBT.bars.head hU :: p.2.1.bars).map Bar.monom).sum +
      (p.2.2.toWBT.bars.tail.map Bar.monom).sum = _
    conv_rhs => rw [← List.cons_head_tail hU]
    simp only [List.map_cons, List.sum_cons]
    rw [add_assoc, add_left_comm (p.2.2.toWBT.bars.head hU).monom]

private theorem heInv_ne_of_pos {d : ℕ} (hd : 0 < d) (p : HEPair d) : heInv p ≠ p := by
  intro heq; rcases heInv_cases p with ⟨hT, hU, _⟩ | ⟨_, _, heq'⟩ | ⟨hU, _, heq'⟩
  · have h1 := p.2.1.sum_len; have h2 := p.2.2.toWBT.sum_len
    rw [hT, List.map_nil, List.sum_nil] at h1; rw [hU, List.map_nil, List.sum_nil] at h2
    have := p.1.2; omega
  · have hlen := congrArg (fun q : HEPair d ↦ q.2.2.toWBT.bars.length) (heq'.symm.trans heq)
    change (_ :: p.2.2.toWBT.bars).length = _ at hlen; rw [List.length_cons] at hlen; omega
  · have hlen := congrArg (fun q : HEPair d ↦ q.2.2.toWBT.bars.length) (heq'.symm.trans heq)
    change p.2.2.toWBT.bars.tail.length = _ at hlen; rw [List.length_tail] at hlen
    have := List.length_pos_of_ne_nil hU; omega

private theorem heInv_sgn (R : Type*) [CommRing R] {d : ℕ} (p : HEPair d)
    (hne : heInv p ≠ p) : (heInv p).2.2.sgn R = -p.2.2.sgn R := by
  simp only [SBT.sgn_def]
  rcases heInv_cases p with ⟨_, _, hfix⟩ | ⟨_, _, heq⟩ | ⟨hU, _, heq⟩
  · exact absurd hfix hne
  · rw [heq]; change (-1 : R) ^ (_ :: p.2.2.toWBT.bars).length = _
    rw [List.length_cons, pow_succ, mul_neg_one]
  · rw [heq]; change (-1 : R) ^ p.2.2.toWBT.bars.tail.length = _
    conv_rhs => rw [← List.cons_head_tail hU]
    rw [List.length_cons, pow_succ, mul_neg_one, neg_neg]

/-- Convolution identity `∑ k = 0..d, H_k * E_{d - k} = δ_{d, 0}` in `PSym R`. -/
theorem sum_HGen_mul_EGen (R : Type*) [CommRing R] (d : ℕ) :
    (∑ k ∈ Finset.range (d + 1), HGen R k * EGen R (d - k)) = if d = 0 then 1 else 0 := by
  classical
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [ite_eq_right hd]; refine PSym.ext fun e ↦ ?_
    rw [ZeroMemClass.coe_zero, map_zero, coeff_sum_HGen_mul_EGen, sum_involution_fix (heFiber d e)
      (fun p ↦ p.2.2.sgn R) heInv
      (fun p hp ↦ mem_heFiber_iff.mpr ((heInv_monom p).trans (mem_heFiber_iff.mp hp)))
      (fun p _ ↦ heInv_invol p) (fun p _ hne ↦ heInv_sgn R p hne)]
    exact Finset.sum_eq_zero fun p hp ↦
      absurd (Finset.mem_filter.mp hp).2 (heInv_ne_of_pos (Nat.pos_of_ne_zero hd) p)

/-! ### Proposition 2: `d • H_d = ∑_{i=1}^d H_{d-i} P_i` -/

private abbrev HPRPair (d : ℕ) : Type := Σ i : Finset.Icc 1 d, WBT (d - i.1) × MarkedRBT i.1
private noncomputable def hprMonom {d : ℕ} (p : HPRPair d) : MonoExp := p.2.1.monom + p.2.2.monom
private noncomputable def hprFiber (d : ℕ) (e : MonoExp) : Finset (HPRPair d) :=
  prodFiber (Finset.univ : Finset (Finset.Icc 1 d)) (fun i ↦ wbtFiber (d - i.1))
    (fun i ↦ markedRbtFiber i.1) (fun _ ↦ WBT.monom) (fun _ ↦ MarkedRBT.monom)
    (fun _ _ _ ↦ mem_wbtFiber_iff) (fun _ _ _ ↦ mem_markedRbtFiber_iff) e
private theorem mem_hprFiber_iff {d : ℕ} {p : HPRPair d} {e : MonoExp} :
    p ∈ hprFiber d e ↔ hprMonom p = e := by
  rw [hprFiber, mem_prodFiber_iff]; exact ⟨(·.2), fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

private theorem coeff_sum_HGen_mul_PGen (R : Type*) [CommRing R] (d : ℕ) (e : MonoExp) :
    (∑ i ∈ Finset.Icc 1 d, HGen R (d - i) * PGen R i).1.coeff e =
      ∑ _p ∈ hprFiber d e, (1 : R) := by
  rw [← Finset.sum_coe_sort (Finset.Icc 1 d) (fun i ↦ HGen R (d - i) * PGen R i), hprFiber,
    coeff_sum_mul_eq_sum_prodFiber Finset.univ (fun i : Finset.Icc 1 d ↦ HGen R (d - i.1))
      (fun i : Finset.Icc 1 d ↦ PGen R i.1) (fun i ↦ wbtFiber (d - i.1))
      (fun i ↦ markedRbtFiber i.1) (fun _ ↦ WBT.monom) (fun _ ↦ MarkedRBT.monom)
      (fun _ _ _ ↦ mem_wbtFiber_iff) (fun _ _ _ ↦ mem_markedRbtFiber_iff) (fun _ _ ↦ (1 : R))
      (fun _ _ ↦ (1 : R)) (fun i e' ↦ coeff_HGen_eq_sum_wbtFiber (d - i.1) e')
      (fun i e' ↦ coeff_PGen_eq_sum_markedRbtFiber i.1 e') e]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_one 1

private theorem rbt_bars_nonempty {i : ℕ} (hi : 0 < i) (V : MarkedRBT i) :
    V.toRBT.toWBT.bars ≠ [] := V.toRBT.toWBT.bars_nonempty_of_pos hi
private theorem rbt_mem_eq_head {i : ℕ} (hi : 0 < i) (V : MarkedRBT i) {x : Bar}
    (hx : x ∈ V.toRBT.toWBT.bars) : x = V.toRBT.toWBT.bars.head (rbt_bars_nonempty hi V) :=
  (WBT.isRect_iff _).mp V.toRBT.isRect x hx _ (List.head_mem (rbt_bars_nonempty hi V))
private theorem rbt_markBound_eq_head_len {i : ℕ} (hi : 0 < i) (V : MarkedRBT i) :
    V.toRBT.markBound = (V.toRBT.toWBT.bars.head (rbt_bars_nonempty hi V)).lenNat := by
  conv_lhs => rw [RBT.markBound_def, ← List.cons_head_tail (rbt_bars_nonempty hi V)]
private theorem rbt_eq_singleton_of_len_one {i : ℕ} (hi : 0 < i) (V : MarkedRBT i)
    (h1 : V.toRBT.toWBT.bars.length = 1) :
    V.toRBT.toWBT.bars = [V.toRBT.toWBT.bars.head (rbt_bars_nonempty hi V)] := by
  conv_lhs => rw [← List.cons_head_tail (rbt_bars_nonempty hi V)]
  congr 1; rw [List.eq_nil_iff_length_eq_zero, List.length_tail, h1]

private theorem markedRBT_ext {i : ℕ} {V₁ V₂ : MarkedRBT i}
    (hb : V₁.toRBT.toWBT.bars = V₂.toRBT.toWBT.bars) (hm : V₁.mark.1 = V₂.mark.1) : V₁ = V₂ := by
  rcases V₁ with ⟨⟨⟨_, _, _⟩, _⟩, _⟩; rcases V₂ with ⟨⟨⟨_, _, _⟩, _⟩, _⟩
  dsimp only at hb hm; subst hb; exact congrArg _ (Fin.ext hm)
private theorem markedWBT_ext {d : ℕ} {T₁ T₂ : MarkedWBT d}
    (hb : T₁.toWBT.bars = T₂.toWBT.bars) (hr : T₁.mark.row = T₂.mark.row)
    (hc : T₁.mark.col = T₂.mark.col) : T₁ = T₂ := by
  rcases T₁ with ⟨⟨_, _, _⟩, ⟨_, _, _, _⟩⟩; rcases T₂ with ⟨⟨_, _, _⟩, ⟨_, _, _, _⟩⟩
  dsimp only at hb hr hc; subst hb hr hc; rfl
private theorem hprPair_ext {d : ℕ} {p q : HPRPair d} (hU : p.2.1.bars = q.2.1.bars)
    (hV : p.2.2.toRBT.toWBT.bars = q.2.2.toRBT.toWBT.bars) (hm : p.2.2.mark.1 = q.2.2.mark.1) :
    p = q := by
  rcases p with ⟨i₁, U₁, V₁⟩; rcases q with ⟨i₂, U₂, V₂⟩; dsimp only at hU hV hm
  have hi : i₁ = i₂ :=
    Subtype.ext (by rw [← V₁.toRBT.toWBT.sum_len, ← V₂.toRBT.toWBT.sum_len, hV])
  subst hi; congr 1; exact Prod.ext (WBT.ext hU) (markedRBT_ext hV hm)

private def hprToMarkedWBT {d : ℕ} (p : HPRPair d) : MarkedWBT d :=
  let hi : 0 < p.1.1 := (Finset.mem_Icc.mp p.1.2).1; let vbars := p.2.2.toRBT.toWBT.bars
  let hne := rbt_bars_nonempty hi p.2.2; let b := vbars.head hne
  let u₁ := p.2.1.bars.takeWhile fun x ↦ decide (x ≤ b)
  let u₂ := p.2.1.bars.dropWhile fun x ↦ decide (x ≤ b); let bars := u₁ ++ vbars ++ u₂
  have hu₂ : ∀ x ∈ u₂, b < x := fun _ hx ↦ gt_of_mem_dropWhile_le p.2.1.sorted b hx
  have hsort12 : (u₁ ++ vbars).Pairwise (· ≤ ·) := List.pairwise_append.mpr
    ⟨p.2.1.sorted.sublist (List.takeWhile_prefix _).sublist, p.2.2.toRBT.toWBT.sorted,
      fun _ hx _ hy ↦ by rw [rbt_mem_eq_head hi p.2.2 hy]; exact mem_takeWhile_le b hx⟩
  have hsort : bars.Pairwise (· ≤ ·) := List.pairwise_append.mpr
    ⟨hsort12, p.2.1.sorted.sublist (List.dropWhile_suffix _).sublist, fun _ hx _ hy ↦ by
      rcases List.mem_append.mp hx with hxu | hxv
      · exact (lt_of_le_of_lt (mem_takeWhile_le b hxu) (hu₂ _ hy)).le
      · rw [rbt_mem_eq_head hi p.2.2 hxv]; exact (hu₂ _ hy).le⟩
  have hsum : (bars.map Bar.lenNat).sum = d := by
    change ((u₁ ++ vbars ++ u₂).map Bar.lenNat).sum = d
    rw [List.map_append, List.sum_append, List.map_append, List.sum_append]
    have hsU : (u₁.map Bar.lenNat).sum + (u₂.map Bar.lenNat).sum = d - p.1.1 := by
      rw [← List.sum_append, ← List.map_append, List.takeWhile_append_dropWhile, p.2.1.sum_len]
    have hsV : (vbars.map Bar.lenNat).sum = p.1.1 := p.2.2.toRBT.toWBT.sum_len
    have := (Finset.mem_Icc.mp p.1.2).2; omega
  have hvlen : 0 < vbars.length := List.length_pos_of_ne_nil hne
  have hrow : u₁.length < bars.length := by
    change u₁.length < (u₁ ++ vbars ++ u₂).length; rw [List.length_append, List.length_append]
    omega
  have hbar : bars[u₁.length]'hrow = b := by
    have hlt1 : u₁.length < (u₁ ++ vbars).length := by rw [List.length_append]; omega
    exact (List.getElem_append_left hlt1).trans (getElem_append_head u₁ vbars hne hlt1)
  have hcol : p.2.2.mark.1 < (bars[u₁.length]'hrow).lenNat := by
    rw [hbar, ← rbt_markBound_eq_head_len hi p.2.2]; exact p.2.2.mark.2
  ⟨⟨bars, hsort, hsum⟩, ⟨u₁.length, hrow, p.2.2.mark.1, hcol⟩⟩

private def markedWBTToHPR {d : ℕ} (T : MarkedWBT d) : HPRPair d :=
  let l := T.toWBT.bars; let r := T.mark.row; let hr := T.mark.row_lt; let B := l[r]'hr
  let above := l.take r; let vbars := (l.drop r).takeWhile fun y ↦ decide (y = B)
  let below := (l.drop r).dropWhile fun y ↦ decide (y = B)
  have hvbars : vbars = B :: (l.drop (r + 1)).takeWhile fun y ↦ decide (y = B) :=
    takeWhile_drop_getElem hr
  have hveq : ∀ x ∈ vbars, x = B := fun _ hx ↦
    decide_eq_true_iff.mp (List.mem_takeWhile_imp (p := fun y ↦ decide (y = B)) hx)
  have hsplit : l = above ++ (vbars ++ below) :=
    (List.take_append_drop r l).symm.trans (by rw [List.takeWhile_append_dropWhile])
  have habove_le : ∀ x ∈ above, x ≤ B := pairwise_take_getElem T.toWBT.sorted hr
  have hbelow_gt : ∀ x ∈ below, B < x := fun _ hx ↦ dropWhile_drop_getElem_gt T.toWBT.sorted hr hx
  let i := (vbars.map Bar.lenNat).sum
  have hi_pos : 1 ≤ i := sum_len_pos_of_mem (hvbars ▸ List.mem_cons_self)
  have hsum_all : (above.map Bar.lenNat).sum + i + (below.map Bar.lenNat).sum = d := by
    have hs := congrArg (fun xs ↦ (xs.map Bar.lenNat).sum) hsplit
    rw [T.toWBT.sum_len, List.map_append, List.sum_append, List.map_append, List.sum_append] at hs
    omega
  have hU_sum : ((above ++ below).map Bar.lenNat).sum = d - i := by
    rw [List.map_append, List.sum_append]; omega
  have hU_sort : (above ++ below).Pairwise (· ≤ ·) := List.pairwise_append.mpr
    ⟨T.toWBT.sorted.sublist (List.take_sublist r l),
      (T.toWBT.sorted.sublist (List.drop_sublist r l)).sublist (List.dropWhile_suffix _).sublist,
      fun x hx y hy ↦ (lt_of_le_of_lt (habove_le x hx) (hbelow_gt y hy)).le⟩
  let V_wbt : WBT i := ⟨vbars, (T.toWBT.sorted.sublist (List.drop_sublist r l)).sublist
    (List.takeWhile_prefix _).sublist, rfl⟩
  let V_rbt : RBT i := ⟨V_wbt, (WBT.isRect_iff V_wbt).mpr
    fun x hx y hy ↦ (hveq x hx).trans (hveq y hy).symm⟩
  have hV_mb : V_rbt.markBound = B.lenNat := by
    rw [RBT.markBound_def, show V_rbt.toWBT.bars = vbars from rfl, hvbars]
  ⟨⟨i, Finset.mem_Icc.mpr ⟨hi_pos, by omega⟩⟩, ⟨above ++ below, hU_sort, hU_sum⟩,
    ⟨V_rbt, ⟨T.mark.col, hV_mb.symm ▸ T.mark.col_lt⟩⟩⟩

private theorem markedWBTToHPR_hprToMarkedWBT {d : ℕ} (p : HPRPair d) :
    markedWBTToHPR (hprToMarkedWBT p) = p := by
  let hi : 0 < p.1.1 := (Finset.mem_Icc.mp p.1.2).1; let vbars := p.2.2.toRBT.toWBT.bars
  let hne := rbt_bars_nonempty hi p.2.2; let b := vbars.head hne
  let u₁ := p.2.1.bars.takeWhile fun x ↦ decide (x ≤ b)
  let u₂ := p.2.1.bars.dropWhile fun x ↦ decide (x ≤ b)
  have hu₂ : ∀ x ∈ u₂, b < x := fun _ hx ↦ gt_of_mem_dropWhile_le p.2.1.sorted b hx
  have hdrop : (u₁ ++ vbars ++ u₂).drop u₁.length = vbars ++ u₂ := by
    rw [List.append_assoc, List.drop_left' rfl]
  have hv : (vbars ++ u₂).takeWhile (fun y ↦ decide (y = b)) = vbars :=
    takeWhile_append_of_forall _ (fun x hx ↦ decide_eq_true (rbt_mem_eq_head hi p.2.2 hx))
      fun x hx ↦ decide_eq_false (ne_of_gt (hu₂ x hx))
  have hd : (vbars ++ u₂).dropWhile (fun y ↦ decide (y = b)) = u₂ :=
    dropWhile_append_of_forall _ (fun x hx ↦ decide_eq_true (rbt_mem_eq_head hi p.2.2 hx))
      fun x hx ↦ decide_eq_false (ne_of_gt (hu₂ x hx))
  have hvlen : 0 < vbars.length := List.length_pos_of_ne_nil hne
  have hlt1 : u₁.length < (u₁ ++ vbars).length := by rw [List.length_append]; omega
  have hB : (hprToMarkedWBT p).toWBT.bars[(hprToMarkedWBT p).mark.row]'
      (hprToMarkedWBT p).mark.row_lt = b :=
    (List.getElem_append_left hlt1).trans (getElem_append_head u₁ vbars hne hlt1)
  refine hprPair_ext ?_ ?_ rfl
  · change (hprToMarkedWBT p).toWBT.bars.take u₁.length ++ ((hprToMarkedWBT p).toWBT.bars.drop
      u₁.length).dropWhile (fun y ↦ decide (y = _)) = p.2.1.bars
    rw [hB, show (hprToMarkedWBT p).toWBT.bars = u₁ ++ vbars ++ u₂ from rfl, hdrop, hd,
      List.append_assoc, List.take_left' rfl, List.takeWhile_append_dropWhile]
  · change ((hprToMarkedWBT p).toWBT.bars.drop u₁.length).takeWhile
      (fun y ↦ decide (y = _)) = vbars
    rw [hB, show (hprToMarkedWBT p).toWBT.bars = u₁ ++ vbars ++ u₂ from rfl, hdrop, hv]

private theorem hprToMarkedWBT_markedWBTToHPR {d : ℕ} (T : MarkedWBT d) :
    hprToMarkedWBT (markedWBTToHPR T) = T := by
  let l := T.toWBT.bars; let r := T.mark.row; let hr := T.mark.row_lt; let B := l[r]'hr
  let above := l.take r; let vbars := (l.drop r).takeWhile fun y ↦ decide (y = B)
  let below := (l.drop r).dropWhile fun y ↦ decide (y = B)
  have hvbars : vbars = B :: (l.drop (r + 1)).takeWhile fun y ↦ decide (y = B) :=
    takeWhile_drop_getElem hr
  have habove_le : ∀ x ∈ above, x ≤ B := pairwise_take_getElem T.toWBT.sorted hr
  have hbelow_gt : ∀ x ∈ below, B < x := fun _ hx ↦ dropWhile_drop_getElem_gt T.toWBT.sorted hr hx
  have hvne : vbars ≠ [] := by rw [hvbars]; exact List.cons_ne_nil _ _
  have hvhead : vbars.head hvne = B := by simp only [hvbars, List.head_cons]
  have ht : (above ++ below).takeWhile (fun x ↦ decide (x ≤ B)) = above :=
    takeWhile_append_of_forall _ (fun x hx ↦ decide_eq_true (habove_le x hx))
      fun x hx ↦ decide_eq_false (not_le.mpr (hbelow_gt x hx))
  have hd : (above ++ below).dropWhile (fun x ↦ decide (x ≤ B)) = below :=
    dropWhile_append_of_forall _ (fun x hx ↦ decide_eq_true (habove_le x hx))
      fun x hx ↦ decide_eq_false (not_le.mpr (hbelow_gt x hx))
  refine markedWBT_ext ?_ ?_ rfl
  · change ((above ++ below).takeWhile fun x ↦ decide (x ≤ vbars.head _)) ++ vbars ++
      ((above ++ below).dropWhile fun x ↦ decide (x ≤ vbars.head _)) = l
    rw [hvhead, ht, hd, List.append_assoc, List.takeWhile_append_dropWhile, List.take_append_drop]
  · change ((above ++ below).takeWhile fun x ↦ decide (x ≤ vbars.head _)).length = r
    rw [hvhead, ht, List.length_take, Nat.min_eq_left hr.le]

private def hprEquivMarkedWBT (d : ℕ) : HPRPair d ≃ MarkedWBT d :=
  ⟨hprToMarkedWBT, markedWBTToHPR, markedWBTToHPR_hprToMarkedWBT, hprToMarkedWBT_markedWBTToHPR⟩

private theorem hprEquivMarkedWBT_monom {d : ℕ} (p : HPRPair d) :
    (hprEquivMarkedWBT d p).monom = hprMonom p := by
  let b := p.2.2.toRBT.toWBT.bars.head (rbt_bars_nonempty (Finset.mem_Icc.mp p.1.2).1 p.2.2)
  rw [MarkedWBT.monom_def, WBT.monom_def, hprMonom, WBT.monom_def, MarkedRBT.monom_def,
    RBT.monom_def, WBT.monom_def]
  change ((p.2.1.bars.takeWhile (fun x ↦ decide (x ≤ b)) ++ p.2.2.toRBT.toWBT.bars ++
    p.2.1.bars.dropWhile (fun x ↦ decide (x ≤ b))).map Bar.monom).sum =
      (p.2.1.bars.map Bar.monom).sum + (p.2.2.toRBT.toWBT.bars.map Bar.monom).sum
  rw [List.map_append, List.sum_append, List.map_append, List.sum_append, add_right_comm,
    ← List.sum_append, ← List.map_append, List.takeWhile_append_dropWhile]

/-- Power-sum recursion `d • H_d = ∑ i = 1..d, H_{d - i} * P_i` in `PSym R`. -/
theorem nsmul_HGen_eq_sum_HGen_mul_PGen (R : Type*) [CommRing R] (d : ℕ) :
    (d : R) • HGen R d = ∑ i ∈ Finset.Icc 1 d, HGen R (d - i) * PGen R i :=
  (PSym.eq_of_fiber_equiv (hprFiber d) (markedWbtFiber d)
    (fun _ _ ↦ mem_hprFiber_iff) (fun _ _ ↦ mem_markedWbtFiber_iff)
    (fun _ ↦ (1 : R)) (fun _ ↦ (1 : R)) (coeff_sum_HGen_mul_PGen R d)
    (fun e ↦ by rw [coeff_nsmul_HGen_eq_card_markedWbtFiber]; simp)
    (hprEquivMarkedWBT d) hprEquivMarkedWBT_monom (fun _ ↦ rfl)).symm

/-! ### Proposition 3: `d • E_d = -∑_{i=1}^d E_{d-i} P_i` -/

private abbrev SPRPair (d : ℕ) : Type := Σ i : Finset.Icc 1 d, SBT (d - i.1) × MarkedRBT i.1
private noncomputable def sprMonom {d : ℕ} (p : SPRPair d) : MonoExp := p.2.1.monom + p.2.2.monom
private noncomputable def sprFiber (d : ℕ) (e : MonoExp) : Finset (SPRPair d) :=
  prodFiber (Finset.univ : Finset (Finset.Icc 1 d)) (fun i ↦ sbtFiber (d - i.1))
    (fun i ↦ markedRbtFiber i.1) (fun _ ↦ SBT.monom) (fun _ ↦ MarkedRBT.monom)
    (fun _ _ _ ↦ mem_sbtFiber_iff) (fun _ _ _ ↦ mem_markedRbtFiber_iff) e
private theorem mem_sprFiber_iff {d : ℕ} {p : SPRPair d} {e : MonoExp} :
    p ∈ sprFiber d e ↔ sprMonom p = e := by
  rw [sprFiber, mem_prodFiber_iff]; exact ⟨(·.2), fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

private theorem coeff_sum_EGen_mul_PGen (R : Type*) [CommRing R] (d : ℕ) (e : MonoExp) :
    (∑ i ∈ Finset.Icc 1 d, EGen R (d - i) * PGen R i).1.coeff e =
      ∑ p ∈ sprFiber d e, p.2.1.sgn R := by
  rw [← Finset.sum_coe_sort (Finset.Icc 1 d) (fun i ↦ EGen R (d - i) * PGen R i), sprFiber,
    coeff_sum_mul_eq_sum_prodFiber Finset.univ (fun i : Finset.Icc 1 d ↦ EGen R (d - i.1))
      (fun i : Finset.Icc 1 d ↦ PGen R i.1) (fun i ↦ sbtFiber (d - i.1))
      (fun i ↦ markedRbtFiber i.1) (fun _ ↦ SBT.monom) (fun _ ↦ MarkedRBT.monom)
      (fun _ _ _ ↦ mem_sbtFiber_iff) (fun _ _ _ ↦ mem_markedRbtFiber_iff)
      (fun _ U ↦ U.sgn R) (fun _ _ ↦ (1 : R))
      (fun i e' ↦ coeff_EGen_eq_sum_sbtFiber (d - i.1) e')
      (fun i e' ↦ coeff_PGen_eq_sum_markedRbtFiber i.1 e') e]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_one _

private theorem markedSBT_ext {d : ℕ} {T₁ T₂ : MarkedSBT d}
    (hb : T₁.toSBT.toWBT.bars = T₂.toSBT.toWBT.bars) (hr : T₁.mark.row = T₂.mark.row)
    (hc : T₁.mark.col = T₂.mark.col) : T₁ = T₂ := by
  rcases T₁ with ⟨⟨⟨_, _, _⟩, _⟩, ⟨_, _, _, _⟩⟩; rcases T₂ with ⟨⟨⟨_, _, _⟩, _⟩, ⟨_, _, _, _⟩⟩
  dsimp only at hb hr hc; subst hb hr hc; rfl
private theorem sprPair_ext {d : ℕ} {p q : SPRPair d} (hU : p.2.1.toWBT.bars = q.2.1.toWBT.bars)
    (hV : p.2.2.toRBT.toWBT.bars = q.2.2.toRBT.toWBT.bars) (hm : p.2.2.mark.1 = q.2.2.mark.1) :
    p = q := by
  rcases p with ⟨i₁, U₁, V₁⟩; rcases q with ⟨i₂, U₂, V₂⟩; dsimp only at hU hV hm
  have hi : i₁ = i₂ :=
    Subtype.ext (by rw [← V₁.toRBT.toWBT.sum_len, ← V₂.toRBT.toWBT.sum_len, hV])
  subst hi; congr 1; exact Prod.ext (SBT.ext (WBT.ext hU)) (markedRBT_ext hV hm)

private def sprBar {d : ℕ} (p : SPRPair d) : Bar :=
  p.2.2.toRBT.toWBT.bars.head (rbt_bars_nonempty (Finset.mem_Icc.mp p.1.2).1 p.2.2)
private theorem sprBar_cons_tail {d : ℕ} (p : SPRPair d) :
    sprBar p :: p.2.2.toRBT.toWBT.bars.tail = p.2.2.toRBT.toWBT.bars :=
  List.cons_head_tail (rbt_bars_nonempty (Finset.mem_Icc.mp p.1.2).1 p.2.2)
private theorem sprBar_markBound {d : ℕ} (p : SPRPair d) :
    p.2.2.toRBT.markBound = (sprBar p).lenNat :=
  rbt_markBound_eq_head_len (Finset.mem_Icc.mp p.1.2).1 p.2.2

private def sbtInsertBar {n m : ℕ} (U : SBT n) (B : Bar) (hnot : B ∉ U.toWBT.bars)
    (hm : n + B.lenNat = m) : SBT m :=
  let hstr := insertSorted_lt_pairwise ((WBT.isStrict_iff _).mp U.strict) hnot
  ⟨⟨U.toWBT.bars.takeWhile (fun y ↦ decide (y < B)) ++
      B :: U.toWBT.bars.dropWhile (fun y ↦ decide (y < B)),
    hstr.imp le_of_lt, by rw [insertSorted_lt_map_sum, U.toWBT.sum_len, hm]⟩,
    (WBT.isStrict_iff _).mpr hstr⟩

private def sprMoveUtoV {d : ℕ} (p : SPRPair d) (hmem : sprBar p ∈ p.2.1.toWBT.bars) :
    SPRPair d :=
  let hi : 0 < p.1.1 := (Finset.mem_Icc.mp p.1.2).1; let B := sprBar p
  let u' := p.2.1.toWBT.bars.erase B; let v' := B :: p.2.2.toRBT.toWBT.bars
  have hsumU : (u'.map Bar.lenNat).sum + B.lenNat = d - p.1.1 := by
    have hs := ((List.perm_cons_erase hmem).map Bar.lenNat).sum_eq
    rw [p.2.1.toWBT.sum_len, List.map_cons, List.sum_cons] at hs
    simpa [u', B, sprBar, add_comm] using hs.symm
  have hi'_le : p.1.1 + B.lenNat ≤ d := by have := (Finset.mem_Icc.mp p.1.2).2; omega
  have hU_sum : (u'.map Bar.lenNat).sum = d - (p.1.1 + B.lenNat) := by omega
  let i' := p.1.1 + B.lenNat
  have hU_sort : u'.Pairwise (· < ·) :=
    ((WBT.isStrict_iff _).mp p.2.1.strict).sublist List.erase_sublist
  have hV_sort : v'.Pairwise (· ≤ ·) := List.pairwise_cons.mpr
    ⟨fun x hx ↦ (rbt_mem_eq_head hi p.2.2 hx).symm.le, p.2.2.toRBT.toWBT.sorted⟩
  have hV_sum : (v'.map Bar.lenNat).sum = i' := by
    rw [List.map_cons, List.sum_cons, p.2.2.toRBT.toWBT.sum_len, Nat.add_comm]
  let V_wbt : WBT i' := ⟨v', hV_sort, hV_sum⟩
  let V_rbt : RBT i' := ⟨V_wbt, (WBT.isRect_iff V_wbt).mpr fun x hx y hy ↦
    ((List.mem_cons.mp hx).elim id (rbt_mem_eq_head hi p.2.2)).trans
      ((List.mem_cons.mp hy).elim id (rbt_mem_eq_head hi p.2.2)).symm⟩
  have hm_lt : p.2.2.mark.1 < V_rbt.markBound := by
    rw [RBT.markBound_def (T := V_rbt), show V_rbt.toWBT.bars = v' from rfl]
    change p.2.2.mark.1 < B.lenNat; rw [← sprBar_markBound p]; exact p.2.2.mark.2
  ⟨⟨i', Finset.mem_Icc.mpr ⟨by have := B.lenNat_pos; omega, hi'_le⟩⟩,
    ⟨⟨u', hU_sort.imp le_of_lt, hU_sum⟩, (WBT.isStrict_iff _).mpr hU_sort⟩,
    ⟨V_rbt, ⟨p.2.2.mark.1, hm_lt⟩⟩⟩

private def sprMoveVtoU {d : ℕ} (p : SPRPair d) (hnot : sprBar p ∉ p.2.1.toWBT.bars)
    (hlen : 1 < p.2.2.toRBT.toWBT.bars.length) : SPRPair d :=
  let hi : 0 < p.1.1 := (Finset.mem_Icc.mp p.1.2).1; let hne := rbt_bars_nonempty hi p.2.2
  let B := sprBar p; let v' := p.2.2.toRBT.toWBT.bars.tail
  have hcons : B :: v' = p.2.2.toRBT.toWBT.bars := List.cons_head_tail hne
  have hvne : v' ≠ [] := fun hnil ↦ by
    have := congrArg List.length hcons
    rw [hnil, List.length_cons, List.length_nil] at this; omega
  let i' := (v'.map Bar.lenNat).sum
  have hvsum : B.lenNat + i' = p.1.1 := by
    have hs := congrArg (fun xs ↦ (xs.map Bar.lenNat).sum) hcons
    rwa [p.2.2.toRBT.toWBT.sum_len, List.map_cons, List.sum_cons] at hs
  have hi'_le : i' ≤ d := by have := (Finset.mem_Icc.mp p.1.2).2; omega
  let V_wbt : WBT i' := ⟨v', p.2.2.toRBT.toWBT.sorted.sublist (List.tail_sublist _), rfl⟩
  let V_rbt : RBT i' := ⟨V_wbt, (WBT.isRect_iff V_wbt).mpr fun x hx y hy ↦
    (WBT.isRect_iff _).mp p.2.2.toRBT.isRect x (List.mem_of_mem_tail hx) y
      (List.mem_of_mem_tail hy)⟩
  have hV_mb : V_rbt.markBound = B.lenNat := by
    cases hv' : v' with
    | nil => exact absurd hv' hvne
    | cons x _ =>
      rw [RBT.markBound_def (T := V_rbt), show V_rbt.toWBT.bars = v' from rfl, hv']
      exact congrArg Bar.lenNat
        (rbt_mem_eq_head hi p.2.2 (hcons ▸ List.mem_cons_of_mem B (hv' ▸ List.mem_cons_self)))
  have hm : (d - p.1.1) + B.lenNat = d - i' := by have := (Finset.mem_Icc.mp p.1.2).2; omega
  ⟨⟨i', Finset.mem_Icc.mpr ⟨sum_len_pos_of_mem (List.head_mem hvne), hi'_le⟩⟩,
    sbtInsertBar p.2.1 B hnot hm,
    ⟨V_rbt, ⟨p.2.2.mark.1, hV_mb.symm ▸ rbt_markBound_eq_head_len hi p.2.2 ▸ p.2.2.mark.2⟩⟩⟩

private def sprInv {d : ℕ} (p : SPRPair d) : SPRPair d :=
  if hmem : sprBar p ∈ p.2.1.toWBT.bars then sprMoveUtoV p hmem
  else if hlen : 1 < p.2.2.toRBT.toWBT.bars.length then sprMoveVtoU p hmem hlen
  else p
private theorem sprInv_of_mem {d : ℕ} (p : SPRPair d) (hmem : sprBar p ∈ p.2.1.toWBT.bars) :
    sprInv p = sprMoveUtoV p hmem := by dsimp only [sprInv]; rw [dite_eq_left hmem]
private theorem sprInv_of_not_mem {d : ℕ} (p : SPRPair d) (hnot : sprBar p ∉ p.2.1.toWBT.bars)
    (hlen : 1 < p.2.2.toRBT.toWBT.bars.length) : sprInv p = sprMoveVtoU p hnot hlen := by
  dsimp only [sprInv]; rw [dite_eq_right hnot, dite_eq_left hlen]
private theorem sprInv_of_fix {d : ℕ} (p : SPRPair d) (hnot : sprBar p ∉ p.2.1.toWBT.bars)
    (hlen : ¬ 1 < p.2.2.toRBT.toWBT.bars.length) : sprInv p = p := by
  dsimp only [sprInv]; rw [dite_eq_right hnot, dite_eq_right hlen]

private theorem sprInv_invol {d : ℕ} (p : SPRPair d) : sprInv (sprInv p) = p := by
  let hi : 0 < p.1.1 := (Finset.mem_Icc.mp p.1.2).1; let hne := rbt_bars_nonempty hi p.2.2
  by_cases hmem : sprBar p ∈ p.2.1.toWBT.bars
  · rw [sprInv_of_mem p hmem]; set q := sprMoveUtoV p hmem
    have hq_not : sprBar q ∉ q.2.1.toWBT.bars :=
      notMem_erase_of_pairwise ((WBT.isStrict_iff _).mp p.2.1.strict) (sprBar p)
    have hq_len : 1 < q.2.2.toRBT.toWBT.bars.length := by
      change 1 < (sprBar p :: p.2.2.toRBT.toWBT.bars).length
      have := List.length_pos_of_ne_nil hne; rw [List.length_cons]; omega
    rw [sprInv_of_not_mem q hq_not hq_len]
    exact sprPair_ext (insertSorted_erase_eq ((WBT.isStrict_iff _).mp p.2.1.strict) hmem) rfl rfl
  · by_cases hlen : 1 < p.2.2.toRBT.toWBT.bars.length
    · rw [sprInv_of_not_mem p hmem hlen]; set q := sprMoveVtoU p hmem hlen
      have hcons := sprBar_cons_tail p
      have hq_head : sprBar q = sprBar p :=
        rbt_mem_eq_head hi p.2.2 (hcons ▸ List.mem_cons_of_mem (sprBar p) (List.head_mem _))
      have hq_mem : sprBar q ∈ q.2.1.toWBT.bars :=
        hq_head ▸ List.mem_append_right _ List.mem_cons_self
      rw [sprInv_of_mem q hq_mem]; refine sprPair_ext ?_ ?_ rfl
      · change q.2.1.toWBT.bars.erase _ = p.2.1.toWBT.bars
        rw [hq_head]; exact erase_insertSorted_eq
      · change _ :: q.2.2.toRBT.toWBT.bars = p.2.2.toRBT.toWBT.bars; rw [hq_head]; exact hcons
    · rw [sprInv_of_fix p hmem hlen, sprInv_of_fix p hmem hlen]

private theorem sprInv_monom {d : ℕ} (p : SPRPair d) : sprMonom (sprInv p) = sprMonom p := by
  simp only [sprMonom, SBT.monom_def, WBT.monom_def, MarkedRBT.monom_def, RBT.monom_def]
  let B := sprBar p; by_cases hmem : B ∈ p.2.1.toWBT.bars
  · rw [sprInv_of_mem p hmem]
    change ((p.2.1.toWBT.bars.erase B).map Bar.monom).sum +
      ((B :: p.2.2.toRBT.toWBT.bars).map Bar.monom).sum = _
    conv_rhs => rw [((List.perm_cons_erase hmem).map Bar.monom).sum_eq]
    simp only [List.map_cons, List.sum_cons]; rw [add_left_comm, ← add_assoc]
  · by_cases hlen : 1 < p.2.2.toRBT.toWBT.bars.length
    · rw [sprInv_of_not_mem p hmem hlen]
      change ((_ ++ B :: _).map Bar.monom).sum +
        (p.2.2.toRBT.toWBT.bars.tail.map Bar.monom).sum = _
      rw [insertSorted_lt_map_sum, add_assoc]
      conv_rhs => rw [← sprBar_cons_tail p, List.map_cons, List.sum_cons]
    · rw [sprInv_of_fix p hmem hlen]

private theorem sprInv_sgn (R : Type*) [CommRing R] {d : ℕ} (p : SPRPair d)
    (hne : sprInv p ≠ p) : (sprInv p).2.1.sgn R = -p.2.1.sgn R := by
  simp only [SBT.sgn_def]; by_cases hmem : sprBar p ∈ p.2.1.toWBT.bars
  · rw [sprInv_of_mem p hmem]
    have hperm := (List.perm_cons_erase hmem).length_eq; rw [List.length_cons] at hperm
    change (-1 : R) ^ (p.2.1.toWBT.bars.erase (sprBar p)).length = _
    rw [hperm, pow_succ, mul_neg_one, neg_neg]
  · by_cases hlen : 1 < p.2.2.toRBT.toWBT.bars.length
    · rw [sprInv_of_not_mem p hmem hlen]; change (-1 : R) ^ (_ ++ sprBar p :: _).length = _
      rw [insertSorted_lt_length, pow_succ, mul_neg_one]
    · exact absurd (sprInv_of_fix p hmem hlen) hne

private theorem sprInv_fix_iff {d : ℕ} (p : SPRPair d) :
    sprInv p = p ↔ (sprBar p ∉ p.2.1.toWBT.bars ∧ p.2.2.toRBT.toWBT.bars.length = 1) := by
  have hvpos : 0 < p.2.2.toRBT.toWBT.bars.length :=
    List.length_pos_of_ne_nil (rbt_bars_nonempty (Finset.mem_Icc.mp p.1.2).1 p.2.2)
  refine ⟨fun hfix ↦ ?_, fun ⟨hnot, hlen1⟩ ↦ sprInv_of_fix p hnot (by omega)⟩
  have hlen := congrArg (fun q : SPRPair d ↦ q.2.2.toRBT.toWBT.bars.length) hfix
  by_cases hmem : sprBar p ∈ p.2.1.toWBT.bars
  · rw [sprInv_of_mem p hmem] at hlen
    change (_ :: p.2.2.toRBT.toWBT.bars).length = _ at hlen; rw [List.length_cons] at hlen; omega
  · by_cases hlen' : 1 < p.2.2.toRBT.toWBT.bars.length
    · rw [sprInv_of_not_mem p hmem hlen'] at hlen
      change p.2.2.toRBT.toWBT.bars.tail.length = _ at hlen; rw [List.length_tail] at hlen; omega
    · exact ⟨hmem, by omega⟩

private def sprFixToMarkedSBT {d : ℕ} (x : {p : SPRPair d // sprInv p = p}) : MarkedSBT d :=
  let p := x.1; let hfix := (sprInv_fix_iff p).mp x.2
  let hi : 0 < p.1.1 := (Finset.mem_Icc.mp p.1.2).1; let B := sprBar p
  let u₁ := p.2.1.toWBT.bars.takeWhile fun y ↦ decide (y < B)
  let u₂ := p.2.1.toWBT.bars.dropWhile fun y ↦ decide (y < B)
  have hV_eq : p.2.2.toRBT.toWBT.bars = [B] := rbt_eq_singleton_of_len_one hi p.2.2 hfix.2
  have hB_len : B.lenNat = p.1.1 := by
    have hs := p.2.2.toRBT.toWBT.sum_len
    rwa [hV_eq, List.map_singleton, List.sum_singleton] at hs
  let S := sbtInsertBar p.2.1 B hfix.1 (by have := (Finset.mem_Icc.mp p.1.2).2; omega)
  have hrow : u₁.length < (u₁ ++ B :: u₂).length := by
    rw [List.length_append, List.length_cons]; omega
  have hbar : S.toWBT.bars[u₁.length]'hrow = B :=
    getElem_append_head u₁ (B :: u₂) (List.cons_ne_nil _ _) hrow
  have hcol : p.2.2.mark.1 < (S.toWBT.bars[u₁.length]'hrow).lenNat := by
    rw [hbar, ← sprBar_markBound p]; exact p.2.2.mark.2
  ⟨S, ⟨u₁.length, hrow, p.2.2.mark.1, hcol⟩⟩

private def markedSBTToSprFix {d : ℕ} (T : MarkedSBT d) : {p : SPRPair d // sprInv p = p} :=
  let l := T.toSBT.toWBT.bars; let r := T.mark.row; let hr := T.mark.row_lt; let B := l[r]'hr
  let above := l.take r; let below := l.drop (r + 1); let u := above ++ below
  have hstr : l.Pairwise (· < ·) := (WBT.isStrict_iff _).mp T.toSBT.strict
  have hsplit : l = above ++ B :: below :=
    (List.take_append_drop r l).symm.trans (by rw [List.drop_eq_getElem_cons hr])
  have habove_lt : ∀ x ∈ above, x < B := pairwise_take_getElem hstr hr
  have hbelow_gt : ∀ x ∈ below, B < x := pairwise_getElem_drop_succ hstr hr
  have hnot : B ∉ u := fun h ↦ (List.mem_append.mp h).elim
    (fun ha ↦ (lt_irrefl B) (habove_lt B ha)) (fun hb ↦ (lt_irrefl B) (hbelow_gt B hb))
  have hU_sort : u.Pairwise (· < ·) := List.pairwise_append.mpr
    ⟨hstr.sublist (List.take_sublist r l), hstr.sublist (List.drop_sublist (r + 1) l),
      fun x hx y hy ↦ lt_trans (habove_lt x hx) (hbelow_gt y hy)⟩
  have hsum_all : (above.map Bar.lenNat).sum + B.lenNat + (below.map Bar.lenNat).sum = d := by
    have hs := congrArg (fun xs ↦ (xs.map Bar.lenNat).sum) hsplit
    rw [T.toSBT.toWBT.sum_len, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons] at hs; omega
  have hU_sum : (u.map Bar.lenNat).sum = d - B.lenNat := by
    rw [List.map_append, List.sum_append]; omega
  let V_wbt : WBT B.lenNat := ⟨[B], List.pairwise_singleton _ _, by simp⟩
  let V_rbt : RBT B.lenNat := ⟨V_wbt, (WBT.isRect_iff V_wbt).mpr (by simp [V_wbt])⟩
  have hV_mb : V_rbt.markBound = B.lenNat := by rw [RBT.markBound_def]
  let p : SPRPair d := ⟨⟨B.lenNat, Finset.mem_Icc.mpr ⟨B.lenNat_pos, by omega⟩⟩,
    ⟨⟨u, hU_sort.imp le_of_lt, hU_sum⟩, (WBT.isStrict_iff _).mpr hU_sort⟩,
    ⟨V_rbt, ⟨T.mark.col, hV_mb.symm ▸ T.mark.col_lt⟩⟩⟩
  ⟨p, (sprInv_fix_iff p).mpr ⟨hnot, rfl⟩⟩

private theorem markedSBTToSprFix_sprFixToMarkedSBT {d : ℕ}
    (x : {p : SPRPair d // sprInv p = p}) : markedSBTToSprFix (sprFixToMarkedSBT x) = x := by
  let p := x.1; have hfix := (sprInv_fix_iff p).mp x.2; let B := sprBar p
  let u₁ := p.2.1.toWBT.bars.takeWhile fun y ↦ decide (y < B)
  let u₂ := p.2.1.toWBT.bars.dropWhile fun y ↦ decide (y < B)
  have hV_eq : p.2.2.toRBT.toWBT.bars = [B] :=
    rbt_eq_singleton_of_len_one (Finset.mem_Icc.mp p.1.2).1 p.2.2 hfix.2
  refine Subtype.ext (sprPair_ext ?_ ?_ rfl)
  · change (u₁ ++ B :: u₂).take u₁.length ++ (u₁ ++ B :: u₂).drop (u₁.length + 1) =
      p.2.1.toWBT.bars
    rw [List.take_left' rfl, show u₁ ++ B :: u₂ = (u₁ ++ [B]) ++ u₂ from by simp,
      List.drop_left' (by simp), List.takeWhile_append_dropWhile]
  · simp only [markedSBTToSprFix, sprFixToMarkedSBT, sbtInsertBar,
      List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
    exact hV_eq.symm

private theorem sprFixToMarkedSBT_markedSBTToSprFix {d : ℕ} (T : MarkedSBT d) :
    sprFixToMarkedSBT (markedSBTToSprFix T) = T := by
  let l := T.toSBT.toWBT.bars; let r := T.mark.row; let hr := T.mark.row_lt; let B := l[r]'hr
  let above := l.take r; let below := l.drop (r + 1)
  have hstr : l.Pairwise (· < ·) := (WBT.isStrict_iff _).mp T.toSBT.strict
  have ht : (above ++ below).takeWhile (fun y ↦ decide (y < B)) = above :=
    takeWhile_append_of_forall _ (fun x hx ↦ decide_eq_true (pairwise_take_getElem hstr hr x hx))
      fun x hx ↦ decide_eq_false (not_lt.mpr (pairwise_getElem_drop_succ hstr hr x hx).le)
  have hd : (above ++ below).dropWhile (fun y ↦ decide (y < B)) = below :=
    dropWhile_append_of_forall _ (fun x hx ↦ decide_eq_true (pairwise_take_getElem hstr hr x hx))
      fun x hx ↦ decide_eq_false (not_lt.mpr (pairwise_getElem_drop_succ hstr hr x hx).le)
  refine markedSBT_ext ?_ ?_ rfl
  · change (above ++ below).takeWhile (fun y ↦ decide (y < B)) ++
      B :: (above ++ below).dropWhile (fun y ↦ decide (y < B)) = l
    rw [ht, hd, ← List.drop_eq_getElem_cons hr, List.take_append_drop]
  · change ((above ++ below).takeWhile (fun y ↦ decide (y < B))).length = r
    rw [ht, List.length_take, Nat.min_eq_left hr.le]

private def sprFixEquivMarkedSBT (d : ℕ) : {p : SPRPair d // sprInv p = p} ≃ MarkedSBT d :=
  ⟨sprFixToMarkedSBT, markedSBTToSprFix, markedSBTToSprFix_sprFixToMarkedSBT,
    sprFixToMarkedSBT_markedSBTToSprFix⟩

private theorem sprFixEquivMarkedSBT_monom {d : ℕ} (x : {p : SPRPair d // sprInv p = p}) :
    (sprFixEquivMarkedSBT d x).monom = sprMonom x.1 := by
  have hfix := (sprInv_fix_iff x.1).mp x.2
  have hV_eq : x.1.2.2.toRBT.toWBT.bars = [sprBar x.1] :=
    rbt_eq_singleton_of_len_one (Finset.mem_Icc.mp x.1.1.2).1 x.1.2.2 hfix.2
  rw [MarkedSBT.monom_def, SBT.monom_def, WBT.monom_def, sprMonom, SBT.monom_def, WBT.monom_def,
    MarkedRBT.monom_def, RBT.monom_def, WBT.monom_def]
  simp only [sprFixEquivMarkedSBT, Equiv.coe_fn_mk, sprFixToMarkedSBT, sbtInsertBar]
  change ((_ ++ sprBar x.1 :: _).map Bar.monom).sum =
    (x.1.2.1.toWBT.bars.map Bar.monom).sum + (x.1.2.2.toRBT.toWBT.bars.map Bar.monom).sum
  rw [insertSorted_lt_map_sum]; conv_rhs => rw [hV_eq, List.map_singleton, List.sum_singleton]

private theorem sprFixEquivMarkedSBT_sgn (R : Type*) [CommRing R] {d : ℕ}
    (x : {p : SPRPair d // sprInv p = p}) :
    -((sprFixEquivMarkedSBT d x).sgn R) = x.1.2.1.sgn R := by
  simp only [MarkedSBT.sgn_def, SBT.sgn_def, sprFixEquivMarkedSBT, Equiv.coe_fn_mk,
    sprFixToMarkedSBT, sbtInsertBar]
  rw [insertSorted_lt_length, pow_succ, mul_neg_one, neg_neg]

/-- Power-sum recursion `d • E_d = -∑ i = 1..d, E_{d - i} * P_i` in `PSym R`. -/
theorem nsmul_EGen_eq_neg_sum_EGen_mul_PGen (R : Type*) [CommRing R] (d : ℕ) :
    (d : R) • EGen R d = -∑ i ∈ Finset.Icc 1 d, EGen R (d - i) * PGen R i := by
  have h := PSym.eq_of_fiber_involution_equiv (sprFiber d) (markedSbtFiber d)
    (fun _ _ ↦ mem_sprFiber_iff) (fun _ _ ↦ mem_markedSbtFiber_iff)
    (fun p ↦ p.2.1.sgn R) (fun T ↦ -(T.sgn R)) (coeff_sum_EGen_mul_PGen R d)
    (fun e ↦ by rw [NegMemClass.coe_neg, map_neg, coeff_nsmul_EGen_eq_sum_markedSbtFiber,
      Finset.sum_neg_distrib])
    sprInv sprInv_invol sprInv_monom (fun p hne ↦ sprInv_sgn R p hne)
    (sprFixEquivMarkedSBT d) sprFixEquivMarkedSBT_monom (fun x ↦ sprFixEquivMarkedSBT_sgn R x)
  rw [h, neg_neg]

end Papers.arxiv_2510_12723
