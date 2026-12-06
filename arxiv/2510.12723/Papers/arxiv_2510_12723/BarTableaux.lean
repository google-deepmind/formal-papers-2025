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

public import Papers.arxiv_2510_12723.PSymAlgebra
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Multiset.Sort
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
import Mathlib.Data.Finsupp.Multiset

/-!
# Combinatorial Bar Tableau Models for Polysymmetric Bases

Formalizes Section 2 (`psymTM_draft7.tex`, lines 327-423) of `arXiv:2510.12723v1` on `PSym R` under
standard Lean axioms: bars (`Bar`), cell marks (`CellMark`), single bar tableaux (`WBT`, `SBT`,
`RBT`, `MarkedRBT`, `MarkedWBT`, `MarkedSBT`), poly bar tableaux (`PWBT`, `PSBT`, `PRBT`),
scanning order (`PWBT.scanBars`, `PWBT.occursAfter`), marked poly bar tableaux (`MarkedPWBT`,
`MarkedPSBT`, `MarkedPRBT`), finite monomial fibers (`*Fiber`), bijection and sign-reversing
involution transfer theorems, and Lemmas `lem:btinterps`, `lem:pbtinterps`, `lem:markedinterps`.
-/

public section

namespace Papers.arxiv_2510_12723

open Finset MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

/-! ### Monomial-Fiber Formal Sums, Bijections, and Sign-Reversing Involutions -/

/-- Monomial exponent vector in variables `x_{i, j}` (`i, j : ℕ+`). -/
abbrev MonoExp : Type := (ℕ+ × ℕ+) →₀ ℕ

/-- Formal topological sum `g = ∑_a w(a) x^{m(a)}` in `WithPiTopology` from finite fiber sums. -/
theorem hasSum_monomial_of_fiber {R α : Type*} [CommRing R] [TopologicalSpace R]
    (m : α → MonoExp) (fib : MonoExp → Finset α) (hfib : ∀ a e, a ∈ fib e ↔ m a = e) (w : α → R)
    (g : MvPowerSeries (ℕ+ × ℕ+) R) (hcoeff : ∀ e, g.coeff e = ∑ a ∈ fib e, w a) :
    HasSum (fun a ↦ MvPowerSeries.monomial (m a) (w a)) g := by
  classical
  rw [MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]; intro e; rw [hcoeff e]
  have hz : ∀ a ∉ fib e, (MvPowerSeries.monomial (m a) (w a)).coeff e = 0 := fun a ha ↦
    MvPowerSeries.coeff_monomial_ne (fun h ↦ ha ((hfib a e).mpr h.symm)) (w a)
  have hs : ∑ a ∈ fib e, (MvPowerSeries.monomial (m a) (w a)).coeff e = ∑ a ∈ fib e, w a :=
    Finset.sum_congr rfl fun a ha ↦ by rw [(hfib a e).mp ha, MvPowerSeries.coeff_monomial_same]
  rw [← hs]; exact hasSum_sum_of_ne_finset_zero hz

/-- Sign-reversing involution cancellation on a `Finset` in any additive commutative group. -/
theorem sum_involution_fix {α M : Type*} [AddCommGroup M] (s : Finset α) (w : α → M)
    (σ : α → α) [DecidablePred fun a ↦ σ a = a] (hmem : ∀ a ∈ s, σ a ∈ s)
    (hinv : ∀ a ∈ s, σ (σ a) = a) (hneg : ∀ a ∈ s, σ a ≠ a → w (σ a) = -w a) :
    ∑ a ∈ s, w a = ∑ a ∈ s.filter (fun a ↦ σ a = a), w a := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not s (fun a ↦ σ a = a)]
  suffices h0 : ∑ a ∈ s.filter (fun a ↦ ¬ σ a = a), w a = 0 by rw [h0, add_zero]
  exact Finset.sum_involution (fun a _ ↦ σ a)
    (fun a ha ↦ by rw [hneg a (mem_filter.mp ha).1 (mem_filter.mp ha).2, add_neg_cancel])
    (fun _ ha _ ↦ (mem_filter.mp ha).2)
    (fun a ha ↦ mem_filter.mpr ⟨hmem a (mem_filter.mp ha).1,
      fun h ↦ (mem_filter.mp ha).2 ((hinv a (mem_filter.mp ha).1).symm.trans h).symm⟩)
    (fun a ha ↦ hinv a (mem_filter.mp ha).1)

/-- Monomial- and weight-preserving equivalence identifies finite monomial-fiber sums. -/
theorem sum_fiber_congr_equiv {α β M : Type*} [AddCommMonoid M] {mA : α → MonoExp}
    {mB : β → MonoExp} (fibA : MonoExp → Finset α) (fibB : MonoExp → Finset β)
    (hA : ∀ a e, a ∈ fibA e ↔ mA a = e) (hB : ∀ b e, b ∈ fibB e ↔ mB b = e)
    (wA : α → M) (wB : β → M) (φ : α ≃ β)
    (hm : ∀ a, mB (φ a) = mA a) (hw : ∀ a, wB (φ a) = wA a) (e : MonoExp) :
    ∑ a ∈ fibA e, wA a = ∑ b ∈ fibB e, wB b :=
  Finset.sum_bij (fun a _ ↦ φ a) (fun a ha ↦ (hB (φ a) e).mpr ((hm a).trans ((hA a e).mp ha)))
    (fun _ _ _ _ h ↦ φ.injective h)
    (fun b hb ↦ ⟨φ.symm b, (hA _ e).mpr (by rw [← hm, φ.apply_symm_apply]; exact (hB b e).mp hb),
      φ.apply_symm_apply b⟩) fun a _ ↦ (hw a).symm

/-- Monomial-preserving sign-reversing involution reduces a fiber sum to its fixed points. -/
theorem sum_fiber_involution {α M : Type*} [AddCommGroup M] {mA : α → MonoExp}
    (fibA : MonoExp → Finset α) (hA : ∀ a e, a ∈ fibA e ↔ mA a = e) (wA : α → M) (σ : α → α)
    [DecidablePred fun a ↦ σ a = a] (hinv : ∀ a, σ (σ a) = a) (hm : ∀ a, mA (σ a) = mA a)
    (hneg : ∀ a, σ a ≠ a → wA (σ a) = -wA a) (e : MonoExp) :
    ∑ a ∈ fibA e, wA a = ∑ a ∈ (fibA e).filter (fun a ↦ σ a = a), wA a :=
  sum_involution_fix (fibA e) wA σ (fun a ha ↦ (hA (σ a) e).mpr ((hm a).trans ((hA a e).mp ha)))
    (fun a _ ↦ hinv a) (fun a _ ↦ hneg a)

/-- Sign-reversing involution combined with a fixed-point equivalence identifies fiber sums. -/
theorem sum_fiber_involution_equiv {α β M : Type*} [AddCommGroup M] {mA : α → MonoExp}
    {mB : β → MonoExp} (fibA : MonoExp → Finset α) (fibB : MonoExp → Finset β)
    (hA : ∀ a e, a ∈ fibA e ↔ mA a = e) (hB : ∀ b e, b ∈ fibB e ↔ mB b = e)
    (wA : α → M) (wB : β → M) (σ : α → α) (hinv : ∀ a, σ (σ a) = a) (hmσ : ∀ a, mA (σ a) = mA a)
    (hneg : ∀ a, σ a ≠ a → wA (σ a) = -wA a) (φ : {a : α // σ a = a} ≃ β)
    (hmφ : ∀ x, mB (φ x) = mA x.1) (hwφ : ∀ x, wB (φ x) = wA x.1) (e : MonoExp) :
    ∑ a ∈ fibA e, wA a = ∑ b ∈ fibB e, wB b := by
  classical
  rw [sum_fiber_involution fibA hA wA σ hinv hmσ hneg e]
  exact Finset.sum_bij (fun a ha ↦ φ ⟨a, (mem_filter.mp ha).2⟩)
    (fun a ha ↦ (hB _ e).mpr ((hmφ _).trans ((hA a e).mp (mem_filter.mp ha).1)))
    (fun _ _ _ _ h ↦ congrArg Subtype.val (φ.injective h))
    (fun b hb ↦ ⟨(φ.symm b).1, mem_filter.mpr ⟨(hA _ e).mpr
      (by rw [← hmφ (φ.symm b), φ.apply_symm_apply]; exact (hB b e).mp hb), (φ.symm b).2⟩,
      φ.apply_symm_apply b⟩) fun a ha ↦ (hwφ ⟨a, (mem_filter.mp ha).2⟩).symm

/-- Equality in `PSym R` from a monomial- and weight-preserving equivalence of fibers. -/
theorem PSym.eq_of_fiber_equiv {R α β : Type*} [CommRing R] {f g : PSym R} {mA : α → MonoExp}
    {mB : β → MonoExp} (fibA : MonoExp → Finset α) (fibB : MonoExp → Finset β)
    (hA : ∀ a e, a ∈ fibA e ↔ mA a = e) (hB : ∀ b e, b ∈ fibB e ↔ mB b = e) (wA : α → R)
    (wB : β → R) (hf : ∀ e, f.1.coeff e = ∑ a ∈ fibA e, wA a)
    (hg : ∀ e, g.1.coeff e = ∑ b ∈ fibB e, wB b) (φ : α ≃ β) (hm : ∀ a, mB (φ a) = mA a)
    (hw : ∀ a, wB (φ a) = wA a) : f = g :=
  PSym.ext fun e ↦ (hf e).trans ((sum_fiber_congr_equiv fibA fibB hA hB wA wB φ hm hw e).trans
    (hg e).symm)

/-- Equality in `PSym R` from a sign-reversing involution and fixed-point bijection on fibers. -/
theorem PSym.eq_of_fiber_involution_equiv {R α β : Type*} [CommRing R] {f g : PSym R}
    {mA : α → MonoExp} {mB : β → MonoExp} (fibA : MonoExp → Finset α) (fibB : MonoExp → Finset β)
    (hA : ∀ a e, a ∈ fibA e ↔ mA a = e) (hB : ∀ b e, b ∈ fibB e ↔ mB b = e) (wA : α → R)
    (wB : β → R) (hf : ∀ e, f.1.coeff e = ∑ a ∈ fibA e, wA a)
    (hg : ∀ e, g.1.coeff e = ∑ b ∈ fibB e, wB b) (σ : α → α) (hinv : ∀ a, σ (σ a) = a)
    (hmσ : ∀ a, mA (σ a) = mA a) (hneg : ∀ a, σ a ≠ a → wA (σ a) = -wA a)
    (φ : {a : α // σ a = a} ≃ β) (hmφ : ∀ x, mB (φ x) = mA x.1) (hwφ : ∀ x, wB (φ x) = wA x.1) :
    f = g :=
  PSym.ext fun e ↦ (hf e).trans
    ((sum_fiber_involution_equiv fibA fibB hA hB wA wB σ hinv hmσ hneg φ hmφ hwφ e).trans
      (hg e).symm)

private theorem sum_fin_getElem {α : Type*} (l : List α) (f : α → ℕ) :
    (∑ i : Fin l.length, f l[i.1]) = (l.map f).sum := by
  induction l with | nil => simp | cons _ _ ih => simp [Fin.sum_univ_succ, ih]

private noncomputable def scaleFiber {α : Type*} (r : ℕ+) (fib : MonoExp → Finset α)
    (e : MonoExp) : Finset α :=
  if ∀ p ∈ e.support, (r : ℕ) ∣ e p then fib (e.mapRange (· / (r : ℕ)) (Nat.zero_div _)) else ∅

private theorem mem_scaleFiber_iff {α : Type*} {m : α → MonoExp} (r : ℕ+)
    (fib : MonoExp → Finset α) (hfib : ∀ a e, a ∈ fib e ↔ m a = e) (a : α) (e : MonoExp) :
    a ∈ scaleFiber r fib e ↔ (r : ℕ) • m a = e := by
  unfold scaleFiber; split_ifs with hdvd
  · rw [hfib]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h]; ext p; exact if hp : p ∈ e.support then Nat.mul_div_cancel' (hdvd p hp) else by
        simp [Finsupp.notMem_support_iff.mp hp]
    · rw [← h]; ext p; simp [Nat.mul_div_cancel_left _ r.pos]
  · simp only [Finset.notMem_empty, false_iff]
    exact fun h ↦ hdvd fun p _ ↦ h ▸ dvd_mul_right (r : ℕ) (m a p)

private theorem coeff_adamsHom_eq_sum_scaleFiber {R α : Type*} [CommRing R] (r : ℕ+) {g : PSym R}
    (fib : MonoExp → Finset α) (w : α → R) (hg : ∀ e, g.1.coeff e = ∑ a ∈ fib e, w a)
    (e : MonoExp) : (adamsHom r g).1.coeff e = ∑ a ∈ scaleFiber r fib e, w a := by
  classical
  change (expand (r : ℕ) r.ne_zero g.1).coeff e = _; unfold scaleFiber
  by_cases hdvd : ∀ p ∈ e.support, (r : ℕ) ∣ e p
  · rw [ite_eq_left hdvd]
    have hm : (r : ℕ) • e.mapRange (· / (r : ℕ)) (Nat.zero_div _) = e := Finsupp.ext fun p ↦
      Nat.mul_div_cancel' (if hp : p ∈ e.support then hdvd p hp else
        (Finsupp.notMem_support_iff.mp hp).symm ▸ dvd_zero _)
    conv_lhs => rw [← hm]
    rw [coeff_expand_smul, hg]
  · rw [ite_eq_right hdvd, Finset.sum_empty]; push Not at hdvd
    rcases hdvd with ⟨_, _, hp⟩; exact coeff_expand_of_not_dvd _ r.ne_zero g.1 hp

private def finConsEquiv {α : Type*} {b : α} {bs : List α} (β : α → Type*) :
    (β b × ((i : Fin bs.length) → β bs[i.1])) ≃
      ((i : Fin (b :: bs).length) → β (b :: bs)[i.1]) :=
  ⟨fun p i ↦ Fin.cases p.1 (fun j ↦ p.2 j) i, fun f ↦ (f 0, fun j ↦ f j.succ),
    fun _ ↦ Prod.ext rfl (funext fun _ ↦ rfl),
    fun _ ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i⟩

private theorem tuplePart_pairwiseDisjoint {β γ : Type*} {m₁ : β → MonoExp} {m₂ : γ → MonoExp}
    {r : ℕ+} {fib₁ : MonoExp → Finset β} {fib₂ : MonoExp → Finset γ}
    (h₁ : ∀ a e, a ∈ fib₁ e ↔ m₁ a = e) (h₂ : ∀ c e, c ∈ fib₂ e ↔ m₂ c = e) (e : MonoExp) :
    (Finset.antidiagonal e : Set (MonoExp × MonoExp)).PairwiseDisjoint
      fun x ↦ scaleFiber r fib₁ x.1 ×ˢ fib₂ x.2 :=
  fun x _ y _ hxy ↦ Finset.disjoint_left.mpr fun p hx hy ↦ by
    rw [mem_product, mem_scaleFiber_iff _ _ h₁, h₂] at hx hy
    exact hxy (Prod.ext (hx.1.symm.trans hy.1) (hx.2.symm.trans hy.2))

private noncomputable def tupleFiberSub {β : ℕ → Type*} (m : (d : ℕ) → β d → MonoExp)
    (fib : (d : ℕ) → MonoExp → Finset (β d)) (hfib : ∀ d a e, a ∈ fib d e ↔ m d a = e) :
    (l : List PolyBlock) → (e : MonoExp) →
      {s : Finset ((i : Fin l.length) → β (l[i.1].deg : ℕ)) //
        ∀ t, t ∈ s ↔ (∑ i : Fin l.length, (l[i.1].mult : ℕ) • m (l[i.1].deg : ℕ) (t i)) = e}
  | [], e =>
    if he : e = 0 then ⟨{fun i ↦ Fin.elim0 i}, fun t ↦ by
      have ht : t = fun i ↦ Fin.elim0 i := funext fun i ↦ Fin.elim0 i; simp [ht, he]⟩
    else ⟨∅, fun _ ↦ by simp [Ne.symm he]⟩
  | b :: bs, e =>
    let ih := tupleFiberSub m fib hfib bs
    ⟨((Finset.antidiagonal e).disjiUnion
        (fun x ↦ scaleFiber b.mult (fib (b.deg : ℕ)) x.1 ×ˢ (ih x.2).1)
        (tuplePart_pairwiseDisjoint (hfib _) (fun c d ↦ (ih d).2 c) e)).map
        (finConsEquiv (fun x : PolyBlock ↦ β (x.deg : ℕ))).toEmbedding, fun t ↦ by
      let p := (finConsEquiv (fun x : PolyBlock ↦ β (x.deg : ℕ))).symm t
      have hsum : (∑ i : Fin (b :: bs).length,
          ((b :: bs)[i.1].mult : ℕ) • m ((b :: bs)[i.1].deg : ℕ) (t i)) =
          (b.mult : ℕ) • m (b.deg : ℕ) p.1 +
            ∑ j : Fin bs.length, (bs[j.1].mult : ℕ) • m (bs[j.1].deg : ℕ) (p.2 j) :=
        Fin.sum_univ_succ _
      rw [hsum, Finset.mem_map_equiv, Finset.mem_disjiUnion]
      change (∃ a ∈ antidiagonal e, p ∈ scaleFiber b.mult (fib (b.deg : ℕ)) a.1 ×ˢ (ih a.2).1) ↔ _
      simp only [Finset.mem_antidiagonal, mem_product,
        mem_scaleFiber_iff b.mult (fib _) (hfib _), (ih _).2, Prod.exists]
      exact ⟨fun ⟨_, _, he, h1, h2⟩ ↦ by rw [← he, ← h1, ← h2], fun h ↦ ⟨_, _, h, rfl, rfl⟩⟩⟩

private theorem coeff_prod_evalBlock_eq_sum_tupleFiber {R : Type*} [CommRing R] {β : ℕ → Type*}
    (F : ℕ → PSym R) (m : (d : ℕ) → β d → MonoExp) (fib : (d : ℕ) → MonoExp → Finset (β d))
    (hfib : ∀ d a e, a ∈ fib d e ↔ m d a = e) (w : (d : ℕ) → β d → R)
    (hF : ∀ d e, (F d).1.coeff e = ∑ a ∈ fib d e, w d a) :
    ∀ (l : List PolyBlock) (e : MonoExp), ((l.map (evalBlock F)).prod).1.coeff e =
      ∑ t ∈ (tupleFiberSub m fib hfib l e).1, ∏ i : Fin l.length, w (l[i.1].deg : ℕ) (t i)
  | [], e => by
    rw [tupleFiberSub]; simp only [List.map_nil, List.prod_nil, OneMemClass.coe_one, coeff_one]
    split_ifs <;> simp
  | b :: bs, e => by
    rw [tupleFiberSub]
    simp only [List.map_cons, List.prod_cons, Subalgebra.coe_mul, coeff_mul, evalBlock_def]
    rw [Finset.sum_map, Finset.sum_disjiUnion]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [coeff_adamsHom_eq_sum_scaleFiber b.mult (fib (b.deg : ℕ)) (w (b.deg : ℕ))
      (hF (b.deg : ℕ)) x.1, coeff_prod_evalBlock_eq_sum_tupleFiber F m fib hfib w hF bs x.2,
      Finset.sum_mul_sum, ← Finset.sum_product']
    exact Finset.sum_congr rfl fun p _ ↦ by simp only [List.length_cons, Fin.prod_univ_succ]; rfl

/-! ### Bars, Cell Marks, and Single Bar Tableaux (`WBT`, `SBT`, `RBT`) -/

/-- A bar of positive length `len` whose cells all carry positive label `label`
(`x_{len, label}`). -/
@[ext] structure Bar where
  /-- Number of cells in the bar. -/
  len : ℕ+
  /-- Common natural-number label of the cells in the bar. -/
  label : ℕ+
  deriving DecidableEq

namespace Bar

/-- Length of a bar as a natural number. -/
@[expose] def lenNat (b : Bar) : ℕ := (b.len : ℕ)
/-- Underlying pair `(len, label)` of positive integers. -/
@[expose] def toPair (b : Bar) : ℕ+ × ℕ+ := (b.len, b.label)
/-- Construct a bar from a pair `(len, label)` of positive integers. -/
@[expose] def ofPair (p : ℕ+ × ℕ+) : Bar := ⟨p.1, p.2⟩
@[simp] theorem lenNat_apply (b : Bar) : b.lenNat = (b.len : ℕ) := rfl
theorem lenNat_pos (b : Bar) : 0 < b.lenNat := b.len.pos
theorem toPair_def (b : Bar) : b.toPair = (b.len, b.label) := rfl
@[simp] theorem toPair_ofPair (p : ℕ+ × ℕ+) : (ofPair p).toPair = p := rfl
@[simp] theorem ofPair_toPair (b : Bar) : ofPair b.toPair = b := rfl
@[simp] theorem ofPair_len (p : ℕ+ × ℕ+) : (ofPair p).len = p.1 := rfl
@[simp] theorem ofPair_label (p : ℕ+ × ℕ+) : (ofPair p).label = p.2 := rfl
/-- Canonical equivalence between `Bar` and `ℕ+ × ℕ+`. -/
@[expose] def pairEquiv : Bar ≃ ℕ+ × ℕ+ := ⟨toPair, ofPair, ofPair_toPair, toPair_ofPair⟩
@[simp] theorem pairEquiv_apply (b : Bar) : pairEquiv b = b.toPair := rfl
@[simp] theorem pairEquiv_symm_apply (p : ℕ+ × ℕ+) : pairEquiv.symm p = ofPair p := rfl
/-- Monomial exponent vector `Finsupp.single (len, label) 1` of a single bar. -/
noncomputable def monom (b : Bar) : MonoExp := Finsupp.single b.toPair 1
theorem monom_def (b : Bar) : b.monom = Finsupp.single b.toPair 1 := by rfl
@[simp] theorem monoDeg_monom (b : Bar) : monoDeg b.monom = (b.len : ℕ) := by
  simp [b.monom_def, toPair]
@[simp] theorem degree_monom (b : Bar) : b.monom.degree = 1 := by simp [b.monom_def]

/-- Top-to-bottom weak bar tableau linear order on `Bar`. -/
instance instLinearOrder : LinearOrder Bar where
  le a b := b.len < a.len ∨ (a.len = b.len ∧ a.label ≤ b.label)
  le_refl _ := Or.inr ⟨rfl, le_rfl⟩
  le_trans _ _ _ hab hbc := by
    rcases hab with h1 | ⟨h1e, h1l⟩ <;> rcases hbc with h2 | ⟨h2e, h2l⟩
    exacts [Or.inl (lt_trans h2 h1), Or.inl (h2e ▸ h1), Or.inl (h1e.symm ▸ h2),
      Or.inr ⟨h1e.trans h2e, le_trans h1l h2l⟩]
  le_antisymm _ _ hab hba := by
    rcases hab with h1 | ⟨h1e, h1l⟩ <;> rcases hba with h2 | ⟨h2e, h2l⟩
    exacts [absurd (lt_trans h1 h2) (lt_irrefl _), absurd h1 (h2e ▸ lt_irrefl _),
      absurd h2 (h1e ▸ lt_irrefl _), Bar.ext h1e (le_antisymm h1l h2l)]
  le_total a b := by
    rcases lt_trichotomy a.len b.len with h | h | h
    · exact Or.inr (Or.inl h)
    · exact (le_total a.label b.label).elim (Or.inl ∘ Or.inr ∘ And.intro h)
        (Or.inr ∘ Or.inr ∘ And.intro h.symm)
    · exact Or.inl (Or.inl h)
  toDecidableLE a b :=
    inferInstanceAs (Decidable (b.len < a.len ∨ (a.len = b.len ∧ a.label ≤ b.label)))

theorem le_iff {a b : Bar} : a ≤ b ↔ b.len < a.len ∨ (a.len = b.len ∧ a.label ≤ b.label) :=
  Iff.rfl

theorem lt_iff {a b : Bar} : a < b ↔ b.len < a.len ∨ (a.len = b.len ∧ a.label < b.label) := by
  rw [lt_iff_le_and_ne, le_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨h1 | ⟨h1e, h1l⟩, hne⟩
    exacts [Or.inl h1, Or.inr ⟨h1e, lt_of_le_of_ne h1l fun hl ↦ hne (Bar.ext h1e hl)⟩]
  · rintro (h1 | ⟨h1e, h1l⟩)
    exacts [⟨Or.inl h1, fun heq ↦ lt_irrefl _ (heq ▸ h1)⟩,
      ⟨Or.inr ⟨h1e, h1l.le⟩, fun heq ↦ lt_irrefl _ (heq ▸ h1l)⟩]

theorem len_ge_of_le {a b : Bar} (h : a ≤ b) : b.len ≤ a.len := h.elim (·.le) fun ⟨he, _⟩ ↦ he.ge

end Bar

/-- A cell coordinate `(row, col)` inside a list of bars. -/
@[ext] structure CellMark (bars : List Bar) where
  /-- Zero-based row index. -/
  row : ℕ
  /-- Row index bound. -/
  row_lt : row < bars.length
  /-- Zero-based column index within the marked bar. -/
  col : ℕ
  /-- Column index bound. -/
  col_lt : col < (bars[row]'row_lt).lenNat
  deriving DecidableEq

namespace CellMark

/-- The bar containing the marked cell. -/
def bar {bars : List Bar} (m : CellMark bars) : Bar := bars[m.row]'m.row_lt
theorem bar_def {bars : List Bar} (m : CellMark bars) : m.bar = bars[m.row]'m.row_lt := by rfl
/-- Equivalence between `CellMark bars` and `(r : Fin bars.length) × Fin bars[r].lenNat`. -/
def sigmaEquiv (bars : List Bar) :
    CellMark bars ≃ Σ r : Fin bars.length, Fin (bars[r.1].lenNat) :=
  ⟨fun m ↦ ⟨⟨m.row, m.row_lt⟩, ⟨m.col, m.col_lt⟩⟩, fun p ↦ ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem sigmaEquiv_apply (bars : List Bar) (m : CellMark bars) :
    sigmaEquiv bars m = ⟨⟨m.row, m.row_lt⟩, ⟨m.col, m.col_lt⟩⟩ := by rfl
theorem sigmaEquiv_symm_apply (bars : List Bar)
    (p : Σ r : Fin bars.length, Fin (bars[r.1].lenNat)) :
    (sigmaEquiv bars).symm p = ⟨p.1.1, p.1.2, p.2.1, p.2.2⟩ := by rfl
instance instFintype (bars : List Bar) : Fintype (CellMark bars) :=
  Fintype.ofEquiv _ (sigmaEquiv bars).symm
instance instIsEmptyNil : IsEmpty (CellMark []) := ⟨fun m ↦ Nat.not_lt_zero _ m.row_lt⟩
@[simp] theorem card_eq_sum_len (bars : List Bar) :
    Fintype.card (CellMark bars) = (bars.map Bar.lenNat).sum := by
  rw [Fintype.ofEquiv_card (sigmaEquiv bars).symm, Fintype.card_sigma]
  simp only [Fintype.card_fin]; exact sum_fin_getElem bars Bar.lenNat

end CellMark

private theorem bars_monom_eq_toFinsupp (bars : List Bar) :
    (bars.map Bar.monom).sum = Multiset.toFinsupp ↑(bars.map Bar.toPair) := by
  induction bars with
  | nil => simp [Multiset.toFinsupp_zero]
  | cons b bs ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, ← Multiset.cons_coe,
      ← Multiset.singleton_add, Multiset.toFinsupp_add, Multiset.toFinsupp_singleton]; rfl

private theorem bars_monom_apply (bars : List Bar) (p : ℕ+ × ℕ+) :
    (bars.map Bar.monom).sum p = bars.count (Bar.ofPair p) := by
  induction bars with
  | nil => simp
  | cons b bs ih =>
    rw [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, Bar.monom_def, List.count_cons]
    by_cases h : b = Bar.ofPair p
    · subst h; simp; omega
    · rw [Finsupp.single_eq_of_ne fun heq ↦ h (by rw [← Bar.ofPair_toPair b, ← heq])]; simp [h]

private theorem monoDeg_bars_monom_sum (bars : List Bar) :
    monoDeg (bars.map Bar.monom).sum = (bars.map Bar.lenNat).sum := by
  induction bars with | nil => simp | cons _ _ ih => simp [ih]

private theorem degree_bars_monom_sum (bars : List Bar) :
    (bars.map Bar.monom).sum.degree = bars.length := by
  induction bars with | nil => simp | cons b _ ih =>
    rw [List.map_cons, List.sum_cons, map_add, b.degree_monom, ih, List.length_cons, Nat.add_comm]

private def barsOfMonom (e : MonoExp) : List Bar := (e.toMultiset.map Bar.ofPair).sort (· ≤ ·)
private theorem barsOfMonom_sorted (e : MonoExp) : (barsOfMonom e).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ _
private theorem barsOfMonom_coe (e : MonoExp) :
    ((barsOfMonom e : List Bar) : Multiset Bar) = e.toMultiset.map Bar.ofPair :=
  Multiset.sort_eq _ _
private theorem barsOfMonom_monom (e : MonoExp) : ((barsOfMonom e).map Bar.monom).sum = e := by
  rw [bars_monom_eq_toFinsupp, ← Multiset.map_coe, barsOfMonom_coe, Multiset.map_map,
    show (Bar.toPair ∘ Bar.ofPair) = id from funext Bar.toPair_ofPair, Multiset.map_id,
    Finsupp.toMultiset_toFinsupp]
private theorem barsOfMonom_sum_len (e : MonoExp) :
    ((barsOfMonom e).map Bar.lenNat).sum = monoDeg e := by
  rw [← monoDeg_bars_monom_sum, barsOfMonom_monom]

/-- A weak bar tableau (`WBT[d]`) of size `d`: a sorted list of bars of total cell count `d`. -/
@[ext] structure WBT (d : ℕ) where
  /-- Rows of the weak bar tableau from top to bottom. -/
  bars : List Bar
  /-- Rows are sorted in top-to-bottom weak bar order. -/
  sorted : bars.Pairwise (· ≤ ·)
  /-- Total number of cells across all rows equals `d`. -/
  sum_len : (bars.map Bar.lenNat).sum = d
  deriving DecidableEq

namespace WBT

/-- The empty weak bar tableau of size `0`. -/
def empty : WBT 0 := ⟨[], List.Pairwise.nil, rfl⟩
@[simp] theorem empty_bars : (empty).bars = [] := by rfl
instance instUniqueZero : Unique (WBT 0) where
  default := empty
  uniq T := by
    ext1; cases h : T.bars with
    | nil => rfl
    | cons b bs => have hs := T.sum_len; rw [h, List.map_cons, List.sum_cons] at hs
                   have := b.lenNat_pos; omega

theorem bars_nonempty_of_pos {d : ℕ} (hd : 0 < d) (T : WBT d) : T.bars ≠ [] := fun h ↦ by
  have hs := T.sum_len; rw [h, List.map_nil, List.sum_nil] at hs; omega

/-- Single-bar weak bar tableau. -/
def single (b : Bar) : WBT b.lenNat := ⟨[b], List.pairwise_singleton _ _, by simp⟩
@[simp] theorem single_bars (b : Bar) : (single b).bars = [b] := by rfl
/-- Cast a weak bar tableau across a size equality. -/
def cast {d₁ d₂ : ℕ} (h : d₁ = d₂) (T : WBT d₁) : WBT d₂ :=
  ⟨T.bars, T.sorted, h ▸ T.sum_len⟩
@[simp] theorem cast_bars {d₁ d₂ : ℕ} (h : d₁ = d₂) (T : WBT d₁) : (T.cast h).bars = T.bars :=
  by rfl
@[simp] theorem cast_rfl {d : ℕ} (T : WBT d) : T.cast rfl = T := by rfl
/-- Number of rows `ℓ(T)` in a weak bar tableau `T`. -/
def numRows {d : ℕ} (T : WBT d) : ℕ := T.bars.length
@[simp] theorem numRows_apply {d : ℕ} (T : WBT d) : T.numRows = T.bars.length := by rfl
/-- Underlying partition shape `λ ∈ Par(d)` formed by the bar lengths of `T`. -/
def shape {d : ℕ} (T : WBT d) : d.Partition :=
  ⟨↑(T.bars.map Bar.lenNat), fun hx ↦ by
    rw [Multiset.mem_coe, List.mem_map] at hx; rcases hx with ⟨b, _, rfl⟩; exact b.lenNat_pos,
    (Multiset.sum_coe _).trans T.sum_len⟩
@[simp] theorem shape_parts {d : ℕ} (T : WBT d) :
    T.shape.parts = ↑(T.bars.map fun b ↦ (b.len : ℕ)) := by rfl

/-- Monomial exponent vector `x_T = ∏ x_{i, j}^{b_{i, j}(T)}` associated with `T`. -/
noncomputable def monom {d : ℕ} (T : WBT d) : MonoExp := (T.bars.map Bar.monom).sum
theorem monom_def {d : ℕ} (T : WBT d) : T.monom = (T.bars.map Bar.monom).sum := by rfl
@[simp] theorem monom_empty : (empty).monom = 0 := by rfl
@[simp] theorem monom_single (b : Bar) : (single b).monom = b.monom := by
  rw [monom_def (single b)]; simp
@[simp] theorem monom_cast {d₁ d₂ : ℕ} (h : d₁ = d₂) (T : WBT d₁) : (T.cast h).monom = T.monom :=
  by rfl
theorem monom_apply {d : ℕ} (T : WBT d) (p : ℕ+ × ℕ+) :
    T.monom p = T.bars.count (Bar.ofPair p) := bars_monom_apply T.bars p
@[simp] theorem monoDeg_monom {d : ℕ} (T : WBT d) : monoDeg T.monom = d :=
  (monoDeg_bars_monom_sum T.bars).trans T.sum_len
@[simp] theorem degree_monom {d : ℕ} (T : WBT d) : T.monom.degree = T.bars.length :=
  degree_bars_monom_sum T.bars

/-- Construct the unique weak bar tableau of size `d` with monomial exponent vector `e`. -/
def ofMonom (d : ℕ) (e : MonoExp) (h : monoDeg e = d) : WBT d :=
  ⟨barsOfMonom e, barsOfMonom_sorted e, (barsOfMonom_sum_len e).trans h⟩
@[simp] theorem monom_ofMonom (d : ℕ) (e : MonoExp) (h : monoDeg e = d) :
    (ofMonom d e h).monom = e := barsOfMonom_monom e
@[simp] theorem ofMonom_monom {d : ℕ} (T : WBT d) : ofMonom d T.monom T.monoDeg_monom = T := by
  ext1; refine (?_ : (barsOfMonom T.monom).Perm T.bars).eq_of_pairwise'
    (barsOfMonom_sorted T.monom) T.sorted
  rw [← Multiset.coe_eq_coe, barsOfMonom_coe, monom_def, bars_monom_eq_toFinsupp,
    Multiset.toFinsupp_toMultiset, Multiset.map_coe, List.map_map,
    show (Bar.ofPair ∘ Bar.toPair) = id from funext Bar.ofPair_toPair, List.map_id]
theorem ext_monom {d : ℕ} {T₁ T₂ : WBT d} (h : T₁.monom = T₂.monom) : T₁ = T₂ := by
  rw [← ofMonom_monom T₁, ← ofMonom_monom T₂]; congr 1
/-- Canonical bijection between `WBT d` and degree-`d` monomial exponent vectors. -/
noncomputable def monomEquiv (d : ℕ) : WBT d ≃ {e : MonoExp // monoDeg e = d} :=
  ⟨fun T ↦ ⟨T.monom, T.monoDeg_monom⟩, fun e ↦ ofMonom d e.1 e.2, ofMonom_monom,
    fun e ↦ Subtype.ext (monom_ofMonom d e.1 e.2)⟩
theorem monomEquiv_apply {d : ℕ} (T : WBT d) :
    monomEquiv d T = ⟨T.monom, T.monoDeg_monom⟩ := by rfl
theorem monomEquiv_symm_apply {d : ℕ} (e : {e : MonoExp // monoDeg e = d}) :
    (monomEquiv d).symm e = ofMonom d e.1 e.2 := by rfl

/-- Strictness predicate on a weak bar tableau: labels increase strictly within equal lengths. -/
def IsStrict {d : ℕ} (T : WBT d) : Prop := T.bars.Pairwise (· < ·)
theorem isStrict_iff {d : ℕ} (T : WBT d) : T.IsStrict ↔ T.bars.Pairwise (· < ·) := by rfl
instance instDecidablePredIsStrict (d : ℕ) : DecidablePred (IsStrict (d := d)) :=
  fun T ↦ inferInstanceAs (Decidable (T.bars.Pairwise (· < ·)))
theorem isStrict_iff_nodup {d : ℕ} (T : WBT d) : T.IsStrict ↔ T.bars.Nodup :=
  ⟨fun h ↦ h.imp ne_of_lt, fun h ↦
    (List.pairwise_and_iff.mpr ⟨T.sorted, h⟩).imp fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne⟩
theorem isStrict_iff_monom_le_one {d : ℕ} (T : WBT d) :
    T.IsStrict ↔ ∀ p ∈ T.monom.support, T.monom p ≤ 1 := by
  rw [isStrict_iff_nodup, List.nodup_iff_count_le_one]
  refine ⟨fun h p _ ↦ by rw [monom_apply]; exact h (Bar.ofPair p), fun h b ↦ ?_⟩
  rw [show T.bars.count b = T.monom b.toPair by rw [monom_apply, Bar.ofPair_toPair]]
  exact if hp : b.toPair ∈ T.monom.support then h b.toPair hp else by
    rw [Finsupp.notMem_support_iff.mp hp]; exact Nat.zero_le 1

/-- Rectangularity predicate on a weak bar tableau: all bars are identical. -/
def IsRect {d : ℕ} (T : WBT d) : Prop := ∀ b₁ ∈ T.bars, ∀ b₂ ∈ T.bars, b₁ = b₂
theorem isRect_iff {d : ℕ} (T : WBT d) : T.IsRect ↔ ∀ b₁ ∈ T.bars, ∀ b₂ ∈ T.bars, b₁ = b₂ :=
  by rfl
instance instDecidablePredIsRect (d : ℕ) : DecidablePred (IsRect (d := d)) :=
  fun T ↦ inferInstanceAs (Decidable (∀ b₁ ∈ T.bars, ∀ b₂ ∈ T.bars, b₁ = b₂))

end WBT

/-- Weak bar tableaux `wbt(λ)` of fixed partition shape `λ ∈ Par(d)`. -/
abbrev WBTShape {d : ℕ} (μ : d.Partition) : Type := {T : WBT d // T.shape = μ}
/-- Decomposition `wbt[d] = ⋃_{λ ∈ Par(d)} wbt(λ)`. -/
def wbtSigmaShapeEquiv (d : ℕ) : (Σ μ : d.Partition, WBTShape μ) ≃ WBT d :=
  ⟨fun p ↦ p.2.1, fun T ↦ ⟨T.shape, ⟨T, rfl⟩⟩, fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl, fun _ ↦ rfl⟩
theorem wbtSigmaShapeEquiv_apply {d : ℕ} (p : Σ μ : d.Partition, WBTShape μ) :
    wbtSigmaShapeEquiv d p = p.2.1 := by rfl
theorem wbtSigmaShapeEquiv_symm_apply {d : ℕ} (T : WBT d) :
    (wbtSigmaShapeEquiv d).symm T = ⟨T.shape, ⟨T, rfl⟩⟩ := by rfl
/-- Finite fiber of weak bar tableaux of size `d` having monomial exponent vector `e`. -/
def wbtFiber (d : ℕ) (e : MonoExp) : Finset (WBT d) :=
  if h : monoDeg e = d then {WBT.ofMonom d e h} else ∅
@[simp] theorem mem_wbtFiber_iff {d : ℕ} {T : WBT d} {e : MonoExp} :
    T ∈ wbtFiber d e ↔ T.monom = e := by
  unfold wbtFiber; split_ifs with h
  · simp only [Finset.mem_singleton]; exact ⟨fun heq ↦ heq ▸ WBT.monom_ofMonom d e h,
      fun hm ↦ WBT.ext_monom (hm.trans (WBT.monom_ofMonom d e h).symm)⟩
  · simp only [Finset.notMem_empty, false_iff]; exact fun hm ↦ h (hm ▸ T.monoDeg_monom)
theorem card_wbtFiber (d : ℕ) (e : MonoExp) :
    (wbtFiber d e).card = if monoDeg e = d then 1 else 0 := by unfold wbtFiber; split_ifs <;> simp

/-- A strict bar tableau (`SBT[d]`) of size `d`: a WBT with strictly increasing labels per
length. -/
@[ext] structure SBT (d : ℕ) where
  /-- Underlying weak bar tableau of size `d`. -/
  toWBT : WBT d
  /-- Strict top-to-bottom ordering of rows. -/
  strict : toWBT.IsStrict
  deriving DecidableEq

namespace SBT

/-- The empty strict bar tableau of size `0`. -/
def empty : SBT 0 := ⟨WBT.empty, List.Pairwise.nil⟩
@[simp] theorem empty_toWBT : (empty).toWBT = WBT.empty := by rfl
instance instUniqueZero : Unique (SBT 0) where
  default := empty; uniq T := by ext1; exact Unique.uniq _ T.toWBT
/-- Single-bar strict bar tableau. -/
def single (b : Bar) : SBT b.lenNat := ⟨WBT.single b, List.pairwise_singleton _ _⟩
@[simp] theorem single_toWBT (b : Bar) : (single b).toWBT = WBT.single b := by rfl
/-- Cast a strict bar tableau across a size equality. -/
def cast {d₁ d₂ : ℕ} (h : d₁ = d₂) (T : SBT d₁) : SBT d₂ := ⟨T.toWBT.cast h, T.strict⟩
@[simp] theorem cast_toWBT {d₁ d₂ : ℕ} (h : d₁ = d₂) (T : SBT d₁) :
    (T.cast h).toWBT = T.toWBT.cast h := by rfl
@[simp] theorem cast_rfl {d : ℕ} (T : SBT d) : T.cast rfl = T := by rfl
/-- Number of rows `ℓ(T)` in a strict bar tableau `T`. -/
def numRows {d : ℕ} (T : SBT d) : ℕ := T.toWBT.numRows
@[simp] theorem numRows_apply {d : ℕ} (T : SBT d) : T.numRows = T.toWBT.bars.length := by rfl
/-- Monomial exponent vector `x_T` of a strict bar tableau `T`. -/
noncomputable def monom {d : ℕ} (T : SBT d) : MonoExp := T.toWBT.monom
theorem monom_def {d : ℕ} (T : SBT d) : T.monom = T.toWBT.monom := by rfl
@[simp] theorem monom_toWBT {d : ℕ} (T : SBT d) : T.toWBT.monom = T.monom := by rfl
@[simp] theorem monom_empty : (empty).monom = 0 := by rfl
@[simp] theorem monom_single (b : Bar) : (single b).monom = b.monom := WBT.monom_single b
@[simp] theorem monom_cast {d₁ d₂ : ℕ} (h : d₁ = d₂) (T : SBT d₁) : (T.cast h).monom = T.monom :=
  by rfl
@[simp] theorem monoDeg_monom {d : ℕ} (T : SBT d) : monoDeg T.monom = d := T.toWBT.monoDeg_monom
theorem monom_le_one {d : ℕ} (T : SBT d) : ∀ p ∈ T.monom.support, T.monom p ≤ 1 :=
  (WBT.isStrict_iff_monom_le_one T.toWBT).mp T.strict
theorem numRows_eq_support_card {d : ℕ} (T : SBT d) : T.numRows = T.monom.support.card := by
  rw [numRows_apply, ← T.toWBT.degree_monom, monom_toWBT, Finsupp.degree_apply]
  have h1 : ∀ p ∈ T.monom.support, T.monom p = 1 := fun p hp ↦ by
    have := T.monom_le_one p hp; have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp); omega
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

/-- Sign `sgn(T) = (-1)^{ℓ(T)}` of a strict bar tableau `T`. -/
def sgn (R : Type*) [CommRing R] {d : ℕ} (T : SBT d) : R := (-1 : R) ^ T.numRows
theorem sgn_def (R : Type*) [CommRing R] {d : ℕ} (T : SBT d) :
    T.sgn R = (-1 : R) ^ T.toWBT.bars.length := by rfl
@[simp] theorem sgn_empty (R : Type*) [CommRing R] : (empty).sgn R = 1 := by rw [sgn_def]; simp
/-- Construct the unique strict bar tableau of size `d` from a square-free degree-`d` monomial. -/
def ofMonom (d : ℕ) (e : MonoExp) (h : monoDeg e = d ∧ ∀ p ∈ e.support, e p ≤ 1) : SBT d :=
  ⟨WBT.ofMonom d e h.1, by rw [WBT.isStrict_iff_monom_le_one, WBT.monom_ofMonom]; exact h.2⟩
@[simp] theorem monom_ofMonom (d : ℕ) (e : MonoExp)
    (h : monoDeg e = d ∧ ∀ p ∈ e.support, e p ≤ 1) : (ofMonom d e h).monom = e :=
  WBT.monom_ofMonom d e h.1
@[simp] theorem ofMonom_monom {d : ℕ} (T : SBT d) :
    ofMonom d T.monom ⟨T.monoDeg_monom, T.monom_le_one⟩ = T :=
  SBT.ext (WBT.ext_monom (monom_ofMonom d T.monom ⟨T.monoDeg_monom, T.monom_le_one⟩))
theorem ext_monom {d : ℕ} {T₁ T₂ : SBT d} (h : T₁.monom = T₂.monom) : T₁ = T₂ :=
  SBT.ext (WBT.ext_monom h)
/-- Canonical bijection between `SBT d` and square-free degree-`d` monomials. -/
noncomputable def monomEquiv (d : ℕ) :
    SBT d ≃ {e : MonoExp // monoDeg e = d ∧ ∀ p ∈ e.support, e p ≤ 1} :=
  ⟨fun T ↦ ⟨T.monom, T.monoDeg_monom, T.monom_le_one⟩, fun e ↦ ofMonom d e.1 e.2,
    fun T ↦ ext_monom (monom_ofMonom d T.monom _), fun e ↦ Subtype.ext (monom_ofMonom d e.1 e.2)⟩
theorem monomEquiv_apply {d : ℕ} (T : SBT d) :
    monomEquiv d T = ⟨T.monom, T.monoDeg_monom, T.monom_le_one⟩ := by rfl
theorem monomEquiv_symm_apply {d : ℕ}
    (e : {e : MonoExp // monoDeg e = d ∧ ∀ p ∈ e.support, e p ≤ 1}) :
    (monomEquiv d).symm e = ofMonom d e.1 e.2 := by rfl

end SBT

/-- Strict bar tableaux `sbt(λ)` of fixed partition shape `λ ∈ Par(d)`. -/
abbrev SBTShape {d : ℕ} (μ : d.Partition) : Type := {T : SBT d // T.toWBT.shape = μ}
/-- Decomposition `sbt[d] = ⋃_{λ ∈ Par(d)} sbt(λ)`. -/
def sbtSigmaShapeEquiv (d : ℕ) : (Σ μ : d.Partition, SBTShape μ) ≃ SBT d :=
  ⟨fun p ↦ p.2.1, fun T ↦ ⟨T.toWBT.shape, ⟨T, rfl⟩⟩, fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl, fun _ ↦ rfl⟩
theorem sbtSigmaShapeEquiv_apply {d : ℕ} (p : Σ μ : d.Partition, SBTShape μ) :
    sbtSigmaShapeEquiv d p = p.2.1 := by rfl
theorem sbtSigmaShapeEquiv_symm_apply {d : ℕ} (T : SBT d) :
    (sbtSigmaShapeEquiv d).symm T = ⟨T.toWBT.shape, ⟨T, rfl⟩⟩ := by rfl
/-- Finite fiber of strict bar tableaux of size `d` having monomial exponent vector `e`. -/
def sbtFiber (d : ℕ) (e : MonoExp) : Finset (SBT d) :=
  if h : monoDeg e = d ∧ ∀ p ∈ e.support, e p ≤ 1 then {SBT.ofMonom d e h} else ∅
@[simp] theorem mem_sbtFiber_iff {d : ℕ} {T : SBT d} {e : MonoExp} :
    T ∈ sbtFiber d e ↔ T.monom = e := by
  unfold sbtFiber; split_ifs with h
  · simp only [Finset.mem_singleton]; exact ⟨fun heq ↦ heq ▸ SBT.monom_ofMonom d e h,
      fun hm ↦ SBT.ext_monom (hm.trans (SBT.monom_ofMonom d e h).symm)⟩
  · simp only [Finset.notMem_empty, false_iff]
    exact fun hm ↦ h ⟨hm ▸ T.monoDeg_monom, hm ▸ T.monom_le_one⟩
theorem card_sbtFiber (d : ℕ) (e : MonoExp) :
    (sbtFiber d e).card = if monoDeg e = d ∧ ∀ p ∈ e.support, e p ≤ 1 then 1 else 0 := by
  unfold sbtFiber; split_ifs <;> simp

/-- A rectangular bar tableau (`RBT[d]`) of size `d`: a WBT whose bars are all identical. -/
@[ext] structure RBT (d : ℕ) where
  /-- Underlying weak bar tableau of size `d`. -/
  toWBT : WBT d
  /-- All rows are identical bars. -/
  isRect : toWBT.IsRect
  deriving DecidableEq

namespace RBT

/-- The empty rectangular bar tableau of size `0`. -/
def empty : RBT 0 := ⟨WBT.empty, fun _ h ↦ absurd h List.not_mem_nil⟩
@[simp] theorem empty_toWBT : (empty).toWBT = WBT.empty := by rfl
instance instUniqueZero : Unique (RBT 0) where
  default := empty; uniq T := by ext1; exact Unique.uniq _ T.toWBT
/-- Rectangular bar tableau formed by `r` identical copies of a bar `b`. -/
def ofReplicate (b : Bar) (r : ℕ) : RBT (r * b.lenNat) :=
  ⟨⟨List.replicate r b, List.pairwise_replicate.mpr (Or.inr le_rfl), by simp⟩,
    fun _ h₁ _ h₂ ↦ (List.eq_of_mem_replicate h₁).trans (List.eq_of_mem_replicate h₂).symm⟩
@[simp] theorem ofReplicate_bars (b : Bar) (r : ℕ) :
    (ofReplicate b r).toWBT.bars = List.replicate r b := by rfl
/-- Single-bar rectangular bar tableau. -/
def single (b : Bar) : RBT b.lenNat :=
  ⟨WBT.single b, fun _ h₁ _ h₂ ↦ by simp_all [WBT.single_bars]⟩
@[simp] theorem single_toWBT (b : Bar) : (single b).toWBT = WBT.single b := by rfl
/-- Cast a rectangular bar tableau across a size equality. -/
def cast {d₁ d₂ : ℕ} (h : d₁ = d₂) (T : RBT d₁) : RBT d₂ := ⟨T.toWBT.cast h, T.isRect⟩
@[simp] theorem cast_toWBT {d₁ d₂ : ℕ} (h : d₁ = d₂) (T : RBT d₁) :
    (T.cast h).toWBT = T.toWBT.cast h := by rfl
@[simp] theorem cast_rfl {d : ℕ} (T : RBT d) : T.cast rfl = T := by rfl
/-- Number of rows `ℓ(T)` in a rectangular bar tableau `T`. -/
def numRows {d : ℕ} (T : RBT d) : ℕ := T.toWBT.numRows
@[simp] theorem numRows_apply {d : ℕ} (T : RBT d) : T.numRows = T.toWBT.bars.length := by rfl
/-- Monomial exponent vector `x_T` of a rectangular bar tableau `T`. -/
noncomputable def monom {d : ℕ} (T : RBT d) : MonoExp := T.toWBT.monom
theorem monom_def {d : ℕ} (T : RBT d) : T.monom = T.toWBT.monom := by rfl
@[simp] theorem monom_toWBT {d : ℕ} (T : RBT d) : T.toWBT.monom = T.monom := by rfl
@[simp] theorem monoDeg_monom {d : ℕ} (T : RBT d) : monoDeg T.monom = d := T.toWBT.monoDeg_monom
@[simp] theorem monom_empty : (empty).monom = 0 := by rfl
@[simp] theorem monom_cast {d₁ d₂ : ℕ} (h : d₁ = d₂) (T : RBT d₁) : (T.cast h).monom = T.monom :=
  by rfl
/-- Number of admissible top-row markings (`1` at `d = 0`, and top-bar length when `d > 0`). -/
@[expose] def markBound {d : ℕ} (T : RBT d) : ℕ :=
  match T.toWBT.bars with | [] => 1 | b :: _ => b.lenNat
theorem markBound_def {d : ℕ} (T : RBT d) :
    T.markBound = match T.toWBT.bars with | [] => 1 | b :: _ => b.lenNat := by rfl
@[simp] theorem markBound_empty : (empty).markBound = 1 := by rfl
@[simp] theorem markBound_single (b : Bar) : (single b).markBound = b.lenNat := by rfl
@[simp] theorem markBound_ofReplicate (b : Bar) (r : ℕ+) :
    (ofReplicate b (r : ℕ)).markBound = b.lenNat := by
  rcases r with ⟨_ | m, hk⟩
  · omega
  · simp [markBound, ofReplicate, List.replicate_succ]
@[simp] theorem markBound_cast {d₁ d₂ : ℕ} (h : d₁ = d₂) (T : RBT d₁) :
    (T.cast h).markBound = T.markBound := by rfl

end RBT

private theorem wbt_isRect_iff_support_card_le_one {d : ℕ} (T : WBT d) :
    T.IsRect ↔ T.monom.support.card ≤ 1 := by
  rw [Finset.card_le_one_iff]; refine ⟨fun h p₁ p₂ hp₁ hp₂ ↦ ?_, fun h b₁ hb₁ b₂ hb₂ ↦ ?_⟩
  · rw [Finsupp.mem_support_iff, WBT.monom_apply, ne_eq, List.count_eq_zero] at hp₁ hp₂
    push Not at hp₁ hp₂; simpa using congrArg Bar.toPair (h _ hp₁ _ hp₂)
  · have hm (b : Bar) (hb : b ∈ T.bars) : b.toPair ∈ T.monom.support := by
      rw [Finsupp.mem_support_iff, WBT.monom_apply, Bar.ofPair_toPair]
      exact (List.count_pos_iff.mpr hb).ne'
    simpa using congrArg Bar.ofPair (h (hm b₁ hb₁) (hm b₂ hb₂))

/-- Finite fiber of rectangular bar tableaux of size `d` having monomial exponent vector `e`. -/
def rbtFiber (d : ℕ) (e : MonoExp) : Finset (RBT d) :=
  ((wbtFiber d e).filter WBT.IsRect).attach.map
    ⟨fun x ↦ ⟨x.1, (Finset.mem_filter.mp x.2).2⟩, fun _ _ h ↦ Subtype.ext (congrArg RBT.toWBT h)⟩

@[simp] theorem mem_rbtFiber_iff {d : ℕ} {T : RBT d} {e : MonoExp} :
    T ∈ rbtFiber d e ↔ T.monom = e := by
  simp only [rbtFiber, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_filter, mem_wbtFiber_iff]
  exact ⟨fun ⟨_, ⟨hm, _⟩, hU⟩ ↦ hU ▸ hm, fun hm ↦ ⟨T.toWBT, ⟨hm, T.isRect⟩, rfl⟩⟩

/-! ### Cell-Marked Single Tableaux and Monomial Expansions (`lem:btinterps`) -/

/-- A marked rectangular bar tableau (`RBT*[d]`): an `RBT d` with one marked cell in row `0`. -/
structure MarkedRBT (d : ℕ) where
  /-- Underlying rectangular bar tableau of size `d`. -/
  toRBT : RBT d
  /-- Marked column in the top row (`Fin 1` at `d = 0`). -/
  mark : Fin toRBT.markBound
  deriving DecidableEq

namespace MarkedRBT

/-- Equivalence with `(T : RBT d) × Fin T.markBound`. -/
def sigmaEquiv (d : ℕ) : MarkedRBT d ≃ Σ T : RBT d, Fin T.markBound :=
  ⟨fun M ↦ ⟨M.1, M.2⟩, fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem sigmaEquiv_apply {d : ℕ} (M : MarkedRBT d) : sigmaEquiv d M = ⟨M.1, M.2⟩ := by rfl
theorem sigmaEquiv_symm_apply {d : ℕ} (p : Σ T : RBT d, Fin T.markBound) :
    (sigmaEquiv d).symm p = ⟨p.1, p.2⟩ := by rfl
/-- The unique empty marked rectangular bar tableau of size `0`. -/
def empty : MarkedRBT 0 := ⟨RBT.empty, ⟨0, by simp⟩⟩
@[simp] theorem empty_toRBT : (empty).toRBT = RBT.empty := by rfl
instance instUniqueZero : Unique (MarkedRBT 0) where
  default := empty
  uniq := fun ⟨T, c⟩ ↦ by
    cases Subsingleton.elim T RBT.empty
    congr 1
    exact Fin.ext (Nat.lt_one_iff.mp (c.2.trans_eq RBT.markBound_empty))
/-- Construct a marked RBT of `r ≥ 1` identical rows `b` with column `col` marked in row `0`. -/
def ofReplicate (b : Bar) (r : ℕ+) (col : Fin b.lenNat) : MarkedRBT ((r : ℕ) * b.lenNat) :=
  ⟨RBT.ofReplicate b (r : ℕ), ⟨col.1, by
    rcases r with ⟨_ | m, hk⟩
    · omega
    · simpa [RBT.markBound, RBT.ofReplicate, List.replicate_succ] using col.2⟩⟩
@[simp] theorem ofReplicate_toRBT (b : Bar) (r : ℕ+) (col : Fin b.lenNat) :
    (ofReplicate b r col).toRBT = RBT.ofReplicate b (r : ℕ) := by rfl
@[simp] theorem ofReplicate_mark_val (b : Bar) (r : ℕ+) (col : Fin b.lenNat) :
    ((ofReplicate b r col).mark : ℕ) = col.1 := by rfl
/-- Number of rows `ℓ(T)` in a marked RBT. -/
def numRows {d : ℕ} (T : MarkedRBT d) : ℕ := T.toRBT.numRows
@[simp] theorem numRows_apply {d : ℕ} (T : MarkedRBT d) :
    T.numRows = T.toRBT.toWBT.bars.length := by rfl
/-- Monomial exponent vector `x_T` of a marked RBT. -/
noncomputable def monom {d : ℕ} (T : MarkedRBT d) : MonoExp := T.toRBT.monom
theorem monom_def {d : ℕ} (T : MarkedRBT d) : T.monom = T.toRBT.monom := by rfl
@[simp] theorem monom_empty : (empty).monom = 0 := by rfl
@[simp] theorem monoDeg_monom {d : ℕ} (T : MarkedRBT d) : monoDeg T.monom = d :=
  T.toRBT.monoDeg_monom

end MarkedRBT

/-- Finite fiber of marked rectangular bar tableaux of size `d` with monomial `e`. -/
def markedRbtFiber (d : ℕ) (e : MonoExp) : Finset (MarkedRBT d) :=
  ((rbtFiber d e).sigma fun T ↦ (Finset.univ : Finset (Fin T.markBound))).map
    (MarkedRBT.sigmaEquiv d).symm.toEmbedding
@[simp] theorem mem_markedRbtFiber_iff {d : ℕ} {T : MarkedRBT d} {e : MonoExp} :
    T ∈ markedRbtFiber d e ↔ T.monom = e := by
  simp [markedRbtFiber, MarkedRBT.sigmaEquiv, MarkedRBT.monom_def]

/-- A cell-marked weak bar tableau (`WBT*[d]`): a `WBT d` with one marked cell. -/
structure MarkedWBT (d : ℕ) where
  /-- Underlying weak bar tableau of size `d`. -/
  toWBT : WBT d
  /-- Marked cell position. -/
  mark : CellMark toWBT.bars
  deriving DecidableEq

namespace MarkedWBT

/-- Equivalence with `(T : WBT d) × CellMark T.bars`. -/
def sigmaEquiv (d : ℕ) : MarkedWBT d ≃ Σ T : WBT d, CellMark T.bars :=
  ⟨fun M ↦ ⟨M.1, M.2⟩, fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem sigmaEquiv_apply {d : ℕ} (M : MarkedWBT d) : sigmaEquiv d M = ⟨M.1, M.2⟩ := by rfl
theorem sigmaEquiv_symm_apply {d : ℕ} (p : Σ T : WBT d, CellMark T.bars) :
    (sigmaEquiv d).symm p = ⟨p.1, p.2⟩ := by rfl
instance instIsEmptyZero : IsEmpty (MarkedWBT 0) := ⟨fun ⟨T, m⟩ ↦ by
  obtain rfl : T = WBT.empty := Subsingleton.elim _ _
  exact absurd m.row_lt (by simp [WBT.empty_bars])⟩
/-- The bar containing the marked cell. -/
def markedBar {d : ℕ} (T : MarkedWBT d) : Bar := T.mark.bar
@[simp] theorem markedBar_apply {d : ℕ} (T : MarkedWBT d) : T.markedBar = T.mark.bar := by rfl
/-- Number of rows `ℓ(T)` in a marked WBT. -/
def numRows {d : ℕ} (T : MarkedWBT d) : ℕ := T.toWBT.numRows
@[simp] theorem numRows_apply {d : ℕ} (T : MarkedWBT d) :
    T.numRows = T.toWBT.bars.length := by rfl
/-- Monomial exponent vector `x_T` of a marked WBT. -/
noncomputable def monom {d : ℕ} (T : MarkedWBT d) : MonoExp := T.toWBT.monom
theorem monom_def {d : ℕ} (T : MarkedWBT d) : T.monom = T.toWBT.monom := by rfl
@[simp] theorem monoDeg_monom {d : ℕ} (T : MarkedWBT d) : monoDeg T.monom = d :=
  T.toWBT.monoDeg_monom

end MarkedWBT

/-- Finite fiber of cell-marked weak bar tableaux of size `d` with monomial `e`. -/
def markedWbtFiber (d : ℕ) (e : MonoExp) : Finset (MarkedWBT d) :=
  ((wbtFiber d e).sigma fun T ↦ (Finset.univ : Finset (CellMark T.bars))).map
    (MarkedWBT.sigmaEquiv d).symm.toEmbedding
@[simp] theorem mem_markedWbtFiber_iff {d : ℕ} {T : MarkedWBT d} {e : MonoExp} :
    T ∈ markedWbtFiber d e ↔ T.monom = e := by
  simp [markedWbtFiber, MarkedWBT.sigmaEquiv, MarkedWBT.monom_def]

/-- A cell-marked strict bar tableau (`SBT*[d]`): an `SBT d` with one marked cell. -/
structure MarkedSBT (d : ℕ) where
  /-- Underlying strict bar tableau of size `d`. -/
  toSBT : SBT d
  /-- Marked cell position. -/
  mark : CellMark toSBT.toWBT.bars
  deriving DecidableEq

namespace MarkedSBT

/-- Equivalence with `(T : SBT d) × CellMark T.toWBT.bars`. -/
def sigmaEquiv (d : ℕ) : MarkedSBT d ≃ Σ T : SBT d, CellMark T.toWBT.bars :=
  ⟨fun M ↦ ⟨M.1, M.2⟩, fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem sigmaEquiv_apply {d : ℕ} (M : MarkedSBT d) : sigmaEquiv d M = ⟨M.1, M.2⟩ := by rfl
theorem sigmaEquiv_symm_apply {d : ℕ} (p : Σ T : SBT d, CellMark T.toWBT.bars) :
    (sigmaEquiv d).symm p = ⟨p.1, p.2⟩ := by rfl
/-- Underlying marked WBT of a marked SBT. -/
@[expose] def toMarkedWBT {d : ℕ} (T : MarkedSBT d) : MarkedWBT d := ⟨T.toSBT.toWBT, T.mark⟩
@[simp] theorem toMarkedWBT_toWBT {d : ℕ} (T : MarkedSBT d) :
    T.toMarkedWBT.toWBT = T.toSBT.toWBT := rfl
@[simp] theorem toMarkedWBT_mark {d : ℕ} (T : MarkedSBT d) : T.toMarkedWBT.mark = T.mark := rfl
instance instIsEmptyZero : IsEmpty (MarkedSBT 0) := ⟨fun T ↦ IsEmpty.false T.toMarkedWBT⟩
/-- The bar containing the marked cell. -/
def markedBar {d : ℕ} (T : MarkedSBT d) : Bar := T.mark.bar
@[simp] theorem markedBar_apply {d : ℕ} (T : MarkedSBT d) : T.markedBar = T.mark.bar := by rfl
/-- Number of rows `ℓ(T)` in a marked SBT. -/
def numRows {d : ℕ} (T : MarkedSBT d) : ℕ := T.toSBT.numRows
@[simp] theorem numRows_apply {d : ℕ} (T : MarkedSBT d) :
    T.numRows = T.toSBT.toWBT.bars.length := by rfl
/-- Sign `sgn(T) = (-1)^{ℓ(T)}` of a marked SBT. -/
def sgn (R : Type*) [CommRing R] {d : ℕ} (T : MarkedSBT d) : R := T.toSBT.sgn R
theorem sgn_def (R : Type*) [CommRing R] {d : ℕ} (T : MarkedSBT d) :
    T.sgn R = (-1 : R) ^ T.toSBT.toWBT.bars.length := by rfl
/-- Monomial exponent vector `x_T` of a marked SBT. -/
noncomputable def monom {d : ℕ} (T : MarkedSBT d) : MonoExp := T.toSBT.monom
theorem monom_def {d : ℕ} (T : MarkedSBT d) : T.monom = T.toSBT.monom := by rfl
@[simp] theorem monoDeg_monom {d : ℕ} (T : MarkedSBT d) : monoDeg T.monom = d :=
  T.toSBT.monoDeg_monom

end MarkedSBT

/-- Finite fiber of cell-marked strict bar tableaux of size `d` with monomial `e`. -/
def markedSbtFiber (d : ℕ) (e : MonoExp) : Finset (MarkedSBT d) :=
  ((sbtFiber d e).sigma fun T ↦ (Finset.univ : Finset (CellMark T.toWBT.bars))).map
    (MarkedSBT.sigmaEquiv d).symm.toEmbedding
@[simp] theorem mem_markedSbtFiber_iff {d : ℕ} {T : MarkedSBT d} {e : MonoExp} :
    T ∈ markedSbtFiber d e ↔ T.monom = e := by
  simp [markedSbtFiber, MarkedSBT.sigmaEquiv, MarkedSBT.monom_def]

section SingleGenExpansions
variable {R : Type*} [CommRing R]

/-- Coefficient of `x^e` in `H_d` equals the cardinality of `wbtFiber d e`. -/
theorem coeff_HGen_eq_card_wbtFiber (d : ℕ) (e : MonoExp) :
    (HGen R d).1.coeff e = ((wbtFiber d e).card : R) := by
  rw [coeff_HGen, card_wbtFiber]; split_ifs <;> simp

/-- Coefficient of `x^e` in `H_d` as a sum over `wbtFiber d e`. -/
theorem coeff_HGen_eq_sum_wbtFiber (d : ℕ) (e : MonoExp) :
    (HGen R d).1.coeff e = ∑ _T ∈ wbtFiber d e, (1 : R) := by
  rw [coeff_HGen_eq_card_wbtFiber]; simp

/-- Coefficient of `x^e` in `E^+_d` equals the cardinality of `sbtFiber d e`. -/
theorem coeff_EPlusGen_eq_card_sbtFiber (d : ℕ) (e : MonoExp) :
    (EPlusGen R d).1.coeff e = ((sbtFiber d e).card : R) := by
  rw [coeff_EPlusGen, card_sbtFiber]; split_ifs <;> simp

/-- Coefficient of `x^e` in `E^+_d` as a sum over `sbtFiber d e`. -/
theorem coeff_EPlusGen_eq_sum_sbtFiber (d : ℕ) (e : MonoExp) :
    (EPlusGen R d).1.coeff e = ∑ _T ∈ sbtFiber d e, (1 : R) := by
  rw [coeff_EPlusGen_eq_card_sbtFiber]; simp

/-- Coefficient of `x^e` in `E_d` equals the signed sum over `sbtFiber d e`. -/
theorem coeff_EGen_eq_sum_sbtFiber (d : ℕ) (e : MonoExp) :
    (EGen R d).1.coeff e = ∑ T ∈ sbtFiber d e, T.sgn R := by
  rw [coeff_EGen]; unfold sbtFiber; split_ifs with h
  · rw [Finset.sum_singleton, SBT.sgn_def, ← SBT.numRows_apply, SBT.numRows_eq_support_card,
      SBT.monom_ofMonom]
  · simp

/-- Coefficient of `x^e` in `P_d` equals the cardinality of `markedRbtFiber d e`. -/
theorem coeff_PGen_eq_card_markedRbtFiber (d : ℕ) (e : MonoExp) :
    (PGen R d).1.coeff e = ((markedRbtFiber d e).card : R) := by
  classical
  unfold markedRbtFiber; rw [Finset.card_map, Finset.card_sigma]
  simp only [Finset.card_univ, Fintype.card_fin]
  rcases eq_or_ne d 0 with rfl | hd
  · have hrbt : rbtFiber 0 e = if e = 0 then {RBT.empty} else ∅ := by
      ext T; rw [Subsingleton.elim T RBT.empty]; by_cases he : e = 0 <;> simp [he, eq_comm]
    rw [coeff_PGen]
    by_cases he : e = 0
    · subst he; simp [hrbt]
    · simp [hrbt, he]
  · rw [coeff_PGen, ite_eq_right hd]
    by_cases h : monoDeg e = d ∧ e.support.card = 1
    · rw [ite_eq_left h]; obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h.2
      let T₀ : RBT d := ⟨WBT.ofMonom d e h.1,
        by rw [wbt_isRect_iff_support_card_le_one, WBT.monom_ofMonom, h.2]⟩
      have hrbt : rbtFiber d e = {T₀} := by
        ext T; rw [mem_rbtFiber_iff, Finset.mem_singleton]
        exact ⟨fun hm ↦ RBT.ext (WBT.ext_monom (hm.trans (WBT.monom_ofMonom d e h.1).symm)),
          fun hT ↦ hT ▸ WBT.monom_ofMonom d e h.1⟩
      rw [hrbt, Finset.sum_singleton]
      cases hbars : T₀.toWBT.bars with
      | nil => exact absurd hbars (T₀.toWBT.bars_nonempty_of_pos (Nat.pos_of_ne_zero hd))
      | cons b bs =>
        have hb : b.toPair ∈ e.support := by
          rw [← WBT.monom_ofMonom d e h.1, Finsupp.mem_support_iff, WBT.monom_apply,
            Bar.ofPair_toPair]; change T₀.toWBT.bars.count b ≠ 0; rw [hbars]
          exact (List.count_pos_iff.mpr List.mem_cons_self).ne'
        have hbp : b.toPair = p := Finset.mem_singleton.mp (hp ▸ hb)
        simp [RBT.markBound, hbars, ← hbp, Bar.toPair, Finsupp.sum, hp]
    · rw [ite_eq_right h]; convert Nat.cast_zero (R := R).symm
      refine Finset.sum_eq_zero fun T hT ↦ absurd ⟨?_, ?_⟩ h
      · exact (mem_rbtFiber_iff.mp hT) ▸ T.monoDeg_monom
      · have hle : e.support.card ≤ 1 :=
          (mem_rbtFiber_iff.mp hT) ▸ (wbt_isRect_iff_support_card_le_one T.toWBT).mp T.isRect
        have hne0 : e ≠ 0 := fun he0 ↦ hd (by
          have := T.monoDeg_monom
          rw [mem_rbtFiber_iff.mp hT, he0] at this
          simpa using this.symm)
        have := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hne0); omega

/-- Coefficient of `x^e` in `P_d` as a sum over `markedRbtFiber d e`. -/
theorem coeff_PGen_eq_sum_markedRbtFiber (d : ℕ) (e : MonoExp) :
    (PGen R d).1.coeff e = ∑ _T ∈ markedRbtFiber d e, (1 : R) := by
  rw [coeff_PGen_eq_card_markedRbtFiber]; simp

/-- Coefficient of `x^e` in `d • H_d` equals the cardinality of `markedWbtFiber d e`. -/
theorem coeff_nsmul_HGen_eq_card_markedWbtFiber (d : ℕ) (e : MonoExp) :
    ((d : R) • HGen R d).1.coeff e = ((markedWbtFiber d e).card : R) := by
  unfold markedWbtFiber; rw [Finset.card_map, Finset.card_sigma, SetLike.val_smul, coeff_smul,
    coeff_HGen_eq_card_wbtFiber]; simp [CellMark.card_eq_sum_len, WBT.sum_len, mul_comm]

/-- Coefficient of `x^e` in `d • E^+_d` equals the cardinality of `markedSbtFiber d e`. -/
theorem coeff_nsmul_EPlusGen_eq_card_markedSbtFiber (d : ℕ) (e : MonoExp) :
    ((d : R) • EPlusGen R d).1.coeff e = ((markedSbtFiber d e).card : R) := by
  unfold markedSbtFiber; rw [Finset.card_map, Finset.card_sigma, SetLike.val_smul, coeff_smul,
    coeff_EPlusGen_eq_card_sbtFiber]; simp [CellMark.card_eq_sum_len, WBT.sum_len, mul_comm]

/-- Coefficient of `x^e` in `d • E_d` equals the signed sum over `markedSbtFiber d e`. -/
theorem coeff_nsmul_EGen_eq_sum_markedSbtFiber (d : ℕ) (e : MonoExp) :
    ((d : R) • EGen R d).1.coeff e = ∑ T ∈ markedSbtFiber d e, T.sgn R := by
  unfold markedSbtFiber; rw [Finset.sum_map, Finset.sum_sigma, SetLike.val_smul, coeff_smul,
    coeff_EGen_eq_sum_sbtFiber, Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ ↦ by
    simp [MarkedSBT.sigmaEquiv, MarkedSBT.sgn, CellMark.card_eq_sum_len, T.toWBT.sum_len]

/-- Formal power series expansion `H_d = ∑_{T ∈ WBT[d]} x_T` in `WithPiTopology`. -/
theorem hasSum_wbt_HGen [TopologicalSpace R] (d : ℕ) :
    HasSum (fun T : WBT d ↦ MvPowerSeries.monomial T.monom (1 : R)) (HGen R d).1 :=
  hasSum_monomial_of_fiber WBT.monom (wbtFiber d) (fun _ _ ↦ mem_wbtFiber_iff) _ _
    (coeff_HGen_eq_sum_wbtFiber d)

/-- Formal power series expansion `E^+_d = ∑_{T ∈ SBT[d]} x_T` in `WithPiTopology`. -/
theorem hasSum_sbt_EPlusGen [TopologicalSpace R] (d : ℕ) :
    HasSum (fun T : SBT d ↦ MvPowerSeries.monomial T.monom (1 : R)) (EPlusGen R d).1 :=
  hasSum_monomial_of_fiber SBT.monom (sbtFiber d) (fun _ _ ↦ mem_sbtFiber_iff) _ _
    (coeff_EPlusGen_eq_sum_sbtFiber d)

/-- Formal power series expansion `E_d = ∑_{T ∈ SBT[d]} sgn(T) x_T` in `WithPiTopology`. -/
theorem hasSum_sbt_EGen [TopologicalSpace R] (d : ℕ) :
    HasSum (fun T : SBT d ↦ MvPowerSeries.monomial T.monom (T.sgn R)) (EGen R d).1 :=
  hasSum_monomial_of_fiber SBT.monom (sbtFiber d) (fun _ _ ↦ mem_sbtFiber_iff) _ _
    (coeff_EGen_eq_sum_sbtFiber d)

/-- Formal power series expansion `P_d = ∑_{T ∈ RBT*[d]} x_T` in `WithPiTopology`. -/
theorem hasSum_markedRbt_PGen [TopologicalSpace R] (d : ℕ) :
    HasSum (fun T : MarkedRBT d ↦ MvPowerSeries.monomial T.monom (1 : R)) (PGen R d).1 :=
  hasSum_monomial_of_fiber MarkedRBT.monom (markedRbtFiber d) (fun _ _ ↦ mem_markedRbtFiber_iff)
    _ _ (coeff_PGen_eq_sum_markedRbtFiber d)

end SingleGenExpansions

/-! ### Poly Bar Tableaux (`PWBT`, `PSBT`, `PRBT`), Scanning Order, and Expansions -/

/-- A poly weak bar tableau (`PWBT(δ)`) of shape `δ`: WBTs indexed in scanning order by `δ`. -/
@[ext] structure PWBT {n : ℕ} (δ : PolyComp n) where
  /-- Component weak bar tableaux in scanning order. -/
  tabs : (i : Fin δ.blocks.length) → WBT (δ.blocks[i.1].deg : ℕ)
  deriving DecidableEq

namespace PWBT

instance instCoeFun {n : ℕ} (δ : PolyComp n) :
    CoeFun (PWBT δ) (fun _ ↦ (i : Fin δ.blocks.length) → WBT (δ.blocks[i.1].deg : ℕ)) := ⟨tabs⟩
/-- Equivalence with the raw dependent function type of component WBTs. -/
def tabsEquiv {n : ℕ} (δ : PolyComp n) :
    PWBT δ ≃ ((i : Fin δ.blocks.length) → WBT (δ.blocks[i.1].deg : ℕ)) :=
  ⟨tabs, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem tabsEquiv_apply {n : ℕ} (δ : PolyComp n) (T : PWBT δ) : tabsEquiv δ T = T.tabs := by rfl
theorem tabsEquiv_symm_apply {n : ℕ} (δ : PolyComp n)
    (f : (i : Fin δ.blocks.length) → WBT (δ.blocks[i.1].deg : ℕ)) :
    (tabsEquiv δ).symm f = ⟨f⟩ := by rfl
instance instUniqueEmpty : Unique (PWBT PolyComp.empty) where
  default := ⟨fun i ↦ Fin.elim0 i⟩; uniq _ := by ext i; exact Fin.elim0 i
/-- Number of component tableaux `ℓ(T) = ℓ(δ)`. -/
def length {n : ℕ} {δ : PolyComp n} (_T : PWBT δ) : ℕ := δ.length
@[simp] theorem length_apply {n : ℕ} {δ : PolyComp n} (T : PWBT δ) : T.length = δ.length := by rfl
/-- Total number of bars `B(T) = ∑_i ℓ(T_i)` across all component tableaux. -/
def totalBars {n : ℕ} {δ : PolyComp n} (T : PWBT δ) : ℕ :=
  ∑ i : Fin δ.blocks.length, (T i).numRows
theorem totalBars_def {n : ℕ} {δ : PolyComp n} (T : PWBT δ) :
    T.totalBars = ∑ i : Fin δ.blocks.length, (T i).bars.length := by rfl
/-- Total number of cells `|T| = ∑_i |T_i|` across all component tableaux. -/
def totalCells {n : ℕ} {δ : PolyComp n} (_T : PWBT δ) : ℕ :=
  ∑ i : Fin δ.blocks.length, (δ.blocks[i.1].deg : ℕ)
theorem totalCells_def {n : ℕ} {δ : PolyComp n} (T : PWBT δ) :
    T.totalCells = ∑ i : Fin δ.blocks.length, (δ.blocks[i.1].deg : ℕ) := by rfl
/-- Monomial exponent vector `x_T = ∑_i r_i • monom(T_i)` of a polyWBT. -/
noncomputable def monom {n : ℕ} {δ : PolyComp n} (T : PWBT δ) : MonoExp :=
  ∑ i : Fin δ.blocks.length, (δ.blocks[i.1].mult : ℕ) • (T i).monom
theorem monom_def {n : ℕ} {δ : PolyComp n} (T : PWBT δ) :
    T.monom = ∑ i : Fin δ.blocks.length, (δ.blocks[i.1].mult : ℕ) • (T i).monom := by rfl
@[simp] theorem monoDeg_monom {n : ℕ} {δ : PolyComp n} (T : PWBT δ) : monoDeg T.monom = n := by
  rw [monom_def, monoDeg_eq_weight, map_sum]
  simp_rw [← monoDeg_eq_weight, monoDeg_smul, WBT.monoDeg_monom, mul_comm _ (_ : ℕ),
    ← polyBlock_size_eq]
  exact (sum_fin_getElem δ.blocks PolyBlock.size).trans δ.sum_size
/-- Indices of component tableaux lying in multiplicity layer `r`, from left to right. -/
def layerIndices {n : ℕ} (δ : PolyComp n) (r : ℕ+) : List (Fin δ.blocks.length) :=
  (List.finRange δ.blocks.length).filter fun i ↦ δ.blocks[i.1].mult == r
theorem layerIndices_def {n : ℕ} (δ : PolyComp n) (r : ℕ+) :
    layerIndices δ r =
      (List.finRange δ.blocks.length).filter fun i ↦ δ.blocks[i.1].mult == r := by rfl
/-- All bars of `T` listed in scanning order (layers `1, 2, ...`, left-to-right,
top-to-bottom). -/
def scanBars {n : ℕ} {δ : PolyComp n} (T : PWBT δ) : List Bar :=
  (List.finRange δ.blocks.length).flatMap fun i ↦ (T i).bars
theorem scanBars_def {n : ℕ} {δ : PolyComp n} (T : PWBT δ) :
    T.scanBars = (List.finRange δ.blocks.length).flatMap fun i ↦ (T i).bars := by rfl
@[simp] theorem scanBars_length {n : ℕ} {δ : PolyComp n} (T : PWBT δ) :
    T.scanBars.length = T.totalBars := by
  rw [scanBars, List.length_flatMap, totalBars_def, ← Fin.sum_univ_def]
/-- Scanning-order precedence between component tableau positions in a polyWBT. -/
def occursAfter {n : ℕ} {δ : PolyComp n} (j i : Fin δ.blocks.length) : Prop := i < j
@[simp] theorem occursAfter_iff {n : ℕ} {δ : PolyComp n} {j i : Fin δ.blocks.length} :
    occursAfter j i ↔ i < j := Iff.rfl
/-- Bars of the last tableau in scanning order (`[]` when `δ` is empty). -/
@[expose] def lastBars {n : ℕ} {δ : PolyComp n} (T : PWBT δ) : List Bar :=
  if h : 0 < δ.blocks.length then (T ⟨δ.blocks.length - 1, Nat.sub_lt h Nat.one_pos⟩).bars else []
theorem lastBars_def {n : ℕ} {δ : PolyComp n} (T : PWBT δ) :
    T.lastBars = if h : 0 < δ.blocks.length then
      (T ⟨δ.blocks.length - 1, Nat.sub_lt h Nat.one_pos⟩).bars else [] := by rfl
@[simp] theorem lastBars_empty (T : PWBT PolyComp.empty) : T.lastBars = [] := by rfl

end PWBT

/-- Finite fiber of `PWBT δ` having monomial exponent vector `e`. -/
noncomputable def pwbtFiber {n : ℕ} (δ : PolyComp n) (e : MonoExp) : Finset (PWBT δ) :=
  (tupleFiberSub (fun _ ↦ WBT.monom) wbtFiber (fun _ _ _ ↦ mem_wbtFiber_iff) δ.blocks e).1.map
    (PWBT.tabsEquiv δ).symm.toEmbedding
@[simp] theorem mem_pwbtFiber_iff {n : ℕ} {δ : PolyComp n} {T : PWBT δ} {e : MonoExp} :
    T ∈ pwbtFiber δ e ↔ T.monom = e := by
  unfold pwbtFiber; rw [Finset.mem_map_equiv, Equiv.symm_symm, PWBT.monom_def]
  exact (tupleFiberSub (fun _ ↦ WBT.monom) wbtFiber (fun _ _ _ ↦ mem_wbtFiber_iff)
    δ.blocks e).2 T.tabs

/-- A poly strict bar tableau (`PSBT(δ)`) of shape `δ`: SBTs indexed in scanning order by `δ`. -/
@[ext] structure PSBT {n : ℕ} (δ : PolyComp n) where
  /-- Component strict bar tableaux in scanning order. -/
  tabs : (i : Fin δ.blocks.length) → SBT (δ.blocks[i.1].deg : ℕ)
  deriving DecidableEq

namespace PSBT

instance instCoeFun {n : ℕ} (δ : PolyComp n) :
    CoeFun (PSBT δ) (fun _ ↦ (i : Fin δ.blocks.length) → SBT (δ.blocks[i.1].deg : ℕ)) := ⟨tabs⟩
/-- Equivalence with the raw dependent function type of component SBTs. -/
def tabsEquiv {n : ℕ} (δ : PolyComp n) :
    PSBT δ ≃ ((i : Fin δ.blocks.length) → SBT (δ.blocks[i.1].deg : ℕ)) :=
  ⟨tabs, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem tabsEquiv_apply {n : ℕ} (δ : PolyComp n) (T : PSBT δ) : tabsEquiv δ T = T.tabs := by rfl
theorem tabsEquiv_symm_apply {n : ℕ} (δ : PolyComp n)
    (f : (i : Fin δ.blocks.length) → SBT (δ.blocks[i.1].deg : ℕ)) :
    (tabsEquiv δ).symm f = ⟨f⟩ := by rfl
/-- Underlying polyWBT of a polySBT. -/
@[expose] def toPWBT {n : ℕ} {δ : PolyComp n} (T : PSBT δ) : PWBT δ := ⟨fun i ↦ (T i).toWBT⟩
@[simp] theorem toPWBT_apply {n : ℕ} {δ : PolyComp n} (T : PSBT δ) (i : Fin δ.blocks.length) :
    T.toPWBT i = (T i).toWBT := rfl
/-- Number of component tableaux `ℓ(T) = ℓ(δ)`. -/
def length {n : ℕ} {δ : PolyComp n} (_T : PSBT δ) : ℕ := δ.length
@[simp] theorem length_apply {n : ℕ} {δ : PolyComp n} (T : PSBT δ) : T.length = δ.length := by rfl
/-- Total number of bars `B(T) = ∑_i ℓ(T_i)` across all component tableaux. -/
def totalBars {n : ℕ} {δ : PolyComp n} (T : PSBT δ) : ℕ := T.toPWBT.totalBars
theorem totalBars_def {n : ℕ} {δ : PolyComp n} (T : PSBT δ) :
    T.totalBars = ∑ i : Fin δ.blocks.length, (T i).numRows := by rfl
/-- Sign `psgn(T) = (-1)^{B(T)} = ∏_i sgn(T_i)` of a polySBT. -/
def psgn (R : Type*) [CommRing R] {n : ℕ} {δ : PolyComp n} (T : PSBT δ) : R :=
  (-1 : R) ^ T.totalBars
theorem psgn_def (R : Type*) [CommRing R] {n : ℕ} {δ : PolyComp n} (T : PSBT δ) :
    T.psgn R = (-1 : R) ^ T.totalBars := by rfl
theorem psgn_eq_prod_sgn (R : Type*) [CommRing R] {n : ℕ} {δ : PolyComp n} (T : PSBT δ) :
    T.psgn R = ∏ i : Fin δ.blocks.length, (T i).sgn R := by
  rw [psgn_def, totalBars_def, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_congr rfl fun i _ ↦ (SBT.sgn_def R (T i)).symm
/-- Monomial exponent vector `x_T` of a polySBT. -/
noncomputable def monom {n : ℕ} {δ : PolyComp n} (T : PSBT δ) : MonoExp := T.toPWBT.monom
theorem monom_def {n : ℕ} {δ : PolyComp n} (T : PSBT δ) :
    T.monom = ∑ i : Fin δ.blocks.length, (δ.blocks[i.1].mult : ℕ) • (T i).monom := by rfl
@[simp] theorem monoDeg_monom {n : ℕ} {δ : PolyComp n} (T : PSBT δ) : monoDeg T.monom = n :=
  T.toPWBT.monoDeg_monom
/-- All bars of `T` listed in scanning order. -/
def scanBars {n : ℕ} {δ : PolyComp n} (T : PSBT δ) : List Bar := T.toPWBT.scanBars
theorem scanBars_def {n : ℕ} {δ : PolyComp n} (T : PSBT δ) : T.scanBars = T.toPWBT.scanBars := by
  rfl

end PSBT

/-- Finite fiber of `PSBT δ` having monomial exponent vector `e`. -/
noncomputable def psbtFiber {n : ℕ} (δ : PolyComp n) (e : MonoExp) : Finset (PSBT δ) :=
  (tupleFiberSub (fun _ ↦ SBT.monom) sbtFiber (fun _ _ _ ↦ mem_sbtFiber_iff) δ.blocks e).1.map
    (PSBT.tabsEquiv δ).symm.toEmbedding
@[simp] theorem mem_psbtFiber_iff {n : ℕ} {δ : PolyComp n} {T : PSBT δ} {e : MonoExp} :
    T ∈ psbtFiber δ e ↔ T.monom = e := by
  unfold psbtFiber; rw [Finset.mem_map_equiv, Equiv.symm_symm, PSBT.monom_def]
  exact (tupleFiberSub (fun _ ↦ SBT.monom) sbtFiber (fun _ _ _ ↦ mem_sbtFiber_iff)
    δ.blocks e).2 T.tabs

/-- A poly rectangular bar tableau (`PRBT(δ)`) of polycomposition shape `δ`. -/
@[ext] structure PRBT {n : ℕ} (δ : PolyComp n) where
  /-- Component rectangular bar tableaux in scanning order. -/
  tabs : (i : Fin δ.blocks.length) → RBT (δ.blocks[i.1].deg : ℕ)
  deriving DecidableEq

namespace PRBT

instance instCoeFun {n : ℕ} (δ : PolyComp n) :
    CoeFun (PRBT δ) (fun _ ↦ (i : Fin δ.blocks.length) → RBT (δ.blocks[i.1].deg : ℕ)) := ⟨tabs⟩
/-- Equivalence with the raw dependent function type of component RBTs. -/
def tabsEquiv {n : ℕ} (δ : PolyComp n) :
    PRBT δ ≃ ((i : Fin δ.blocks.length) → RBT (δ.blocks[i.1].deg : ℕ)) :=
  ⟨tabs, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem tabsEquiv_apply {n : ℕ} (δ : PolyComp n) (T : PRBT δ) : tabsEquiv δ T = T.tabs := by rfl
theorem tabsEquiv_symm_apply {n : ℕ} (δ : PolyComp n)
    (f : (i : Fin δ.blocks.length) → RBT (δ.blocks[i.1].deg : ℕ)) :
    (tabsEquiv δ).symm f = ⟨f⟩ := by rfl
/-- Underlying polyWBT of a polyRBT. -/
@[expose] def toPWBT {n : ℕ} {δ : PolyComp n} (T : PRBT δ) : PWBT δ := ⟨fun i ↦ (T i).toWBT⟩
@[simp] theorem toPWBT_apply {n : ℕ} {δ : PolyComp n} (T : PRBT δ) (i : Fin δ.blocks.length) :
    T.toPWBT i = (T i).toWBT := rfl
/-- Monomial exponent vector `x_T` of a polyRBT. -/
noncomputable def monom {n : ℕ} {δ : PolyComp n} (T : PRBT δ) : MonoExp := T.toPWBT.monom
theorem monom_def {n : ℕ} {δ : PolyComp n} (T : PRBT δ) :
    T.monom = ∑ i : Fin δ.blocks.length, (δ.blocks[i.1].mult : ℕ) • (T i).monom := by rfl
@[simp] theorem monoDeg_monom {n : ℕ} {δ : PolyComp n} (T : PRBT δ) : monoDeg T.monom = n :=
  T.toPWBT.monoDeg_monom

end PRBT

/-- Finite fiber of `PRBT δ` having monomial exponent vector `e`. -/
noncomputable def prbtFiber {n : ℕ} (δ : PolyComp n) (e : MonoExp) : Finset (PRBT δ) :=
  (tupleFiberSub (fun _ ↦ RBT.monom) rbtFiber (fun _ _ _ ↦ mem_rbtFiber_iff) δ.blocks e).1.map
    (PRBT.tabsEquiv δ).symm.toEmbedding
@[simp] theorem mem_prbtFiber_iff {n : ℕ} {δ : PolyComp n} {T : PRBT δ} {e : MonoExp} :
    T ∈ prbtFiber δ e ↔ T.monom = e := by
  unfold prbtFiber; rw [Finset.mem_map_equiv, Equiv.symm_symm, PRBT.monom_def]
  exact (tupleFiberSub (fun _ ↦ RBT.monom) rbtFiber (fun _ _ _ ↦ mem_rbtFiber_iff)
    δ.blocks e).2 T.tabs

section PolyExpansions
variable {R : Type*} [CommRing R] {n : ℕ}

/-- Coefficient of `x^e` in `H_δ` as a sum over `pwbtFiber δ e`. -/
theorem coeff_evalComp_HGen_eq_sum_pwbtFiber (δ : PolyComp n) (e : MonoExp) :
    (evalComp (HGen R) δ).1.coeff e = ∑ _T ∈ pwbtFiber δ e, (1 : R) := by
  rw [evalComp_def, coeff_prod_evalBlock_eq_sum_tupleFiber (HGen R) (fun _ ↦ WBT.monom)
    wbtFiber (fun _ _ _ ↦ mem_wbtFiber_iff) (fun _ _ ↦ (1 : R)) coeff_HGen_eq_sum_wbtFiber]
  unfold pwbtFiber; rw [Finset.sum_map]; simp

/-- Coefficient of `x^e` in `H_δ` equals the cardinality of `pwbtFiber δ e`. -/
theorem coeff_evalComp_HGen_eq_card_pwbtFiber (δ : PolyComp n) (e : MonoExp) :
    (evalComp (HGen R) δ).1.coeff e = ((pwbtFiber δ e).card : R) := by
  simp [coeff_evalComp_HGen_eq_sum_pwbtFiber]

/-- Coefficient of `x^e` in `E^+_δ` as a sum over `psbtFiber δ e`. -/
theorem coeff_evalComp_EPlusGen_eq_sum_psbtFiber (δ : PolyComp n) (e : MonoExp) :
    (evalComp (EPlusGen R) δ).1.coeff e = ∑ _T ∈ psbtFiber δ e, (1 : R) := by
  rw [evalComp_def, coeff_prod_evalBlock_eq_sum_tupleFiber (EPlusGen R) (fun _ ↦ SBT.monom)
    sbtFiber (fun _ _ _ ↦ mem_sbtFiber_iff) (fun _ _ ↦ (1 : R)) coeff_EPlusGen_eq_sum_sbtFiber]
  unfold psbtFiber; rw [Finset.sum_map]; simp

/-- Coefficient of `x^e` in `E^+_δ` equals the cardinality of `psbtFiber δ e`. -/
theorem coeff_evalComp_EPlusGen_eq_card_psbtFiber (δ : PolyComp n) (e : MonoExp) :
    (evalComp (EPlusGen R) δ).1.coeff e = ((psbtFiber δ e).card : R) := by
  simp [coeff_evalComp_EPlusGen_eq_sum_psbtFiber]

/-- Coefficient of `x^e` in `E_δ` equals the signed sum over `psbtFiber δ e`. -/
theorem coeff_evalComp_EGen_eq_sum_psbtFiber (δ : PolyComp n) (e : MonoExp) :
    (evalComp (EGen R) δ).1.coeff e = ∑ T ∈ psbtFiber δ e, T.psgn R := by
  rw [evalComp_def, coeff_prod_evalBlock_eq_sum_tupleFiber (EGen R) (fun _ ↦ SBT.monom)
    sbtFiber (fun _ _ _ ↦ mem_sbtFiber_iff) (fun _ T ↦ T.sgn R) coeff_EGen_eq_sum_sbtFiber]
  unfold psbtFiber; rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun t _ ↦ (PSBT.psgn_eq_prod_sgn R ⟨t⟩).symm

/-- Formal power series expansion `H_δ = ∑_{T ∈ PWBT(δ)} x_T` in `WithPiTopology`. -/
theorem hasSum_pwbt_evalComp_HGen [TopologicalSpace R] (δ : PolyComp n) :
    HasSum (fun T : PWBT δ ↦ MvPowerSeries.monomial T.monom (1 : R)) (evalComp (HGen R) δ).1 :=
  hasSum_monomial_of_fiber PWBT.monom (pwbtFiber δ) (fun _ _ ↦ mem_pwbtFiber_iff) _ _
    (coeff_evalComp_HGen_eq_sum_pwbtFiber δ)

/-- Formal power series expansion `E^+_δ = ∑_{T ∈ PSBT(δ)} x_T` in `WithPiTopology`. -/
theorem hasSum_psbt_evalComp_EPlusGen [TopologicalSpace R] (δ : PolyComp n) :
    HasSum (fun T : PSBT δ ↦ MvPowerSeries.monomial T.monom (1 : R))
      (evalComp (EPlusGen R) δ).1 :=
  hasSum_monomial_of_fiber PSBT.monom (psbtFiber δ) (fun _ _ ↦ mem_psbtFiber_iff) _ _
    (coeff_evalComp_EPlusGen_eq_sum_psbtFiber δ)

/-- Formal power series expansion `E_δ = ∑_{T ∈ PSBT(δ)} psgn(T) x_T` in `WithPiTopology`. -/
theorem hasSum_psbt_evalComp_EGen [TopologicalSpace R] (δ : PolyComp n) :
    HasSum (fun T : PSBT δ ↦ MvPowerSeries.monomial T.monom (T.psgn R))
      (evalComp (EGen R) δ).1 :=
  hasSum_monomial_of_fiber PSBT.monom (psbtFiber δ) (fun _ _ ↦ mem_psbtFiber_iff) _ _
    (coeff_evalComp_EGen_eq_sum_psbtFiber δ)

end PolyExpansions

/-! ### Marked Poly Bar Tableaux (`MarkedPWBT`, `MarkedPSBT`, `MarkedPRBT`) and Expansions -/

private theorem card_cellMark_lastBars {n : ℕ} {δ : PolyComp n} (T : PWBT δ)
    (h : 0 < δ.blocks.length) : Fintype.card (CellMark T.lastBars) =
      (δ.blocks[δ.blocks.length - 1]'(Nat.sub_lt h Nat.one_pos)).deg := by
  rw [CellMark.card_eq_sum_len]; unfold PWBT.lastBars; rw [dite_eq_left h]
  exact (T ⟨δ.blocks.length - 1, Nat.sub_lt h Nat.one_pos⟩).sum_len

/-- A marked poly weak bar tableau (`PWBT*(δ)`): a `PWBT δ` with one cell marked in the last
component tableau in scanning order. -/
structure MarkedPWBT {n : ℕ} (δ : PolyComp n) where
  /-- Underlying unmarked polyWBT of shape `δ`. -/
  toPWBT : PWBT δ
  /-- Marked cell in the last component tableau. -/
  mark : CellMark toPWBT.lastBars
  deriving DecidableEq

namespace MarkedPWBT

/-- Equivalence with `(T : PWBT δ) × CellMark T.lastBars`. -/
def sigmaEquiv {n : ℕ} (δ : PolyComp n) : MarkedPWBT δ ≃ Σ T : PWBT δ, CellMark T.lastBars :=
  ⟨fun M ↦ ⟨M.1, M.2⟩, fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem sigmaEquiv_apply {n : ℕ} (δ : PolyComp n) (M : MarkedPWBT δ) :
    sigmaEquiv δ M = ⟨M.1, M.2⟩ := by rfl
theorem sigmaEquiv_symm_apply {n : ℕ} (δ : PolyComp n) (p : Σ T : PWBT δ, CellMark T.lastBars) :
    (sigmaEquiv δ).symm p = ⟨p.1, p.2⟩ := by rfl
theorem blocks_pos {n : ℕ} {δ : PolyComp n} (T : MarkedPWBT δ) : 0 < δ.blocks.length := by
  by_contra h
  exact IsEmpty.false ((by simp [PWBT.lastBars, h] : T.toPWBT.lastBars = []) ▸ T.mark)
instance instIsEmptyEmpty : IsEmpty (MarkedPWBT PolyComp.empty) :=
  ⟨fun T ↦ Nat.not_lt_zero _ T.blocks_pos⟩
/-- The bar containing the marked cell in the last tableau. -/
def markedBar {n : ℕ} {δ : PolyComp n} (T : MarkedPWBT δ) : Bar := T.mark.bar
@[simp] theorem markedBar_apply {n : ℕ} {δ : PolyComp n} (T : MarkedPWBT δ) :
    T.markedBar = T.mark.bar := by rfl
/-- Multiplicity weight `wt*(T) = r`, where `r` is the layer of the marked last tableau. -/
def wtStar {n : ℕ} {δ : PolyComp n} (T : MarkedPWBT δ) : ℕ :=
  (δ.blocks[δ.blocks.length - 1]'(Nat.sub_lt T.blocks_pos Nat.one_pos)).mult
theorem wtStar_def {n : ℕ} {δ : PolyComp n} (T : MarkedPWBT δ) :
    T.wtStar = (δ.blocks[δ.blocks.length - 1]'(Nat.sub_lt T.blocks_pos Nat.one_pos)).mult :=
  by rfl
/-- Number of component tableaux `ℓ(T) = ℓ(δ)`. -/
def length {n : ℕ} {δ : PolyComp n} (_T : MarkedPWBT δ) : ℕ := δ.length
@[simp] theorem length_apply {n : ℕ} {δ : PolyComp n} (T : MarkedPWBT δ) :
    T.length = δ.length := by rfl
/-- Monomial exponent vector `x_T` of a marked polyWBT. -/
noncomputable def monom {n : ℕ} {δ : PolyComp n} (T : MarkedPWBT δ) : MonoExp := T.toPWBT.monom
theorem monom_def {n : ℕ} {δ : PolyComp n} (T : MarkedPWBT δ) : T.monom = T.toPWBT.monom :=
  by rfl
@[simp] theorem monoDeg_monom {n : ℕ} {δ : PolyComp n} (T : MarkedPWBT δ) :
    monoDeg T.monom = n := T.toPWBT.monoDeg_monom

end MarkedPWBT

/-- Finite fiber of `MarkedPWBT δ` having monomial exponent vector `e`. -/
noncomputable def markedPwbtFiber {n : ℕ} (δ : PolyComp n) (e : MonoExp) :
    Finset (MarkedPWBT δ) :=
  ((pwbtFiber δ e).sigma fun T ↦ (Finset.univ : Finset (CellMark T.lastBars))).map
    (MarkedPWBT.sigmaEquiv δ).symm.toEmbedding
@[simp] theorem mem_markedPwbtFiber_iff {n : ℕ} {δ : PolyComp n} {T : MarkedPWBT δ}
    {e : MonoExp} : T ∈ markedPwbtFiber δ e ↔ T.monom = e := by
  simp [markedPwbtFiber, MarkedPWBT.sigmaEquiv, MarkedPWBT.monom_def]

/-- A marked poly strict bar tableau (`PSBT*(δ)`): a `PSBT δ` with one cell marked in the last
component tableau in scanning order. -/
structure MarkedPSBT {n : ℕ} (δ : PolyComp n) where
  /-- Underlying unmarked polySBT of shape `δ`. -/
  toPSBT : PSBT δ
  /-- Marked cell in the last component tableau. -/
  mark : CellMark toPSBT.toPWBT.lastBars
  deriving DecidableEq

namespace MarkedPSBT

/-- Equivalence with `(T : PSBT δ) × CellMark T.toPWBT.lastBars`. -/
def sigmaEquiv {n : ℕ} (δ : PolyComp n) :
    MarkedPSBT δ ≃ Σ T : PSBT δ, CellMark T.toPWBT.lastBars :=
  ⟨fun M ↦ ⟨M.1, M.2⟩, fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem sigmaEquiv_apply {n : ℕ} (δ : PolyComp n) (M : MarkedPSBT δ) :
    sigmaEquiv δ M = ⟨M.1, M.2⟩ := by rfl
theorem sigmaEquiv_symm_apply {n : ℕ} (δ : PolyComp n)
    (p : Σ T : PSBT δ, CellMark T.toPWBT.lastBars) :
    (sigmaEquiv δ).symm p = ⟨p.1, p.2⟩ := by rfl
/-- Underlying marked polyWBT of a marked polySBT. -/
@[expose] def toMarkedPWBT {n : ℕ} {δ : PolyComp n} (T : MarkedPSBT δ) : MarkedPWBT δ :=
  ⟨T.toPSBT.toPWBT, T.mark⟩
@[simp] theorem toMarkedPWBT_toPWBT {n : ℕ} {δ : PolyComp n} (T : MarkedPSBT δ) :
    T.toMarkedPWBT.toPWBT = T.toPSBT.toPWBT := rfl
@[simp] theorem toMarkedPWBT_mark {n : ℕ} {δ : PolyComp n} (T : MarkedPSBT δ) :
    T.toMarkedPWBT.mark = T.mark := rfl
instance instIsEmptyEmpty : IsEmpty (MarkedPSBT PolyComp.empty) :=
  ⟨fun T ↦ IsEmpty.false T.toMarkedPWBT⟩
/-- The bar containing the marked cell in the last tableau. -/
def markedBar {n : ℕ} {δ : PolyComp n} (T : MarkedPSBT δ) : Bar := T.mark.bar
@[simp] theorem markedBar_apply {n : ℕ} {δ : PolyComp n} (T : MarkedPSBT δ) :
    T.markedBar = T.mark.bar := by rfl
/-- Multiplicity weight `wt*(T) = r` of the marked last tableau. -/
def wtStar {n : ℕ} {δ : PolyComp n} (T : MarkedPSBT δ) : ℕ := T.toMarkedPWBT.wtStar
theorem wtStar_def {n : ℕ} {δ : PolyComp n} (T : MarkedPSBT δ) :
    T.wtStar = T.toMarkedPWBT.wtStar := by rfl
/-- Sign `psgn(T) = (-1)^{B(T)}` of a marked polySBT. -/
def psgn (R : Type*) [CommRing R] {n : ℕ} {δ : PolyComp n} (T : MarkedPSBT δ) : R :=
  T.toPSBT.psgn R
theorem psgn_def (R : Type*) [CommRing R] {n : ℕ} {δ : PolyComp n} (T : MarkedPSBT δ) :
    T.psgn R = T.toPSBT.psgn R := by rfl
/-- Number of component tableaux `ℓ(T) = ℓ(δ)`. -/
def length {n : ℕ} {δ : PolyComp n} (_T : MarkedPSBT δ) : ℕ := δ.length
@[simp] theorem length_apply {n : ℕ} {δ : PolyComp n} (T : MarkedPSBT δ) :
    T.length = δ.length := by rfl
/-- Monomial exponent vector `x_T` of a marked polySBT. -/
noncomputable def monom {n : ℕ} {δ : PolyComp n} (T : MarkedPSBT δ) : MonoExp := T.toPSBT.monom
theorem monom_def {n : ℕ} {δ : PolyComp n} (T : MarkedPSBT δ) : T.monom = T.toPSBT.monom :=
  by rfl
@[simp] theorem monoDeg_monom {n : ℕ} {δ : PolyComp n} (T : MarkedPSBT δ) :
    monoDeg T.monom = n := T.toPSBT.monoDeg_monom

end MarkedPSBT

/-- Finite fiber of `MarkedPSBT δ` having monomial exponent vector `e`. -/
noncomputable def markedPsbtFiber {n : ℕ} (δ : PolyComp n) (e : MonoExp) :
    Finset (MarkedPSBT δ) :=
  ((psbtFiber δ e).sigma fun T ↦ (Finset.univ : Finset (CellMark T.toPWBT.lastBars))).map
    (MarkedPSBT.sigmaEquiv δ).symm.toEmbedding
@[simp] theorem mem_markedPsbtFiber_iff {n : ℕ} {δ : PolyComp n} {T : MarkedPSBT δ}
    {e : MonoExp} : T ∈ markedPsbtFiber δ e ↔ T.monom = e := by
  simp [markedPsbtFiber, MarkedPSBT.sigmaEquiv, MarkedPSBT.monom_def]

/-- A marked poly rectangular bar tableau (`PRBT*(δ)`): a tuple of marked RBTs indexed by `δ`. -/
@[ext] structure MarkedPRBT {n : ℕ} (δ : PolyComp n) where
  /-- Component marked RBTs in scanning order. -/
  tabs : (i : Fin δ.blocks.length) → MarkedRBT (δ.blocks[i.1].deg : ℕ)
  deriving DecidableEq

namespace MarkedPRBT

instance instCoeFun {n : ℕ} (δ : PolyComp n) :
    CoeFun (MarkedPRBT δ)
      (fun _ ↦ (i : Fin δ.blocks.length) → MarkedRBT (δ.blocks[i.1].deg : ℕ)) := ⟨tabs⟩
/-- Equivalence with the raw dependent function type of component marked RBTs. -/
def tabsEquiv {n : ℕ} (δ : PolyComp n) :
    MarkedPRBT δ ≃ ((i : Fin δ.blocks.length) → MarkedRBT (δ.blocks[i.1].deg : ℕ)) :=
  ⟨tabs, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
theorem tabsEquiv_apply {n : ℕ} (δ : PolyComp n) (T : MarkedPRBT δ) : tabsEquiv δ T = T.tabs := by
  rfl
theorem tabsEquiv_symm_apply {n : ℕ} (δ : PolyComp n)
    (f : (i : Fin δ.blocks.length) → MarkedRBT (δ.blocks[i.1].deg : ℕ)) :
    (tabsEquiv δ).symm f = ⟨f⟩ := by rfl
instance instUniqueEmpty : Unique (MarkedPRBT PolyComp.empty) where
  default := ⟨fun i ↦ Fin.elim0 i⟩
  uniq _ := MarkedPRBT.ext (funext fun i ↦ Fin.elim0 i)
/-- Underlying unmarked polyRBT of a marked polyRBT. -/
@[expose] def toPRBT {n : ℕ} {δ : PolyComp n} (T : MarkedPRBT δ) : PRBT δ := ⟨fun i ↦ (T i).toRBT⟩
@[simp] theorem toPRBT_apply {n : ℕ} {δ : PolyComp n} (T : MarkedPRBT δ)
    (i : Fin δ.blocks.length) : T.toPRBT i = (T i).toRBT := rfl
/-- Number of component tableaux `ℓ(T) = ℓ(δ)`. -/
def length {n : ℕ} {δ : PolyComp n} (_T : MarkedPRBT δ) : ℕ := δ.length
@[simp] theorem length_apply {n : ℕ} {δ : PolyComp n} (T : MarkedPRBT δ) :
    T.length = δ.length := by rfl
/-- Monomial exponent vector `x_T` of a marked polyRBT. -/
noncomputable def monom {n : ℕ} {δ : PolyComp n} (T : MarkedPRBT δ) : MonoExp := T.toPRBT.monom
theorem monom_def {n : ℕ} {δ : PolyComp n} (T : MarkedPRBT δ) :
    T.monom = ∑ i : Fin δ.blocks.length, (δ.blocks[i.1].mult : ℕ) • (T i).monom := by rfl
@[simp] theorem monoDeg_monom {n : ℕ} {δ : PolyComp n} (T : MarkedPRBT δ) :
    monoDeg T.monom = n := T.toPRBT.monoDeg_monom

end MarkedPRBT

/-- Finite fiber of `MarkedPRBT δ` having monomial exponent vector `e`. -/
noncomputable def markedPrbtFiber {n : ℕ} (δ : PolyComp n) (e : MonoExp) :
    Finset (MarkedPRBT δ) :=
  (tupleFiberSub (fun _ ↦ MarkedRBT.monom) markedRbtFiber
    (fun _ _ _ ↦ mem_markedRbtFiber_iff) δ.blocks e).1.map
    (MarkedPRBT.tabsEquiv δ).symm.toEmbedding
@[simp] theorem mem_markedPrbtFiber_iff {n : ℕ} {δ : PolyComp n} {T : MarkedPRBT δ}
    {e : MonoExp} : T ∈ markedPrbtFiber δ e ↔ T.monom = e := by
  unfold markedPrbtFiber; rw [Finset.mem_map_equiv, Equiv.symm_symm, MarkedPRBT.monom_def]
  exact (tupleFiberSub (fun _ ↦ MarkedRBT.monom) markedRbtFiber
    (fun _ _ _ ↦ mem_markedRbtFiber_iff) δ.blocks e).2 T.tabs

private theorem sum_cellMark_wtStar {R : Type*} [CommRing R] {n : ℕ} {δ : PolyComp n}
    (T : PWBT δ) :
    ∑ m : CellMark T.lastBars, ((⟨T, m⟩ : MarkedPWBT δ).wtStar : R) = (δ.lastSize : R) := by
  by_cases h : 0 < δ.blocks.length
  · have hne : δ.blocks ≠ [] := List.ne_nil_of_length_pos h
    have hlast : δ.blocks[δ.blocks.length - 1]'(Nat.sub_lt h Nat.one_pos) =
        δ.blocks.getLast hne := (List.getLast_eq_getElem hne).symm
    have hconst : ∀ m ∈ (Finset.univ : Finset (CellMark T.lastBars)),
        ((⟨T, m⟩ : MarkedPWBT δ).wtStar : R) =
          ((δ.blocks[δ.blocks.length - 1]'(Nat.sub_lt h Nat.one_pos)).mult : R) :=
      fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ,
      card_cellMark_lastBars T h, nsmul_eq_mul, ← Nat.cast_mul, hlast, ← polyBlock_size_eq,
      ← δ.lastSize_eq_getLast hne]
  · have hnil : δ.blocks = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos h)
    have hn0 : n = 0 := by have hs := δ.sum_size; rw [hnil] at hs; exact hs.symm
    subst hn0
    have hδ : δ = PolyComp.empty := Subsingleton.elim _ _
    cases hδ
    rw [PolyComp.lastSize_empty, Nat.cast_zero]
    exact Finset.sum_eq_zero fun m _ ↦
      False.elim (IsEmpty.false (⟨T, m⟩ : MarkedPWBT PolyComp.empty))

section MarkedPolyExpansions
variable {R : Type*} [CommRing R] {n : ℕ}

/-- Coefficient of `x^e` in `L(δ) • H_δ` equals `∑_{T ∈ pwbt*(δ), x_T = x^e} wt*(T)`. -/
theorem coeff_lastSize_evalComp_HGen_eq_sum_markedPwbtFiber (δ : PolyComp n) (e : MonoExp) :
    ((δ.lastSize : R) • evalComp (HGen R) δ).1.coeff e =
      ∑ T ∈ markedPwbtFiber δ e, (T.wtStar : R) := by
  unfold markedPwbtFiber; rw [Finset.sum_map, Finset.sum_sigma, SetLike.val_smul, coeff_smul,
    coeff_evalComp_HGen_eq_sum_pwbtFiber, Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ ↦ by rw [mul_one]; exact (sum_cellMark_wtStar T).symm

/-- Coefficient of `x^e` in `L(δ) • E^+_δ` equals `∑_{T ∈ psbt*(δ), x_T = x^e} wt*(T)`. -/
theorem coeff_lastSize_evalComp_EPlusGen_eq_sum_markedPsbtFiber (δ : PolyComp n) (e : MonoExp) :
    ((δ.lastSize : R) • evalComp (EPlusGen R) δ).1.coeff e =
      ∑ T ∈ markedPsbtFiber δ e, (T.wtStar : R) := by
  unfold markedPsbtFiber; rw [Finset.sum_map, Finset.sum_sigma, SetLike.val_smul, coeff_smul,
    coeff_evalComp_EPlusGen_eq_sum_psbtFiber, Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ ↦ by rw [mul_one]; exact (sum_cellMark_wtStar T.toPWBT).symm

/-- Coefficient of `x^e` in `L(δ) • E_δ` equals `∑_{T ∈ psbt*(δ), x_T = x^e} psgn(T) * wt*(T)`. -/
theorem coeff_lastSize_evalComp_EGen_eq_sum_markedPsbtFiber (δ : PolyComp n) (e : MonoExp) :
    ((δ.lastSize : R) • evalComp (EGen R) δ).1.coeff e =
      ∑ T ∈ markedPsbtFiber δ e, T.psgn R * (T.wtStar : R) := by
  unfold markedPsbtFiber; rw [Finset.sum_map, Finset.sum_sigma, SetLike.val_smul, coeff_smul,
    coeff_evalComp_EGen_eq_sum_psbtFiber, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp only [MarkedPSBT.sigmaEquiv, Function.Embedding.coeFn_mk, Equiv.coe_fn_symm_mk,
    MarkedPSBT.psgn, MarkedPSBT.wtStar_def, MarkedPSBT.toMarkedPWBT, ← Finset.mul_sum]
  rw [sum_cellMark_wtStar T.toPWBT, mul_comm]

/-- Coefficient of `x^e` in `P_δ` as a sum over `markedPrbtFiber δ e`. -/
theorem coeff_evalComp_PGen_eq_sum_markedPrbtFiber (δ : PolyComp n) (e : MonoExp) :
    (evalComp (PGen R) δ).1.coeff e = ∑ _T ∈ markedPrbtFiber δ e, (1 : R) := by
  rw [evalComp_def, coeff_prod_evalBlock_eq_sum_tupleFiber (PGen R) (fun _ ↦ MarkedRBT.monom)
    markedRbtFiber (fun _ _ _ ↦ mem_markedRbtFiber_iff) (fun _ _ ↦ (1 : R))
    coeff_PGen_eq_sum_markedRbtFiber]
  unfold markedPrbtFiber; rw [Finset.sum_map]; simp

/-- Coefficient of `x^e` in `P_δ` equals the cardinality of `markedPrbtFiber δ e`. -/
theorem coeff_evalComp_PGen_eq_card_markedPrbtFiber (δ : PolyComp n) (e : MonoExp) :
    (evalComp (PGen R) δ).1.coeff e = ((markedPrbtFiber δ e).card : R) := by
  simp [coeff_evalComp_PGen_eq_sum_markedPrbtFiber]

/-- Formal power series expansion `L(δ) H_δ = ∑_{T ∈ PWBT*(δ)} wt*(T) x_T`. -/
theorem hasSum_markedPwbt_lastSize_evalComp_HGen [TopologicalSpace R] (δ : PolyComp n) :
    HasSum (fun T : MarkedPWBT δ ↦ MvPowerSeries.monomial T.monom (T.wtStar : R))
      ((δ.lastSize : R) • evalComp (HGen R) δ).1 :=
  hasSum_monomial_of_fiber MarkedPWBT.monom (markedPwbtFiber δ)
    (fun _ _ ↦ mem_markedPwbtFiber_iff) _ _
    (coeff_lastSize_evalComp_HGen_eq_sum_markedPwbtFiber δ)

/-- Formal power series expansion `L(δ) E^+_δ = ∑_{T ∈ PSBT*(δ)} wt*(T) x_T`. -/
theorem hasSum_markedPsbt_lastSize_evalComp_EPlusGen [TopologicalSpace R] (δ : PolyComp n) :
    HasSum (fun T : MarkedPSBT δ ↦ MvPowerSeries.monomial T.monom (T.wtStar : R))
      ((δ.lastSize : R) • evalComp (EPlusGen R) δ).1 :=
  hasSum_monomial_of_fiber MarkedPSBT.monom (markedPsbtFiber δ)
    (fun _ _ ↦ mem_markedPsbtFiber_iff) _ _
    (coeff_lastSize_evalComp_EPlusGen_eq_sum_markedPsbtFiber δ)

/-- Formal power series expansion `L(δ) E_δ = ∑_{T ∈ PSBT*(δ)} psgn(T) wt*(T) x_T`. -/
theorem hasSum_markedPsbt_lastSize_evalComp_EGen [TopologicalSpace R] (δ : PolyComp n) :
    HasSum (fun T : MarkedPSBT δ ↦ MvPowerSeries.monomial T.monom (T.psgn R * (T.wtStar : R)))
      ((δ.lastSize : R) • evalComp (EGen R) δ).1 :=
  hasSum_monomial_of_fiber MarkedPSBT.monom (markedPsbtFiber δ)
    (fun _ _ ↦ mem_markedPsbtFiber_iff) _ _
    (coeff_lastSize_evalComp_EGen_eq_sum_markedPsbtFiber δ)

/-- Formal power series expansion `P_δ = ∑_{T ∈ PRBT*(δ)} x_T`. -/
theorem hasSum_markedPrbt_evalComp_PGen [TopologicalSpace R] (δ : PolyComp n) :
    HasSum (fun T : MarkedPRBT δ ↦ MvPowerSeries.monomial T.monom (1 : R))
      (evalComp (PGen R) δ).1 :=
  hasSum_monomial_of_fiber MarkedPRBT.monom (markedPrbtFiber δ)
    (fun _ _ ↦ mem_markedPrbtFiber_iff) _ _ (coeff_evalComp_PGen_eq_sum_markedPrbtFiber δ)

end MarkedPolyExpansions

end Papers.arxiv_2510_12723
