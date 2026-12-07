module

/- Source paper attribution (adapted work):
   Adapted from: Mykola Khrypchenko, "Totally compatible structures on the
   radical of an incidence algebra", arXiv:2512.24881 (v4),
   https://arxiv.org/abs/2512.24881 (JoNAS 1(1), 2026, jonas:17219,
   DOI: 10.46298/jonas.17219). Copyright (c) 2026 Mykola Khrypchenko, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4
   formalization adapted from the source paper; no endorsement by the original
   author or licensor is implied.
-/

public import PaperLib.Order.Lattice.ModularIntervalLength
public import Mathlib.Order.Interval.Finset.Defs

import Mathlib.Order.Interval.Finset.Basic

/-!
# Poset Chain Lengths, Strict Pairs, and Strict Triples

Combinatorial foundations on finite and locally finite posets for classifying totally compatible
bilinear structures on the Jacobson radical of an incidence algebra (formalized under standard Lean
axioms `propext`, `Classical.choice`, `Quot.sound` inside `namespace Papers.arxiv_2512_24881`):

1. **Finite chain lengths, poset length, and closed-interval length**:
   combinatorial chain length $l(C) = |C| - 1$ (`chainLength`), global poset length $l(X)$
   (`posetLength`) with Krull-dimension bridge `posetLength_le_iff_krullDim_le` and length-$2$
   characterizations (`two_lt_posetLength_iff`, `posetLength_le_two_iff`), and closed-interval
   length $l(x, y)$ (`intervalLength`) with covering and strict betweenness criteria
   (`intervalLength_eq_one_iff_covBy`, `one_lt_intervalLength_iff_exists_oo`) as well as the
   canonical bridge `coe_intervalLength_eq_order_intervalLength` to `Order.intervalLength`.
2. **Strict pairs $X^2_<$, chain equivalence $\sim$, and chain-constant maps**:
   strict pairs `StrictPair`, single-chain corelation `StrictPair.SameChain`, generated equivalence
   `StrictPair.chainSetoid` ($\sim$) and quotient `StrictPairQuot`, chain-constant maps
   `IsConstantOnChains`, and class indicators `StrictPair.classIndicator`.
3. **Strict triples $X^3_<$ and chained equivalence $\approx$**:
   strict triples `StrictTriple`, chained corelation `StrictTriple.AreChained`, generated
   equivalence `StrictTriple.chainedSetoid` ($\approx$) and quotient `StrictTripleQuot`,
   four-chain equivalences `StrictTriple.chainedSetoid_four_chain`, and outer-pair compatibility
   `StrictTriple.chainSetoid_outerPair_of_chainedSetoid`.

## Source correspondence

Adapted from Mykola Khrypchenko, *Totally compatible structures on the radical of an incidence
algebra*, `arXiv:2512.24881` (`Matching-R_I_X_K__-05.tex`): Subsections 1.3–1.4 and Section 5.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2512_24881

open Finset

/-! ### 1. Finite chain lengths, poset length, and closed-interval length -/

/-- Combinatorial length $l(C) = |C| - 1$ of a finite subset $C \subseteq X$. -/
@[expose] def chainLength {X : Type*} (C : Finset X) : ℕ := C.card - 1
theorem chainLength_def {X : Type*} (C : Finset X) : chainLength C = C.card - 1 := rfl
@[simp, grind =] theorem chainLength_empty {X : Type*} : chainLength (∅ : Finset X) = 0 := rfl
@[simp, grind =] theorem chainLength_singleton {X : Type*} (x : X) :
    chainLength ({x} : Finset X) = 0 := by simp [chainLength_def]
theorem chainLength_pair {X : Type*} [DecidableEq X] {x y : X} (h : x ≠ y) :
    chainLength ({x, y} : Finset X) = 1 := by rw [chainLength_def, card_pair h]

section ChainHelpers
variable {X : Type*} [PartialOrder X]

private noncomputable def finsetChainSup (U : Finset X) : ℕ :=
  let _ := Classical.decEq X
  let _ := Classical.decPred fun C : Finset X ↦ C.Nonempty ∧ IsChain (· ≤ ·) (C : Set X)
  (U.powerset.filter fun C : Finset X ↦ C.Nonempty ∧ IsChain (· ≤ ·) (C : Set X)).sup chainLength

private lemma finsetChainSup_le_iff {U : Finset X} {n : ℕ} :
    finsetChainSup U ≤ n ↔
      ∀ C : Finset X, C ⊆ U → C.Nonempty → IsChain (· ≤ ·) (C : Set X) → chainLength C ≤ n := by
  dsimp only [finsetChainSup]
  let _ := Classical.decEq X
  let _ := Classical.decPred fun D : Finset X ↦ D.Nonempty ∧ IsChain (· ≤ ·) (D : Set X)
  rw [Finset.sup_le_iff]
  exact ⟨fun h C hsub hne hC ↦ h C (mem_filter.mpr ⟨mem_powerset.mpr hsub, hne, hC⟩),
    fun h C hC ↦ h C (mem_powerset.mp (mem_filter.mp hC).1) (mem_filter.mp hC).2.1
      (mem_filter.mp hC).2.2⟩

private lemma chainLength_le_finsetChainSup {U C : Finset X} (hsub : C ⊆ U)
    (hC : IsChain (· ≤ ·) (C : Set X)) : chainLength C ≤ finsetChainSup U := by
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  · dsimp only [finsetChainSup]
    let _ := Classical.decEq X
    let _ := Classical.decPred fun D : Finset X ↦ D.Nonempty ∧ IsChain (· ≤ ·) (D : Set X)
    exact le_sup (f := chainLength) (mem_filter.mpr ⟨mem_powerset.mpr hsub, hne, hC⟩)

private lemma exists_mem_finsetChainSup {U : Finset X} (hne : U.Nonempty) :
    ∃ C : Finset X, C ⊆ U ∧ C.Nonempty ∧ IsChain (· ≤ ·) (C : Set X) ∧
      chainLength C = finsetChainSup U := by
  dsimp only [finsetChainSup]
  let _ := Classical.decEq X
  let _ := Classical.decPred fun D : Finset X ↦ D.Nonempty ∧ IsChain (· ≤ ·) (D : Set X)
  obtain ⟨x₀, hx₀⟩ := hne
  let S := U.powerset.filter fun D : Finset X ↦ D.Nonempty ∧ IsChain (· ≤ ·) (D : Set X)
  have hSne : S.Nonempty := ⟨{x₀}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx₀),
    singleton_nonempty x₀, by simp⟩⟩
  obtain ⟨C, hCS, hsup⟩ := exists_mem_eq_sup S hSne chainLength
  obtain ⟨hsub, hCne, hC⟩ := mem_filter.mp hCS
  exact ⟨C, mem_powerset.mp hsub, hCne, hC, hsup.symm⟩

private lemma exists_min_of_isChain {C : Finset X} (hne : C.Nonempty)
    (hC : IsChain (· ≤ ·) (C : Set X)) : ∃ m ∈ C, ∀ x ∈ C, m ≤ x := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨a, mem_singleton_self a, fun _ hx ↦ (mem_singleton.mp hx).ge⟩
  | cons a s has _ ih =>
    obtain ⟨m, hms, hmin⟩ := ih (hC.mono fun _ hz ↦ mem_cons.mpr (Or.inr hz))
    have haC : a ∈ cons a s has := mem_cons_self a s
    have hmC : m ∈ cons a s has := mem_cons.mpr (Or.inr hms)
    rcases eq_or_ne a m with rfl | hne'
    · exact ⟨a, haC, fun x hx ↦ (mem_cons.mp hx).elim (fun h ↦ h.symm.le) (hmin x)⟩
    · rcases hC haC hmC hne' with ham | hma
      · exact ⟨a, haC, fun x hx ↦
          (mem_cons.mp hx).elim (fun h ↦ h.symm.le) fun hxs ↦ ham.trans (hmin x hxs)⟩
      · exact ⟨m, hmC, fun x hx ↦ (mem_cons.mp hx).elim (fun h ↦ h ▸ hma) (hmin x)⟩

/-- Every nonempty finite chain $C \subseteq X$ is realized by a strict chain `LTSeries X` of
length `chainLength C` starting at the minimum element of $C$. -/
theorem exists_ltSeries_of_isChain {C : Finset X} (hne : C.Nonempty)
    (hC : IsChain (· ≤ ·) (C : Set X)) :
    ∃ p : LTSeries X, p.length = chainLength C ∧ p.head ∈ C := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, C.card = k + 1 := Nat.exists_eq_succ_of_ne_zero hne.card_pos.ne'
  induction k generalizing C with
  | zero =>
    obtain ⟨a, rfl⟩ := card_eq_one.mp hk
    exact ⟨RelSeries.singleton _ a, by simp [chainLength_def], mem_singleton_self a⟩
  | succ k ih =>
    obtain ⟨m, hmC, hmin⟩ := exists_min_of_isChain hne hC
    let C' := C.erase m
    have hcard' : C'.card = k + 1 := by rw [card_erase_of_mem hmC, hk]; rfl
    obtain ⟨p', hp'len, hp'head⟩ := ih (card_pos.mp (hcard' ▸ Nat.succ_pos k))
      (hC.mono fun _ hz ↦ erase_subset m C hz) hcard'
    have hm_lt : m < p'.head :=
      lt_of_le_of_ne (hmin _ (erase_subset m C hp'head)) (ne_of_mem_erase hp'head).symm
    refine ⟨p'.cons m hm_lt, ?_, hmC⟩
    rw [RelSeries.cons_length, hp'len, chainLength_def, chainLength_def, hk, hcard']; omega

private lemma exists_finset_isChain_of_ltSeries (p : LTSeries X) :
    ∃ C : Finset X, C.Nonempty ∧ IsChain (· ≤ ·) (C : Set X) ∧ chainLength C = p.length := by
  let C : Finset X := univ.map ⟨p, p.strictMono.injective⟩
  refine ⟨C, ⟨p 0, by simp [C]⟩, fun a ha b hb _ ↦ ?_, by simp [C, chainLength_def]⟩
  obtain ⟨i, -, rfl⟩ := mem_map.mp ha; obtain ⟨j, -, rfl⟩ := mem_map.mp hb
  exact (le_total i j).imp (fun hij ↦ p.monotone hij) (fun hji ↦ p.monotone hji)

private lemma isChain_two_of_le {x y : X} (hxy : x ≤ y) : IsChain (· ≤ ·) ({x, y} : Set X) := by
  rintro a (rfl | rfl) b (rfl | rfl) _ <;> simp [hxy]

private lemma isChain_three_of_lt {x y z : X} (hxy : x < y) (hyz : y < z) :
    IsChain (· ≤ ·) ({x, y, z} : Set X) := by
  have hxz : x ≤ z := (hxy.trans hyz).le
  rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) _ <;> simp [hxy.le, hyz.le, hxz]

private lemma isChain_four_of_lt {w x y z : X} (hwx : w < x) (hxy : x < y) (hyz : y < z) :
    IsChain (· ≤ ·) ({w, x, y, z} : Set X) := by
  have hwy : w ≤ y := (hwx.trans hxy).le
  have hwz : w ≤ z := ((hwx.trans hxy).trans hyz).le
  have hxz : x ≤ z := (hxy.trans hyz).le
  rintro a (rfl | rfl | rfl | rfl) b (rfl | rfl | rfl | rfl) _ <;>
    simp [hwx.le, hxy.le, hyz.le, hwy, hwz, hxz]

private lemma isChain_finset_three_of_lt [DecidableEq X] {x y z : X} (hxy : x < y) (hyz : y < z) :
    IsChain (· ≤ ·) (({x, y, z} : Finset X) : Set X) := by simpa using isChain_three_of_lt hxy hyz

private lemma isChain_finset_four_of_lt [DecidableEq X] {w x y z : X}
    (hwx : w < x) (hxy : x < y) (hyz : y < z) :
    IsChain (· ≤ ·) (({w, x, y, z} : Finset X) : Set X) := by
  simpa using isChain_four_of_lt hwx hxy hyz

end ChainHelpers

section PosetLength
variable {X : Type*} [PartialOrder X] [Fintype X]

variable (X) in
/-- Length $l(X) = \max\{|C| - 1 : C \subseteq X \text{ nonempty chain}\}$ of a finite poset $X$. -/
noncomputable def posetLength : ℕ :=
  let _ := Classical.decEq X
  let _ := Classical.decPred fun C : Finset X ↦ C.Nonempty ∧ IsChain (· ≤ ·) (C : Set X)
  (univ.powerset.filter fun C : Finset X ↦ C.Nonempty ∧ IsChain (· ≤ ·) (C : Set X)).sup chainLength

theorem posetLength_def :
    posetLength X = (let _ := Classical.decEq X
      let _ := Classical.decPred fun C : Finset X ↦ C.Nonempty ∧ IsChain (· ≤ ·) (C : Set X)
      (univ.powerset.filter fun C : Finset X ↦
        C.Nonempty ∧ IsChain (· ≤ ·) (C : Set X)).sup chainLength) := by rfl

private lemma posetLength_eq_finsetChainSup : posetLength X = finsetChainSup (univ : Finset X) :=
  rfl

/-- Upper-bound characterization of `posetLength` in terms of nonempty chains. -/
theorem posetLength_le_iff {n : ℕ} :
    posetLength X ≤ n ↔
      ∀ C : Finset X, C.Nonempty → IsChain (· ≤ ·) (C : Set X) → chainLength C ≤ n := by
  rw [posetLength_eq_finsetChainSup, finsetChainSup_le_iff]
  exact ⟨fun h C ↦ h C (subset_univ C), fun h C _ ↦ h C⟩

/-- The length of an empty finite poset is $0$. -/
@[simp] theorem posetLength_of_isEmpty [IsEmpty X] : posetLength X = 0 :=
  Nat.eq_zero_of_le_zero (posetLength_le_iff.mpr fun _ ⟨x, _⟩ _ ↦ isEmptyElim x)

/-- Every finite chain $C \subseteq X$ has `chainLength C ≤ posetLength X`. -/
theorem chainLength_le_posetLength {C : Finset X} (hC : IsChain (· ≤ ·) (C : Set X)) :
    chainLength C ≤ posetLength X := chainLength_le_finsetChainSup (subset_univ C) hC

/-- On a nonempty finite poset $X$, `posetLength X` is attained by a nonempty chain and
bounds the length of every chain in $X$. -/
theorem exists_isChain_chainLength_eq_posetLength [Nonempty X] :
    ∃ C : Finset X, C.Nonempty ∧ IsChain (· ≤ ·) (C : Set X) ∧ chainLength C = posetLength X ∧
      ∀ D : Finset X, IsChain (· ≤ ·) (D : Set X) → chainLength D ≤ chainLength C := by
  obtain ⟨C, -, hne, hC, hlen⟩ := exists_mem_finsetChainSup (univ_nonempty (α := X))
  exact ⟨C, hne, hC, hlen, fun D hD ↦ hlen.symm ▸ chainLength_le_posetLength hD⟩

/-- For a nonempty finite poset $X$, `posetLength X` cast to `WithBot ℕ∞` equals
`Order.krullDim X`. -/
theorem coe_posetLength_eq_krullDim [Nonempty X] :
    (posetLength X : WithBot ℕ∞) = Order.krullDim X := by
  refine le_antisymm ?_ (iSup_le fun p ↦ ?_)
  · obtain ⟨C, hCne, hC, hlen, -⟩ := exists_isChain_chainLength_eq_posetLength (X := X)
    obtain ⟨p, hplen, -⟩ := exists_ltSeries_of_isChain hCne hC
    rw [← hlen, ← hplen]; exact Order.LTSeries.length_le_krullDim p
  · obtain ⟨C, -, hC, hlen⟩ := exists_finset_isChain_of_ltSeries p
    rw [← hlen]; exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (chainLength_le_posetLength hC))

/-- Unconditional upper-bound equivalence between `posetLength X` and `Order.krullDim X`. -/
theorem posetLength_le_iff_krullDim_le (n : ℕ) :
    posetLength X ≤ n ↔ Order.krullDim X ≤ (n : WithBot ℕ∞) := by
  rcases isEmpty_or_nonempty X with _ | _
  · simp [posetLength_of_isEmpty, Order.krullDim_eq_bot]
  · rw [← coe_posetLength_eq_krullDim]
    exact ⟨fun h ↦ WithBot.coe_le_coe.mpr (Nat.cast_le.mpr h),
      fun h ↦ Nat.cast_le.mp (WithBot.coe_le_coe.mp h)⟩

/-- A finite poset $X$ satisfies $2 < l(X)$ iff it contains $w < x < y < z$. -/
theorem two_lt_posetLength_iff :
    2 < posetLength X ↔ ∃ w x y z : X, w < x ∧ x < y ∧ y < z := by
  constructor
  · intro hlt
    have hNE : Nonempty X := by
      by_contra hE; rw [not_nonempty_iff] at hE; simp [posetLength_of_isEmpty] at hlt
    obtain ⟨C, hCne, hC, hlen, -⟩ := exists_isChain_chainLength_eq_posetLength (X := X)
    obtain ⟨p, hplen, -⟩ := exists_ltSeries_of_isChain hCne hC
    have hp3 : 3 ≤ p.length := by omega
    exact ⟨p ⟨0, by omega⟩, p ⟨1, by omega⟩, p ⟨2, by omega⟩, p ⟨3, by omega⟩,
      p.strictMono (Fin.mk_lt_mk.mpr (by omega)), p.strictMono (Fin.mk_lt_mk.mpr (by omega)),
      p.strictMono (Fin.mk_lt_mk.mpr (by omega))⟩
  · rintro ⟨w, x, y, z, hwx, hxy, hyz⟩
    classical
    have hwy : w < y := hwx.trans hxy
    have hwz : w < z := hwy.trans hyz
    have hxz : x < z := hxy.trans hyz
    have hle := chainLength_le_posetLength (isChain_finset_four_of_lt hwx hxy hyz)
    have hcard : ({w, x, y, z} : Finset X).card = 4 := by
      simp [hwx.ne, hwy.ne, hwz.ne, hxy.ne, hxz.ne, hyz.ne]
    rw [chainLength_def, hcard] at hle; omega

/-- A finite poset $X$ satisfies $l(X) \le 2$ iff every $x < y < z$ has $x$ minimal and $z$
maximal. -/
theorem posetLength_le_two_iff :
    posetLength X ≤ 2 ↔ ∀ x y z : X, x < y → y < z → IsMin x ∧ IsMax z := by
  rw [← not_lt, two_lt_posetLength_iff]
  refine ⟨fun h x y z hxy hyz ↦ ⟨not_not.mp fun hxmin ↦ ?_, not_not.mp fun hzmax ↦ ?_⟩,
    fun h ⟨w, x, y, z, hwx, hxy, hyz⟩ ↦ (h x y z hxy hyz).1.not_lt hwx⟩
  · obtain ⟨w, hwx⟩ := not_isMin_iff.mp hxmin; exact h ⟨w, x, y, z, hwx, hxy, hyz⟩
  · obtain ⟨w, hzw⟩ := not_isMax_iff.mp hzmax; exact h ⟨x, y, z, w, hxy, hyz, hzw⟩

end PosetLength

section IntervalLength
variable {X : Type*} [PartialOrder X] [LocallyFiniteOrder X]

/-- Closed-interval chain length $l(x, y)$ in a locally finite poset ($0$ when $x \not\le y$). -/
noncomputable def intervalLength (x y : X) : ℕ :=
  let _ := Classical.decEq X
  let _ := Classical.decPred fun C : Finset X ↦ C.Nonempty ∧ IsChain (· ≤ ·) (C : Set X)
  ((Icc x y).powerset.filter fun C : Finset X ↦
    C.Nonempty ∧ IsChain (· ≤ ·) (C : Set X)).sup chainLength

theorem intervalLength_def (x y : X) :
    intervalLength x y = (let _ := Classical.decEq X
      let _ := Classical.decPred fun C : Finset X ↦ C.Nonempty ∧ IsChain (· ≤ ·) (C : Set X)
      ((Icc x y).powerset.filter fun C : Finset X ↦
        C.Nonempty ∧ IsChain (· ≤ ·) (C : Set X)).sup chainLength) := by rfl

private lemma intervalLength_eq_finsetChainSup (x y : X) :
    intervalLength x y = finsetChainSup (Icc x y) := rfl

/-- Every finite chain $C \subseteq [x, y]$ has `chainLength C ≤ intervalLength x y`. -/
theorem chainLength_le_intervalLength {x y : X} {C : Finset X} (hsub : C ⊆ Icc x y)
    (hC : IsChain (· ≤ ·) (C : Set X)) : chainLength C ≤ intervalLength x y :=
  chainLength_le_finsetChainSup hsub hC

/-- Upper-bound characterization of `intervalLength`. -/
theorem intervalLength_le_iff {x y : X} {n : ℕ} :
    intervalLength x y ≤ n ↔
      ∀ C : Finset X, C ⊆ Icc x y → C.Nonempty → IsChain (· ≤ ·) (C : Set X) →
        chainLength C ≤ n := finsetChainSup_le_iff

/-- When $x \not\le y$, `intervalLength x y = 0`. -/
theorem intervalLength_eq_zero_of_not_le {x y : X} (h : ¬ x ≤ y) : intervalLength x y = 0 :=
  Nat.eq_zero_of_le_zero <| intervalLength_le_iff.mpr fun _ hsub ⟨_, hz⟩ _ ↦
    (h ((mem_Icc.mp (hsub hz)).1.trans (mem_Icc.mp (hsub hz)).2)).elim

/-- On a singleton interval $[x, x]$, `intervalLength x x = 0`. -/
@[simp, grind =] theorem intervalLength_self (x : X) : intervalLength x x = 0 := by
  refine Nat.eq_zero_of_le_zero (intervalLength_le_iff.mpr fun C hsub _ _ ↦ ?_)
  have hcard := card_le_card (Icc_self x ▸ hsub)
  rw [card_singleton] at hcard; rw [chainLength_def]; omega

/-- `intervalLength x y` agrees with `posetLength` of `Finset.Icc x y`. -/
theorem intervalLength_eq_posetLength_Icc (x y : X) :
    intervalLength x y = posetLength (Icc x y) := by
  classical
  refine le_antisymm (intervalLength_le_iff.mpr fun C hsub _ hC ↦ ?_)
    (posetLength_le_iff.mpr fun D _ hD ↦ ?_)
  · let D : Finset (Icc x y) := C.subtype (· ∈ Icc x y)
    have hcard : D.card = C.card := by rw [card_subtype, filter_true_of_mem fun z hz ↦ hsub hz]
    have hD : IsChain (· ≤ ·) (D : Set (Icc x y)) := fun _ ha _ hb hab ↦
      hC (mem_subtype.mp ha) (mem_subtype.mp hb) (Subtype.coe_ne_coe.mpr hab)
    have hle := chainLength_le_posetLength hD
    rwa [chainLength_def, hcard, ← chainLength_def] at hle
  · let C : Finset X := D.map (Function.Embedding.subtype _)
    have hsub : C ⊆ Icc x y := fun _ hz ↦ by obtain ⟨u, -, rfl⟩ := mem_map.mp hz; exact u.2
    have hC : IsChain (· ≤ ·) (C : Set X) := fun _ ha _ hb hab ↦ by
      obtain ⟨u, hu, rfl⟩ := mem_map.mp ha; obtain ⟨v, hv, rfl⟩ := mem_map.mp hb
      exact hD hu hv (Subtype.coe_ne_coe.mp hab)
    simpa [C, chainLength_def] using chainLength_le_intervalLength hsub hC

/-- Canonical bridge: `intervalLength x y` cast to `ℕ∞` agrees with `Order.intervalLength x y`
from `PaperLib.Order.Lattice.ModularIntervalLength`. -/
theorem coe_intervalLength_eq_order_intervalLength (x y : X) :
    (intervalLength x y : ℕ∞) = Order.intervalLength x y := by
  by_cases hxy : x ≤ y
  · have : Nonempty (Icc x y) := ⟨⟨x, left_mem_Icc.mpr hxy⟩⟩
    let e : Set.Icc x y ≃o Icc x y :=
      { toFun := fun z ↦ ⟨z.1, mem_Icc.mpr z.2⟩
        invFun := fun z ↦ ⟨z.1, mem_Icc.mp z.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    rw [Order.intervalLength_def, Order.krullDim_eq_of_orderIso e,
      ← coe_posetLength_eq_krullDim, ← intervalLength_eq_posetLength_Icc]
    rfl
  · rw [intervalLength_eq_zero_of_not_le hxy, Order.intervalLength_of_not_le hxy, Nat.cast_zero]

/-- Whenever $x < y$, $1 \le l(x, y)$. -/
theorem one_le_intervalLength_of_lt {x y : X} (h : x < y) : 1 ≤ intervalLength x y := by
  classical
  have hsub : ({x, y} : Finset X) ⊆ Icc x y := fun z hz ↦ by
    rcases mem_insert.mp hz with rfl | hzy
    · exact left_mem_Icc.mpr h.le
    · rw [mem_singleton.mp hzy]; exact right_mem_Icc.mpr h.le
  have hle := chainLength_le_intervalLength hsub (by simpa using isChain_two_of_le h.le)
  rwa [chainLength_pair h.ne] at hle

/-- For $x < y$, $1 < l(x, y)$ iff there exists $z$ with $x < z < y$. -/
theorem one_lt_intervalLength_iff_exists_oo {x y : X} (h : x < y) :
    1 < intervalLength x y ↔ ∃ z : X, x < z ∧ z < y := by
  classical
  constructor
  · intro hlt
    by_contra hno; push Not at hno
    have hle : intervalLength x y ≤ 1 := intervalLength_le_iff.mpr fun C hsub _ _ ↦ by
      have hCsub : C ⊆ {x, y} := fun w hw ↦ by
        obtain ⟨hxw, hwy⟩ := mem_Icc.mp (hsub hw)
        rcases eq_or_lt_of_le hxw with hxeq | hxw'
        · exact hxeq ▸ mem_insert_self x {y}
        · exact (eq_of_le_of_not_lt hwy (hno w hxw')).symm ▸
            mem_insert_of_mem (mem_singleton_self y)
      have hcard : C.card ≤ 2 := (card_le_card hCsub).trans (card_pair h.ne).le
      rw [chainLength_def]; omega
    omega
  · rintro ⟨z, hxz, hzy⟩
    have hsub : ({x, z, y} : Finset X) ⊆ Icc x y := fun u hu ↦ by
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact mem_Icc.mpr ⟨le_rfl, h.le⟩
      · exact mem_Icc.mpr ⟨hxz.le, hzy.le⟩
      · exact mem_Icc.mpr ⟨h.le, le_rfl⟩
    have hle := chainLength_le_intervalLength hsub (isChain_finset_three_of_lt hxz hzy)
    have hcard : ({x, z, y} : Finset X).card = 3 := by simp [hxz.ne, h.ne, hzy.ne]
    rw [chainLength_def, hcard] at hle; omega

/-- For $x < y$, $l(x, y) = 1$ iff $x \lessdot y$. -/
theorem intervalLength_eq_one_iff_covBy {x y : X} (h : x < y) :
    intervalLength x y = 1 ↔ x ⋖ y := by
  have h1 : 1 ≤ intervalLength x y := one_le_intervalLength_of_lt h
  have hiff : intervalLength x y = 1 ↔ ¬ 1 < intervalLength x y := by omega
  rw [hiff, one_lt_intervalLength_iff_exists_oo h, covBy_iff_Ioo_eq, Set.eq_empty_iff_forall_notMem]
  simp [Set.mem_Ioo, h]

/-- On a finite poset $X$, every interval length $l(x, y)$ is bounded above by $l(X)$. -/
theorem intervalLength_le_posetLength [Fintype X] (x y : X) :
    intervalLength x y ≤ posetLength X :=
  intervalLength_le_iff.mpr fun _ _ _ hC ↦ chainLength_le_posetLength hC

/-- Strict left-antitonicity of `intervalLength`: $a < x \le y \implies l(x, y) < l(a, y)$. -/
theorem lt_intervalLength_of_lt_left {a x y : X} (hax : a < x) (hxy : x ≤ y) :
    intervalLength x y < intervalLength a y := by
  classical
  obtain ⟨C, hsub, hne, hC, hlen⟩ := exists_mem_finsetChainSup (nonempty_Icc.mpr hxy)
  have haC : a ∉ C := fun ha ↦ hax.not_ge (mem_Icc.mp (hsub ha)).1
  have hsub' : insert a C ⊆ Icc a y := fun z hz ↦ mem_Icc.mpr <| by
    rcases mem_insert.mp hz with rfl | hzC
    · exact ⟨le_rfl, hax.le.trans hxy⟩
    · exact ⟨hax.le.trans (mem_Icc.mp (hsub hzC)).1, (mem_Icc.mp (hsub hzC)).2⟩
  have hC' : IsChain (· ≤ ·) ((insert a C : Finset X) : Set X) := by
    rw [coe_insert]; exact hC.insert fun z hz _ ↦ Or.inl (hax.le.trans (mem_Icc.mp (hsub hz)).1)
  have hle := chainLength_le_intervalLength hsub' hC'
  have hpos : 1 ≤ C.card := hne.card_pos
  rw [chainLength_def, card_insert_of_notMem haC] at hle
  rw [intervalLength_eq_finsetChainSup x y, ← hlen, chainLength_def]; omega

/-- Strict right-monotonicity of `intervalLength`: $x \le y < b \implies l(x, y) < l(x, b)$. -/
theorem lt_intervalLength_of_lt_right {x y b : X} (hxy : x ≤ y) (hyb : y < b) :
    intervalLength x y < intervalLength x b := by
  classical
  obtain ⟨C, hsub, hne, hC, hlen⟩ := exists_mem_finsetChainSup (nonempty_Icc.mpr hxy)
  have hbC : b ∉ C := fun hb ↦ hyb.not_ge (mem_Icc.mp (hsub hb)).2
  have hsub' : insert b C ⊆ Icc x b := fun z hz ↦ mem_Icc.mpr <| by
    rcases mem_insert.mp hz with rfl | hzC
    · exact ⟨hxy.trans hyb.le, le_rfl⟩
    · exact ⟨(mem_Icc.mp (hsub hzC)).1, (mem_Icc.mp (hsub hzC)).2.trans hyb.le⟩
  have hC' : IsChain (· ≤ ·) ((insert b C : Finset X) : Set X) := by
    rw [coe_insert]; exact hC.insert fun z hz _ ↦ Or.inr ((mem_Icc.mp (hsub hz)).2.trans hyb.le)
  have hle := chainLength_le_intervalLength hsub' hC'
  have hpos : 1 ≤ C.card := hne.card_pos
  rw [chainLength_def, card_insert_of_notMem hbC] at hle
  rw [intervalLength_eq_finsetChainSup x y, ← hlen, chainLength_def]; omega

end IntervalLength

/-! ### 2. Strict pairs $X^2_<$, chain equivalence $\sim$, and chain-constant maps -/

/-- The type $X^2_< = \{(x, y) \in X \times X : x < y\}$ of strictly ordered pairs in $X$. -/
abbrev StrictPair (X : Type*) [LT X] : Type _ := {p : X × X // p.1 < p.2}

namespace StrictPair

section LT
variable {X : Type*} [LT X]
/-- Constructor of `StrictPair` from a strict inequality $x < y$. -/
@[expose] def mk' {x y : X} (h : x < y) : StrictPair X := ⟨(x, y), h⟩
theorem mk'_def {x y : X} (h : x < y) : mk' h = ⟨(x, y), h⟩ := rfl
@[simp, grind =] theorem val_mk' {x y : X} (h : x < y) : (mk' h).1 = (x, y) := rfl
/-- First coordinate $x$ of a strict pair $(x, y) \in X^2_<$. -/
@[expose] def fst (p : StrictPair X) : X := p.1.1
theorem fst_def (p : StrictPair X) : p.fst = p.1.1 := rfl
@[simp, grind =] theorem fst_mk' {x y : X} (h : x < y) : (mk' h).fst = x := rfl
/-- Second coordinate $y$ of a strict pair $(x, y) \in X^2_<$. -/
@[expose] def snd (p : StrictPair X) : X := p.1.2
theorem snd_def (p : StrictPair X) : p.snd = p.1.2 := rfl
@[simp, grind =] theorem snd_mk' {x y : X} (h : x < y) : (mk' h).snd = y := rfl
/-- Proof that `p.fst < p.snd` for any `p : StrictPair X`. -/
theorem lt (p : StrictPair X) : p.fst < p.snd := p.2
/-- Coordinatewise extensionality for `StrictPair`. -/
theorem ext {p q : StrictPair X} (h₁ : p.fst = q.fst) (h₂ : p.snd = q.snd) : p = q :=
  Subtype.ext (Prod.ext h₁ h₂)
end LT

section PartialOrder
variable {X : Type*} [PartialOrder X]

/-- Single-chain relation on $X^2_<$: $p$ and $q$ lie in a common chain $C \subseteq X$. -/
def SameChain (p q : StrictPair X) : Prop :=
  ∃ C : Set X, IsChain (· ≤ ·) C ∧ p.1.1 ∈ C ∧ p.1.2 ∈ C ∧ q.1.1 ∈ C ∧ q.1.2 ∈ C
theorem sameChain_def (p q : StrictPair X) :
    SameChain p q =
      (∃ C : Set X, IsChain (· ≤ ·) C ∧ p.1.1 ∈ C ∧ p.1.2 ∈ C ∧ q.1.1 ∈ C ∧ q.1.2 ∈ C) := by rfl

@[simp, grind =] theorem sameChain_iff_isChain_pair (p q : StrictPair X) :
    SameChain p q ↔ IsChain (· ≤ ·) ({p.1.1, p.1.2, q.1.1, q.1.2} : Set X) := by
  refine ⟨fun ⟨C, hC, hp1, hp2, hq1, hq2⟩ ↦ hC.mono ?_, fun h ↦ ⟨_, h, by simp⟩⟩
  rintro z (rfl | rfl | rfl | rfl) <;> assumption

/-- Reflexivity of `StrictPair.SameChain`. -/
theorem SameChain.refl (p : StrictPair X) : SameChain p p := by
  rw [sameChain_iff_isChain_pair]
  rintro a (rfl | rfl | rfl | rfl) b (rfl | rfl | rfl | rfl) _ <;> simp [p.2.le]

/-- Symmetry of `StrictPair.SameChain`. -/
theorem SameChain.symm {p q : StrictPair X} (h : SameChain p q) : SameChain q p :=
  let ⟨C, hC, hp1, hp2, hq1, hq2⟩ := h; ⟨C, hC, hq1, hq2, hp1, hp2⟩

/-- For $x < y < z$, $(x, y)$ and $(x, z)$ lie in $\{x, y, z\}$. -/
theorem sameChain_mk'_left {x y z : X} (hxy : x < y) (hyz : y < z) :
    SameChain (mk' hxy) (mk' (hxy.trans hyz)) := ⟨{x, y, z}, isChain_three_of_lt hxy hyz, by simp⟩
/-- For $x < y < z$, $(y, z)$ and $(x, z)$ lie in $\{x, y, z\}$. -/
theorem sameChain_mk'_right {x y z : X} (hxy : x < y) (hyz : y < z) :
    SameChain (mk' hyz) (mk' (hxy.trans hyz)) := ⟨{x, y, z}, isChain_three_of_lt hxy hyz, by simp⟩
/-- For $x < y < z$, $(x, y)$ and $(y, z)$ lie in $\{x, y, z\}$. -/
theorem sameChain_mk'_step {x y z : X} (hxy : x < y) (hyz : y < z) :
    SameChain (mk' hxy) (mk' hyz) := ⟨{x, y, z}, isChain_three_of_lt hxy hyz, by simp⟩

variable (X) in
/-- Equivalence relation $\sim$ on $X^2_<$ generated by `StrictPair.SameChain`. -/
def chainSetoid : Setoid (StrictPair X) := Relation.EqvGen.setoid SameChain
theorem chainSetoid_def : chainSetoid X = Relation.EqvGen.setoid SameChain := by rfl
/-- Any two strict pairs lying in a common chain are $\sim$-equivalent. -/
theorem chainSetoid_of_sameChain {p q : StrictPair X} (h : SameChain p q) :
    (chainSetoid X).r p q := Relation.EqvGen.rel p q h

end PartialOrder
end StrictPair

/-- The quotient $X^2_< / {\sim}$ of strict pairs modulo `StrictPair.chainSetoid`. -/
abbrev StrictPairQuot (X : Type*) [PartialOrder X] : Type _ :=
  Quotient (StrictPair.chainSetoid X)

section ConstantOnChains
variable {X K : Type*} [PartialOrder X]

/-- A map $\sigma : X^2_< \to K$ is constant on chains if $\sigma(p) = \sigma(q)$ whenever $p$ and
$q$ lie in a common chain of $X$. -/
def IsConstantOnChains (σ : StrictPair X → K) : Prop :=
  ∀ p q : StrictPair X, StrictPair.SameChain p q → σ p = σ q
theorem isConstantOnChains_def (σ : StrictPair X → K) :
    IsConstantOnChains σ = (∀ p q : StrictPair X, StrictPair.SameChain p q → σ p = σ q) := by rfl
/-- Any constant map $X^2_< \to K$ is constant on chains. -/
theorem isConstantOnChains_const (c : K) : IsConstantOnChains (fun _ : StrictPair X ↦ c) :=
  fun _ _ _ ↦ rfl

/-- A map $\sigma : X^2_< \to K$ is constant on chains iff it is constant on $\sim$-classes. -/
theorem isConstantOnChains_iff_eq_of_equiv {σ : StrictPair X → K} :
    IsConstantOnChains σ ↔
      ∀ p q : StrictPair X, (StrictPair.chainSetoid X).r p q → σ p = σ q := by
  refine ⟨fun hσ p q hpq ↦ ?_, fun h p q hpq ↦ h p q (Relation.EqvGen.rel p q hpq)⟩
  induction hpq with
  | rel a b hab => exact hσ a b hab
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end ConstantOnChains

namespace StrictPair

/-- Indicator map $\sigma_{\mathcal{C}} : X^2_< \to K$ of a $\sim$-class $\mathcal{C}$. -/
noncomputable def classIndicator (K : Type*) [Zero K] [One K] {X : Type*} [PartialOrder X]
    (C : StrictPairQuot X) (p : StrictPair X) : K := by
  classical exact if Quotient.mk (chainSetoid X) p = C then 1 else 0
theorem classIndicator_def (K : Type*) [Zero K] [One K] {X : Type*} [PartialOrder X]
    (C : StrictPairQuot X) (p : StrictPair X) : classIndicator K C p =
      (by classical exact if Quotient.mk (chainSetoid X) p = C then 1 else 0) := by rfl
theorem classIndicator_of_mk_eq (K : Type*) [Zero K] [One K] {X : Type*} [PartialOrder X]
    {C : StrictPairQuot X} {p : StrictPair X} (h : Quotient.mk (chainSetoid X) p = C) :
    classIndicator K C p = 1 := by rw [classIndicator_def]; simp [h]
theorem classIndicator_of_mk_ne (K : Type*) [Zero K] [One K] {X : Type*} [PartialOrder X]
    {C : StrictPairQuot X} {p : StrictPair X} (h : Quotient.mk (chainSetoid X) p ≠ C) :
    classIndicator K C p = 0 := by rw [classIndicator_def]; simp [h]

/-- The indicator map $\sigma_{\mathcal{C}}$ of any $\sim$-class $\mathcal{C}$ is constant on
chains. -/
theorem isConstantOnChains_classIndicator (K : Type*) [Zero K] [One K] {X : Type*}
    [PartialOrder X] (C : StrictPairQuot X) : IsConstantOnChains (classIndicator K C) := fun p q h ↦
  by rw [classIndicator_def, classIndicator_def, Quotient.sound (chainSetoid_of_sameChain h)]

end StrictPair

/-! ### 3. Strict triples $X^3_<$ and chained equivalence $\approx$ -/

/-- The type $X^3_< = \{(x, y, z) \in X^3 : x < y < z\}$ of strictly increasing triples in $X$. -/
abbrev StrictTriple (X : Type*) [LT X] : Type _ :=
  {t : X × X × X // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

namespace StrictTriple

section LT
variable {X : Type*} [LT X]
/-- Constructor of `StrictTriple` from $x < y$ and $y < z$. -/
@[expose] def mk' {x y z : X} (hxy : x < y) (hyz : y < z) : StrictTriple X := ⟨(x, y, z), hxy, hyz⟩
theorem mk'_def {x y z : X} (hxy : x < y) (hyz : y < z) : mk' hxy hyz = ⟨(x, y, z), hxy, hyz⟩ := rfl
@[simp, grind =] theorem val_mk' {x y z : X} (hxy : x < y) (hyz : y < z) :
    (mk' hxy hyz).1 = (x, y, z) := rfl
/-- First coordinate $x$ of $(x, y, z) \in X^3_<$. -/
@[expose] def fst (t : StrictTriple X) : X := t.1.1
/-- Middle coordinate $y$ of $(x, y, z) \in X^3_<$. -/
@[expose] def snd (t : StrictTriple X) : X := t.1.2.1
/-- Third coordinate $z$ of $(x, y, z) \in X^3_<$. -/
@[expose] def trd (t : StrictTriple X) : X := t.1.2.2
theorem fst_def (t : StrictTriple X) : t.fst = t.1.1 := rfl
theorem snd_def (t : StrictTriple X) : t.snd = t.1.2.1 := rfl
theorem trd_def (t : StrictTriple X) : t.trd = t.1.2.2 := rfl
@[simp, grind =] theorem fst_mk' {x y z : X} (hxy : x < y) (hyz : y < z) :
    (mk' hxy hyz).fst = x := rfl
@[simp, grind =] theorem snd_mk' {x y z : X} (hxy : x < y) (hyz : y < z) :
    (mk' hxy hyz).snd = y := rfl
@[simp, grind =] theorem trd_mk' {x y z : X} (hxy : x < y) (hyz : y < z) :
    (mk' hxy hyz).trd = z := rfl
/-- Proof that `t.fst < t.snd` for `t : StrictTriple X`. -/
theorem lt_fst_snd (t : StrictTriple X) : t.fst < t.snd := t.2.1
/-- Proof that `t.snd < t.trd` for `t : StrictTriple X`. -/
theorem lt_snd_trd (t : StrictTriple X) : t.snd < t.trd := t.2.2
/-- Coordinatewise extensionality for `StrictTriple`. -/
theorem ext {t₁ t₂ : StrictTriple X} (h₁ : t₁.fst = t₂.fst) (h₂ : t₁.snd = t₂.snd)
    (h₃ : t₁.trd = t₂.trd) : t₁ = t₂ := Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h₃))
end LT

section Preorder
variable {X : Type*} [Preorder X]
/-- Outer endpoint pair $(x, z) \in X^2_<$ of a strict triple $(x, y, z) \in X^3_<$. -/
@[expose] def outerPair (t : StrictTriple X) : StrictPair X :=
  ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩
theorem outerPair_def (t : StrictTriple X) :
    t.outerPair = ⟨(t.1.1, t.1.2.2), t.2.1.trans t.2.2⟩ := rfl
@[simp, grind =] theorem outerPair_mk' {x y z : X} (hxy : x < y) (hyz : y < z) :
    (mk' hxy hyz).outerPair = StrictPair.mk' (hxy.trans hyz) := rfl
end Preorder

section PartialOrder
variable {X : Type*} [PartialOrder X]

/-- Chained relation on $X^3_<$: $t_1$ and $t_2$ lie in a common chain $C \subseteq X$. -/
def AreChained (t₁ t₂ : StrictTriple X) : Prop :=
  ∃ C : Set X, IsChain (· ≤ ·) C ∧
    t₁.1.1 ∈ C ∧ t₁.1.2.1 ∈ C ∧ t₁.1.2.2 ∈ C ∧ t₂.1.1 ∈ C ∧ t₂.1.2.1 ∈ C ∧ t₂.1.2.2 ∈ C
theorem areChained_def (t₁ t₂ : StrictTriple X) :
    AreChained t₁ t₂ = (∃ C : Set X, IsChain (· ≤ ·) C ∧
      t₁.1.1 ∈ C ∧ t₁.1.2.1 ∈ C ∧ t₁.1.2.2 ∈ C ∧ t₂.1.1 ∈ C ∧ t₂.1.2.1 ∈ C ∧ t₂.1.2.2 ∈ C) := by rfl

@[simp, grind =] theorem areChained_iff_isChain (t₁ t₂ : StrictTriple X) :
    AreChained t₁ t₂ ↔
      IsChain (· ≤ ·) ({t₁.1.1, t₁.1.2.1, t₁.1.2.2, t₂.1.1, t₂.1.2.1, t₂.1.2.2} : Set X) := by
  refine ⟨fun ⟨C, hC, h1, h2, h3, h4, h5, h6⟩ ↦ hC.mono ?_, fun h ↦ ⟨_, h, by simp⟩⟩
  rintro z (rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption

/-- Reflexivity of `StrictTriple.AreChained`. -/
theorem AreChained.refl (t : StrictTriple X) : AreChained t t :=
  ⟨{t.1.1, t.1.2.1, t.1.2.2}, isChain_three_of_lt t.2.1 t.2.2, by simp⟩
/-- Symmetry of `StrictTriple.AreChained`. -/
theorem AreChained.symm {t₁ t₂ : StrictTriple X} (h : AreChained t₁ t₂) : AreChained t₂ t₁ :=
  let ⟨C, hC, h1, h2, h3, h4, h5, h6⟩ := h; ⟨C, hC, h4, h5, h6, h1, h2, h3⟩
/-- Chained strict triples have outer pairs lying in a common chain. -/
theorem AreChained.sameChain_outerPair {t₁ t₂ : StrictTriple X} (h : AreChained t₁ t₂) :
    StrictPair.SameChain t₁.outerPair t₂.outerPair :=
  let ⟨C, hC, h1, _, h3, h4, _, h6⟩ := h; ⟨C, hC, h1, h3, h4, h6⟩

variable (X) in
/-- Equivalence relation $\approx$ on $X^3_<$ generated by `StrictTriple.AreChained`. -/
def chainedSetoid : Setoid (StrictTriple X) := Relation.EqvGen.setoid AreChained
theorem chainedSetoid_def : chainedSetoid X = Relation.EqvGen.setoid AreChained := by rfl
/-- Any two chained strict triples are $\approx$-equivalent. -/
theorem chainedSetoid_of_areChained {t₁ t₂ : StrictTriple X} (h : AreChained t₁ t₂) :
    (chainedSetoid X).r t₁ t₂ := Relation.EqvGen.rel t₁ t₂ h

/-- For $x < y < u < w$, $(x, y, u) \approx (x, u, w) \approx (y, u, w) \approx (x, y, w)$. -/
theorem chainedSetoid_four_chain {x y u w : X} (hxy : x < y) (hyu : y < u) (huw : u < w) :
    (chainedSetoid X).r (mk' hxy hyu) (mk' (hxy.trans hyu) huw) ∧
      (chainedSetoid X).r (mk' (hxy.trans hyu) huw) (mk' hyu huw) ∧
      (chainedSetoid X).r (mk' hyu huw) (mk' hxy (hyu.trans huw)) := by
  have hC := isChain_four_of_lt hxy hyu huw
  exact ⟨chainedSetoid_of_areChained ⟨{x, y, u, w}, hC, by simp⟩,
    chainedSetoid_of_areChained ⟨{x, y, u, w}, hC, by simp⟩,
    chainedSetoid_of_areChained ⟨{x, y, u, w}, hC, by simp⟩⟩

/-- Outer-pair compatibility: $(x, y, z) \approx (u, v, w) \implies (x, z) \sim (u, w)$. -/
theorem chainSetoid_outerPair_of_chainedSetoid {t₁ t₂ : StrictTriple X}
    (h : (chainedSetoid X).r t₁ t₂) :
    (StrictPair.chainSetoid X).r t₁.outerPair t₂.outerPair := by
  induction h with
  | rel _ _ hab => exact StrictPair.chainSetoid_of_sameChain hab.sameChain_outerPair
  | refl a => exact (StrictPair.chainSetoid X).refl a.outerPair
  | symm _ _ _ ih => exact (StrictPair.chainSetoid X).symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact (StrictPair.chainSetoid X).trans ih₁ ih₂

end PartialOrder
end StrictTriple

/-- The quotient $X^3_< / {\approx}$ of strict triples modulo `StrictTriple.chainedSetoid`. -/
abbrev StrictTripleQuot (X : Type*) [PartialOrder X] : Type _ :=
  Quotient (StrictTriple.chainedSetoid X)

end Papers.arxiv_2512_24881
