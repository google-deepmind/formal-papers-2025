module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "Finite groups with
   many normalizers", arXiv:2503.22966, https://arxiv.org/abs/2503.22966. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Subgroup.ChiefSeries
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2503_22966.PrimeOrderGroups
public import TauCeti.RepresentationTheory.FrobeniusGroup.Basic

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FinCases

/-!
# Chief-Series Structure of Solvable Non-Nilpotent Prime-Order Groups

This module formalizes in Lean under standard Lean axioms the chief-series structure clause of
Theorem B(b) for finite solvable non-nilpotent groups in which every nontrivial element has prime
order:

1. **Chief-series refinement through the Frobenius kernel**: for any finite Frobenius group $G$
   with all nontrivial elements of prime order, kernel $P$ a $p$-group of exponent $p$, and
   complement $Q$ of prime order $q \ne p$, $G$ admits a chief series
   $\bot = s_0 \lessdot s_1 \lessdot \dots \lessdot s_k = P \lessdot s_{k+1} = \top$ ($k \ge 1$)
   such that every chief factor $V_i = s_{i+1} / s_i$ below $P$ satisfies:
   - $V_i \le Z(P / s_i)$,
   - conjugation by $Q$ acts irreducibly on $V_i$,
   - $|V_i| = p^{\mathrm{ord}_q(p)}$,
   and consequently $|G| = p^{k \cdot \mathrm{ord}_q(p)} q$.
2. **Full Theorem B(b)**: combines `isSolvable_and_not_isNilpotent_iff_frobenius` with the
   chief-series structure above into a single characterization.
3. **Intended-domain witnesses**: concrete verifications on $\mathrm{Sym}(3)$ ($p = 3$, $q = 2$,
   $\mathrm{ord}_2(3) = 1$, $|P| = 3$) and $A_4$ ($p = 2$, $q = 3$, $\mathrm{ord}_3(2) = 2$,
   $|P| = |V_4| = 4$).

## Main declarations

- `Papers.arxiv_2503_22966.exists_chiefSeries_of_frobenius_primeOrder`
- `Papers.arxiv_2503_22966.orderOf_dvd_of_card_eq_prime_pow_mul`
- `Papers.arxiv_2503_22966.isSolvable_and_not_isNilpotent_iff_frobenius_chiefSeries`
- `Papers.arxiv_2503_22966.hasPrimeOrderElements_perm_fin_three`
- `Papers.arxiv_2503_22966.chiefSeries_witness_perm_fin_three`
- `Papers.arxiv_2503_22966.hasPrimeOrderElements_alternatingGroup_fin_four`
- `Papers.arxiv_2503_22966.chiefSeries_witness_alternatingGroup_fin_four`

## Source correspondence

* `main.tex` (Section 1, Theorem B(b)):
  - Chief-series refinement ("Moreover, if $|G| = p^n q$ ..."):
    `exists_chiefSeries_of_frobenius_primeOrder`,
    `orderOf_dvd_of_card_eq_prime_pow_mul`.
  - Complete Theorem B(b):
    `isSolvable_and_not_isNilpotent_iff_frobenius_chiefSeries`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2503_22966

open PaperLib (NormalSubgroup)

/-! ### 1. Cardinality of Irreducible Finite-Field Modules for a Prime-Order Operator -/

section IrreducibleOperatorCard

open Polynomial

private lemma card_eq_pow_orderOf_of_irreducible_linearMap
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {E : Type*} [AddCommGroup E] [Module (ZMod p) E] [Finite E] [Nontrivial E]
    (T : E →ₗ[ZMod p] E) (hTq : T ^ q = 1) (hT_fpf : ∀ v : E, T v = v → v = 0)
    (hT_irred : ∀ W : Submodule (ZMod p) E, (∀ w ∈ W, T w ∈ W) → W = ⊥ ∨ W = ⊤) :
    Nat.card E = p ^ orderOf (p : ZMod q) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let ev : (ZMod p)[X] →ₗ[ZMod p] E :=
    { toFun := fun g ↦ (Polynomial.aeval T g) v₀
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  have hev_mul : ∀ h g : (ZMod p)[X], ev (h * g) = (Polynomial.aeval T h) (ev g) := fun h g ↦ by
    change (Polynomial.aeval T (h * g)) v₀ = (Polynomial.aeval T h) ((Polynomial.aeval T g) v₀)
    rw [map_mul, mul_apply_eq_comp]
  have hev_X : ∀ g : (ZMod p)[X], ev (X * g) = T (ev g) := fun g ↦ by
    rw [hev_mul, aeval_X]
  have hev_one : ev 1 = v₀ := by
    change (Polynomial.aeval T (1 : (ZMod p)[X])) v₀ = v₀
    rw [map_one, one_apply_eq_self]
  have hev_surj : Function.Surjective ev := by
    rw [← LinearMap.range_eq_top]
    refine (hT_irred (LinearMap.range ev) ?_).resolve_left ?_
    · rintro _ ⟨g, rfl⟩
      exact ⟨X * g, hev_X g⟩
    · intro hbot
      have hmem : v₀ ∈ LinearMap.range ev := ⟨1, hev_one⟩
      rw [hbot, Submodule.mem_bot] at hmem
      exact hv₀ hmem
  let I : Ideal (ZMod p)[X] :=
    { carrier := {g : (ZMod p)[X] | ev g = 0}
      zero_mem' := map_zero ev
      add_mem' := fun {a b} ha hb ↦ by
        change ev (a + b) = 0
        rw [map_add, ha, hb, add_zero]
      smul_mem' := fun c {g} hg ↦ by
        change ev (c * g) = 0
        rw [hev_mul, hg, map_zero] }
  have hI_max : I.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 ↦ hv₀ (hev_one.symm.trans h1), fun J x hIJ hxI hxJ ↦ ?_⟩
    let W : Submodule (ZMod p) E :=
      { carrier := ev '' (J : Set (ZMod p)[X])
        zero_mem' := ⟨0, J.zero_mem, map_zero ev⟩
        add_mem' := by
          rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
          exact ⟨a + b, J.add_mem ha hb, map_add ev a b⟩
        smul_mem' := by
          rintro c _ ⟨a, ha, rfl⟩
          exact ⟨C c * a, J.mul_mem_left (C c) ha, by rw [← smul_eq_C_mul, map_smul]⟩ }
    have hW_top : W = ⊤ := by
      refine (hT_irred W ?_).resolve_left ?_
      · rintro _ ⟨a, ha, rfl⟩
        exact ⟨X * a, J.mul_mem_left X ha, hev_X a⟩
      · intro hbot
        have hmem : ev x ∈ W := ⟨x, hxJ, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact hxI hmem
    obtain ⟨g, hgJ, hgv₀⟩ : v₀ ∈ W := hW_top ▸ Submodule.mem_top
    have hsub : 1 - g ∈ I := by
      change ev (1 - g) = 0
      rw [map_sub, hev_one, hgv₀, sub_self]
    have h1 : (1 : (ZMod p)[X]) = (1 - g) + g := by ring
    rw [h1]
    exact J.add_mem (hIJ hsub) hgJ
  obtain ⟨f, hfI⟩ := IsPrincipalIdealRing.principal I
  have hf_irred : Irreducible f :=
    (Ideal.irreducible_iff_isMaximal_span_singleton_of_not_isField
      (Polynomial.not_isField (ZMod p))).mpr (hfI ▸ hI_max)
  have : Fact (Irreducible f) := ⟨hf_irred⟩
  let L := AdjoinRoot f
  have hfI' : Ideal.span ({f} : Set (ZMod p)[X]) = I := hfI.symm
  have hspan_iff : ∀ g : (ZMod p)[X], g ∈ Ideal.span ({f} : Set (ZMod p)[X]) ↔ ev g = 0 :=
    fun g ↦ by rw [hfI']; rfl
  let φ : L →+ E :=
    QuotientAddGroup.lift (Ideal.span ({f} : Set (ZMod p)[X])).toAddSubgroup ev.toAddMonoidHom
      fun g hg ↦ (hspan_iff g).mp hg
  have hφ_bij : Function.Bijective φ := by
    refine ⟨?_, fun y ↦ by obtain ⟨g, rfl⟩ := hev_surj y; exact ⟨AdjoinRoot.mk f g, rfl⟩⟩
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective y
    exact AdjoinRoot.mk_eq_zero.mpr (Ideal.mem_span_singleton.mp ((hspan_iff g).mpr hy))
  let eLE : L ≃ E := Equiv.ofBijective φ hφ_bij
  have : Finite L := Finite.of_equiv E eLE.symm
  let _ : Fintype L := Fintype.ofFinite L
  have hcard_E_eq_L : Nat.card E = Fintype.card L := by
    rw [← Nat.card_congr eLE, Nat.card_eq_fintype_card]
  have hcard_L : Fintype.card L = p ^ f.natDegree := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := L), ZMod.card p]
    exact congrArg (p ^ ·) finrank_quotient_span_eq_natDegree
  let d : ℕ := f.natDegree
  have hd_pos : 0 < d := by
    by_contra hd0
    have hfC : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hc0 : f.coeff 0 ≠ 0 := fun h0 ↦ hf_irred.ne_zero (by rw [hfC, h0, map_zero])
    exact hf_irred.not_isUnit (by rw [hfC]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
  let ζ : L := AdjoinRoot.root f
  have hXq_mem : (X ^ q - 1 : (ZMod p)[X]) ∈ Ideal.span ({f} : Set (ZMod p)[X]) := by
    rw [hspan_iff]
    change (Polynomial.aeval T (X ^ q - 1 : (ZMod p)[X])) v₀ = 0
    rw [map_sub, map_pow, aeval_X, map_one, hTq, sub_self, LinearMap.zero_apply]
  have hζ_pow_q : ζ ^ q = 1 := by
    have hmk : AdjoinRoot.mk f (X ^ q - 1) = 0 :=
      AdjoinRoot.mk_eq_zero.mpr (Ideal.mem_span_singleton.mp hXq_mem)
    rw [map_sub, map_pow, map_one] at hmk
    exact sub_eq_zero.mp hmk
  have hζ_ne_one : ζ ≠ 1 := by
    intro h1
    have hmk : AdjoinRoot.mk f (X - 1) = 0 := by rw [map_sub, map_one]; exact sub_eq_zero.mpr h1
    have hev0 : ev (X - 1) = 0 :=
      (hspan_iff _).mp (Ideal.mem_span_singleton.mpr (AdjoinRoot.mk_eq_zero.mp hmk))
    change (Polynomial.aeval T (X - 1 : (ZMod p)[X])) v₀ = 0 at hev0
    rw [map_sub, aeval_X, map_one, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at hev0
    exact hv₀ (hT_fpf v₀ hev0)
  have hζ_ne_zero : ζ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hq.ne_zero] at hζ_pow_q
    exact zero_ne_one hζ_pow_q
  let ζU : Lˣ := Units.mk0 ζ hζ_ne_zero
  have hζU_ord : orderOf ζU = q := by
    have hdvd : orderOf ζU ∣ q := orderOf_dvd_of_pow_eq_one (Units.ext hζ_pow_q)
    have hne1 : ζU ≠ 1 := fun h1 ↦ hζ_ne_one (congrArg Units.val h1)
    exact ((Nat.dvd_prime hq).mp hdvd).resolve_left (orderOf_eq_one_iff.not.mpr hne1)
  let b : ℕ := orderOf (p : ZMod q)
  have hp_ne_zero_q : (p : ZMod q) ≠ 0 := fun h0 ↦
    hpq (((Nat.dvd_prime hp).mp ((ZMod.natCast_eq_zero_iff p q).mp h0)).resolve_left hq.ne_one).symm
  have hb_dvd_d : b ∣ d := by
    have hq_dvd_units : q ∣ Fintype.card Lˣ := by
      rw [← hζU_ord, ← Nat.card_eq_fintype_card]
      exact orderOf_dvd_natCard ζU
    rw [Fintype.card_units, hcard_L] at hq_dvd_units
    have hmod : p ^ d ≡ 1 [MOD q] :=
      ((Nat.modEq_iff_dvd' (Nat.one_le_pow d p hp.pos)).mpr hq_dvd_units).symm
    have hpow1 : (p : ZMod q) ^ d = 1 := by
      simpa [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff (p ^ d) 1 q).mpr hmod
    exact orderOf_dvd_of_pow_eq_one hpow1
  have hb_pos : 0 < b := by
    let pU : (ZMod q)ˣ := Units.mk0 (p : ZMod q) hp_ne_zero_q
    have hfin : IsOfFinOrder (p : ZMod q) :=
      isOfFinOrder_iff_pow_eq_one.mpr
        ⟨orderOf pU, orderOf_pos pU, congrArg Units.val (pow_orderOf_eq_one pU)⟩
    exact hfin.orderOf_pos
  have hζ_frob : ζ ^ (p ^ b) = ζ := by
    have hcast : ((p ^ b : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      rw [Nat.cast_pow, Nat.cast_one]
      exact pow_orderOf_eq_one (p : ZMod q)
    have hmod : p ^ b ≡ 1 [MOD q] := (ZMod.natCast_eq_natCast_iff (p ^ b) 1 q).mp hcast
    have h1_le : 1 ≤ p ^ b := Nat.one_le_pow b p hp.pos
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' h1_le).mp hmod.symm
    have hpb_eq : p ^ b = q * k + 1 := by omega
    rw [hpb_eq, pow_succ, pow_mul, hζ_pow_q, one_pow, one_mul]
  have : CharP L p := charP_of_injective_algebraMap (AdjoinRoot.of f).injective p
  have : ExpChar L p := ExpChar.prime hp
  have hFrob_eq_id : iterateFrobenius L p b = RingHom.id L := by
    apply AdjoinRoot.ringHom_ext
    · ext c
      rw [RingHom.comp_apply, RingHom.comp_apply, iterateFrobenius_def, RingHom.id_apply,
        ← map_pow, ZMod.pow_card_pow]
    · rw [iterateFrobenius_def, RingHom.id_apply]
      exact hζ_frob
  have hall_root : ∀ x : L, x ^ (p ^ b) = x := fun x ↦ by
    have hx := congrArg (fun ψ : L →+* L ↦ ψ x) hFrob_eq_id
    simpa [iterateFrobenius_def] using hx
  let P_poly : L[X] := X ^ (p ^ b) - X
  have hpb_gt_one : 1 < p ^ b := Nat.one_lt_pow hb_pos.ne' hp.one_lt
  have hP_deg : P_poly.natDegree = p ^ b := by
    have hlt : (X : L[X]).natDegree < (X ^ (p ^ b) : L[X]).natDegree := by
      rw [natDegree_X, natDegree_X_pow]
      exact hpb_gt_one
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hP_ne : P_poly ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hP_deg; omega
  have hcard_le : Fintype.card L ≤ p ^ b := by
    have hsub : (Finset.univ : Finset L) ⊆ P_poly.roots.toFinset := fun x _ ↦ by
      rw [Multiset.mem_toFinset, mem_roots hP_ne, IsRoot.def]
      simp only [P_poly, eval_sub, eval_pow, eval_X, hall_root x, sub_self]
    calc
      Fintype.card L = (Finset.univ : Finset L).card := rfl
      _ ≤ P_poly.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card P_poly.roots := Multiset.toFinset_card_le _
      _ ≤ P_poly.natDegree := Polynomial.card_roots' P_poly
      _ = p ^ b := hP_deg
  have hd_le_b : d ≤ b := (Nat.pow_le_pow_iff_right hp.one_lt).mp (hcard_L ▸ hcard_le)
  have hd_eq_b : d = b := le_antisymm hd_le_b (Nat.le_of_dvd hd_pos hb_dvd_d)
  exact hcard_E_eq_L.trans (hcard_L.trans (congrArg (p ^ ·) hd_eq_b))

end IrreducibleOperatorCard

/-! ### 2. Chief-Series Construction and Factor Structure Helpers -/

section ChiefSeriesHelpers

private lemma compositionSeries_strictMono {G : Type*} [Group G]
    (s : CompositionSeries (NormalSubgroup G)) : StrictMono s := by
  intro a b hab
  have h : ∀ k : ℕ, ∀ hk : a.1 + k < s.length + 1, k ≠ 0 → s a < s ⟨a.1 + k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _ h0; exact absurd rfl h0
    | succ k ih =>
      intro hk _
      have hstep : s ⟨a.1 + k, by omega⟩ < s ⟨a.1 + (k + 1), hk⟩ :=
        (s.step ⟨a.1 + k, by omega⟩).lt
      rcases eq_or_ne k 0 with rfl | hk0
      · exact hstep
      · exact (ih (by omega) hk0).trans hstep
  have hk : b = ⟨a.1 + (b.1 - a.1), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hk]
  exact h (b.1 - a.1) (by omega) (by omega)

private noncomputable def quotientSubgroupOfEquivMapQuotient {G : Type*} [Group G]
    (M N : Subgroup G) [M.Normal] :
    (↥N ⧸ M.subgroupOf N) ≃* ↥(N.map (QuotientGroup.mk' M)) := by
  let φ : ↥N →* G ⧸ M := (QuotientGroup.mk' M).comp N.subtype
  have hker : φ.ker = M.subgroupOf N := by
    ext x
    simp only [φ, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have hran : φ.range = N.map (QuotientGroup.mk' M) := by
    ext q
    simp only [φ, MonoidHom.mem_range, MonoidHom.comp_apply, Subgroup.coe_subtype,
      Subgroup.mem_map, Subtype.exists, exists_prop]
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    ((QuotientGroup.quotientKerEquivRange φ).trans (MulEquiv.subgroupCongr hran))

private lemma exists_chiefSeries_through_coatom {G : Type*} [Group G] [Finite G]
    (P : NormalSubgroup G) (hP_bot : P ≠ ⊥) (hP_top : P ≠ ⊤) (hP_coatom : IsCoatom P) :
    ∃ s : CompositionSeries (NormalSubgroup G),
      NormalSubgroup.IsChiefSeries s ∧ 2 ≤ s.length ∧
        s ⟨s.length - 1, by omega⟩ = P := by
  let s₀ : LTSeries (NormalSubgroup G) :=
    { length := 2
      toFun := ![⊥, P, ⊤]
      step := fun i ↦ by
        fin_cases i
        · exact bot_lt_iff_ne_bot.mpr hP_bot
        · exact lt_top_iff_ne_top.mpr hP_top }
  obtain ⟨t, emb, hcomp, hhead, hlast⟩ :=
    s₀.exists_relSeries_covBy_and_head_eq_bot_and_last_eq_bot
  have ht_strict : StrictMono t := compositionSeries_strictMono t
  let j : Fin (t.length + 1) := emb 1
  have htj : t j = P := by
    have := congrFun hcomp 1
    simpa [s₀, j] using this
  have hj_pos : 0 < j.1 := by
    by_contra hj0
    have hj_eq0 : j = 0 := Fin.ext (by change j.1 = 0; omega)
    rw [hj_eq0, RelSeries.apply_zero, hhead] at htj
    exact hP_bot htj.symm
  have hj_lt : j.1 < t.length := by
    by_contra hge
    have hj_last : j = Fin.last t.length := Fin.ext (by simp; omega)
    rw [hj_last, RelSeries.apply_last, hlast] at htj
    exact hP_top htj.symm
  have hj_eq : j.1 = t.length - 1 := by
    by_contra hne
    have hlt1 : j.1 + 1 < t.length := by omega
    let j1 : Fin (t.length + 1) := ⟨j.1 + 1, by omega⟩
    have h1 : P < t j1 := htj ▸ ht_strict (show j < j1 from Nat.lt_succ_self j.1)
    have h2 : t j1 < ⊤ := hlast ▸ ht_strict (show j1 < Fin.last t.length from hlt1)
    exact (covBy_top_iff.mpr hP_coatom).2 h1 h2
  have hlen : 2 ≤ t.length := by omega
  refine ⟨t, (NormalSubgroup.isChiefSeries_iff).mpr ⟨hhead, hlast⟩, hlen, ?_⟩
  have hfin : (⟨t.length - 1, by omega⟩ : Fin (t.length + 1)) = j := Fin.ext hj_eq.symm
  rw [hfin, htj]

private lemma card_eq_pow_of_chiefSeries_factor_card {G : Type*} [Group G]
    (s : CompositionSeries (NormalSubgroup G)) (hhead : s.head = ⊥) {k c : ℕ}
    (hk : k ≤ s.length)
    (hfac : ∀ i : Fin k,
      Nat.card ((s ⟨i.1 + 1, by omega⟩).toSubgroup.map
        (QuotientGroup.mk' (s ⟨i.1, by omega⟩).toSubgroup)) = c) :
    Nat.card (s ⟨k, by omega⟩).toSubgroup = c ^ k := by
  induction k with
  | zero =>
    have h0 : s ⟨0, by omega⟩ = ⊥ := by change s 0 = ⊥; rw [RelSeries.apply_zero, hhead]
    rw [h0, NormalSubgroup.toSubgroup_bot, Subgroup.card_bot, pow_zero]
  | succ k ih =>
    have ih' := ih (Nat.le_of_succ_le hk) fun i ↦ hfac ⟨i.1, Nat.lt_succ_of_lt i.2⟩
    let M : NormalSubgroup G := s ⟨k, by omega⟩
    let N : NormalSubgroup G := s ⟨k + 1, by omega⟩
    have hMN : M.toSubgroup ≤ N.toSubgroup := (s.step ⟨k, by omega⟩).le
    have hlag := Subgroup.card_mul_index (M.toSubgroup.subgroupOf N.toSubgroup)
    have hsub : Nat.card (M.toSubgroup.subgroupOf N.toSubgroup) = Nat.card M.toSubgroup :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hMN).toEquiv
    have hquot : (M.toSubgroup.subgroupOf N.toSubgroup).index = c := by
      rw [Subgroup.index_eq_card,
        Nat.card_congr (quotientSubgroupOfEquivMapQuotient M.toSubgroup N.toSubgroup).toEquiv]
      exact hfac ⟨k, Nat.lt_succ_self k⟩
    rw [← hlag, hsub, hquot, ih', pow_succ]

private structure SubgroupAdd {G : Type*} [Group G] (V : Subgroup G) where
  val : ↥V

private def subgroupAddZsmul {G : Type*} [Group G] {V : Subgroup G} :
    ℤ → SubgroupAdd V → SubgroupAdd V
  | Int.ofNat n, x => ⟨x.val ^ n⟩
  | Int.negSucc n, x => ⟨(x.val ^ (n + 1))⁻¹⟩

private instance instAddCommGroupSubgroupAdd {G : Type*} [Group G] (V : Subgroup G)
    [IsMulCommutative V] : AddCommGroup (SubgroupAdd V) where
  add x y := ⟨x.val * y.val⟩
  zero := ⟨1⟩
  neg x := ⟨x.val⁻¹⟩
  add_assoc x y z := congrArg SubgroupAdd.mk (mul_assoc x.val y.val z.val)
  zero_add x := congrArg SubgroupAdd.mk (one_mul x.val)
  add_zero x := congrArg SubgroupAdd.mk (mul_one x.val)
  neg_add_cancel x := congrArg SubgroupAdd.mk (inv_mul_cancel x.val)
  add_comm x y := congrArg SubgroupAdd.mk (IsMulCommutative.is_comm.comm x.val y.val)
  nsmul n x := ⟨x.val ^ n⟩
  zsmul := subgroupAddZsmul
  nsmul_zero x := congrArg SubgroupAdd.mk (pow_zero x.val)
  nsmul_succ n x := congrArg SubgroupAdd.mk (pow_succ x.val n)
  zsmul_zero' x := congrArg SubgroupAdd.mk (pow_zero x.val)
  zsmul_succ' n x := congrArg SubgroupAdd.mk (pow_succ x.val n)
  zsmul_neg' _ _ := rfl

@[instance_reducible]
private def subgroupAddModule {G : Type*} [Group G] (V : Subgroup G) [IsMulCommutative V]
    (p : ℕ) [Fact p.Prime] (hVp : ∀ v : V, v ^ p = 1) : Module (ZMod p) (SubgroupAdd V) where
  smul c v := ⟨v.val ^ c.val⟩
  one_smul v := by
    have : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
    change (⟨v.val ^ (1 : ZMod p).val⟩ : SubgroupAdd V) = v
    rw [ZMod.val_one, pow_one]
  mul_smul c₁ c₂ v := by
    change (⟨v.val ^ (c₁ * c₂).val⟩ : SubgroupAdd V) = ⟨(v.val ^ c₂.val) ^ c₁.val⟩
    rw [ZMod.val_mul, ← pow_mul, Nat.mul_comm c₁.val c₂.val]
    have hpow : ∀ m : ℕ, v.val ^ (m % p) = v.val ^ m := fun m ↦ by
      conv_rhs => rw [← Nat.mod_add_div m p, pow_add, pow_mul, hVp v.val, one_pow, mul_one]
    exact congrArg SubgroupAdd.mk (hpow (c₂.val * c₁.val))
  smul_zero c := congrArg SubgroupAdd.mk (one_pow c.val)
  smul_add c u v :=
    congrArg SubgroupAdd.mk (Commute.mul_pow (IsMulCommutative.is_comm.comm u.val v.val) c.val)
  add_smul c₁ c₂ v := by
    change (⟨v.val ^ (c₁ + c₂).val⟩ : SubgroupAdd V) = ⟨v.val ^ c₁.val * v.val ^ c₂.val⟩
    rw [ZMod.val_add, ← pow_add]
    have hpow : ∀ m : ℕ, v.val ^ (m % p) = v.val ^ m := fun m ↦ by
      conv_rhs => rw [← Nat.mod_add_div m p, pow_add, pow_mul, hVp v.val, one_pow, mul_one]
    exact congrArg SubgroupAdd.mk (hpow (c₁.val + c₂.val))
  zero_smul v := by
    change (⟨v.val ^ (0 : ZMod p).val⟩ : SubgroupAdd V) = ⟨1⟩
    rw [ZMod.val_zero, pow_zero]

private lemma chiefStep_frobenius_properties {G : Type*} [Group G] [Finite G]
    (hG : HasPrimeOrderElements G) {p q : ℕ} {P Q : Subgroup G}
    (hQ : TauCeti.IsFrobeniusComplement Q) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hPp : IsPGroup p P) (hPexp : Monoid.exponent P = p) (hQcard : Nat.card Q = q)
    (hPeq : P = TauCeti.frobeniusKernelSubgroup hQ.isTISubgroup)
    {M N : NormalSubgroup G} (hstep : NormalSubgroup.IsChiefStep M N)
    (hNP : N.toSubgroup ≤ P) :
    let π := QuotientGroup.mk' M.toSubgroup
    let V := N.toSubgroup.map π
    let Pbar := P.map π
    V ≤ (Subgroup.center Pbar).map Pbar.subtype ∧
      (V ≠ ⊥ ∧ ∀ W : Subgroup (G ⧸ M.toSubgroup),
        W ≤ V → (∀ y ∈ Q, ∀ w ∈ W, π y * w * (π y)⁻¹ ∈ W) → W = ⊥ ∨ W = V) ∧
      Nat.card V = p ^ orderOf (p : ZMod q) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hP_norm : P.Normal := hPeq ▸ TauCeti.frobeniusKernelSubgroup_normal hQ.isTISubgroup
  have hPQ_comp : P.IsComplement' Q := hPeq ▸ TauCeti.frobeniusKernel_isComplement' hQ.isTISubgroup
  let π : G →* G ⧸ M.toSubgroup := QuotientGroup.mk' M.toSubgroup
  let V : Subgroup (G ⧸ M.toSubgroup) := N.toSubgroup.map π
  let Pbar : Subgroup (G ⧸ M.toSubgroup) := P.map π
  have hMN : M ≤ N := hstep.le
  have hMP : M.toSubgroup ≤ P := (NormalSubgroup.toSubgroup_le.mpr hMN).trans hNP
  have hV_min : PaperLib.Subgroup.IsMinimalNormal V :=
    (NormalSubgroup.isChiefStep_iff_isMinimalNormal_map hMN).mp hstep
  have hV_norm : V.Normal := hV_min.normal
  have hV_ne : V ≠ ⊥ := hV_min.ne_bot
  have hV_le_Pbar : V ≤ Pbar := Subgroup.map_mono hNP
  have hPbar_norm : Pbar.Normal := hP_norm.map π (QuotientGroup.mk'_surjective M.toSubgroup)
  have hPbar_p : IsPGroup p Pbar := hPp.map π
  have hPbar_nil : Group.IsNilpotent Pbar := hPbar_p.isNilpotent
  -- Step 1: Centrality `V ≤ Z(Pbar)`
  let Z : Subgroup (G ⧸ M.toSubgroup) := (Subgroup.center Pbar).map Pbar.subtype
  have hZ_norm : Z.Normal := ConjAct.normal_of_characteristic_of_normal
  have hV_le_Z : V ≤ Z := by
    let V' : Subgroup Pbar := V.subgroupOf Pbar
    have hV'_norm : V'.Normal := hV_norm.subgroupOf Pbar
    have hV'_ne : V' ≠ ⊥ := by
      obtain ⟨v, hv_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hV_ne
      intro hbot
      have hmem : (⟨v.1, hV_le_Pbar v.2⟩ : Pbar) ∈ V' := v.2
      rw [hbot, Subgroup.mem_bot] at hmem
      exact hv_ne (Subtype.ext (congrArg (fun a : Pbar ↦ a.1) hmem))
    obtain ⟨z, hz_ne⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
      (Group.IsNilpotent.inf_center_ne_bot_of_normal hV'_ne)
    have hVZ_ne : V ⊓ Z ≠ ⊥ := fun hbot ↦ by
      have hmem : (z.1 : G ⧸ M.toSubgroup) ∈ V ⊓ Z := ⟨z.2.1, ⟨z.1, z.2.2, rfl⟩⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      exact hz_ne (Subtype.ext (Subtype.ext hmem))
    rcases hV_min.eq_bot_or_eq_self (Subgroup.normal_inf_normal V Z) inf_le_left with hbot | heq
    · exact absurd hbot hVZ_ne
    · exact heq ▸ inf_le_right
  -- Step 2: Irreducibility of conjugation by `Q` on `V`
  have hV_comm_Pbar : ∀ v ∈ V, ∀ x ∈ Pbar, x * v * x⁻¹ = v := fun v hv x hx ↦ by
    obtain ⟨z, hz, hzv⟩ := Subgroup.mem_map.mp (hV_le_Z hv)
    have hcomm_val : x * v = v * x := by
      have hval := congrArg (fun a : Pbar ↦ a.1) (Subgroup.mem_center_iff.mp hz ⟨x, hx⟩)
      have hzv' : z.1 = v := hzv
      rw [Subgroup.coe_mul, Subgroup.coe_mul, hzv'] at hval
      exact hval
    rw [hcomm_val, mul_inv_cancel_right]
  have hV_irred : ∀ W : Subgroup (G ⧸ M.toSubgroup),
      W ≤ V → (∀ y ∈ Q, ∀ w ∈ W, π y * w * (π y)⁻¹ ∈ W) → W = ⊥ ∨ W = V := by
    intro W hWV hWQ
    have hW_norm : W.Normal := ⟨fun w hw g' ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M.toSubgroup g'
      obtain ⟨a, ha, b, hb, rfl⟩ :=
        Set.mem_mul.mp (Set.eq_univ_iff_forall.mp (Subgroup.isComplement'_def.mp hPQ_comp).mul_eq g)
      have hw' : π b * w * (π b)⁻¹ ∈ W := hWQ b hb w hw
      have hstep_conj : π (a * b) * w * (π (a * b))⁻¹ =
          π a * (π b * w * (π b)⁻¹) * (π a)⁻¹ := by
        rw [map_mul, mul_inv_rev]; group
      rw [hstep_conj, hV_comm_Pbar _ (hWV hw') (π a) ⟨a, ha, rfl⟩]
      exact hw'⟩
    exact hV_min.eq_bot_or_eq_self hW_norm hWV
  -- Step 3: Cardinality `Nat.card V = p ^ orderOf (p : ZMod q)`
  have hV_comm : ∀ u v : V, u * v = v * u := fun u v ↦
    Subtype.ext (mul_inv_eq_iff_eq_mul.mp (hV_comm_Pbar v.1 v.2 u.1 (hV_le_Pbar u.2)))
  have hV_pow_p : ∀ v : V, v ^ p = 1 := fun v ↦ by
    obtain ⟨x, hxP, hxv⟩ := Subgroup.mem_map.mp (hV_le_Pbar v.2)
    apply Subtype.ext
    rw [Subgroup.coe_pow, Subgroup.coe_one, ← hxv, ← map_pow]
    have hxp : x ^ p = 1 := by
      simpa [hPexp] using congrArg Subtype.val (Monoid.pow_exponent_eq_one (⟨x, hxP⟩ : P))
    rw [hxp, map_one]
  have : IsMulCommutative ↥V := ⟨⟨hV_comm⟩⟩
  let E := SubgroupAdd V
  let eEV : E ≃ ↥V := ⟨SubgroupAdd.val, SubgroupAdd.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let _ : Module (ZMod p) E := subgroupAddModule V p hV_pow_p
  have : Finite E := Finite.of_equiv ↥V eEV.symm
  have : Nontrivial ↥V := (Subgroup.nontrivial_iff_ne_bot V).mpr hV_ne
  have : Nontrivial E := Equiv.nontrivial eEV
  obtain ⟨y₀, hy₀_gen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (isCyclic_of_prime_card hQcard)
  have hy₀_ne : y₀ ≠ 1 := by
    rintro rfl
    rw [Subgroup.zpowers_one_eq_bot] at hy₀_gen
    have : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp (hQcard ▸ hq.one_lt)
    exact bot_ne_top hy₀_gen
  have hy₀_ord : orderOf y₀ = q :=
    ((Nat.dvd_prime hq).mp (hQcard ▸ orderOf_dvd_natCard y₀)).resolve_left
      (orderOf_eq_one_iff.not.mpr hy₀_ne)
  have hy₀_pow : y₀.1 ^ q = 1 := by
    rw [← Subgroup.coe_pow, ← hy₀_ord, pow_orderOf_eq_one, Subgroup.coe_one]
  have hπy₀_ne : π y₀.1 ≠ 1 := fun h1 ↦
    hy₀_ne (Subtype.ext (Subgroup.disjoint_def.mp hPQ_comp.disjoint
      (hMP ((QuotientGroup.eq_one_iff y₀.1).mp h1)) y₀.2))
  have hπy₀_pow : (π y₀.1) ^ q = 1 := by rw [← map_pow, hy₀_pow, map_one]
  have hπy₀_ord : orderOf (π y₀.1) = q :=
    ((Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hπy₀_pow)).resolve_left
      (orderOf_eq_one_iff.not.mpr hπy₀_ne)
  let conjAut : MulAut ↥V := MulAut.conjNormal (π y₀.1)
  let T : E →ₗ[ZMod p] E :=
    { toFun := fun x ↦ ⟨conjAut x.val⟩
      map_add' := fun a b ↦ congrArg SubgroupAdd.mk (conjAut.map_mul a.val b.val)
      map_smul' := fun c x ↦ congrArg SubgroupAdd.mk (map_pow conjAut x.val c.val) }
  have hT_pow : ∀ (k : ℕ) (x : E),
      ((T ^ k) x).val.1 = (π y₀.1) ^ k * x.val.1 * ((π y₀.1) ^ k)⁻¹ := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', mul_apply_eq_comp]
      change π y₀.1 * ((T ^ k) x).val.1 * (π y₀.1)⁻¹ = _
      rw [ih x, pow_succ', mul_inv_rev]; group
  have hTq : T ^ q = 1 := by
    ext x
    apply congrArg SubgroupAdd.mk
    apply Subtype.ext
    change ((T ^ q) x).val.1 = x.val.1
    rw [hT_pow q x, hπy₀_pow, inv_one, one_mul, mul_one]
  have hT_fpf : ∀ x : E, T x = x → x = 0 := by
    intro x hfix
    by_contra hx0
    have hv_ne : x.val.1 ≠ 1 := fun h1 ↦ hx0 (congrArg SubgroupAdd.mk (Subtype.ext h1))
    have hv_pow : x.val.1 ^ p = 1 := by simpa using congrArg Subtype.val (hV_pow_p x.val)
    have hv_ord : orderOf x.val.1 = p :=
      ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hv_pow)).resolve_left
        (orderOf_eq_one_iff.not.mpr hv_ne)
    have hcomm : Commute (π y₀.1) x.val.1 :=
      mul_inv_eq_iff_eq_mul.mp (congrArg (fun a : E ↦ a.val.1) hfix)
    have hord_eq := (hG.quotient M.toSubgroup).orderOf_eq_of_commute hπy₀_ne hv_ne hcomm
    rw [hπy₀_ord, hv_ord] at hord_eq
    exact hpq hord_eq.symm
  have hT_irred : ∀ W : Submodule (ZMod p) E, (∀ w ∈ W, T w ∈ W) → W = ⊥ ∨ W = ⊤ := by
    intro W hWT
    have hWT_pow : ∀ (k : ℕ) (w : E), w ∈ W → (T ^ k) w ∈ W := by
      intro k
      induction k with
      | zero => intro w hw; simpa using hw
      | succ k ih => intro w hw; rw [pow_succ', mul_apply_eq_comp]; exact hWT _ (ih w hw)
    let WG : Subgroup (G ⧸ M.toSubgroup) :=
      { carrier := {x : G ⧸ M.toSubgroup | ∃ h : x ∈ V, (⟨⟨x, h⟩⟩ : E) ∈ W}
        one_mem' := ⟨V.one_mem, W.zero_mem⟩
        mul_mem' := by
          rintro a b ⟨ha, haW⟩ ⟨hb, hbW⟩; exact ⟨V.mul_mem ha hb, W.add_mem haW hbW⟩
        inv_mem' := by rintro a ⟨ha, haW⟩; exact ⟨V.inv_mem ha, W.neg_mem haW⟩ }
    have hWG_Q : ∀ y ∈ Q, ∀ w ∈ WG, π y * w * (π y)⁻¹ ∈ WG := by
      rintro y hy w ⟨hwV, hwW⟩
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hy₀_gen ▸ Subgroup.mem_top (⟨y, hy⟩ : Q))
      let k : ℕ := (m % (q : ℤ)).toNat
      have hk_eq : y = y₀.1 ^ k := by
        have hm_val : y₀.1 ^ m = y := congrArg Subtype.val hm
        have hmod : y₀.1 ^ m = y₀.1 ^ (m % (q : ℤ)) := by
          have hzpow := zpow_mod_orderOf y₀.1 m
          rw [Subgroup.orderOf_coe y₀, hy₀_ord] at hzpow
          exact hzpow.symm
        have hcoe : (k : ℤ) = m % (q : ℤ) :=
          Int.toNat_of_nonneg (Int.emod_nonneg m (Int.natCast_pos.mpr hq.pos).ne')
        rw [← hm_val, hmod, ← hcoe, zpow_natCast]
      have hmemV : π y * w * (π y)⁻¹ ∈ V := hV_norm.conj_mem w hwV (π y)
      refine ⟨hmemV, ?_⟩
      have heq_add : (⟨⟨π y * w * (π y)⁻¹, hmemV⟩⟩ : E) = (T ^ k) ⟨⟨w, hwV⟩⟩ := by
        cases h : (T ^ k) ⟨⟨w, hwV⟩⟩ with
        | mk v =>
          apply congrArg SubgroupAdd.mk
          apply Subtype.ext
          have hv : v.1 = (π y₀.1) ^ k * w * ((π y₀.1) ^ k)⁻¹ := by
            simpa [h] using hT_pow k ⟨⟨w, hwV⟩⟩
          change π y * w * (π y)⁻¹ = v.1
          rw [hv, hk_eq, map_pow]
      rw [heq_add]
      exact hWT_pow k _ hwW
    rcases hV_irred WG (fun _ ⟨h, _⟩ ↦ h) hWG_Q with hbot | htop
    · left
      rw [eq_bot_iff]
      intro x hx
      have hmem : x.val.1 ∈ WG := ⟨x.val.2, hx⟩
      rw [hbot, Subgroup.mem_bot] at hmem
      exact (Submodule.mem_bot (ZMod p)).mpr (congrArg SubgroupAdd.mk (Subtype.ext hmem))
    · right
      rw [eq_top_iff]
      intro x _
      exact (show x.val.1 ∈ WG from htop.symm ▸ x.val.2).2
  have hcard_V : Nat.card V = p ^ orderOf (p : ZMod q) := by
    rw [← Nat.card_congr eEV]
    exact card_eq_pow_orderOf_of_irreducible_linearMap hp hq hpq T hTq hT_fpf hT_irred
  exact ⟨hV_le_Z, ⟨hV_ne, hV_irred⟩, hcard_V⟩

end ChiefSeriesHelpers

/-! ### 3. Chief-Series Structure and Full Theorem B(b) -/

section MainTheorems

/-- For a finite Frobenius group $G$ whose nontrivial elements all have prime order, with kernel
$P$ a $p$-group of exponent $p$ and complement $Q$ of prime order $q \ne p$, $G$ admits a chief
series $\bot = s_0 \lessdot s_1 \lessdot \dots \lessdot s_k = P \lessdot s_{k+1} = \top$
($k \ge 1$) such that every chief factor $V_i = s_{i+1} / s_i$ below $P$ satisfies
$V_i \le Z(P / s_i)$, $Q$ acts irreducibly by conjugation on $V_i$, and
$|V_i| = p^{\mathrm{ord}_q(p)}$; moreover $|G| = p^{k \cdot \mathrm{ord}_q(p)} q$. -/
theorem exists_chiefSeries_of_frobenius_primeOrder {G : Type*} [Group G] [Finite G]
    (hG : HasPrimeOrderElements G) {p q : ℕ} {P Q : Subgroup G}
    (hQ : TauCeti.IsFrobeniusComplement Q) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hPp : IsPGroup p P) (hPexp : Monoid.exponent P = p) (hQcard : Nat.card Q = q)
    (hPeq : P = TauCeti.frobeniusKernelSubgroup hQ.isTISubgroup) :
    ∃ s : CompositionSeries (NormalSubgroup G),
      NormalSubgroup.IsChiefSeries s ∧ 2 ≤ s.length ∧
        (s ⟨s.length - 1, by omega⟩).toSubgroup = P ∧
        Nat.card G = p ^ ((s.length - 1) * orderOf (p : ZMod q)) * q ∧
        ∀ i : Fin (s.length - 1),
          let M := (s ⟨i.1, by omega⟩).toSubgroup
          let π := QuotientGroup.mk' M
          let V := (s ⟨i.1 + 1, by omega⟩).toSubgroup.map π
          let Pbar := P.map π
          V ≤ (Subgroup.center Pbar).map Pbar.subtype ∧
            (V ≠ ⊥ ∧ ∀ W : Subgroup (G ⧸ M),
              W ≤ V → (∀ y ∈ Q, ∀ w ∈ W, π y * w * (π y)⁻¹ ∈ W) → W = ⊥ ∨ W = V) ∧
            Nat.card V = p ^ orderOf (p : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have hP_norm : P.Normal := hPeq ▸ TauCeti.frobeniusKernelSubgroup_normal hQ.isTISubgroup
  have hPQ_comp : P.IsComplement' Q := hPeq ▸ TauCeti.frobeniusKernel_isComplement' hQ.isTISubgroup
  have hP_ne_bot : P ≠ ⊥ := hPeq ▸ TauCeti.frobeniusKernelSubgroup_ne_bot hQ.isTISubgroup hQ.ne_top
  have hP_ne_top : P ≠ ⊤ := hPeq ▸ TauCeti.frobeniusKernelSubgroup_ne_top hQ.isTISubgroup hQ.ne_bot
  let P_ns : NormalSubgroup G := NormalSubgroup.ofSubgroup P
  have hP_ns_bot : P_ns ≠ ⊥ := fun h ↦ hP_ne_bot (congrArg NormalSubgroup.toSubgroup h)
  have hP_ns_top : P_ns ≠ ⊤ := fun h ↦ hP_ne_top (congrArg NormalSubgroup.toSubgroup h)
  have hquot_card : Nat.card (G ⧸ P_ns.toSubgroup) = q := by
    rw [NormalSubgroup.toSubgroup_ofSubgroup, ← Subgroup.index_eq_card,
      hPQ_comp.symm.index_eq_card, hQcard]
  have hP_coatom : IsCoatom P_ns :=
    (NormalSubgroup.isCoatom_iff_isSimpleGroup_quotient P_ns).mpr
      (isSimpleGroup_of_prime_card hquot_card)
  obtain ⟨s, hs_chief, hs_len, hs_P⟩ :=
    exists_chiefSeries_through_coatom P_ns hP_ns_bot hP_ns_top hP_coatom
  have hs_P_sub : (s ⟨s.length - 1, by omega⟩).toSubgroup = P := by
    rw [hs_P, NormalSubgroup.toSubgroup_ofSubgroup]
  have hs_mono : Monotone s := (compositionSeries_strictMono s).monotone
  have hfactors : ∀ i : Fin (s.length - 1),
      let M := (s ⟨i.1, by omega⟩).toSubgroup
      let π := QuotientGroup.mk' M
      let V := (s ⟨i.1 + 1, by omega⟩).toSubgroup.map π
      let Pbar := P.map π
      V ≤ (Subgroup.center Pbar).map Pbar.subtype ∧
        (V ≠ ⊥ ∧ ∀ W : Subgroup (G ⧸ M),
          W ≤ V → (∀ y ∈ Q, ∀ w ∈ W, π y * w * (π y)⁻¹ ∈ W) → W = ⊥ ∨ W = V) ∧
        Nat.card V = p ^ orderOf (p : ZMod q) := by
    intro i
    have hstep : NormalSubgroup.IsChiefStep (s ⟨i.1, by omega⟩) (s ⟨i.1 + 1, by omega⟩) :=
      (NormalSubgroup.isChiefStep_iff).mpr (s.step ⟨i.1, by omega⟩)
    have hle : (s ⟨i.1 + 1, by omega⟩).toSubgroup ≤ P :=
      (NormalSubgroup.toSubgroup_le.mpr
        (hs_mono (Fin.mk_le_mk.mpr (by omega)))).trans hs_P_sub.le
    exact chiefStep_frobenius_properties hG hQ hp hq hpq hPp hPexp hQcard hPeq hstep hle
  have hcard_P : Nat.card P = p ^ ((s.length - 1) * orderOf (p : ZMod q)) := by
    have h := card_eq_pow_of_chiefSeries_factor_card s
      ((NormalSubgroup.isChiefSeries_iff).mp hs_chief).1
      (k := s.length - 1) (c := p ^ orderOf (p : ZMod q)) (by omega)
      (fun i ↦ (hfactors i).2.2)
    rw [hs_P_sub, ← pow_mul, mul_comm] at h
    exact h
  have hcard_G : Nat.card G = p ^ ((s.length - 1) * orderOf (p : ZMod q)) * q := by
    rw [← Subgroup.card_mul_index P, hPQ_comp.symm.index_eq_card, hcard_P, hQcard]
  exact ⟨s, hs_chief, hs_len, hs_P_sub, hcard_G, hfactors⟩

/-- Order-divisibility corollary of `exists_chiefSeries_of_frobenius_primeOrder`: when
$|G| = p^n q$, the multiplicative order $\mathrm{ord}_q(p)$ divides $n$. -/
theorem orderOf_dvd_of_card_eq_prime_pow_mul {G : Type*} [Group G] [Finite G]
    (hG : HasPrimeOrderElements G) {p q n : ℕ} {P Q : Subgroup G}
    (hQ : TauCeti.IsFrobeniusComplement Q) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hPp : IsPGroup p P) (hPexp : Monoid.exponent P = p) (hQcard : Nat.card Q = q)
    (hPeq : P = TauCeti.frobeniusKernelSubgroup hQ.isTISubgroup)
    (hcard : Nat.card G = p ^ n * q) :
    orderOf (p : ZMod q) ∣ n := by
  obtain ⟨s, -, -, -, hcard_G, -⟩ :=
    exists_chiefSeries_of_frobenius_primeOrder hG hQ hp hq hpq hPp hPexp hQcard hPeq
  have hpow_eq : p ^ n = p ^ ((s.length - 1) * orderOf (p : ZMod q)) :=
    Nat.eq_of_mul_eq_mul_right hq.pos (hcard.symm.trans hcard_G)
  have hn_eq : n = (s.length - 1) * orderOf (p : ZMod q) :=
    Nat.pow_right_injective hp.two_le hpow_eq
  exact ⟨s.length - 1, by rw [hn_eq, mul_comm]⟩

/-- Full characterization of solvable non-nilpotent finite groups in which all nontrivial elements
have prime order: $G$ is solvable and non-nilpotent if and only if $G$ is a Frobenius group with
normal Sylow $p$-kernel $P$ of exponent $p$ and Sylow $q$-complement $Q$ of prime order $q \ne p$,
equipped with a chief series through $P$ whose factors below $P$ are central in $P / G_{i+1}$,
irreducible under $Q$, and of order $p^{\mathrm{ord}_q(p)}$. -/
theorem isSolvable_and_not_isNilpotent_iff_frobenius_chiefSeries {G : Type*} [Group G] [Finite G]
    (hG : HasPrimeOrderElements G) :
    (Group.IsSolvable G ∧ ¬ Group.IsNilpotent G) ↔
      ∃ (p q : ℕ) (P Q : Subgroup G) (hQ : TauCeti.IsFrobeniusComplement Q),
        p.Prime ∧ q.Prime ∧ p ≠ q ∧ (∃ S : Sylow p G, (S : Subgroup G) = P) ∧
          IsPGroup p P ∧ Monoid.exponent P = p ∧ (∃ S : Sylow q G, (S : Subgroup G) = Q) ∧
          Nat.card Q = q ∧ P = TauCeti.frobeniusKernelSubgroup hQ.isTISubgroup ∧
          ∃ s : CompositionSeries (NormalSubgroup G),
            NormalSubgroup.IsChiefSeries s ∧ 2 ≤ s.length ∧
              (s ⟨s.length - 1, by omega⟩).toSubgroup = P ∧
              Nat.card G = p ^ ((s.length - 1) * orderOf (p : ZMod q)) * q ∧
              ∀ i : Fin (s.length - 1),
                let M := (s ⟨i.1, by omega⟩).toSubgroup
                let π := QuotientGroup.mk' M
                let V := (s ⟨i.1 + 1, by omega⟩).toSubgroup.map π
                let Pbar := P.map π
                V ≤ (Subgroup.center Pbar).map Pbar.subtype ∧
                  (V ≠ ⊥ ∧ ∀ W : Subgroup (G ⧸ M),
                    W ≤ V → (∀ y ∈ Q, ∀ w ∈ W, π y * w * (π y)⁻¹ ∈ W) → W = ⊥ ∨ W = V) ∧
                  Nat.card V = p ^ orderOf (p : ZMod q) := by
  constructor
  · intro h
    obtain ⟨p, q, P, Q, hQ, hp, hq, hpq, hSP, hPp, hPexp, hSQ, hQcard, hPeq⟩ :=
      (isSolvable_and_not_isNilpotent_iff_frobenius hG).mp h
    exact ⟨p, q, P, Q, hQ, hp, hq, hpq, hSP, hPp, hPexp, hSQ, hQcard, hPeq,
      exists_chiefSeries_of_frobenius_primeOrder hG hQ hp hq hpq hPp hPexp hQcard hPeq⟩
  · rintro ⟨p, q, P, Q, hQ, hp, hq, hpq, hSP, hPp, hPexp, hSQ, hQcard, hPeq, -⟩
    exact (isSolvable_and_not_isNilpotent_iff_frobenius hG).mpr
      ⟨p, q, P, Q, hQ, hp, hq, hpq, hSP, hPp, hPexp, hSQ, hQcard, hPeq⟩

end MainTheorems

/-! ### 4. Concrete Intended-Domain Witnesses ($\mathrm{Sym}(3)$ and $A_4$) -/

section ConcreteWitnesses

private lemma orderOf_eq_prime_of_pow_eq_one {G : Type*} [Group G] {g : G} {p : ℕ}
    (hp : p.Prime) (hg1 : g ≠ 1) (hgp : g ^ p = 1) : orderOf g = p :=
  ((Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hgp)).resolve_left
    (orderOf_eq_one_iff.not.mpr hg1)

private lemma exponent_eq_prime_of_ne_bot {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    {H : Subgroup G} (hH_ne : H ≠ ⊥) (hpow : ∀ x : H, x ^ p = 1) :
    Monoid.exponent H = p := by
  rcases (Nat.dvd_prime hp).mp (Monoid.exponent_dvd_of_forall_pow_eq_one hpow) with h1 | hp'
  · exfalso
    obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hH_ne
    exact hx (by simpa [h1] using Monoid.pow_exponent_eq_one x)
  · exact hp'

/-- Every nontrivial element of $\mathrm{Sym}(3)$ has prime order ($2$ or $3$). -/
theorem hasPrimeOrderElements_perm_fin_three :
    HasPrimeOrderElements (Equiv.Perm (Fin 3)) := by
  rw [hasPrimeOrderElements_iff]
  intro g hg
  have hcases : g ^ 2 = 1 ∨ g ^ 3 = 1 := by revert g; decide
  rcases hcases with h2 | h3
  · rw [orderOf_eq_prime_of_pow_eq_one Nat.prime_two hg h2]; exact Nat.prime_two
  · rw [orderOf_eq_prime_of_pow_eq_one Nat.prime_three hg h3]; exact Nat.prime_three

/-- Concrete witness on $\mathrm{Sym}(3)$: solvable, non-nilpotent, Frobenius with kernel
$P = A_3$ of order $3$, complement $Q = \langle (0\;1)\rangle$ of order $2$, and chief series of
length $2$ whose chief factor below $P$ has order $3^{\mathrm{ord}_2(3)} = 3$. -/
theorem chiefSeries_witness_perm_fin_three :
    Group.IsSolvable (Equiv.Perm (Fin 3)) ∧ ¬ Group.IsNilpotent (Equiv.Perm (Fin 3)) ∧
      orderOf (3 : ZMod 2) = 1 ∧
      ∃ (Q : Subgroup (Equiv.Perm (Fin 3))) (hQ : TauCeti.IsFrobeniusComplement Q)
        (s : CompositionSeries (NormalSubgroup (Equiv.Perm (Fin 3)))) (hlen : s.length = 2),
        NormalSubgroup.IsChiefSeries s ∧
          (s ⟨1, by omega⟩).toSubgroup = TauCeti.frobeniusKernelSubgroup hQ.isTISubgroup ∧
          Nat.card ((s ⟨1, by omega⟩).toSubgroup.map
            (QuotientGroup.mk' (s ⟨0, by omega⟩).toSubgroup)) = 3 := by
  have hcard_S3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let Q : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers τ
  have hτ_ne : τ ≠ 1 := by decide
  have hτ_ord : orderOf τ = 2 :=
    orderOf_eq_prime_of_pow_eq_one Nat.prime_two hτ_ne (by decide)
  have hQ_card : Nat.card Q = 2 := by rw [Nat.card_zpowers, hτ_ord]
  have hQ_mem : ∀ x : Equiv.Perm (Fin 3), x ∈ Q ↔ x = 1 ∨ x = τ := fun x ↦ by
    constructor
    · intro hx
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      rw [show τ ^ k = τ ^ (k % (2 : ℤ)) by simpa [hτ_ord] using (zpow_mod_orderOf τ k).symm]
      rcases (show k % (2 : ℤ) = 0 ∨ k % (2 : ℤ) = 1 by omega) with h0 | h1
      · left; rw [h0, zpow_zero]
      · right; rw [h1, zpow_one]
    · rintro (rfl | rfl)
      · exact Q.one_mem
      · exact Subgroup.mem_zpowers τ
  have hQ_ti : TauCeti.IsTISubgroup Q := by
    rw [TauCeti.isTISubgroup_iff]
    intro g x hg hx hgx
    rw [hQ_mem] at hg hx hgx
    revert g x hg hx hgx; decide
  have hQ : TauCeti.IsFrobeniusComplement Q :=
    ⟨fun hbot ↦ hτ_ne (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers τ)),
     fun htop ↦ by have h2 : Nat.card (Equiv.Perm (Fin 3)) = 2 := by
                     rw [← Subgroup.card_top, ← htop, hQ_card]
                   omega,
     hQ_ti⟩
  let P : Subgroup (Equiv.Perm (Fin 3)) := TauCeti.frobeniusKernelSubgroup hQ.isTISubgroup
  have hP_card : Nat.card P = 3 := by
    have hmul := Subgroup.card_mul_index P
    rw [(TauCeti.frobeniusKernel_isComplement' hQ.isTISubgroup).symm.index_eq_card,
      hQ_card, hcard_S3] at hmul
    omega
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hPp : IsPGroup 3 P := IsPGroup.of_card (n := 1) (by rw [pow_one]; exact hP_card)
  have hP_exp : Monoid.exponent P = 3 :=
    exponent_eq_prime_of_ne_bot Nat.prime_three
      (TauCeti.frobeniusKernelSubgroup_ne_bot hQ.isTISubgroup hQ.ne_top) fun x ↦ by
        have hdvd := orderOf_dvd_natCard x
        rw [hP_card] at hdvd
        exact orderOf_dvd_iff_pow_eq_one.mp hdvd
  have hord32 : orderOf (3 : ZMod 2) = 1 := orderOf_eq_one_iff.mpr rfl
  have hord32_cast : orderOf ((3 : ℕ) : ZMod 2) = 1 := by rw [Nat.cast_ofNat]; exact hord32
  obtain ⟨s, hs_chief, hs_len, hs_P, hs_card, hs_fac⟩ :=
    exists_chiefSeries_of_frobenius_primeOrder hasPrimeOrderElements_perm_fin_three
      hQ Nat.prime_three Nat.prime_two (by decide) hPp hP_exp hQ_card rfl
  have hs_len_eq : s.length = 2 := by
    rw [hcard_S3, hord32_cast, mul_one] at hs_card
    have hsub1 : 1 = s.length - 1 :=
      Nat.pow_right_injective (by decide) (show 3 ^ 1 = 3 ^ (s.length - 1) by omega)
    omega
  have hSP : ∃ S : Sylow 3 (Equiv.Perm (Fin 3)), (S : Subgroup (Equiv.Perm (Fin 3))) = P :=
    ⟨hPp.toSylow (by
      rw [(TauCeti.frobeniusKernel_isComplement' hQ.isTISubgroup).symm.index_eq_card, hQ_card]
      decide), rfl⟩
  have hQq : IsPGroup 2 Q := IsPGroup.of_card (n := 1) (by rw [pow_one]; exact hQ_card)
  have hSQ : ∃ S : Sylow 2 (Equiv.Perm (Fin 3)), (S : Subgroup (Equiv.Perm (Fin 3))) = Q :=
    ⟨hQq.toSylow (by
      rw [(TauCeti.frobeniusKernel_isComplement' hQ.isTISubgroup).index_eq_card, hP_card]
      decide), rfl⟩
  have hsolv_not_nil :=
    (isSolvable_and_not_isNilpotent_iff_frobenius hasPrimeOrderElements_perm_fin_three).mpr
      ⟨3, 2, P, Q, hQ, Nat.prime_three, Nat.prime_two, by decide, hSP, hPp, hP_exp, hSQ,
        hQ_card, rfl⟩
  refine ⟨hsolv_not_nil.1, hsolv_not_nil.2, hord32, Q, hQ, s, hs_len_eq, hs_chief, ?_, ?_⟩
  · have hfin : (⟨1, by omega⟩ : Fin (s.length + 1)) = ⟨s.length - 1, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hfin]
    exact hs_P
  · have hfac0 := (hs_fac ⟨0, by omega⟩).2.2
    rw [hord32_cast, pow_one] at hfac0
    exact hfac0

/-- Every nontrivial element of $A_4$ has prime order ($2$ or $3$). -/
theorem hasPrimeOrderElements_alternatingGroup_fin_four :
    HasPrimeOrderElements (alternatingGroup (Fin 4)) := by
  rw [hasPrimeOrderElements_iff]
  intro g hg
  have hcases : g ^ 2 = 1 ∨ g ^ 3 = 1 := by revert g; decide
  rcases hcases with h2 | h3
  · rw [orderOf_eq_prime_of_pow_eq_one Nat.prime_two hg h2]; exact Nat.prime_two
  · rw [orderOf_eq_prime_of_pow_eq_one Nat.prime_three hg h3]; exact Nat.prime_three

/-- Concrete witness on $A_4$: solvable, non-nilpotent, Frobenius with non-cyclic kernel
$P = V_4$ of order $4$ and exponent $2$, complement $Q$ of order $3$, and chief series of length
$2$ whose chief factor below $P$ has order $2^{\mathrm{ord}_3(2)} = 4$. -/
theorem chiefSeries_witness_alternatingGroup_fin_four :
    Group.IsSolvable (alternatingGroup (Fin 4)) ∧
      ¬ Group.IsNilpotent (alternatingGroup (Fin 4)) ∧
      orderOf (2 : ZMod 3) = 2 ∧
      ∃ (Q : Subgroup (alternatingGroup (Fin 4))) (hQ : TauCeti.IsFrobeniusComplement Q)
        (s : CompositionSeries (NormalSubgroup (alternatingGroup (Fin 4)))) (hlen : s.length = 2),
        NormalSubgroup.IsChiefSeries s ∧
          (s ⟨1, by omega⟩).toSubgroup = TauCeti.frobeniusKernelSubgroup hQ.isTISubgroup ∧
          Nat.card ((s ⟨1, by omega⟩).toSubgroup.map
            (QuotientGroup.mk' (s ⟨0, by omega⟩).toSubgroup)) = 4 := by
  have hcard_A4 : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; decide
  let g₃ : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  let Q : Subgroup (alternatingGroup (Fin 4)) := Subgroup.zpowers g₃
  have hg₃_ne : g₃ ≠ 1 := by decide
  have hg₃_ord : orderOf g₃ = 3 :=
    orderOf_eq_prime_of_pow_eq_one Nat.prime_three hg₃_ne (by decide)
  have hQ_card : Nat.card Q = 3 := by rw [Nat.card_zpowers, hg₃_ord]
  have hQ_mem : ∀ x : alternatingGroup (Fin 4), x ∈ Q ↔ x = 1 ∨ x = g₃ ∨ x = g₃ ^ 2 := fun x ↦ by
    constructor
    · intro hx
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      rw [show g₃ ^ k = g₃ ^ (k % (3 : ℤ)) by simpa [hg₃_ord] using (zpow_mod_orderOf g₃ k).symm]
      rcases (show k % (3 : ℤ) = 0 ∨ k % (3 : ℤ) = 1 ∨ k % (3 : ℤ) = 2 by omega) with h0 | h1 | h2
      · left; rw [h0, zpow_zero]
      · right; left; rw [h1, zpow_one]
      · right; right; rw [h2]; rfl
    · rintro (rfl | rfl | rfl)
      · exact Q.one_mem
      · exact Subgroup.mem_zpowers g₃
      · exact Q.pow_mem (Subgroup.mem_zpowers g₃) 2
  have hQ_ti : TauCeti.IsTISubgroup Q := by
    rw [TauCeti.isTISubgroup_iff]
    intro g x hg hx hgx
    rw [hQ_mem] at hg hx hgx
    revert g x hg hx hgx; decide
  have hQ : TauCeti.IsFrobeniusComplement Q :=
    ⟨fun hbot ↦ hg₃_ne (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers g₃)),
     fun htop ↦ by have h3 : Nat.card (alternatingGroup (Fin 4)) = 3 := by
                     rw [← Subgroup.card_top, ← htop, hQ_card]
                   omega,
     hQ_ti⟩
  let P : Subgroup (alternatingGroup (Fin 4)) := TauCeti.frobeniusKernelSubgroup hQ.isTISubgroup
  have hP_card : Nat.card P = 4 := by
    have hmul := Subgroup.card_mul_index P
    rw [(TauCeti.frobeniusKernel_isComplement' hQ.isTISubgroup).symm.index_eq_card,
      hQ_card, hcard_A4] at hmul
    omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hPp : IsPGroup 2 P := IsPGroup.of_card (n := 2) (by norm_num; exact hP_card)
  have hP_exp : Monoid.exponent P = 2 := by
    refine exponent_eq_prime_of_ne_bot Nat.prime_two
      (TauCeti.frobeniusKernelSubgroup_ne_bot hQ.isTISubgroup hQ.ne_top) fun x ↦ ?_
    by_cases hx1 : x = 1
    · rw [hx1, one_pow]
    · have hprime := hasPrimeOrderElements_alternatingGroup_fin_four x.1
        (fun h1 ↦ hx1 (Subtype.ext h1))
      have hdvd4 : orderOf x.1 ∣ 4 := by
        rw [Subgroup.orderOf_coe x]
        have h := orderOf_dvd_natCard x
        rwa [hP_card] at h
      have hord2 : orderOf x.1 = 2 :=
        ((Nat.dvd_prime Nat.prime_two).mp
          (hprime.dvd_of_dvd_pow (n := 2) (by simpa using hdvd4))).resolve_left hprime.ne_one
      exact Subtype.ext (by rw [Subgroup.coe_pow, Subgroup.coe_one, ← hord2, pow_orderOf_eq_one])
  have hord23 : orderOf (2 : ZMod 3) = 2 := by
    have hsq : (2 : ZMod 3) ^ 2 = 1 := by rw [sq]; rfl
    have hne1 : (2 : ZMod 3) ≠ 1 := fun h ↦ by cases h
    exact ((Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hsq)).resolve_left
      (orderOf_eq_one_iff.not.mpr hne1)
  have hord23_cast : orderOf ((2 : ℕ) : ZMod 3) = 2 := by rw [Nat.cast_ofNat]; exact hord23
  obtain ⟨s, hs_chief, hs_len, hs_P, hs_card, hs_fac⟩ :=
    exists_chiefSeries_of_frobenius_primeOrder hasPrimeOrderElements_alternatingGroup_fin_four
      hQ Nat.prime_two Nat.prime_three (by decide) hPp hP_exp hQ_card rfl
  have hs_len_eq : s.length = 2 := by
    rw [hcard_A4, hord23_cast] at hs_card
    have hmul2 : 2 = (s.length - 1) * 2 :=
      Nat.pow_right_injective (by decide) (show 2 ^ 2 = 2 ^ ((s.length - 1) * 2) by omega)
    omega
  have hSP : ∃ S : Sylow 2 (alternatingGroup (Fin 4)),
      (S : Subgroup (alternatingGroup (Fin 4))) = P :=
    ⟨hPp.toSylow (by
      rw [(TauCeti.frobeniusKernel_isComplement' hQ.isTISubgroup).symm.index_eq_card, hQ_card]
      decide), rfl⟩
  have hQq : IsPGroup 3 Q := IsPGroup.of_card (n := 1) (by rw [pow_one]; exact hQ_card)
  have hSQ : ∃ S : Sylow 3 (alternatingGroup (Fin 4)),
      (S : Subgroup (alternatingGroup (Fin 4))) = Q :=
    ⟨hQq.toSylow (by
      rw [(TauCeti.frobeniusKernel_isComplement' hQ.isTISubgroup).index_eq_card, hP_card]
      decide), rfl⟩
  have hsolv_not_nil :=
    (isSolvable_and_not_isNilpotent_iff_frobenius
      hasPrimeOrderElements_alternatingGroup_fin_four).mpr
      ⟨2, 3, P, Q, hQ, Nat.prime_two, Nat.prime_three, by decide, hSP, hPp, hP_exp, hSQ,
        hQ_card, rfl⟩
  refine ⟨hsolv_not_nil.1, hsolv_not_nil.2, hord23, Q, hQ, s, hs_len_eq, hs_chief, ?_, ?_⟩
  · have hfin : (⟨1, by omega⟩ : Fin (s.length + 1)) = ⟨s.length - 1, by omega⟩ :=
      Fin.ext (by simp; omega)
    rw [hfin]
    exact hs_P
  · have hfac0 := (hs_fac ⟨0, by omega⟩).2.2
    rw [hord23_cast] at hfac0
    exact hfac0

end ConcreteWitnesses

end Papers.arxiv_2503_22966
