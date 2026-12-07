module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norbert Hegyvari, Janos Pach, Thang Pham,
   "Polynomial extensions of Raimi's theorem", arXiv:2511.06650,
   https://arxiv.org/abs/2511.06650v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Set.Pairwise.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantitative Raimi Partitions for Finite Abelian Groups

This module formalizes Section 4 of Norbert Hegyvari, Janos Pach, and Thang Pham,
*"Polynomial extensions of Raimi's theorem"* (`arXiv:2511.06650v3`), establishing quantitative
Raimi-type partition intersection bounds for finite cyclic groups and general finite abelian
groups (both additive and multiplicative) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_06650.cyclicN0`, `Papers.arxiv_2511_06650.cyclicAlpha`: explicit
  threshold $N_0(r, t)$ and density constant $\alpha(r, t) > 0$.
- `Papers.arxiv_2511_06650.equiv_zmod_exponent_prod`: extraction of a cyclic direct summand
  isomorphic to `ZMod (AddMonoid.exponent G)` from any finite additive abelian group `G`.
- `Papers.arxiv_2511_06650.thm3_1_zmod`: quantitative Raimi partition theorem for `ZMod N`
  with `N ≥ cyclicN0 r t`.
- `Papers.arxiv_2511_06650.thm3_1_cyclic`: quantitative Raimi partition theorem for arbitrary
  finite cyclic additive groups of order at least `cyclicN0 r t`.
- `Papers.arxiv_2511_06650.thm3_1_abelian`: quantitative Raimi partition theorem for arbitrary
  finite additive abelian groups of exponent at least `cyclicN0 r t` with constant
  `cyclicAlpha r t / t`.
- `Papers.arxiv_2511_06650.thm3_1_mul_cyclic`, `Papers.arxiv_2511_06650.thm3_1_mul_abelian`:
  multiplicative analogues for finite cyclic and general finite abelian groups.
- `Papers.arxiv_2511_06650.theorem_3_1`: bundled statement of the full finite abelian
  theorem from Section 4 of the paper.
- `Papers.arxiv_2511_06650.nonvacuity_thm3_1_noncyclic`: non-vacuity witness on the
  non-cyclic finite abelian group `ZMod (2 * cyclicN0 2 2) × ZMod 2`.

## Source correspondence

- `Submitted_version__1_.tex` (`arXiv:2511.06650v3`),
  Section 1 (`Theorem \ref{thm3.1}`, lines 270--281; multiplicative remark, line 284) and
  Section 4 (`Finite abelian groups -- Proof of Theorem \ref{thm3.1}`, lines 810--925).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_06650

/-! ### Constants `cyclicN0` and `cyclicAlpha` -/

/-- Threshold order/exponent $N_0(r, t) = \sum_{j=0}^{r-1} (1 + 2^{r+3} t)^{r-1-j}$
for the quantitative finite-abelian Raimi theorem. -/
def cyclicN0 (r t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range r, (1 + 2 ^ (r + 3) * t) ^ (r - 1 - j)

/-- Definitional unfolding of `cyclicN0`. -/
theorem cyclicN0_def (r t : ℕ) :
    cyclicN0 r t = ∑ j ∈ Finset.range r, (1 + 2 ^ (r + 3) * t) ^ (r - 1 - j) :=
  rfl

/-- Lower bound `1 ≤ cyclicN0 r t` for all `1 ≤ r`. -/
theorem one_le_cyclicN0 {r t : ℕ} (hr : 1 ≤ r) : 1 ≤ cyclicN0 r t := by
  rw [cyclicN0_def]
  have hmem : r - 1 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
  have hterm : 1 ≤ (1 + 2 ^ (r + 3) * t) ^ (r - 1 - (r - 1)) := by simp
  exact hterm.trans
    (Finset.single_le_sum (f := fun j ↦ (1 + 2 ^ (r + 3) * t) ^ (r - 1 - j))
      (fun _ _ ↦ Nat.zero_le _) hmem)

/-- Density constant $\alpha(r, t) = \bigl(t \cdot 2^{r+3} N_0(r, t)\bigr)^{-1}$
for the finite cyclic Raimi theorem. -/
noncomputable def cyclicAlpha (r t : ℕ) : ℝ :=
  (1 : ℝ) / ((t : ℝ) * (2 : ℝ) ^ (r + 3) * (cyclicN0 r t : ℝ))

/-- Definitional unfolding of `cyclicAlpha`. -/
theorem cyclicAlpha_def (r t : ℕ) :
    cyclicAlpha r t = (1 : ℝ) / ((t : ℝ) * (2 : ℝ) ^ (r + 3) * (cyclicN0 r t : ℝ)) :=
  rfl

/-- Positivity of `cyclicAlpha r t` for `1 ≤ r` and `1 ≤ t`. -/
theorem cyclicAlpha_pos {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) : 0 < cyclicAlpha r t := by
  rw [cyclicAlpha_def]
  have hW : (1 : ℝ) ≤ (cyclicN0 r t : ℝ) := by exact_mod_cast one_le_cyclicN0 hr
  have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  positivity

/-! ### Exponent cyclic summand splitting for finite abelian groups -/

private lemma exists_primePow_factor_eq_exponent {ι : Type} [Fintype ι]
    (p : ι → ℕ) (hp : ∀ i, Nat.Prime (p i)) (e : ι → ℕ)
    {q : ℕ} (hq : q ∈ (Finset.univ.lcm (fun i ↦ p i ^ e i)).primeFactors) :
    ∃ i : ι, p i = q ∧ e i = (Finset.univ.lcm (fun i ↦ p i ^ e i)).factorization q := by
  set m := Finset.univ.lcm (fun i ↦ p i ^ e i)
  have hq_prime : Nat.Prime q := Nat.prime_of_mem_primeFactors hq
  have hm0 : m ≠ 0 := by
    intro hm_eq
    rw [hm_eq] at hq
    simp at hq
  have hq_dvd_m : q ∣ m := Nat.dvd_of_mem_primeFactors hq
  have hm_div_pos : 0 < m / q :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hq_dvd_m) hq_prime.pos
  have hle : ∀ i, p i = q → e i ≤ m.factorization q := by
    intro i hi
    have hdvd : q ^ e i ∣ m := by
      rw [← hi]
      exact Finset.dvd_lcm (f := fun j ↦ p j ^ e j) (Finset.mem_univ i)
    exact (hq_prime.pow_dvd_iff_le_factorization hm0).mp hdvd
  by_contra! hnot
  have hlt : ∀ i, p i = q → e i ≤ m.factorization q - 1 := by
    intro i hi
    have hle_i := hle i hi
    have hne_i := hnot i hi
    omega
  have hdvd_div : m ∣ m / q := by
    apply Finset.lcm_dvd
    intro i _
    by_cases hi : p i = q
    · have hk : q ^ (m.factorization q) ∣ m := Nat.ordProj_dvd m q
      have hk_pos : 1 ≤ m.factorization q := hq_prime.factorization_pos_of_dvd hm0 hq_dvd_m
      have hpow : q ^ (m.factorization q) = q ^ (m.factorization q - 1) * q := by
        rw [← pow_succ, Nat.sub_add_cancel hk_pos]
      rw [hpow] at hk
      have hd1 : q ^ (m.factorization q - 1) ∣ m / q := by
        rcases hk with ⟨c, hc⟩
        refine ⟨c, ?_⟩
        conv_lhs => rw [hc]
        rw [mul_right_comm, Nat.mul_div_cancel _ hq_prime.pos]
      rw [hi]
      exact (pow_dvd_pow q (hlt i hi)).trans hd1
    · have hcop : Nat.Coprime (p i ^ e i) q := by
        apply Nat.Coprime.pow_left
        exact (hp i).coprime_iff_not_dvd.mpr fun hd ↦
          hi ((hq_prime.dvd_iff_eq (hp i).ne_one).mp hd).symm
      have hd_m : p i ^ e i ∣ m := Finset.dvd_lcm (f := fun j ↦ p j ^ e j) (Finset.mem_univ i)
      have hmul : q * (m / q) = m := Nat.mul_div_cancel' hq_dvd_m
      rw [← hmul] at hd_m
      exact hcop.dvd_of_dvd_mul_left hd_m
  have hle_m : m ≤ m / q := Nat.le_of_dvd hm_div_pos hdvd_div
  have hlt_m : m / q < m := Nat.div_lt_self (Nat.pos_of_ne_zero hm0) hq_prime.one_lt
  omega

/-- Every finite additive abelian group `G` splits as a direct product
`ZMod (AddMonoid.exponent G) × G'` for some finite additive abelian group `G'`. -/
theorem equiv_zmod_exponent_prod {G : Type*} [AddCommGroup G] [Finite G] :
    ∃ (G' : Type) (_ : AddCommGroup G') (_ : Finite G'),
      Nonempty (G ≃+ ZMod (AddMonoid.exponent G) × G') := by
  classical
  obtain ⟨ι, hι, p, hp, e, ⟨φ⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  let ψ : DirectSum ι (fun i ↦ ZMod (p i ^ e i)) ≃+ (∀ i : ι, ZMod (p i ^ e i)) :=
    DirectSum.addEquivProd (fun i ↦ ZMod (p i ^ e i))
  let φ' : G ≃+ (∀ i : ι, ZMod (p i ^ e i)) := φ.trans ψ
  have hexp : AddMonoid.exponent G = Finset.univ.lcm (fun i : ι ↦ p i ^ e i) := by
    rw [AddMonoid.exponent_eq_of_addEquiv φ', AddMonoid.exponent_pi]
    refine Finset.lcm_congr rfl fun i _ ↦ ?_
    exact ZMod.exponent (p i ^ e i)
  set m := AddMonoid.exponent G
  have hm0 : m ≠ 0 := AddMonoid.exponent_ne_zero_of_finite
  have hidx_exists : ∀ q : m.primeFactors,
      ∃ i : ι, p i = q.1 ∧ e i = m.factorization q.1 := by
    intro q
    have hq' : q.1 ∈ (Finset.univ.lcm (fun i : ι ↦ p i ^ e i)).primeFactors := by
      simpa [hexp] using q.2
    simpa [hexp] using exists_primePow_factor_eq_exponent p hp e hq'
  let idx : m.primeFactors → ι := fun q ↦ Classical.choose (hidx_exists q)
  have hidx_spec : ∀ q : m.primeFactors,
      p (idx q) = q.1 ∧ e (idx q) = m.factorization q.1 :=
    fun q ↦ Classical.choose_spec (hidx_exists q)
  have hidx_inj : Function.Injective idx := by
    intro q₁ q₂ hq
    apply Subtype.ext
    rw [← (hidx_spec q₁).1, ← (hidx_spec q₂).1, hq]
  let P : ι → Prop := fun i ↦ i ∈ Set.range idx
  let e_split : (∀ i : ι, ZMod (p i ^ e i)) ≃+
      (∀ i : {i : ι // P i}, ZMod (p i.1 ^ e i.1)) ×
        (∀ i : {i : ι // ¬ P i}, ZMod (p i.1 ^ e i.1)) :=
    { Equiv.piEquivPiSubtypeProd P (fun i ↦ ZMod (p i ^ e i)) with
      map_add' := fun _ _ ↦ rfl }
  let e_dom : m.primeFactors ≃ {i : ι // P i} := Equiv.ofInjective idx hidx_inj
  let e_reidx : (∀ i : {i : ι // P i}, ZMod (p i.1 ^ e i.1)) ≃+
      (∀ q : m.primeFactors, ZMod (p (idx q) ^ e (idx q))) :=
    { (Equiv.piCongrLeft (fun i : {i : ι // P i} ↦ ZMod (p i.1 ^ e i.1)) e_dom).symm with
      map_add' := fun _ _ ↦ rfl }
  let e_congr : (∀ q : m.primeFactors, ZMod (p (idx q) ^ e (idx q))) ≃+
      (∀ q : m.primeFactors, ZMod ((q : ℕ) ^ m.factorization q)) :=
    (RingEquiv.piCongrRight fun q ↦
      ZMod.ringEquivCongr (by rw [(hidx_spec q).1, (hidx_spec q).2])).toAddEquiv
  let e_crt : (∀ q : m.primeFactors, ZMod ((q : ℕ) ^ m.factorization q)) ≃+ ZMod m :=
    (ZMod.equivPi m hm0).toAddEquiv.symm
  let G' : Type := ∀ i : {i : ι // ¬ P i}, ZMod (p i.1 ^ e i.1)
  have hI_fin : ∀ i : ι, NeZero (p i ^ e i) := fun i ↦
    ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
  have hG'_fin : Finite G' := by
    let _ : ∀ i : {i : ι // ¬ P i}, NeZero (p i.1 ^ e i.1) := fun i ↦ hI_fin i.1
    infer_instance
  refine ⟨G', inferInstance, hG'_fin, ⟨?_⟩⟩
  exact φ'.trans (e_split.trans (AddEquiv.prodCongr (e_reidx.trans (e_congr.trans e_crt))
    (AddEquiv.refl G')))

/-! ### Finite cyclic groups: `ZMod N` and general `IsAddCyclic` -/

private lemma pigeonhole_covering {α : Type*} [Finite α] {t : ℕ} (ht : 1 ≤ t)
    (F : Fin t → Set α) (hF : ⋃ j, F j = Set.univ) :
    ∃ m : Fin t, Nat.card α ≤ t * (F m).ncard := by
  classical
  let _ := Fintype.ofFinite α
  have huniv : (Finset.univ : Finset α) =
      Finset.univ.biUnion (fun j : Fin t ↦ (F j).toFinset) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_biUnion, Set.mem_toFinset, true_and, true_iff]
    exact Set.mem_iUnion.mp (hF ▸ Set.mem_univ x)
  have hsum : Nat.card α ≤ ∑ j : Fin t, (F j).ncard := by
    rw [Nat.card_eq_fintype_card]
    calc
      (Finset.univ : Finset α).card =
          (Finset.univ.biUnion (fun j : Fin t ↦ (F j).toFinset)).card := by rw [← huniv]
      _ ≤ ∑ j : Fin t, (F j).toFinset.card := Finset.card_biUnion_le
      _ = ∑ j : Fin t, (F j).ncard := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Set.ncard_eq_toFinset_card']
  by_contra! hlt
  have hne : (Finset.univ : Finset (Fin t)).Nonempty := ⟨⟨0, ht⟩, Finset.mem_univ _⟩
  have hsum_lt : (∑ j : Fin t, t * (F j).ncard) < ∑ _j : Fin t, Nat.card α :=
    Finset.sum_lt_sum_of_nonempty hne (fun j _ ↦ hlt j)
  have h1 : t * Nat.card α ≤ t * ∑ j : Fin t, (F j).ncard :=
    Nat.mul_le_mul_left t hsum
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum_lt
  omega

private lemma injOn_natCast_Ioc (N : ℕ) :
    Set.InjOn (Nat.cast : ℕ → ZMod N) (Set.Ioc 0 N) := by
  intro a ha b hb hab
  rw [Set.mem_Ioc] at ha hb
  rw [ZMod.natCast_eq_natCast_iff'] at hab
  rcases eq_or_lt_of_le ha.2 with rfl | ha_lt
  · have hb_mod : b % a = 0 := by
      rw [← hab, Nat.mod_self]
    rcases eq_or_lt_of_le hb.2 with rfl | hb_lt
    · rfl
    · rw [Nat.mod_eq_of_lt hb_lt] at hb_mod
      omega
  · have hb_lt : b < N := by
      by_contra hge
      have hb_eq : b = N := by omega
      rw [hb_eq, Nat.mod_self, Nat.mod_eq_of_lt ha_lt] at hab
      omega
    rwa [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt] at hab

private lemma sum_ncard_translate_inter (N : ℕ) [NeZero N] (A B : Set (ZMod N)) :
    ∑ h : ZMod N, (((fun x ↦ x + h) '' A) ∩ B).ncard = B.ncard * A.ncard := by
  classical
  have hcard_eq : ∀ h : ZMod N,
      (((fun x ↦ x + h) '' A) ∩ B).ncard =
        ∑ y : ZMod N, if y ∈ B ∧ y - h ∈ A then 1 else 0 := by
    intro h
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_inter]
    have hset : ((fun x ↦ x + h) '' A).toFinset ∩ B.toFinset =
        Finset.univ.filter (fun y : ZMod N ↦ y ∈ B ∧ y - h ∈ A) := by
      ext y
      simp only [Finset.mem_inter, Set.mem_toFinset, Set.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        exact ⟨hy, by simpa using hx⟩
      · rintro ⟨hy, hyh⟩
        exact ⟨⟨y - h, hyh, sub_add_cancel y h⟩, hy⟩
    rw [hset, Finset.card_filter]
  simp_rw [hcard_eq]
  rw [Finset.sum_comm]
  have hinner : ∀ y : ZMod N,
      (∑ h : ZMod N, if y ∈ B ∧ y - h ∈ A then 1 else 0) =
        if y ∈ B then A.ncard else 0 := by
    intro y
    rw [Fintype.sum_equiv (Equiv.subLeft y) _
      (fun a ↦ if y ∈ B ∧ a ∈ A then 1 else 0) (fun h ↦ by simp)]
    by_cases hy : y ∈ B
    · simp only [hy, true_and, ↓reduceIte, ← Finset.card_filter, Set.ncard_eq_toFinset_card']
      congr 1
      ext a
      simp
    · simp [hy]
  simp_rw [hinner]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  simp_rw [Set.ncard_eq_toFinset_card']
  refine congrArg (· * A.toFinset.card) (congrArg Finset.card ?_)
  ext y
  simp

private lemma shift_drop_Ioc {N u d T : ℕ} (hu : u + d ≤ N) (A E : Set (ZMod N))
    (hE : E = (Nat.cast : ℕ → ZMod N) '' (Finset.Ioc u (u + d) : Set ℕ)) (H : ZMod N) :
    (((fun x ↦ x + H) '' A) ∩ E).ncard ≤
      (((fun x ↦ x + (H + (T : ZMod N))) '' A) ∩ E).ncard + T := by
  classical
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod N) (Finset.Ioc u (u + d) : Set ℕ) :=
    (injOn_natCast_Ioc N).mono fun x hx ↦ by
      simp only [Finset.coe_Ioc, Set.mem_Ioc] at hx ⊢
      exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le u) hx.1, hx.2.trans hu⟩
  set A_nat : Finset ℕ :=
    (Finset.Ioc u (u + d)).filter (fun x ↦ (x : ZMod N) ∈ (fun y ↦ y + H) '' A)
  have hA_nat_card : A_nat.card = (((fun y ↦ y + H) '' A) ∩ E).ncard := by
    have himg : ((Nat.cast : ℕ → ZMod N) '' (A_nat : Set ℕ)) =
        ((fun y ↦ y + H) '' A) ∩ E := by
      ext z
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc, A_nat,
        Set.mem_inter_iff, hE]
      constructor
      · rintro ⟨x, ⟨hx, hxz⟩, rfl⟩
        exact ⟨hxz, x, hx, rfl⟩
      · rintro ⟨hz1, x, hx, rfl⟩
        exact ⟨x, ⟨hx, hz1⟩, rfl⟩
    rw [← himg, Set.InjOn.ncard_image (hinj.mono fun x hx ↦ (Finset.mem_filter.mp hx).1),
      Set.ncard_coe_finset]
  set A_good := A_nat.filter (fun x ↦ x + T ≤ u + d)
  set A_bad := A_nat.filter (fun x ↦ ¬ (x + T ≤ u + d))
  have hsplit : A_nat.card = A_good.card + A_bad.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := A_nat) (p := fun x ↦ x + T ≤ u + d)]
  have hgood_le : A_good.card ≤ (((fun y ↦ y + (H + (T : ZMod N))) '' A) ∩ E).ncard := by
    let f : ℕ → ZMod N := fun x ↦ ((x + T : ℕ) : ZMod N)
    have hf_maps : ∀ x ∈ (A_good : Set ℕ),
        f x ∈ ((fun y ↦ y + (H + (T : ZMod N))) '' A) ∩ E := by
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc, A_good, A_nat] at hx
      rcases hx with ⟨⟨hx_ioc, ⟨y, hyA, hy_eq⟩⟩, hxT⟩
      refine ⟨⟨y, hyA, ?_⟩, ?_⟩
      · simp only [f, Nat.cast_add]
        dsimp only at hy_eq
        rw [← add_assoc, hy_eq]
      · rw [hE]
        refine ⟨x + T, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, hxT⟩), rfl⟩
    have hf_inj : Set.InjOn f (A_good : Set ℕ) := by
      intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc, A_good, A_nat] at hx₁ hx₂
      have h1 : x₁ + T ∈ Finset.Ioc u (u + d) := Finset.mem_Ioc.mpr ⟨by omega, hx₁.2⟩
      have h2 : x₂ + T ∈ Finset.Ioc u (u + d) := Finset.mem_Ioc.mpr ⟨by omega, hx₂.2⟩
      have heq' := hinj h1 h2 heq
      omega
    have hE_fin : E.Finite := by
      rw [hE]
      exact (Finset.finite_toSet _).image _
    calc
      A_good.card = (A_good : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ (((fun y ↦ y + (H + (T : ZMod N))) '' A) ∩ E).ncard :=
        Set.ncard_le_ncard_of_injOn f hf_maps hf_inj (hE_fin.subset Set.inter_subset_right)
  have hbad_le : A_bad.card ≤ T := by
    have hsub : A_bad ⊆ Finset.Ioc (u + d - T) (u + d) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_Ioc, A_bad, A_nat] at hx
      exact Finset.mem_Ioc.mpr ⟨by omega, hx.1.1.2⟩
    calc
      A_bad.card ≤ (Finset.Ioc (u + d - T) (u + d)).card := Finset.card_le_card hsub
      _ = u + d - (u + d - T) := Nat.card_Ioc _ _
      _ ≤ T := by omega
  omega

private lemma thm3_1_zmod_r_ge_two {r t N : ℕ} (hr2 : 2 ≤ r) (ht : 1 ≤ t)
    (hN : cyclicN0 r t ≤ N) :
    ∃ E : Fin r → Set (ZMod N), Set.PairwiseDisjoint Set.univ E ∧ ⋃ i, E i = Set.univ ∧
      ∀ F : Fin t → Set (ZMod N), ⋃ j, F j = Set.univ →
        ∃ m : Fin t, ∃ h : ZMod N, ∀ i : Fin r,
          (((fun x ↦ x + h) '' F m ∩ E i).ncard : ℝ) ≥ cyclicAlpha r t * (N : ℝ) := by
  classical
  set k := 1 + 2 ^ (r + 3) * t
  set W := cyclicN0 r t
  have hW_pos : 1 ≤ W := one_le_cyclicN0 (by omega)
  have hN_pos : 1 ≤ N := hW_pos.trans hN
  have : NeZero N := ⟨by omega⟩
  set Δr := N / W
  have hΔr_pos : 1 ≤ Δr := Nat.div_pos hN hW_pos
  let Δ : ℕ → ℕ := fun s ↦ Δr * k ^ (r - 1 - s)
  let u : ℕ → ℕ := fun s ↦ ∑ j ∈ Finset.range s, Δ j
  have hΔ_pos : ∀ s, s < r → 1 ≤ Δ s := fun s _ ↦
    Nat.mul_pos hΔr_pos (Nat.pow_pos (by omega))
  have hΔ_step : ∀ s, s + 1 < r → Δ s = k * Δ (s + 1) := by
    intro s hs
    have hexp : r - 1 - s = (r - 1 - (s + 1)) + 1 := by omega
    simp only [Δ, hexp, pow_succ]
    ring
  have hΔ_ge : ∀ s, s < r → Δr ≤ Δ s := fun s _ ↦
    Nat.le_mul_of_pos_right Δr (Nat.one_le_pow _ _ (by omega))
  have hu_succ : ∀ s, u (s + 1) = u s + Δ s := fun s ↦ Finset.sum_range_succ Δ s
  have hu_mono : ∀ {a b}, a ≤ b → u a ≤ u b := fun hab ↦
    Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  have hur : u r ≤ N := by
    calc
      u r = ∑ j ∈ Finset.range r, Δr * k ^ (r - 1 - j) := rfl
      _ = Δr * W := by
        rw [← Finset.mul_sum]
        rfl
      _ = (N / W) * W := rfl
      _ ≤ N := Nat.div_mul_le_self N W
  have hN_lt_two : N ≤ 2 * W * Δr := by
    have hmod : N % W < W := Nat.mod_lt N hW_pos
    have hdiv : W * Δr + N % W = N := Nat.div_add_mod N W
    nlinarith
  let E0Nat : ℕ → Finset ℕ := fun s ↦ Finset.Ioc (u s) (u s + Δ s)
  let E0 : Fin r → Set (ZMod N) := fun s ↦ (Nat.cast : ℕ → ZMod N) '' (E0Nat s.1 : Set ℕ)
  have hE0Nat_sub : ∀ s : Fin r, (E0Nat s.1 : Set ℕ) ⊆ Set.Ioc 0 N := by
    intro s x hx
    simp only [Finset.mem_coe, Finset.mem_Ioc, E0Nat] at hx
    have hus : u s.1 + Δ s.1 ≤ N := by
      calc
        u s.1 + Δ s.1 = u (s.1 + 1) := (hu_succ s.1).symm
        _ ≤ u r := hu_mono s.2
        _ ≤ N := hur
    exact ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hx.1, hx.2.trans hus⟩
  have hE0_card : ∀ s : Fin r, (E0 s).ncard = Δ s.1 := by
    intro s
    rw [Set.InjOn.ncard_image ((injOn_natCast_Ioc N).mono (hE0Nat_sub s)),
      Set.ncard_coe_finset, Nat.card_Ioc]
    omega
  have hE0_disj : Set.PairwiseDisjoint Set.univ E0 := by
    intro s₁ _ s₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro z ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hcast⟩
    have hEq : x₁ = x₂ := injOn_natCast_Ioc N (hE0Nat_sub s₁ hx₁) (hE0Nat_sub s₂ hx₂) hcast.symm
    simp only [Finset.mem_coe, Finset.mem_Ioc, E0Nat] at hx₁ hx₂
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hu12 : u s₁.1 + Δ s₁.1 ≤ u s₂.1 := by
        rw [← hu_succ s₁.1]
        exact hu_mono hlt
      omega
    · have hu21 : u s₂.1 + Δ s₂.1 ≤ u s₁.1 := by
        rw [← hu_succ s₂.1]
        exact hu_mono hlt
      omega
  let last : Fin r := ⟨r - 1, by omega⟩
  let E : Fin r → Set (ZMod N) := fun i ↦
    if i = last then E0 i ∪ (Set.univ \ ⋃ j : Fin r, E0 j) else E0 i
  have hE0_sub_E : ∀ i : Fin r, E0 i ⊆ E i := by
    intro i
    dsimp [E]
    split_ifs
    · exact Set.subset_union_left
    · exact Set.Subset.rfl
  refine ⟨E, ?_, ?_, ?_⟩
  · intro i _ j _ hij
    dsimp only [Function.onFun, E]
    split_ifs with hi hj hj
    · exact (hij (hi.trans hj.symm)).elim
    · refine Disjoint.union_left (hE0_disj (Set.mem_univ i) (Set.mem_univ j) hij) ?_
      exact Set.disjoint_sdiff_left.mono_right (Set.subset_iUnion E0 j)
    · refine Disjoint.union_right (hE0_disj (Set.mem_univ i) (Set.mem_univ j) hij) ?_
      exact Set.disjoint_sdiff_right.mono_left (Set.subset_iUnion E0 i)
    · exact hE0_disj (Set.mem_univ i) (Set.mem_univ j) hij
  · apply Set.eq_univ_of_forall
    intro x
    by_cases hx : x ∈ ⋃ j : Fin r, E0 j
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨j, hE0_sub_E j hj⟩
    · refine Set.mem_iUnion.mpr ⟨last, ?_⟩
      dsimp [E]
      rw [ite_eq_left rfl]
      exact Or.inr ⟨Set.mem_univ x, hx⟩
  · intro F hF
    obtain ⟨m, hm⟩ := pigeonhole_covering ht F hF
    rw [Nat.card_zmod] at hm
    set β : ℝ := (1 : ℝ) / (t : ℝ)
    have htR : (0 : ℝ) < (t : ℝ) := by positivity
    have hβ_pos : 0 < β := by positivity
    have h0_exists : ∃ h₀ : ZMod N,
        β * (Δ 0 : ℝ) ≤ (((fun x ↦ x + h₀) '' F m ∩ E0 ⟨0, by omega⟩).ncard : ℝ) := by
      have hsum := sum_ncard_translate_inter N (F m) (E0 ⟨0, by omega⟩)
      have hexists : ∃ h₀ : ZMod N,
          (E0 ⟨0, by omega⟩).ncard * (F m).ncard ≤
            (((fun x ↦ x + h₀) '' F m ∩ E0 ⟨0, by omega⟩).ncard) * N := by
        by_contra! hlt
        have hlt_sum :
            (∑ h : ZMod N, (((fun x ↦ x + h) '' F m ∩ E0 ⟨0, by omega⟩).ncard) * N) <
              ∑ _h : ZMod N, (E0 ⟨0, by omega⟩).ncard * (F m).ncard :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun h _ ↦ hlt h)
        rw [← Finset.sum_mul, hsum, Finset.sum_const, Finset.card_univ, ZMod.card,
          smul_eq_mul, Nat.mul_comm] at hlt_sum
        exact lt_irrefl _ hlt_sum
      obtain ⟨h₀, hh₀⟩ := hexists
      refine ⟨h₀, ?_⟩
      rw [hE0_card ⟨0, by omega⟩] at hh₀
      have hmul_nat : Δ 0 * N ≤ t * (((fun x ↦ x + h₀) '' F m ∩ E0 ⟨0, by omega⟩).ncard * N) := by
        calc
          Δ 0 * N ≤ Δ 0 * (t * (F m).ncard) := Nat.mul_le_mul_left (Δ 0) hm
          _ = t * (Δ 0 * (F m).ncard) := by ring
          _ ≤ t * (((fun x ↦ x + h₀) '' F m ∩ E0 ⟨0, by omega⟩).ncard * N) :=
            Nat.mul_le_mul_left t hh₀
      have h_nat : Δ 0 ≤ t * (((fun x ↦ x + h₀) '' F m ∩ E0 ⟨0, by omega⟩).ncard) := by
        rw [← mul_assoc] at hmul_nat
        exact Nat.le_of_mul_le_mul_right hmul_nat hN_pos
      have h_real :
          (Δ 0 : ℝ) ≤ (t : ℝ) * (((fun x ↦ x + h₀) '' F m ∩ E0 ⟨0, by omega⟩).ncard : ℝ) := by
        exact_mod_cast h_nat
      rw [show β * (Δ 0 : ℝ) = (Δ 0 : ℝ) / (t : ℝ) by dsimp only [β]; ring]
      exact (div_le_iff₀' htR).mpr h_real
    obtain ⟨h₀, hh₀⟩ := h0_exists
    have hstep : ∀ (s : ℕ) (hs : s + 1 < r) (H : ZMod N),
        (β / (2 : ℝ) ^ s) * (Δ s : ℝ) ≤
          (((fun x ↦ x + H) '' F m ∩ E0 ⟨s, by omega⟩).ncard : ℝ) →
        ∃ d : ℕ, d ≤ Δ s ∧
          (β / (2 : ℝ) ^ (s + 1)) * (Δ (s + 1) : ℝ) ≤
            (((fun x ↦ x + (H + (d : ZMod N))) '' F m ∩ E0 ⟨s + 1, hs⟩).ncard : ℝ) ∧
          (β / (2 : ℝ) ^ (s + 2)) * (Δ s : ℝ) ≤
            (((fun x ↦ x + (H + (d : ZMod N))) '' F m ∩ E0 ⟨s, by omega⟩).ncard : ℝ) := by
      intro s hs H hH
      set A : Set (ZMod N) := (fun x ↦ x + H) '' F m
      have hk_pos : 1 ≤ k := by omega
      let INat : Fin k → Finset ℕ := fun j ↦
        Finset.Ioc (u s + j.1 * Δ (s + 1)) (u s + (j.1 + 1) * Δ (s + 1))
      let I : Fin k → Set (ZMod N) := fun j ↦ (Nat.cast : ℕ → ZMod N) '' (INat j : Set ℕ)
      have hINat_sub : ∀ j : Fin k, (INat j : Set ℕ) ⊆ (E0Nat s : Set ℕ) := by
        intro j x hx
        simp only [Finset.mem_coe, Finset.mem_Ioc, INat, E0Nat] at hx ⊢
        have hmul : (j.1 + 1) * Δ (s + 1) ≤ k * Δ (s + 1) := Nat.mul_le_mul_right _ j.2
        rw [← hΔ_step s hs] at hmul
        exact ⟨Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hx.1, hx.2.trans (by omega)⟩
      have hINat_card : ∀ j : Fin k, (INat j).card = Δ (s + 1) := by
        intro j
        rw [Nat.card_Ioc]
        have : (j.1 + 1) * Δ (s + 1) = j.1 * Δ (s + 1) + Δ (s + 1) := by ring
        omega
      have hI_card : ∀ j : Fin k, (I j).ncard = Δ (s + 1) := by
        intro j
        have hinj_j : Set.InjOn (Nat.cast : ℕ → ZMod N) (INat j : Set ℕ) :=
          (injOn_natCast_Ioc N).mono fun x hx ↦ hE0Nat_sub ⟨s, by omega⟩ (hINat_sub j hx)
        rw [Set.InjOn.ncard_image hinj_j, Set.ncard_coe_finset, hINat_card j]
      have hI_disj : Set.PairwiseDisjoint Set.univ I := by
        intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Set.disjoint_left]
        rintro z ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hcast⟩
        have hx₁' := hE0Nat_sub ⟨s, by omega⟩ (hINat_sub j₁ hx₁)
        have hx₂' := hE0Nat_sub ⟨s, by omega⟩ (hINat_sub j₂ hx₂)
        have heq := injOn_natCast_Ioc N hx₁' hx₂' hcast.symm
        simp only [Finset.mem_coe, Finset.mem_Ioc, INat] at hx₁ hx₂
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
        · have : (j₁.1 + 1) * Δ (s + 1) ≤ j₂.1 * Δ (s + 1) := Nat.mul_le_mul_right _ hlt
          omega
        · have : (j₂.1 + 1) * Δ (s + 1) ≤ j₁.1 * Δ (s + 1) := Nat.mul_le_mul_right _ hlt
          omega
      have hI_union : ⋃ j : Fin k, I j = E0 ⟨s, by omega⟩ := by
        apply Set.Subset.antisymm
        · refine Set.iUnion_subset fun j ↦ Set.image_mono (hINat_sub j)
        · rintro z ⟨x, hx, rfl⟩
          simp only [Finset.mem_coe, Finset.mem_Ioc, E0Nat] at hx
          have hΔs1 : 1 ≤ Δ (s + 1) := hΔ_pos (s + 1) hs
          have hxs : 1 ≤ x - u s := by omega
          have hxle : x - u s ≤ k * Δ (s + 1) := by
            rw [← hΔ_step s hs]
            omega
          let jval := (x - u s - 1) / Δ (s + 1)
          have hj_lt : jval < k := by
            rw [Nat.div_lt_iff_lt_mul hΔs1]
            omega
          let j : Fin k := ⟨jval, hj_lt⟩
          refine Set.mem_iUnion.mpr ⟨j, x, ?_, rfl⟩
          simp only [Finset.mem_coe, Finset.mem_Ioc, INat]
          have hdiv : Δ (s + 1) * jval + (x - u s - 1) % Δ (s + 1) = x - u s - 1 :=
            Nat.div_add_mod (x - u s - 1) (Δ (s + 1))
          have hmod := Nat.mod_lt (x - u s - 1) hΔs1
          have hj1 : jval * Δ (s + 1) ≤ x - u s - 1 := by
            rw [mul_comm]
            exact Nat.mul_div_le _ _
          have hj2 : x - u s - 1 < (jval + 1) * Δ (s + 1) := by
            have : (jval + 1) * Δ (s + 1) = Δ (s + 1) * jval + Δ (s + 1) := by ring
            omega
          have hj_val : j.1 = jval := rfl
          rw [hj_val]
          exact ⟨by omega, by omega⟩
      have hAI_disj :
          Set.PairwiseDisjoint ((Finset.univ : Finset (Fin k)) : Set (Fin k))
            (fun j ↦ A ∩ I j) := by
        intro j₁ _ j₂ _ hne
        exact (hI_disj (Set.mem_univ j₁) (Set.mem_univ j₂) hne).mono
          Set.inter_subset_right Set.inter_subset_right
      have hAI_union : A ∩ E0 ⟨s, by omega⟩ = ⋃ j : Fin k, A ∩ I j := by
        rw [← hI_union, Set.inter_iUnion]
      have hsum_AI : (A ∩ E0 ⟨s, by omega⟩).ncard = ∑ j : Fin k, (A ∩ I j).ncard := by
        rw [hAI_union, Set.ncard_iUnion_of_finite (fun _ ↦ Set.toFinite _)
          (fun j₁ j₂ hne ↦ hAI_disj (Finset.mem_univ j₁) (Finset.mem_univ j₂) hne),
          finsum_eq_sum_of_fintype]
      let good : Finset (Fin k) := Finset.univ.filter fun j ↦
        (β / (2 : ℝ) ^ (s + 1)) * (Δ (s + 1) : ℝ) ≤ ((A ∩ I j).ncard : ℝ)
      have hgood_ne : good.Nonempty := by
        by_contra h_empty
        rw [Finset.not_nonempty_iff_eq_empty] at h_empty
        have hbad : ∀ j : Fin k,
            ((A ∩ I j).ncard : ℝ) < (β / (2 : ℝ) ^ (s + 1)) * (Δ (s + 1) : ℝ) := by
          intro j
          have hj_not : j ∉ good := by
            rw [h_empty]
            simp
          simpa [good] using hj_not
        have hsum_lt :
            (∑ j : Fin k, ((A ∩ I j).ncard : ℝ)) <
              ∑ _j : Fin k, (β / (2 : ℝ) ^ (s + 1)) * (Δ (s + 1) : ℝ) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j _ ↦ hbad j)
        have h_lhs : ((A ∩ E0 ⟨s, by omega⟩).ncard : ℝ) =
            ∑ j : Fin k, ((A ∩ I j).ncard : ℝ) := by
          exact_mod_cast hsum_AI
        have h_rhs :
            (∑ _j : Fin k, (β / (2 : ℝ) ^ (s + 1)) * (Δ (s + 1) : ℝ)) =
              (β / (2 : ℝ) ^ (s + 1)) * (Δ s : ℝ) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hΔ_step s hs]
          push_cast
          ring
        rw [← h_lhs, h_rhs] at hsum_lt
        have hhalf : (β / (2 : ℝ) ^ (s + 1)) * (Δ s : ℝ) ≤ (β / (2 : ℝ) ^ s) * (Δ s : ℝ) := by
          have hpow : (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (s + 1) := by
            rw [pow_succ]
            linarith [show (0 : ℝ) < (2 : ℝ) ^ s by positivity]
          have hdiv : β / (2 : ℝ) ^ (s + 1) ≤ β / (2 : ℝ) ^ s :=
            div_le_div_of_nonneg_left hβ_pos.le (by positivity) hpow
          exact mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
        linarith
      let j₀ := good.max' hgood_ne
      have hj₀_mem : j₀ ∈ good := Finset.max'_mem good hgood_ne
      have hj₀_ge : ∀ j ∈ good, j ≤ j₀ := fun j hj ↦ Finset.le_max' good j hj
      let d := (k - j₀.1) * Δ (s + 1)
      have hd_le : d ≤ Δ s := by
        rw [hΔ_step s hs]
        exact Nat.mul_le_mul_right _ (Nat.sub_le k j₀.1)
      have hshift_eq : (fun x ↦ x + (d : ZMod N)) '' I j₀ = E0 ⟨s + 1, hs⟩ := by
        ext z
        simp only [Set.mem_image, Finset.mem_coe, Finset.mem_Ioc, I, INat, E0, E0Nat]
        constructor
        · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
          refine ⟨x + d, ⟨?_, ?_⟩, by push_cast; rfl⟩
          · rw [hu_succ s, hΔ_step s hs]
            have : j₀.1 * Δ (s + 1) + (k - j₀.1) * Δ (s + 1) = k * Δ (s + 1) := by
              rw [← add_mul, Nat.add_sub_cancel' j₀.2.le]
            omega
          · rw [hu_succ s, hΔ_step s hs]
            have : (j₀.1 + 1) * Δ (s + 1) + (k - j₀.1) * Δ (s + 1) =
                k * Δ (s + 1) + Δ (s + 1) := by
              have h1 : j₀.1 + 1 + (k - j₀.1) = k + 1 := by omega
              rw [← add_mul, h1]
              ring
            omega
        · rintro ⟨y, hy, rfl⟩
          have hd_le_us : d ≤ u s + Δ s := hd_le.trans (Nat.le_add_left _ _)
          have hus_eq : u (s + 1) = u s + k * Δ (s + 1) := by
            rw [hu_succ s, hΔ_step s hs]
          refine ⟨((y - d : ℕ) : ZMod N), ⟨y - d, ⟨?_, ?_⟩, rfl⟩, ?_⟩
          · rw [hus_eq] at hy
            have : k * Δ (s + 1) = j₀.1 * Δ (s + 1) + (k - j₀.1) * Δ (s + 1) := by
              rw [← add_mul, Nat.add_sub_cancel' j₀.2.le]
            omega
          · rw [hus_eq] at hy
            have : k * Δ (s + 1) + Δ (s + 1) =
                (j₀.1 + 1) * Δ (s + 1) + (k - j₀.1) * Δ (s + 1) := by
              have h1 : j₀.1 + 1 + (k - j₀.1) = k + 1 := by omega
              rw [← add_mul, h1]
              ring
            omega
          · have hdy : d ≤ y := by
              rw [← hu_succ s] at hd_le_us
              omega
            rw [← Nat.cast_add, Nat.sub_add_cancel hdy]
      have hcomm_add : (fun x ↦ x + (H + (d : ZMod N))) '' F m =
          (fun x ↦ x + (d : ZMod N)) '' A := by
        ext z
        simp only [A, Set.mem_image]
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨x + H, ⟨x, hx, rfl⟩, add_assoc x H (d : ZMod N)⟩
        · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨x, hx, (add_assoc x H (d : ZMod N)).symm⟩
      refine ⟨d, hd_le, ?_, ?_⟩
      · have hinter : ((fun x ↦ x + (H + (d : ZMod N))) '' F m) ∩ E0 ⟨s + 1, hs⟩ =
            (fun x ↦ x + (d : ZMod N)) '' (A ∩ I j₀) := by
          rw [hcomm_add, ← hshift_eq, Set.image_inter (add_left_injective (d : ZMod N))]
        rw [hinter, Set.ncard_image_of_injective _ (add_left_injective (d : ZMod N))]
        simpa [good] using hj₀_mem
      · have hleft_sub : ∀ j : Fin k, j < j₀ →
            (fun x ↦ x + (d : ZMod N)) '' (A ∩ I j) ⊆
              ((fun x ↦ x + (H + (d : ZMod N))) '' F m) ∩ E0 ⟨s, by omega⟩ := by
          intro j hj z hz
          rw [hcomm_add]
          rcases hz with ⟨w, ⟨hwA, hwI⟩, rfl⟩
          refine ⟨⟨w, hwA, rfl⟩, ?_⟩
          rcases hwI with ⟨x, hx, rfl⟩
          simp only [Finset.mem_coe, Finset.mem_Ioc, INat] at hx
          refine ⟨x + d, ?_, by push_cast; rfl⟩
          simp only [Finset.mem_coe, Finset.mem_Ioc, E0Nat]
          have h1 : j.1 + 1 + (k - j₀.1) ≤ k := by
            have : j.1 < j₀.1 := hj
            omega
          have h2 : (j.1 + 1) * Δ (s + 1) + (k - j₀.1) * Δ (s + 1) ≤ Δ s := by
            rw [hΔ_step s hs, ← add_mul]
            exact Nat.mul_le_mul_right _ h1
          exact ⟨by omega, by omega⟩
        have hleft_sum :
            ∑ j ∈ Finset.univ.filter (· < j₀), (A ∩ I j).ncard ≤
              (((fun x ↦ x + (H + (d : ZMod N))) '' F m) ∩ E0 ⟨s, by omega⟩).ncard := by
          have hunion_sub : (⋃ j ∈ Finset.univ.filter (· < j₀),
                (fun x ↦ x + (d : ZMod N)) '' (A ∩ I j)) ⊆
              ((fun x ↦ x + (H + (d : ZMod N))) '' F m) ∩ E0 ⟨s, by omega⟩ :=
            Set.iUnion₂_subset fun j hj ↦ hleft_sub j (Finset.mem_filter.mp hj).2
          have hdisj_img : Set.PairwiseDisjoint (Finset.univ.filter (· < j₀) : Set (Fin k))
              (fun j ↦ (fun x ↦ x + (d : ZMod N)) '' (A ∩ I j)) := by
            intro j₁ _ j₂ _ hne
            dsimp only [Function.onFun]
            rw [Set.disjoint_left]
            rintro z ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hweq⟩
            have hw12 : w₁ = w₂ := add_left_injective (d : ZMod N) hweq.symm
            rw [← hw12] at hw₂
            exact Set.disjoint_left.mp (hAI_disj (Finset.mem_univ j₁) (Finset.mem_univ j₂) hne)
              hw₁ hw₂
          have hbi : (⋃ j ∈ (Finset.univ.filter (· < j₀) : Set (Fin k)),
                (fun x ↦ x + (d : ZMod N)) '' (A ∩ I j)).ncard =
              ∑ j ∈ Finset.univ.filter (· < j₀),
                ((fun x ↦ x + (d : ZMod N)) '' (A ∩ I j)).ncard := by
            rw [Set.Finite.ncard_biUnion (Finset.finite_toSet _) (fun _ _ ↦ Set.toFinite _)
              hdisj_img, finsum_mem_coe_finset]
          calc
            ∑ j ∈ Finset.univ.filter (· < j₀), (A ∩ I j).ncard =
                ∑ j ∈ Finset.univ.filter (· < j₀),
                  ((fun x ↦ x + (d : ZMod N)) '' (A ∩ I j)).ncard := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Set.ncard_image_of_injective _ (add_left_injective (d : ZMod N))]
            _ = (⋃ j ∈ (Finset.univ.filter (· < j₀) : Set (Fin k)),
                  (fun x ↦ x + (d : ZMod N)) '' (A ∩ I j)).ncard := hbi.symm
            _ ≤ (((fun x ↦ x + (H + (d : ZMod N))) '' F m) ∩ E0 ⟨s, by omega⟩).ncard := by
              refine Set.ncard_le_ncard ?_ (Set.toFinite _)
              intro z hz
              rcases Set.mem_iUnion₂.mp hz with ⟨j, hj, hz_img⟩
              exact hleft_sub j (Finset.mem_filter.mp hj).2 hz_img
        have hpart : (A ∩ E0 ⟨s, by omega⟩).ncard =
            (∑ j ∈ Finset.univ.filter (· < j₀), (A ∩ I j).ncard) +
              (A ∩ I j₀).ncard +
              (∑ j ∈ Finset.univ.filter (j₀ < ·), (A ∩ I j).ncard) := by
          rw [hsum_AI]
          have h1 : (Finset.univ : Finset (Fin k)) =
              (Finset.univ.filter (· < j₀) ∪ {j₀}) ∪ Finset.univ.filter (j₀ < ·) := by
            ext j
            simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
              Finset.mem_singleton, true_and, true_iff]
            simpa [or_assoc] using lt_trichotomy j j₀
          have hd1 : Disjoint (Finset.univ.filter (· < j₀)) {j₀} := by
            rw [Finset.disjoint_singleton_right]
            simp
          have hd2 : Disjoint (Finset.univ.filter (· < j₀) ∪ {j₀})
              (Finset.univ.filter (j₀ < ·)) := by
            rw [Finset.disjoint_left]
            intro j hj1 hj2
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
              Finset.mem_univ, true_and] at hj1 hj2
            rcases hj1 with hlt | rfl
            · exact lt_asymm hlt hj2
            · exact lt_irrefl _ hj2
          conv_lhs => rw [h1]
          rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
        have hj₀_le : (A ∩ I j₀).ncard ≤ Δ (s + 1) := by
          calc
            (A ∩ I j₀).ncard ≤ (I j₀).ncard := Set.ncard_inter_le_ncard_right _ _
            _ = Δ (s + 1) := hI_card j₀
        have hright_bound :
            (∑ j ∈ Finset.univ.filter (j₀ < ·), ((A ∩ I j).ncard : ℝ)) ≤
              (β / (2 : ℝ) ^ (s + 1)) * (Δ s : ℝ) := by
          have h_each : ∀ j ∈ Finset.univ.filter (j₀ < ·),
              ((A ∩ I j).ncard : ℝ) ≤ (β / (2 : ℝ) ^ (s + 1)) * (Δ (s + 1) : ℝ) := by
            intro j hj
            have hgt : j₀ < j := (Finset.mem_filter.mp hj).2
            have hnot_good : j ∉ good := fun hg ↦ not_le_of_gt hgt (hj₀_ge j hg)
            have hlt_r : ((A ∩ I j).ncard : ℝ) < (β / (2 : ℝ) ^ (s + 1)) * (Δ (s + 1) : ℝ) := by
              simpa [good] using hnot_good
            exact hlt_r.le
          have hsum_le :
              (∑ j ∈ Finset.univ.filter (j₀ < ·), ((A ∩ I j).ncard : ℝ)) ≤
                ((Finset.univ.filter (j₀ < ·)).card : ℝ) *
                  ((β / (2 : ℝ) ^ (s + 1)) * (Δ (s + 1) : ℝ)) := by
            calc
              (∑ j ∈ Finset.univ.filter (j₀ < ·), ((A ∩ I j).ncard : ℝ)) ≤
                  ∑ _j ∈ Finset.univ.filter (j₀ < ·),
                    (β / (2 : ℝ) ^ (s + 1)) * (Δ (s + 1) : ℝ) :=
                Finset.sum_le_sum h_each
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
          have hcard_le : ((Finset.univ.filter (j₀ < ·)).card : ℝ) ≤ (k : ℝ) := by
            exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
          have hmul_le :
              ((Finset.univ.filter (j₀ < ·)).card : ℝ) *
                  ((β / (2 : ℝ) ^ (s + 1)) * (Δ (s + 1) : ℝ)) ≤
                (k : ℝ) * ((β / (2 : ℝ) ^ (s + 1)) * (Δ (s + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
          have h_eq : (k : ℝ) * ((β / (2 : ℝ) ^ (s + 1)) * (Δ (s + 1) : ℝ)) =
              (β / (2 : ℝ) ^ (s + 1)) * (Δ s : ℝ) := by
            have hΔ_r : (Δ s : ℝ) = (k : ℝ) * (Δ (s + 1) : ℝ) := by exact_mod_cast hΔ_step s hs
            rw [hΔ_r]
            ring
          exact hsum_le.trans (hmul_le.trans_eq h_eq)
        have hΔs1_bound : (Δ (s + 1) : ℝ) ≤ (β / (2 : ℝ) ^ (s + 2)) * (Δ s : ℝ) := by
          have h2_le : 2 ^ (s + 2) ≤ 2 ^ (r + 3) :=
            Nat.pow_le_pow_right (by omega) (by omega)
          have hk_ge : 2 ^ (s + 2) * t ≤ k := by
            have : 2 ^ (s + 2) * t ≤ 2 ^ (r + 3) * t := Nat.mul_le_mul_right t h2_le
            omega
          have h_nat : 2 ^ (s + 2) * t * Δ (s + 1) ≤ Δ s := by
            rw [hΔ_step s hs]
            exact Nat.mul_le_mul_right _ hk_ge
          have h_real : (2 : ℝ) ^ (s + 2) * (t : ℝ) * (Δ (s + 1) : ℝ) ≤ (Δ s : ℝ) := by
            exact_mod_cast h_nat
          have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (s + 2) * (t : ℝ) := by positivity
          have hdiv := (le_div_iff₀' hpos2).mpr h_real
          calc
            (Δ (s + 1) : ℝ) ≤ (Δ s : ℝ) / ((2 : ℝ) ^ (s + 2) * (t : ℝ)) := hdiv
            _ = (β / (2 : ℝ) ^ (s + 2)) * (Δ s : ℝ) := by
              rw [show β = (1 : ℝ) / (t : ℝ) from rfl]
              ring
        have hpartR : ((A ∩ E0 ⟨s, by omega⟩).ncard : ℝ) =
            (∑ j ∈ Finset.univ.filter (· < j₀), ((A ∩ I j).ncard : ℝ)) +
              ((A ∩ I j₀).ncard : ℝ) +
              (∑ j ∈ Finset.univ.filter (j₀ < ·), ((A ∩ I j).ncard : ℝ)) := by
          exact_mod_cast hpart
        have hleftR : (∑ j ∈ Finset.univ.filter (· < j₀), ((A ∩ I j).ncard : ℝ)) ≤
            (((fun x ↦ x + (H + (d : ZMod N))) '' F m ∩ E0 ⟨s, by omega⟩).ncard : ℝ) := by
          exact_mod_cast hleft_sum
        have hj₀_leR : ((A ∩ I j₀).ncard : ℝ) ≤ (Δ (s + 1) : ℝ) := by exact_mod_cast hj₀_le
        have hsub_two : (β / (2 : ℝ) ^ s) * (Δ s : ℝ) - (β / (2 : ℝ) ^ (s + 1)) * (Δ s : ℝ) =
            (β / (2 : ℝ) ^ (s + 1)) * (Δ s : ℝ) := by
          rw [pow_succ]
          ring
        have hsub_four :
            (β / (2 : ℝ) ^ (s + 1)) * (Δ s : ℝ) - (β / (2 : ℝ) ^ (s + 2)) * (Δ s : ℝ) =
              (β / (2 : ℝ) ^ (s + 2)) * (Δ s : ℝ) := by
          rw [pow_succ (2 : ℝ) (s + 1)]
          ring
        linarith
    have hind : ∀ (n : ℕ) (hn : n < r), ∃ d : ℕ → ℕ,
        (∀ i, 1 ≤ i → i ≤ n → d i ≤ Δ (i - 1)) ∧
        (∀ s (hs : s ≤ n), (β / (2 : ℝ) ^ s) * (Δ s : ℝ) ≤
          (((fun x ↦ x + (h₀ + ∑ i ∈ Finset.Icc 1 s, (d i : ZMod N))) '' F m ∩
            E0 ⟨s, hs.trans_lt hn⟩).ncard : ℝ)) ∧
        (∀ s (hs : s < n), (β / (2 : ℝ) ^ (s + 2)) * (Δ s : ℝ) ≤
          (((fun x ↦ x + (h₀ + ∑ i ∈ Finset.Icc 1 (s + 1), (d i : ZMod N))) '' F m ∩
            E0 ⟨s, hs.trans hn⟩).ncard : ℝ)) := by
      intro n hn
      induction n with
      | zero =>
        refine ⟨fun _ ↦ 0, fun i h1 h0 ↦ by omega, fun s hs ↦ ?_, fun s hs ↦ by omega⟩
        obtain rfl : s = 0 := by omega
        simpa using hh₀
      | succ n ih =>
        obtain ⟨d_old, hd_old, h1_old, h2_old⟩ := ih (by omega)
        set Hn : ZMod N := h₀ + ∑ i ∈ Finset.Icc 1 n, (d_old i : ZMod N)
        have hHn := h1_old n le_rfl
        obtain ⟨d_new, hd_new_le, hstep1, hstep2⟩ := hstep n hn Hn hHn
        let d : ℕ → ℕ := Function.update d_old (n + 1) d_new
        have hsum_old : ∀ j ≤ n,
            ∑ i ∈ Finset.Icc 1 j, (d i : ZMod N) =
              ∑ i ∈ Finset.Icc 1 j, (d_old i : ZMod N) := by
          intro j hj
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hi_le : i ≤ j := (Finset.mem_Icc.mp hi).2
          have hi_ne : i ≠ n + 1 := by omega
          simp [d, Function.update_of_ne hi_ne]
        have hsum_succ :
            h₀ + ∑ i ∈ Finset.Icc 1 (n + 1), (d i : ZMod N) = Hn + (d_new : ZMod N) := by
          have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
            ext i
            simp only [Finset.mem_Icc, Finset.mem_insert]
            omega
          have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
          rw [hIcc, Finset.sum_insert hnot, hsum_old n le_rfl]
          have hd_upd : d (n + 1) = d_new := Function.update_self (n + 1) d_new d_old
          rw [hd_upd]
          dsimp [Hn]
          ring
        refine ⟨d, ?_, ?_, ?_⟩
        · intro i hi1 hin
          rcases eq_or_lt_of_le hin with rfl | hlt
          · simpa [d] using hd_new_le
          · have hi_ne : i ≠ n + 1 := by omega
            simpa [d, Function.update_of_ne hi_ne] using hd_old i hi1 (by omega)
        · intro s hs
          rcases eq_or_lt_of_le hs with rfl | hlt
          · rw [hsum_succ]
            exact hstep1
          · rw [hsum_old s (by omega)]
            exact h1_old s (by omega)
        · intro s hs
          rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
          · rw [hsum_old (s + 1) (by omega)]
            exact h2_old s hlt
          · rw [hsum_succ]
            exact hstep2
    obtain ⟨d, hd_le, h1_final, h2_final⟩ := hind (r - 1) (by omega)
    let H : ℕ → ZMod N := fun j ↦ h₀ + ∑ i ∈ Finset.Icc 1 j, (d i : ZMod N)
    let h := H (r - 1)
    refine ⟨m, h, fun i ↦ ?_⟩
    have hE0_bound : (β / (2 : ℝ) ^ (r + 2)) * (Δr : ℝ) ≤
        (((fun x ↦ x + h) '' F m ∩ E0 i).ncard : ℝ) := by
      have hΔ_geR : (Δr : ℝ) ≤ (Δ i.1 : ℝ) := by exact_mod_cast hΔ_ge i.1 i.2
      have hpow_le : ∀ a ≤ r + 2, (β / (2 : ℝ) ^ (r + 2)) * (Δr : ℝ) ≤
          (β / (2 : ℝ) ^ a) * (Δ i.1 : ℝ) := by
        intro a ha
        have hp : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ (r + 2) :=
          pow_le_pow_right₀ (by norm_num) ha
        have hd : β / (2 : ℝ) ^ (r + 2) ≤ β / (2 : ℝ) ^ a :=
          div_le_div_of_nonneg_left hβ_pos.le (by positivity) hp
        exact mul_le_mul hd hΔ_geR (Nat.cast_nonneg _) (by positivity)
      rcases Nat.lt_trichotomy i.1 (r - 1) with hi_lt | hi_eq | hi_gt
      · rcases lt_or_eq_of_le (show i.1 ≤ r - 2 by omega) with hi_lt2 | hi_eq2
        · have hHi1 : (β / (2 : ℝ) ^ (i.1 + 2)) * (Δ i.1 : ℝ) ≤
              (((fun x ↦ x + H (i.1 + 1)) '' F m ∩ E0 i).ncard : ℝ) :=
            h2_final i.1 hi_lt
          set T : ℕ := ∑ j ∈ Finset.Icc (i.1 + 2) (r - 1), d j
          have hh_eq : h = H (i.1 + 1) + (T : ZMod N) := by
            have hIcc_split : Finset.Icc 1 (r - 1) =
                Finset.Icc 1 (i.1 + 1) ∪ Finset.Icc (i.1 + 2) (r - 1) := by
              ext j
              simp only [Finset.mem_Icc, Finset.mem_union]
              omega
            have hIcc_disj : Disjoint (Finset.Icc 1 (i.1 + 1)) (Finset.Icc (i.1 + 2) (r - 1)) := by
              rw [Finset.disjoint_left]
              intro j hj1 hj2
              simp only [Finset.mem_Icc] at hj1 hj2
              omega
            simp only [h, H, hIcc_split, Finset.sum_union hIcc_disj, T, Nat.cast_sum]
            ring
          have hdrop : (((fun x ↦ x + H (i.1 + 1)) '' F m ∩ E0 i).ncard : ℝ) ≤
              (((fun x ↦ x + h) '' F m ∩ E0 i).ncard : ℝ) + (T : ℝ) := by
            have hu_le : u i.1 + Δ i.1 ≤ N := by
              rw [← hu_succ i.1]
              exact (hu_mono i.2).trans hur
            rw [hh_eq]
            exact_mod_cast shift_drop_Ioc hu_le (F m) (E0 i) rfl (H (i.1 + 1))
          have hT_le : (T : ℝ) ≤ (β / (2 : ℝ) ^ (i.1 + 3)) * (Δ i.1 : ℝ) := by
            have hT_sum : T ≤ ∑ m' ∈ Finset.Ico (i.1 + 1) (r - 1), Δ m' := by
              calc
                T = ∑ j ∈ Finset.Icc (i.1 + 2) (r - 1), d j := rfl
                _ ≤ ∑ j ∈ Finset.Icc (i.1 + 2) (r - 1), Δ (j - 1) := by
                  refine Finset.sum_le_sum fun j hj ↦ ?_
                  simp only [Finset.mem_Icc] at hj
                  exact hd_le j (by omega) hj.2
                _ = ∑ m' ∈ Finset.Ico (i.1 + 1) (r - 1), Δ m' := by
                  refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
                  · intro j hj
                    simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢
                    omega
                  · intro j₁ hj₁ j₂ hj₂ heq
                    simp only [Finset.mem_Icc] at hj₁ hj₂
                    omega
                  · intro m' hm'
                    simp only [Finset.mem_Ico] at hm'
                    exact ⟨m' + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
                  · intro _ _
                    rfl
            have htele : ∀ b' : ℕ, i.1 + 1 ≤ b' → b' ≤ r - 1 →
                (k - 1) * (∑ m' ∈ Finset.Ico (i.1 + 1) b', Δ m') + Δ (b' - 1) ≤ Δ i.1 := by
              intro b' hb1 hb2
              induction b' with
              | zero => omega
              | succ b' ihb =>
                rcases eq_or_lt_of_le hb1 with heq | hlt
                · have hIco_emp : Finset.Ico (i.1 + 1) (b' + 1) = ∅ := by
                    rw [Finset.Ico_eq_empty_iff]
                    omega
                  rw [hIco_emp, Finset.sum_empty, mul_zero, zero_add]
                  have : b' = i.1 := by omega
                  simp [this]
                · have hIco : Finset.Ico (i.1 + 1) (b' + 1) =
                      insert b' (Finset.Ico (i.1 + 1) b') := by
                    ext x
                    simp only [Finset.mem_Ico, Finset.mem_insert]
                    omega
                  have hnot : b' ∉ Finset.Ico (i.1 + 1) b' := by simp
                  rw [hIco, Finset.sum_insert hnot, mul_add]
                  have hstep_b : (k - 1) * Δ b' + Δ b' = Δ (b' - 1) := by
                    have hkm : (k - 1) * Δ b' + Δ b' = k * Δ b' := by
                      have hk1 : 1 ≤ k := by omega
                      zify [hk1]
                      ring
                    have hb_pos : 1 ≤ b' := by omega
                    have h_step : Δ (b' - 1) = k * Δ b' := by
                      have h1 := hΔ_step (b' - 1) (by omega)
                      rwa [Nat.sub_add_cancel hb_pos] at h1
                    rw [hkm, h_step]
                  have ih_prev := ihb (by omega) (by omega)
                  have hsub1 : b' + 1 - 1 = b' := by omega
                  rw [hsub1]
                  linarith
            have hT_nat : (2 ^ (r + 3) * t) * T ≤ Δ i.1 := by
              have h1 := htele (r - 1) (by omega) le_rfl
              have hk1 : k - 1 = 2 ^ (r + 3) * t := by omega
              rw [hk1] at h1
              calc
                (2 ^ (r + 3) * t) * T ≤
                    (2 ^ (r + 3) * t) * ∑ m' ∈ Finset.Ico (i.1 + 1) (r - 1), Δ m' :=
                  Nat.mul_le_mul_left _ hT_sum
                _ ≤ Δ i.1 := by omega
            have hT_real : ((2 : ℝ) ^ (r + 3) * (t : ℝ)) * (T : ℝ) ≤ (Δ i.1 : ℝ) := by
              exact_mod_cast hT_nat
            have hpos_r : (0 : ℝ) < (2 : ℝ) ^ (r + 3) * (t : ℝ) := by positivity
            have hT_div : (T : ℝ) ≤ (β / (2 : ℝ) ^ (r + 3)) * (Δ i.1 : ℝ) := by
              calc
                (T : ℝ) ≤ (Δ i.1 : ℝ) / ((2 : ℝ) ^ (r + 3) * (t : ℝ)) :=
                  (le_div_iff₀' hpos_r).mpr hT_real
                _ = (β / (2 : ℝ) ^ (r + 3)) * (Δ i.1 : ℝ) := by
                  rw [show β = (1 : ℝ) / (t : ℝ) from rfl]
                  ring
            have hpow_r : (2 : ℝ) ^ (i.1 + 3) ≤ (2 : ℝ) ^ (r + 3) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have hdiv_r : β / (2 : ℝ) ^ (r + 3) ≤ β / (2 : ℝ) ^ (i.1 + 3) :=
              div_le_div_of_nonneg_left hβ_pos.le (by positivity) hpow_r
            exact hT_div.trans (mul_le_mul_of_nonneg_right hdiv_r (Nat.cast_nonneg _))
          have hdiff : (β / (2 : ℝ) ^ (i.1 + 2)) * (Δ i.1 : ℝ) -
              (β / (2 : ℝ) ^ (i.1 + 3)) * (Δ i.1 : ℝ) =
              (β / (2 : ℝ) ^ (i.1 + 3)) * (Δ i.1 : ℝ) := by
            rw [pow_succ (2 : ℝ) (i.1 + 2)]
            ring
          have hfin : (β / (2 : ℝ) ^ (i.1 + 3)) * (Δ i.1 : ℝ) ≤
              (((fun x ↦ x + h) '' F m ∩ E0 i).ncard : ℝ) := by
            linarith
          exact (hpow_le (i.1 + 3) (by omega)).trans hfin
        · have hi1 : i.1 + 1 = r - 1 := by omega
          have hh_eq : h = h₀ + ∑ j ∈ Finset.Icc 1 (i.1 + 1), (d j : ZMod N) := by
            simp [h, H, hi1]
          have hHi1 := h2_final i.1 hi_lt
          rw [← hh_eq] at hHi1
          exact (hpow_le (i.1 + 2) (by omega)).trans hHi1
      · have hh_eq : h = h₀ + ∑ j ∈ Finset.Icc 1 i.1, (d j : ZMod N) := by
          simp [h, H, hi_eq]
        have hHi := h1_final i.1 (by omega)
        rw [← hh_eq] at hHi
        exact (hpow_le i.1 (by omega)).trans hHi
      · omega
    have hE_le : (((fun x ↦ x + h) '' F m ∩ E0 i).ncard : ℝ) ≤
        (((fun x ↦ x + h) '' F m ∩ E i).ncard : ℝ) := by
      exact_mod_cast Set.ncard_le_ncard
        (Set.inter_subset_inter_right _ (hE0_sub_E i))
    have hN_le_twoR : (N : ℝ) ≤ 2 * (W : ℝ) * (Δr : ℝ) := by exact_mod_cast hN_lt_two
    have hW_posR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW_pos
    have hΔr_ge : (N : ℝ) / (2 * (W : ℝ)) ≤ (Δr : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have halpha_le : cyclicAlpha r t * (N : ℝ) ≤ (β / (2 : ℝ) ^ (r + 2)) * (Δr : ℝ) := by
      calc
        cyclicAlpha r t * (N : ℝ) =
            (β / (2 : ℝ) ^ (r + 2)) * ((N : ℝ) / (2 * (W : ℝ))) := by
          rw [cyclicAlpha_def, show W = cyclicN0 r t from rfl,
            show β = (1 : ℝ) / (t : ℝ) from rfl, pow_succ (2 : ℝ) (r + 2)]
          ring
        _ ≤ (β / (2 : ℝ) ^ (r + 2)) * (Δr : ℝ) :=
          mul_le_mul_of_nonneg_left hΔr_ge (by positivity)
    exact halpha_le.trans (hE0_bound.trans hE_le)

/-- Quantitative Raimi partition theorem for `ZMod N`: for `r, t ≥ 1` and `N ≥ cyclicN0 r t`,
there exists a partition of `ZMod N` into `r` parts such that every `t`-covering has a
color class whose translate meets every part in at least `cyclicAlpha r t * N` elements. -/
theorem thm3_1_zmod {r t N : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (hN : cyclicN0 r t ≤ N) :
    ∃ E : Fin r → Set (ZMod N), Set.PairwiseDisjoint Set.univ E ∧ ⋃ i, E i = Set.univ ∧
      ∀ F : Fin t → Set (ZMod N), ⋃ j, F j = Set.univ →
        ∃ m : Fin t, ∃ h : ZMod N, ∀ i : Fin r,
          (((fun x ↦ x + h) '' F m ∩ E i).ncard : ℝ) ≥ cyclicAlpha r t * (N : ℝ) := by
  rcases eq_or_lt_of_le hr with rfl | hr2
  · have hN1 : 1 ≤ N := (one_le_cyclicN0 le_rfl).trans hN
    have : NeZero N := ⟨by omega⟩
    refine ⟨fun _ ↦ Set.univ, ?_, ?_, ?_⟩
    · intro i _ j _ hij
      exact (hij (Subsingleton.elim i j)).elim
    · exact Set.iUnion_const Set.univ
    · intro F hF
      obtain ⟨m, hm⟩ := pigeonhole_covering ht F hF
      refine ⟨m, 0, fun i ↦ ?_⟩
      simp only [add_zero, Set.image_id', Set.inter_univ]
      rw [Nat.card_zmod] at hm
      have hmR : (N : ℝ) ≤ (t : ℝ) * ((F m).ncard : ℝ) := by exact_mod_cast hm
      have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
      have hN_div : (N : ℝ) / (t : ℝ) ≤ ((F m).ncard : ℝ) := (div_le_iff₀' htR).mpr hmR
      have hW1 : cyclicN0 1 t = 1 := by simp [cyclicN0_def]
      have halpha : cyclicAlpha 1 t * (N : ℝ) ≤ (N : ℝ) / (t : ℝ) := by
        rw [cyclicAlpha_def, hW1, Nat.cast_one]
        have h16 : (t : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ (1 + 3) * (1 : ℝ) := by
          norm_num
          linarith
        have hinv : (1 : ℝ) / ((t : ℝ) * (2 : ℝ) ^ (1 + 3) * (1 : ℝ)) ≤ (1 : ℝ) / (t : ℝ) :=
          div_le_div_of_nonneg_left zero_le_one htR h16
        calc
          1 / ((t : ℝ) * (2 : ℝ) ^ (1 + 3) * 1) * (N : ℝ) ≤ (1 / (t : ℝ)) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg N)
          _ = (N : ℝ) / (t : ℝ) := by ring
      exact halpha.trans hN_div
  · exact thm3_1_zmod_r_ge_two hr2 ht hN

private lemma transport_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) {r t : ℕ} {c : ℝ}
    (hG : ∃ E : Fin r → Set G, Set.PairwiseDisjoint Set.univ E ∧ ⋃ i, E i = Set.univ ∧
      ∀ F : Fin t → Set G, ⋃ j, F j = Set.univ →
        ∃ m : Fin t, ∃ h : G, ∀ i : Fin r,
          (((fun x ↦ x + h) '' F m ∩ E i).ncard : ℝ) ≥ c * (Nat.card G : ℝ)) :
    ∃ E : Fin r → Set H, Set.PairwiseDisjoint Set.univ E ∧ ⋃ i, E i = Set.univ ∧
      ∀ F : Fin t → Set H, ⋃ j, F j = Set.univ →
        ∃ m : Fin t, ∃ h : H, ∀ i : Fin r,
          (((fun x ↦ x + h) '' F m ∩ E i).ncard : ℝ) ≥ c * (Nat.card H : ℝ) := by
  obtain ⟨E, hE_disj, hE_univ, hE_prop⟩ := hG
  refine ⟨fun i ↦ e.symm ⁻¹' E i, ?_, ?_, ?_⟩
  · intro i _ j _ hij
    exact (hE_disj (Set.mem_univ i) (Set.mem_univ j) hij).preimage e.symm
  · rw [← Set.preimage_iUnion, hE_univ, Set.preimage_univ]
  · intro F hF
    have hF' : ⋃ j, (e ⁻¹' F j) = Set.univ := by
      rw [← Set.preimage_iUnion, hF, Set.preimage_univ]
    obtain ⟨m, h₀, hm⟩ := hE_prop (fun j ↦ e ⁻¹' F j) hF'
    refine ⟨m, e h₀, fun i ↦ ?_⟩
    have h_img : e '' ((fun x ↦ x + h₀) '' (e ⁻¹' F m) ∩ E i) =
        (fun y ↦ y + e h₀) '' F m ∩ (e.symm ⁻¹' E i) := by
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨z, ⟨⟨x, hx, rfl⟩, hzE⟩, rfl⟩
        exact ⟨⟨e x, hx, (map_add e x h₀).symm⟩, by simpa using hzE⟩
      · rintro ⟨⟨w, hwF, hw_eq⟩, hyE⟩
        refine ⟨e.symm y, ⟨⟨e.symm w, by simpa using hwF, ?_⟩, hyE⟩, e.apply_symm_apply y⟩
        rw [← e.symm_apply_apply h₀, ← map_add, hw_eq]
    have hcard_eq : ((fun x ↦ x + h₀) '' (e ⁻¹' F m) ∩ E i).ncard =
        ((fun y ↦ y + e h₀) '' F m ∩ (e.symm ⁻¹' E i)).ncard := by
      rw [← h_img, Set.ncard_image_of_injective _ e.injective]
    have hnat_card : Nat.card H = Nat.card G := Nat.card_congr e.symm.toEquiv
    rw [hnat_card, ← hcard_eq]
    exact hm i

/-- Quantitative Raimi partition theorem for any cyclic additive group `G` of order at least
`cyclicN0 r t` (note `1 ≤ r` and `cyclicN0 r t ≤ Nat.card G` imply `G` is finite). -/
theorem thm3_1_cyclic {G : Type*} [AddCommGroup G] [hcyc : IsAddCyclic G]
    {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (hN : cyclicN0 r t ≤ Nat.card G) :
    ∃ E : Fin r → Set G, Set.PairwiseDisjoint Set.univ E ∧ ⋃ i, E i = Set.univ ∧
      ∀ F : Fin t → Set G, ⋃ j, F j = Set.univ →
        ∃ m : Fin t, ∃ h : G, ∀ i : Fin r,
          (((fun x ↦ x + h) '' F m ∩ E i).ncard : ℝ) ≥ cyclicAlpha r t * (Nat.card G : ℝ) := by
  have hpos : 1 ≤ Nat.card G := (one_le_cyclicN0 hr).trans hN
  have : NeZero (Nat.card G) := ⟨by omega⟩
  let e : ZMod (Nat.card G) ≃+ G := zmodAddCyclicAddEquiv hcyc
  refine transport_addEquiv e ?_
  have hz := thm3_1_zmod hr ht hN
  simpa only [Nat.card_zmod] using hz

/-! ### General finite abelian groups -/

private lemma thm3_1_zmod_prod (G' : Type*) [AddCommGroup G'] [Finite G']
    {r t N : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) (hN : cyclicN0 r t ≤ N) :
    ∃ E : Fin r → Set (ZMod N × G'),
      Set.PairwiseDisjoint Set.univ E ∧ ⋃ i, E i = Set.univ ∧
        ∀ F : Fin t → Set (ZMod N × G'), ⋃ j, F j = Set.univ →
          ∃ m : Fin t, ∃ h : ZMod N × G', ∀ i : Fin r,
            (((fun x ↦ x + h) '' F m ∩ E i).ncard : ℝ) ≥
              (cyclicAlpha r t / (t : ℝ)) * (Nat.card (ZMod N × G') : ℝ) := by
  classical
  have hN_pos : 1 ≤ N := (one_le_cyclicN0 hr).trans hN
  have : NeZero N := ⟨by omega⟩
  obtain ⟨E₀, hE₀_disj, hE₀_univ, hE₀_prop⟩ := thm3_1_zmod hr ht hN
  refine ⟨fun i ↦ Prod.fst ⁻¹' E₀ i, ?_, ?_, ?_⟩
  · intro i _ j _ hij
    exact (hE₀_disj (Set.mem_univ i) (Set.mem_univ j) hij).preimage Prod.fst
  · rw [← Set.preimage_iUnion, hE₀_univ, Set.preimage_univ]
  · intro F hF
    let A : Fin t → ZMod N → Set G' := fun j x ↦ {y : G' | (x, y) ∈ F j}
    have hA_cov : ∀ x : ZMod N, ⋃ j : Fin t, A j x = Set.univ := by
      intro x
      apply Set.eq_univ_of_forall
      intro y
      have hxy := Set.mem_iUnion.mp (hF ▸ Set.mem_univ (x, y))
      obtain ⟨j, hj⟩ := hxy
      exact Set.mem_iUnion.mpr ⟨j, hj⟩
    have hc_exists : ∀ x : ZMod N, ∃ j : Fin t, Nat.card G' ≤ t * (A j x).ncard :=
      fun x ↦ pigeonhole_covering ht (fun j ↦ A j x) (hA_cov x)
    let c : ZMod N → Fin t := fun x ↦ Classical.choose (hc_exists x)
    have hc_spec : ∀ x : ZMod N, Nat.card G' ≤ t * (A (c x) x).ncard :=
      fun x ↦ Classical.choose_spec (hc_exists x)
    let C : Fin t → Set (ZMod N) := fun j ↦ {x : ZMod N | c x = j}
    have hC_cov : ⋃ j : Fin t, C j = Set.univ := by
      apply Set.eq_univ_of_forall
      intro x
      exact Set.mem_iUnion.mpr ⟨c x, rfl⟩
    obtain ⟨m, h₁, hm⟩ := hE₀_prop C hC_cov
    refine ⟨m, (h₁, 0), fun i ↦ ?_⟩
    set S : Set (ZMod N) := (fun x ↦ x + h₁) '' C m ∩ E₀ i
    set T : Set (ZMod N × G') := (fun p ↦ p + (h₁, 0)) '' F m ∩ Prod.fst ⁻¹' E₀ i
    let Dom := Σ x : S, ↑(A m (x.1 - h₁))
    let f : Dom → T := fun p ↦ ⟨(p.1.1, p.2.1), by
      refine ⟨?_, p.1.2.2⟩
      refine ⟨(p.1.1 - h₁, p.2.1), p.2.2, ?_⟩
      ext <;> simp⟩
    have hf_inj : Function.Injective f := by
      rintro ⟨⟨x₁, hx₁⟩, ⟨y₁, hy₁⟩⟩ ⟨⟨x₂, hx₂⟩, ⟨y₂, hy₂⟩⟩ heq
      dsimp only [f] at heq
      have hprod : (x₁, y₁) = (x₂, y₂) := congrArg Subtype.val heq
      rcases Prod.ext_iff.mp hprod with ⟨rfl, rfl⟩
      rfl
    have hDom_le : Nat.card Dom ≤ T.ncard := by
      rw [← Nat.card_coe_set_eq T]
      exact Nat.card_le_card_of_injective f hf_inj
    have hDom_card : Nat.card Dom = ∑ x : S, (A m (x.1 - h₁)).ncard := by
      let _ := fun x : S ↦ Fintype.ofFinite (A m (x.1 - h₁))
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    have hmul_card : S.ncard * Nat.card G' ≤ t * T.ncard := by
      calc
        S.ncard * Nat.card G' = ∑ _x : S, Nat.card G' := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
            ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        _ ≤ ∑ x : S, t * (A m (x.1 - h₁)).ncard := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          have hx_cm : x.1 - h₁ ∈ C m := by
            rcases x.2.1 with ⟨z, hz, hz_eq⟩
            simpa [← hz_eq] using hz
          have hcm : c (x.1 - h₁) = m := hx_cm
          simpa [hcm] using hc_spec (x.1 - h₁)
        _ = t * Nat.card Dom := by
          rw [hDom_card, ← Finset.mul_sum]
        _ ≤ t * T.ncard := Nat.mul_le_mul_left t hDom_le
    have hmulR : (S.ncard : ℝ) * (Nat.card G' : ℝ) ≤ (t : ℝ) * (T.ncard : ℝ) := by
      exact_mod_cast hmul_card
    have hS_ge : cyclicAlpha r t * (N : ℝ) ≤ (S.ncard : ℝ) := hm i
    have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have hprod_ge : cyclicAlpha r t * (N : ℝ) * (Nat.card G' : ℝ) ≤ (t : ℝ) * (T.ncard : ℝ) :=
      (mul_le_mul_of_nonneg_right hS_ge (Nat.cast_nonneg _)).trans hmulR
    have hcard_prod : Nat.card (ZMod N × G') = N * Nat.card G' := by
      rw [Nat.card_prod, Nat.card_zmod]
    have hdiv := (div_le_iff₀' htR).mpr hprod_ge
    rw [hcard_prod]
    push_cast
    calc
      cyclicAlpha r t / (t : ℝ) * ((N : ℝ) * (Nat.card G' : ℝ)) =
          cyclicAlpha r t * (N : ℝ) * (Nat.card G' : ℝ) / (t : ℝ) := by ring
      _ ≤ (T.ncard : ℝ) := hdiv

/-- Quantitative Raimi partition theorem for any finite additive abelian group `G`
of exponent at least `cyclicN0 r t`, with density constant `cyclicAlpha r t / t`. -/
theorem thm3_1_abelian {G : Type*} [AddCommGroup G] [Finite G] {r t : ℕ}
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hexp : cyclicN0 r t ≤ AddMonoid.exponent G) :
    ∃ E : Fin r → Set G, Set.PairwiseDisjoint Set.univ E ∧ ⋃ i, E i = Set.univ ∧
      ∀ F : Fin t → Set G, ⋃ j, F j = Set.univ →
        ∃ m : Fin t, ∃ h : G, ∀ i : Fin r,
          (((fun x ↦ x + h) '' F m ∩ E i).ncard : ℝ) ≥
            (cyclicAlpha r t / (t : ℝ)) * (Nat.card G : ℝ) := by
  obtain ⟨G', _, _, ⟨φ⟩⟩ := equiv_zmod_exponent_prod (G := G)
  exact transport_addEquiv φ.symm (thm3_1_zmod_prod G' hr ht hexp)

/-! ### Multiplicative analogues and full bundled theorem -/

private lemma transport_additive_to_mul {G : Type*} [CommGroup G] {r t : ℕ} {c : ℝ}
    (hAdd : ∃ E : Fin r → Set (Additive G),
      Set.PairwiseDisjoint Set.univ E ∧ ⋃ i, E i = Set.univ ∧
        ∀ F : Fin t → Set (Additive G), ⋃ j, F j = Set.univ →
          ∃ m : Fin t, ∃ h : Additive G, ∀ i : Fin r,
            (((fun x ↦ x + h) '' F m ∩ E i).ncard : ℝ) ≥ c * (Nat.card (Additive G) : ℝ)) :
    ∃ E : Fin r → Set G, Set.PairwiseDisjoint Set.univ E ∧ ⋃ i, E i = Set.univ ∧
      ∀ F : Fin t → Set G, ⋃ j, F j = Set.univ →
        ∃ m : Fin t, ∃ h : G, ∀ i : Fin r,
          (((fun x ↦ x * h) '' F m ∩ E i).ncard : ℝ) ≥ c * (Nat.card G : ℝ) := by
  obtain ⟨E, hE_disj, hE_univ, hE_prop⟩ := hAdd
  refine ⟨fun i ↦ Additive.ofMul ⁻¹' E i, ?_, ?_, ?_⟩
  · intro i _ j _ hij
    exact (hE_disj (Set.mem_univ i) (Set.mem_univ j) hij).preimage Additive.ofMul
  · rw [← Set.preimage_iUnion, hE_univ, Set.preimage_univ]
  · intro F hF
    have hF' : ⋃ j, (Additive.toMul ⁻¹' F j) = Set.univ := by
      rw [← Set.preimage_iUnion, hF, Set.preimage_univ]
    obtain ⟨m, h₀, hm⟩ := hE_prop (fun j ↦ Additive.toMul ⁻¹' F j) hF'
    refine ⟨m, Additive.toMul h₀, fun i ↦ ?_⟩
    have h_img : Additive.ofMul '' ((fun x ↦ x * Additive.toMul h₀) '' F m ∩
        (Additive.ofMul ⁻¹' E i)) = (fun y ↦ y + h₀) '' (Additive.toMul ⁻¹' F m) ∩ E i := by
      ext y
      simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · rintro ⟨z, ⟨⟨x, hx, rfl⟩, hzE⟩, rfl⟩
        exact ⟨⟨Additive.ofMul x, by simpa using hx, rfl⟩, hzE⟩
      · rintro ⟨⟨w, hwF, rfl⟩, hyE⟩
        exact ⟨Additive.toMul (w + h₀),
          ⟨⟨Additive.toMul w, hwF, rfl⟩, by simpa using hyE⟩, rfl⟩
    have hcard_eq : ((fun x ↦ x * Additive.toMul h₀) '' F m ∩ (Additive.ofMul ⁻¹' E i)).ncard =
        ((fun y ↦ y + h₀) '' (Additive.toMul ⁻¹' F m) ∩ E i).ncard := by
      rw [← h_img, Set.ncard_image_of_injective _ Additive.ofMul.injective]
    have hnat_card : Nat.card (Additive G) = Nat.card G := Nat.card_congr Additive.toMul
    rw [hcard_eq, ← hnat_card]
    exact hm i

/-- Multiplicative analogue of the quantitative Raimi theorem for cyclic groups of order at least
`cyclicN0 r t` (note `1 ≤ r` and `cyclicN0 r t ≤ Nat.card G` imply `G` is finite). -/
theorem thm3_1_mul_cyclic {G : Type*} [CommGroup G] [IsCyclic G] {r t : ℕ}
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hN : cyclicN0 r t ≤ Nat.card G) :
    ∃ E : Fin r → Set G, Set.PairwiseDisjoint Set.univ E ∧ ⋃ i, E i = Set.univ ∧
      ∀ F : Fin t → Set G, ⋃ j, F j = Set.univ →
        ∃ m : Fin t, ∃ h : G, ∀ i : Fin r,
          (((fun x ↦ x * h) '' F m ∩ E i).ncard : ℝ) ≥ cyclicAlpha r t * (Nat.card G : ℝ) := by
  have hcyc : IsAddCyclic (Additive G) := isAddCyclic_additive_iff.mpr inferInstance
  have hcard : cyclicN0 r t ≤ Nat.card (Additive G) := by
    simpa [Nat.card_congr Additive.toMul] using hN
  exact transport_additive_to_mul (thm3_1_cyclic (G := Additive G) hr ht hcard)

/-- Multiplicative analogue of the quantitative Raimi theorem for general finite abelian
groups of exponent at least `cyclicN0 r t`. -/
theorem thm3_1_mul_abelian {G : Type*} [CommGroup G] [Finite G] {r t : ℕ}
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hexp : cyclicN0 r t ≤ Monoid.exponent G) :
    ∃ E : Fin r → Set G, Set.PairwiseDisjoint Set.univ E ∧ ⋃ i, E i = Set.univ ∧
      ∀ F : Fin t → Set G, ⋃ j, F j = Set.univ →
        ∃ m : Fin t, ∃ h : G, ∀ i : Fin r,
          (((fun x ↦ x * h) '' F m ∩ E i).ncard : ℝ) ≥
            (cyclicAlpha r t / (t : ℝ)) * (Nat.card G : ℝ) := by
  have hexp' : cyclicN0 r t ≤ AddMonoid.exponent (Additive G) := by
    simpa [AddMonoid.exponent_additive] using hexp
  exact transport_additive_to_mul (thm3_1_abelian (G := Additive G) hr ht hexp')

/-- Full finite abelian quantitative Raimi theorem: for all `r, t ≥ 1`, there exist
`α > 0`, `α' ≥ α / t`, and `N₀ : ℕ` such that every finite cyclic group of order `≥ N₀`
admits a partition with the `α`-intersection property, and every finite abelian group of
exponent `≥ N₀` admits a partition with the `α'`-intersection property. -/
theorem theorem_3_1.{u} (r t : ℕ) (hr : 1 ≤ r) (ht : 1 ≤ t) :
    ∃ (α α' : ℝ) (N₀ : ℕ), 0 < α ∧ α / (t : ℝ) ≤ α' ∧
      (∀ (G : Type u) [AddCommGroup G] [Finite G] [IsAddCyclic G], N₀ ≤ Nat.card G →
        ∃ E : Fin r → Set G, Set.PairwiseDisjoint Set.univ E ∧ ⋃ i, E i = Set.univ ∧
          ∀ F : Fin t → Set G, ⋃ j, F j = Set.univ →
            ∃ m : Fin t, ∃ h : G, ∀ i : Fin r,
              (((fun x ↦ x + h) '' F m ∩ E i).ncard : ℝ) ≥ α * (Nat.card G : ℝ)) ∧
      (∀ (G : Type u) [AddCommGroup G] [Finite G], N₀ ≤ AddMonoid.exponent G →
        ∃ E : Fin r → Set G, Set.PairwiseDisjoint Set.univ E ∧ ⋃ i, E i = Set.univ ∧
          ∀ F : Fin t → Set G, ⋃ j, F j = Set.univ →
            ∃ m : Fin t, ∃ h : G, ∀ i : Fin r,
              (((fun x ↦ x + h) '' F m ∩ E i).ncard : ℝ) ≥ α' * (Nat.card G : ℝ)) := by
  refine ⟨cyclicAlpha r t, cyclicAlpha r t / (t : ℝ), cyclicN0 r t,
    cyclicAlpha_pos hr ht, le_rfl, ?_, ?_⟩
  · intro G _ _ _ hN
    exact thm3_1_cyclic hr ht hN
  · intro G _ _ hexp
    exact thm3_1_abelian hr ht hexp

/-! ### Intended-domain non-vacuity witness -/

/-- Non-vacuity witness on a genuine non-cyclic finite abelian group:
`ZMod (2 * cyclicN0 2 2) × ZMod 2` is finite, abelian, non-cyclic, has exponent
`2 * cyclicN0 2 2 ≥ cyclicN0 2 2`, and satisfies the conclusion of `thm3_1_abelian`. -/
theorem nonvacuity_thm3_1_noncyclic :
    let G := ZMod (2 * cyclicN0 2 2) × ZMod 2
    ¬ IsAddCyclic G ∧
      cyclicN0 2 2 ≤ AddMonoid.exponent G ∧
      ∃ E : Fin 2 → Set G, Set.PairwiseDisjoint Set.univ E ∧ ⋃ i, E i = Set.univ ∧
        ∀ F : Fin 2 → Set G, ⋃ j, F j = Set.univ →
          ∃ m : Fin 2, ∃ h : G, ∀ i : Fin 2,
            (((fun x ↦ x + h) '' F m ∩ E i).ncard : ℝ) ≥
              (cyclicAlpha 2 2 / (2 : ℝ)) * (Nat.card G : ℝ) := by
  have hN0 : 1 ≤ cyclicN0 2 2 := one_le_cyclicN0 (by omega)
  have : NeZero (2 * cyclicN0 2 2) := ⟨by omega⟩
  have hexp : AddMonoid.exponent (ZMod (2 * cyclicN0 2 2) × ZMod 2) = 2 * cyclicN0 2 2 := by
    rw [AddMonoid.exponent_prod, ZMod.exponent, ZMod.exponent]
    exact Nat.lcm_eq_left (dvd_mul_right 2 (cyclicN0 2 2))
  have hcard : Nat.card (ZMod (2 * cyclicN0 2 2) × ZMod 2) = 4 * cyclicN0 2 2 := by
    rw [Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro hcyc
    have heq := hcyc.exponent_eq_card
    rw [hexp, hcard] at heq
    omega
  · rw [hexp]
    omega
  · exact thm3_1_abelian (G := ZMod (2 * cyclicN0 2 2) × ZMod 2) (by omega) (by omega)
      (by rw [hexp]; omega)

end Papers.arxiv_2511_06650
