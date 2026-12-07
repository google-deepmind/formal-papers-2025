module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Aliabad, A. Taherifar, "An extension
   of $F$-spaces and its applications", arXiv:2509.07830, https://arxiv.org/abs/2509.07830.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07830.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.ContinuousMap.Units

/-!
# Algebraic Background: Minimal Primes, Product Ideals, and $f$-Ring Lattices

This module proves the foundational prime-spectrum, product-ring, and lattice-ordered-ring
results from Sections 2.2 and 4 of A. R. Aliabad and A. Taherifar, *An extension of $F$-spaces
and its applications* (`arXiv:2509.07830`):

- **Lemma 2.3(1)**: $\mathrm{Ann}(I) = \mathrm{Ann}(J) \iff
  \mathrm{int}_{\mathrm{Min}(R)} h_m(I) = \mathrm{int}_{\mathrm{Min}(R)} h_m(J)$ in reduced rings,
- **Lemma 2.3(2)**: sharp finite-subset repair
  (`hullMin_eq_interior_hullMin_of_finite`) and counterexample for general subsets
  (`exists_reduced_ring_subset_hullMin_ne_interior`),
- **Lemma 2.4**: minimal prime characterization via annihilators,
- **Lemma 4.5**: component projections and injections of ideals in direct products,
- **$f$-Ring calculus and lattices $BZ(R)$ and $BZ^\circ(R)$**: `isFRing_continuousMap`,
  `hasBoundedInversion_continuousMap`, `isFRing_boundedPart`, `hasBoundedInversion_boundedPart`,
  `instDistribLatticeBZZZeroIdeal`, and `instDistribLatticeBZIdeal`.

## Main declarations

- `MinSpec`, `hullMin`, `annihilator_eq_iff_interior_hullMin_eq`,
  `hullMin_eq_interior_hullMin_of_finite`, `exists_reduced_ring_subset_hullMin_ne_interior`,
  `mem_minimalPrimes_iff_forall_mem_exists_notMem_mul_eq_zero`
- `piProjIdeal`, `piInjElem`, `piInjIdeal`, `ideal_le_pi_proj`, `annihilator_pi`,
  `injIdeal_le`, `mem_nonZeroDivisors_pi_iff`, `isUnit_pi_iff`
- `mul_sup_of_nonneg_of_isFRing`, `isFRing_of_mul_sup_of_nonneg`, `isFRing_iff_mul_sup_of_nonneg`,
  `isFRing_continuousMap`, `hasBoundedInversion_continuousMap`, `isOrderedAddMonoid_boundedPart`,
  `isOrderedRing_boundedPart`, `isFRing_boundedPart`, `hasBoundedInversion_boundedPart`,
  `instDistribLatticeBZZZeroIdeal`, `instDistribLatticeBZIdeal`

## Source correspondence

- `AN_EXTENSION_OF_F-SP.new.tex`: Lemma 2.3, Lemma 2.4, and Lemma 4.5.

## Formalization notes

- Lemma 2.3(2): `exists_reduced_ring_subset_hullMin_ne_interior` exhibits an
  explicit counterexample to $h_m(S) = \mathrm{int}_{\mathrm{Min}(R)} h_m(S)$ for infinite
  $S \subseteq R$, alongside the sharp finite-subset version
  `hullMin_eq_interior_hullMin_of_finite`.
-/

public section

namespace Papers.arxiv_2509_07830

open Filter Set Topology
open scoped Papers.arxiv_2509_07830

/-! ### 2. Minimal Prime Spectrum and Annihilators (Lemmas 2.3 and 2.4) -/

section MinimalPrimesSection

variable (R : Type*) [CommRing R]

/-- The subspace $\mathrm{Min}(R) \subseteq \mathrm{Spec}(R)$ of minimal prime ideals equipped with
the hull-kernel (Zariski) subspace topology. -/
abbrev MinSpec : Type _ :=
  {P : PrimeSpectrum R // P.asIdeal ∈ minimalPrimes R}

/-- The hull $h_m(S) = \{P \in \mathrm{Min}(R) \mid S \subseteq P\}$ of a subset $S \subseteq R$
in $\mathrm{Min}(R)$. -/
def hullMin (S : Set R) : Set (MinSpec R) :=
  {P : MinSpec R | S ⊆ (P.1.asIdeal : Set R)}

lemma mem_hullMin_iff {S : Set R} {P : MinSpec R} :
    P ∈ hullMin R S ↔ S ⊆ (P.1.asIdeal : Set R) :=
  Iff.rfl

variable {R}

/-- **Lemma 2.4**: In a reduced commutative ring $R$, a prime ideal $P$ is a
minimal prime ideal if and only if for every $a \in P$ there exists $c \notin P$ with $a c = 0$. -/
theorem mem_minimalPrimes_iff_forall_mem_exists_notMem_mul_eq_zero [IsReduced R]
    {P : Ideal R} (hP : P.IsPrime) :
    P ∈ minimalPrimes R ↔ ∀ a ∈ P, ∃ c ∉ P, a * c = 0 := by
  refine ⟨fun hmin a ha ↦ ?_, fun hall ↦ ⟨⟨hP, bot_le⟩, fun Q hQ hQP a haP ↦ ?_⟩⟩
  · obtain ⟨c, hcP, hca⟩ := (Ideal.mem_minimalPrime_iff_exists_notMem_mul_eq_zero hmin).mp ha
    exact ⟨c, hcP, by rwa [mul_comm]⟩
  · obtain ⟨c, hcP, hac⟩ := hall a haP
    have hcQ : c ∉ Q := fun hcQ ↦ hcP (hQP hcQ)
    exact (hQ.1.mem_or_mem (hac ▸ Q.zero_mem)).resolve_right hcQ

private lemma interior_hullMin_eq_compl_hullMin_annihilator [IsReduced R] (I : Ideal R) :
    interior (hullMin R (I : Set R)) = (hullMin R (annihilator R (I : Set R) : Set R))ᶜ := by
  ext P
  simp only [mem_compl_iff, mem_hullMin_iff, SetLike.coe_subset_coe, mem_interior]
  refine ⟨?_, ?_⟩
  · rintro ⟨U, hU_sub, hU_open, hPU⟩ hAnn
    rw [isOpen_induced_iff] at hU_open
    obtain ⟨V, hV_open, rfl⟩ := hU_open
    obtain ⟨_, ⟨c, rfl⟩, hcP, hcV⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hPU hV_open
    have hc_ann : c ∈ annihilator R (I : Set R) := by
      rw [mem_annihilator_iff]
      intro a haI
      have hca_nil : c * a ∈ sInf (minimalPrimes R) := by
        rw [Submodule.mem_sInf]
        intro Q hQ
        by_cases hcQ : c ∈ Q
        · exact Ideal.mul_mem_right a Q hcQ
        · have hQ_spec : (⟨⟨Q, hQ.1.1⟩, hQ⟩ : MinSpec R) ∈ hullMin R (I : Set R) :=
            hU_sub (hcV hcQ)
          exact Ideal.mul_mem_left Q c (hQ_spec haI)
      rw [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced] at hca_nil
      exact Ideal.mem_bot.mp hca_nil
    exact hcP (hAnn hc_ann)
  · intro hnot
    have hex : ∃ c ∈ annihilator R (I : Set R), c ∉ P.1.asIdeal := by
      by_contra hall
      push Not at hall
      exact hnot fun c hc ↦ hall c hc
    obtain ⟨c, hc_ann, hcP⟩ := hex
    refine ⟨Subtype.val ⁻¹' (PrimeSpectrum.basicOpen c : Set (PrimeSpectrum R)), ?_,
      (PrimeSpectrum.basicOpen c).isOpen.preimage continuous_subtype_val, hcP⟩
    intro Q hQc a haI
    have hca : c * a = 0 := (mem_annihilator_iff.mp hc_ann) a haI
    exact (Q.1.isPrime.mem_or_mem (hca ▸ Q.1.asIdeal.zero_mem)).resolve_left hQc

/-- **Lemma 2.3(1) (part 1)**: For two ideals $I, J$ of a reduced commutative ring $R$,
$\mathrm{Ann}(I) = \mathrm{Ann}(J)$ if and only if
$\mathrm{int}_{\mathrm{Min}(R)} h_m(I) = \mathrm{int}_{\mathrm{Min}(R)} h_m(J)$. -/
theorem annihilator_eq_iff_interior_hullMin_eq [IsReduced R] (I J : Ideal R) :
    annihilator R (I : Set R) = annihilator R (J : Set R) ↔
      interior (hullMin R (I : Set R)) = interior (hullMin R (J : Set R)) := by
  rw [interior_hullMin_eq_compl_hullMin_annihilator, interior_hullMin_eq_compl_hullMin_annihilator,
    compl_inj_iff]
  refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
  ext x
  suffices hsub : ∀ K L : Ideal R,
      hullMin R (annihilator R (K : Set R) : Set R) =
        hullMin R (annihilator R (L : Set R) : Set R) →
      annihilator R (K : Set R) ≤ annihilator R (L : Set R) from
    ⟨fun hx ↦ hsub I J h hx, fun hx ↦ hsub J I h.symm hx⟩
  intro K L hKL z hzK
  rw [mem_annihilator_iff]
  intro b hbL
  have hzb_nil : z * b ∈ sInf (minimalPrimes R) := by
    rw [Submodule.mem_sInf]
    intro Q hQ
    by_cases hzQ : z ∈ Q
    · exact Ideal.mul_mem_right b Q hzQ
    · have hQ_not :
          (⟨⟨Q, hQ.1.1⟩, hQ⟩ : MinSpec R) ∉ hullMin R (annihilator R (L : Set R) : Set R) := by
        rw [← hKL]
        exact fun hsubQ ↦ hzQ (hsubQ hzK)
      have hex : ∃ y ∈ annihilator R (L : Set R), y ∉ Q := by
        by_contra hall
        push Not at hall
        exact hQ_not fun y hy ↦ hall y hy
      obtain ⟨y, hyL, hyQ⟩ := hex
      have hyb : y * b = 0 := (mem_annihilator_iff.mp hyL) b hbL
      have hbQ : b ∈ Q := (hQ.1.1.mem_or_mem (hyb ▸ Q.zero_mem)).resolve_left hyQ
      exact Ideal.mul_mem_left Q z hbQ
  rw [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced] at hzb_nil
  exact Ideal.mem_bot.mp hzb_nil

/-- **Sharp repair of Lemma 2.3(2) (part 2)**: For every finite subset $S \subseteq R$
of a reduced commutative ring $R$, $h_m(S) = \mathrm{int}_{\mathrm{Min}(R)} h_m(S)$. -/
theorem hullMin_eq_interior_hullMin_of_finite [IsReduced R] {S : Set R} (hS : S.Finite) :
    hullMin R S = interior (hullMin R S) := by
  refine subset_antisymm ?_ interior_subset
  have hopen : IsOpen (hullMin R S) := by
    have heq : hullMin R S = ⋂ a ∈ S,
        (Subtype.val ⁻¹' (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)))ᶜ := by
      ext P
      simp [mem_hullMin_iff, Set.subset_def]
    rw [heq]
    refine hS.isOpen_biInter fun a _ ↦ ?_
    have hcl :
        (Subtype.val ⁻¹' (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum R)) : Set (MinSpec R)) =
          hullMin R (elemAnnihilator R a : Set R) := by
      ext P
      simp only [mem_preimage, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, mem_hullMin_iff,
        SetLike.coe_subset_coe]
      refine ⟨fun haP c hc ↦ ?_, fun hsub haP ↦ ?_⟩
      · rw [mem_elemAnnihilator_iff] at hc
        exact (P.1.isPrime.mem_or_mem (hc ▸ P.1.asIdeal.zero_mem)).resolve_right haP
      · obtain ⟨c, hcP, hca⟩ := (mem_minimalPrimes_iff_forall_mem_exists_notMem_mul_eq_zero
          P.1.isPrime).mp P.2 a haP
        exact hcP (hsub (mem_elemAnnihilator_iff.mpr (by rwa [mul_comm])))
    rw [hcl]
    have hclosed_hull : IsClosed (hullMin R (elemAnnihilator R a : Set R)) := by
      have : hullMin R (elemAnnihilator R a : Set R) =
          Subtype.val ⁻¹' (PrimeSpectrum.zeroLocus (elemAnnihilator R a : Set R)) := by
        ext P; rfl
      rw [this]
      exact (PrimeSpectrum.isClosed_zeroLocus _).preimage continuous_subtype_val
    exact hclosed_hull.isOpen_compl
  rw [hopen.interior_eq]

/-- **Counterexample to unguarded Lemma 2.3(2) (part 2)**: In the reduced Boolean ring
$R = \mathbb{N} \to \mathbb{Z}/2\mathbb{Z}$, the infinite subset $S$ of finitely supported
sequences satisfies $h_m(S) \ne \emptyset$ while
$\mathrm{int}_{\mathrm{Min}(R)} h_m(S) = \emptyset$. -/
theorem exists_reduced_ring_subset_hullMin_ne_interior :
    ∃ (R : Type) (_ : CommRing R) (_ : IsReduced R) (S : Set R),
      hullMin R S ≠ interior (hullMin R S) := by
  let R := ℕ → ZMod 2
  let S : Set R := {x : R | {n : ℕ | x n ≠ 0}.Finite}
  refine ⟨R, inferInstance, inferInstance, S, ?_⟩
  have hS_ideal : ∃ I : Ideal R, (I : Set R) = S := by
    refine ⟨{
      carrier := S
      add_mem' := fun {a b} ha hb ↦ (ha.union hb).subset fun n hn ↦ by
        change (a + b) n ≠ 0 at hn
        by_contra hnot
        rw [mem_union, mem_ofPred_eq, mem_ofPred_eq, not_or, not_not, not_not] at hnot
        exact hn (by rw [Pi.add_apply, hnot.1, hnot.2, add_zero])
      zero_mem' := by
        change {n : ℕ | (0 : R) n ≠ 0}.Finite
        have h0 : {n : ℕ | (0 : R) n ≠ 0} = ∅ := by
          ext n
          exact ⟨fun h ↦ False.elim (h rfl), False.elim⟩
        rw [h0]
        exact Set.finite_empty
      smul_mem' := fun c {a} ha ↦ ha.subset fun n hn ↦ by
        change (c * a) n ≠ 0 at hn
        rw [Pi.mul_apply, mul_ne_zero_iff] at hn
        exact hn.2
    }, rfl⟩
  obtain ⟨I, hI⟩ := hS_ideal
  have hI_ne_top : I ≠ ⊤ := by
    rw [Ideal.ne_top_iff_one, ← SetLike.mem_coe, hI]
    change ¬ {n : ℕ | (1 : R) n ≠ 0}.Finite
    have h1 : {n : ℕ | (1 : R) n ≠ 0} = Set.univ := by
      ext n
      exact ⟨fun _ ↦ trivial, fun _ ↦ one_ne_zero⟩
    rw [h1]
    exact Set.infinite_univ
  obtain ⟨M, hM_max, hIM⟩ := Ideal.exists_le_maximal I hI_ne_top
  have hM_min : M ∈ minimalPrimes R := by
    rw [mem_minimalPrimes_iff_forall_mem_exists_notMem_mul_eq_zero hM_max.isPrime]
    intro a ha
    refine ⟨1 - a, fun h1a ↦ hM_max.ne_top (Ideal.eq_top_of_isUnit_mem M
      (by simpa using M.add_mem h1a ha) isUnit_one), ?_⟩
    ext n
    change a n * (1 - a n) = 0
    generalize a n = x
    fin_cases x <;> decide
  have hne_hull : (hullMin R S).Nonempty := by
    refine ⟨⟨⟨M, hM_max.isPrime⟩, hM_min⟩, ?_⟩
    rw [mem_hullMin_iff, ← hI]
    exact hIM
  have hint_empty : interior (hullMin R S) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro P hP
    rw [mem_interior] at hP
    obtain ⟨U, hU_sub, hU_open, hPU⟩ := hP
    rw [isOpen_induced_iff] at hU_open
    obtain ⟨V, hV_open, rfl⟩ := hU_open
    obtain ⟨_, ⟨c, rfl⟩, hcP, hcV⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hPU hV_open
    have hc_ne : c ≠ 0 := by
      rintro rfl
      simp at hcP
    obtain ⟨k, hck⟩ := Function.ne_iff.mp hc_ne
    let evk : R →+* ZMod 2 := Pi.evalRingHom (fun _ : ℕ ↦ ZMod 2) k
    let Pk : Ideal R := RingHom.ker evk
    have hPk_max : Pk.IsMaximal :=
      RingHom.ker_isMaximal_of_surjective evk (Function.surjective_eval k)
    have hPk_min : Pk ∈ minimalPrimes R := by
      rw [mem_minimalPrimes_iff_forall_mem_exists_notMem_mul_eq_zero hPk_max.isPrime]
      intro a ha
      refine ⟨1 - a, fun h1a ↦ hPk_max.ne_top (Ideal.eq_top_of_isUnit_mem Pk
        (by simpa using Pk.add_mem h1a ha) isUnit_one), ?_⟩
      ext n
      change a n * (1 - a n) = 0
      generalize a n = x
      fin_cases x <;> decide
    let Qk : MinSpec R := ⟨⟨Pk, hPk_max.isPrime⟩, hPk_min⟩
    have hQk_open : Qk ∈ Subtype.val ⁻¹' (PrimeSpectrum.basicOpen c : Set (PrimeSpectrum R)) := by
      simp only [mem_preimage, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, Qk, Pk,
        RingHom.mem_ker, evk]
      exact hck
    have hQk_hull : Qk ∈ hullMin R S := hU_sub (hcV hQk_open)
    let ek : R := Pi.single k 1
    have hek_mem : ek ∈ S := by
      refine (Set.finite_singleton k).subset fun n hn ↦ ?_
      rw [mem_ofPred_eq] at hn
      by_contra hnk
      exact hn (Pi.single_eq_of_ne hnk 1)
    have hek_Pk : ek ∈ Pk := hQk_hull hek_mem
    rw [RingHom.mem_ker] at hek_Pk
    change (Pi.evalRingHom (fun _ : ℕ ↦ ZMod 2) k) (Pi.single k 1) = 0 at hek_Pk
    simp at hek_Pk
  intro heq
  rw [heq, hint_empty] at hne_hull
  exact Set.not_nonempty_empty hne_hull

end MinimalPrimesSection

/-! ### 3. Product Ring Ideals (Lemma 4.5) -/

section ProductRingIdeals

variable {Λ : Type*} {R : Λ → Type*} [∀ i, CommRing (R i)]

/-- Projection $I_\lambda = \pi_\lambda(I)$ of an ideal $I$ of $\prod_{\lambda} R_\lambda$ onto
the $\lambda$-th factor. -/
def piProjIdeal (I : Ideal (∀ i, R i)) (lam : Λ) : Ideal (R lam) :=
  I.map (Pi.evalRingHom R lam)

/-- The canonical injection $a_\gamma^c \in \prod_{\lambda} R_\lambda$ supported at $\gamma$. -/
def piInjElem [DecidableEq Λ] (lam : Λ) (a : R lam) : ∀ i, R i :=
  Pi.single lam a

/-- The canonical injected ideal $I_\gamma^c \subseteq \prod_{\lambda} R_\lambda$ supported at
$\gamma$. -/
def piInjIdeal (lam : Λ) (I : Ideal (R lam)) : Ideal (∀ i, R i) where
  carrier := {x : ∀ i, R i | x lam ∈ I ∧ ∀ i, i ≠ lam → x i = 0}
  add_mem' := fun {x y} hx hy ↦ ⟨I.add_mem hx.1 hy.1, fun i hi ↦ by simp [hx.2 i hi, hy.2 i hi]⟩
  zero_mem' := ⟨I.zero_mem, fun _ _ ↦ rfl⟩
  smul_mem' := fun c {x} hx ↦ ⟨I.mul_mem_left (c lam) hx.1, fun i hi ↦ by simp [hx.2 i hi]⟩

/-- **Lemma 4.5(1) (part 1)**: $I \subseteq \prod_{\lambda \in \Lambda} I_\lambda$. -/
theorem ideal_le_pi_proj (I : Ideal (∀ i, R i)) {x : ∀ i, R i} (hx : x ∈ I) (lam : Λ) :
    x lam ∈ piProjIdeal I lam :=
  Ideal.mem_map_of_mem _ hx

/-- **Lemma 4.5(2) (part 2)**:
$\mathrm{Ann}\!\left(\prod_{\lambda \in \Lambda} I_\lambda\right) =
\prod_{\lambda \in \Lambda} \mathrm{Ann}(I_\lambda)$. -/
theorem annihilator_pi (I : ∀ i, Ideal (R i)) (x : ∀ i, R i) :
    x ∈ annihilator (∀ i, R i) {y : ∀ i, R i | ∀ i, y i ∈ I i} ↔
      ∀ i, x i ∈ annihilator (R i) (I i : Set (R i)) := by
  classical
  rw [mem_annihilator_iff]
  simp only [mem_annihilator_iff, SetLike.mem_coe]
  refine ⟨fun h i s hs ↦ ?_, fun h y hy ↦ funext fun i ↦ h i (y i) (hy i)⟩
  have hsingle : ∀ j, Pi.single i s j ∈ I j := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa using hs
    · simp [hji]
  have heq := congrFun (h (Pi.single i s) hsingle) i
  simpa using heq

/-- **Lemma 4.5(3) (part 3)**:
$I_\lambda^c \subseteq I$ for every $\lambda \in \Lambda$. -/
theorem injIdeal_le (I : Ideal (∀ i, R i)) (lam : Λ) :
    piInjIdeal lam (piProjIdeal I lam) ≤ I := by
  classical
  intro x hx
  rcases hx with ⟨hx_lam, hx_other⟩
  rw [piProjIdeal, Ideal.mem_map_iff_of_surjective _ (Function.surjective_eval lam)] at hx_lam
  obtain ⟨y, hyI, hylam⟩ := hx_lam
  have hxeq : x = Pi.single lam 1 * y := by
    ext i
    by_cases hil : i = lam
    · subst hil
      rw [Pi.mul_apply, Pi.single_eq_same, one_mul]
      exact hylam.symm
    · simp [hil, hx_other i hil]
  rw [hxeq]
  exact I.mul_mem_left _ hyI

/-- **Lemma 4.5(4) (part 4)**: $x \in \prod_{\lambda \in \Lambda} R_\lambda$ is
regular if and only if each $x_\lambda$ is regular in $R_\lambda$. -/
theorem mem_nonZeroDivisors_pi_iff (x : ∀ i, R i) :
    x ∈ nonZeroDivisors (∀ i, R i) ↔ ∀ i, x i ∈ nonZeroDivisors (R i) := by
  classical
  rw [mem_nonZeroDivisors_iff_right]
  simp only [mem_nonZeroDivisors_iff_right]
  refine ⟨fun h i y hy ↦ ?_, fun h y hy ↦ funext fun i ↦ h i (y i) (congrFun hy i)⟩
  have h0 : Pi.single i y * x = 0 := by
    ext j
    by_cases hji : j = i
    · subst hji; simpa using hy
    · simp [hji]
  simpa using congrFun (h (Pi.single i y) h0) i

/-- **Lemma 4.5(5) (part 5)**: $x \in \prod_{\lambda \in \Lambda} R_\lambda$ is a
unit if and only if each $x_\lambda$ is a unit in $R_\lambda$. -/
theorem isUnit_pi_iff (x : ∀ i, R i) :
    IsUnit x ↔ ∀ i, IsUnit (x i) :=
  Pi.isUnit_iff

end ProductRingIdeals

/-! ### 4. $f$-Ring Structure on $C(X, \mathbb{R})$ and $R^*$, and Lattices $BZ(R)$ and
$BZ^\circ(R)$ -/

section FRingInstancesAndLattices

/-- In a commutative $f$-ring, multiplication by a nonnegative element distributes over joins:
$c (a \vee b) = (c a) \vee (c b)$ for $0 \le c$. -/
theorem mul_sup_of_nonneg_of_isFRing {R : Type*} [CommRing R] [Lattice R] [Ring.IsFRing R]
    (a b c : R) (hc : 0 ≤ c) : c * (a ⊔ b) = (c * a) ⊔ (c * b) := by
  let d : R := a - b
  have hxy : d⁺ ⊓ d⁻ = 0 := posPart_inf_negPart_eq_zero d
  have hcx_y : (c * d⁺) ⊓ d⁻ = 0 := Ring.IsFRing.mul_inf_eq_zero hxy hc
  have hcy_cx : (c * d⁻) ⊓ (c * d⁺) = 0 :=
    Ring.IsFRing.mul_inf_eq_zero (inf_comm (c * d⁺) d⁻ ▸ hcx_y) hc
  have hinf : (c * d⁺) ⊓ (c * d⁻) = 0 := inf_comm (c * d⁻) (c * d⁺) ▸ hcy_cx
  have hpos_eq : (c * d) ⊔ 0 = c * d⁺ := by
    have hsub : c * d = c * d⁺ - c * d⁻ := by rw [← mul_sub, posPart_sub_negPart]
    apply add_right_cancel (b := c * d⁻)
    calc (c * d) ⊔ 0 + c * d⁻
        = (c * d + c * d⁻) ⊔ (0 + c * d⁻) := sup_add (c * d) 0 (c * d⁻)
      _ = (c * d⁺) ⊔ (c * d⁻) := by rw [hsub, sub_add_cancel, zero_add]
      _ = 0 + (c * d⁺) ⊔ (c * d⁻) := (zero_add _).symm
      _ = (c * d⁺) ⊓ (c * d⁻) + (c * d⁺) ⊔ (c * d⁻) := by rw [hinf]
      _ = c * d⁺ + c * d⁻ := inf_add_sup (c * d⁺) (c * d⁻)
  calc c * (a ⊔ b)
      = c * ((d + b) ⊔ (0 + b)) := by rw [sub_add_cancel, zero_add]
    _ = c * (d⁺ + b) := by rw [← sup_add, ← posPart_def]
    _ = c * d⁺ + c * b := mul_add c d⁺ b
    _ = (c * d) ⊔ 0 + c * b := by rw [hpos_eq]
    _ = (c * d + c * b) ⊔ (0 + c * b) := sup_add (c * d) 0 (c * b)
    _ = (c * a) ⊔ (c * b) := by
          rw [show c * d + c * b = c * a by dsimp [d]; ring, zero_add]

/-- A lattice-ordered commutative ring whose multiplication by nonnegative elements distributes
over binary joins is a commutative $f$-ring (`Ring.IsFRing`). -/
theorem isFRing_of_mul_sup_of_nonneg {R : Type*} [CommRing R] [Lattice R] [IsOrderedAddMonoid R]
    (h : ∀ a b c : R, 0 ≤ c → c * (a ⊔ b) = (c * a) ⊔ (c * b)) : Ring.IsFRing R := by
  have hmul_left : ∀ ⦃a : R⦄, 0 ≤ a → ∀ ⦃b c : R⦄, b ≤ c → a * b ≤ a * c := fun a ha b c hbc ↦ by
    have hsup := h b c a ha
    rw [sup_eq_right.mpr hbc] at hsup
    exact hsup ▸ le_sup_left
  have hmul_right : ∀ ⦃c : R⦄, 0 ≤ c → ∀ ⦃a b : R⦄, a ≤ b → a * c ≤ b * c := fun c hc a b hab ↦ by
    rw [mul_comm a c, mul_comm b c]
    exact hmul_left hc hab
  have hmul_inf : ∀ a b c : R, 0 ≤ c → c * (a ⊓ b) = (c * a) ⊓ (c * b) := fun a b c hc ↦ by
    have hneg := h (-a) (-b) c hc
    rw [← neg_inf, mul_neg, mul_neg, mul_neg, ← neg_inf] at hneg
    exact neg_injective hneg
  have h01 : (0 : R) ≤ 1 := by
    let a : R := (1 : R)⁺
    let b : R := (1 : R)⁻
    have hab_inf : a ⊓ b = 0 := posPart_inf_negPart_eq_zero 1
    have hab_sub : a - b = 1 := posPart_sub_negPart 1
    have ha_eq : a = a * a - a * b := by
      calc a = 1 * a := (one_mul a).symm
        _ = (a - b) * a := by rw [hab_sub]
        _ = a * a - a * b := by ring
    have hb_eq : b = a * b - b * b := by
      calc b = 1 * b := (one_mul b).symm
        _ = (a - b) * b := by rw [hab_sub]
        _ = a * b - b * b := by ring
    have hab_eq : a * b = b + b * b := sub_eq_iff_eq_add.mp hb_eq.symm
    have haa_eq : a * a = a + (b + b * b) := by
      rw [← hab_eq]
      exact sub_eq_iff_eq_add.mp ha_eq.symm
    have hbb0 : b * b = 0 := by
      have h1 : b * (a ⊓ b) = (b * a) ⊓ (b * b) := hmul_inf a b b (negPart_nonneg 1)
      rw [hab_inf, mul_zero, mul_comm b a, hab_eq] at h1
      rw [inf_eq_right.mpr (le_add_of_nonneg_left (negPart_nonneg 1))] at h1
      exact h1.symm
    have hb0 : b = 0 := by
      have h1 : a * (a ⊓ b) = (a * a) ⊓ (a * b) := hmul_inf a b a (posPart_nonneg 1)
      rw [hab_inf, mul_zero, haa_eq, hab_eq, hbb0, add_zero] at h1
      rw [inf_eq_right.mpr (le_add_of_nonneg_left (posPart_nonneg 1))] at h1
      exact h1.symm
    have h1a : (1 : R) = a := by rw [← hab_sub, hb0, sub_zero]
    exact h1a ▸ posPart_nonneg 1
  refine {
    zero_le_one := h01
    mul_le_mul_of_nonneg_left := hmul_left
    mul_le_mul_of_nonneg_right := hmul_right
    inf_mul_eq_zero := fun {x y z} hxy hz ↦ ?_
  }
  have hx0 : 0 ≤ x := hxy ▸ inf_le_left
  have hy0 : 0 ≤ y := hxy ▸ inf_le_right
  have hxz0 : 0 ≤ x * z := by simpa only [mul_zero] using hmul_left hx0 hz
  let e : R := z ⊔ 1
  have he0 : 0 ≤ e := hz.trans le_sup_left
  have hxe : x * z ≤ e * x := by
    rw [mul_comm e x]
    exact hmul_left hx0 le_sup_left
  have hye : y ≤ e * y := by
    calc y = 1 * y := (one_mul y).symm
      _ ≤ e * y := hmul_right hy0 le_sup_right
  have hle0 : (x * z) ⊓ y ≤ 0 := by
    calc (x * z) ⊓ y ≤ (e * x) ⊓ (e * y) := inf_le_inf hxe hye
      _ = e * (x ⊓ y) := (hmul_inf x y e he0).symm
      _ = 0 := by rw [hxy, mul_zero]
  exact le_antisymm hle0 (le_inf hxz0 hy0)

/-- A lattice-ordered commutative ring is an $f$-ring (`Ring.IsFRing`) if and only if
multiplication by nonnegative elements distributes over binary joins. -/
theorem isFRing_iff_mul_sup_of_nonneg {R : Type*} [CommRing R] [Lattice R]
    [IsOrderedAddMonoid R] :
    Ring.IsFRing R ↔ ∀ a b c : R, 0 ≤ c → c * (a ⊔ b) = (c * a) ⊔ (c * b) :=
  ⟨fun _ ↦ mul_sup_of_nonneg_of_isFRing, isFRing_of_mul_sup_of_nonneg⟩

/-- $C(X, \mathbb{R})$ is a commutative $f$-ring. -/
scoped instance isFRing_continuousMap {X : Type*} [TopologicalSpace X] :
    Ring.IsFRing C(X, ℝ) :=
  isFRing_of_mul_sup_of_nonneg fun a b c hc ↦ by
    ext x
    simp only [ContinuousMap.mul_apply, ContinuousMap.sup_apply]
    exact mul_max_of_nonneg (a x) (b x) (hc x)

/-- $C(X, \mathbb{R})$ has bounded inversion: every $f \ge 1$ is invertible. -/
instance hasBoundedInversion_continuousMap {X : Type*} [TopologicalSpace X] :
    HasBoundedInversion C(X, ℝ) where
  isUnit_of_one_le f hf := by
    rw [ContinuousMap.isUnit_iff_forall_ne_zero]
    intro x
    have h1 : (1 : ℝ) ≤ f x := hf x
    linarith

section FRingProperties

variable {R : Type*} [CommRing R] [Lattice R] [Ring.IsFRing R]

private lemma abs_sq_eq_sq_of_isFRing (a : R) : |a| ^ 2 = a ^ 2 := by
  have hpn : a⁺ * a⁻ = 0 := by
    rw [posPart_def, negPart_def]
    exact Ring.IsFRing.posPart_mul_negPart_eq_zero a
  calc |a| ^ 2 = (a⁺ + a⁻) * (a⁺ + a⁻) := by rw [sq, posPart_add_negPart]
    _ = a⁺ * a⁺ + a⁻ * a⁻ + 2 * (a⁺ * a⁻) := by ring
    _ = a⁺ * a⁺ + a⁻ * a⁻ - 2 * (a⁺ * a⁻) := by rw [hpn, mul_zero, add_zero, sub_zero]
    _ = (a⁺ - a⁻) * (a⁺ - a⁻) := by ring
    _ = a ^ 2 := by rw [sq, posPart_sub_negPart]

private lemma sq_nonneg_of_isFRing (a : R) : 0 ≤ a ^ 2 :=
  Ring.IsFRing.sq_nonneg a

/-- In a reduced commutative $f$-ring,
$\mathrm{Ann}(a^2 + b^2) = \mathrm{Ann}(a) \cap \mathrm{Ann}(b)$. -/
theorem elemAnnihilator_sq_add_sq [IsReduced R] (a b : R) :
    elemAnnihilator R (a ^ 2 + b ^ 2) = elemAnnihilator R a ⊓ elemAnnihilator R b := by
  ext r
  simp only [mem_elemAnnihilator_iff, Submodule.mem_inf]
  refine ⟨fun hr ↦ ?_, fun ⟨hra, hrb⟩ ↦ by
    calc r * (a ^ 2 + b ^ 2) = (r * a) * a + (r * b) * b := by ring
      _ = 0 := by rw [hra, hrb, zero_mul, zero_mul, add_zero]⟩
  have hsum : (r * a) ^ 2 + (r * b) ^ 2 = 0 := by
    calc (r * a) ^ 2 + (r * b) ^ 2 = r * (r * (a ^ 2 + b ^ 2)) := by ring
      _ = 0 := by rw [hr, mul_zero]
  have hra2 : (r * a) ^ 2 = 0 :=
    le_antisymm (hsum ▸ le_add_of_nonneg_right (sq_nonneg_of_isFRing (r * b)))
      (sq_nonneg_of_isFRing (r * a))
  have hrb2 : (r * b) ^ 2 = 0 :=
    le_antisymm (hsum ▸ le_add_of_nonneg_left (sq_nonneg_of_isFRing (r * a)))
      (sq_nonneg_of_isFRing (r * b))
  exact ⟨eq_zero_of_pow_eq_zero hra2, eq_zero_of_pow_eq_zero hrb2⟩

/-- In a reduced commutative $f$-ring,
$|a| \le |b|$ implies $\mathrm{Ann}(b) \subseteq \mathrm{Ann}(a)$. -/
theorem elemAnnihilator_anti_of_abs_le [IsReduced R] {a b : R} (hab : |a| ≤ |b|) :
    elemAnnihilator R b ≤ elemAnnihilator R a := by
  have hle : ∀ x y : R, |x * y| ≤ |x| * |y| := by
    intro x y
    have hpos : x * y ≤ |x| * |y| := by
      have h0 : 0 ≤ x⁺ * y⁻ + x⁻ * y⁺ := add_nonneg
        (mul_nonneg (posPart_nonneg x) (negPart_nonneg y))
        (mul_nonneg (negPart_nonneg x) (posPart_nonneg y))
      calc x * y = (x⁺ - x⁻) * (y⁺ - y⁻) := by rw [posPart_sub_negPart, posPart_sub_negPart]
        _ = (x⁺ * y⁺ + x⁻ * y⁻) - (x⁺ * y⁻ + x⁻ * y⁺) := by ring
        _ ≤ x⁺ * y⁺ + x⁻ * y⁻ := sub_le_self _ h0
        _ ≤ (x⁺ * y⁺ + x⁻ * y⁻) + (x⁺ * y⁻ + x⁻ * y⁺) := le_add_of_nonneg_right h0
        _ = (x⁺ + x⁻) * (y⁺ + y⁻) := by ring
        _ = |x| * |y| := by rw [posPart_add_negPart, posPart_add_negPart]
    have hneg : -(x * y) ≤ |x| * |y| := by
      have h0 : 0 ≤ (-x)⁺ * y⁻ + (-x)⁻ * y⁺ := add_nonneg
        (mul_nonneg (posPart_nonneg (-x)) (negPart_nonneg y))
        (mul_nonneg (negPart_nonneg (-x)) (posPart_nonneg y))
      calc -(x * y) = ((-x)⁺ - (-x)⁻) * (y⁺ - y⁻) := by
            rw [← neg_mul, posPart_sub_negPart, posPart_sub_negPart]
        _ = ((-x)⁺ * y⁺ + (-x)⁻ * y⁻) - ((-x)⁺ * y⁻ + (-x)⁻ * y⁺) := by ring
        _ ≤ (-x)⁺ * y⁺ + (-x)⁻ * y⁻ := sub_le_self _ h0
        _ ≤ ((-x)⁺ * y⁺ + (-x)⁻ * y⁻) + ((-x)⁺ * y⁻ + (-x)⁻ * y⁺) := le_add_of_nonneg_right h0
        _ = ((-x)⁺ + (-x)⁻) * (y⁺ + y⁻) := by ring
        _ = |-x| * |y| := by rw [posPart_add_negPart, posPart_add_negPart]
        _ = |x| * |y| := by rw [abs_neg]
    exact sup_le hpos hneg
  intro r hr
  rw [mem_elemAnnihilator_iff] at hr ⊢
  have hrb0 : |r| * |b| = 0 := by
    refine eq_zero_of_pow_eq_zero (n := 2) ?_
    calc (|r| * |b|) ^ 2 = |r| ^ 2 * |b| ^ 2 := by ring
      _ = r ^ 2 * b ^ 2 := by rw [abs_sq_eq_sq_of_isFRing, abs_sq_eq_sq_of_isFRing]
      _ = (r * b) ^ 2 := by ring
      _ = 0 := by rw [hr, zero_pow two_ne_zero]
  have habs_ra : (r * a) ⊔ -(r * a) ≤ 0 :=
    (hle r a).trans ((mul_le_mul_of_nonneg_left hab (abs_nonneg r)).trans_eq hrb0)
  have hle0 : r * a ≤ 0 := le_sup_left.trans habs_ra
  have hge0 : 0 ≤ r * a := neg_nonpos.mp (le_sup_right.trans habs_ra)
  exact le_antisymm hle0 hge0

/-- Lattice structure on the bounded subring $R^*$ of a commutative $f$-ring $R$. -/
instance instLatticeBoundedPart :
    Lattice (boundedPart R) where
  le a b := (a : R) ≤ (b : R)
  lt a b := (a : R) < (b : R)
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := Subtype.ext (le_antisymm h1 h2)
  sup a b := ⟨(a : R) ⊔ (b : R), by
    rcases mem_boundedPart_iff.mp a.2 with ⟨m, hm⟩
    rcases mem_boundedPart_iff.mp b.2 with ⟨n, hn⟩
    refine mem_boundedPart_iff.mpr ⟨m + n, ?_⟩
    rw [Nat.cast_add]
    refine sup_le (sup_le
      ((le_abs_self (a : R)).trans (hm.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))))
      ((le_abs_self (b : R)).trans (hn.trans (le_add_of_nonneg_left (Nat.cast_nonneg m))))) ?_
    rw [neg_sup]
    exact inf_le_of_left_le
      ((neg_le_abs (a : R)).trans (hm.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))))⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ h1 h2 := sup_le h1 h2
  inf a b := ⟨(a : R) ⊓ (b : R), by
    rcases mem_boundedPart_iff.mp a.2 with ⟨m, hm⟩
    rcases mem_boundedPart_iff.mp b.2 with ⟨n, hn⟩
    refine mem_boundedPart_iff.mpr ⟨m + n, ?_⟩
    rw [Nat.cast_add]
    refine sup_le (inf_le_of_left_le
      ((le_abs_self (a : R)).trans (hm.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))))) ?_
    rw [neg_inf]
    exact sup_le
      ((neg_le_abs (a : R)).trans (hm.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))))
      ((neg_le_abs (b : R)).trans (hn.trans (le_add_of_nonneg_left (Nat.cast_nonneg m))))⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ h1 h2 := le_inf h1 h2

/-- The bounded subring $R^*$ of a commutative $f$-ring $R$ is an ordered additive monoid. -/
instance isOrderedAddMonoid_boundedPart :
    IsOrderedAddMonoid (boundedPart R) where
  add_le_add_left a b hab c := IsOrderedAddMonoid.add_le_add_left (a : R) (b : R) hab (c : R)

/-- The bounded subring $R^*$ of a commutative $f$-ring $R$ is an ordered ring. -/
instance isOrderedRing_boundedPart :
    IsOrderedRing (boundedPart R) where
  zero_le_one := (zero_le_one : (0 : R) ≤ 1)
  mul_le_mul_of_nonneg_left _ ha _ _ hbc := mul_le_mul_of_nonneg_left hbc ha
  mul_le_mul_of_nonneg_right _ hc _ _ hab := mul_le_mul_of_nonneg_right hab hc

/-- The bounded subring $R^*$ of a commutative $f$-ring $R$ is an $f$-ring. -/
instance isFRing_boundedPart :
    Ring.IsFRing (boundedPart R) where
  inf_mul_eq_zero hxy hz :=
    Subtype.ext (Ring.IsFRing.inf_mul_eq_zero (congrArg Subtype.val hxy) hz)

/-- The bounded subring $R^*$ of a commutative $f$-ring $R$ with bounded inversion has bounded
inversion. -/
instance hasBoundedInversion_boundedPart [HasBoundedInversion R] :
    HasBoundedInversion (boundedPart R) where
  isUnit_of_one_le a ha := by
    have h1a : (1 : R) ≤ (a : R) := ha
    obtain ⟨u, hu⟩ := HasBoundedInversion.isUnit_of_one_le (a : R) h1a
    have hinv_mem : (u⁻¹ : Rˣ).1 ∈ boundedPart R := by
      refine mem_boundedPart_iff.mpr ⟨1, ?_⟩
      have hpos : 0 ≤ (u⁻¹ : Rˣ).1 := by
        have hsq : 0 ≤ ((u⁻¹ : Rˣ).1) ^ 2 := Ring.IsFRing.sq_nonneg _
        have hmul : (u⁻¹ : Rˣ).1 = (a : R) * ((u⁻¹ : Rˣ).1) ^ 2 := by
          calc (u⁻¹ : Rˣ).1 = 1 * (u⁻¹ : Rˣ).1 := (one_mul _).symm
            _ = ((u : R) * (u⁻¹ : Rˣ).1) * (u⁻¹ : Rˣ).1 := by rw [u.mul_inv]
            _ = (a : R) * ((u⁻¹ : Rˣ).1) ^ 2 := by rw [hu, sq, mul_assoc]
        rw [hmul]
        exact mul_nonneg ((zero_le_one : (0 : R) ≤ 1).trans h1a) hsq
      rw [Nat.cast_one, abs_of_nonneg hpos]
      have hle : (a : R) * (u⁻¹ : Rˣ).1 ≤ 1 := by
        rw [← hu, u.mul_inv]
      have hle2 : (u⁻¹ : Rˣ).1 ≤ (a : R) * (u⁻¹ : Rˣ).1 := by
        calc (u⁻¹ : Rˣ).1 = (u⁻¹ : Rˣ).1 * 1 := (mul_one _).symm
          _ ≤ (u⁻¹ : Rˣ).1 * (a : R) := mul_le_mul_of_nonneg_left h1a hpos
          _ = (a : R) * (u⁻¹ : Rˣ).1 := mul_comm _ _
      exact hle2.trans hle
    exact ⟨⟨a, ⟨(u⁻¹ : Rˣ).1, hinv_mem⟩,
      Subtype.ext (by change (a : R) * (u⁻¹ : Rˣ).1 = 1; rw [← hu, u.mul_inv]),
      Subtype.ext (by change (u⁻¹ : Rˣ).1 * (a : R) = 1; rw [← hu, u.inv_mul])⟩, rfl⟩

/-- In a reduced commutative $f$-ring, $a^2 + b^2$ belongs to a minimal prime ideal $P$ if and
only if both $a \in P$ and $b \in P$. -/
theorem sq_add_sq_mem_minimalPrime_iff [IsReduced R] {P : Ideal R} (hP : P ∈ minimalPrimes R)
    (a b : R) : a ^ 2 + b ^ 2 ∈ P ↔ a ∈ P ∧ b ∈ P := by
  refine ⟨fun hab ↦ ?_, fun ⟨ha, hb⟩ ↦
    P.add_mem (by rw [sq]; exact P.mul_mem_left a ha) (by rw [sq]; exact P.mul_mem_left b hb)⟩
  obtain ⟨c, hcP, hcab⟩ :=
    (mem_minimalPrimes_iff_forall_mem_exists_notMem_mul_eq_zero hP.1.1).mp hP _ hab
  have hc_ann : c ∈ elemAnnihilator R (a ^ 2 + b ^ 2) :=
    mem_elemAnnihilator_iff.mpr (by rwa [mul_comm] at hcab)
  rw [elemAnnihilator_sq_add_sq, Submodule.mem_inf, mem_elemAnnihilator_iff,
    mem_elemAnnihilator_iff] at hc_ann
  exact ⟨(hP.1.1.mem_or_mem (hc_ann.1 ▸ P.zero_mem)).resolve_left hcP,
    (hP.1.1.mem_or_mem (hc_ann.2 ▸ P.zero_mem)).resolve_left hcP⟩

/-- For a reduced commutative $f$-ring $R$, $BZ^\circ(R)$ ordered by ideal inclusion forms a
distributive lattice with $P_a \wedge P_b = P_{ab}$ and $P_a \vee P_b = P_{a^2 + b^2}$. -/
noncomputable instance instDistribLatticeBZZZeroIdeal [IsReduced R] :
    DistribLattice (BZZZeroIdeal R) :=
  let lat : Lattice (BZZZeroIdeal R) := {
    le := fun I J ↦ I.1 ≤ J.1
    le_refl := fun _ ↦ le_rfl
    le_trans := fun _ _ _ ↦ le_trans
    le_antisymm := fun _ _ h1 h2 ↦ Subtype.ext (le_antisymm h1 h2)
    inf := fun I J ↦ ⟨I.1 ⊓ J.1, by
      obtain ⟨a, ha⟩ := I.2
      obtain ⟨b, hb⟩ := J.2
      refine ⟨a * b, ?_⟩
      rw [ha, hb]
      ext x
      simp only [Submodule.mem_inf, Ideal.mem_minimalPrimeInter_iff]
      exact ⟨fun ⟨hax, hbx⟩ P hP habP ↦ (hP.1.1.mem_or_mem habP).elim (hax hP) (hbx hP),
        fun habx ↦ ⟨fun P hP haP ↦ habx hP (P.mul_mem_right b haP),
          fun P hP hbP ↦ habx hP (P.mul_mem_left a hbP)⟩⟩⟩
    inf_le_left := fun _ _ ↦ inf_le_left
    inf_le_right := fun _ _ ↦ inf_le_right
    le_inf := fun _ _ _ h1 h2 ↦ le_inf h1 h2
    sup := fun I J ↦ ⟨Ideal.minimalPrimeInter
        ((Classical.choose I.2) ^ 2 + (Classical.choose J.2) ^ 2),
      ⟨_, rfl⟩⟩
    le_sup_left := fun I J x hx ↦ by
      have ha : I.1 = Ideal.minimalPrimeInter (Classical.choose I.2) := Classical.choose_spec I.2
      rw [ha] at hx
      rw [Ideal.mem_minimalPrimeInter_iff] at hx ⊢
      intro P hP habP
      exact hx hP ((sq_add_sq_mem_minimalPrime_iff hP _ _).mp habP).1
    le_sup_right := fun I J x hx ↦ by
      have hb : J.1 = Ideal.minimalPrimeInter (Classical.choose J.2) := Classical.choose_spec J.2
      rw [hb] at hx
      rw [Ideal.mem_minimalPrimeInter_iff] at hx ⊢
      intro P hP habP
      exact hx hP ((sq_add_sq_mem_minimalPrime_iff hP _ _).mp habP).2
    sup_le := fun I J K hIK hJK ↦ by
      let a := Classical.choose I.2
      let b := Classical.choose J.2
      have ha : I.1 = Ideal.minimalPrimeInter a := Classical.choose_spec I.2
      have hb : J.1 = Ideal.minimalPrimeInter b := Classical.choose_spec J.2
      intro x hx
      rw [Ideal.mem_minimalPrimeInter_iff] at hx
      have haK : a ∈ K.1 := hIK (ha ▸ Ideal.mem_minimalPrimeInter_self a)
      have hbK : b ∈ K.1 := hJK (hb ▸ Ideal.mem_minimalPrimeInter_self b)
      obtain ⟨c, hc⟩ := K.2
      rw [hc, Ideal.mem_minimalPrimeInter_iff] at haK hbK ⊢
      intro P hP hcP
      exact hx hP ((sq_add_sq_mem_minimalPrime_iff hP a b).mpr ⟨haK hP hcP, hbK hP hcP⟩)
  }
  {
    toLattice := lat
    le_sup_inf := fun I J K x hx ↦ by
      let a := Classical.choose I.2
      let b := Classical.choose J.2
      let c := Classical.choose K.2
      have ha : I.1 = Ideal.minimalPrimeInter a := Classical.choose_spec I.2
      have hb : J.1 = Ideal.minimalPrimeInter b := Classical.choose_spec J.2
      have hc : K.1 = Ideal.minimalPrimeInter c := Classical.choose_spec K.2
      have hxIJ : x ∈ Ideal.minimalPrimeInter (a ^ 2 + b ^ 2) := hx.1
      have hxIK : x ∈ Ideal.minimalPrimeInter (a ^ 2 + c ^ 2) := hx.2
      rw [Ideal.mem_minimalPrimeInter_iff] at hxIJ hxIK
      have hle : Ideal.minimalPrimeInter (a ^ 2 + (b * c) ^ 2) ≤ (lat.sup I (lat.inf J K)).1 := by
        have h1 : lat.le I (lat.sup I (lat.inf J K)) := lat.le_sup_left I (lat.inf J K)
        have h2 : lat.le (lat.inf J K) (lat.sup I (lat.inf J K)) :=
          lat.le_sup_right I (lat.inf J K)
        have ha_mem : a ∈ (lat.sup I (lat.inf J K)).1 :=
          h1 (ha ▸ Ideal.mem_minimalPrimeInter_self a)
        have hbc_mem : b * c ∈ (lat.sup I (lat.inf J K)).1 :=
          h2 ⟨J.1.mul_mem_right c (hb ▸ Ideal.mem_minimalPrimeInter_self b),
            K.1.mul_mem_left b (hc ▸ Ideal.mem_minimalPrimeInter_self c)⟩
        intro y hy
        rw [Ideal.mem_minimalPrimeInter_iff] at hy
        obtain ⟨d, hd⟩ := (lat.sup I (lat.inf J K)).2
        rw [hd, Ideal.mem_minimalPrimeInter_iff] at ha_mem hbc_mem ⊢
        intro P hP hdP
        exact hy hP
          ((sq_add_sq_mem_minimalPrime_iff hP a (b * c)).mpr ⟨ha_mem hP hdP, hbc_mem hP hdP⟩)
      refine hle (Ideal.mem_minimalPrimeInter_iff.mpr fun P hP habcP ↦ ?_)
      obtain ⟨haP, hbcP⟩ := (sq_add_sq_mem_minimalPrime_iff hP a (b * c)).mp habcP
      rcases hP.1.1.mem_or_mem hbcP with hbP | hcP
      · exact hxIJ hP ((sq_add_sq_mem_minimalPrime_iff hP a b).mpr ⟨haP, hbP⟩)
      · exact hxIK hP ((sq_add_sq_mem_minimalPrime_iff hP a c).mpr ⟨haP, hcP⟩)
  }

/-- Bottom element $P_0 = \bot$ of $BZ^\circ(R)$ for a reduced $f$-ring $R$. -/
noncomputable instance instOrderBotBZZZeroIdeal [IsReduced R] :
    OrderBot (BZZZeroIdeal R) where
  bot := ⟨Ideal.minimalPrimeInter 0, ⟨0, rfl⟩⟩
  bot_le I x hx := by
    change x ∈ Ideal.minimalPrimeInter (0 : R) at hx
    have h0 : Ideal.minimalPrimeInter (0 : R) = ⊥ := by
      ext y
      simp only [Ideal.mem_minimalPrimeInter_iff, Ideal.mem_bot]
      refine ⟨fun hy ↦ ?_, fun hy P _ _ ↦ hy ▸ P.zero_mem⟩
      have hnil : y ∈ sInf (minimalPrimes R) :=
        Submodule.mem_sInf.mpr fun P hP ↦ hy hP P.zero_mem
      rw [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced] at hnil
      exact Ideal.mem_bot.mp hnil
    rw [h0, Ideal.mem_bot] at hx
    rw [hx]
    exact I.1.zero_mem

/-- Top element $P_1 = \top$ of $BZ^\circ(R)$ for a reduced $f$-ring $R$. -/
noncomputable instance instOrderTopBZZZeroIdeal [IsReduced R] :
    OrderTop (BZZZeroIdeal R) where
  top := ⟨Ideal.minimalPrimeInter 1, ⟨1, rfl⟩⟩
  le_top I x _ := by
    change x ∈ Ideal.minimalPrimeInter (1 : R)
    rw [Ideal.mem_minimalPrimeInter_iff]
    intro P hP h1P
    exact False.elim (hP.1.1.ne_top (Ideal.eq_top_of_isUnit_mem P h1P isUnit_one))

/-- Bounded order structure on $BZ^\circ(R)$. -/
noncomputable instance instBoundedOrderBZZZeroIdeal [IsReduced R] :
    BoundedOrder (BZZZeroIdeal R) where

/-- In a commutative $f$-ring $R$ with bounded inversion, $a^2 + b^2$ belongs to a maximal ideal
$\mathfrak{m}$ if and only if both $a \in \mathfrak{m}$ and $b \in \mathfrak{m}$. -/
theorem sq_add_sq_mem_maximal_iff [HasBoundedInversion R] {M : Ideal R} (hM : M.IsMaximal)
    (a b : R) : a ^ 2 + b ^ 2 ∈ M ↔ a ∈ M ∧ b ∈ M := by
  refine ⟨fun hab ↦ ?_, fun ⟨ha, hb⟩ ↦
    M.add_mem (by rw [sq]; exact M.mul_mem_left a ha) (by rw [sq]; exact M.mul_mem_left b hb)⟩
  suffices hleft : ∀ x y : R, x ^ 2 + y ^ 2 ∈ M → x ∈ M from
    ⟨hleft a b hab, hleft b a (by rwa [add_comm])⟩
  intro x y hxy
  by_contra hxM
  have hsup : M ⊔ Ideal.span {x} = ⊤ := by
    by_contra hne
    exact hxM ((hM.eq_of_le hne le_sup_left).symm ▸
      (le_sup_right : Ideal.span {x} ≤ M ⊔ Ideal.span {x}) (Ideal.mem_span_singleton_self x))
  rw [Ideal.eq_top_iff_one, Submodule.mem_sup] at hsup
  obtain ⟨m, hmM, s, hs, hms⟩ := hsup
  rw [Ideal.mem_span_singleton] at hs
  obtain ⟨r, rfl⟩ := hs
  have h1 : 1 + r ^ 2 * y ^ 2 ∈ M := by
    have heq : 1 + r ^ 2 * y ^ 2 = m * (1 + x * r) + r ^ 2 * (x ^ 2 + y ^ 2) := by
      calc 1 + r ^ 2 * y ^ 2 = (m + x * r) * (m + x * r) + r ^ 2 * y ^ 2 := by rw [hms, one_mul]
        _ = m * (m + x * r + x * r) + r ^ 2 * (x ^ 2 + y ^ 2) := by ring
        _ = m * (1 + x * r) + r ^ 2 * (x ^ 2 + y ^ 2) := by
          have hxr : m + x * r + x * r = 1 + x * r := congrArg (· + x * r) hms
          rw [hxr]
    rw [heq]
    exact M.add_mem (M.mul_mem_right _ hmM) (M.mul_mem_left _ hxy)
  have hu : IsUnit (1 + r ^ 2 * y ^ 2) := HasBoundedInversion.isUnit_of_one_le _
    (le_add_of_nonneg_right (mul_nonneg (Ring.IsFRing.sq_nonneg r) (Ring.IsFRing.sq_nonneg y)))
  exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M h1 hu)

/-- For a commutative $f$-ring $R$ with bounded inversion, $BZ(R)$ ordered by ideal inclusion
forms a distributive lattice with $M_a \wedge M_b = M_{ab}$ and $M_a \vee M_b = M_{a^2 + b^2}$. -/
noncomputable instance instDistribLatticeBZIdeal [HasBoundedInversion R] :
    DistribLattice (BZIdeal R) :=
  let lat : Lattice (BZIdeal R) := {
    le := fun I J ↦ I.1 ≤ J.1
    le_refl := fun _ ↦ le_rfl
    le_trans := fun _ _ _ ↦ le_trans
    le_antisymm := fun _ _ h1 h2 ↦ Subtype.ext (le_antisymm h1 h2)
    inf := fun I J ↦ ⟨I.1 ⊓ J.1, by
      obtain ⟨a, ha⟩ := I.2
      obtain ⟨b, hb⟩ := J.2
      refine ⟨a * b, ?_⟩
      rw [ha, hb]
      ext x
      simp only [Submodule.mem_inf, Ideal.mem_maximalIdealInter_iff]
      exact ⟨fun ⟨hax, hbx⟩ M hM habM ↦ (hM.isPrime.mem_or_mem habM).elim (hax hM) (hbx hM),
        fun habx ↦ ⟨fun M hM haM ↦ habx hM (M.mul_mem_right b haM),
          fun M hM hbM ↦ habx hM (M.mul_mem_left a hbM)⟩⟩⟩
    inf_le_left := fun _ _ ↦ inf_le_left
    inf_le_right := fun _ _ ↦ inf_le_right
    le_inf := fun _ _ _ h1 h2 ↦ le_inf h1 h2
    sup := fun I J ↦ ⟨Ideal.maximalIdealInter
        ((Classical.choose I.2) ^ 2 + (Classical.choose J.2) ^ 2),
      ⟨_, rfl⟩⟩
    le_sup_left := fun I J x hx ↦ by
      have ha : I.1 = Ideal.maximalIdealInter (Classical.choose I.2) := Classical.choose_spec I.2
      rw [ha] at hx
      rw [Ideal.mem_maximalIdealInter_iff] at hx ⊢
      intro M hM habM
      exact hx hM ((sq_add_sq_mem_maximal_iff hM _ _).mp habM).1
    le_sup_right := fun I J x hx ↦ by
      have hb : J.1 = Ideal.maximalIdealInter (Classical.choose J.2) := Classical.choose_spec J.2
      rw [hb] at hx
      rw [Ideal.mem_maximalIdealInter_iff] at hx ⊢
      intro M hM habM
      exact hx hM ((sq_add_sq_mem_maximal_iff hM _ _).mp habM).2
    sup_le := fun I J K hIK hJK ↦ by
      let a := Classical.choose I.2
      let b := Classical.choose J.2
      have ha : I.1 = Ideal.maximalIdealInter a := Classical.choose_spec I.2
      have hb : J.1 = Ideal.maximalIdealInter b := Classical.choose_spec J.2
      intro x hx
      rw [Ideal.mem_maximalIdealInter_iff] at hx
      have haK : a ∈ K.1 := hIK (ha ▸ Ideal.mem_maximalIdealInter_self a)
      have hbK : b ∈ K.1 := hJK (hb ▸ Ideal.mem_maximalIdealInter_self b)
      obtain ⟨c, hc⟩ := K.2
      rw [hc, Ideal.mem_maximalIdealInter_iff] at haK hbK ⊢
      intro M hM hcM
      exact hx hM ((sq_add_sq_mem_maximal_iff hM a b).mpr ⟨haK hM hcM, hbK hM hcM⟩)
  }
  {
    toLattice := lat
    le_sup_inf := fun I J K x hx ↦ by
      let a := Classical.choose I.2
      let b := Classical.choose J.2
      let c := Classical.choose K.2
      have ha : I.1 = Ideal.maximalIdealInter a := Classical.choose_spec I.2
      have hb : J.1 = Ideal.maximalIdealInter b := Classical.choose_spec J.2
      have hc : K.1 = Ideal.maximalIdealInter c := Classical.choose_spec K.2
      have hxIJ : x ∈ Ideal.maximalIdealInter (a ^ 2 + b ^ 2) := hx.1
      have hxIK : x ∈ Ideal.maximalIdealInter (a ^ 2 + c ^ 2) := hx.2
      rw [Ideal.mem_maximalIdealInter_iff] at hxIJ hxIK
      have hle : Ideal.maximalIdealInter (a ^ 2 + (b * c) ^ 2) ≤ (lat.sup I (lat.inf J K)).1 := by
        have h1 : lat.le I (lat.sup I (lat.inf J K)) := lat.le_sup_left I (lat.inf J K)
        have h2 : lat.le (lat.inf J K) (lat.sup I (lat.inf J K)) :=
          lat.le_sup_right I (lat.inf J K)
        have ha_mem : a ∈ (lat.sup I (lat.inf J K)).1 :=
          h1 (ha ▸ Ideal.mem_maximalIdealInter_self a)
        have hbc_mem : b * c ∈ (lat.sup I (lat.inf J K)).1 :=
          h2 ⟨J.1.mul_mem_right c (hb ▸ Ideal.mem_maximalIdealInter_self b),
            K.1.mul_mem_left b (hc ▸ Ideal.mem_maximalIdealInter_self c)⟩
        intro y hy
        rw [Ideal.mem_maximalIdealInter_iff] at hy
        obtain ⟨d, hd⟩ := (lat.sup I (lat.inf J K)).2
        rw [hd, Ideal.mem_maximalIdealInter_iff] at ha_mem hbc_mem ⊢
        intro M hM hdM
        exact hy hM
          ((sq_add_sq_mem_maximal_iff hM a (b * c)).mpr ⟨ha_mem hM hdM, hbc_mem hM hdM⟩)
      refine hle (Ideal.mem_maximalIdealInter_iff.mpr fun M hP habcM ↦ ?_)
      obtain ⟨haM, hbcM⟩ := (sq_add_sq_mem_maximal_iff hP a (b * c)).mp habcM
      rcases hP.isPrime.mem_or_mem hbcM with hbM | hcM
      · exact hxIJ hP ((sq_add_sq_mem_maximal_iff hP a b).mpr ⟨haM, hbM⟩)
      · exact hxIK hP ((sq_add_sq_mem_maximal_iff hP a c).mpr ⟨haM, hcM⟩)
  }

/-- Bottom element $M_0 = \bot$ of $BZ(R)$ for a commutative $f$-ring $R$ with bounded inversion. -/
noncomputable instance instOrderBotBZIdeal [HasBoundedInversion R] :
    OrderBot (BZIdeal R) where
  bot := ⟨Ideal.maximalIdealInter 0, ⟨0, rfl⟩⟩
  bot_le I x hx := by
    obtain ⟨a, ha⟩ := I.2
    rw [ha, Ideal.mem_maximalIdealInter_iff]
    intro M hM _
    exact Ideal.mem_maximalIdealInter_iff.mp hx hM M.zero_mem

/-- Top element $M_1 = \top$ of $BZ(R)$. -/
noncomputable instance instOrderTopBZIdeal [HasBoundedInversion R] :
    OrderTop (BZIdeal R) where
  top := ⟨Ideal.maximalIdealInter 1, ⟨1, rfl⟩⟩
  le_top I x _ := by
    change x ∈ Ideal.maximalIdealInter (1 : R)
    rw [Ideal.mem_maximalIdealInter_iff]
    intro M hM h1M
    exact False.elim (hM.ne_top (Ideal.eq_top_of_isUnit_mem M h1M isUnit_one))

/-- Bounded order structure on $BZ(R)$. -/
noncomputable instance instBoundedOrderBZIdeal [HasBoundedInversion R] :
    BoundedOrder (BZIdeal R) where

section LatticeAPI

/-- Order on $BZ^\circ(R)$ is ideal inclusion. -/
theorem bzZZeroIdeal_le_iff [IsReduced R] {I J : BZZZeroIdeal R} :
    I ≤ J ↔ I.1 ≤ J.1 :=
  Iff.rfl

/-- Underlying ideal of $\bot$ in $BZ^\circ(R)$. -/
theorem bzZZeroIdeal_bot_val [IsReduced R] :
    ((⊥ : BZZZeroIdeal R)).1 = Ideal.minimalPrimeInter 0 :=
  rfl

/-- Underlying ideal of $\top$ in $BZ^\circ(R)$. -/
theorem bzZZeroIdeal_top_val [IsReduced R] :
    ((⊤ : BZZZeroIdeal R)).1 = Ideal.minimalPrimeInter 1 :=
  rfl

/-- Meet in $BZ^\circ(R)$ is ideal intersection. -/
theorem bzZZeroIdeal_inf_val [IsReduced R] (I J : BZZZeroIdeal R) :
    (I ⊓ J).1 = I.1 ⊓ J.1 :=
  rfl

/-- Join formula $P_a \vee P_b = P_{a^2 + b^2}$ in $BZ^\circ(R)$. -/
theorem bzZZeroIdeal_sup_eq [IsReduced R] (a b : R) :
    let x₀ : BZZZeroIdeal R := ⟨Ideal.minimalPrimeInter a, ⟨a, rfl⟩⟩
    let y₀ : BZZZeroIdeal R := ⟨Ideal.minimalPrimeInter b, ⟨b, rfl⟩⟩
    x₀ ⊔ y₀ = (⟨Ideal.minimalPrimeInter (a ^ 2 + b ^ 2), ⟨_, rfl⟩⟩ : BZZZeroIdeal R) := by
  intro x₀ y₀
  refine le_antisymm (sup_le (fun x hx ↦ ?_) (fun x hx ↦ ?_)) (fun x hx ↦ ?_)
  · rw [Ideal.mem_minimalPrimeInter_iff] at hx ⊢
    intro P hP habP
    exact hx hP ((sq_add_sq_mem_minimalPrime_iff hP a b).mp habP).1
  · rw [Ideal.mem_minimalPrimeInter_iff] at hx ⊢
    intro P hP habP
    exact hx hP ((sq_add_sq_mem_minimalPrime_iff hP a b).mp habP).2
  · have ha : a ∈ (x₀ ⊔ y₀).1 :=
      (le_sup_left : x₀ ≤ x₀ ⊔ y₀) (Ideal.mem_minimalPrimeInter_self a)
    have hb : b ∈ (x₀ ⊔ y₀).1 :=
      (le_sup_right : y₀ ≤ x₀ ⊔ y₀) (Ideal.mem_minimalPrimeInter_self b)
    obtain ⟨c, hc⟩ := (x₀ ⊔ y₀).2
    rw [hc] at ha hb ⊢
    exact Ideal.mem_minimalPrimeInter_iff.mpr fun P hP hcP ↦
      Ideal.mem_minimalPrimeInter_iff.mp hx hP ((sq_add_sq_mem_minimalPrime_iff hP a b).mpr
        ⟨Ideal.mem_minimalPrimeInter_iff.mp ha hP hcP,
          Ideal.mem_minimalPrimeInter_iff.mp hb hP hcP⟩)

/-- Order on $BZ(R)$ is ideal inclusion. -/
theorem bzIdeal_le_iff [HasBoundedInversion R] {I J : BZIdeal R} :
    I ≤ J ↔ I.1 ≤ J.1 :=
  Iff.rfl

/-- Underlying ideal of $\bot$ in $BZ(R)$. -/
theorem bzIdeal_bot_val [HasBoundedInversion R] :
    ((⊥ : BZIdeal R)).1 = Ideal.maximalIdealInter 0 :=
  rfl

/-- Underlying ideal of $\top$ in $BZ(R)$. -/
theorem bzIdeal_top_val [HasBoundedInversion R] :
    ((⊤ : BZIdeal R)).1 = Ideal.maximalIdealInter 1 :=
  rfl

/-- Meet in $BZ(R)$ is ideal intersection. -/
theorem bzIdeal_inf_val [HasBoundedInversion R] (I J : BZIdeal R) :
    (I ⊓ J).1 = I.1 ⊓ J.1 :=
  rfl

/-- Join formula $M_a \vee M_b = M_{a^2 + b^2}$ in $BZ(R)$. -/
theorem bzIdeal_sup_eq [HasBoundedInversion R] (a b : R) :
    let x₀ : BZIdeal R := ⟨Ideal.maximalIdealInter a, ⟨a, rfl⟩⟩
    let y₀ : BZIdeal R := ⟨Ideal.maximalIdealInter b, ⟨b, rfl⟩⟩
    x₀ ⊔ y₀ = (⟨Ideal.maximalIdealInter (a ^ 2 + b ^ 2), ⟨_, rfl⟩⟩ : BZIdeal R) := by
  intro x₀ y₀
  refine le_antisymm (sup_le (fun x hx ↦ ?_) (fun x hx ↦ ?_)) (fun x hx ↦ ?_)
  · rw [Ideal.mem_maximalIdealInter_iff] at hx ⊢
    intro M hM habM
    exact hx hM ((sq_add_sq_mem_maximal_iff hM a b).mp habM).1
  · rw [Ideal.mem_maximalIdealInter_iff] at hx ⊢
    intro M hM habM
    exact hx hM ((sq_add_sq_mem_maximal_iff hM a b).mp habM).2
  · have ha : a ∈ (x₀ ⊔ y₀).1 :=
      (le_sup_left : x₀ ≤ x₀ ⊔ y₀) (Ideal.mem_maximalIdealInter_self a)
    have hb : b ∈ (x₀ ⊔ y₀).1 :=
      (le_sup_right : y₀ ≤ x₀ ⊔ y₀) (Ideal.mem_maximalIdealInter_self b)
    obtain ⟨c, hc⟩ := (x₀ ⊔ y₀).2
    rw [hc] at ha hb ⊢
    exact Ideal.mem_maximalIdealInter_iff.mpr fun M hM hcM ↦
      Ideal.mem_maximalIdealInter_iff.mp hx hM ((sq_add_sq_mem_maximal_iff hM a b).mpr
        ⟨Ideal.mem_maximalIdealInter_iff.mp ha hM hcM,
          Ideal.mem_maximalIdealInter_iff.mp hb hM hcM⟩)

end LatticeAPI

end FRingProperties

end FRingInstancesAndLattices

end Papers.arxiv_2509_07830
