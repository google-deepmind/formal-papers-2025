module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhixon Macías, "On continuous polynomials
   of the Macías space", arXiv:2503.17611 (arXiv:2503.17611v2),
   https://arxiv.org/abs/2503.17611v2. Original paper copyright (c) 2025 Jhixon Macías, licensed
   under Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Topology.Instances.ArithmeticTopology
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import PaperLib.NumberTheory.Padics.CasselsEmbedding
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Congruence-Preserving Maps and Polynomial Continuity on the Macías Space

This module formalizes the foundational continuity criterion for polynomials and
congruence-preserving self-maps of the Macías space `MaciasSpace` (`M(ℕ)`):

1. **Positive polynomial evaluation map**: every nonzero polynomial `f : Polynomial ℕ` maps `ℕ+`
   into `ℕ+` (`eval_pos_of_ne_zero`), inducing a self-map `polyMap f hf : MaciasSpace → MaciasSpace`
   that preserves congruences modulo every positive integer (`polyMap_modEq`).
2. **Arithmetic density tools**: equivalence between infinitude and density for nonempty subsets
   of primes (`dense_iff_infinite_of_nonempty_prime_subset`), Dirichlet's theorem on primes in
   coprime arithmetic progressions (`dirichlet_arithProg_primes_infinite`), and Schur's theorem on
   infinitely many prime divisors of nonconstant polynomials (`schur_prime_divisors_infinite`).
3. **Preimage characterization of continuity**: a congruence-preserving self-map
   `f : MaciasSpace → MaciasSpace` (and in particular every nonzero polynomial `polyMap f hf`) is
   continuous if and only if for every prime `p`, the preimage `f ⁻¹' σ_p` equals `σ_p`,
   `Set.univ`, or `∅` (`continuous_iff_of_congruence_preserving`, `continuous_poly_iff`), together
   with non-continuity of `x^2 + x` (`not_continuous_example_one`) and `x^2 + 4x + 2`
   (`not_continuous_example_two`).

## Main declarations

- `Papers.arxiv_2503_17611.eval_pos_of_ne_zero`
- `Papers.arxiv_2503_17611.polyMap`
- `Papers.arxiv_2503_17611.polyMap_modEq`
- `Papers.arxiv_2503_17611.dense_iff_infinite_of_nonempty_prime_subset`
- `Papers.arxiv_2503_17611.dirichlet_arithProg_primes_infinite`
- `Papers.arxiv_2503_17611.schur_prime_divisors_infinite`
- `Papers.arxiv_2503_17611.continuous_iff_of_congruence_preserving`
- `Papers.arxiv_2503_17611.continuous_poly_iff`
- `Papers.arxiv_2503_17611.not_continuous_example_one`
- `Papers.arxiv_2503_17611.not_continuous_example_two`

## Source correspondence

- Specification file: `refcon.tex` (`arXiv:2503.17611v2`):
  - `\label{eq2}`: `eval_pos_of_ne_zero`, `polyMap`.
  - `\label{mainlema}`: `dense_iff_infinite_of_nonempty_prime_subset`.
  - `\label{thdirichlet}`: `dirichlet_arithProg_primes_infinite`.
  - `\label{schurtheorem}`: `schur_prime_divisors_infinite`.
  - `\label{ejem1}`: `not_continuous_example_one`.
  - `\label{ejem2}`: `not_continuous_example_two`.
  - `\label{mainth}`: `continuous_poly_iff`.
  - `\label{thfinal}`: `continuous_iff_of_congruence_preserving`.

## Formalization Notes

See `README.md#formalization-notes` for a statement discrepancy in Section 4 (`refcon.tex`,
`arXiv:2503.17611v2`) regarding shifted exponential functions $x \mapsto a^x + b$ at $a = 1$.
-/

@[expose] public section

namespace Papers.arxiv_2503_17611

open Set Topology

/-! ### Positive Polynomial Evaluation on `MaciasSpace` -/

/-- Every nonzero polynomial with nonnegative integer coefficients takes strictly positive values on
all positive integers. -/
theorem eval_pos_of_ne_zero (f : Polynomial ℕ) (hf : f ≠ 0) {x : ℕ} (hx : 0 < x) :
    0 < f.eval x := by
  have hmem : f.natDegree ∈ f.support := Polynomial.natDegree_mem_support_of_ne_zero hf
  have hterm : 0 < f.coeff f.natDegree * x ^ f.natDegree :=
    mul_pos (Nat.pos_of_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hf)) (pow_pos hx _)
  have hle : f.coeff f.natDegree * x ^ f.natDegree ≤ f.eval x := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    exact Finset.single_le_sum (fun n _ ↦ Nat.zero_le (f.coeff n * x ^ n)) hmem
  exact lt_of_lt_of_le hterm hle

/-- Evaluation of a nonzero polynomial `f : Polynomial ℕ` as a self-map of `MaciasSpace`. -/
def polyMap (f : Polynomial ℕ) (hf : f ≠ 0) (x : MaciasSpace) : MaciasSpace :=
  MaciasSpace.ofNat (f.eval x.natVal) (eval_pos_of_ne_zero f hf x.natVal_pos)

/-- Definitional unfolding of `polyMap`. -/
theorem polyMap_def (f : Polynomial ℕ) (hf : f ≠ 0) (x : MaciasSpace) :
    polyMap f hf x =
      MaciasSpace.ofNat (f.eval x.natVal) (eval_pos_of_ne_zero f hf x.natVal_pos) :=
  rfl

@[simp, grind =]
theorem natVal_polyMap (f : Polynomial ℕ) (hf : f ≠ 0) (x : MaciasSpace) :
    (polyMap f hf x).natVal = f.eval x.natVal :=
  rfl

@[simp, grind =]
theorem polyMap_const (a : ℕ) (ha : a ≠ 0) (x : MaciasSpace) :
    polyMap (a : Polynomial ℕ) (by simpa using ha) x =
      MaciasSpace.ofNat a (Nat.pos_of_ne_zero ha) := by
  apply MaciasSpace.natVal_injective
  simp

@[simp, grind =]
theorem polyMap_mul (f g : Polynomial ℕ) (hf : f ≠ 0) (hg : g ≠ 0) (x : MaciasSpace) :
    polyMap (f * g) (mul_ne_zero hf hg) x = polyMap f hf x * polyMap g hg x := by
  apply MaciasSpace.natVal_injective
  simp

/-- Every polynomial `f : Polynomial ℕ` preserves congruences modulo every positive integer. -/
theorem polyMap_modEq (f : Polynomial ℕ) (hf : f ≠ 0) (n : ℕ+) (x y : MaciasSpace)
    (h : x.natVal ≡ y.natVal [MOD (n : ℕ)]) :
    (polyMap f hf x).natVal ≡ (polyMap f hf y).natVal [MOD (n : ℕ)] := by
  simp only [natVal_polyMap]
  have hn_dvd : ((n : ℕ) : ℤ) ∣ (x.natVal : ℤ) - (y.natVal : ℤ) :=
    Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h.symm)
  have hdvd : (x.natVal : ℤ) - (y.natVal : ℤ) ∣
      ((f.eval x.natVal : ℕ) : ℤ) - ((f.eval y.natVal : ℕ) : ℤ) := by
    have hpoly : (x.natVal : ℤ) - (y.natVal : ℤ) ∣
        (f.map Int.ofNatHom).eval (x.natVal : ℤ) -
        (f.map Int.ofNatHom).eval (y.natVal : ℤ) :=
      Polynomial.sub_dvd_eval_sub (x.natVal : ℤ) (y.natVal : ℤ) (f.map Int.ofNatHom)
    simpa [Polynomial.eval_map] using hpoly
  exact (Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr (dvd_trans hn_dvd hdvd))).symm

/-! ### Prime Density and Divisor Lemmas -/

/-- A nonempty subset of prime numbers is dense in `MaciasSpace` if and only if it is infinite. -/
theorem dense_iff_infinite_of_nonempty_prime_subset {A : Set MaciasSpace}
    (hne : A.Nonempty) (hprime : ∀ x ∈ A, x.natVal.Prime) :
    Dense A ↔ A.Infinite := by
  constructor
  · intro hdense hfin
    obtain ⟨p₀, hp₀A⟩ := hne
    let M : ℕ+ := ⟨∏ x ∈ hfin.toFinset, x.natVal,
      Finset.prod_pos fun x hx ↦ (hprime x (hfin.mem_toFinset.mp hx)).pos⟩
    have hp₀_dvd : p₀.natVal ∣ (M : ℕ) :=
      Finset.dvd_prod_of_mem (fun x : MaciasSpace ↦ x.natVal) (hfin.mem_toFinset.mpr hp₀A)
    have hM_gt : 1 < (M : ℕ) :=
      lt_of_lt_of_le (hprime p₀ hp₀A).one_lt (Nat.le_of_dvd M.pos hp₀_dvd)
    obtain ⟨q, hqσ, hqA⟩ :=
      dense_iff_inter_open.mp hdense (MaciasSpace.sigma M) (MaciasSpace.isOpen_sigma M)
        (MaciasSpace.sigma_nonempty M)
    have hqdvd : q.natVal ∣ (M : ℕ) :=
      Finset.dvd_prod_of_mem (fun x : MaciasSpace ↦ x.natVal) (hfin.mem_toFinset.mpr hqA)
    exact (hprime q hqA).not_dvd_one (hqσ.gcd_eq_one ▸ Nat.dvd_gcd hqdvd dvd_rfl)
  · exact (MaciasSpace.dense_iff_infinite_of_subset_prime hprime).mpr

/-- **Dirichlet's theorem on primes in arithmetic progressions**: if `gcd(n, m) = 1`, then the
progression `m + n * ℕ` contains infinitely many prime numbers. -/
theorem dirichlet_arithProg_primes_infinite (n m : ℕ+)
    (hcop : Nat.Coprime (n : ℕ) (m : ℕ)) :
    {p : MaciasSpace | p.natVal.Prime ∧ p ∈ MaciasSpace.arithProg m n}.Infinite := by
  intro hfin
  let M : ℕ := ∑ x ∈ hfin.toFinset, x.natVal
  obtain ⟨p, hgt, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max M (m : ℕ)) n.ne_zero hcop.symm
  have hm_le : (m : ℕ) ≤ p := le_of_lt (lt_of_le_of_lt (le_max_right M (m : ℕ)) hgt)
  have hp_mem : MaciasSpace.ofNat p hp.pos ∈
      {p : MaciasSpace | p.natVal.Prime ∧ p ∈ MaciasSpace.arithProg m n} :=
    ⟨hp, MaciasSpace.mem_arithProg_iff.mpr
      (PNat.mem_arithProg_iff_le_and_modEq.mpr ⟨hm_le, hmod⟩)⟩
  have hleM : p ≤ M :=
    Finset.single_le_sum (fun z _ ↦ Nat.zero_le z.natVal) (hfin.mem_toFinset.mpr hp_mem)
  exact absurd hgt (not_lt.mpr (le_trans hleM (le_max_left M (m : ℕ))))

/-- **Schur's theorem**: for every nonconstant polynomial `f : Polynomial ℕ`, infinitely many primes
divide `f(n)` for some `n : ℕ+`. -/
theorem schur_prime_divisors_infinite (f : Polynomial ℕ) (hf : 0 < f.natDegree) :
    {p : ℕ | p.Prime ∧ ∃ n : ℕ+, f.eval (n : ℕ) ≠ 0 ∧ p ∣ f.eval (n : ℕ)}.Infinite := by
  have hf0 : f ≠ 0 := fun h ↦ by simp [h] at hf
  rw [Set.infinite_iff_exists_gt]
  intro B
  let fℤ : Polynomial ℤ := f.map Int.ofNatHom
  have hfℤ : 0 < fℤ.natDegree := by
    have hinj : Function.Injective (Int.ofNatHom : ℕ →+* ℤ) := fun _ _ ↦ Int.ofNat.inj
    simpa [fℤ, Polynomial.natDegree_map_eq_of_injective hinj] using hf
  obtain ⟨p, hp, hBp, x, hx⟩ := Padic.exists_prime_gt_and_dvd_eval fℤ hfℤ B
  have hpZ : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
  have hpZ_ne : (p : ℤ) ≠ 0 := hpZ.ne'
  let r : ℕ := (x % (p : ℤ)).toNat
  have hr_nonneg : 0 ≤ x % (p : ℤ) := Int.emod_nonneg x hpZ_ne
  have hr_cast : (r : ℤ) = x % (p : ℤ) := Int.toNat_of_nonneg hr_nonneg
  let n : ℕ+ := if hr0 : r = 0 then ⟨p, hp.pos⟩ else ⟨r, Nat.pos_of_ne_zero hr0⟩
  have hn_dvd : (p : ℤ) ∣ ((n : ℕ) : ℤ) - x := by
    have hdiv := Int.mul_ediv_add_emod x (p : ℤ)
    by_cases hr0 : r = 0
    · simp only [n, hr0, ↓reduceDIte, PNat.mk_coe]
      rw [← hr_cast, hr0, Nat.cast_zero, add_zero] at hdiv
      exact ⟨1 - x / (p : ℤ), by linear_combination hdiv⟩
    · simp only [n, hr0, ↓reduceDIte, PNat.mk_coe]
      rw [← hr_cast] at hdiv
      exact ⟨-(x / (p : ℤ)), by linear_combination hdiv⟩
  have hsub_eval : ((n : ℕ) : ℤ) - x ∣
      fℤ.eval ((n : ℕ) : ℤ) - fℤ.eval x :=
    Polynomial.sub_dvd_eval_sub ((n : ℕ) : ℤ) x fℤ
  have hpdvd_fn : (p : ℤ) ∣ fℤ.eval ((n : ℕ) : ℤ) := by
    have hdiff := dvd_trans hn_dvd hsub_eval
    have hsum := dvd_add hx hdiff
    rwa [add_sub_cancel] at hsum
  have hcast : fℤ.eval ((n : ℕ) : ℤ) = ((f.eval (n : ℕ) : ℕ) : ℤ) := by
    simp [fℤ, Polynomial.eval_map]
  rw [hcast, Int.natCast_dvd_natCast] at hpdvd_fn
  exact ⟨p, ⟨hp, n, (eval_pos_of_ne_zero f hf0 n.pos).ne', hpdvd_fn⟩, hBp⟩

/-! ### Preimage Characterization of Continuity in `MaciasSpace` -/

private lemma preimage_sigma_eq_of_isOpen_of_cong (f : MaciasSpace → MaciasSpace)
    (hcong : ∀ (n : ℕ+) (x y : MaciasSpace),
      x.natVal ≡ y.natVal [MOD (n : ℕ)] →
      (f x).natVal ≡ (f y).natVal [MOD (n : ℕ)])
    (hcont : Continuous f) (p : ℕ) (hp : p.Prime) :
    f ⁻¹' MaciasSpace.sigma ⟨p, hp.pos⟩ = MaciasSpace.sigma ⟨p, hp.pos⟩ ∨
    f ⁻¹' MaciasSpace.sigma ⟨p, hp.pos⟩ = Set.univ ∨
    f ⁻¹' MaciasSpace.sigma ⟨p, hp.pos⟩ = ∅ := by
  let pPos : ℕ+ := ⟨p, hp.pos⟩
  let S : Set MaciasSpace := f ⁻¹' MaciasSpace.sigma pPos
  by_cases hS_empty : S = ∅
  · exact Or.inr (Or.inr hS_empty)
  by_cases hS_sigma : S = MaciasSpace.sigma pPos
  · exact Or.inl hS_sigma
  by_cases hS_univ : S = Set.univ
  · exact Or.inr (Or.inl hS_univ)
  exfalso
  have hS_open : IsOpen S := (MaciasSpace.isOpen_sigma pPos).preimage hcont
  by_cases hex : ∃ x ∈ MaciasSpace.sigma pPos, x ∉ S
  · obtain ⟨x, hxσ, hxS⟩ := hex
    have hcop : Nat.Coprime (x.val : ℕ) (pPos : ℕ) := hxσ.symm
    have hdense : Dense (MaciasSpace.arithProg x.val pPos) :=
      MaciasSpace.dense_arithProg_of_coprime hcop
    have hne_S : S.Nonempty := Set.nonempty_iff_ne_empty.mpr hS_empty
    obtain ⟨y, hyS, hy_ap⟩ := dense_iff_inter_open.mp hdense S hS_open hne_S
    have hmod_xy : y.natVal ≡ x.natVal [MOD (pPos : ℕ)] :=
      (PNat.mem_arithProg_iff_le_and_modEq.mp (MaciasSpace.mem_arithProg_iff.mp hy_ap)).2
    have hmod_f : (f y).natVal ≡ (f x).natVal [MOD (pPos : ℕ)] :=
      hcong pPos y x hmod_xy
    have hpx : ¬ Nat.Coprime p (f x).natVal := hxS
    have hpdvd_x : p ∣ (f x).natVal := by
      by_contra hndvd
      exact hpx (hp.coprime_iff_not_dvd.mpr hndvd)
    have hpdvd_y : p ∣ (f y).natVal := by
      have hmod' : (f y).natVal ≡ (f x).natVal [MOD p] := hmod_f
      exact (Nat.ModEq.dvd_iff hmod' dvd_rfl).mpr hpdvd_x
    have hy_cop : Nat.Coprime p (f y).natVal := hyS
    exact hp.not_dvd_one (hy_cop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hpdvd_y)
  · push Not at hex
    have hsub : MaciasSpace.sigma pPos ⊆ S := hex
    have hnot_sub : ¬ S ⊆ MaciasSpace.sigma pPos := fun hss ↦
      hS_sigma (Set.Subset.antisymm hss hsub)
    obtain ⟨z, hzS, hz_not_σ⟩ := Set.not_subset.mp hnot_sub
    have hpdvd_z : p ∣ z.natVal := by
      by_contra hndvd
      exact hz_not_σ (hp.coprime_iff_not_dvd.mpr hndvd)
    have hndvd_fz : ¬ p ∣ (f z).natVal := fun hdvd ↦
      hp.not_dvd_one ((hzS : Nat.Coprime p (f z).natVal).gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
    apply hS_univ
    ext w
    simp only [Set.mem_univ, iff_true]
    by_cases hwσ : w ∈ MaciasSpace.sigma pPos
    · exact hsub hwσ
    · have hpdvd_w : p ∣ w.natVal := by
        by_contra hndvd
        exact hwσ (hp.coprime_iff_not_dvd.mpr hndvd)
      have hmod_wz : w.natVal ≡ z.natVal [MOD (pPos : ℕ)] :=
        Nat.modEq_of_dvd (dvd_sub (Int.natCast_dvd_natCast.mpr hpdvd_z)
          (Int.natCast_dvd_natCast.mpr hpdvd_w))
      have hmod_f : (f w).natVal ≡ (f z).natVal [MOD p] := hcong pPos w z hmod_wz
      have hndvd_fw : ¬ p ∣ (f w).natVal := fun hdvd ↦
        hndvd_fz ((Nat.ModEq.dvd_iff hmod_f dvd_rfl).mp hdvd)
      exact hp.coprime_iff_not_dvd.mpr hndvd_fw

/-- **General preimage continuity criterion**: a congruence-preserving self-map
`f : MaciasSpace → MaciasSpace` is continuous if and only if for every prime `p`,
`f ⁻¹' σ_p ∈ {σ_p, Set.univ, ∅}`. -/
theorem continuous_iff_of_congruence_preserving (f : MaciasSpace → MaciasSpace)
    (hcong : ∀ (n : ℕ+) (x y : MaciasSpace),
      x.natVal ≡ y.natVal [MOD (n : ℕ)] →
      (f x).natVal ≡ (f y).natVal [MOD (n : ℕ)]) :
    Continuous f ↔
      ∀ (p : ℕ) (hp : p.Prime),
        f ⁻¹' MaciasSpace.sigma ⟨p, hp.pos⟩ = MaciasSpace.sigma ⟨p, hp.pos⟩ ∨
        f ⁻¹' MaciasSpace.sigma ⟨p, hp.pos⟩ = Set.univ ∨
        f ⁻¹' MaciasSpace.sigma ⟨p, hp.pos⟩ = ∅ := by
  constructor
  · intro hcont p hp
    exact preimage_sigma_eq_of_isOpen_of_cong f hcong hcont p hp
  · intro hpre
    rw [continuous_generateFrom_iff]
    rintro U ⟨k, rfl⟩
    have hsigma_eq : MaciasSpace.sigma k =
        ⋂ p ∈ (k : ℕ).primeFactors,
          if hp : p.Prime then MaciasSpace.sigma ⟨p, hp.pos⟩ else Set.univ := by
      rw [MaciasSpace.sigma_eq_biInter_primeFactors k]
      ext x
      simp only [Set.mem_iInter]
      refine ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
      · simp only [Nat.prime_of_mem_primeFactors hp, ↓reduceDIte]
        exact h p hp
      · have h' := h p hp
        simpa only [Nat.prime_of_mem_primeFactors hp, ↓reduceDIte] using h'
    rw [hsigma_eq]
    induction (k : ℕ).primeFactors using Finset.induction with
    | empty =>
      simp
    | @insert q S hq ih =>
      have heq : f ⁻¹' ⋂ p ∈ insert q S,
            (if hp : p.Prime then MaciasSpace.sigma ⟨p, hp.pos⟩ else Set.univ) =
          (f ⁻¹' if hp : q.Prime then MaciasSpace.sigma ⟨q, hp.pos⟩ else Set.univ) ∩
            (f ⁻¹' ⋂ p ∈ S,
              if hp : p.Prime then MaciasSpace.sigma ⟨p, hp.pos⟩ else Set.univ) := by
        ext x
        simp
      rw [heq]
      refine IsOpen.inter ?_ ih
      by_cases hq' : q.Prime
      · simp only [hq', ↓reduceDIte]
        rcases hpre q hq' with h1 | h2 | h3
        · rw [h1]
          exact MaciasSpace.isOpen_sigma _
        · rw [h2]
          exact isOpen_univ
        · rw [h3]
          exact isOpen_empty
      · rw [dite_eq_right (fun h ↦ absurd h hq'), Set.preimage_univ]
        exact isOpen_univ

/-- **Preimage characterization of polynomial continuity**: a nonzero polynomial
`f : Polynomial ℕ` induces a continuous map on `MaciasSpace` if and only if for every prime `p`,
the preimage of `σ_p` equals `σ_p`, `Set.univ`, or `∅`. -/
theorem continuous_poly_iff (f : Polynomial ℕ) (hf : f ≠ 0) :
    Continuous (polyMap f hf) ↔
      ∀ (p : ℕ) (hp : p.Prime),
        polyMap f hf ⁻¹' MaciasSpace.sigma ⟨p, hp.pos⟩ =
          MaciasSpace.sigma ⟨p, hp.pos⟩ ∨
        polyMap f hf ⁻¹' MaciasSpace.sigma ⟨p, hp.pos⟩ = Set.univ ∨
        polyMap f hf ⁻¹' MaciasSpace.sigma ⟨p, hp.pos⟩ = ∅ :=
  continuous_iff_of_congruence_preserving (polyMap f hf) (polyMap_modEq f hf)

/-! ### Non-Continuous Polynomial Examples -/

private lemma not_continuous_of_witnesses (f : Polynomial ℕ) (hf : f ≠ 0)
    (p : ℕ) (hp : p.Prime) (x₁ x₂ : ℕ) (hx₁_pos : 0 < x₁) (hx₂_pos : 0 < x₂)
    (hx₁ : Nat.Coprime p (f.eval x₁))
    (hx₂ : p ∣ f.eval x₂)
    (hx₂σ : Nat.Coprime p x₂) :
    ¬ Continuous (polyMap f hf) := by
  rw [continuous_poly_iff]
  intro hpre
  let z₁ : MaciasSpace := MaciasSpace.ofNat x₁ hx₁_pos
  let z₂ : MaciasSpace := MaciasSpace.ofNat x₂ hx₂_pos
  have hz₁_mem : z₁ ∈ polyMap f hf ⁻¹' MaciasSpace.sigma ⟨p, hp.pos⟩ := hx₁
  have hz₂_not : z₂ ∉ polyMap f hf ⁻¹' MaciasSpace.sigma ⟨p, hp.pos⟩ := by
    intro h
    have hcop : Nat.Coprime p (f.eval x₂) := h
    exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hx₂)
  rcases hpre p hp with h1 | h2 | h3
  · rw [h1] at hz₂_not
    exact hz₂_not hx₂σ
  · rw [h2] at hz₂_not
    exact hz₂_not (Set.mem_univ _)
  · rw [h3] at hz₁_mem
    exact hz₁_mem

/-- Non-continuity of `f(x) = x^2 + x` in `MaciasSpace`, witnessed at the prime `7` by `x = 1`
(`f(1) = 2`, coprime to `7`) and `x = 6` (`f(6) = 42`, divisible by `7`). -/
theorem not_continuous_example_one :
    ¬ Continuous (polyMap (Polynomial.X ^ 2 + Polynomial.X)
      (fun h ↦ by simpa using congrArg (Polynomial.eval 1) h)) :=
  not_continuous_of_witnesses (Polynomial.X ^ 2 + Polynomial.X)
    (fun h ↦ by simpa using congrArg (Polynomial.eval 1) h) 7 Nat.prime_seven 1 6
    (by decide) (by decide)
    (by simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      Nat.reduceAdd, Nat.coprime_two_right]; decide)
    (by simp) (by decide)

/-- Non-continuity of `f(x) = x^2 + 4x + 2` in `MaciasSpace`, witnessed at the prime `7` by
`x = 3` (`f(3) = 23`, coprime to `7`) and `x = 1` (`f(1) = 7`, divisible by `7`). -/
theorem not_continuous_example_two :
    ¬ Continuous (polyMap (Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X + Polynomial.C 2)
      (fun h ↦ by simpa using congrArg (Polynomial.eval 1) h)) :=
  not_continuous_of_witnesses
    (Polynomial.X ^ 2 + Polynomial.C 4 * Polynomial.X + Polynomial.C 2)
    (fun h ↦ by simpa using congrArg (Polynomial.eval 1) h) 7 Nat.prime_seven 3 1
    (by decide) (by decide)
    (by simp only [eq_natCast, Nat.cast_ofNat, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Nat.reducePow, Polynomial.eval_mul, Polynomial.eval_ofNat,
      Nat.reduceMul, Nat.reduceAdd]; decide)
    (by simp) (by decide)

end Papers.arxiv_2503_17611
