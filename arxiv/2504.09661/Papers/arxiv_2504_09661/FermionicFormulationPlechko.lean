module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci,
   Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu,
   Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin,
   Yunus Emre Yıldırım, Reyhan Yumuşak, "Ising 100: review of solutions", arXiv:2504.09661 (v1),
   https://arxiv.org/abs/2504.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2504_09661.FermionicFormulationGrassmann
public import Papers.arxiv_2504_09661.LatticeIsing

import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading

/-!
# Plechko Fermionic Factorization, Mirror Ordering, and Local Samuel Vertices

Formalization of Section 5 (`chapter:5`, lines 3137–3503) of "Ising 100: review of solutions"
(`arXiv:2504.09661v1`), building on `Papers.«arxiv-2504.09661».FermionicFormulationGrassmann`
and `Papers.«arxiv-2504.09661».LatticeIsing`.

## Main declarations
- `plechko_single_bond`, `plechko_multi_bond`, `mirror_order_prod`, `grassmannInt_mirror_order`,
  `grassmannInt_shift_linear_factor`:
  Plechko Grassmann bond factorization, algebraic and Berezin mirror ordering, and antiperiodic
  boundary shift under even-rank Berezin integration.
- `plechkoRingMat`, `det_plechkoRingMat`, `plechko_ring_fermionization`,
  `plechko_ring_partition_eq`:
  exact fermionization of the 1D periodic Ising ring linking `chainClosedPartition` to a
  quadratic Grassmann Berezin integral and the antiperiodic ring determinant $1 + t^L$.
- `plechko_site_spin_average`, `plechko_site_exp_eq`, `plechko_site_spin_average_eq_exp`,
  `plechko_site_spin_average_ising`:
  exact 2D four-bond vertex spin averaging and its identity with the quadratic Grassmann
  exponential $\exp_2(\sum_{i < j} a_i a_j)$.
- `brokenHoriz`, `brokenVert`, `torusPartition_lowTemp_expansion`,
  `torusPartition_lowTemp_two_factor`, `samuelLocalAction`, `grassmannInt_samuelLocalAction`,
  `grassmannInt_samuelLocalAction_ising`:
  low-temperature domain-wall expansion of `torusPartition` and Samuel local vertex saturation.

## Source correspondence
- Section 5 (`chapter:5`, lines 3137–3503) of `arXiv:2504.09661v1`.

## Formalization notes
Section 5 compiled-source discrepancies (lines 3286/3361–3364 and 3488/3500) are documented in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_09661

open Real Complex ProbabilityTheory
open scoped Matrix

/-! ### 1. Plechko Bond Factorization, Mirror Ordering & Antiperiodic Boundary Shift -/

/-- **Plechko single-bond Grassmann factorization** (eqs. 3164, 3167): for any Ising spins
$s_1, s_2$ and complex bond weight $t$,
$$\int d\eta^O d\eta^X\, e^{\eta^O \eta^X} (1 + s_1 \eta^O)(1 + t s_2 \eta^X)
  = 1 + t s_1 s_2.$$ -/
theorem plechko_single_bond (s₁ s₂ : Bool) (t : ℂ) :
    grassmannInt 2
        (grassmannExp 1 (grassmannGen 0 * grassmannGen 1) *
          (1 + (isingSpin s₁ : ℂ) • grassmannGen 0) *
          (1 + (t * (isingSpin s₂ : ℂ)) • grassmannGen 1)) =
      1 + t * (isingSpin s₁ : ℂ) * (isingSpin s₂ : ℂ) := by
  let g₀ : GrassmannAlg 2 := grassmannGen 0
  let g₁ : GrassmannAlg 2 := grassmannGen 1
  have hg₀₁₀ : g₀ * g₁ * g₀ = 0 := by
    rw [mul_assoc, grassmannGen_anticomm 1 0, mul_neg, ← mul_assoc, grassmannGen_sq, zero_mul,
      neg_zero]
  have hg₀₁₁ : g₀ * g₁ * g₁ = 0 := by
    rw [mul_assoc, grassmannGen_sq, mul_zero]
  have hexpand :
      grassmannExp 1 (g₀ * g₁) * (1 + (isingSpin s₁ : ℂ) • g₀) *
          (1 + (t * (isingSpin s₂ : ℂ)) • g₁) =
        1 + (isingSpin s₁ : ℂ) • g₀ + (t * (isingSpin s₂ : ℂ)) • g₁ +
          (1 + t * (isingSpin s₁ : ℂ) * (isingSpin s₂ : ℂ)) • (g₀ * g₁) := by
    rw [grassmannExp_one]
    have h1 : (1 + g₀ * g₁) * (1 + (isingSpin s₁ : ℂ) • g₀) =
        1 + (isingSpin s₁ : ℂ) • g₀ + g₀ * g₁ := by
      simp only [add_mul, mul_add, one_mul, mul_one, mul_smul_comm, hg₀₁₀, add_zero]
      abel
    rw [h1]
    simp only [add_mul, mul_add, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, smul_add,
      smul_smul, hg₀₁₁, add_zero, add_smul, one_smul]
    have hmul : (t * (isingSpin s₂ : ℂ)) * (isingSpin s₁ : ℂ) =
        t * (isingSpin s₁ : ℂ) * (isingSpin s₂ : ℂ) := by ring
    rw [hmul]
    abel
  have h0 : grassmannInt 2 (1 : GrassmannAlg 2) = 0 :=
    CliffordAlgebra.berezinIntegral_eq_zero_of_mem_filtration _ _ (by omega : 0 < 2)
      (CliffordAlgebra.algebraMap_mem_filtration _ 1 0)
  have hg0 : grassmannInt 2 g₀ = 0 :=
    CliffordAlgebra.berezinIntegral_eq_zero_of_mem_filtration _ _ (by omega : 1 < 2)
      (CliffordAlgebra.ι_mem_filtration_one _ _)
  have hg1 : grassmannInt 2 g₁ = 0 :=
    CliffordAlgebra.berezinIntegral_eq_zero_of_mem_filtration _ _ (by omega : 1 < 2)
      (CliffordAlgebra.ι_mem_filtration_one _ _)
  rw [hexpand, map_add, map_add, map_add, map_smul, map_smul, map_smul, h0, hg0, hg1,
    grassmannInt_fin_two_pair]
  simp

private lemma list_prod_add_sub_mem_filtration_local {N : ℕ} :
    ∀ (l : List (GrassmannAlg N × GrassmannAlg N)),
      (∀ p ∈ l, p.1 ∈ CliffordAlgebra.filtration (0 : QuadraticForm ℂ (Fin N → ℂ)) 2 ∧
        p.2 ∈ CliffordAlgebra.filtration (0 : QuadraticForm ℂ (Fin N → ℂ)) 1) →
      (l.map fun p ↦ p.1 + p.2).prod - (l.map Prod.fst).prod ∈
        CliffordAlgebra.filtration (0 : QuadraticForm ℂ (Fin N → ℂ)) (2 * l.length - 1)
  | [], _ => by
    simp only [List.map_nil, List.prod_nil, sub_self]
    exact Submodule.zero_mem _
  | (a, r) :: t, hl => by
    have har := hl (a, r) (List.mem_cons_self ..)
    have ht : ∀ p ∈ t, p.1 ∈ CliffordAlgebra.filtration (0 : QuadraticForm ℂ (Fin N → ℂ)) 2 ∧
        p.2 ∈ CliffordAlgebra.filtration (0 : QuadraticForm ℂ (Fin N → ℂ)) 1 :=
      fun p hp ↦ hl p (List.mem_cons_of_mem _ hp)
    have hP'_mem : (t.map fun p ↦ p.1 + p.2).prod ∈
        CliffordAlgebra.filtration (0 : QuadraticForm ℂ (Fin N → ℂ)) (2 * t.length) := by
      clear hl har
      induction t with
      | nil =>
        have h1 := CliffordAlgebra.algebraMap_mem_filtration (0 : QuadraticForm ℂ (Fin N → ℂ)) 1 0
        rw [map_one] at h1
        exact h1
      | cons p s ih =>
        have hp := ht p (List.mem_cons_self ..)
        have hs : ∀ q ∈ s, q.1 ∈ CliffordAlgebra.filtration (0 : QuadraticForm ℂ (Fin N → ℂ)) 2 ∧
            q.2 ∈ CliffordAlgebra.filtration (0 : QuadraticForm ℂ (Fin N → ℂ)) 1 :=
          fun q hq ↦ ht q (List.mem_cons_of_mem _ hq)
        have hp12 : p.1 + p.2 ∈ CliffordAlgebra.filtration (0 : QuadraticForm ℂ (Fin N → ℂ)) 2 :=
          Submodule.add_mem _ hp.1 (CliffordAlgebra.filtration_mono _ (by omega) hp.2)
        have hmul := CliffordAlgebra.mul_mem_filtration (0 : QuadraticForm ℂ _) hp12 (ih hs)
        simpa [List.length_cons, Nat.mul_add, Nat.add_comm] using hmul
    have hdiff_t := list_prod_add_sub_mem_filtration_local t ht
    have hdecomp :
        ((a + r) * (t.map fun p ↦ p.1 + p.2).prod) - (a * (t.map Prod.fst).prod) =
        a * ((t.map fun p ↦ p.1 + p.2).prod - (t.map Prod.fst).prod) +
          r * (t.map fun p ↦ p.1 + p.2).prod := by
      rw [add_mul, mul_sub]; abel
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [hdecomp]
    refine Submodule.add_mem _ ?_ ?_
    · rcases t with _ | ⟨p, s⟩
      · simp only [List.map_nil, List.prod_nil, sub_self, mul_zero]
        exact Submodule.zero_mem _
      · have hmul := CliffordAlgebra.mul_mem_filtration (0 : QuadraticForm ℂ _) har.1 hdiff_t
        exact CliffordAlgebra.filtration_mono _ (by simp [List.length_cons]; omega) hmul
    · have hmul := CliffordAlgebra.mul_mem_filtration (0 : QuadraticForm ℂ _) har.2 hP'_mem
      exact CliffordAlgebra.filtration_mono _ (by omega) hmul

private lemma list_ofFn_pair_prod_eq_basis_local (n : ℕ) :
    (List.ofFn (fun i : Fin n ↦ grassmannX i * grassmannY i)).prod =
      (List.ofFn (CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin (2 * n) → ℂ)) ∘
        Pi.basisFun ℂ (Fin (2 * n)))).prod := by
  have hgen : ∀ (k : ℕ) (hk : 2 * k ≤ 2 * n),
      (List.ofFn (fun i : Fin k ↦
          grassmannGen (N := 2 * n) ⟨2 * i.val, by omega⟩ *
            grassmannGen (N := 2 * n) ⟨2 * i.val + 1, by omega⟩)).prod =
        (List.ofFn (fun j : Fin (2 * k) ↦
          grassmannGen (N := 2 * n) ⟨j.val, by omega⟩)).prod := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [List.ofFn_succ', List.prod_concat]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (by omega)]
      have h2k : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have hcast : ∀ (m₁ m₂ : ℕ) (h : m₁ = m₂) (f : Fin m₁ → GrassmannAlg (2 * n)),
          (List.ofFn f).prod = (List.ofFn (fun j : Fin m₂ ↦ f (Fin.cast h.symm j))).prod := by
        intro m₁ m₂ h f; subst h; rfl
      rw [hcast (2 * (k + 1)) ((2 * k + 1) + 1) h2k, List.ofFn_succ', List.prod_concat,
        List.ofFn_succ', List.prod_concat, mul_assoc]
      rfl
  refine (hgen n le_rfl).trans ?_
  congr 1; apply List.ext_getElem (by simp)
  intro i _ _
  simp [grassmannGen_def, Pi.basisFun_apply]

/-- **Multi-bond Plechko Grassmann factorization** (eq. 3185): for any `n` Ising bonds with spins
`s₁, s₂` and weights `t`, integrating over `2n` Grassmann variables factorizes the Boltzmann
product exactly:
$$\int \prod_{i} dx_i dy_i\, (1 + x_i y_i)(1 + s_{1,i} x_i)(1 + t_i s_{2,i} y_i)
  = \prod_i (1 + t_i s_{1,i} s_{2,i}).$$ -/
theorem plechko_multi_bond (n : ℕ) (s₁ s₂ : Fin n → Bool) (t : Fin n → ℂ) :
    grassmannInt (2 * n)
        (List.ofFn (fun i : Fin n ↦
          (1 + grassmannX i * grassmannY i) *
            (1 + (isingSpin (s₁ i) : ℂ) • grassmannX i) *
            (1 + (t i * (isingSpin (s₂ i) : ℂ)) • grassmannY i))).prod =
      ∏ i : Fin n, (1 + t i * (isingSpin (s₁ i) : ℂ) * (isingSpin (s₂ i) : ℂ)) := by
  let w : Fin n → ℂ := fun i ↦ 1 + t i * (isingSpin (s₁ i) : ℂ) * (isingSpin (s₂ i) : ℂ)
  have hfac : ∀ i : Fin n,
      (1 + grassmannX i * grassmannY i) *
          (1 + (isingSpin (s₁ i) : ℂ) • grassmannX i) *
          (1 + (t i * (isingSpin (s₂ i) : ℂ)) • grassmannY i) =
        w i • (grassmannX i * grassmannY i) +
          (1 + (isingSpin (s₁ i) : ℂ) • grassmannX i +
            (t i * (isingSpin (s₂ i) : ℂ)) • grassmannY i) := by
    intro i
    have hxyx : grassmannX i * grassmannY i * grassmannX i = 0 := by
      rw [mul_assoc, grassmannY_def, grassmannX_def, grassmannGen_anticomm, mul_neg, ← mul_assoc,
        grassmannGen_sq, zero_mul, neg_zero]
    have hxyy : grassmannX i * grassmannY i * grassmannY i = 0 := by
      rw [mul_assoc, grassmannY_def, grassmannGen_sq, mul_zero]
    have h1 : (1 + grassmannX i * grassmannY i) * (1 + (isingSpin (s₁ i) : ℂ) • grassmannX i) =
        1 + (isingSpin (s₁ i) : ℂ) • grassmannX i + grassmannX i * grassmannY i := by
      simp only [add_mul, mul_add, one_mul, mul_one, mul_smul_comm, hxyx, add_zero]
      abel
    rw [h1]
    simp only [add_mul, mul_add, one_mul, mul_one, mul_smul_comm, smul_mul_assoc, smul_add,
      smul_smul, hxyy, add_zero]
    have hmul : (t i * (isingSpin (s₂ i) : ℂ)) * (isingSpin (s₁ i) : ℂ) =
        t i * (isingSpin (s₁ i) : ℂ) * (isingSpin (s₂ i) : ℂ) := by ring
    rw [hmul, show w i • (grassmannX i * grassmannY i) =
      grassmannX i * grassmannY i +
        (t i * (isingSpin (s₁ i) : ℂ) * (isingSpin (s₂ i) : ℂ)) •
          (grassmannX i * grassmannY i) by simp [w, add_smul]]
    abel
  rcases n with _ | n
  · simp only [Nat.mul_zero, List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.prod_empty]
    have h0 : (1 : GrassmannAlg 0) =
        (List.ofFn (CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin 0 → ℂ)) ∘
          Pi.basisFun ℂ (Fin 0))).prod := by simp
    rw [h0, grassmannInt_apply, CliffordAlgebra.berezinIntegral_ofFn_basis]
  · let l : List (GrassmannAlg (2 * (n + 1)) × GrassmannAlg (2 * (n + 1))) :=
      List.ofFn fun i : Fin (n + 1) ↦
        (w i • (grassmannX i * grassmannY i),
          1 + (isingSpin (s₁ i) : ℂ) • grassmannX i +
            (t i * (isingSpin (s₂ i) : ℂ)) • grassmannY i)
    have hl : ∀ p ∈ l, p.1 ∈ CliffordAlgebra.filtration (0 : QuadraticForm ℂ _) 2 ∧
        p.2 ∈ CliffordAlgebra.filtration (0 : QuadraticForm ℂ _) 1 := by
      intro p hp
      rw [List.mem_ofFn] at hp
      obtain ⟨i, rfl⟩ := hp
      refine ⟨Submodule.smul_mem _ _ (CliffordAlgebra.ι_mul_ι_mem_filtration_two _ _ _),
        Submodule.add_mem _ (Submodule.add_mem _
          (CliffordAlgebra.algebraMap_mem_filtration _ 1 1)
          (Submodule.smul_mem _ _ (CliffordAlgebra.ι_mem_filtration_one _ _)))
          (Submodule.smul_mem _ _ (CliffordAlgebra.ι_mem_filtration_one _ _))⟩
    have hzero : grassmannInt (2 * (n + 1))
        ((l.map fun p ↦ p.1 + p.2).prod - (l.map Prod.fst).prod) = 0 := by
      refine CliffordAlgebra.berezinIntegral_eq_zero_of_mem_filtration _ _ ?_
        (list_prod_add_sub_mem_filtration_local l hl)
      simp only [l, List.length_ofFn]; omega
    rw [map_sub, sub_eq_zero] at hzero
    have hL : (l.map fun p ↦ p.1 + p.2).prod =
        (List.ofFn fun i : Fin (n + 1) ↦
          (1 + grassmannX i * grassmannY i) *
            (1 + (isingSpin (s₁ i) : ℂ) • grassmannX i) *
            (1 + (t i * (isingSpin (s₂ i) : ℂ)) • grassmannY i)).prod := by
      congr 1; simp only [l, List.map_ofFn]; apply congrArg List.ofFn; funext i
      exact (hfac i).symm
    have hR : (l.map Prod.fst).prod =
        (∏ i : Fin (n + 1), w i) •
          (List.ofFn fun i : Fin (n + 1) ↦ grassmannX i * grassmannY i).prod := by
      have hprod_smul : ∀ (k : ℕ) (c : Fin k → ℂ) (u : Fin k → GrassmannAlg (2 * (n + 1))),
          (List.ofFn fun i : Fin k ↦ c i • u i).prod =
            (∏ i : Fin k, c i) • (List.ofFn u).prod := by
        intro k
        induction k with
        | zero => intro c u; simp
        | succ k ih =>
          intro c u
          rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons,
            ih (fun i ↦ c i.succ) (fun i ↦ u i.succ), smul_mul_smul_comm]
      simpa [l, List.map_ofFn, Function.comp_def] using
        hprod_smul (n + 1) w (fun i ↦ grassmannX i * grassmannY i)
    rw [← hL, hzero, hR, map_smul, smul_eq_mul, list_ofFn_pair_prod_eq_basis_local,
      grassmannInt_apply, CliffordAlgebra.berezinIntegral_ofFn_basis, mul_one]

/-- **Plechko mirror-ordering identity** (eqs. 3229–3242, 3336): in any associative ring `R`,
whenever each factor `B i` commutes with every later paired product `A j * B j` (`i < j`),
$$\prod_{i=0}^{L-1} (A_i B_i) = \left(\prod_{i=0}^{L-1} A_i\right)
  \left(\prod_{i=L-1}^{0} B_i\right).$$ -/
theorem mirror_order_prod {R : Type*} [Ring R] :
    ∀ {L : ℕ} (A B : Fin L → R),
      (∀ i j : Fin L, i < j → Commute (B i) (A j * B j)) →
      (List.ofFn (fun i : Fin L ↦ A i * B i)).prod =
        (List.ofFn A).prod * (List.ofFn B).reverse.prod
  | 0, _, _, _ => by simp
  | L + 1, A, B, hcomm => by
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, List.ofFn_succ,
      List.reverse_cons, List.prod_append, List.prod_singleton]
    have hB0 : Commute (B 0) (List.ofFn (fun i : Fin L ↦ A i.succ * B i.succ)).prod := by
      refine Commute.list_prod_right _ _ fun x hx ↦ ?_
      rw [List.mem_ofFn] at hx
      obtain ⟨j, rfl⟩ := hx
      exact hcomm 0 j.succ (Fin.succ_pos j)
    have hih := mirror_order_prod (fun i : Fin L ↦ A i.succ) (fun i : Fin L ↦ B i.succ)
      (fun i j hij ↦ hcomm i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
    calc A 0 * B 0 * (List.ofFn fun i : Fin L ↦ A i.succ * B i.succ).prod
        = A 0 * (B 0 * (List.ofFn fun i : Fin L ↦ A i.succ * B i.succ).prod) := by rw [mul_assoc]
      _ = A 0 * ((List.ofFn fun i : Fin L ↦ A i.succ * B i.succ).prod * B 0) := by rw [hB0.eq]
      _ = A 0 * ((List.ofFn fun i : Fin L ↦ A i.succ).prod *
            (List.ofFn fun i : Fin L ↦ B i.succ).reverse.prod * B 0) := by rw [hih]
      _ = A 0 * (List.ofFn fun i : Fin L ↦ A i.succ).prod *
            ((List.ofFn fun i : Fin L ↦ B i.succ).reverse.prod * B 0) := by simp [mul_assoc]

/-- **Grassmann mirror ordering** (eq. 3341): if every paired Grassmann factor `A j * B j` is
even, then the ordered product of pairs equals the mirror-ordered product inside `GrassmannAlg N`.
-/
theorem grassmannInt_mirror_order {N L : ℕ} (A B : Fin L → GrassmannAlg N)
    (heven : ∀ j : Fin L, A j * B j ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (Fin N → ℂ)) 0) :
    grassmannInt N (List.ofFn (fun i : Fin L ↦ A i * B i)).prod =
      grassmannInt N ((List.ofFn A).prod * (List.ofFn B).reverse.prod) := by
  rw [mirror_order_prod A B fun i j _ ↦ (grassmann_even_commute (heven j) (B i)).symm]

/-- **Antiperiodic boundary shift under even-rank Berezin integration** (eqs. 3216, 3310):
moving a linear Grassmann factor $1 + c \eta(w)$ from the right end of an even-rank Berezin
integral to the left end flips the sign of its Grassmann term:
$$\int d\eta_1 \cdots d\eta_{2n}\, Y (1 + c \eta(w))
  = \int d\eta_1 \cdots d\eta_{2n}\, (1 - c \eta(w)) Y.$$ -/
theorem grassmannInt_shift_linear_factor {n : ℕ} (c : ℂ) (w : Fin (2 * n) → ℂ)
    (Y : GrassmannAlg (2 * n)) :
    grassmannInt (2 * n) (Y * (1 + c • CliffordAlgebra.ι (0 : QuadraticForm ℂ _) w)) =
      grassmannInt (2 * n) ((1 - c • CliffordAlgebra.ι (0 : QuadraticForm ℂ _) w) * Y) := by
  let Q : QuadraticForm ℂ (Fin (2 * n) → ℂ) := 0
  let b := Pi.basisFun ℂ (Fin (2 * n))
  have hY : grassmannInt (2 * n) (Y * CliffordAlgebra.ι Q w) =
      -grassmannInt (2 * n) (CliffordAlgebra.ι Q w * Y) := by
    have hsplit : ∀ Z : GrassmannAlg (2 * n),
        grassmannInt (2 * n) (Z * CliffordAlgebra.ι Q w) =
          -grassmannInt (2 * n) (CliffordAlgebra.ι Q w * Z) := by
      intro Z
      have hdecomp : ∃ Z₀ Z₁ : GrassmannAlg (2 * n),
          Z₀ ∈ CliffordAlgebra.evenOdd Q 0 ∧ Z₁ ∈ CliffordAlgebra.evenOdd Q 1 ∧ Z = Z₀ + Z₁ := by
        induction Z using CliffordAlgebra.left_induction with
        | algebraMap r =>
          refine ⟨algebraMap ℂ _ r, 0, ?_, Submodule.zero_mem _, (add_zero _).symm⟩
          have h1 := SetLike.one_mem_graded (CliffordAlgebra.evenOdd Q)
          simpa [Algebra.algebraMap_eq_smul_one] using Submodule.smul_mem _ r h1
        | add x y hx hy =>
          rcases hx with ⟨x₀, x₁, hx₀, hx₁, rfl⟩
          rcases hy with ⟨y₀, y₁, hy₀, hy₁, rfl⟩
          refine ⟨x₀ + y₀, x₁ + y₁, Submodule.add_mem _ hx₀ hy₀, Submodule.add_mem _ hx₁ hy₁,
            by abel⟩
        | ι_mul x v hx =>
          rcases hx with ⟨x₀, x₁, hx₀, hx₁, rfl⟩
          have hv : CliffordAlgebra.ι Q v ∈ CliffordAlgebra.evenOdd Q 1 :=
            CliffordAlgebra.ι_mem_evenOdd_one Q v
          refine ⟨CliffordAlgebra.ι Q v * x₁, CliffordAlgebra.ι Q v * x₀, ?_, ?_, ?_⟩
          · have h11 : (1 + 1 : ZMod 2) = 0 := rfl
            rw [← h11]
            exact SetLike.mul_mem_graded hv hx₁
          · have h10 : (1 + 0 : ZMod 2) = 1 := rfl
            rw [← h10]
            exact SetLike.mul_mem_graded hv hx₀
          · rw [mul_add, add_comm]
      rcases hdecomp with ⟨Z₀, Z₁, hZ₀, hZ₁, rfl⟩
      have hw : CliffordAlgebra.ι Q w ∈ CliffordAlgebra.evenOdd Q 1 :=
        CliffordAlgebra.ι_mem_evenOdd_one Q w
      have h0L : Z₀ * CliffordAlgebra.ι Q w ∈ CliffordAlgebra.evenOdd Q 1 := by
        simpa using SetLike.mul_mem_graded hZ₀ hw
      have h0R : CliffordAlgebra.ι Q w * Z₀ ∈ CliffordAlgebra.evenOdd Q 1 := by
        simpa using SetLike.mul_mem_graded hw hZ₀
      have hev : Even (2 * n) := even_two_mul n
      have hI0L : grassmannInt (2 * n) (Z₀ * CliffordAlgebra.ι Q w) = 0 :=
        CliffordAlgebra.berezinIntegral_eq_zero_of_mem_evenOdd_one_of_even Q b hev h0L
      have hI0R : grassmannInt (2 * n) (CliffordAlgebra.ι Q w * Z₀) = 0 :=
        CliffordAlgebra.berezinIntegral_eq_zero_of_mem_evenOdd_one_of_even Q b hev h0R
      have hI1 : grassmannInt (2 * n) (Z₁ * CliffordAlgebra.ι Q w) =
          -grassmannInt (2 * n) (CliffordAlgebra.ι Q w * Z₁) := by
        have hk := CliffordAlgebra.berezinIntegral_mul_comm_koszul_of_even Q b hev hZ₁ hw
        rw [Superalgebra.koszulSign_one_one, Units.neg_smul, one_smul] at hk
        exact hk
      rw [add_mul, mul_add, map_add, map_add, hI0L, hI0R, zero_add, zero_add, hI1]
    exact hsplit Y
  rw [mul_add, mul_one, mul_smul_comm, sub_mul, one_mul, smul_mul_assoc, map_add, map_sub,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, hY]
  ring

/-! ### 2. Exact 1D Periodic Ring Fermionization & 2D Site Spin Averaging -/

/-- The $L \times L$ antiperiodic Plechko ring matrix whose determinant equals $1 + t^L$ for
every $L \ge 1$. For $L = 1$ the single entry is $1 + t$; for $L \ge 2$ the matrix has $1$ on the
diagonal, $-t$ on the subdiagonal $(i, i - 1)$, and $+t$ in the antiperiodic wrap-around entry
$(0, L - 1)$. -/
def plechkoRingMat (L : ℕ) (t : ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.of fun i j ↦
    if i = j then (1 : ℂ) + if L = 1 then t else 0
    else if i.val = j.val + 1 then -t
    else if i.val = 0 ∧ j.val + 1 = L then t
    else 0

/-- Entry formula for `plechkoRingMat`. -/
@[simp, grind =]
theorem plechkoRingMat_apply (L : ℕ) (t : ℂ) (i j : Fin L) :
    plechkoRingMat L t i j =
      if i = j then (1 : ℂ) + if L = 1 then t else 0
      else if i.val = j.val + 1 then -t
      else if i.val = 0 ∧ j.val + 1 = L then t
      else 0 := by
  rfl

/-- Exact determinant of the antiperiodic Plechko ring matrix:
$\det(\mathrm{plechkoRingMat}(L, t)) = 1 + t^L$ for all $L \ge 1$. -/
theorem det_plechkoRingMat {L : ℕ} (hL : 1 ≤ L) (t : ℂ) :
    (plechkoRingMat L t).det = 1 + t ^ L := by
  rcases L with _ | _ | m
  · omega
  · rw [Matrix.det_fin_one]
    simp [plechkoRingMat_apply]
  · rw [Matrix.det_succ_row_zero]
    have hsum :
        (∑ j : Fin (m + 2), (-1 : ℂ) ^ (j : ℕ) * plechkoRingMat (m + 2) t 0 j *
          ((plechkoRingMat (m + 2) t).submatrix Fin.succ j.succAbove).det) =
        plechkoRingMat (m + 2) t 0 0 *
            ((plechkoRingMat (m + 2) t).submatrix Fin.succ (0 : Fin (m + 2)).succAbove).det +
          (-1 : ℂ) ^ (m + 1) * plechkoRingMat (m + 2) t 0 (Fin.last (m + 1)) *
            ((plechkoRingMat (m + 2) t).submatrix Fin.succ
              (Fin.last (m + 1)).succAbove).det := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_mul]
      congr 1
      rw [Finset.sum_eq_single (Fin.last m)]
      · simp [Fin.succ_last]
      · intro j _ hj
        have hne0 : (0 : Fin (m + 2)) ≠ j.succ := (Fin.succ_ne_zero j).symm
        have hjne : j.val ≠ m := fun h ↦ hj (Fin.ext (by simp [Fin.val_last, h]))
        have h0j : plechkoRingMat (m + 2) t 0 j.succ = 0 := by
          rw [plechkoRingMat_apply, ite_eq_right hne0]
          have h1 : ¬((0 : Fin (m + 2)).val = j.succ.val + 1) := by simp
          have h2 : ¬((0 : Fin (m + 2)).val = 0 ∧ j.succ.val + 1 = m + 2) := by
            simp [Fin.val_succ]; omega
          rw [ite_eq_right h1, ite_eq_right h2]
        rw [h0j, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    have h00 : plechkoRingMat (m + 2) t 0 0 = 1 := by simp [plechkoRingMat_apply]
    have h0last : plechkoRingMat (m + 2) t 0 (Fin.last (m + 1)) = t := by
      have hne : (0 : Fin (m + 2)) ≠ Fin.last (m + 1) := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [plechkoRingMat_apply, hne]
    let M₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      (plechkoRingMat (m + 2) t).submatrix Fin.succ (0 : Fin (m + 2)).succAbove
    have hM₀_tri : M₀.BlockTriangular OrderDual.toDual := by
      intro i j hij
      change plechkoRingMat (m + 2) t i.succ ((0 : Fin (m + 2)).succAbove j) = 0
      have hsuc : (0 : Fin (m + 2)).succAbove j = j.succ := by
        rw [Fin.succAbove_zero]
      rw [hsuc, plechkoRingMat_apply]
      have hlt : i.val < j.val := hij
      have hne1 : i.succ ≠ j.succ := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      have hne2 : ¬(i.succ.val = j.succ.val + 1) := by simp; omega
      have hne3 : ¬(i.succ.val = 0 ∧ j.succ.val + 1 = m + 2) := by simp
      rw [ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hne3]
    have hdet₀ : M₀.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular M₀ hM₀_tri]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      change plechkoRingMat (m + 2) t i.succ ((0 : Fin (m + 2)).succAbove i) = 1
      rw [Fin.succAbove_zero]
      simp [plechkoRingMat_apply]
    let M₁ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
      (plechkoRingMat (m + 2) t).submatrix Fin.succ (Fin.last (m + 1)).succAbove
    have hM₁_tri : M₁.BlockTriangular id := by
      intro i j hij
      change plechkoRingMat (m + 2) t i.succ ((Fin.last (m + 1)).succAbove j) = 0
      rw [Fin.succAbove_last, plechkoRingMat_apply]
      have hlt : j.val < i.val := hij
      have hne1 : i.succ ≠ j.castSucc := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      have hne2 : ¬(i.succ.val = j.castSucc.val + 1) := by simp; omega
      have hne3 : ¬(i.succ.val = 0 ∧ j.castSucc.val + 1 = m + 2) := by simp
      rw [ite_eq_right hne1, ite_eq_right hne2, ite_eq_right hne3]
    have hdet₁ : M₁.det = (-t) ^ (m + 1) := by
      rw [Matrix.det_of_isUpperTriangular hM₁_tri]
      have hdiag : ∀ i : Fin (m + 1), M₁ i i = -t := by
        intro i
        change plechkoRingMat (m + 2) t i.succ ((Fin.last (m + 1)).succAbove i) = -t
        rw [Fin.succAbove_last, plechkoRingMat_apply]
        have hne1 : i.succ ≠ i.castSucc := fun h ↦ by
          have := congrArg Fin.val h; simp at this
        simp [hne1]
      simp [hdiag]
    rw [h00, h0last, hdet₀, hdet₁, one_mul]
    calc 1 + (-1 : ℂ) ^ (m + 1) * t * (-t) ^ (m + 1)
        = 1 + t * ((-1 : ℂ) * (-t)) ^ (m + 1) := by rw [mul_pow]; ring
      _ = 1 + t ^ (m + 2) := by rw [neg_one_mul, neg_neg, ← pow_succ']

/-- **Exact 1D periodic ring Plechko fermionization** (eqs. 3298–3316): summing over all periodic
spin configurations converts the bond product into a pure quadratic Berezin Gaussian integral with
antiperiodic boundary matrix `plechkoRingMat L t`. -/
theorem plechko_ring_fermionization {L : ℕ} (hL : 1 ≤ L) (t : ℂ) :
    (∑ σ : Fin L → Bool,
        ∏ i : Fin L, (1 + t * (isingSpin (σ i) : ℂ) * (isingSpin (σ (finNext i)) : ℂ))) =
      (2 : ℂ) ^ L * grassmannInt (2 * L)
        (grassmannExp L
          (∑ i : Fin L, ∑ j : Fin L,
            plechkoRingMat L t i j • (grassmannX i * grassmannY j))) := by
  have h1 : ∀ σ : Fin L → Bool,
      (∏ i : Fin L, (1 + t * (isingSpin (σ i) : ℂ) * (isingSpin (σ (finNext i)) : ℂ))) =
        grassmannInt (2 * L)
          ((List.ofFn (fun i : Fin L ↦ 1 + grassmannX i * grassmannY i)).prod *
            (List.ofFn (fun i : Fin L ↦
              (1 + (isingSpin (σ i) : ℂ) • grassmannX i) *
                (1 + (t * (isingSpin (σ (finNext i)) : ℂ)) • grassmannY i))).prod) := by
    intro σ
    rw [← plechko_multi_bond L σ (fun i ↦ σ (finNext i)) (fun _ ↦ t)]
    congr 1
    have hsplit : ∀ (k : ℕ) (E F : Fin k → GrassmannAlg (2 * L)),
        (∀ i j, Commute (E i) (F j)) → (∀ i j, Commute (E i) (E j)) →
        (List.ofFn fun i : Fin k ↦ E i * F i).prod =
          (List.ofFn E).prod * (List.ofFn F).prod := by
      intro k
      induction k with
      | zero => intro _ _ _ _; simp
      | succ k ih =>
        intro E F hEF hEE
        rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, List.ofFn_succ,
          List.prod_cons, ih (fun i ↦ E i.succ) (fun i ↦ F i.succ)
            (fun i j ↦ hEF i.succ j.succ) (fun i j ↦ hEE i.succ j.succ)]
        have hcomm : Commute (F 0) (List.ofFn fun i : Fin k ↦ E i.succ).prod := by
          refine Commute.list_prod_right _ _ fun x hx ↦ ?_
          rw [List.mem_ofFn] at hx
          obtain ⟨j, rfl⟩ := hx
          exact (hEF j.succ 0).symm
        calc E 0 * F 0 * ((List.ofFn fun i : Fin k ↦ E i.succ).prod *
                (List.ofFn fun i : Fin k ↦ F i.succ).prod)
            = E 0 * ((F 0 * (List.ofFn fun i : Fin k ↦ E i.succ).prod) *
                (List.ofFn fun i : Fin k ↦ F i.succ).prod) := by simp [mul_assoc]
          _ = E 0 * (((List.ofFn fun i : Fin k ↦ E i.succ).prod * F 0) *
                (List.ofFn fun i : Fin k ↦ F i.succ).prod) := by rw [hcomm.eq]
          _ = E 0 * (List.ofFn fun i : Fin k ↦ E i.succ).prod *
                (F 0 * (List.ofFn fun i : Fin k ↦ F i.succ).prod) := by simp [mul_assoc]
    have hE_comm : ∀ (i : Fin L) (z : GrassmannAlg (2 * L)),
        Commute (1 + grassmannX i * grassmannY i) z := fun i z ↦
      (Commute.one_left z).add_left (even_grassmann_comm _ _ z)
    simpa only [mul_assoc] using hsplit L
      (fun i ↦ 1 + grassmannX i * grassmannY i)
      (fun i ↦ (1 + (isingSpin (σ i) : ℂ) • grassmannX i) *
        (1 + (t * (isingSpin (σ (finNext i)) : ℂ)) • grassmannY i))
      (fun i j ↦ hE_comm i _) (fun i j ↦ hE_comm i _)
  have h2 : ∀ σ : Fin L → Bool,
      grassmannInt (2 * L)
          ((List.ofFn (fun i : Fin L ↦ 1 + grassmannX i * grassmannY i)).prod *
            (List.ofFn (fun i : Fin L ↦
              (1 + (isingSpin (σ i) : ℂ) • grassmannX i) *
                (1 + (t * (isingSpin (σ (finNext i)) : ℂ)) • grassmannY i))).prod) =
      grassmannInt (2 * L)
          ((List.ofFn (fun i : Fin L ↦ 1 + grassmannX i * grassmannY i)).prod *
            (List.ofFn (fun i : Fin L ↦
              if hi : i.val = 0 then
                (1 - (t * (isingSpin (σ i) : ℂ)) • grassmannY ⟨L - 1, by omega⟩) *
                  (1 + (isingSpin (σ i) : ℂ) • grassmannX i)
              else
                (1 + (t * (isingSpin (σ i) : ℂ)) • grassmannY ⟨i.val - 1, by omega⟩) *
                  (1 + (isingSpin (σ i) : ℂ) • grassmannX i))).prod) := by
    intro σ
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
    let E : GrassmannAlg (2 * (m + 1)) :=
      (List.ofFn (fun i : Fin (m + 1) ↦ 1 + grassmannX i * grassmannY i)).prod
    let A : Fin (m + 1) → GrassmannAlg (2 * (m + 1)) :=
      fun i ↦ 1 + (isingSpin (σ i) : ℂ) • grassmannX i
    let B : Fin (m + 1) → GrassmannAlg (2 * (m + 1)) :=
      fun i ↦ 1 + (t * (isingSpin (σ (finNext i)) : ℂ)) • grassmannY i
    let B₀ : GrassmannAlg (2 * (m + 1)) :=
      1 - (t * (isingSpin (σ 0) : ℂ)) • grassmannY (Fin.last m)
    have hnext_last : finNext (Fin.last m) = 0 := by
      apply Fin.ext; simp [finNext_val]
    have hreassoc : ∀ (k : ℕ) (a b : Fin (k + 1) → GrassmannAlg (2 * (m + 1))),
        (List.ofFn fun i : Fin (k + 1) ↦ a i * b i).prod =
          a 0 * (List.ofFn fun j : Fin k ↦ b j.castSucc * a j.succ).prod * b (Fin.last k) := by
      intro k
      induction k with
      | zero => intro a b; simp [List.ofFn_succ]
      | succ k ih =>
        intro a b
        rw [List.ofFn_succ, List.prod_cons, ih (fun i ↦ a i.succ) (fun i ↦ b i.succ),
          List.ofFn_succ, List.prod_cons]
        simp [Fin.succ_last, mul_assoc]
    have hB_last : B (Fin.last m) =
        1 + (t * (isingSpin (σ 0) : ℂ)) •
          CliffordAlgebra.ι (0 : QuadraticForm ℂ _)
            (Pi.single (⟨2 * (Fin.last m).val + 1, by omega⟩ : Fin (2 * (m + 1))) (1 : ℂ)) := by
      simp [B, hnext_last, grassmannY_def, grassmannGen_def]
    have hE_comm_B0 : Commute E B₀ := by
      refine Commute.list_prod_left _ _ fun x hx ↦ ?_
      rw [List.mem_ofFn] at hx
      obtain ⟨j, rfl⟩ := hx
      exact (Commute.one_left B₀).add_left (even_grassmann_comm _ _ B₀)
    have hshift :
        grassmannInt (2 * (m + 1))
            (E * (List.ofFn fun i : Fin (m + 1) ↦ A i * B i).prod) =
          grassmannInt (2 * (m + 1))
            (E * (B₀ * A 0 * (List.ofFn fun j : Fin m ↦ B j.castSucc * A j.succ).prod)) := by
      rw [hreassoc m A B, ← mul_assoc, hB_last, grassmannInt_shift_linear_factor]
      have hB0_eq :
          1 - (t * (isingSpin (σ 0) : ℂ)) •
              CliffordAlgebra.ι (0 : QuadraticForm ℂ _)
                (Pi.single (⟨2 * (Fin.last m).val + 1, by omega⟩ : Fin (2 * (m + 1))) (1 : ℂ)) =
            B₀ := rfl
      rw [hB0_eq, ← mul_assoc, ← mul_assoc, hE_comm_B0.symm.eq]
      simp [mul_assoc]
    rw [hshift]
    congr 2
    rw [List.ofFn_succ, List.prod_cons]
    have h0 : (0 : Fin (m + 1)).val = 0 := rfl
    simp only [h0, ↓reduceDIte]
    have hlast_eq : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := by
      apply Fin.ext; simp
    rw [hlast_eq]
    congr 1; congr 1
    apply congrArg List.ofFn; funext j
    have hj0 : ¬(j.succ.val = 0) := Nat.succ_ne_zero j.val
    simp only [hj0, ↓reduceDIte]
    have hnext_cs : finNext j.castSucc = j.succ := by
      apply Fin.ext; simp [finNext_val, Nat.mod_eq_of_lt (by omega : j.val + 1 < m + 1)]
    have hprev : (⟨j.succ.val - 1, by omega⟩ : Fin (m + 1)) = j.castSucc := by
      apply Fin.ext; simp
    rw [hprev]
    simp [A, B, hnext_cs]
  simp_rw [h1, h2]
  rw [← map_sum]
  let F : Fin L → Bool → GrassmannAlg (2 * L) := fun i b ↦
    if hi : i.val = 0 then
      (1 - (t * (isingSpin b : ℂ)) • grassmannY ⟨L - 1, by omega⟩) *
        (1 + (isingSpin b : ℂ) • grassmannX i)
    else
      (1 + (t * (isingSpin b : ℂ)) • grassmannY ⟨i.val - 1, by omega⟩) *
        (1 + (isingSpin b : ℂ) • grassmannX i)
  have hsum_prod :
      (∑ σ : Fin L → Bool,
          (List.ofFn fun i : Fin L ↦ 1 + grassmannX i * grassmannY i).prod *
            (List.ofFn fun i : Fin L ↦ F i (σ i)).prod) =
        (List.ofFn fun i : Fin L ↦ 1 + grassmannX i * grassmannY i).prod *
          (List.ofFn fun i : Fin L ↦ ∑ b : Bool, F i b).prod := by
    rw [← Finset.mul_sum]
    congr 1
    have hgen : ∀ (k : ℕ) (G : Fin k → Bool → GrassmannAlg (2 * L)),
        (∑ σ : Fin k → Bool, (List.ofFn fun i : Fin k ↦ G i (σ i)).prod) =
          (List.ofFn fun i : Fin k ↦ ∑ b : Bool, G i b).prod := by
      intro k
      induction k with
      | zero =>
        intro G
        simp
      | succ k ih =>
        intro G
        let e : (Bool × (Fin k → Bool)) ≃ (Fin (k + 1) → Bool) :=
          { toFun := fun p ↦ Fin.cons p.1 p.2
            invFun := fun σ ↦ (σ 0, fun i ↦ σ i.succ)
            left_inv := fun ⟨b, τ⟩ ↦ by simp
            right_inv := fun σ ↦ by
              funext i
              refine Fin.cases ?_ ?_ i <;> simp }
        rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
        have he0 : ∀ (b : Bool) (τ : Fin k → Bool), e (b, τ) 0 = b := fun b τ ↦ by simp [e]
        have hes : ∀ (b : Bool) (τ : Fin k → Bool) (i : Fin k), e (b, τ) i.succ = τ i :=
          fun b τ i ↦ by simp [e]
        simp_rw [List.ofFn_succ, List.prod_cons, he0, hes, ← Finset.mul_sum,
          ih (fun i b ↦ G i.succ b), ← Finset.sum_mul]
    exact hgen L F
  rw [hsum_prod]
  have hFsum : ∀ i : Fin L,
      (∑ b : Bool, F i b) =
        (2 : ℂ) •
          if i.val = 0 then 1 + t • (grassmannX i * grassmannY ⟨L - 1, by omega⟩)
          else 1 - t • (grassmannX i * grassmannY ⟨i.val - 1, by omega⟩) := by
    intro i
    simp only [Fintype.sum_bool, F]
    split_ifs with hi
    · have hanti : grassmannY (⟨L - 1, by omega⟩ : Fin L) * grassmannX i =
          -(grassmannX i * grassmannY ⟨L - 1, by omega⟩) := by
        rw [grassmannY_def, grassmannX_def, grassmannGen_anticomm]
      simp only [isingSpin_true, isingSpin_false, Complex.ofReal_one, Complex.ofReal_neg,
        mul_one, mul_neg, one_smul, neg_smul, sub_neg_eq_add]
      simp only [add_mul, sub_mul, mul_add, mul_neg, one_mul, mul_one, smul_mul_assoc,
        hanti, smul_neg, two_smul, smul_add]
      abel
    · have hanti : grassmannY (⟨i.val - 1, by omega⟩ : Fin L) * grassmannX i =
          -(grassmannX i * grassmannY ⟨i.val - 1, by omega⟩) := by
        rw [grassmannY_def, grassmannX_def, grassmannGen_anticomm]
      simp only [isingSpin_true, isingSpin_false, Complex.ofReal_one, Complex.ofReal_neg,
        mul_one, mul_neg, one_smul, neg_smul]
      simp only [add_mul, mul_add, mul_neg, neg_mul, one_mul, mul_one, smul_mul_assoc,
        hanti, smul_neg, neg_neg, two_smul, sub_eq_add_neg]
      abel
  have hprod_two :
      (List.ofFn fun i : Fin L ↦ ∑ b : Bool, F i b).prod =
        (2 : ℂ) ^ L •
          (List.ofFn fun i : Fin L ↦
            if i.val = 0 then 1 + t • (grassmannX i * grassmannY ⟨L - 1, by omega⟩)
            else 1 - t • (grassmannX i * grassmannY ⟨i.val - 1, by omega⟩)).prod := by
    have hsmul : ∀ (k : ℕ) (u : Fin k → GrassmannAlg (2 * L)),
        (List.ofFn fun i : Fin k ↦ (2 : ℂ) • u i).prod = (2 : ℂ) ^ k • (List.ofFn u).prod := by
      intro k
      induction k with
      | zero => intro u; simp
      | succ k ih =>
        intro u
        rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, ih,
          smul_mul_smul_comm, pow_succ']
    calc (List.ofFn fun i : Fin L ↦ ∑ b : Bool, F i b).prod
        = (List.ofFn fun i : Fin L ↦ (2 : ℂ) •
            if i.val = 0 then 1 + t • (grassmannX i * grassmannY ⟨L - 1, by omega⟩)
            else 1 - t • (grassmannX i * grassmannY ⟨i.val - 1, by omega⟩)).prod := by
          congr 1; apply congrArg List.ofFn; funext i; exact hFsum i
      _ = _ := hsmul L _
  rw [hprod_two, mul_smul_comm, map_smul, smul_eq_mul]
  congr 1
  have hcombine :
      (List.ofFn fun i : Fin L ↦ 1 + grassmannX i * grassmannY i).prod *
          (List.ofFn fun i : Fin L ↦
            if i.val = 0 then 1 + t • (grassmannX i * grassmannY ⟨L - 1, by omega⟩)
            else 1 - t • (grassmannX i * grassmannY ⟨i.val - 1, by omega⟩)).prod =
        (List.ofFn fun i : Fin L ↦
          1 + grassmannX i * ∑ j : Fin L, plechkoRingMat L t i j • grassmannY j).prod := by
    have hmerge : ∀ (k : ℕ) (U V : Fin k → GrassmannAlg (2 * L)),
        (∀ i j, Commute (U i) (V j)) → (∀ i j, Commute (U i) (U j)) →
        (List.ofFn U).prod * (List.ofFn V).prod = (List.ofFn fun i : Fin k ↦ U i * V i).prod := by
      intro k
      induction k with
      | zero => intro _ _ _ _; simp
      | succ k ih =>
        intro U V hUV hUU
        rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, List.ofFn_succ,
          List.prod_cons, ← ih (fun i ↦ U i.succ) (fun i ↦ V i.succ)
            (fun i j ↦ hUV i.succ j.succ) (fun i j ↦ hUU i.succ j.succ)]
        have hc : Commute (List.ofFn fun i : Fin k ↦ U i.succ).prod (V 0) := by
          refine Commute.list_prod_left _ _ fun x hx ↦ ?_
          rw [List.mem_ofFn] at hx; obtain ⟨j, rfl⟩ := hx; exact hUV j.succ 0
        calc U 0 * (List.ofFn fun i : Fin k ↦ U i.succ).prod *
                (V 0 * (List.ofFn fun i : Fin k ↦ V i.succ).prod)
            = U 0 * (((List.ofFn fun i : Fin k ↦ U i.succ).prod * V 0) *
                (List.ofFn fun i : Fin k ↦ V i.succ).prod) := by simp [mul_assoc]
          _ = U 0 * ((V 0 * (List.ofFn fun i : Fin k ↦ U i.succ).prod) *
                (List.ofFn fun i : Fin k ↦ V i.succ).prod) := by rw [hc.eq]
          _ = U 0 * V 0 * ((List.ofFn fun i : Fin k ↦ U i.succ).prod *
                (List.ofFn fun i : Fin k ↦ V i.succ).prod) := by simp [mul_assoc]
    have hUcomm : ∀ (i : Fin L) (z : GrassmannAlg (2 * L)),
        Commute (1 + grassmannX i * grassmannY i) z := fun i z ↦ by
      rw [grassmannX_def, grassmannY_def]
      exact (Commute.one_left _).add_left (even_grassmann_comm _ _ _)
    rw [hmerge L (fun i ↦ 1 + grassmannX i * grassmannY i) _
      (fun i _ ↦ hUcomm i _) (fun i _ ↦ hUcomm i _)]
    congr 1; apply congrArg List.ofFn; funext i
    have hxxy : ∀ j : Fin L, grassmannX i * grassmannY i * (grassmannX i * grassmannY j) = 0 := by
      intro j
      calc grassmannX i * grassmannY i * (grassmannX i * grassmannY j)
          = grassmannX i * ((grassmannY i * grassmannX i) * grassmannY j) := by simp [mul_assoc]
        _ = grassmannX i * ((-(grassmannX i * grassmannY i)) * grassmannY j) := by
            rw [grassmannY_def, grassmannX_def, grassmannGen_anticomm]
        _ = -((grassmannX i * grassmannX i) * (grassmannY i * grassmannY j)) := by
            simp only [neg_mul, mul_neg, mul_assoc]
        _ = 0 := by simp [grassmannX_def]
    split_ifs with hi
    · rcases eq_or_lt_of_le hL with rfl | hL2
      · have h0 : i = 0 := Fin.ext (by omega)
        subst h0
        have hlast : (⟨1 - 1, by omega⟩ : Fin 1) = 0 := Fin.ext rfl
        rw [hlast, Fin.sum_univ_one]
        simp only [plechkoRingMat_apply, ↓reduceIte, add_smul, one_smul]
        simp only [add_mul, mul_add, one_mul, mul_one, mul_smul_comm, hxxy 0, add_zero]
        abel
      · have hne : i ≠ ⟨L - 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp [hi] at this; omega
        have hsum_row : (∑ j : Fin L, plechkoRingMat L t i j • grassmannY j) =
            grassmannY i + t • grassmannY ⟨L - 1, by omega⟩ := by
          have hpair :
              (∑ j : Fin L, plechkoRingMat L t i j • grassmannY j) =
                plechkoRingMat L t i i • grassmannY i +
                  plechkoRingMat L t i ⟨L - 1, by omega⟩ • grassmannY ⟨L - 1, by omega⟩ := by
            rw [← Finset.sum_subset (s₁ := {i, ⟨L - 1, by omega⟩}) (Finset.subset_univ _)]
            · rw [Finset.sum_pair hne]
            · intro j _ hj
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
              have h1 : i ≠ j := Ne.symm hj.1
              have h2 : ¬(i.val = j.val + 1) := by omega
              have h3 : ¬(i.val = 0 ∧ j.val + 1 = L) := by
                rintro ⟨_, hL'⟩; exact hj.2 (Fin.ext (by dsimp; omega))
              simp [plechkoRingMat_apply, h1, h2, h3]
          have hdiag : plechkoRingMat L t i i = 1 := by
            rw [plechkoRingMat_apply]; split_ifs <;> first | omega | simp
          have hoff : plechkoRingMat L t i ⟨L - 1, by omega⟩ = t := by
            rw [plechkoRingMat_apply, ite_eq_right hne,
              ite_eq_right (show ¬(i.val = (⟨L - 1, by omega⟩ : Fin L).val + 1) by dsimp; omega),
              ite_eq_left ⟨hi, by dsimp; omega⟩]
          rw [hpair, hdiag, hoff, one_smul]
        rw [hsum_row]
        simp only [add_mul, mul_add, one_mul, mul_one, mul_smul_comm, hxxy, add_zero]
        abel
    · have hL2 : 2 ≤ L := by have := i.isLt; omega
      have hne : i ≠ ⟨i.val - 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hsum_row : (∑ j : Fin L, plechkoRingMat L t i j • grassmannY j) =
          grassmannY i + (-t) • grassmannY ⟨i.val - 1, by omega⟩ := by
        have hpair :
            (∑ j : Fin L, plechkoRingMat L t i j • grassmannY j) =
              plechkoRingMat L t i i • grassmannY i +
                plechkoRingMat L t i ⟨i.val - 1, by omega⟩ • grassmannY ⟨i.val - 1, by omega⟩ := by
          rw [← Finset.sum_subset (s₁ := {i, ⟨i.val - 1, by omega⟩}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hne]
          · intro j _ hj
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            have h1 : i ≠ j := Ne.symm hj.1
            have h2 : ¬(i.val = j.val + 1) := fun heq ↦ hj.2 (Fin.ext (by dsimp; omega))
            have h3 : ¬(i.val = 0 ∧ j.val + 1 = L) := fun ⟨h0, _⟩ ↦ hi h0
            simp [plechkoRingMat_apply, h1, h2, h3]
        have hdiag : plechkoRingMat L t i i = 1 := by
          rw [plechkoRingMat_apply]; split_ifs <;> first | omega | simp
        have hoff : plechkoRingMat L t i ⟨i.val - 1, by omega⟩ = -t := by
          rw [plechkoRingMat_apply, ite_eq_right hne,
            ite_eq_left (show i.val = (⟨i.val - 1, by omega⟩ : Fin L).val + 1 by dsimp; omega)]
        rw [hpair, hdiag, hoff, one_smul]
      rw [hsum_row, sub_eq_add_neg, ← neg_smul]
      simp only [add_mul, mul_add, one_mul, mul_one, mul_smul_comm, hxxy, add_zero]
      abel
  rw [hcombine, grassmannInt_prod_eq_det, grassmannInt_gaussian_eq_det]

/-- Exact evaluation of the 1D periodic Ising ring partition function via Plechko fermionization:
$Z_L(K) = (2 \cosh K)^L \det(\mathrm{plechkoRingMat}(L, \tanh K)) =
(2 \cosh K)^L (1 + \tanh^L K)$ for all $L \ge 1$. -/
theorem plechko_ring_partition_eq {L : ℕ} (hL : 1 ≤ L) (K : ℝ) :
    (chainClosedPartition L 1 K 0 : ℂ) =
      (2 * (Real.cosh K : ℂ)) ^ L * (plechkoRingMat L (Real.tanh K : ℂ)).det ∧
      (chainClosedPartition L 1 K 0 : ℂ) =
        (2 * (Real.cosh K : ℂ)) ^ L * (1 + (Real.tanh K : ℂ) ^ L) := by
  have hZ_real : chainClosedPartition L 1 K 0 =
      Real.cosh K ^ L *
        ∑ σ : Fin L → Bool,
          ∏ i : Fin L,
            (1 + Real.tanh K * isingSpin (σ i) * isingSpin (σ (finNext i))) := by
    rw [chainClosedPartition_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [chainClosedEnergy_def]
    simp only [zero_mul, Finset.sum_const_zero, sub_zero, neg_mul, neg_neg, one_mul,
      Finset.mul_sum, Real.exp_sum]
    simp_rw [exp_mul_isingSpin_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ by ring
  have hZ : (chainClosedPartition L 1 K 0 : ℂ) =
      ((Real.cosh K : ℂ)) ^ L *
        ∑ σ : Fin L → Bool,
          ∏ i : Fin L,
            (1 + (Real.tanh K : ℂ) * (isingSpin (σ i) : ℂ) * (isingSpin (σ (finNext i)) : ℂ)) := by
    rw [hZ_real]
    push_cast
    rfl
  have hferm := plechko_ring_fermionization hL (Real.tanh K : ℂ)
  rw [grassmannInt_gaussian_eq_det] at hferm
  have h1 : (chainClosedPartition L 1 K 0 : ℂ) =
      (2 * (Real.cosh K : ℂ)) ^ L * (plechkoRingMat L (Real.tanh K : ℂ)).det := by
    rw [hZ, hferm, mul_pow]
    ring
  exact ⟨h1, by rw [h1, det_plechkoRingMat hL]⟩

/-- **Single-site four-bond spin averaging** (eqs. 3282–3287, 3360–3365): averaging the product of
four linear site Grassmann factors over the site spin $\sigma \in \{-1, +1\}$ eliminates all odd
terms and yields $1 + (ab + ac + ad + bc + bd + cd) + abcd$. -/
theorem plechko_site_spin_average {N : ℕ} (a b c d : GrassmannAlg N) :
    (1 / 2 : ℂ) •
        ∑ σ : Bool,
          (1 + (isingSpin σ : ℂ) • a) * (1 + (isingSpin σ : ℂ) • b) *
            (1 + (isingSpin σ : ℂ) • c) * (1 + (isingSpin σ : ℂ) • d) =
      1 + (a * b + a * c + a * d + b * c + b * d + c * d) + a * b * c * d := by
  simp only [Fintype.sum_bool, isingSpin_true, isingSpin_false, Complex.ofReal_one,
    Complex.ofReal_neg, one_smul, neg_smul]
  have hP : (1 + a) * (1 + b) * (1 + c) * (1 + d) =
      (1 + (a * b + a * c + a * d + b * c + b * d + c * d) + a * b * c * d) +
        (a + b + c + d + a * b * c + a * b * d + a * c * d + b * c * d) := by
    simp only [add_mul, mul_add, one_mul, mul_one, mul_assoc]
    abel
  have hM : (1 + -a) * (1 + -b) * (1 + -c) * (1 + -d) =
      (1 + (a * b + a * c + a * d + b * c + b * d + c * d) + a * b * c * d) -
        (a + b + c + d + a * b * c + a * b * d + a * c * d + b * c * d) := by
    simp only [add_mul, mul_add, one_mul, mul_one, mul_neg, neg_mul, neg_neg, mul_assoc,
      sub_eq_add_neg, neg_add]
    abel
  rw [hP, hM]
  set E := 1 + (a * b + a * c + a * d + b * c + b * d + c * d) + a * b * c * d
  set O := a + b + c + d + a * b * c + a * b * d + a * c * d + b * c * d
  have hsum : (E + O) + (E - O) = (2 : ℂ) • E := by
    rw [two_smul, sub_eq_add_neg]; abel
  rw [hsum, smul_smul]
  norm_num

/-- **Free-fermion quadratic exponential identity at a 4-valent vertex**: for any four degree-1
Grassmann elements $a, b, c, d \in \iota(\mathbb{C}^N)$, the degree-2 Grassmann exponential of the
6-term quadratic site action reproduces the quartic vertex term $abcd$ with exact unit coefficient:
$$\exp_2(ab + ac + ad + bc + bd + cd) = 1 + (ab + ac + ad + bc + bd + cd) + abcd.$$ -/
theorem plechko_site_exp_eq {N : ℕ} (u₁ u₂ u₃ u₄ : Fin N → ℂ) :
    let a := CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) u₁
    let b := CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) u₂
    let c := CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) u₃
    let d := CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) u₄
    grassmannExp 2 (a * b + a * c + a * d + b * c + b * d + c * d) =
      1 + (a * b + a * c + a * d + b * c + b * d + c * d) + a * b * c * d := by
  dsimp only
  set a := CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) u₁
  set b := CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) u₂
  set c := CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) u₃
  set d := CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) u₄
  have hba : b * a = -(a * b) := grassmann_ι_anticomm u₂ u₁
  have hca : c * a = -(a * c) := grassmann_ι_anticomm u₃ u₁
  have hda : d * a = -(a * d) := grassmann_ι_anticomm u₄ u₁
  have hcb : c * b = -(b * c) := grassmann_ι_anticomm u₃ u₂
  have hdb : d * b = -(b * d) := grassmann_ι_anticomm u₄ u₂
  have hdc : d * c = -(c * d) := grassmann_ι_anticomm u₄ u₃
  have hzero_pair : ∀ x y z : Fin N → ℂ,
      CliffordAlgebra.ι (0 : QuadraticForm ℂ _) x * CliffordAlgebra.ι 0 y *
        (CliffordAlgebra.ι 0 x * CliffordAlgebra.ι 0 z) = 0 := by
    intro x y z
    calc CliffordAlgebra.ι 0 x * CliffordAlgebra.ι 0 y *
            (CliffordAlgebra.ι 0 x * CliffordAlgebra.ι 0 z)
        = CliffordAlgebra.ι 0 x *
            ((CliffordAlgebra.ι 0 y * CliffordAlgebra.ι 0 x) * CliffordAlgebra.ι 0 z) := by
          simp [mul_assoc]
      _ = CliffordAlgebra.ι 0 x *
            ((-(CliffordAlgebra.ι 0 x * CliffordAlgebra.ι 0 y)) * CliffordAlgebra.ι 0 z) := by
          rw [grassmann_ι_anticomm y x]
      _ = -((CliffordAlgebra.ι 0 x * CliffordAlgebra.ι 0 x) *
            (CliffordAlgebra.ι 0 y * CliffordAlgebra.ι 0 z)) := by
          simp only [neg_mul, mul_neg, mul_assoc]
      _ = 0 := by simp
  have hzero_pair2 : ∀ x y z : Fin N → ℂ,
      CliffordAlgebra.ι (0 : QuadraticForm ℂ _) x * CliffordAlgebra.ι 0 y *
        (CliffordAlgebra.ι 0 z * CliffordAlgebra.ι 0 x) = 0 := by
    intro x y z
    rw [grassmann_ι_anticomm z x, mul_neg, hzero_pair, neg_zero]
  have hzero_pair3 : ∀ x y z : Fin N → ℂ,
      CliffordAlgebra.ι (0 : QuadraticForm ℂ _) y * CliffordAlgebra.ι 0 x *
        (CliffordAlgebra.ι 0 x * CliffordAlgebra.ι 0 z) = 0 := by
    intro x y z
    rw [mul_assoc, ← mul_assoc (CliffordAlgebra.ι 0 x), grassmann_ι_sq, zero_mul, mul_zero]
  have hzero_pair4 : ∀ x y z : Fin N → ℂ,
      CliffordAlgebra.ι (0 : QuadraticForm ℂ _) y * CliffordAlgebra.ι 0 x *
        (CliffordAlgebra.ι 0 z * CliffordAlgebra.ι 0 x) = 0 := by
    intro x y z
    rw [grassmann_ι_anticomm z x, mul_neg, hzero_pair3, neg_zero]
  have hab_cd : a * b * (c * d) = a * b * c * d := by simp [mul_assoc]
  have hcd_ab : c * d * (a * b) = a * b * c * d := by
    have hcd_even : c * d ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (Fin N → ℂ)) 0 := by
      have h11 : (1 + 1 : ZMod 2) = 0 := rfl
      rw [← h11]
      exact SetLike.mul_mem_graded (CliffordAlgebra.ι_mem_evenOdd_one _ u₃)
        (CliffordAlgebra.ι_mem_evenOdd_one _ u₄)
    rw [(grassmann_even_commute hcd_even (a * b)).eq, ← mul_assoc]
  have hac_bd : a * c * (b * d) = -(a * b * c * d) := by
    calc a * c * (b * d) = a * (c * b) * d := by simp [mul_assoc]
      _ = -(a * b * c * d) := by rw [hcb]; simp only [mul_neg, neg_mul, mul_assoc]
  have hbd_ac : b * d * (a * c) = -(a * b * c * d) := by
    calc b * d * (a * c) = b * (d * a) * c := by simp [mul_assoc]
      _ = -(b * a * (d * c)) := by rw [hda]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = a * b * (d * c) := by rw [hba]; simp only [neg_mul, neg_neg]
      _ = -(a * b * c * d) := by rw [hdc]; simp only [mul_neg, mul_assoc]
  have had_bc : a * d * (b * c) = a * b * c * d := by
    calc a * d * (b * c) = a * (d * b) * c := by simp [mul_assoc]
      _ = -(a * b * (d * c)) := by rw [hdb]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = a * b * c * d := by rw [hdc]; simp only [mul_neg, neg_neg, mul_assoc]
  have hbc_ad : b * c * (a * d) = a * b * c * d := by
    calc b * c * (a * d) = b * (c * a) * d := by simp [mul_assoc]
      _ = -(b * a * c * d) := by rw [hca]; simp only [mul_neg, neg_mul, mul_assoc]
      _ = a * b * c * d := by rw [hba]; simp only [neg_mul, neg_neg, mul_assoc]
  have hQ2 : (a * b + a * c + a * d + b * c + b * d + c * d) ^ 2 = (2 : ℂ) • (a * b * c * d) := by
    rw [sq]
    simp only [add_mul, mul_add]
    rw [hzero_pair u₁ u₂ u₂, hzero_pair u₁ u₂ u₃, hzero_pair u₁ u₂ u₄,
      hzero_pair3 u₂ u₁ u₃, hzero_pair3 u₂ u₁ u₄, hab_cd,
      hzero_pair u₁ u₃ u₂, hzero_pair u₁ u₃ u₃, hzero_pair u₁ u₃ u₄,
      hzero_pair4 u₃ u₁ u₂, hac_bd, hzero_pair3 u₃ u₁ u₄,
      hzero_pair u₁ u₄ u₂, hzero_pair u₁ u₄ u₃, hzero_pair u₁ u₄ u₄,
      had_bc, hzero_pair4 u₄ u₁ u₂, hzero_pair4 u₄ u₁ u₃,
      hzero_pair2 u₂ u₃ u₁, hzero_pair4 u₃ u₂ u₁, hbc_ad,
      hzero_pair u₂ u₃ u₃, hzero_pair u₂ u₃ u₄, hzero_pair3 u₃ u₂ u₄,
      hzero_pair2 u₂ u₄ u₁, hbd_ac, hzero_pair4 u₄ u₂ u₁,
      hzero_pair u₂ u₄ u₃, hzero_pair u₂ u₄ u₄, hzero_pair4 u₄ u₂ u₃,
      hcd_ab, hzero_pair2 u₃ u₄ u₁, hzero_pair4 u₄ u₃ u₁,
      hzero_pair2 u₃ u₄ u₂, hzero_pair4 u₄ u₃ u₂, hzero_pair u₃ u₄ u₄, two_smul]
    abel
  rw [grassmannExp_two, hQ2, smul_smul]
  norm_num

/-- Combined free-fermion vertex identity: averaging four linear degree-1 Grassmann factors over a
single Ising spin equals the exact quadratic Grassmann exponential. -/
theorem plechko_site_spin_average_eq_exp {N : ℕ} (u₁ u₂ u₃ u₄ : Fin N → ℂ) :
    let a := CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) u₁
    let b := CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) u₂
    let c := CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) u₃
    let d := CliffordAlgebra.ι (0 : QuadraticForm ℂ (Fin N → ℂ)) u₄
    (1 / 2 : ℂ) •
        ∑ σ : Bool,
          (1 + (isingSpin σ : ℂ) • a) * (1 + (isingSpin σ : ℂ) • b) *
            (1 + (isingSpin σ : ℂ) • c) * (1 + (isingSpin σ : ℂ) • d) =
      grassmannExp 2 (a * b + a * c + a * d + b * c + b * d + c * d) := by
  dsimp only
  rw [plechko_site_spin_average, plechko_site_exp_eq]

/-- Ising specialization of the 2D four-bond vertex spin-averaging identity with horizontal weight
$t_h$ and vertical weight $t_v$ (repaired eqs. 3282–3287, 3360–3365). -/
theorem plechko_site_spin_average_ising (t_h t_v : ℂ) :
    let ηhO : GrassmannAlg 4 := grassmannGen 0
    let ηhX : GrassmannAlg 4 := grassmannGen 1
    let ηvO : GrassmannAlg 4 := grassmannGen 2
    let ηvX : GrassmannAlg 4 := grassmannGen 3
    (1 / 2 : ℂ) •
        ∑ σ : Bool,
          (1 + (isingSpin σ : ℂ) • ηhO) *
            (1 + (t_h * (isingSpin σ : ℂ)) • ηhX) *
            (1 + (isingSpin σ : ℂ) • ηvO) *
            (1 + (t_v * (isingSpin σ : ℂ)) • ηvX) =
      grassmannExp 2
        (t_h • (ηhO * ηhX) + ηhO * ηvO + t_v • (ηhO * ηvX) +
          t_h • (ηhX * ηvO) + (t_h * t_v) • (ηhX * ηvX) + t_v • (ηvO * ηvX)) := by
  dsimp only
  have h := plechko_site_spin_average_eq_exp
    (Pi.single (0 : Fin 4) (1 : ℂ))
    (t_h • Pi.single (1 : Fin 4) (1 : ℂ))
    (Pi.single (2 : Fin 4) (1 : ℂ))
    (t_v • Pi.single (3 : Fin 4) (1 : ℂ))
  dsimp only at h
  simp only [map_smul, ← grassmannGen_def, smul_smul, mul_smul_comm, smul_mul_assoc] at h
  convert h using 2
  · refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [mul_comm t_h (isingSpin σ : ℂ), mul_comm t_v (isingSpin σ : ℂ)]
  · rw [mul_comm t_h t_v]

/-! ### 3. Low-Temperature Domain-Wall Expansion & Samuel Local Vertex Saturation -/

/-- Number of broken (anti-aligned) horizontal bonds on the $m \times n$ torus for a spin
configuration $\sigma$. -/
def brokenHoriz (m n : ℕ) (σ : Fin m × Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin m × Fin n ↦ σ p ≠ σ (p.1, finNext p.2)).card

/-- Number of broken (anti-aligned) vertical bonds on the $m \times n$ torus for a spin
configuration $\sigma$. -/
def brokenVert (m n : ℕ) (σ : Fin m × Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun p : Fin m × Fin n ↦ σ p ≠ σ (finNext p.1, p.2)).card

/-- Definitional formula for `brokenHoriz`. -/
theorem brokenHoriz_def (m n : ℕ) (σ : Fin m × Fin n → Bool) :
    brokenHoriz m n σ =
      (Finset.univ.filter fun p : Fin m × Fin n ↦ σ p ≠ σ (p.1, finNext p.2)).card := by
  rfl

/-- Definitional formula for `brokenVert`. -/
theorem brokenVert_def (m n : ℕ) (σ : Fin m × Fin n → Bool) :
    brokenVert m n σ =
      (Finset.univ.filter fun p : Fin m × Fin n ↦ σ p ≠ σ (finNext p.1, p.2)).card := by
  rfl

private lemma sum_isingSpin_eq_card_sub_two_broken {α : Type*} [Fintype α]
    (s₁ s₂ : α → Bool) :
    (∑ p : α, isingSpin (s₁ p) * isingSpin (s₂ p)) =
      (Fintype.card α : ℝ) - 2 * ((Finset.univ.filter fun p : α ↦ s₁ p ≠ s₂ p).card : ℝ) := by
  have hpt : ∀ p : α,
      isingSpin (s₁ p) * isingSpin (s₂ p) = (1 : ℝ) - if s₁ p ≠ s₂ p then 2 else 0 := by
    intro p
    cases s₁ p <;> cases s₂ p <;> simp [isingSpin_true, isingSpin_false] <;> norm_num
  simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Low-temperature domain-wall expansion** (eqs. 3371–3375): on any finite $m \times n$ torus,
$$Z_{m,n}(K_1, K_2) = e^{mn(K_1 + K_2)} \sum_{\sigma}
  e^{-2 K_1 \cdot \mathrm{brokenHoriz}(\sigma) - 2 K_2 \cdot \mathrm{brokenVert}(\sigma)}.$$ -/
theorem torusPartition_lowTemp_expansion (m n : ℕ) (K₁ K₂ : ℝ) :
    torusPartition m n K₁ K₂ =
      Real.exp ((m * n : ℕ) * (K₁ + K₂)) *
        ∑ σ : Fin m × Fin n → Bool,
          Real.exp (-2 * K₁ * (brokenHoriz m n σ : ℝ) - 2 * K₂ * (brokenVert m n σ : ℝ)) := by
  rw [torusPartition_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← Real.exp_add]
  congr 1
  have hH := sum_isingSpin_eq_card_sub_two_broken (fun p : Fin m × Fin n ↦ σ p)
    (fun p ↦ σ (p.1, finNext p.2))
  have hV := sum_isingSpin_eq_card_sub_two_broken (fun p : Fin m × Fin n ↦ σ p)
    (fun p ↦ σ (finNext p.1, p.2))
  simp only [Fintype.card_prod, Fintype.card_fin] at hH hV
  rw [hH, hV, brokenHoriz_def, brokenVert_def]
  push_cast
  ring

/-- Global spin-reversal $\mathbb{Z}_2$ factor of `2` in the low-temperature domain-wall expansion
(eq. 3374): fixing one reference spin at $(0, 0)$ halves the sum identically for every $m, n \ge 1$.
-/
theorem torusPartition_lowTemp_two_factor {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (K₁ K₂ : ℝ) :
    torusPartition m n K₁ K₂ =
      2 * Real.exp ((m * n : ℕ) * (K₁ + K₂)) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Fin m × Fin n → Bool ↦ σ (⟨0, hm⟩, ⟨0, hn⟩) = true),
          Real.exp (-2 * K₁ * (brokenHoriz m n σ : ℝ) - 2 * K₂ * (brokenVert m n σ : ℝ)) := by
  rw [torusPartition_lowTemp_expansion]
  let p₀ : Fin m × Fin n := (⟨0, hm⟩, ⟨0, hn⟩)
  let S : Finset (Fin m × Fin n → Bool) := Finset.univ.filter fun σ ↦ σ p₀ = true
  let T : Finset (Fin m × Fin n → Bool) := Finset.univ.filter fun σ ↦ σ p₀ = false
  have hunion : Finset.univ = S ∪ T := by
    ext σ; simp only [S, T, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      true_iff]
    cases σ p₀ <;> simp
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro σ hS hT
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hS hT
    rw [hS] at hT; exact Bool.noConfusion hT
  have hflip : ∀ σ : Fin m × Fin n → Bool,
      brokenHoriz m n (fun p ↦ !(σ p)) = brokenHoriz m n σ ∧
        brokenVert m n (fun p ↦ !(σ p)) = brokenVert m n σ := by
    intro σ
    constructor <;> simp [brokenHoriz_def, brokenVert_def]
  have hsumT :
      (∑ σ ∈ T, Real.exp (-2 * K₁ * (brokenHoriz m n σ : ℝ) - 2 * K₂ * (brokenVert m n σ : ℝ))) =
      ∑ σ ∈ S,
        Real.exp (-2 * K₁ * (brokenHoriz m n σ : ℝ) - 2 * K₂ * (brokenVert m n σ : ℝ)) := by
    refine Finset.sum_bij (fun σ _ p ↦ !(σ p)) ?_ ?_ ?_ ?_
    · intro σ hσ
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simp [hσ]
    · intro σ₁ _ σ₂ _ heq
      funext p
      have hp := congrFun heq p
      cases h1 : σ₁ p <;> cases h2 : σ₂ p <;> simp_all
    · intro τ hτ
      refine ⟨fun p ↦ !(τ p), ?_, by funext p; simp⟩
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      simp [hτ]
    · intro σ _
      rw [(hflip σ).1, (hflip σ).2]
  conv_lhs => rw [hunion, Finset.sum_union hdisj, hsumT]
  ring

/-- Samuel's local single-site quadratic Grassmann action on four site variables
$(\eta^{h^O}, \eta^{h^X}, \eta^{v^O}, \eta^{v^X}) = (\eta_0, \eta_1, \eta_2, \eta_3)$
(eqs. 3436, 3463):
$$A_{\mathrm{loc}} = a_1 \eta^{h^X}\eta^{v^O} + a_3 \eta^{v^X}\eta^{h^O}
  + a_2 \eta^{v^X}\eta^{h^X} + a_4 \eta^{v^O}\eta^{h^O}
  + b_h \eta^{h^O}\eta^{h^X} + b_v \eta^{v^O}\eta^{v^X}.$$ -/
noncomputable def samuelLocalAction (a₁ a₂ a₃ a₄ b_h b_v : ℂ) : GrassmannAlg 4 :=
  a₁ • (grassmannGen 1 * grassmannGen 2) +
    a₃ • (grassmannGen 3 * grassmannGen 0) +
    a₂ • (grassmannGen 3 * grassmannGen 1) +
    a₄ • (grassmannGen 2 * grassmannGen 0) +
    b_h • (grassmannGen 0 * grassmannGen 1) +
    b_v • (grassmannGen 2 * grassmannGen 3)

/-- Definitional formula for `samuelLocalAction`. -/
theorem samuelLocalAction_def (a₁ a₂ a₃ a₄ b_h b_v : ℂ) :
    samuelLocalAction a₁ a₂ a₃ a₄ b_h b_v =
      a₁ • (grassmannGen 1 * grassmannGen 2) +
        a₃ • (grassmannGen 3 * grassmannGen 0) +
        a₂ • (grassmannGen 3 * grassmannGen 1) +
        a₄ • (grassmannGen 2 * grassmannGen 0) +
        b_h • (grassmannGen 0 * grassmannGen 1) +
        b_v • (grassmannGen 2 * grassmannGen 3) := by
  rfl

/-- **Samuel local vertex saturation weight** (repaired eqs. 3488–3500):
$$\int d\eta^{h^O} d\eta^{h^X} d\eta^{v^O} d\eta^{v^X}\, \exp_2(A_{\mathrm{loc}})
  = b_h b_v - a_1 a_3 - a_2 a_4.$$ -/
theorem grassmannInt_samuelLocalAction (a₁ a₂ a₃ a₄ b_h b_v : ℂ) :
    grassmannInt 4 (grassmannExp 2 (samuelLocalAction a₁ a₂ a₃ a₄ b_h b_v)) =
      b_h * b_v - a₁ * a₃ - a₂ * a₄ := by
  let M : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ :=
    !![0, b_h, -a₄, -a₃;
       -b_h, 0, a₁, -a₂;
       a₄, -a₁, 0, b_v;
       a₃, a₂, -b_v, 0]
  have hM : M.IsAlternating := by
    refine Matrix.isAlternating_iff.mpr ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [M]
    · intro i; fin_cases i <;> simp [M]
  have hact : pfaffianAction (m := 2) M = samuelLocalAction a₁ a₂ a₃ a₄ b_h b_v := by
    rw [pfaffianAction_def, samuelLocalAction_def]
    change (1 / 2 : ℂ) • ∑ i : Fin 4, ∑ j : Fin 4,
        M i j • (grassmannGen (N := 4) i * grassmannGen (N := 4) j) = _
    simp only [Fin.sum_univ_four, M, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, zero_smul, add_zero, zero_add]
    have h10 : grassmannGen (N := 4) 1 * grassmannGen 0 = -(grassmannGen 0 * grassmannGen 1) :=
      grassmannGen_anticomm 1 0
    have h02 : grassmannGen (N := 4) 0 * grassmannGen 2 = -(grassmannGen 2 * grassmannGen 0) :=
      grassmannGen_anticomm 0 2
    have h03 : grassmannGen (N := 4) 0 * grassmannGen 3 = -(grassmannGen 3 * grassmannGen 0) :=
      grassmannGen_anticomm 0 3
    have h21 : grassmannGen (N := 4) 2 * grassmannGen 1 = -(grassmannGen 1 * grassmannGen 2) :=
      grassmannGen_anticomm 2 1
    have h13 : grassmannGen (N := 4) 1 * grassmannGen 3 = -(grassmannGen 3 * grassmannGen 1) :=
      grassmannGen_anticomm 1 3
    have h32 : grassmannGen (N := 4) 3 * grassmannGen 2 = -(grassmannGen 2 * grassmannGen 3) :=
      grassmannGen_anticomm 3 2
    rw [h10, h02, h03, h21, h13, h32]
    simp only [smul_neg, neg_smul, neg_neg]
    have h2s : ∀ x : GrassmannAlg 4, (1 / 2 : ℂ) • (x + x) = x := fun x ↦ by
      rw [← two_smul ℂ x, smul_smul]; norm_num
    rw [← h2s (a₁ • (grassmannGen 1 * grassmannGen 2) + a₃ • (grassmannGen 3 * grassmannGen 0) +
      a₂ • (grassmannGen 3 * grassmannGen 1) + a₄ • (grassmannGen 2 * grassmannGen 0) +
      b_h • (grassmannGen 0 * grassmannGen 1) + b_v • (grassmannGen 2 * grassmannGen 3))]
    congr 1
    abel
  rw [← hact]
  change grassmannInt (2 * 2) (grassmannExp 2 (pfaffianAction (m := 2) M)) = _
  rw [grassmannInt_pfaffian hM, Matrix.IsAlternating.pfaffian_two]
  change b_h * b_v - (-a₄) * (-a₂) + (-a₃) * a₁ = _
  ring

/-- Ising specialization of the local Samuel vertex saturation weight ($a_i = b_h = b_v = -1$):
each empty site contributes the phase factor $-1$ (eq. 3500). -/
theorem grassmannInt_samuelLocalAction_ising :
    grassmannInt 4 (grassmannExp 2 (samuelLocalAction (-1) (-1) (-1) (-1) (-1) (-1))) = -1 := by
  rw [grassmannInt_samuelLocalAction]
  norm_num


end Papers.arxiv_2504_09661
