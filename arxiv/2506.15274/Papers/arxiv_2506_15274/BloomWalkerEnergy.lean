module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmoy Bera, E. Malavika, "Metric
   Poissonian pair correlation and additive energy", arXiv:2506.15274 (v2),
   https://arxiv.org/abs/2506.15274. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15274.Defs

import PaperLib.Combinatorics.PlanarIncidence.SzemerediTrotter
import PaperLib.NumberTheory.Harmonic.LogarithmicBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Multiplicative Energy of Representation Functions and Multiplicative Energy Bounds

This module proves two families of multiplicative fourth-moment and GCD-sum estimates for the
formalization of Bera–Malavika (*Metric Poissonian pair correlation and additive energy*,
`arXiv:2506.15274v2`):

- **Bloom–Walker multiplicative energy bound for $r_A$**: using the planar Szemerédi–Trotter
  point–line incidence theorem (`AffineSubspace.pointLineIncidences_le_szemerediTrotter`) on
  $A \times A \subseteq \mathbb{R}^2$, we prove under standard Lean axioms that
  $\sum_{ab = cd,\, a,b,c,d \ge 1} r_A(a) r_A(b) r_A(c) r_A(d) \le C_1 |A|^6 \log |A|$ for an
  explicit constant $C_1 = 2^{20}$ (`bloomWalker_multEnergy_repFun_le_const` and
  `bloomWalker_multEnergy_repFun_le`).
- **Elementary coprime-pair, GCD-sum, and flat-weight multiplicative energy bounds**: explicit
  lower and upper estimates (`card_coprime_pairs_ge`, `sum_gcd_div_sqrt_Icc_ge`,
  `card_mul_eq_mul_Icc_le`) supporting the normalized counterexample family on $[1, m]$ for the
  unnormalized GCD-sum bound in Section 3 of the paper.

## Main declarations

- `Papers.arxiv_2506_15274.bloomWalker_multEnergy_repFun_le_const`
- `Papers.arxiv_2506_15274.bloomWalker_multEnergy_repFun_le`
- `Papers.arxiv_2506_15274.card_coprime_pairs_ge`
- `Papers.arxiv_2506_15274.sum_gcd_div_sqrt_Icc_ge`
- `Papers.arxiv_2506_15274.card_mul_eq_mul_Icc_le`

## Source correspondence

- Section 3 (`MPPC_and_additive_energy.tex`, lines 330–333, Theorem 3.2):
  `bloomWalker_multEnergy_repFun_le_const`, `bloomWalker_multEnergy_repFun_le`.
- Section 3 (`MPPC_and_additive_energy.tex`, lines 278–327, counterexample estimates for
  Theorem 3.1): `card_coprime_pairs_ge`, `sum_gcd_div_sqrt_Icc_ge`, `card_mul_eq_mul_Icc_le`
  (establishing the quantitative bounds needed to construct the unnormalized counterexample family
  to the Section 3 GCD-sum inequality when $\|f\|_2 < 1$).
-/

public section

open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2506_15274

/-! ### 1. Bloom–Walker Multiplicative Energy Bound via Szemerédi–Trotter -/

section BloomWalker

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def pVec (x y : ℝ) : E2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp]
private lemma pVec_apply_zero (x y : ℝ) : pVec x y 0 = x := rfl

@[simp]
private lemma pVec_apply_one (x y : ℝ) : pVec x y 1 = y := rfl

private lemma pVec_injective : Function.Injective (Function.uncurry pVec) := by
  intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have h0 : pVec x₁ y₁ 0 = pVec x₂ y₂ 0 := congrArg (fun v : E2 ↦ v 0) h
  have h1 : pVec x₁ y₁ 1 = pVec x₂ y₂ 1 := congrArg (fun v : E2 ↦ v 1) h
  exact Prod.ext h0 h1

private lemma pVec_eq_iff {x₁ y₁ x₂ y₂ : ℝ} : pVec x₁ y₁ = pVec x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨fun h ↦ ⟨congrArg (fun v : E2 ↦ v 0) h, congrArg (fun v : E2 ↦ v 1) h⟩,
    fun ⟨hx, hy⟩ ↦ by rw [hx, hy]⟩

private lemma inner_pVec (a₀ a₁ x y : ℝ) :
    ⟪pVec a₀ a₁, pVec x y⟫ = a₀ * x + a₁ * y := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [pVec, mul_comm]

private noncomputable def ratioLine (lam : ℚ) (c : ℝ) : AffineSubspace ℝ E2 :=
  AffineSubspace.innerEqLine (pVec 1 (-(lam : ℝ))) c

private lemma mem_ratioLine_iff (lam : ℚ) (c : ℝ) (p : E2) :
    p ∈ ratioLine lam c ↔ p 0 - (lam : ℝ) * p 1 = c := by
  rw [ratioLine, AffineSubspace.mem_innerEqLine_iff]
  have hp : p = pVec (p 0) (p 1) := by
    ext i
    fin_cases i <;> rfl
  conv_lhs => lhs; rhs; rw [hp]
  rw [inner_pVec]
  ring_nf

private lemma normal_ratioLine_ne_zero (lam : ℚ) : pVec 1 (-(lam : ℝ)) ≠ 0 := by
  intro h
  have h0 : pVec 1 (-(lam : ℝ)) 0 = (0 : E2) 0 := congrArg (fun v : E2 ↦ v 0) h
  norm_num [pVec] at h0

private lemma finrank_direction_ratioLine (lam : ℚ) (c : ℝ) :
    Module.finrank ℝ (ratioLine lam c).direction = 1 :=
  AffineSubspace.finrank_direction_innerEqLine (normal_ratioLine_ne_zero lam) c

private lemma ratioLine_injective : Function.Injective (fun p : ℚ × ℝ ↦ ratioLine p.1 p.2) := by
  intro ⟨lam₁, c₁⟩ ⟨lam₂, c₂⟩ h
  dsimp only at h
  have h0 : pVec c₁ 0 ∈ ratioLine lam₁ c₁ := by
    rw [mem_ratioLine_iff, pVec_apply_zero, pVec_apply_one]; ring
  have h0' : pVec c₁ 0 ∈ ratioLine lam₂ c₂ := by rw [← h]; exact h0
  rw [mem_ratioLine_iff, pVec_apply_zero, pVec_apply_one, mul_zero, sub_zero] at h0'
  have h1 : pVec (c₁ + (lam₁ : ℝ)) 1 ∈ ratioLine lam₁ c₁ := by
    rw [mem_ratioLine_iff, pVec_apply_zero, pVec_apply_one]; ring
  have h1' : pVec (c₁ + (lam₁ : ℝ)) 1 ∈ ratioLine lam₂ c₂ := by rw [← h]; exact h1
  rw [mem_ratioLine_iff, pVec_apply_zero, pVec_apply_one, mul_one] at h1'
  have hlam : (lam₁ : ℝ) = (lam₂ : ℝ) := by linarith
  exact Prod.ext (Rat.cast_injective hlam) h0'

private noncomputable def diffPointSet (A : Finset ℕ) : Finset E2 := by
  classical
  exact (A ×ˢ A).image fun p ↦ pVec (p.1 : ℝ) (p.2 : ℝ)

private lemma mem_diffPointSet_of_mem {A : Finset ℕ} {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) :
    pVec (x : ℝ) (y : ℝ) ∈ diffPointSet A := by
  classical
  exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, rfl⟩

private lemma card_diffPointSet (A : Finset ℕ) : (diffPointSet A).card = A.card ^ 2 := by
  classical
  have hinj : Function.Injective (fun p : ℕ × ℕ ↦ pVec (p.1 : ℝ) (p.2 : ℝ)) := by
    intro p q h
    obtain ⟨hx, hy⟩ := pVec_eq_iff.mp h
    exact Prod.ext (Nat.cast_injective hx) (Nat.cast_injective hy)
  rw [diffPointSet, Finset.card_image_of_injective _ hinj, Finset.card_product, sq]

private noncomputable def nLine (A : Finset ℕ) (lam : ℚ) (b : ℝ) : ℕ := by
  classical
  exact ((diffPointSet A).filter fun p ↦ p ∈ ratioLine lam b).card

private lemma card_filter_ratioLine_le (A : Finset ℕ) (lam : ℚ) (b : ℝ) :
    nLine A lam b ≤ A.card := by
  classical
  rw [nLine]
  have hsub : ((diffPointSet A).filter fun p ↦ p ∈ ratioLine lam b).card ≤
      (A.image (Nat.cast : ℕ → ℝ)).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ p 1) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, diffPointSet, Finset.mem_image,
        Finset.mem_product] at hp
      obtain ⟨⟨⟨x, y⟩, ⟨_, hy⟩, rfl⟩, _⟩ := hp
      exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy)
    · intro p hp q hq heq
      simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
      have hp0 := (mem_ratioLine_iff lam b p).mp hp.2
      have hq0 := (mem_ratioLine_iff lam b q).mp hq.2
      have heq1 : p 1 = q 1 := heq
      have heq0 : p 0 = q 0 := by rw [heq1] at hp0; linarith
      ext i
      fin_cases i
      · exact heq0
      · exact heq1
  exact hsub.trans Finset.card_image_le

private def posRep (A : Finset ℕ) (n : ℕ) : ℝ :=
  if 0 < n then (repFun A (n : ℤ) : ℝ) else 0

private def slopeSet (A : Finset ℕ) : Finset ℚ :=
  (Finset.Icc 1 (A.sup id) ×ˢ Finset.Icc 1 (A.sup id)).image fun p ↦ (p.1 : ℚ) / (p.2 : ℚ)

private def slopeMass (A : Finset ℕ) (lam : ℚ) : ℝ :=
  ∑ a ∈ Finset.Icc 1 (A.sup id), ∑ c ∈ Finset.Icc 1 (A.sup id),
    if (a : ℚ) = lam * (c : ℚ) then
      (repFun A (a : ℤ) : ℝ) * (repFun A (c : ℤ) : ℝ)
    else 0

private lemma slopeMass_nonneg (A : Finset ℕ) (lam : ℚ) : 0 ≤ slopeMass A lam :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

private lemma sum_double_sq_eq {ι : Type*} (S : Finset ι) (term : ι → ι → ℝ) :
    (∑ a ∈ S, ∑ c ∈ S, term a c) ^ 2 =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, term a c * term d b := by
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  calc ∑ c ∈ S, ∑ d ∈ S, ∑ b ∈ S, term a c * term d b
      = ∑ c ∈ S, ∑ b ∈ S, ∑ d ∈ S, term a c * term d b :=
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm
    _ = ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, term a c * term d b := Finset.sum_comm

private lemma multEnergySum_posRep_eq (A : Finset ℕ) :
    multEnergySum (posRep A) = ∑ lam ∈ slopeSet A, slopeMass A lam ^ 2 := by
  set S : Finset ℕ := Finset.Icc 1 (A.sup id)
  have hsupp : ∀ n, posRep A n ≠ 0 → n ∈ S := by
    intro n hn
    simp only [posRep, ne_eq, ite_eq_right_iff, Nat.cast_eq_zero, not_forall] at hn
    obtain ⟨hnpos, hrep⟩ := hn
    have hle := abs_le_sup_of_repFun_ne_zero hrep
    rw [abs_of_nonneg (Int.natCast_nonneg n)] at hle
    exact Finset.mem_Icc.mpr ⟨hnpos, by exact_mod_cast hle⟩
  have hSE : S.erase 0 = S := Finset.erase_eq_of_notMem (by simp [S])
  have hLHS : multEnergySum (posRep A) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
        if a * b = c * d then
          (repFun A (a : ℤ) : ℝ) * (repFun A (b : ℤ) : ℝ) *
            (repFun A (c : ℤ) : ℝ) * (repFun A (d : ℤ) : ℝ)
        else 0 := by
    rw [multEnergySum_eq_sum hsupp, hSE]
    refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦
      Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun d hd ↦ ?_
    have ha0 : 0 < a := (Finset.mem_Icc.mp ha).1
    have hb0 : 0 < b := (Finset.mem_Icc.mp hb).1
    have hc0 : 0 < c := (Finset.mem_Icc.mp hc).1
    have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
    simp [posRep, ha0, hb0, hc0, hd0]
  have hRHS : ∑ lam ∈ slopeSet A, slopeMass A lam ^ 2 =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
        ∑ lam ∈ slopeSet A,
          if (a : ℚ) = lam * (c : ℚ) ∧ (d : ℚ) = lam * (b : ℚ) then
            (repFun A (a : ℤ) : ℝ) * (repFun A (b : ℤ) : ℝ) *
              (repFun A (c : ℤ) : ℝ) * (repFun A (d : ℤ) : ℝ)
          else 0 := by
    have hsq : ∀ lam : ℚ, slopeMass A lam ^ 2 =
        ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
          if (a : ℚ) = lam * (c : ℚ) ∧ (d : ℚ) = lam * (b : ℚ) then
            (repFun A (a : ℤ) : ℝ) * (repFun A (b : ℤ) : ℝ) *
              (repFun A (c : ℤ) : ℝ) * (repFun A (d : ℤ) : ℝ)
          else 0 := fun lam ↦ by
      let term : ℕ → ℕ → ℝ := fun x y ↦
        if (x : ℚ) = lam * (y : ℚ) then (repFun A (x : ℤ) : ℝ) * (repFun A (y : ℤ) : ℝ) else 0
      change (∑ a ∈ S, ∑ c ∈ S, term a c) ^ 2 = _
      rw [sum_double_sq_eq S term]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
        Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      dsimp only [term]
      by_cases h1 : (a : ℚ) = lam * (c : ℚ) <;> by_cases h2 : (d : ℚ) = lam * (b : ℚ) <;>
        simp [h1, h2]
      ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hLHS, hRHS]
  refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦
    Finset.sum_congr rfl fun c hc ↦ Finset.sum_congr rfl fun d hd ↦ ?_
  have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hb).1])
  have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by linarith [(Finset.mem_Icc.mp hc).1])
  by_cases heq : a * b = c * d
  · have heqQ : (a : ℚ) * (b : ℚ) = (c : ℚ) * (d : ℚ) := by exact_mod_cast heq
    have hlam_mem : (a : ℚ) / (c : ℚ) ∈ slopeSet A :=
      Finset.mem_image.mpr ⟨(a, c), Finset.mem_product.mpr ⟨ha, hc⟩, rfl⟩
    have huniq : ∀ lam : ℚ,
        ((a : ℚ) = lam * (c : ℚ) ∧ (d : ℚ) = lam * (b : ℚ)) ↔
          lam = (a : ℚ) / (c : ℚ) := by
      intro lam
      constructor
      · rintro ⟨hac, _⟩
        exact eq_div_of_mul_eq hc0 hac.symm
      · rintro rfl
        refine ⟨(div_mul_cancel₀ _ hc0).symm, ?_⟩
        field_simp [hb0, hc0]
        linarith [heqQ]
    simp_rw [huniq, Finset.sum_ite_eq']
    simp [heq, hlam_mem]
  · have hsum0 : ∑ lam ∈ slopeSet A,
        (if (a : ℚ) = lam * (c : ℚ) ∧ (d : ℚ) = lam * (b : ℚ) then
          (repFun A (a : ℤ) : ℝ) * (repFun A (b : ℤ) : ℝ) *
            (repFun A (c : ℤ) : ℝ) * (repFun A (d : ℤ) : ℝ)
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun lam _ ↦ ?_
      split_ifs with hpair
      · have hq : (a : ℚ) * (b : ℚ) = (c : ℚ) * (d : ℚ) := by
          calc (a : ℚ) * (b : ℚ) = (lam * (c : ℚ)) * (b : ℚ) := by rw [hpair.1]
            _ = (c : ℚ) * (lam * (b : ℚ)) := by ring
            _ = (c : ℚ) * (d : ℚ) := by rw [← hpair.2]
        exact False.elim (heq (by exact_mod_cast hq))
      · rfl
    rw [hsum0]
    simp [heq]

private noncomputable def interceptSet (A : Finset ℕ) (lam : ℚ) : Finset ℝ := by
  classical
  exact ((diffPointSet A).image fun p ↦ p 0 - (lam : ℝ) * p 1).filter fun b ↦ 2 ≤ nLine A lam b

private lemma slopeMass_le_sum_sq_nLine (A : Finset ℕ) (lam : ℚ) :
    slopeMass A lam ≤ ∑ b ∈ interceptSet A lam, (nLine A lam b : ℝ) ^ 2 := by
  classical
  set S : Finset ℕ := Finset.Icc 1 (A.sup id)
  set Q : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q ↦
      q.1.2 < q.1.1 ∧ q.2.2 < q.2.1 ∧
        ((q.1.1 : ℚ) - (q.1.2 : ℚ)) = lam * ((q.2.1 : ℚ) - (q.2.2 : ℚ))
  have hQ_ge : slopeMass A lam ≤ (Q.card : ℝ) := by
    let Pac : Finset (ℕ × ℕ) :=
      (S ×ˢ S).filter fun ac ↦ (ac.1 : ℚ) = lam * (ac.2 : ℚ)
    let fiber : ℕ × ℕ → Finset ((ℕ × ℕ) × (ℕ × ℕ)) := fun ac ↦
      ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun q ↦
        (q.1.1 : ℤ) - (q.1.2 : ℤ) = (ac.1 : ℤ) ∧
          (q.2.1 : ℤ) - (q.2.2 : ℤ) = (ac.2 : ℤ)
    have hfib_card : ∀ ac : ℕ × ℕ,
        (fiber ac).card = repFun A (ac.1 : ℤ) * repFun A (ac.2 : ℤ) := fun ac ↦ by
      rw [repFun_def, repFun_def, ← Finset.card_product]
      refine Finset.card_bij (fun q _ ↦ q) ?_ (fun _ _ _ _ h ↦ h) ?_
      · intro q hq
        simp only [fiber, Finset.mem_filter, Finset.mem_product] at hq ⊢
        exact ⟨⟨⟨hq.1.1.1, hq.1.1.2⟩, hq.2.1⟩, ⟨⟨hq.1.2.1, hq.1.2.2⟩, hq.2.2⟩⟩
      · intro q hq
        simp only [fiber, Finset.mem_product, Finset.mem_filter] at hq ⊢
        exact ⟨q, ⟨⟨⟨hq.1.1.1, hq.1.1.2⟩, ⟨hq.2.1.1, hq.2.1.2⟩⟩, hq.1.2, hq.2.2⟩, rfl⟩
    have hdisj : (Pac : Set (ℕ × ℕ)).PairwiseDisjoint fiber := by
      intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro q hqx hqy
      simp only [fiber, Finset.mem_filter] at hqx hqy
      apply hxy
      ext
      · exact_mod_cast (hqx.2.1.symm.trans hqy.2.1)
      · exact_mod_cast (hqx.2.2.symm.trans hqy.2.2)
    have hsub : Pac.biUnion fiber ⊆ Q := by
      intro q hq
      simp only [Finset.mem_biUnion, Pac, fiber, Finset.mem_filter] at hq
      rcases hq with ⟨⟨a, c⟩, ⟨⟨hacS, hac⟩, ⟨hqA, hq1, hq2⟩⟩⟩
      have haS : a ∈ S := (Finset.mem_product.mp hacS).1
      have hcS : c ∈ S := (Finset.mem_product.mp hacS).2
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp haS).1
      have hc1 : 1 ≤ c := (Finset.mem_Icc.mp hcS).1
      have hx_lt : q.1.2 < q.1.1 := by omega
      have hy_lt : q.2.2 < q.2.1 := by omega
      have hqrat : ((q.1.1 : ℚ) - (q.1.2 : ℚ)) = lam * ((q.2.1 : ℚ) - (q.2.2 : ℚ)) := by
        have h1 : (q.1.1 : ℚ) - (q.1.2 : ℚ) = (a : ℚ) := by exact_mod_cast hq1
        have h2 : (q.2.1 : ℚ) - (q.2.2 : ℚ) = (c : ℚ) := by exact_mod_cast hq2
        rw [h1, h2, hac]
      exact Finset.mem_filter.mpr ⟨hqA, hx_lt, hy_lt, hqrat⟩
    have hsum_nat : ∑ ac ∈ Pac, (fiber ac).card ≤ Q.card := by
      rw [← Finset.card_biUnion hdisj]
      exact Finset.card_le_card hsub
    have hsum_eq : slopeMass A lam = ((∑ ac ∈ Pac, (fiber ac).card : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      simp_rw [hfib_card, Nat.cast_mul, Pac, Finset.sum_filter, Finset.sum_product]
      rfl
    rw [hsum_eq]
    exact_mod_cast hsum_nat
  have hQ_le : Q.card ≤ ∑ b ∈ interceptSet A lam, nLine A lam b ^ 2 := by
    let target : Finset (Σ b : ℝ, E2 × E2) :=
      (interceptSet A lam).sigma fun b ↦
        ((diffPointSet A).filter fun p ↦ p ∈ ratioLine lam b) ×ˢ
          ((diffPointSet A).filter fun p ↦ p ∈ ratioLine lam b)
    let g : (ℕ × ℕ) × (ℕ × ℕ) → Σ b : ℝ, E2 × E2 := fun q ↦
      ⟨(q.1.1 : ℝ) - (lam : ℝ) * (q.2.1 : ℝ),
        (pVec (q.1.1 : ℝ) (q.2.1 : ℝ), pVec (q.1.2 : ℝ) (q.2.2 : ℝ))⟩
    have hg_le : Q.card ≤ target.card := by
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro q hq
        simp only [Q, Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq
        rcases hq with ⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hx_lt, hy_lt, hrat⟩
        set b : ℝ := (q.1.1 : ℝ) - (lam : ℝ) * (q.2.1 : ℝ)
        set p₁ : E2 := pVec (q.1.1 : ℝ) (q.2.1 : ℝ)
        set p₂ : E2 := pVec (q.1.2 : ℝ) (q.2.2 : ℝ)
        have hp₁P : p₁ ∈ diffPointSet A := mem_diffPointSet_of_mem hx1 hy1
        have hp₂P : p₂ ∈ diffPointSet A := mem_diffPointSet_of_mem hx2 hy2
        have hp₁L : p₁ ∈ ratioLine lam b := by
          rw [mem_ratioLine_iff, pVec_apply_zero, pVec_apply_one]
        have hp₂L : p₂ ∈ ratioLine lam b := by
          rw [mem_ratioLine_iff, pVec_apply_zero, pVec_apply_one]
          have hreal : (q.1.1 : ℝ) - (q.1.2 : ℝ) = (lam : ℝ) * ((q.2.1 : ℝ) - (q.2.2 : ℝ)) := by
            exact_mod_cast hrat
          linarith
        have hp_ne : p₁ ≠ p₂ := by
          intro heq
          have heq1 : p₁ 1 = p₂ 1 := congrArg (fun v : E2 ↦ v 1) heq
          simp only [p₁, p₂, pVec_apply_one, Nat.cast_inj] at heq1
          omega
        have h2 : 2 ≤ nLine A lam b := by
          rw [nLine]
          have hpair : ({p₁, p₂} : Finset E2) ⊆
              (diffPointSet A).filter fun p ↦ p ∈ ratioLine lam b := by
            intro p hp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
          calc 2 = ({p₁, p₂} : Finset E2).card := (Finset.card_pair hp_ne).symm
            _ ≤ ((diffPointSet A).filter fun p ↦ p ∈ ratioLine lam b).card :=
                Finset.card_le_card hpair
        have hb_mem : b ∈ interceptSet A lam := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p₁, hp₁P, ?_⟩, h2⟩
          simp [p₁, b]
        exact Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨hb_mem,
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hp₁P, hp₁L⟩,
            Finset.mem_filter.mpr ⟨hp₂P, hp₂L⟩⟩⟩)
      · intro q₁ _ q₂ _ heq
        have hpair : (pVec (q₁.1.1 : ℝ) (q₁.2.1 : ℝ), pVec (q₁.1.2 : ℝ) (q₁.2.2 : ℝ)) =
            (pVec (q₂.1.1 : ℝ) (q₂.2.1 : ℝ), pVec (q₂.1.2 : ℝ) (q₂.2.2 : ℝ)) := by
          have := congrArg Sigma.snd heq
          dsimp [g] at this
          exact this
        obtain ⟨hx1R, hy1R⟩ := pVec_eq_iff.mp (congrArg Prod.fst hpair)
        obtain ⟨hx2R, hy2R⟩ := pVec_eq_iff.mp (congrArg Prod.snd hpair)
        exact Prod.ext (Prod.ext (Nat.cast_injective hx1R) (Nat.cast_injective hx2R))
          (Prod.ext (Nat.cast_injective hy1R) (Nat.cast_injective hy2R))
    have htarget : target.card = ∑ b ∈ interceptSet A lam, nLine A lam b ^ 2 := by
      simp only [target, Finset.card_sigma, Finset.card_product, nLine, sq]
    exact hg_le.trans_eq htarget
  exact hQ_ge.trans (by exact_mod_cast hQ_le)

private noncomputable def shellIntercepts (A : Finset ℕ) (lam : ℚ) (j : ℕ) : Finset ℝ :=
  (interceptSet A lam).filter fun b ↦ 2 ^ j ≤ nLine A lam b ∧ nLine A lam b < 2 ^ (j + 1)

private noncomputable def uWeight (A : Finset ℕ) (lam : ℚ) (j : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * j) * ((shellIntercepts A lam j).card : ℝ)

private lemma uWeight_nonneg (A : Finset ℕ) (lam : ℚ) (j : ℕ) : 0 ≤ uWeight A lam j := by
  unfold uWeight; positivity

private lemma slopeMass_le_four_mul_sum_u (A : Finset ℕ) (lam : ℚ) :
    slopeMass A lam ≤ 4 * ∑ j ∈ Finset.Icc 1 (Nat.log 2 A.card), uWeight A lam j := by
  set J : ℕ := Nat.log 2 A.card
  have hdisj : (Finset.Icc 1 J : Set ℕ).PairwiseDisjoint (shellIntercepts A lam) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro b hbi hbj
    have hi := (Finset.mem_filter.mp hbi).2
    have hj := (Finset.mem_filter.mp hbj).2
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hpow : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hlt
      omega
    · have hpow : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hlt
      omega
  have hpart : (Finset.Icc 1 J).biUnion (shellIntercepts A lam) = interceptSet A lam := by
    ext b
    simp only [Finset.mem_biUnion, Finset.mem_Icc, shellIntercepts, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hb, _⟩; exact hb
    · intro hb
      have hb2 : 2 ≤ nLine A lam b := (Finset.mem_filter.mp hb).2
      have hbA : nLine A lam b ≤ A.card := card_filter_ratioLine_le A lam b
      refine ⟨Nat.log 2 (nLine A lam b), ⟨?_, ?_⟩, hb,
        Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self one_lt_two _⟩
      · have h1 : Nat.log 2 2 ≤ Nat.log 2 (nLine A lam b) := Nat.log_mono_right hb2
        have h2 : Nat.log 2 2 = 1 := by decide
        omega
      · exact Nat.log_mono_right hbA
  calc slopeMass A lam
      ≤ ∑ b ∈ interceptSet A lam, (nLine A lam b : ℝ) ^ 2 :=
        slopeMass_le_sum_sq_nLine A lam
    _ = ∑ j ∈ Finset.Icc 1 J, ∑ b ∈ shellIntercepts A lam j, (nLine A lam b : ℝ) ^ 2 := by
        rw [← hpart, Finset.sum_biUnion hdisj]
    _ ≤ ∑ j ∈ Finset.Icc 1 J, ∑ _b ∈ shellIntercepts A lam j, (4 : ℝ) * (2 : ℝ) ^ (2 * j) := by
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun b hb ↦ ?_
        have hlt : nLine A lam b ≤ 2 ^ (j + 1) := (Finset.mem_filter.mp hb).2.2.le
        have hltR : (nLine A lam b : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast hlt
        calc (nLine A lam b : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (j + 1)) ^ 2 :=
              sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (nLine A lam b)]) hltR
          _ = 4 * (2 : ℝ) ^ (2 * j) := by ring
    _ = 4 * ∑ j ∈ Finset.Icc 1 J, uWeight A lam j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul, uWeight]
        ring

private lemma uWeight_le_two_pow_mul_card_sq (A : Finset ℕ) (lam : ℚ) (j : ℕ) :
    uWeight A lam j ≤ (2 : ℝ) ^ j * (A.card : ℝ) ^ 2 := by
  classical
  let fib : ℝ → Finset E2 := fun b ↦ (diffPointSet A).filter fun p ↦ p ∈ ratioLine lam b
  have hdisj : (shellIntercepts A lam j : Set ℝ).PairwiseDisjoint fib := by
    intro b₁ _ b₂ _ hbne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    have h1 := (mem_ratioLine_iff lam b₁ p).mp (Finset.mem_filter.mp hp₁).2
    have h2 := (mem_ratioLine_iff lam b₂ p).mp (Finset.mem_filter.mp hp₂).2
    exact hbne (h1.symm.trans h2)
  have hsub : (shellIntercepts A lam j).biUnion fib ⊆ diffPointSet A := by
    intro p hp
    obtain ⟨b, _, hpb⟩ := Finset.mem_biUnion.mp hp
    exact (Finset.mem_filter.mp hpb).1
  have hcard : 2 ^ j * (shellIntercepts A lam j).card ≤ A.card ^ 2 := by
    calc 2 ^ j * (shellIntercepts A lam j).card
        = ∑ _b ∈ shellIntercepts A lam j, 2 ^ j := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ shellIntercepts A lam j, (fib b).card := by
          refine Finset.sum_le_sum fun b hb ↦ ?_
          exact (Finset.mem_filter.mp hb).2.1
      _ = ((shellIntercepts A lam j).biUnion fib).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (diffPointSet A).card := Finset.card_le_card hsub
      _ = A.card ^ 2 := card_diffPointSet A
  have hcardR : (2 : ℝ) ^ j * ((shellIntercepts A lam j).card : ℝ) ≤ (A.card : ℝ) ^ 2 := by
    exact_mod_cast hcard
  calc uWeight A lam j = (2 : ℝ) ^ j * ((2 : ℝ) ^ j * ((shellIntercepts A lam j).card : ℝ)) := by
        rw [uWeight]; ring
    _ ≤ (2 : ℝ) ^ j * (A.card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hcardR (by positivity)

private lemma sum_shellIntercepts_card_le (A : Finset ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ∑ lam ∈ slopeSet A, ((shellIntercepts A lam j).card : ℝ) ≤
      4096 * (A.card : ℝ) ^ 4 / (2 : ℝ) ^ (3 * j) +
        16 * (A.card : ℝ) ^ 2 / (2 : ℝ) ^ j := by
  classical
  let P : Finset E2 := diffPointSet A
  let Sj : Finset (ℚ × ℝ) := ((slopeSet A).sigma (shellIntercepts A · j)).image fun p ↦ (p.1, p.2)
  let Lj : Finset (AffineSubspace ℝ E2) := Sj.image fun p ↦ ratioLine p.1 p.2
  have hS_card : Sj.card = ∑ lam ∈ slopeSet A, (shellIntercepts A lam j).card := by
    dsimp only [Sj]
    rw [Finset.card_image_iff.mpr, Finset.card_sigma]
    rintro ⟨l₁, b₁⟩ _ ⟨l₂, b₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl
  have hL_card : Lj.card = ∑ lam ∈ slopeSet A, (shellIntercepts A lam j).card := by
    dsimp only [Lj]
    rw [Finset.card_image_of_injective _ ratioLine_injective, hS_card]
  have hL_dim : ∀ ℓ ∈ Lj, Module.finrank ℝ ℓ.direction = 1 := by
    intro ℓ hℓ
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hℓ
    exact finrank_direction_ratioLine p.1 p.2
  have hinc_ge : 2 ^ j * Lj.card ≤ AffineSubspace.pointLineIncidences P Lj := by
    rw [AffineSubspace.pointLineIncidences_eq_sum_lines,
      show 2 ^ j * Lj.card = ∑ _ℓ ∈ Lj, 2 ^ j by rw [Finset.sum_const, smul_eq_mul, mul_comm]]
    refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
    obtain ⟨⟨lam, b⟩, hp, rfl⟩ := Finset.mem_image.mp hℓ
    simp only [Sj, Finset.mem_image, Finset.mem_sigma] at hp
    rcases hp with ⟨⟨lam', b'⟩, ⟨_, hb'⟩, hpair⟩
    have hlam : lam' = lam := congrArg Prod.fst hpair
    have hb : b' = b := congrArg Prod.snd hpair
    subst hlam; subst hb
    exact (Finset.mem_filter.mp hb').2.1
  have hST := AffineSubspace.pointLineIncidences_le_szemerediTrotter P Lj hL_dim
  have hP_card : (P.card : ℝ) = (A.card : ℝ) ^ 2 := by
    exact_mod_cast card_diffPointSet A
  have hinc_real : (2 : ℝ) ^ j * (Lj.card : ℝ) ≤
      4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (Lj.card : ℝ) ^ (2 / 3 : ℝ) +
        4 * (P.card : ℝ) + (Lj.card : ℝ) := by
    have h1 : ((2 ^ j * Lj.card : ℕ) : ℝ) ≤ (AffineSubspace.pointLineIncidences P Lj : ℝ) := by
      exact_mod_cast hinc_ge
    push_cast at h1
    exact h1.trans hST
  have h2j_ge : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
    have : 2 ≤ 2 ^ j := Nat.le_self_pow (by omega) 2
    exact_mod_cast this
  have hhalf : (2 : ℝ) ^ j * (Lj.card : ℝ) ≤
      8 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (Lj.card : ℝ) ^ (2 / 3 : ℝ) +
        8 * (P.card : ℝ) := by
    have hsub : ((2 : ℝ) ^ j - 1) * (Lj.card : ℝ) ≤
        4 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (Lj.card : ℝ) ^ (2 / 3 : ℝ) + 4 * (P.card : ℝ) := by
      linarith
    have hge_half : (1 / 2 : ℝ) * (2 : ℝ) ^ j ≤ (2 : ℝ) ^ j - 1 := by linarith
    have hL_nn : (0 : ℝ) ≤ (Lj.card : ℝ) := Nat.cast_nonneg _
    have hmul : (1 / 2 : ℝ) * ((2 : ℝ) ^ j * (Lj.card : ℝ)) ≤
        ((2 : ℝ) ^ j - 1) * (Lj.card : ℝ) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hge_half hL_nn
    linarith
  have hL_bound : (Lj.card : ℝ) ≤
      4096 * (A.card : ℝ) ^ 4 / (2 : ℝ) ^ (3 * j) + 16 * (A.card : ℝ) ^ 2 / (2 : ℝ) ^ j := by
    rcases Nat.eq_zero_or_pos Lj.card with h0 | hpos
    · rw [h0, Nat.cast_zero]
      positivity
    · have hL_pos : (0 : ℝ) < (Lj.card : ℝ) := Nat.cast_pos.mpr hpos
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      rcases le_total (8 * (P.card : ℝ))
          (8 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (Lj.card : ℝ) ^ (2 / 3 : ℝ)) with hdom | hdom
      · have hcase : (2 : ℝ) ^ j * (Lj.card : ℝ) ≤
            16 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (Lj.card : ℝ) ^ (2 / 3 : ℝ) := by linarith
        have hcube : ((2 : ℝ) ^ j * (Lj.card : ℝ)) ^ 3 ≤
            (16 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (Lj.card : ℝ) ^ (2 / 3 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hcase 3
        have hP3 : ((P.card : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (P.card : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        have hL3 : ((Lj.card : ℝ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = (Lj.card : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        have hcube' : (2 : ℝ) ^ (3 * j) * (Lj.card : ℝ) ^ 3 ≤
            4096 * (A.card : ℝ) ^ 4 * (Lj.card : ℝ) ^ 2 := by
          have hl : ((2 : ℝ) ^ j * (Lj.card : ℝ)) ^ 3 = (2 : ℝ) ^ (3 * j) * (Lj.card : ℝ) ^ 3 := by
            rw [mul_pow, ← pow_mul]; ring_nf
          have hr : (16 * (P.card : ℝ) ^ (2 / 3 : ℝ) * (Lj.card : ℝ) ^ (2 / 3 : ℝ)) ^ 3 =
              4096 * (A.card : ℝ) ^ 4 * (Lj.card : ℝ) ^ 2 := by
            rw [mul_pow, mul_pow, hP3, hL3, hP_card]; ring
          linarith
        have hL2_pos : (0 : ℝ) < (Lj.card : ℝ) ^ 2 := sq_pos_of_pos hL_pos
        have hdiv : (2 : ℝ) ^ (3 * j) * (Lj.card : ℝ) ≤ 4096 * (A.card : ℝ) ^ 4 := by
          nlinarith [hL2_pos]
        have hle1 : (Lj.card : ℝ) ≤ 4096 * (A.card : ℝ) ^ 4 / (2 : ℝ) ^ (3 * j) :=
          (le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (3 * j))).mpr (by linarith)
        linarith [show (0 : ℝ) ≤ 16 * (A.card : ℝ) ^ 2 / (2 : ℝ) ^ j by positivity]
      · have hcase : (2 : ℝ) ^ j * (Lj.card : ℝ) ≤ 16 * (A.card : ℝ) ^ 2 := by
          rw [← hP_card]; linarith
        have hle2 : (Lj.card : ℝ) ≤ 16 * (A.card : ℝ) ^ 2 / (2 : ℝ) ^ j :=
          (le_div_iff₀ h2j_pos).mpr (by linarith)
        linarith [show (0 : ℝ) ≤ 4096 * (A.card : ℝ) ^ 4 / (2 : ℝ) ^ (3 * j) by positivity]
  have hcast : (Lj.card : ℝ) = ∑ lam ∈ slopeSet A, ((shellIntercepts A lam j).card : ℝ) := by
    rw [hL_card, Nat.cast_sum]
  rwa [hcast] at hL_bound

private lemma sum_uWeight_le (A : Finset ℕ) {j : ℕ} (hj : 1 ≤ j) :
    ∑ lam ∈ slopeSet A, uWeight A lam j ≤
      4096 * (A.card : ℝ) ^ 4 / (2 : ℝ) ^ j + 16 * (2 : ℝ) ^ j * (A.card : ℝ) ^ 2 := by
  have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  calc ∑ lam ∈ slopeSet A, uWeight A lam j
      = (2 : ℝ) ^ (2 * j) * ∑ lam ∈ slopeSet A, ((shellIntercepts A lam j).card : ℝ) := by
        simp_rw [uWeight, ← Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ (2 * j) *
          (4096 * (A.card : ℝ) ^ 4 / (2 : ℝ) ^ (3 * j) + 16 * (A.card : ℝ) ^ 2 / (2 : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left (sum_shellIntercepts_card_le A hj) (by positivity)
    _ = 4096 * (A.card : ℝ) ^ 4 / (2 : ℝ) ^ j + 16 * (2 : ℝ) ^ j * (A.card : ℝ) ^ 2 := by
        have h3 : (2 : ℝ) ^ (3 * j) = (2 : ℝ) ^ (2 * j) * (2 : ℝ) ^ j := by
          rw [← pow_add, show 2 * j + j = 3 * j by omega]
        have h2 : (2 : ℝ) ^ (2 * j) = (2 : ℝ) ^ j * (2 : ℝ) ^ j := by
          rw [← pow_add, two_mul]
        rw [mul_add, h3]
        have h2j_ne : (2 : ℝ) ^ j ≠ 0 := h2j_pos.ne'
        have h22j_ne : (2 : ℝ) ^ (2 * j) ≠ 0 := by positivity
        field_simp [h2j_ne, h22j_ne]
        rw [h2]
        ring

private lemma sum_Icc_two_pow_div_le (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc j J, (2 : ℝ) ^ j / (2 : ℝ) ^ k ≤ 2 * (J : ℝ) := by
  have hinner : ∀ j ∈ Finset.Icc 1 J,
      ∑ k ∈ Finset.Icc j J, (2 : ℝ) ^ j / (2 : ℝ) ^ k ≤ 2 := fun j _ ↦ by
    have hinj : Set.InjOn (fun k : ℕ ↦ k - j) (Finset.Icc j J : Set ℕ) := by
      intro a ha b hb hab
      have ha1 : j ≤ a := (Finset.mem_Icc.mp ha).1
      have hb1 : j ≤ b := (Finset.mem_Icc.mp hb).1
      have hab' : a - j = b - j := hab
      omega
    have hdiv_eq : ∀ k ∈ Finset.Icc j J,
        (2 : ℝ) ^ j / (2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k - j) := fun k hk ↦ by
      have hk1 : j ≤ k := (Finset.mem_Icc.mp hk).1
      have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ j * (2 : ℝ) ^ (k - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hk1]
      rw [hpow, one_div, inv_pow]
      field_simp [show (2 : ℝ) ^ j ≠ 0 by positivity, show (2 : ℝ) ^ (k - j) ≠ 0 by positivity]
    have hsum_img : ∑ k ∈ Finset.Icc j J, (1 / 2 : ℝ) ^ (k - j) =
        ∑ d ∈ (Finset.Icc j J).image (fun k : ℕ ↦ k - j), (1 / 2 : ℝ) ^ d := by
      symm
      exact Finset.sum_image fun a ha b hb hab ↦ hinj ha hb hab
    have hsub : (Finset.Icc j J).image (fun k : ℕ ↦ k - j) ⊆ Finset.range (J + 1) := by
      intro d hd
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
      have hk2 : k ≤ J := (Finset.mem_Icc.mp hk).2
      exact Finset.mem_range.mpr (by omega)
    calc ∑ k ∈ Finset.Icc j J, (2 : ℝ) ^ j / (2 : ℝ) ^ k
        = ∑ k ∈ Finset.Icc j J, (1 / 2 : ℝ) ^ (k - j) := Finset.sum_congr rfl hdiv_eq
      _ = ∑ d ∈ (Finset.Icc j J).image (fun k : ℕ ↦ k - j), (1 / 2 : ℝ) ^ d := hsum_img
      _ ≤ ∑ d ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ d :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = 2 * (1 - (1 / 2 : ℝ) ^ (J + 1)) := by
          rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          ring
      _ ≤ 2 := by
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (J + 1) := by positivity
          linarith
  calc ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc j J, (2 : ℝ) ^ j / (2 : ℝ) ^ k
      ≤ ∑ _j ∈ Finset.Icc 1 J, (2 : ℝ) := Finset.sum_le_sum hinner
    _ = 2 * (J : ℝ) := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        simp only [Nat.add_sub_cancel]
        ring

private lemma sum_Icc_two_pow_mul_le (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc j J, (2 : ℝ) ^ j * (2 : ℝ) ^ k ≤
      4 * ((2 : ℝ) ^ J) ^ 2 := by
  have hsingle : ∑ j ∈ Finset.Icc 1 J, (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ J := by
    calc ∑ j ∈ Finset.Icc 1 J, (2 : ℝ) ^ j
        ≤ ∑ j ∈ Finset.range (J + 1), (2 : ℝ) ^ j := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ by positivity)
          intro j hj
          rw [Finset.mem_Icc] at hj
          exact Finset.mem_range.mpr (by omega)
      _ = (2 : ℝ) ^ (J + 1) - 1 := by
          rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
          ring
      _ ≤ 2 * (2 : ℝ) ^ J := by
          rw [pow_succ']
          linarith
  calc ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc j J, (2 : ℝ) ^ j * (2 : ℝ) ^ k
      ≤ ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc 1 J, (2 : ℝ) ^ j * (2 : ℝ) ^ k := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left hj1)
          fun _ _ _ ↦ by positivity
    _ = (∑ j ∈ Finset.Icc 1 J, (2 : ℝ) ^ j) * (∑ k ∈ Finset.Icc 1 J, (2 : ℝ) ^ k) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ (2 * (2 : ℝ) ^ J) * (2 * (2 : ℝ) ^ J) :=
        mul_le_mul hsingle hsingle (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ = 4 * ((2 : ℝ) ^ J) ^ 2 := by ring

private lemma sum_sq_le_two_sum_le {ι : Type*} (s : Finset ι) (r : ι → ℝ) [LinearOrder ι]
    (hr : ∀ i ∈ s, 0 ≤ r i) :
    (∑ i ∈ s, r i) ^ 2 ≤ 2 * ∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ i ≤ j), r i * r j := by
  have hsq : (∑ i ∈ s, r i) ^ 2 =
      (∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ i ≤ j), r i * r j) +
        (∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ j < i), r i * r j) := by
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsplit := Finset.sum_filter_add_sum_filter_not s (fun j ↦ i ≤ j) (fun j ↦ r i * r j)
    simpa only [not_le] using hsplit.symm
  have hflip : ∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ j < i), r i * r j ≤
      ∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ i ≤ j), r i * r j := by
    have hrew1 : ∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ j < i), r i * r j =
        ∑ i ∈ s, ∑ j ∈ s, if j < i then r i * r j else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_filter]
    have hrew2 : ∑ i ∈ s, ∑ j ∈ s.filter (fun j ↦ i ≤ j), r i * r j =
        ∑ j ∈ s, ∑ i ∈ s, if j ≤ i then r j * r i else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_filter]
    rw [hrew1, Finset.sum_comm, hrew2]
    refine Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun i hi ↦ ?_
    split_ifs with h1 h2
    · rw [mul_comm]
    · exact False.elim (h2 h1.le)
    · exact mul_nonneg (hr j hj) (hr i hi)
    · exact le_rfl
  linarith

/-- Explicit constant form of Bloom–Walker's multiplicative energy bound for the positive-difference
representation function `repFun A`: for every finite set `A : Finset ℕ`,
`multEnergySum (fun n ↦ if 0 < n then (repFun A (n : ℤ) : ℝ) else 0) ≤
  (2 ^ 20 : ℝ) * (A.card : ℝ) ^ 6 * Real.log (A.card : ℝ)`. -/
theorem bloomWalker_multEnergy_repFun_le_const (A : Finset ℕ) :
    multEnergySum (fun n ↦ if 0 < n then (repFun A (n : ℤ) : ℝ) else 0) ≤
      (2 ^ 20 : ℝ) * (A.card : ℝ) ^ 6 * Real.log (A.card : ℝ) := by
  have hfun : (fun n : ℕ ↦ if 0 < n then (repFun A (n : ℤ) : ℝ) else 0) = posRep A := rfl
  rw [hfun]
  by_cases hA : A.card ≤ 1
  · have hzero : ∀ n, posRep A n = 0 := fun n ↦ by
      by_cases hn : 0 < n
      · simp only [posRep, hn, ↓reduceIte, Nat.cast_eq_zero]
        rw [repFun_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp
        simp only [Finset.mem_product] at hp
        have heq : p.1 = p.2 := Finset.card_le_one.mp hA p.1 hp.1 p.2 hp.2
        omega
      · simp [posRep, hn]
    have hm0 : multEnergySum (posRep A) = 0 := by
      rw [multEnergySum_eq_sum (S := ∅) (fun n hn ↦ False.elim (hn (hzero n)))]
      simp
    rw [hm0]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hA with h0 | h1
    · simp [h0]
    · simp [h1]
  · push Not at hA
    set N : ℕ := A.card
    set J : ℕ := Nat.log 2 N
    have hN2 : 2 ≤ N := hA
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hpowJ : (2 : ℝ) ^ J ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : N ≠ 0)
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogN : (1 / 2 : ℝ) < Real.log (N : ℝ) := by
      have hle : Real.log 2 ≤ Real.log (N : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hN2)
      linarith
    have hJ_le : (J : ℝ) ≤ 2 * Real.log (N : ℝ) := by
      have hlog_pow : (J : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) hpowJ
      linarith [show (1 / 2 : ℝ) * (J : ℝ) ≤ (J : ℝ) * Real.log 2 by
        nlinarith [Nat.cast_nonneg (α := ℝ) J, hlog2]]
    have h1_le_2log : 1 ≤ 2 * Real.log (N : ℝ) := by linarith
    have hlam_sq : ∀ lam ∈ slopeSet A,
        slopeMass A lam ^ 2 ≤
          32 * ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc j J,
            uWeight A lam j * uWeight A lam k := fun lam _ ↦ by
      have hs := slopeMass_le_four_mul_sum_u A lam
      have hsq : slopeMass A lam ^ 2 ≤ 16 * (∑ j ∈ Finset.Icc 1 J, uWeight A lam j) ^ 2 := by
        have := sq_le_sq' (by linarith [slopeMass_nonneg A lam]) hs
        nlinarith
      have hsymm := sum_sq_le_two_sum_le (Finset.Icc 1 J) (uWeight A lam)
        fun j _ ↦ uWeight_nonneg A lam j
      have hfilt : ∀ j ∈ Finset.Icc 1 J,
          (Finset.Icc 1 J).filter (fun k ↦ j ≤ k) = Finset.Icc j J := fun j hj ↦ by
        ext k
        simp only [Finset.mem_filter, Finset.mem_Icc]
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        omega
      have hsum_eq :
          ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ (Finset.Icc 1 J).filter (fun k ↦ j ≤ k),
            uWeight A lam j * uWeight A lam k =
          ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc j J, uWeight A lam j * uWeight A lam k := by
        refine Finset.sum_congr rfl fun j hj ↦ by rw [hfilt j hj]
      linarith
    have hdouble :
        ∑ lam ∈ slopeSet A, slopeMass A lam ^ 2 ≤
          32 * ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc j J,
            ∑ lam ∈ slopeSet A, uWeight A lam j * uWeight A lam k := by
      calc ∑ lam ∈ slopeSet A, slopeMass A lam ^ 2
          ≤ ∑ lam ∈ slopeSet A,
              32 * ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc j J,
                uWeight A lam j * uWeight A lam k := Finset.sum_le_sum hlam_sq
        _ = 32 * ∑ lam ∈ slopeSet A,
              ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc j J, uWeight A lam j * uWeight A lam k := by
            rw [Finset.mul_sum]
        _ = 32 * ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc j J,
              ∑ lam ∈ slopeSet A, uWeight A lam j * uWeight A lam k := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
    have hterm : ∀ j ∈ Finset.Icc 1 J, ∀ k ∈ Finset.Icc j J,
        ∑ lam ∈ slopeSet A, uWeight A lam j * uWeight A lam k ≤
          4096 * (N : ℝ) ^ 6 * ((2 : ℝ) ^ j / (2 : ℝ) ^ k) +
            16 * (N : ℝ) ^ 4 * ((2 : ℝ) ^ j * (2 : ℝ) ^ k) := fun j hj k hk ↦ by
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hk1 : 1 ≤ k := hj1.trans (Finset.mem_Icc.mp hk).1
      have hlam_bound : ∑ lam ∈ slopeSet A, uWeight A lam j * uWeight A lam k ≤
          ((2 : ℝ) ^ j * (N : ℝ) ^ 2) * ∑ lam ∈ slopeSet A, uWeight A lam k := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun lam _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (uWeight_le_two_pow_mul_card_sq A lam j)
          (uWeight_nonneg A lam k)
      have hsum_k := sum_uWeight_le A hk1
      calc ∑ lam ∈ slopeSet A, uWeight A lam j * uWeight A lam k
          ≤ ((2 : ℝ) ^ j * (N : ℝ) ^ 2) * ∑ lam ∈ slopeSet A, uWeight A lam k := hlam_bound
        _ ≤ ((2 : ℝ) ^ j * (N : ℝ) ^ 2) *
              (4096 * (N : ℝ) ^ 4 / (2 : ℝ) ^ k + 16 * (2 : ℝ) ^ k * (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_k (by positivity)
        _ = 4096 * (N : ℝ) ^ 6 * ((2 : ℝ) ^ j / (2 : ℝ) ^ k) +
              16 * (N : ℝ) ^ 4 * ((2 : ℝ) ^ j * (2 : ℝ) ^ k) := by ring
    have hsplit_jk :
        ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc j J,
          ∑ lam ∈ slopeSet A, uWeight A lam j * uWeight A lam k ≤
        4096 * (N : ℝ) ^ 6 *
            (∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc j J, (2 : ℝ) ^ j / (2 : ℝ) ^ k) +
          16 * (N : ℝ) ^ 4 *
            (∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc j J, (2 : ℝ) ^ j * (2 : ℝ) ^ k) := by
      calc ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc j J,
              ∑ lam ∈ slopeSet A, uWeight A lam j * uWeight A lam k
          ≤ ∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc j J,
              (4096 * (N : ℝ) ^ 6 * ((2 : ℝ) ^ j / (2 : ℝ) ^ k) +
                16 * (N : ℝ) ^ 4 * ((2 : ℝ) ^ j * (2 : ℝ) ^ k)) :=
            Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun k hk ↦ hterm j hj k hk
        _ = _ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hb1 : 4096 * (N : ℝ) ^ 6 *
        (∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc j J, (2 : ℝ) ^ j / (2 : ℝ) ^ k) ≤
        16384 * (N : ℝ) ^ 6 * Real.log (N : ℝ) := by
      have hg := sum_Icc_two_pow_div_le J
      calc 4096 * (N : ℝ) ^ 6 *
            (∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc j J, (2 : ℝ) ^ j / (2 : ℝ) ^ k)
          ≤ 4096 * (N : ℝ) ^ 6 * (2 * (J : ℝ)) :=
            mul_le_mul_of_nonneg_left hg (by positivity)
        _ ≤ 4096 * (N : ℝ) ^ 6 * (2 * (2 * Real.log (N : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 16384 * (N : ℝ) ^ 6 * Real.log (N : ℝ) := by ring
    have hb2 : 16 * (N : ℝ) ^ 4 *
        (∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc j J, (2 : ℝ) ^ j * (2 : ℝ) ^ k) ≤
        128 * (N : ℝ) ^ 6 * Real.log (N : ℝ) := by
      have hg := sum_Icc_two_pow_mul_le J
      have hpow2 : ((2 : ℝ) ^ J) ^ 2 ≤ (N : ℝ) ^ 2 :=
        sq_le_sq' (by linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ J by positivity]) hpowJ
      calc 16 * (N : ℝ) ^ 4 *
            (∑ j ∈ Finset.Icc 1 J, ∑ k ∈ Finset.Icc j J, (2 : ℝ) ^ j * (2 : ℝ) ^ k)
          ≤ 16 * (N : ℝ) ^ 4 * (4 * ((2 : ℝ) ^ J) ^ 2) :=
            mul_le_mul_of_nonneg_left hg (by positivity)
        _ ≤ 16 * (N : ℝ) ^ 4 * (4 * (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow2 (by positivity))
              (by positivity)
        _ = 64 * (N : ℝ) ^ 6 := by ring
        _ ≤ 64 * (N : ℝ) ^ 6 * (2 * Real.log (N : ℝ)) := by
            nlinarith [show (0 : ℝ) ≤ 64 * (N : ℝ) ^ 6 by positivity, h1_le_2log]
        _ = 128 * (N : ℝ) ^ 6 * Real.log (N : ℝ) := by ring
    rw [multEnergySum_posRep_eq]
    have hlog_nn : 0 ≤ (N : ℝ) ^ 6 * Real.log (N : ℝ) := by positivity
    calc ∑ lam ∈ slopeSet A, slopeMass A lam ^ 2
        ≤ 32 * (16384 * (N : ℝ) ^ 6 * Real.log (N : ℝ) +
            128 * (N : ℝ) ^ 6 * Real.log (N : ℝ)) := by linarith
      _ = 528384 * ((N : ℝ) ^ 6 * Real.log (N : ℝ)) := by ring
      _ ≤ (2 ^ 20 : ℝ) * ((N : ℝ) ^ 6 * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right (by norm_num) hlog_nn
      _ = (2 ^ 20 : ℝ) * (N : ℝ) ^ 6 * Real.log (N : ℝ) := by ring

/-- **Bloom–Walker multiplicative energy bound for the representation function** (`r_A`):
there exists an absolute positive constant `C₁ > 0` such that for every finite set `A : Finset ℕ`,
$$\sum_{ab = cd,\, a,b,c,d \ge 1} r_A(a) r_A(b) r_A(c) r_A(d) \le C_1 |A|^6 \log |A|.$$ -/
theorem bloomWalker_multEnergy_repFun_le :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ A : Finset ℕ,
      multEnergySum (fun n ↦ if 0 < n then (repFun A (n : ℤ) : ℝ) else 0) ≤
        C₁ * (A.card : ℝ) ^ 6 * Real.log (A.card : ℝ) :=
  ⟨2 ^ 20, by positivity, bloomWalker_multEnergy_repFun_le_const⟩

end BloomWalker

/-! ### 2. Counterexample Helper Bounds on `[1, m]` -/

section CounterexampleBounds

private lemma card_filter_dvd_Icc (M d : ℕ) (hd : 1 ≤ d) :
    ((Finset.Icc 1 M).filter fun x ↦ d ∣ x).card = M / d := by
  have hbij : ((Finset.Icc 1 M).filter fun x ↦ d ∣ x).card = (Finset.Icc 1 (M / d)).card := by
    refine Finset.card_bij (fun x _ ↦ x / d) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_Icc] at hx
      rcases hx with ⟨⟨hx1, hxM⟩, k, rfl⟩
      have hk1 : 1 ≤ k := by nlinarith
      have hdiv : d * k / d = k := Nat.mul_div_right k hd
      rw [hdiv, Finset.mem_Icc]
      refine ⟨hk1, (Nat.le_div_iff_mul_le hd).mpr ?_⟩
      linarith [mul_comm d k]
    · intro x hx y hy heq
      simp only [Finset.mem_filter] at hx hy
      rw [← Nat.mul_div_cancel' hx.2, ← Nat.mul_div_cancel' hy.2, heq]
    · intro k hk
      rw [Finset.mem_Icc] at hk
      refine ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, dvd_mul_right d k⟩,
        Nat.mul_div_right k hd⟩
      · exact Nat.mul_pos hd hk.1
      · calc d * k ≤ d * (M / d) := Nat.mul_le_mul_left d hk.2
          _ ≤ M := Nat.mul_div_le M d
  rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]

/-- Lower bound for the number of coprime pairs in `{1, ..., M} × {1, ..., M}` for `M ≥ 1`:
`#{(u, v) ∈ [1, M]^2 : gcd(u, v) = 1} ≥ (1/3) M^2`. -/
theorem card_coprime_pairs_ge {M : ℕ} (hM : 1 ≤ M) :
    (1 / 3 : ℝ) * (M : ℝ) ^ 2 ≤
      (((Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter fun p ↦ Nat.Coprime p.1 p.2).card : ℝ) := by
  set S : Finset (ℕ × ℕ) := Finset.Icc 1 M ×ˢ Finset.Icc 1 M
  set cop : Finset (ℕ × ℕ) := S.filter fun p ↦ Nat.Coprime p.1 p.2
  set ncop : Finset (ℕ × ℕ) := S.filter fun p ↦ ¬ Nat.Coprime p.1 p.2
  let multPairs : ℕ → Finset (ℕ × ℕ) := fun d ↦ S.filter fun p ↦ d ∣ p.1 ∧ d ∣ p.2
  have hmult_card : ∀ d : ℕ, 1 ≤ d → (multPairs d).card = (M / d) ^ 2 := fun d hd ↦ by
    have heq : multPairs d =
        ((Finset.Icc 1 M).filter fun x ↦ d ∣ x) ×ˢ
          ((Finset.Icc 1 M).filter fun y ↦ d ∣ y) := by
      ext ⟨u, v⟩
      simp only [multPairs, S, Finset.mem_filter, Finset.mem_product]
      tauto
    rw [heq, Finset.card_product, card_filter_dvd_Icc M d hd, sq]
  have hmult_real : ∀ d : ℕ, 1 ≤ d →
      ((multPairs d).card : ℝ) ≤ (M : ℝ) ^ 2 / (d : ℝ) ^ 2 := fun d hd ↦ by
    rw [hmult_card d hd, Nat.cast_pow]
    have hdiv : ((M / d : ℕ) : ℝ) ≤ (M : ℝ) / (d : ℝ) := Nat.cast_div_le
    calc ((M / d : ℕ) : ℝ) ^ 2 ≤ ((M : ℝ) / (d : ℝ)) ^ 2 :=
          sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (M / d)]) hdiv
      _ = (M : ℝ) ^ 2 / (d : ℝ) ^ 2 := by ring
  have hncop_sub : ncop ⊆ multPairs 2 ∪ multPairs 3 ∪ (Finset.Icc 5 M).biUnion multPairs := by
    intro ⟨u, v⟩ huv
    simp only [ncop, Finset.mem_filter, S, Finset.mem_product, Finset.mem_Icc] at huv
    rcases huv with ⟨⟨⟨hu1, huM⟩, ⟨hv1, hvM⟩⟩, hnc⟩
    have hg_ne1 : Nat.gcd u v ≠ 1 := hnc
    have hg_pos : 0 < Nat.gcd u v := Nat.gcd_pos_of_pos_left v (by omega)
    set q : ℕ := (Nat.gcd u v).minFac
    have hq_prime : q.Prime := Nat.minFac_prime hg_ne1
    have hq_dvd : q ∣ u ∧ q ∣ v :=
      ⟨dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left u v),
       dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right u v)⟩
    have hq_le : q ≤ M := (Nat.le_of_dvd (by omega) hq_dvd.1).trans huM
    have hq2 : 2 ≤ q := hq_prime.two_le
    have hq4 : q ≠ 4 := fun h ↦ by rw [h] at hq_prime; exact absurd hq_prime (by decide)
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Icc, multPairs, Finset.mem_filter,
      S, Finset.mem_product]
    rcases show q = 2 ∨ q = 3 ∨ (5 ≤ q ∧ q ≤ M) by omega with hq2' | hq3' | ⟨hq5, hqM⟩
    · left; left; exact ⟨⟨⟨hu1, huM⟩, ⟨hv1, hvM⟩⟩, ⟨hq2' ▸ hq_dvd.1, hq2' ▸ hq_dvd.2⟩⟩
    · left; right; exact ⟨⟨⟨hu1, huM⟩, ⟨hv1, hvM⟩⟩, ⟨hq3' ▸ hq_dvd.1, hq3' ▸ hq_dvd.2⟩⟩
    · right; exact ⟨q, ⟨hq5, hqM⟩, ⟨⟨hu1, huM⟩, ⟨hv1, hvM⟩⟩, hq_dvd⟩
  have hncop_nat : ncop.card ≤
      (multPairs 2).card + (multPairs 3).card + ∑ k ∈ Finset.Icc 5 M, (multPairs k).card := by
    calc ncop.card
        ≤ (multPairs 2 ∪ multPairs 3 ∪ (Finset.Icc 5 M).biUnion multPairs).card :=
          Finset.card_le_card hncop_sub
      _ ≤ (multPairs 2 ∪ multPairs 3).card + ((Finset.Icc 5 M).biUnion multPairs).card :=
          Finset.card_union_le _ _
      _ ≤ (multPairs 2).card + (multPairs 3).card + ∑ k ∈ Finset.Icc 5 M, (multPairs k).card :=
          add_le_add (Finset.card_union_le _ _) Finset.card_biUnion_le
  have htail : ∑ k ∈ Finset.Icc 5 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / 4 := by
    by_cases hM5 : M < 5
    · have hemp : Finset.Icc 5 M = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]
      norm_num
    · push Not at hM5
      have hstep : ∀ k ∈ Finset.Icc 5 M,
          (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) := fun k hk ↦ by
        have hk5 : 5 ≤ k := (Finset.mem_Icc.mp hk).1
        have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
        have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
        have hden : (k : ℝ) * ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
          have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
          nlinarith [sq (k : ℝ)]
        exact one_div_le_one_div_of_le (by positivity) hden
      calc ∑ k ∈ Finset.Icc 5 M, (1 : ℝ) / (k : ℝ) ^ 2
          ≤ ∑ k ∈ Finset.Icc 5 M, 1 / ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hstep
        _ = 1 / ((5 - 1 : ℕ) : ℝ) - 1 / (M : ℝ) :=
            Real.sum_Icc_one_div_mul_sub_one (by omega) hM5
        _ ≤ 1 / 4 := by
            have hM_pos : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
            linarith [show (1 : ℝ) / ((5 - 1 : ℕ) : ℝ) = 1 / 4 by norm_num]
  have hncop_real : (ncop.card : ℝ) ≤ (11 / 18 : ℝ) * (M : ℝ) ^ 2 := by
    have h1 : (ncop.card : ℝ) ≤
        ((multPairs 2).card : ℝ) + ((multPairs 3).card : ℝ) +
          ∑ k ∈ Finset.Icc 5 M, ((multPairs k).card : ℝ) := by
      exact_mod_cast hncop_nat
    have h2 : ((multPairs 2).card : ℝ) ≤ (M : ℝ) ^ 2 / (2 : ℝ) ^ 2 := hmult_real 2 (by omega)
    have h3 : ((multPairs 3).card : ℝ) ≤ (M : ℝ) ^ 2 / (3 : ℝ) ^ 2 := hmult_real 3 (by omega)
    have hk_sum : ∑ k ∈ Finset.Icc 5 M, ((multPairs k).card : ℝ) ≤
        (M : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 5 M, (1 : ℝ) / (k : ℝ) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : 1 ≤ k := by linarith [(Finset.mem_Icc.mp hk).1]
      have hmk := hmult_real k hk1
      linarith [show (M : ℝ) ^ 2 * ((1 : ℝ) / (k : ℝ) ^ 2) = (M : ℝ) ^ 2 / (k : ℝ) ^ 2 by ring]
    have htail_mul : (M : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 5 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤
        (M : ℝ) ^ 2 * (1 / 4) := mul_le_mul_of_nonneg_left htail (sq_nonneg _)
    linarith
  have hS_card : S.card = M ^ 2 := by
    rw [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, sq]
  have hsplit : cop.card + ncop.card = S.card :=
    Finset.card_filter_add_card_filter_not (fun p : ℕ × ℕ ↦ Nat.Coprime p.1 p.2)
  have hsplitR : (cop.card : ℝ) + (ncop.card : ℝ) = (M : ℝ) ^ 2 := by
    have : (cop.card + ncop.card : ℕ) = M ^ 2 := hsplit.trans hS_card
    exact_mod_cast this
  have hM_nn : (0 : ℝ) ≤ (M : ℝ) ^ 2 := sq_nonneg _
  change (1 / 3 : ℝ) * (M : ℝ) ^ 2 ≤ (cop.card : ℝ)
  linarith

/-- Lower bound for the unweighted GCD sum at `σ = 1/2` on `[1, m]` for `m ≥ 4`:
`\sum_{a=1}^m \sum_{b=1}^m \gcd(a, b) / \sqrt{ab} ≥ (1/12) m \log(m/4)`. -/
theorem sum_gcd_div_sqrt_Icc_ge {m : ℕ} (hm : 4 ≤ m) :
    (1 / 12 : ℝ) * (m : ℝ) * Real.log ((m : ℝ) / 4) ≤
      ∑ a ∈ Finset.Icc 1 m, ∑ b ∈ Finset.Icc 1 m,
        (Nat.gcd a b : ℝ) / Real.sqrt ((a * b : ℕ) : ℝ) := by
  set D : ℕ := m / 4
  have hD1 : 1 ≤ D := Nat.div_pos hm (by decide)
  set T : Finset (Σ _d : ℕ, ℕ × ℕ) :=
    (Finset.Icc 1 D).sigma fun d ↦
      (Finset.Icc 1 (m / d) ×ˢ Finset.Icc 1 (m / d)).filter fun p ↦ Nat.Coprime p.1 p.2
  let Φ : (Σ _d : ℕ, ℕ × ℕ) → ℕ × ℕ := fun x ↦ (x.1 * x.2.1, x.1 * x.2.2)
  have hΦ_maps : ∀ x ∈ T, Φ x ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 m := by
    rintro ⟨d, u, v⟩ hx
    simp only [T, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    rcases hx with ⟨⟨hd1, _⟩, ⟨⟨hu1, hum⟩, ⟨hv1, hvm⟩⟩, _⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hu1, ?_⟩,
      Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hv1, ?_⟩⟩
    · exact (Nat.mul_le_mul_left d hum).trans (Nat.mul_div_le m d)
    · exact (Nat.mul_le_mul_left d hvm).trans (Nat.mul_div_le m d)
  have hΦ_inj : Set.InjOn Φ (T : Set (Σ _d : ℕ, ℕ × ℕ)) := by
    rintro ⟨d₁, u₁, v₁⟩ h₁ ⟨d₂, u₂, v₂⟩ h₂ heq
    simp only [T, Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc] at h₁ h₂
    have hcop₁ : Nat.Coprime u₁ v₁ := h₁.2.2
    have hcop₂ : Nat.Coprime u₂ v₂ := h₂.2.2
    have hu : d₁ * u₁ = d₂ * u₂ := congrArg Prod.fst heq
    have hv : d₁ * v₁ = d₂ * v₂ := congrArg Prod.snd heq
    have hgcd : d₁ = d₂ := by
      have h1 : Nat.gcd (d₁ * u₁) (d₁ * v₁) = d₁ := by
        rw [Nat.gcd_mul_left, hcop₁.gcd_eq_one, mul_one]
      have h2 : Nat.gcd (d₂ * u₂) (d₂ * v₂) = d₂ := by
        rw [Nat.gcd_mul_left, hcop₂.gcd_eq_one, mul_one]
      rw [← h1, ← h2, hu, hv]
    subst hgcd
    have hd1 : 0 < d₁ := h₁.1.1
    exact Sigma.ext rfl (heq_of_eq (Prod.ext (Nat.mul_left_cancel hd1 hu)
      (Nat.mul_left_cancel hd1 hv)))
  let summand : ℕ × ℕ → ℝ := fun p ↦ (Nat.gcd p.1 p.2 : ℝ) / Real.sqrt ((p.1 * p.2 : ℕ) : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hsub_sum :
      ∑ d ∈ Finset.Icc 1 D,
        ∑ p ∈ (Finset.Icc 1 (m / d) ×ˢ Finset.Icc 1 (m / d)).filter (fun p ↦ Nat.Coprime p.1 p.2),
          summand (d * p.1, d * p.2) ≤
      ∑ a ∈ Finset.Icc 1 m, ∑ b ∈ Finset.Icc 1 m, summand (a, b) := by
    have hsig :
        ∑ d ∈ Finset.Icc 1 D,
          ∑ p ∈ (Finset.Icc 1 (m / d) ×ˢ Finset.Icc 1 (m / d)).filter
              (fun p ↦ Nat.Coprime p.1 p.2), summand (d * p.1, d * p.2) =
          ∑ x ∈ T, summand (Φ x) := by
      simpa only [T, Φ] using
        (Finset.sum_sigma (Finset.Icc 1 D)
          (fun d ↦ (Finset.Icc 1 (m / d) ×ˢ Finset.Icc 1 (m / d)).filter
            fun p ↦ Nat.Coprime p.1 p.2)
          (fun x ↦ summand (x.1 * x.2.1, x.1 * x.2.2))).symm
    have hprod :
        ∑ a ∈ Finset.Icc 1 m, ∑ b ∈ Finset.Icc 1 m, summand (a, b) =
          ∑ y ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 m, summand y :=
      (Finset.sum_product' (Finset.Icc 1 m) (Finset.Icc 1 m) (fun a b ↦ summand (a, b))).symm
    rw [hsig, hprod]
    calc ∑ x ∈ T, summand (Φ x)
        = ∑ y ∈ T.image Φ, summand y := (Finset.sum_image hΦ_inj).symm
      _ ≤ ∑ y ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 m, summand y :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hΦ_maps)
            fun _ _ _ ↦ by dsimp [summand]; positivity
  have hterm_ge : ∀ d ∈ Finset.Icc 1 D,
      (1 / 12 : ℝ) * (m : ℝ) * (1 / (d : ℝ)) ≤
        ∑ p ∈ (Finset.Icc 1 (m / d) ×ˢ Finset.Icc 1 (m / d)).filter (fun p ↦ Nat.Coprime p.1 p.2),
          summand (d * p.1, d * p.2) := fun d hd ↦ by
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdD : d ≤ m / 4 := (Finset.mem_Icc.mp hd).2
    have hmd1 : 1 ≤ m / d := Nat.div_pos (by omega) (by omega)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hitem : ∀ p ∈ (Finset.Icc 1 (m / d) ×ˢ Finset.Icc 1 (m / d)).filter
        (fun p ↦ Nat.Coprime p.1 p.2), (d : ℝ) / (m : ℝ) ≤ summand (d * p.1, d * p.2) := by
      intro ⟨u, v⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      have hgcd : Nat.gcd (d * u) (d * v) = d := by
        rw [Nat.gcd_mul_left, hp.2.gcd_eq_one, mul_one]
      have hdu_pos : 0 < d * u := Nat.mul_pos hd1 hp.1.1.1
      have hdv_pos : 0 < d * v := Nat.mul_pos hd1 hp.1.2.1
      have hdu_le : d * u ≤ m := (Nat.mul_le_mul_left d hp.1.1.2).trans (Nat.mul_div_le m d)
      have hdv_le : d * v ≤ m := (Nat.mul_le_mul_left d hp.1.2.2).trans (Nat.mul_div_le m d)
      have hprod_pos : (0 : ℝ) < ((d * u * (d * v) : ℕ) : ℝ) := by
        exact_mod_cast Nat.mul_pos hdu_pos hdv_pos
      have hsqrt_le : Real.sqrt ((d * u * (d * v) : ℕ) : ℝ) ≤ (m : ℝ) := by
        have hle : ((d * u * (d * v) : ℕ) : ℝ) ≤ (m : ℝ) ^ 2 := by
          exact_mod_cast (show d * u * (d * v) ≤ m ^ 2 by
            rw [sq]; exact Nat.mul_le_mul hdu_le hdv_le)
        calc Real.sqrt ((d * u * (d * v) : ℕ) : ℝ) ≤ Real.sqrt ((m : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt hle
          _ = (m : ℝ) := Real.sqrt_sq hm_pos.le
      dsimp [summand]
      rw [hgcd]
      exact div_le_div_of_nonneg_left hd_pos.le (Real.sqrt_pos.mpr hprod_pos) hsqrt_le
    have hcop := card_coprime_pairs_ge hmd1
    have hmd_lower : (m : ℝ) / (2 * (d : ℝ)) ≤ ((m / d : ℕ) : ℝ) := by
      have hnat : m ≤ 2 * d * (m / d) := by
        have hlt := Nat.lt_mul_div_succ m (by omega : 0 < d)
        have h1 : m / d + 1 ≤ 2 * (m / d) := by omega
        calc m ≤ d * (m / d + 1) := hlt.le
          _ ≤ d * (2 * (m / d)) := Nat.mul_le_mul_left d h1
          _ = 2 * d * (m / d) := by ring
      have hR : (m : ℝ) ≤ 2 * (d : ℝ) * ((m / d : ℕ) : ℝ) := by exact_mod_cast hnat
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (d : ℝ))).mpr (by linarith)
    have hmd_sq : (m : ℝ) ^ 2 / (4 * (d : ℝ) ^ 2) ≤ ((m / d : ℕ) : ℝ) ^ 2 := by
      have hnn : 0 ≤ (m : ℝ) / (2 * (d : ℝ)) + ((m / d : ℕ) : ℝ) := by
        positivity
      calc (m : ℝ) ^ 2 / (4 * (d : ℝ) ^ 2) = ((m : ℝ) / (2 * (d : ℝ))) ^ 2 := by ring
        _ ≤ ((m / d : ℕ) : ℝ) ^ 2 := by nlinarith [hmd_lower, hnn]
    calc (1 / 12 : ℝ) * (m : ℝ) * (1 / (d : ℝ))
        = (1 / 3 : ℝ) * ((m : ℝ) ^ 2 / (4 * (d : ℝ) ^ 2)) * ((d : ℝ) / (m : ℝ)) := by
          field_simp [hd_pos.ne', hm_pos.ne']
          norm_num
      _ ≤ (1 / 3 : ℝ) * ((m / d : ℕ) : ℝ) ^ 2 * ((d : ℝ) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmd_sq (by norm_num)) (by positivity)
      _ ≤ (((Finset.Icc 1 (m / d) ×ˢ Finset.Icc 1 (m / d)).filter
              fun p ↦ Nat.Coprime p.1 p.2).card : ℝ) * ((d : ℝ) / (m : ℝ)) :=
          mul_le_mul_of_nonneg_right hcop (by positivity)
      _ = ∑ _p ∈ (Finset.Icc 1 (m / d) ×ˢ Finset.Icc 1 (m / d)).filter
              (fun p ↦ Nat.Coprime p.1 p.2), ((d : ℝ) / (m : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ (Finset.Icc 1 (m / d) ×ˢ Finset.Icc 1 (m / d)).filter
              (fun p ↦ Nat.Coprime p.1 p.2), summand (d * p.1, d * p.2) :=
          Finset.sum_le_sum hitem
  have hlog_lt : Real.log ((m : ℝ) / 4) < ∑ d ∈ Finset.Icc 1 D, (1 / (d : ℝ)) := by
    have hlt_nat : m < 4 * (D + 1) := Nat.lt_mul_div_succ m (by decide : 0 < 4)
    have hlt_real : (m : ℝ) / 4 < ((D + 1 : ℕ) : ℝ) := by
      have : (m : ℝ) < 4 * ((D + 1 : ℕ) : ℝ) := by exact_mod_cast hlt_nat
      linarith
    have hlog1 : Real.log ((m : ℝ) / 4) < Real.log ((D + 1 : ℕ) : ℝ) :=
      Real.log_lt_log (by positivity) hlt_real
    have hlog2 := Real.log_div_lt_sum_Icc_one_div (le_refl 1) hD1
    rw [Nat.cast_one, div_one] at hlog2
    exact hlog1.trans hlog2
  calc (1 / 12 : ℝ) * (m : ℝ) * Real.log ((m : ℝ) / 4)
      ≤ (1 / 12 : ℝ) * (m : ℝ) * ∑ d ∈ Finset.Icc 1 D, (1 / (d : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_lt.le (by positivity)
    _ = ∑ d ∈ Finset.Icc 1 D, (1 / 12 : ℝ) * (m : ℝ) * (1 / (d : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ ∑ d ∈ Finset.Icc 1 D,
          ∑ p ∈ (Finset.Icc 1 (m / d) ×ˢ Finset.Icc 1 (m / d)).filter
            (fun p ↦ Nat.Coprime p.1 p.2), summand (d * p.1, d * p.2) :=
        Finset.sum_le_sum hterm_ge
    _ ≤ ∑ a ∈ Finset.Icc 1 m, ∑ b ∈ Finset.Icc 1 m, summand (a, b) := hsub_sum

/-- Upper bound for the number of multiplicative quadruples `(a, b, c, d) ∈ [1, m]^4` with
`a * b = c * d`: `#{(a, b, c, d) ∈ [1, m]^4 : a b = c d} ≤ 2 m^2 (1 + \log m)`. -/
theorem card_mul_eq_mul_Icc_le {m : ℕ} (hm : 1 ≤ m) :
    ((((Finset.Icc 1 m ×ˢ Finset.Icc 1 m) ×ˢ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m)).filter
      fun q ↦ q.1.1 * q.1.2 = q.2.1 * q.2.2).card : ℝ) ≤
      2 * (m : ℝ) ^ 2 * (1 + Real.log (m : ℝ)) := by
  set Q : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m) ×ˢ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m)).filter
      fun q ↦ q.1.1 * q.1.2 = q.2.1 * q.2.2
  set T : Finset (Σ p : ℕ × ℕ, ℕ × ℕ) :=
    (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).sigma fun p ↦
      Finset.Icc 1 (m / max p.1 p.2) ×ˢ Finset.Icc 1 (m / max p.1 p.2)
  let Φ : (ℕ × ℕ) × (ℕ × ℕ) → Σ p : ℕ × ℕ, ℕ × ℕ := fun q ↦
    let g := Nat.gcd q.1.1 q.2.1
    ⟨(q.1.1 / g, q.2.1 / g), (g, q.1.2 / (q.2.1 / g))⟩
  have hQ_le_T : Q.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn Φ ?_ ?_
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hq
      simp only [Q, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
      rcases hq with ⟨⟨⟨⟨ha1, ham⟩, ⟨hb1, hbm⟩⟩, ⟨⟨hc1, hcm⟩, ⟨hd1, hdm⟩⟩⟩, heq⟩
      set g : ℕ := Nat.gcd a c
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left c (by omega)
      have hgu : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a c)
      have hgv : g * (c / g) = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right a c)
      have hu_pos : 1 ≤ a / g :=
        Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left a c)) hg_pos
      have hv_pos : 1 ≤ c / g :=
        Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right a c)) hg_pos
      have hcop : Nat.Coprime (a / g) (c / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hcd_eq : (a / g) * b = (c / g) * d := by
        have hmul : g * ((a / g) * b) = g * ((c / g) * d) := by
          calc g * ((a / g) * b) = (g * (a / g)) * b := by ring
            _ = a * b := by rw [hgu]
            _ = c * d := heq
            _ = (g * (c / g)) * d := by rw [hgv]
            _ = g * ((c / g) * d) := by ring
        exact Nat.mul_left_cancel hg_pos hmul
      have hvdvd : c / g ∣ b := hcop.symm.dvd_of_dvd_mul_left ⟨d, hcd_eq⟩
      set t : ℕ := b / (c / g)
      have hvt : (c / g) * t = b := Nat.mul_div_cancel' hvdvd
      have hut : (a / g) * t = d := by
        have hmul : (c / g) * ((a / g) * t) = (c / g) * d := by
          calc (c / g) * ((a / g) * t) = (a / g) * ((c / g) * t) := by ring
            _ = (a / g) * b := by rw [hvt]
            _ = (c / g) * d := hcd_eq
        exact Nat.mul_left_cancel hv_pos hmul
      have ht_pos : 1 ≤ t := by
        rcases Nat.eq_zero_or_pos t with ht0 | htpos
        · rw [ht0, mul_zero] at hvt; omega
        · exact htpos
      have hmax_pos : 0 < max (a / g) (c / g) := lt_of_lt_of_le hu_pos (le_max_left _ _)
      have hg_le : g ≤ m / max (a / g) (c / g) := by
        refine (Nat.le_div_iff_mul_le hmax_pos).mpr ?_
        rw [mul_max_of_nonneg _ _ (Nat.zero_le g)]
        exact max_le (hgu.le.trans ham) (hgv.le.trans hcm)
      have ht_le : t ≤ m / max (a / g) (c / g) := by
        refine (Nat.le_div_iff_mul_le hmax_pos).mpr ?_
        rw [mul_max_of_nonneg _ _ (Nat.zero_le t)]
        exact max_le (by rw [mul_comm]; exact hut.le.trans hdm)
          (by rw [mul_comm]; exact hvt.le.trans hbm)
      refine Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hu_pos, (Nat.div_le_self a g).trans ham⟩,
         Finset.mem_Icc.mpr ⟨hv_pos, (Nat.div_le_self c g).trans hcm⟩⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg_pos, hg_le⟩,
          Finset.mem_Icc.mpr ⟨ht_pos, ht_le⟩⟩⟩)
    · rintro ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩ h₁ ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩ h₂ heq
      simp only [Q, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h₁ h₂
      let inv : (Σ p : ℕ × ℕ, ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun x ↦
        ((x.2.1 * x.1.1, x.1.2 * x.2.2), (x.2.1 * x.1.2, x.1.1 * x.2.2))
      have hinv : ∀ q : (ℕ × ℕ) × (ℕ × ℕ),
          0 < q.1.1 → 0 < q.2.1 → q.1.1 * q.1.2 = q.2.1 * q.2.2 → inv (Φ q) = q := by
        rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ha hc heq_q
        set g := Nat.gcd a c
        have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left c ha
        have hgu : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left a c)
        have hgv : g * (c / g) = c := Nat.mul_div_cancel' (Nat.gcd_dvd_right a c)
        have hv_pos : 0 < c / g := Nat.div_pos (Nat.le_of_dvd hc (Nat.gcd_dvd_right a c)) hg_pos
        have hcop : Nat.Coprime (a / g) (c / g) := Nat.coprime_div_gcd_div_gcd hg_pos
        have hcd_eq : (a / g) * b = (c / g) * d := Nat.mul_left_cancel hg_pos (by
          calc g * ((a / g) * b) = (g * (a / g)) * b := by ring
            _ = a * b := by rw [hgu]
            _ = c * d := heq_q
            _ = (g * (c / g)) * d := by rw [hgv]
            _ = g * ((c / g) * d) := by ring)
        have hvt : (c / g) * (b / (c / g)) = b :=
          Nat.mul_div_cancel' (hcop.symm.dvd_of_dvd_mul_left ⟨d, hcd_eq⟩)
        have hut : (a / g) * (b / (c / g)) = d := Nat.mul_left_cancel hv_pos (by
          calc (c / g) * ((a / g) * (b / (c / g))) = (a / g) * ((c / g) * (b / (c / g))) := by ring
            _ = (a / g) * b := by rw [hvt]
            _ = (c / g) * d := hcd_eq)
        simp only [inv, Φ]
        change ((g * (a / g), (c / g) * (b / (c / g))), (g * (c / g), (a / g) * (b / (c / g)))) =
          ((a, b), (c, d))
        rw [hgu, hvt, hgv, hut]
      have hl₁ := hinv ((a₁, b₁), (c₁, d₁)) h₁.1.1.1.1 h₁.1.2.1.1 h₁.2
      have hl₂ := hinv ((a₂, b₂), (c₂, d₂)) h₂.1.1.1.1 h₂.1.2.1.1 h₂.2
      rw [← hl₁, ← hl₂, heq]
  have hT_card : (T.card : ℝ) ≤
      ∑ p ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 m, (m : ℝ) ^ 2 / (max p.1 p.2 : ℝ) ^ 2 := by
    have hT_eq : T.card = ∑ p ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 m, (m / max p.1 p.2) ^ 2 := by
      simp only [T, Finset.card_sigma, Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, sq]
    rw [hT_eq, Nat.cast_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [Nat.cast_pow]
    have hdiv : ((m / max p.1 p.2 : ℕ) : ℝ) ≤ (m : ℝ) / ((max p.1 p.2 : ℕ) : ℝ) :=
      Nat.cast_div_le
    have hmax_cast : ((max p.1 p.2 : ℕ) : ℝ) = max (p.1 : ℝ) (p.2 : ℝ) := by push_cast; rfl
    rw [hmax_cast] at hdiv
    calc ((m / max p.1 p.2 : ℕ) : ℝ) ^ 2 ≤ ((m : ℝ) / max (p.1 : ℝ) (p.2 : ℝ)) ^ 2 :=
          sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (m / max p.1 p.2)]) hdiv
      _ = (m : ℝ) ^ 2 / max (p.1 : ℝ) (p.2 : ℝ) ^ 2 := by ring
  have hfiber :
      ∑ p ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 m, (m : ℝ) ^ 2 / (max p.1 p.2 : ℝ) ^ 2 ≤
        2 * (m : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) := by
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := Finset.Icc 1 m ×ˢ Finset.Icc 1 m) (t := Finset.Icc 1 m)
      (g := fun p : ℕ × ℕ ↦ max p.1 p.2)
      (fun p hp ↦ by
        simp only [Finset.mem_product, Finset.mem_Icc] at hp ⊢
        exact ⟨le_max_of_le_left hp.1.1, max_le hp.1.2 hp.2.2⟩)
      (fun p ↦ (m : ℝ) ^ 2 / (max p.1 p.2 : ℝ) ^ 2)
    rw [← hfib]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hcongr :
        ∑ p ∈ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p ↦ max p.1 p.2 = k),
          (m : ℝ) ^ 2 / (max p.1 p.2 : ℝ) ^ 2 =
        (((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p ↦ max p.1 p.2 = k)).card : ℝ) *
          ((m : ℝ) ^ 2 / (k : ℝ) ^ 2) := by
      have h1 :
          ∑ p ∈ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p ↦ max p.1 p.2 = k),
            (m : ℝ) ^ 2 / (max p.1 p.2 : ℝ) ^ 2 =
          ∑ _p ∈ (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p ↦ max p.1 p.2 = k),
            (m : ℝ) ^ 2 / (k : ℝ) ^ 2 := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hmaxk : max p.1 p.2 = k := (Finset.mem_filter.mp hp).2
        have hmaxkR : max (p.1 : ℝ) (p.2 : ℝ) = (k : ℝ) := by exact_mod_cast hmaxk
        rw [hmaxkR]
      rw [h1, Finset.sum_const, nsmul_eq_mul]
    have hcard_le :
        ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p ↦ max p.1 p.2 = k)).card ≤ 2 * k := by
      have hsub : (Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p ↦ max p.1 p.2 = k) ⊆
          ({k} ×ˢ Finset.Icc 1 k) ∪ (Finset.Icc 1 k ×ˢ {k}) := by
        intro ⟨u, v⟩ huv
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_union,
          Finset.mem_singleton] at huv ⊢
        rcases huv with ⟨⟨⟨hu1, _⟩, ⟨hv1, _⟩⟩, hmax⟩
        rcases le_total u v with huv_le | hvu_le
        · rw [max_eq_right huv_le] at hmax
          right; exact ⟨⟨hu1, hmax ▸ huv_le⟩, hmax⟩
        · rw [max_eq_left hvu_le] at hmax
          left; exact ⟨hmax, ⟨hv1, hmax ▸ hvu_le⟩⟩
      calc ((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p ↦ max p.1 p.2 = k)).card
          ≤ (({k} ×ˢ Finset.Icc 1 k) ∪ (Finset.Icc 1 k ×ˢ {k})).card := Finset.card_le_card hsub
        _ ≤ ({k} ×ˢ Finset.Icc 1 k).card + (Finset.Icc 1 k ×ˢ {k}).card :=
            Finset.card_union_le _ _
        _ = 2 * k := by
            simp only [Finset.card_product, Finset.card_singleton, Nat.card_Icc]
            omega
    have hcard_real :
        (((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p ↦ max p.1 p.2 = k)).card : ℝ) ≤
          2 * (k : ℝ) := by
      exact_mod_cast hcard_le
    rw [hcongr]
    calc (((Finset.Icc 1 m ×ˢ Finset.Icc 1 m).filter (fun p ↦ max p.1 p.2 = k)).card : ℝ) *
          ((m : ℝ) ^ 2 / (k : ℝ) ^ 2)
        ≤ (2 * (k : ℝ)) * ((m : ℝ) ^ 2 / (k : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard_real (by positivity)
      _ = 2 * (m : ℝ) ^ 2 * ((1 : ℝ) / (k : ℝ)) := by
          field_simp [hk_pos.ne']
  have hlog := Real.sum_Icc_one_div_le_one_add_log hm
  calc (Q.card : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hQ_le_T
    _ ≤ ∑ p ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 m, (m : ℝ) ^ 2 / (max p.1 p.2 : ℝ) ^ 2 := hT_card
    _ ≤ 2 * (m : ℝ) ^ 2 * ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) := hfiber
    _ ≤ 2 * (m : ℝ) ^ 2 * (1 + Real.log (m : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)

end CounterexampleBounds

end Papers.arxiv_2506_15274
