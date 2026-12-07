module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Guimarães,
   "Interplay between $\mathbb{Z}_2$-gradings and automorphisms in the Grassmann algebra:
   a survey", arXiv:2508.15628, https://arxiv.org/abs/2508.15628. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15628.DualityAndTypes
public import Papers.arxiv_2508_15628.Type1Gradings
public import Papers.arxiv_2508_15628.Type2Remark
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Concrete Automorphisms of Type 2 and Method A in the Grassmann Algebra

This module formalizes Method A and Example 9 of Section 3.2 in Alan Guimarães, *Interplay between
$\mathbb{Z}_2$-gradings and automorphisms in the Grassmann algebra: a survey*
(`arXiv:2508.15628`, lines 498–564; Remark 8 on lines 472–489 is formalized in
`Papers.arxiv_2508_15628.Type2Remark`):

1. **Method A (lines 498–548, 562–563)**:
   - Given a partition $\mathbb{N}_+ = I^+ \sqcup I^- \sqcup J$ with $J = I^c$ and elements
     $d_j \in E_{(1)}$ supported on monomials in $I$ with even $I^-$-cardinality
     (`methodAAdmissibleSubmodule`), construction of the involutive automorphism `methodAAut`
     sending $e_i \mapsto e_i$ ($i \in I^+$), $e_i \mapsto -e_i$ ($i \in I^-$), and
     $e_j \mapsto -e_j + d_j$ ($j \in J$).
   - Homogeneous component inclusions `methodAAut_inducedZ2Grading_zero_superset` and
     `methodAAut_inducedZ2Grading_one_superset` (with $e_j - 2^{-1} d_j$), source discrepancy
     witness `erratum_methodA_odd_span_generator` for $e_j - d_j$, adaptedness of `b`
     (`methodAAut_isAdaptedBasis`), and sufficient conditions for `IsType2` (`methodAAut_isType2`).
2. **Example 9 (lines 550–560)**:
   - Explicit type 2 involutive automorphism `exampleType2Aut` with $I = I^+ = \{2, 3, 4, \dots\}$,
     $I^- = \emptyset$, $J = \{1\}$, and $d_1 = e_2 e_3 e_4$, sending
     $e_1 \mapsto -e_1 + e_2 e_3 e_4$ and $e_i \mapsto e_i$ ($i \neq 1$), together with
     `exampleType2Aut_involutive` and `exampleType2Aut_isType2`.

## Main declarations

- `Papers.arxiv_2508_15628.methodAGenMap`, `Papers.arxiv_2508_15628.methodAAdmissibleSubmodule`,
  `Papers.arxiv_2508_15628.methodAEndo`, `Papers.arxiv_2508_15628.methodAAut`,
  `Papers.arxiv_2508_15628.methodAAut_involutive`,
  `Papers.arxiv_2508_15628.methodAAut_inducedZ2Grading_zero_superset`,
  `Papers.arxiv_2508_15628.methodAAut_inducedZ2Grading_one_superset`,
  `Papers.arxiv_2508_15628.erratum_methodA_odd_span_generator`,
  `Papers.arxiv_2508_15628.methodAAut_isAdaptedBasis`,
  `Papers.arxiv_2508_15628.methodAAut_isType2`: Method A construction of type 2 automorphisms.
- `Papers.arxiv_2508_15628.exampleType2Aut`,
  `Papers.arxiv_2508_15628.exampleType2Aut_grassmannGen_one`,
  `Papers.arxiv_2508_15628.exampleType2Aut_grassmannGen_of_ne_one`,
  `Papers.arxiv_2508_15628.exampleType2Aut_involutive`,
  `Papers.arxiv_2508_15628.exampleType2Aut_isType2`: concrete type 2 example with
  $\varphi(e_1) = -e_1 + e_2 e_3 e_4$.

## Source correspondence

Cites `Automorphism_and_gradings_-_a_survey.tex`
(`arXiv:2508.15628`):

- Section 3.2, Method A (lines 498–548, 562–563): `methodAGenMap`,
  `methodAAdmissibleSubmodule`, `methodAEndo`, `methodAAut`, `methodAAut_involutive`,
  `methodAAut_inducedZ2Grading_zero_superset`, `methodAAut_inducedZ2Grading_one_superset`,
  `erratum_methodA_odd_span_generator`, `methodAAut_isAdaptedBasis`, `methodAAut_isType2`.
- Section 3.2, Example 9 (lines 550–560): `exampleType2Aut`, `exampleType2Aut_grassmannGen_one`,
  `exampleType2Aut_grassmannGen_of_ne_one`, `exampleType2Aut_involutive`,
  `exampleType2Aut_isType2`.

## Formalization Notes

- Section 3.2, line 547 (`arXiv:2508.15628`): the text writes
  `$E_{1,\varphi} \supset \mathrm{span}_F\{e_i, e_j - d_j \mid i \in I^-,\, j \in J\}$`.
  Since $\varphi(e_j) = -e_j + d_j$ and $\varphi(d_j) = d_j$, one has
  $\varphi(e_j - d_j) = -e_j \neq -(e_j - d_j)$ whenever $d_j \neq 0$, whereas the true
  $-1$-eigenvector (matching $e_j - a_j$ with $a_j = \frac{1}{2}(e_j + \varphi(e_j)) =
  \frac{1}{2} d_j$ from Section 2.2) is $e_j - \frac{1}{2} d_j$. We formalize the corrected
  inclusion `methodAAut_inducedZ2Grading_one_superset` using $e_j - 2^{-1} d_j$ and record the
  discrepancy for $e_1 - d_1$ on `exampleType2Aut` in `erratum_methodA_odd_span_generator`.
-/

public section

namespace Papers.arxiv_2508_15628

/-! ### Method A for constructing type 2 automorphisms (Section 3.2, lines 498–548) -/

section MethodA

variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]

/-- Generator assignment for **Method A** (Section 3.2, lines 516–521): sends $e_i \mapsto e_i$
for $i \in I^+$, $e_i \mapsto -e_i$ for $i \in I^-$, and $e_j \mapsto -e_j + d_j$ for
$j \in J = I^c$. -/
@[expose] noncomputable def methodAGenMap (b : Module.Basis ℕ+ F L) (Ipos Ineg : Set ℕ+)
    (d : ℕ+ → ExteriorAlgebra F L) (i : ℕ+) : ExteriorAlgebra F L := by
  classical
  exact if i ∈ Ipos then grassmannGen b i
    else if i ∈ Ineg then -grassmannGen b i
    else -grassmannGen b i + d i

/-- Definitional unfolding of `methodAGenMap`. -/
theorem methodAGenMap_def (b : Module.Basis ℕ+ F L) (Ipos Ineg : Set ℕ+)
    (d : ℕ+ → ExteriorAlgebra F L) (i : ℕ+) :
    methodAGenMap b Ipos Ineg d i = by
      classical
      exact if i ∈ Ipos then grassmannGen b i
        else if i ∈ Ineg then -grassmannGen b i
        else -grassmannGen b i + d i := rfl

@[simp, grind =]
theorem methodAGenMap_of_mem_pos (b : Module.Basis ℕ+ F L) {Ipos Ineg : Set ℕ+}
    (d : ℕ+ → ExteriorAlgebra F L) {i : ℕ+} (hi : i ∈ Ipos) :
    methodAGenMap b Ipos Ineg d i = grassmannGen b i := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ absurd hi h

@[simp, grind =]
theorem methodAGenMap_of_mem_neg (b : Module.Basis ℕ+ F L) {Ipos Ineg : Set ℕ+}
    (hdisj : Disjoint Ipos Ineg) (d : ℕ+ → ExteriorAlgebra F L) {i : ℕ+} (hi : i ∈ Ineg) :
    methodAGenMap b Ipos Ineg d i = -grassmannGen b i := by
  classical
  have hnotPos : i ∉ Ipos := Set.disjoint_right.mp hdisj hi
  rw [methodAGenMap_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnotPos,
    ite_eq_left_iff.mpr fun h ↦ absurd hi h]

@[simp]
theorem methodAGenMap_of_mem_compl (b : Module.Basis ℕ+ F L) {I Ipos Ineg : Set ℕ+}
    (hunion : Ipos ∪ Ineg = I) (d : ℕ+ → ExteriorAlgebra F L) {j : ℕ+} (hj : j ∈ Iᶜ) :
    methodAGenMap b Ipos Ineg d j = -grassmannGen b j + d j := by
  classical
  have hnotI : j ∉ I := hj
  rw [← hunion, Set.mem_union, not_or] at hnotI
  rw [methodAGenMap_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnotI.1,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnotI.2]

private def antiCommSubmodule (z : ExteriorAlgebra F L) : Submodule F (ExteriorAlgebra F L) where
  carrier := {w : ExteriorAlgebra F L | w * z + z * w = 0}
  zero_mem' := by simp
  add_mem' {w₁ w₂} h₁ h₂ := by
    change (w₁ + w₂) * z + z * (w₁ + w₂) = 0
    calc
      (w₁ + w₂) * z + z * (w₁ + w₂)
          = (w₁ * z + w₂ * z) + (z * w₁ + z * w₂) := by rw [add_mul, mul_add]
      _ = (w₁ * z + z * w₁) + (w₂ * z + z * w₂) := by
        rw [add_assoc, add_left_comm (w₂ * z), ← add_assoc]
      _ = 0 := by rw [h₁, h₂, add_zero]
  smul_mem' c {w} hw := by
    change (c • w) * z + z * (c • w) = 0
    calc
      (c • w) * z + z * (c • w) = c • (w * z + z * w) := by
        rw [smul_mul_assoc, mul_smul_comm, smul_add]
      _ = 0 := by rw [hw, smul_zero]

private lemma list_prod_comm_or_antiComm (z : ExteriorAlgebra F L)
    (l : List (ExteriorAlgebra F L)) (hl : ∀ u ∈ l, u * z + z * u = 0) :
    (Even l.length → l.prod * z = z * l.prod) ∧
      (Odd l.length → l.prod * z + z * l.prod = 0) := by
  induction l with
  | nil =>
    refine ⟨fun _ ↦ by simp, fun hodd ↦ by simp at hodd⟩
  | cons u tl ih =>
    have hu : u * z = -(z * u) := eq_neg_of_add_eq_zero_left (hl u List.mem_cons_self)
    obtain ⟨ihe, iho⟩ := ih fun v hv ↦ hl v (List.mem_cons_of_mem u hv)
    refine ⟨fun heven ↦ ?_, fun hodd ↦ ?_⟩
    · have htodd : Odd tl.length := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
      have htl : tl.prod * z = -(z * tl.prod) := eq_neg_of_add_eq_zero_left (iho htodd)
      calc
        (u :: tl).prod * z = u * (tl.prod * z) := by simp [mul_assoc]
        _ = u * -(z * tl.prod) := by rw [htl]
        _ = -((u * z) * tl.prod) := by rw [mul_neg, mul_assoc]
        _ = -(-(z * u) * tl.prod) := by rw [hu]
        _ = z * (u :: tl).prod := by simp [mul_assoc]
    · have hteven : Even tl.length := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      have htl : tl.prod * z = z * tl.prod := ihe hteven
      have hprod : (u :: tl).prod * z = -(z * (u :: tl).prod) := by
        calc
          (u :: tl).prod * z = u * (tl.prod * z) := by simp [mul_assoc]
          _ = u * (z * tl.prod) := by rw [htl]
          _ = (u * z) * tl.prod := by rw [mul_assoc]
          _ = -(z * u) * tl.prod := by rw [hu]
          _ = -(z * (u :: tl).prod) := by simp [mul_assoc]
      exact add_eq_zero_iff_eq_neg.mpr hprod

private lemma odd_mul_odd_antiComm (b : Module.Basis ℕ+ F L)
    {x y : ExteriorAlgebra F L}
    (hx : x ∈ canonicalGrassmannGrading F L 1)
    (hy : y ∈ canonicalGrassmannGrading F L 1) :
    x * y + y * x = 0 := by
  have hy_anti : ∀ g : ℕ+, y * grassmannGen b g + grassmannGen b g * y = 0 := by
    intro g
    change y ∈ antiCommSubmodule (grassmannGen b g)
    rw [canonicalGrassmannGrading_one_eq_span b] at hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨t, ht_odd, rfl⟩ := hz
      change b.ExteriorAlgebra t * grassmannGen b g + grassmannGen b g * b.ExteriorAlgebra t = 0
      rw [← monomialBasis_def, monomialBasis_eq_prod_sort]
      refine (list_prod_comm_or_antiComm (grassmannGen b g) _ fun u hu ↦ ?_).2 ?_
      · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu
        exact grassmannGen_mul_add b k g
      · simpa [Finset.length_sort] using ht_odd
    | zero => simp
    | add z₁ z₂ _ _ ih₁ ih₂ => exact (antiCommSubmodule (grassmannGen b g)).add_mem ih₁ ih₂
    | smul c z _ ih => exact (antiCommSubmodule (grassmannGen b g)).smul_mem c ih
  change x ∈ antiCommSubmodule y
  rw [canonicalGrassmannGrading_one_eq_span b] at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨s, hs_odd, rfl⟩ := hz
    change b.ExteriorAlgebra s * y + y * b.ExteriorAlgebra s = 0
    rw [← monomialBasis_def, monomialBasis_eq_prod_sort]
    refine (list_prod_comm_or_antiComm y _ fun u hu ↦ ?_).2 ?_
    · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu
      have hgk := hy_anti k
      rwa [add_comm] at hgk
    · simpa [Finset.length_sort] using hs_odd
  | zero => simp
  | add z₁ z₂ _ _ ih₁ ih₂ => exact (antiCommSubmodule y).add_mem ih₁ ih₂
  | smul c z _ ih => exact (antiCommSubmodule y).smul_mem c ih

private lemma methodAGenMap_mem_canonical_one (b : Module.Basis ℕ+ F L) {I Ipos Ineg : Set ℕ+}
    (hunion : Ipos ∪ Ineg = I) (d : ℕ+ → ExteriorAlgebra F L)
    (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1) (i : ℕ+) :
    methodAGenMap b Ipos Ineg d i ∈ canonicalGrassmannGrading F L 1 := by
  classical
  by_cases hp : i ∈ Ipos
  · rw [methodAGenMap_of_mem_pos b d hp]
    exact grassmannGen_mem_canonical_one b i
  · by_cases hn : i ∈ Ineg
    · rw [methodAGenMap_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp,
        ite_eq_left_iff.mpr fun h ↦ absurd hn h]
      exact neg_mem (grassmannGen_mem_canonical_one b i)
    · have hj : i ∈ Iᶜ := by
        rw [← hunion]
        exact not_or.mpr ⟨hp, hn⟩
      rw [methodAGenMap_of_mem_compl b hunion d hj]
      exact add_mem (neg_mem (grassmannGen_mem_canonical_one b i)) (hd_odd i hj)

/-- Condition (1) of Method A ($d_j \in E_{(1)}$ for all $j \in J$) implies that the generator
images `methodAGenMap b Ipos Ineg d i` pairwise anticommute. -/
theorem methodAGenMap_antiComm (b : Module.Basis ℕ+ F L) {I Ipos Ineg : Set ℕ+}
    (hunion : Ipos ∪ Ineg = I) (d : ℕ+ → ExteriorAlgebra F L)
    (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1) (i j : ℕ+) :
    methodAGenMap b Ipos Ineg d i * methodAGenMap b Ipos Ineg d j +
      methodAGenMap b Ipos Ineg d j * methodAGenMap b Ipos Ineg d i = 0 :=
  odd_mul_odd_antiComm b
    (methodAGenMap_mem_canonical_one b hunion d hd_odd i)
    (methodAGenMap_mem_canonical_one b hunion d hd_odd j)

/-- The `F`-algebra endomorphism induced by `methodAGenMap` under Condition (1). -/
noncomputable def methodAEndo (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    {I Ipos Ineg : Set ℕ+} (hunion : Ipos ∪ Ineg = I) (d : ℕ+ → ExteriorAlgebra F L)
    (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1) :
    ExteriorAlgebra F L →ₐ[F] ExteriorAlgebra F L :=
  endomorphismOfAntiComm hchar b (methodAGenMap b Ipos Ineg d)
    (methodAGenMap_antiComm b hunion d hd_odd)

@[simp, grind =]
theorem methodAEndo_grassmannGen (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    {I Ipos Ineg : Set ℕ+} (hunion : Ipos ∪ Ineg = I) (d : ℕ+ → ExteriorAlgebra F L)
    (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1) (i : ℕ+) :
    methodAEndo hchar b hunion d hd_odd (grassmannGen b i) = methodAGenMap b Ipos Ineg d i :=
  endomorphismOfAntiComm_grassmannGen hchar b _ _ i

private lemma list_prod_neg_filter (b : Module.Basis ℕ+ F L) (P : ℕ+ → Prop) [DecidablePred P]
    (l : List ℕ+) :
    (l.map fun i ↦ if P i then -grassmannGen b i else grassmannGen b i).prod =
      if Even (l.countP (fun i ↦ decide (P i))) then (l.map (grassmannGen b)).prod
      else -(l.map (grassmannGen b)).prod := by
  induction l with
  | nil => simp
  | cons i tl ih =>
    simp only [List.map_cons, List.prod_cons, List.countP_cons, ih]
    by_cases hp : P i
    · by_cases hev : Even (tl.countP (fun k ↦ decide (P k)))
      · have hnot : ¬ Even (tl.countP (fun k ↦ decide (P k)) + 1) := by
          rw [Nat.even_add_one]
          exact not_not.mpr hev
        simp [hp, hev, hnot, neg_mul]
      · have hev' : Even (tl.countP (fun k ↦ decide (P k)) + 1) := by
          rw [Nat.even_add_one]
          exact hev
        simp [hp, hev, hev']
    · simp [hp, mul_neg]

private lemma sort_countP_eq_card_filter (s : Finset ℕ+) (P : ℕ+ → Prop) [DecidablePred P] :
    (s.sort (· ≤ ·)).countP (fun i ↦ decide (P i)) = (s.filter P).card := by
  rw [List.countP_eq_length_filter]
  have hnodup : ((s.sort (· ≤ ·)).filter (fun i ↦ decide (P i))).Nodup :=
    (s.sort_nodup (· ≤ ·)).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext x
  simp

/-- Action of `methodAEndo` on any monomial supported in `I = Ipos ∪ Ineg`. -/
theorem methodAEndo_monomialBasis_of_subset (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) {I Ipos Ineg : Set ℕ+} (hunion : Ipos ∪ Ineg = I)
    (hdisj : Disjoint Ipos Ineg) (d : ℕ+ → ExteriorAlgebra F L)
    (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1)
    (s : Finset ℕ+) (hsI : (s : Set ℕ+) ⊆ I) :
    methodAEndo hchar b hunion d hd_odd (monomialBasis b s) = by
      classical
      exact if Even (s.filter (· ∈ Ineg)).card then monomialBasis b s else -monomialBasis b s := by
  classical
  rw [monomialBasis_eq_prod_sort, map_list_prod, List.map_map]
  have hmap :
      ((s.sort (· ≤ ·)).map
        ((methodAEndo hchar b hunion d hd_odd : ExteriorAlgebra F L → ExteriorAlgebra F L) ∘
          grassmannGen b)) =
        (s.sort (· ≤ ·)).map fun i ↦ if i ∈ Ineg then -grassmannGen b i else grassmannGen b i := by
    refine List.map_congr_left fun i hi ↦ ?_
    rw [Function.comp_apply, methodAEndo_grassmannGen]
    by_cases hn : i ∈ Ineg
    · rw [methodAGenMap_of_mem_neg b hdisj d hn, ite_eq_left_iff.mpr fun h ↦ absurd hn h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn]
      have hi_mem : i ∈ s := (Finset.mem_sort (· ≤ ·)).mp hi
      have hi_I : i ∈ Ipos ∪ Ineg := hunion ▸ hsI hi_mem
      have hp : i ∈ Ipos := (Set.mem_union _ _ _).mp hi_I |>.resolve_right hn
      exact methodAGenMap_of_mem_pos b d hp
  rw [hmap, list_prod_neg_filter b (· ∈ Ineg) (s.sort (· ≤ ·)),
    sort_countP_eq_card_filter s (· ∈ Ineg)]

/-- The `F`-submodule of `ExteriorAlgebra F L` spanned by sorted exterior monomials
`monomialBasis b s` supported on `I` with even `Ineg`-cardinality (Conditions (2) and (3) of
Method A, lines 510–511). -/
@[expose] noncomputable def methodAAdmissibleSubmodule (b : Module.Basis ℕ+ F L)
    (I Ineg : Set ℕ+) : Submodule F (ExteriorAlgebra F L) := by
  classical
  exact Submodule.span F
    {w | ∃ s : Finset ℕ+, (s : Set ℕ+) ⊆ I ∧ Even (s.filter (· ∈ Ineg)).card ∧
      monomialBasis b s = w}

/-- Every element of `methodAAdmissibleSubmodule b I Ineg` is fixed by `methodAEndo`. -/
theorem methodAEndo_apply_of_mem_admissible (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) {I Ipos Ineg : Set ℕ+} (hunion : Ipos ∪ Ineg = I)
    (hdisj : Disjoint Ipos Ineg) (d : ℕ+ → ExteriorAlgebra F L)
    (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1)
    {x : ExteriorAlgebra F L} (hx : x ∈ methodAAdmissibleSubmodule b I Ineg) :
    methodAEndo hchar b hunion d hd_odd x = x := by
  classical
  rw [methodAAdmissibleSubmodule] at hx
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨s, hsI, hev, rfl⟩ := hz
    rw [methodAEndo_monomialBasis_of_subset hchar b hunion hdisj d hd_odd s hsI]
    exact ite_eq_left_iff.mpr fun h ↦ absurd (by convert hev) h
  | zero => exact map_zero _
  | add x₁ x₂ _ _ ih₁ ih₂ => rw [map_add, ih₁, ih₂]
  | smul c x _ ih => rw [map_smul, ih]

/-- Under Conditions (2) and (3) of Method A, `methodAEndo` fixes each $d_j$ ($j \in I^c$). -/
theorem methodAEndo_apply_d (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) {I Ipos Ineg : Set ℕ+} (hunion : Ipos ∪ Ineg = I)
    (hdisj : Disjoint Ipos Ineg) (d : ℕ+ → ExteriorAlgebra F L)
    (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1)
    (hd_adm : ∀ j ∈ Iᶜ, d j ∈ methodAAdmissibleSubmodule b I Ineg)
    {j : ℕ+} (hj : j ∈ Iᶜ) :
    methodAEndo hchar b hunion d hd_odd (d j) = d j :=
  methodAEndo_apply_of_mem_admissible hchar b hunion hdisj d hd_odd (hd_adm j hj)

private lemma methodAEndo_involutive_on_gens (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) {I Ipos Ineg : Set ℕ+} (hunion : Ipos ∪ Ineg = I)
    (hdisj : Disjoint Ipos Ineg) (d : ℕ+ → ExteriorAlgebra F L)
    (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1)
    (hd_adm : ∀ j ∈ Iᶜ, d j ∈ methodAAdmissibleSubmodule b I Ineg) (i : ℕ+) :
    methodAEndo hchar b hunion d hd_odd (methodAGenMap b Ipos Ineg d i) = grassmannGen b i := by
  classical
  by_cases hp : i ∈ Ipos
  · rw [methodAGenMap_of_mem_pos b d hp, methodAEndo_grassmannGen,
      methodAGenMap_of_mem_pos b d hp]
  · by_cases hn : i ∈ Ineg
    · rw [methodAGenMap_of_mem_neg b hdisj d hn, map_neg, methodAEndo_grassmannGen,
        methodAGenMap_of_mem_neg b hdisj d hn, neg_neg]
    · have hj : i ∈ Iᶜ := by
        rw [← hunion]
        exact not_or.mpr ⟨hp, hn⟩
      rw [methodAGenMap_of_mem_compl b hunion d hj, map_add, map_neg, methodAEndo_grassmannGen,
        methodAGenMap_of_mem_compl b hunion d hj,
        methodAEndo_apply_d hchar b hunion hdisj d hd_odd hd_adm hj,
        neg_add, neg_neg, add_assoc, neg_add_cancel, add_zero]

/-- The bundled order-$\le 2$ `F`-algebra automorphism of `ExteriorAlgebra F L` produced by
**Method A** (Section 3.2, lines 516–541). -/
noncomputable def methodAAut (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) {I Ipos Ineg : Set ℕ+} (hunion : Ipos ∪ Ineg = I)
    (hdisj : Disjoint Ipos Ineg) (d : ℕ+ → ExteriorAlgebra F L)
    (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1)
    (hd_adm : ∀ j ∈ Iᶜ, d j ∈ methodAAdmissibleSubmodule b I Ineg) :
    ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L :=
  automorphismOfAntiCommInvolutive hchar b (methodAGenMap b Ipos Ineg d)
    (methodAGenMap_antiComm b hunion d hd_odd)
    (methodAEndo_involutive_on_gens hchar b hunion hdisj d hd_odd hd_adm)

@[simp, grind =]
theorem methodAAut_grassmannGen (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) {I Ipos Ineg : Set ℕ+} (hunion : Ipos ∪ Ineg = I)
    (hdisj : Disjoint Ipos Ineg) (d : ℕ+ → ExteriorAlgebra F L)
    (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1)
    (hd_adm : ∀ j ∈ Iᶜ, d j ∈ methodAAdmissibleSubmodule b I Ineg) (i : ℕ+) :
    methodAAut hchar b hunion hdisj d hd_odd hd_adm (grassmannGen b i) =
      methodAGenMap b Ipos Ineg d i :=
  automorphismOfAntiCommInvolutive_grassmannGen hchar b _ _ _ i

@[simp, grind =]
theorem methodAAut_involutive (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) {I Ipos Ineg : Set ℕ+} (hunion : Ipos ∪ Ineg = I)
    (hdisj : Disjoint Ipos Ineg) (d : ℕ+ → ExteriorAlgebra F L)
    (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1)
    (hd_adm : ∀ j ∈ Iᶜ, d j ∈ methodAAdmissibleSubmodule b I Ineg)
    (x : ExteriorAlgebra F L) :
    methodAAut hchar b hunion hdisj d hd_odd hd_adm
      (methodAAut hchar b hunion hdisj d hd_odd hd_adm x) = x :=
  automorphismOfAntiCommInvolutive_involutive hchar b _ _ _ x

theorem methodAAut_apply_d (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) {I Ipos Ineg : Set ℕ+} (hunion : Ipos ∪ Ineg = I)
    (hdisj : Disjoint Ipos Ineg) (d : ℕ+ → ExteriorAlgebra F L)
    (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1)
    (hd_adm : ∀ j ∈ Iᶜ, d j ∈ methodAAdmissibleSubmodule b I Ineg)
    {j : ℕ+} (hj : j ∈ Iᶜ) :
    methodAAut hchar b hunion hdisj d hd_odd hd_adm (d j) = d j :=
  methodAEndo_apply_d hchar b hunion hdisj d hd_odd hd_adm hj

/-- Even homogeneous component inclusion for `methodAAut` (Section 3.2, line 545):
$E_{0,\varphi} \supseteq \mathrm{span}_F \{e_i, d_j \mid i \in I^+,\, j \in J\}$. -/
theorem methodAAut_inducedZ2Grading_zero_superset (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) {I Ipos Ineg : Set ℕ+} (hunion : Ipos ∪ Ineg = I)
    (hdisj : Disjoint Ipos Ineg) (d : ℕ+ → ExteriorAlgebra F L)
    (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1)
    (hd_adm : ∀ j ∈ Iᶜ, d j ∈ methodAAdmissibleSubmodule b I Ineg) :
    Submodule.span F ({grassmannGen b i | i ∈ Ipos} ∪ {d j | j ∈ Iᶜ}) ≤
      inducedZ2Grading (methodAAut hchar b hunion hdisj d hd_odd hd_adm) 0 := by
  refine Submodule.span_le.mpr ?_
  rintro x (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
  · rw [SetLike.mem_coe, mem_inducedZ2Grading_zero_iff, methodAAut_grassmannGen,
      methodAGenMap_of_mem_pos b d hi]
  · rw [SetLike.mem_coe, mem_inducedZ2Grading_zero_iff,
      methodAAut_apply_d hchar b hunion hdisj d hd_odd hd_adm hj]

/-- Odd homogeneous component inclusion for `methodAAut` (corrected version of line 547):
$E_{1,\varphi} \supseteq \mathrm{span}_F \{e_i, e_j - 2^{-1} d_j \mid i \in I^-,\, j \in J\}$. -/
theorem methodAAut_inducedZ2Grading_one_superset (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) {I Ipos Ineg : Set ℕ+} (hunion : Ipos ∪ Ineg = I)
    (hdisj : Disjoint Ipos Ineg) (d : ℕ+ → ExteriorAlgebra F L)
    (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1)
    (hd_adm : ∀ j ∈ Iᶜ, d j ∈ methodAAdmissibleSubmodule b I Ineg) :
    Submodule.span F
        ({grassmannGen b i | i ∈ Ineg} ∪ {grassmannGen b j - (2 : F)⁻¹ • d j | j ∈ Iᶜ}) ≤
      inducedZ2Grading (methodAAut hchar b hunion hdisj d hd_odd hd_adm) 1 := by
  have htwo : (2 : F) ≠ 0 := ringChar_ne_two_iff_two_ne_zero.mp hchar
  refine Submodule.span_le.mpr ?_
  rintro x (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
  · rw [SetLike.mem_coe, mem_inducedZ2Grading_one_iff, methodAAut_grassmannGen,
      methodAGenMap_of_mem_neg b hdisj d hi]
  · rw [SetLike.mem_coe, mem_inducedZ2Grading_one_iff, map_sub, map_smul, methodAAut_grassmannGen,
      methodAGenMap_of_mem_compl b hunion d hj,
      methodAAut_apply_d hchar b hunion hdisj d hd_odd hd_adm hj]
    have hcoeff : (1 : F) - (2 : F)⁻¹ = (2 : F)⁻¹ := by
      field_simp
      ring
    calc
      -grassmannGen b j + d j - (2 : F)⁻¹ • d j
          = -grassmannGen b j + ((1 : F) - (2 : F)⁻¹) • d j := by
            rw [sub_smul, one_smul, add_sub_assoc]
      _ = -grassmannGen b j + (2 : F)⁻¹ • d j := by rw [hcoeff]
      _ = -(grassmannGen b j - (2 : F)⁻¹ • d j) := by rw [neg_sub, sub_eq_neg_add]

/-- The eigenvector index set of `methodAAut` with respect to `b` equals `I` whenever each $d_j$
($j \in I^c$) is non-zero and has zero linear component on `L`. -/
theorem methodAAut_eigenvectorIndexSet (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) {I Ipos Ineg : Set ℕ+} (hunion : Ipos ∪ Ineg = I)
    (hdisj : Disjoint Ipos Ineg) (d : ℕ+ → ExteriorAlgebra F L)
    (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1)
    (hd_adm : ∀ j ∈ Iᶜ, d j ∈ methodAAdmissibleSubmodule b I Ineg)
    (hd_no_lin : ∀ j ∈ Iᶜ, ∀ m : ℕ+, b.ExteriorAlgebra.repr (d j) {m} = 0)
    (hd_ne : ∀ j ∈ Iᶜ, d j ≠ 0) :
    eigenvectorIndexSet (methodAAut hchar b hunion hdisj d hd_odd hd_adm) b = I := by
  have htwo : (2 : F) ≠ 0 := ringChar_ne_two_iff_two_ne_zero.mp hchar
  ext i
  rw [mem_eigenvectorIndexSet_iff, methodAAut_grassmannGen]
  refine ⟨fun hpm ↦ ?_, fun hi ↦ ?_⟩
  · by_contra hi_not
    have hj : i ∈ Iᶜ := hi_not
    rw [methodAGenMap_of_mem_compl b hunion d hj] at hpm
    rcases hpm with hpos | hneg
    · have h2 : d i = (2 : F) • grassmannGen b i := by
        rw [two_smul]
        calc
          d i = (-grassmannGen b i + d i) + grassmannGen b i := by abel
          _ = grassmannGen b i + grassmannGen b i := by rw [hpos]
      have hcoord := congrArg (fun w : ExteriorAlgebra F L ↦ b.ExteriorAlgebra.repr w {i}) h2
      rw [hd_no_lin i hj i, map_smul, ← monomialBasis_singleton, monomialBasis_def,
        b.ExteriorAlgebra.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one] at hcoord
      exact htwo hcoord.symm
    · exact hd_ne i hj (add_eq_left.mp hneg)
  · rw [← hunion, Set.mem_union] at hi
    rcases hi with hp | hn
    · exact Or.inl (methodAGenMap_of_mem_pos b d hp)
    · exact Or.inr (methodAGenMap_of_mem_neg b hdisj d hn)

/-- The `ℕ+`-indexed basis `b` is adapted to `methodAAut` whenever the elements
$\{d_j\}_{j \in I^c}$ are linearly independent over `F` and have zero linear projection on `L`. -/
theorem methodAAut_isAdaptedBasis (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) {I Ipos Ineg : Set ℕ+} (hunion : Ipos ∪ Ineg = I)
    (hdisj : Disjoint Ipos Ineg) (d : ℕ+ → ExteriorAlgebra F L)
    (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1)
    (hd_adm : ∀ j ∈ Iᶜ, d j ∈ methodAAdmissibleSubmodule b I Ineg)
    (hd_no_lin : ∀ j ∈ Iᶜ, ∀ m : ℕ+, b.ExteriorAlgebra.repr (d j) {m} = 0)
    (hd_li : LinearIndependent F (fun j : ↥(Iᶜ) ↦ d j.1)) :
    IsAdaptedBasis (methodAAut hchar b hunion hdisj d hd_odd hd_adm) b := by
  classical
  let φ := methodAAut hchar b hunion hdisj d hd_odd hd_adm
  have htwo : (2 : F) ≠ 0 := ringChar_ne_two_iff_two_ne_zero.mp hchar
  have hcoeff_sum : ∀ (S : Finset ℕ+) (g : ℕ+ → ExteriorAlgebra F L) (idx : Finset ℕ+),
      b.ExteriorAlgebra.repr (∑ m ∈ S, g m) idx = ∑ m ∈ S, b.ExteriorAlgebra.repr (g m) idx := by
    intro S g idx
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, Finsupp.add_apply, ih]
  have hpos_compl_zero : ∀ v ∈ posEigenspaceL φ, ∀ j ∈ Iᶜ, b.repr v j = 0 := by
    intro v hv j hj
    let supp := (b.repr v).support
    let c := b.repr v
    have hv_sum : v = ∑ m ∈ supp, c m • b m := by
      have hlin := b.linearCombination_repr v
      rw [Finsupp.linearCombination_apply] at hlin
      exact hlin.symm
    have hιv : ExteriorAlgebra.ι F v = ∑ m ∈ supp, c m • grassmannGen b m := by
      conv_lhs => rw [hv_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, grassmannGen_def]
    have hdiff_zero :
        ∑ m ∈ supp, c m • (φ (grassmannGen b m) - grassmannGen b m) = 0 := by
      have hφv : φ (ExteriorAlgebra.ι F v) = ExteriorAlgebra.ι F v := mem_posEigenspaceL_iff.mp hv
      have hsub : φ (ExteriorAlgebra.ι F v) - ExteriorAlgebra.ι F v = 0 := sub_eq_zero.mpr hφv
      rw [hιv, map_sum, ← Finset.sum_sub_distrib] at hsub
      refine Eq.trans ?_ hsub
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, ← smul_sub]
    have hcoord := congrArg (fun w : ExteriorAlgebra F L ↦ b.ExteriorAlgebra.repr w {j}) hdiff_zero
    rw [map_zero, Finsupp.zero_apply, hcoeff_sum] at hcoord
    have hterm : ∀ m ∈ supp,
        b.ExteriorAlgebra.repr (c m • (φ (grassmannGen b m) - grassmannGen b m)) {j} =
          if m = j then c j * (-2 : F) else 0 := by
      intro m _
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
      change b.ExteriorAlgebra.repr
        (methodAAut hchar b hunion hdisj d hd_odd hd_adm (grassmannGen b m) -
          grassmannGen b m) {j} * _ = _
      rw [methodAAut_grassmannGen]
      by_cases hm_pos : m ∈ Ipos
      · have hmj : m ≠ j := fun h ↦ hj (h ▸ hunion ▸ Set.mem_union_left _ hm_pos)
        rw [methodAGenMap_of_mem_pos b d hm_pos, sub_self, map_zero, Finsupp.zero_apply,
          zero_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hmj]
      · by_cases hm_neg : m ∈ Ineg
        · have hmj : m ≠ j := fun h ↦ hj (h ▸ hunion ▸ Set.mem_union_right _ hm_neg)
          rw [methodAGenMap_of_mem_neg b hdisj d hm_neg, ← neg_add', ← two_smul F,
            map_neg, map_smul, ← monomialBasis_singleton, monomialBasis_def,
            b.ExteriorAlgebra.repr_self, Finsupp.neg_apply, Finsupp.smul_apply,
            Finsupp.single_eq_of_ne (Finset.singleton_injective.ne (Ne.symm hmj)),
            smul_eq_mul, mul_zero, neg_zero, zero_mul,
            ite_eq_right_iff.mpr fun h ↦ absurd h hmj]
        · have hm_compl : m ∈ Iᶜ := by
            rw [← hunion]
            exact not_or.mpr ⟨hm_pos, hm_neg⟩
          rw [methodAGenMap_of_mem_compl b hunion d hm_compl]
          have hrearr :
              -grassmannGen b m + d m - grassmannGen b m =
                -((2 : F) • grassmannGen b m) + d m := by
            rw [two_smul, neg_add, sub_eq_add_neg]
            abel
          rw [hrearr, map_add, Finsupp.add_apply, hd_no_lin m hm_compl j, add_zero,
            map_neg, map_smul, ← monomialBasis_singleton, monomialBasis_def,
            b.ExteriorAlgebra.repr_self, Finsupp.neg_apply, Finsupp.smul_apply,
            Finsupp.single_apply, smul_eq_mul]
          by_cases hmj : m = j
          · subst hmj
            simp [mul_comm]
          · simp [hmj]
    rw [Finset.sum_congr rfl hterm] at hcoord
    by_cases hj_supp : j ∈ supp
    · rw [Finset.sum_eq_single j] at hcoord
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hcoord
        have hneg2 : (-2 : F) ≠ 0 := neg_ne_zero.mpr htwo
        exact (mul_eq_zero.mp hcoord).resolve_right hneg2
      · intro m _ hmj
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hmj
      · intro hnot
        exact absurd hj_supp hnot
    · exact Finsupp.notMem_support_iff.mp hj_supp
  have hneg_compl_zero : ∀ v ∈ negEigenspaceL φ, ∀ j ∈ Iᶜ, b.repr v j = 0 := by
    intro v hv j hj
    let supp := (b.repr v).support
    let c := b.repr v
    have hv_sum : v = ∑ m ∈ supp, c m • b m := by
      have hlin := b.linearCombination_repr v
      rw [Finsupp.linearCombination_apply] at hlin
      exact hlin.symm
    have hιv : ExteriorAlgebra.ι F v = ∑ m ∈ supp, c m • grassmannGen b m := by
      conv_lhs => rw [hv_sum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, grassmannGen_def]
    have hsum_zero :
        ∑ m ∈ supp, c m • (φ (grassmannGen b m) + grassmannGen b m) = 0 := by
      have hφv : φ (ExteriorAlgebra.ι F v) = -ExteriorAlgebra.ι F v := mem_negEigenspaceL_iff.mp hv
      have hadd : φ (ExteriorAlgebra.ι F v) + ExteriorAlgebra.ι F v = 0 :=
        add_eq_zero_iff_eq_neg.mpr hφv
      rw [hιv, map_sum, ← Finset.sum_add_distrib] at hadd
      refine Eq.trans ?_ hadd
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul, ← smul_add]
    have hpos_zero : ∀ i ∈ Ipos, c i = 0 := by
      intro i hi
      have hcoord := congrArg (fun w : ExteriorAlgebra F L ↦ b.ExteriorAlgebra.repr w {i}) hsum_zero
      rw [map_zero, Finsupp.zero_apply, hcoeff_sum] at hcoord
      have hterm : ∀ m ∈ supp,
          b.ExteriorAlgebra.repr (c m • (φ (grassmannGen b m) + grassmannGen b m)) {i} =
            if m = i then c i * (2 : F) else 0 := by
        intro m _
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
        change b.ExteriorAlgebra.repr
          (methodAAut hchar b hunion hdisj d hd_odd hd_adm (grassmannGen b m) +
            grassmannGen b m) {i} * _ = _
        rw [methodAAut_grassmannGen]
        by_cases hm_pos : m ∈ Ipos
        · rw [methodAGenMap_of_mem_pos b d hm_pos, ← two_smul F, map_smul,
            ← monomialBasis_singleton, monomialBasis_def, b.ExteriorAlgebra.repr_self,
            Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
          by_cases hmi : m = i
          · subst hmi
            simp [mul_comm]
          · simp [hmi]
        · have hmi : m ≠ i := fun h ↦ hm_pos (h ▸ hi)
          by_cases hm_neg : m ∈ Ineg
          · rw [methodAGenMap_of_mem_neg b hdisj d hm_neg, neg_add_cancel, map_zero,
              Finsupp.zero_apply, zero_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hmi]
          · have hm_compl : m ∈ Iᶜ := by
              rw [← hunion]
              exact not_or.mpr ⟨hm_pos, hm_neg⟩
            rw [methodAGenMap_of_mem_compl b hunion d hm_compl, neg_add_cancel_comm,
              hd_no_lin m hm_compl i, zero_mul, ite_eq_right_iff.mpr fun h ↦ absurd h hmi]
      rw [Finset.sum_congr rfl hterm] at hcoord
      by_cases hi_supp : i ∈ supp
      · rw [Finset.sum_eq_single i] at hcoord
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at hcoord
          exact (mul_eq_zero.mp hcoord).resolve_right htwo
        · intro m _ hmi
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hmi
        · intro hnot
          exact absurd hi_supp hnot
      · exact Finsupp.notMem_support_iff.mp hi_supp
    have hcompl_sum_zero : ∑ m ∈ supp with m ∈ Iᶜ, c m • d m = 0 := by
      have hsplit := Finset.sum_filter_add_sum_filter_not supp (fun m ↦ m ∈ Iᶜ)
        (fun m ↦ c m • (φ (grassmannGen b m) + grassmannGen b m))
      rw [hsum_zero] at hsplit
      have hnot_compl :
          ∑ m ∈ supp with m ∉ Iᶜ, c m • (φ (grassmannGen b m) + grassmannGen b m) = 0 := by
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hmI : m ∈ I := not_not.mp (Finset.mem_filter.mp hm).2
        rw [← hunion, Set.mem_union] at hmI
        rcases hmI with hp | hn
        · rw [hpos_zero m hp, zero_smul]
        · change c m •
            (methodAAut hchar b hunion hdisj d hd_odd hd_adm (grassmannGen b m) +
              grassmannGen b m) = 0
          rw [methodAAut_grassmannGen, methodAGenMap_of_mem_neg b hdisj d hn,
            neg_add_cancel, smul_zero]
      rw [hnot_compl, add_zero] at hsplit
      refine Eq.trans ?_ hsplit
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm_compl : m ∈ Iᶜ := (Finset.mem_filter.mp hm).2
      change c m • d m = c m •
        (methodAAut hchar b hunion hdisj d hd_odd hd_adm (grassmannGen b m) +
          grassmannGen b m)
      rw [methodAAut_grassmannGen, methodAGenMap_of_mem_compl b hunion d hm_compl,
        neg_add_cancel_comm]
    let S : Finset ↥(Iᶜ) := (supp.filter (· ∈ Iᶜ)).subtype (· ∈ Iᶜ)
    have hS_sum : ∑ u ∈ S, c u.1 • d u.1 = 0 := by
      have hbij : ∑ u ∈ S, c u.1 • d u.1 = ∑ m ∈ supp with m ∈ Iᶜ, c m • d m := by
        refine Finset.sum_bij (fun (u : ↥(Iᶜ)) _ ↦ u.1)
          (fun u hu ↦ Finset.mem_subtype.mp hu)
          (fun u₁ _ u₂ _ h ↦ Subtype.ext h)
          (fun m hm ↦ ⟨⟨m, (Finset.mem_filter.mp hm).2⟩, Finset.mem_subtype.mpr hm, rfl⟩)
          (fun _ _ ↦ rfl)
      exact hbij.trans hcompl_sum_zero
    have hli_s := Fintype.linearIndependent_iff.mp (hd_li.comp (Subtype.val : ↥S → ↥(Iᶜ))
      Subtype.val_injective) (fun u : ↥S ↦ c u.1.1)
      (by
        rw [Finset.univ_eq_attach]
        have hatt : ∑ u ∈ S.attach, c u.1.1 • d u.1.1 = ∑ u ∈ S, c u.1 • d u.1 :=
          Finset.sum_attach S (fun u ↦ c u.1 • d u.1)
        exact hatt.trans hS_sum)
    by_cases hj_supp : j ∈ supp
    · have hjS : (⟨j, hj⟩ : ↥(Iᶜ)) ∈ S := by
        rw [Finset.mem_subtype, Finset.mem_filter]
        exact ⟨hj_supp, hj⟩
      exact hli_s ⟨⟨j, hj⟩, hjS⟩
    · exact Finsupp.notMem_support_iff.mp hj_supp
  have hcov : ∀ n ∈ I, b n ∈ posEigenspaceL φ ∨ b n ∈ negEigenspaceL φ := by
    intro n hn
    rw [← hunion, Set.mem_union] at hn
    rcases hn with hp | hn
    · left
      rw [mem_posEigenspaceL_iff, ← grassmannGen_def]
      change methodAAut hchar b hunion hdisj d hd_odd hd_adm (grassmannGen b n) = grassmannGen b n
      rw [methodAAut_grassmannGen, methodAGenMap_of_mem_pos b d hp]
    · right
      rw [mem_negEigenspaceL_iff, ← grassmannGen_def]
      change methodAAut hchar b hunion hdisj d hd_odd hd_adm (grassmannGen b n) = -grassmannGen b n
      rw [methodAAut_grassmannGen, methodAGenMap_of_mem_neg b hdisj d hn]
  have hspan_of_compl_zero : ∀ {P Q : Submodule F L} (hdisjPQ : Disjoint P Q)
      (hPQ : ∀ n ∈ I, b n ∈ P ∨ b n ∈ Q)
      (hcompl : ∀ v ∈ P, ∀ j ∈ Iᶜ, b.repr v j = 0),
      Submodule.span F (b '' {n : ℕ+ | b n ∈ P}) = P := by
    intro P Q hdisjPQ hPQ hcompl
    have hle : Submodule.span F (b '' {n : ℕ+ | b n ∈ P}) ≤ P := by
      rw [Submodule.span_le]
      rintro _ ⟨n, hn, rfl⟩
      exact hn
    refine le_antisymm hle fun v hv ↦ ?_
    let supp := (b.repr v).support
    have hv_sum : v = ∑ n ∈ supp, (b.repr v n) • b n := by
      have hlin := b.linearCombination_repr v
      rw [Finsupp.linearCombination_apply] at hlin
      exact hlin.symm
    let vP := ∑ n ∈ supp with b n ∈ P, (b.repr v n) • b n
    let vQ := ∑ n ∈ supp with b n ∉ P, (b.repr v n) • b n
    have hsplit : v = vP + vQ := by
      rw [hv_sum, ← Finset.sum_filter_add_sum_filter_not supp (fun n ↦ b n ∈ P)]
    have hvP_span : vP ∈ Submodule.span F (b '' {n : ℕ+ | b n ∈ P}) :=
      Submodule.sum_mem _ fun n hn ↦ Submodule.smul_mem _ _
        (Submodule.subset_span ⟨n, (Finset.mem_filter.mp hn).2, rfl⟩)
    have hvQ_mem : vQ ∈ Q := by
      refine Submodule.sum_mem _ fun n hn ↦ ?_
      have hn_notP : b n ∉ P := (Finset.mem_filter.mp hn).2
      by_cases hnI : n ∈ I
      · exact Submodule.smul_mem _ _ ((hPQ n hnI).resolve_left hn_notP)
      · rw [hcompl v hv n hnI, zero_smul]
        exact Q.zero_mem
    have hvQ_zero : vQ = 0 := Submodule.disjoint_def.mp hdisjPQ vQ
      (by rw [eq_sub_of_add_eq' hsplit.symm]; exact sub_mem hv (hle hvP_span)) hvQ_mem
    rw [hsplit, hvQ_zero, add_zero]
    exact hvP_span
  have hdisjL := disjoint_posEigenspaceL_negEigenspaceL hchar φ
  exact ⟨hspan_of_compl_zero hdisjL hcov hpos_compl_zero,
    hspan_of_compl_zero hdisjL.symm (fun n hn ↦ (hcov n hn).symm) hneg_compl_zero⟩

/-- **Type 2 criterion for Method A (Section 3.2, line 563)**: when $I = I^+ \sqcup I^-$ is
infinite with $I^c \neq \emptyset$, and the elements $\{d_j\}_{j \in I^c}$ are linearly independent
over `F` and supported on monomials of degree $\neq 1$ in $I$ with even $I^-$-cardinality,
`methodAAut` is of type 2 (`IsType2`). -/
theorem methodAAut_isType2 (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) {I Ipos Ineg : Set ℕ+} (hunion : Ipos ∪ Ineg = I)
    (hdisj : Disjoint Ipos Ineg) (hI_inf : I.Infinite) (hIc_ne : Iᶜ.Nonempty)
    (d : ℕ+ → ExteriorAlgebra F L)
    (hd_odd : ∀ j ∈ Iᶜ, d j ∈ canonicalGrassmannGrading F L 1)
    (hd_adm : ∀ j ∈ Iᶜ, d j ∈ methodAAdmissibleSubmodule b I Ineg)
    (hd_no_lin : ∀ j ∈ Iᶜ, ∀ m : ℕ+, b.ExteriorAlgebra.repr (d j) {m} = 0)
    (hd_li : LinearIndependent F (fun j : ↥(Iᶜ) ↦ d j.1)) :
    IsType2 (methodAAut hchar b hunion hdisj d hd_odd hd_adm) := by
  have hd_ne : ∀ j ∈ Iᶜ, d j ≠ 0 := fun j hj ↦ hd_li.ne_zero ⟨j, hj⟩
  refine ⟨b, methodAAut_isAdaptedBasis hchar b hunion hdisj d hd_odd hd_adm hd_no_lin hd_li,
    ?_, ?_⟩
  · rw [methodAAut_eigenvectorIndexSet hchar b hunion hdisj d hd_odd hd_adm hd_no_lin hd_ne]
    intro huniv
    obtain ⟨j, hj⟩ := hIc_ne
    apply hj
    rw [huniv]
    trivial
  · rw [methodAAut_eigenvectorIndexSet hchar b hunion hdisj d hd_odd hd_adm hd_no_lin hd_ne]
    exact hI_inf

end MethodA

/-! ### 3. Concrete example of a type 2 automorphism (Section 3.2, Example 9, lines 550–560) -/

section ExampleType2

variable {F L : Type*} [Field F] [AddCommGroup L] [Module F L]

/-- The index set $I = I^+ = \{2, 3, 4, \dots\} = \{i \in \mathbb{N}_+ \mid i \neq 1\}$ in
Example 9 (Section 3.2, line 551). -/
@[expose] def exampleType2I : Set ℕ+ := {i : ℕ+ | i ≠ 1}

/-- The cubic monomial $d_1 = e_2 e_3 e_4$ in Example 9 (Section 3.2, line 556). -/
@[expose] noncomputable def exampleType2D (b : Module.Basis ℕ+ F L) : ExteriorAlgebra F L :=
  grassmannGen b 2 * grassmannGen b 3 * grassmannGen b 4

private lemma exampleType2_sort_234 :
    (({2, 3, 4} : Finset ℕ+).sort (· ≤ ·)) = [2, 3, 4] := by
  rw [Finset.sort_insert (r := (· ≤ ·)) (fun x hx ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> decide) (by decide),
    Finset.sort_insert (r := (· ≤ ·)) (fun x hx ↦ by
      rw [Finset.mem_singleton] at hx
      subst hx
      decide) (by decide),
    Finset.sort_singleton]

private lemma exampleType2D_eq_monomialBasis (b : Module.Basis ℕ+ F L) :
    exampleType2D b = monomialBasis b {2, 3, 4} := by
  rw [exampleType2D, monomialBasis_eq_prod_sort, exampleType2_sort_234]
  simp [mul_assoc]

private lemma exampleType2D_mem_canonical_one (b : Module.Basis ℕ+ F L) :
    exampleType2D b ∈ canonicalGrassmannGrading F L 1 := by
  rw [exampleType2D_eq_monomialBasis, canonicalGrassmannGrading_one_eq_span b]
  refine Submodule.subset_span ⟨{2, 3, 4}, ?_, rfl⟩
  have hcard : ({2, 3, 4} : Finset ℕ+).card = 3 := by decide
  rw [hcard]
  decide

private lemma exampleType2D_mem_admissible (b : Module.Basis ℕ+ F L) :
    exampleType2D b ∈ methodAAdmissibleSubmodule b exampleType2I ∅ := by
  classical
  rw [exampleType2D_eq_monomialBasis, methodAAdmissibleSubmodule]
  refine Submodule.subset_span ⟨{2, 3, 4}, ?_, ?_, rfl⟩
  · intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> intro h <;> exact absurd (congrArg PNat.val h) (by decide)
  · convert Even.zero
    rw [Finset.card_eq_zero]
    ext x
    simp

/-- **Example 9 (Section 3.2, lines 550–560)**: the involutive automorphism of `ExteriorAlgebra F L`
constructed via Method A with $I = I^+ = \{2, 3, 4, \dots\}$, $I^- = \emptyset$, $J = \{1\}$, and
$d_1 = e_2 e_3 e_4$, sending $e_1 \mapsto -e_1 + e_2 e_3 e_4$ and $e_i \mapsto e_i$ for
$i \neq 1$. -/
noncomputable def exampleType2Aut (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) :
    ExteriorAlgebra F L ≃ₐ[F] ExteriorAlgebra F L :=
  methodAAut hchar b (Set.union_empty exampleType2I) (Set.disjoint_empty _)
    (fun _ ↦ exampleType2D b) (fun _ _ ↦ exampleType2D_mem_canonical_one b)
    (fun _ _ ↦ exampleType2D_mem_admissible b)

/-- Evaluation of `exampleType2Aut` on $e_1$: $\varphi(e_1) = -e_1 + e_2 e_3 e_4$. -/
@[simp, grind =]
theorem exampleType2Aut_grassmannGen_one (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) :
    exampleType2Aut hchar b (grassmannGen b 1) =
      -grassmannGen b 1 + grassmannGen b 2 * grassmannGen b 3 * grassmannGen b 4 := by
  have h1 : (1 : ℕ+) ∈ exampleType2Iᶜ := by simp [exampleType2I]
  rw [exampleType2Aut, methodAAut_grassmannGen,
    methodAGenMap_of_mem_compl b (Set.union_empty exampleType2I) _ h1, exampleType2D]

/-- Evaluation of `exampleType2Aut` on $e_i$ for $i \neq 1$: $\varphi(e_i) = e_i$. -/
@[simp, grind =]
theorem exampleType2Aut_grassmannGen_of_ne_one (hchar : ringChar F ≠ 2)
    (b : Module.Basis ℕ+ F L) {i : ℕ+} (hi : i ≠ 1) :
    exampleType2Aut hchar b (grassmannGen b i) = grassmannGen b i := by
  rw [exampleType2Aut, methodAAut_grassmannGen, methodAGenMap_of_mem_pos b _ hi]

/-- `exampleType2Aut` has order at most `2`. -/
@[simp, grind =]
theorem exampleType2Aut_involutive (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L)
    (x : ExteriorAlgebra F L) :
    exampleType2Aut hchar b (exampleType2Aut hchar b x) = x :=
  methodAAut_involutive hchar b _ _ _ _ _ x

/-- **Erratum witness for Section 3.2, line 547 (`arXiv:2508.15628`)**: on
`ExteriorAlgebra ℚ (ℕ+ →₀ ℚ)` with `b = Finsupp.basisSingleOne` and `φ = exampleType2Aut`, the
literal element $e_1 - d_1 = e_1 - e_2 e_3 e_4$ from line 547 satisfies
$\varphi(e_1 - d_1) = -e_1 \neq -(e_1 - d_1)$ and therefore does not belong to $E_{1,\varphi}$. -/
theorem erratum_methodA_odd_span_generator :
    let b : Module.Basis ℕ+ ℚ (ℕ+ →₀ ℚ) := Finsupp.basisSingleOne
    let hchar : ringChar ℚ ≠ 2 := by norm_num
    let φ := exampleType2Aut hchar b
    let d₁ := exampleType2D b
    φ (grassmannGen b 1 - d₁) = -grassmannGen b 1 ∧
      φ (grassmannGen b 1 - d₁) ≠ -(grassmannGen b 1 - d₁) ∧
      grassmannGen b 1 - d₁ ∉ inducedZ2Grading φ 1 := by
  intro b hchar φ d₁
  have hd₁_fix : φ d₁ = d₁ :=
    methodAAut_apply_d hchar b (Set.union_empty exampleType2I) (Set.disjoint_empty _)
      (fun _ ↦ exampleType2D b) (fun _ _ ↦ exampleType2D_mem_canonical_one b)
      (fun _ _ ↦ exampleType2D_mem_admissible b) (show (1 : ℕ+) ∈ exampleType2Iᶜ by
        simp [exampleType2I])
  have hφ_sub : φ (grassmannGen b 1 - d₁) = -grassmannGen b 1 := by
    rw [map_sub, exampleType2Aut_grassmannGen_one, hd₁_fix]
    change -grassmannGen b 1 + d₁ - d₁ = -grassmannGen b 1
    rw [add_sub_cancel_right]
  have hd₁_ne : d₁ ≠ 0 := by
    dsimp only [d₁]
    rw [exampleType2D_eq_monomialBasis, monomialBasis_def]
    exact b.ExteriorAlgebra.ne_zero {2, 3, 4}
  refine ⟨hφ_sub, ?_, ?_⟩
  · rw [hφ_sub, neg_sub]
    intro heq
    have h0 : d₁ = 0 := by
      have h := congrArg (· + grassmannGen b 1) heq
      simpa [sub_add_cancel] using h.symm
    exact hd₁_ne h0
  · rw [mem_inducedZ2Grading_one_iff, hφ_sub, neg_sub]
    intro heq
    have h0 : d₁ = 0 := by
      have h := congrArg (· + grassmannGen b 1) heq
      simpa [sub_add_cancel] using h.symm
    exact hd₁_ne h0

/-- **Example 9 (Section 3.2, line 559)**: `exampleType2Aut` is of type 2 (`IsType2`). -/
theorem exampleType2Aut_isType2 (hchar : ringChar F ≠ 2) (b : Module.Basis ℕ+ F L) :
    IsType2 (exampleType2Aut hchar b) := by
  have hI_inf : exampleType2I.Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun m : ℕ ↦ Nat.succPNat (m + 1)) ?_ ?_
    · intro m₁ m₂ h
      have hval := congrArg (fun x : ℕ+ ↦ (x : ℕ)) h
      dsimp only at hval
      rw [Nat.succPNat_coe, Nat.succPNat_coe] at hval
      omega
    · intro m h1
      have hval := congrArg (fun x : ℕ+ ↦ (x : ℕ)) h1
      rw [Nat.succPNat_coe, PNat.one_coe] at hval
      omega
  have hIc_ne : exampleType2Iᶜ.Nonempty := ⟨1, by simp [exampleType2I]⟩
  have hd_no_lin :
      ∀ j ∈ exampleType2Iᶜ, ∀ m : ℕ+, b.ExteriorAlgebra.repr (exampleType2D b) {m} = 0 := by
    intro _ _ m
    rw [exampleType2D_eq_monomialBasis, monomialBasis_def, b.ExteriorAlgebra.repr_self]
    refine Finsupp.single_eq_of_ne fun heq ↦ ?_
    have hcard := congrArg Finset.card heq
    rw [Finset.card_singleton] at hcard
    have hcard3 : ({2, 3, 4} : Finset ℕ+).card = 3 := by decide
    omega
  have hd_li : LinearIndependent F (fun _ : ↥(exampleType2Iᶜ) ↦ exampleType2D b) := by
    rw [linearIndependent_iff]
    intro g hg
    ext ⟨j, hj⟩
    have hj1 : j = 1 := not_not.mp hj
    subst hj1
    have huniv : g.support ⊆ ({⟨1, hj⟩} : Finset ↥(exampleType2Iᶜ)) := by
      intro u _
      rw [Finset.mem_singleton]
      ext
      exact not_not.mp u.2
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset g huniv _ (by simp),
      Finset.sum_singleton] at hg
    rw [Finsupp.zero_apply]
    have hd_ne : exampleType2D b ≠ 0 := by
      rw [exampleType2D_eq_monomialBasis, monomialBasis_def]
      exact b.ExteriorAlgebra.ne_zero {2, 3, 4}
    exact (smul_eq_zero.mp hg).resolve_right hd_ne
  exact methodAAut_isType2 hchar b (Set.union_empty exampleType2I) (Set.disjoint_empty _)
    hI_inf hIc_ne (fun _ ↦ exampleType2D b) (fun _ _ ↦ exampleType2D_mem_canonical_one b)
    (fun _ _ ↦ exampleType2D_mem_admissible b) hd_no_lin hd_li

end ExampleType2

end Papers.arxiv_2508_15628

