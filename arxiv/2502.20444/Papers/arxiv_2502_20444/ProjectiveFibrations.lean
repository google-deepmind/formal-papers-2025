module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Cassia, Kiril Hristov, "Constant maps
   in equivariant topological strings and geometric modeling of fluxes", arXiv:2502.20444 (v4),
   https://arxiv.org/abs/2502.20444v4, DOI: https://doi.org/10.1088/1751-8121/ae22ac. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_20444.ConstantMaps

import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Projective and Product Toric Fibrations (Appendix B)

Formalizes Appendix B of Luca Cassia and Kiril Hristov, *Constant maps in equivariant topological
strings and geometric modeling of fluxes* (`arXiv:2502.20444v4`):

- **Hirzebruch surfaces $F_k$**: toric charge matrix, positive-chamber Jeffrey–Kirwan poles,
  fibered equivariant volume decomposition over $\mathbb{P}^1$, compact non-equivariant limit
  $t^1 t^2 + \frac{k}{2}(t^2)^2$, and unshifted and shifted $\lambda$-parametrizations.
- **$\mathbb{P}^1$ and $\mathbb{P}^m$ fibrations over $\mathbb{WP}^1_{a,b}$**: spindle-base
  Hirzebruch surfaces $F_k^{(a,b)}$ and general $\mathbb{P}^m$ bundles over $\mathbb{WP}^1_{a,b}$,
  their $2(m + 1)$ Jeffrey–Kirwan poles, equivariant volume factorization, and
  $\lambda$-parametrizations.
- **$\mathbb{C} \times \mathbb{P}^1$ fibrations over $\mathbb{P}^1$**: rank-2 charge matrix for a
  product fiber with compact and non-compact factors, positive-chamber Jeffrey–Kirwan poles,
  equivariant volume factorization into $\mathrm{vol}_{\mathbb{P}^1}$ and
  $\mathrm{vol}_{\mathbb{C}}$, partial specialization $\epsilon_3 = \epsilon_4 = 0$, full compact
  non-equivariant limit $\epsilon_{1,2,3,4} \to 0$, and $\lambda$-parametrizations.

## Main declarations

- **Hirzebruch surfaces**: `hirzebruchCharge`, `jkPoles_hirzebruchCharge`, `equivariantVolume_p1`,
  `equivariantVolume_hirzebruch`, `tendsto_equivariantVolume_hirzebruch`, `p1ReducedGenFun`,
  `p1ReducedGenFun_eq_genFun`, `equivariantIntersectionGenFun_hirzebruch`,
  `hirzebruchShiftedLamPlus`, `hirzebruchShiftedLamMinus`,
  `equivariantIntersectionGenFun_hirzebruch_shifted`
- **$\mathbb{P}^1$ and $\mathbb{P}^m$ over $\mathbb{WP}^1_{a,b}$**: `spindleHirzebruchCharge`,
  `jkPoles_spindleHirzebruchCharge`, `equivariantVolume_spindleHirzebruch`,
  `equivariantIntersectionGenFun_spindleHirzebruch`,
  `equivariantIntersectionGenFun_spindleHirzebruch_shifted`, `projOverSpindleCharge`,
  `jkPoles_projOverSpindleCharge`, `equivariantVolume_projOverSpindle`,
  `equivariantIntersectionGenFun_projOverSpindle`, `projOverSpindleShiftedLamPlus`,
  `projOverSpindleShiftedLamMinus`, `equivariantIntersectionGenFun_projOverSpindle_shifted`
- **$\mathbb{C} \times \mathbb{P}^1$ over $\mathbb{P}^1$**: `lineTimesP1OverP1Charge`,
  `jkPoles_lineTimesP1OverP1Charge`, `equivariantVolume_lineTimesP1OverP1`,
  `equivariantVolume_lineTimesP1OverP1_fiberZero`,
  `tendsto_equivariantVolume_lineTimesP1OverP1_compact`,
  `equivariantIntersectionGenFun_lineTimesP1OverP1`,
  `equivariantIntersectionGenFun_lineTimesP1OverP1_shifted`

## Source correspondence

- `main.tex` (`arXiv:2502.20444v4`, Appendix B,
  lines 2558–2715): Hirzebruch surfaces (`(B.1)`–`(B.9)`),
  $\mathbb{P}^1$ and $\mathbb{P}^m$ over $\mathbb{WP}^1_{a,b}$ (`(B.10)`–`(B.13)`), and
  $\mathbb{C} \times \mathbb{P}^1$ over $\mathbb{P}^1$ (`(B.14)`–`(B.19)`).

## Formalization Notes

None in Appendix B.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2502_20444

open Finset Matrix
open Filter (Eventually Tendsto)

/-! ### 0. Private Rank-Two Jeffrey–Kirwan, Projective-Bundle, and Asymptotic Helpers -/

private lemma orderIsoOfFin_pair {n : ℕ} {i j : Fin n} (hij : i < j)
    (hI : ({i, j} : Finset (Fin n)).card = 2) :
    (({i, j} : Finset (Fin n)).orderIsoOfFin hI 0).1 = i ∧
      (({i, j} : Finset (Fin n)).orderIsoOfFin hI 1).1 = j := by
  let e := ({i, j} : Finset (Fin n)).orderIsoOfFin hI
  have hlt : (e 0).1 < (e 1).1 := e.strictMono (by decide : (0 : Fin 2) < 1)
  have h0 := (mem_insert.mp (e 0).2).imp id mem_singleton.mp
  have h1 := (mem_insert.mp (e 1).2).imp id mem_singleton.mp
  change (e 0).1 = i ∧ (e 1).1 = j; rw [Fin.lt_def] at hij hlt
  simp only [Fin.ext_iff] at h0 h1 ⊢; omega

private lemma poleSubmatrix_pair_apply {n : ℕ} (Q : Matrix (Fin 2) (Fin n) ℝ) {i j : Fin n}
    (hij : i < j) (hI : ({i, j} : Finset (Fin n)).card = 2) (a : Fin 2) :
    poleSubmatrix Q {i, j} hI a 0 = Q a i ∧ poleSubmatrix Q {i, j} hI a 1 = Q a j := by
  obtain ⟨h0, h1⟩ := orderIsoOfFin_pair hij hI
  exact ⟨by rw [poleSubmatrix_apply, h0], by rw [poleSubmatrix_apply, h1]⟩

private lemma det_poleSubmatrix_pair {n : ℕ} (Q : Matrix (Fin 2) (Fin n) ℝ) {i j : Fin n}
    (hij : i < j) (hI : ({i, j} : Finset (Fin n)).card = 2) :
    (poleSubmatrix Q {i, j} hI).det = Q 0 i * Q 1 j - Q 0 j * Q 1 i := by
  obtain ⟨h00, h01⟩ := poleSubmatrix_pair_apply Q hij hI 0
  obtain ⟨h10, h11⟩ := poleSubmatrix_pair_apply Q hij hI 1
  rw [Matrix.det_fin_two, h00, h01, h10, h11]

private lemma inv_mulVec_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ} (hdet : A.det ≠ 0)
    (u : Fin 2 → ℝ) : A⁻¹.mulVec u =
      ![(A 1 1 * u 0 - A 0 1 * u 1) / A.det, (-A 1 0 * u 0 + A 0 0 * u 1) / A.det] := by
  let w : Fin 2 → ℝ := ![(A 1 1 * u 0 - A 0 1 * u 1) / A.det, (-A 1 0 * u 0 + A 0 0 * u 1) / A.det]
  have hw : u = A.mulVec w := by
    refine funext_iff.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
      (simp only [w, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one]; field_simp [hdet]; rw [Matrix.det_fin_two]; ring)
  calc A⁻¹.mulVec u = (A⁻¹ * A).mulVec w := by rw [hw, Matrix.mulVec_mulVec]
    _ = w := by rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]

private lemma isJKPole_pair_iff {n : ℕ} (Q : Matrix (Fin 2) (Fin n) ℝ) (η : Fin 2 → ℝ)
    {i j : Fin n} (hij : i < j) : IsJKPole Q η {i, j} ↔ (Q 0 i * Q 1 j - Q 0 j * Q 1 i) ≠ 0 ∧
      0 < (Q 1 j * η 0 - Q 0 j * η 1) / (Q 0 i * Q 1 j - Q 0 j * Q 1 i) ∧
      0 < (-Q 1 i * η 0 + Q 0 i * η 1) / (Q 0 i * Q 1 j - Q 0 j * Q 1 i) := by
  have hI : ({i, j} : Finset (Fin n)).card = 2 := card_pair hij.ne
  obtain ⟨h00, h01⟩ := poleSubmatrix_pair_apply Q hij hI 0
  obtain ⟨h10, h11⟩ := poleSubmatrix_pair_apply Q hij hI 1
  have hdet_eq := det_poleSubmatrix_pair Q hij hI
  rw [isJKPole_iff]; refine ⟨fun ⟨hI', hdet, hpos⟩ ↦ ?_, fun ⟨hd, hp0, hp1⟩ ↦ ?_⟩
  · obtain rfl : hI' = hI := Subsingleton.elim _ _; have hmv := inv_mulVec_fin_two hdet η
    have p0 := hpos 0; have p1 := hpos 1
    rw [hmv, Matrix.cons_val_zero, h11, h01, hdet_eq] at p0
    rw [hmv, Matrix.cons_val_one, h10, h00, hdet_eq] at p1; exact ⟨hdet_eq ▸ hdet, p0, p1⟩
  · have hdet : (poleSubmatrix Q {i, j} hI).det ≠ 0 := hdet_eq.symm ▸ hd
    refine ⟨hI, hdet, ?_⟩; rw [inv_mulVec_fin_two hdet η, Fin.forall_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, h00, h01, h10, h11, hdet_eq]; exact ⟨hp0, hp1⟩

private lemma mem_jkPoles_rank_two_iff {n : ℕ} (Q : Matrix (Fin 2) (Fin n) ℝ) (η : Fin 2 → ℝ)
    (I : Finset (Fin n)) :
    I ∈ jkPoles Q η ↔ ∃ i j : Fin n, i < j ∧ I = {i, j} ∧ IsJKPole Q η {i, j} := by
  rw [mem_jkPoles_iff]; refine ⟨fun h ↦ ?_, fun ⟨_, _, _, hI, h⟩ ↦ hI ▸ h⟩
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp h.1
  exact (lt_or_gt_of_ne hab).elim (fun hlt ↦ ⟨a, b, hlt, rfl, h⟩)
    (fun hgt ↦ ⟨b, a, hgt, pair_comm a b, pair_comm a b ▸ h⟩)

private lemma poleResidueTerm_upper_pair {n : ℕ} (Q : Matrix (Fin 2) (Fin n) ℝ) {i j : Fin n}
    (hij : i < j) (hw : 0 < Q 0 i) (h1i : Q 1 i = 0) (h1j : Q 1 j = 1)
    (f : (Fin 2 → ℝ) → ℝ) (ε : Fin n → ℝ) : poleResidueTerm Q {i, j} f ε =
      f ![-ε i / Q 0 i, -(ε j - Q 0 j / Q 0 i * ε i)] /
        (Q 0 i * ∏ u ∈ univ \ {i, j},
          (ε u - ε i / Q 0 i * Q 0 u - (ε j - Q 0 j / Q 0 i * ε i) * Q 1 u)) := by
  have hI : ({i, j} : Finset (Fin n)).card = 2 := card_pair hij.ne
  obtain ⟨hi, hj⟩ := orderIsoOfFin_pair hij hI
  obtain ⟨h00, h01⟩ := poleSubmatrix_pair_apply Q hij hI 0
  obtain ⟨h10, h11⟩ := poleSubmatrix_pair_apply Q hij hI 1
  have hdet : (poleSubmatrix Q {i, j} hI).det = Q 0 i := by
    rw [det_poleSubmatrix_pair Q hij hI, h1i, h1j]; ring
  have hdetT : (poleSubmatrix Q {i, j} hI)ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, hdet]; exact hw.ne'
  have hpt : polePoint Q {i, j} hI ε = ![-ε i / Q 0 i, -(ε j - Q 0 j / Q 0 i * ε i)] := by
    rw [polePoint_def, show (fun b : Fin 2 ↦ ε (({i, j} : Finset _).orderIsoOfFin hI b).1) =
        ![ε i, ε j] from funext_iff.mpr <| Fin.forall_fin_two.mpr ⟨by simp [hi], by simp [hj]⟩,
      inv_mulVec_fin_two hdetT]
    refine funext_iff.mpr <| Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;>
      (simp only [Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.transpose_apply,
        Matrix.det_transpose, hdet, h00, h01, h10, h11, h1i, h1j]; field_simp [hw.ne']; ring)
  rw [poleResidueTerm_of_card_eq Q hI f ε, hdet, abs_of_pos hw, hpt]
  congr 2; exact prod_congr rfl fun u _ ↦ by
    simp only [equivChernRoot_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

private lemma equivariantVolume_projFiber (m : ℕ) (t0 : ℝ) (ε : Fin (m + 1) → ℝ) :
    equivariantVolume (Matrix.of fun _ : Fin 1 ↦ fun _ : Fin (m + 1) ↦ (1 : ℝ)) ![1] ![t0] ε =
      ∑ i : Fin (m + 1), Real.exp (-ε i * t0) / ∏ j ∈ univ.erase i, (ε j - ε i) := by
  let Qm : Matrix (Fin 1) (Fin (m + 1)) ℝ := Matrix.of fun _ _ ↦ 1
  have hpoles : jkPoles Qm ![1] = univ.image singleton := by
    ext I; rw [mem_jkPoles_rank_one_pos Qm (by norm_num : (0 : ℝ) < (![1] : Fin 1 → ℝ) 0),
      mem_image]; simp [Qm, eq_comm]
  rw [equivariantVolume_def, jkResidue_def, hpoles,
    sum_image fun _ _ _ _ h ↦ singleton_injective h]
  exact sum_congr rfl fun i _ ↦ by rw [poleResidueTerm_rank_one Qm i (by simp [Qm])]; simp [Qm]

private lemma equivariantVolume_complexOne (x : ℝ) :
    equivariantVolume (complexSpaceCharge 1) ![] ![] ![x] = 1 / x := by
  rw [equivariantVolume_def, jkResidue_rank_zero]; simp [one_div]

private lemma equivariantIntersectionGenFun_complexOne (l x : ℝ) :
    equivariantIntersectionGenFun (complexSpaceCharge 1) ![] ![l] ![x] =
      Real.exp (x * l) / x := by
  rw [equivariantIntersectionGenFun_def, jkResidue_rank_zero]; simp [equivChernRoot_def]

private def projSpindleMat {m : ℕ} (a b k : ℝ) : Matrix (Fin 2) (Fin (2 + (m + 1))) ℝ :=
  Matrix.of ![Fin.addCases ![a, b] (fun i ↦ if i = Fin.last m then -k else 0),
    Fin.addCases ![0, 0] (fun _ ↦ 1)]

private lemma jkPoles_projSpindleMat {m : ℕ} {a b k : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hk : 0 ≤ k) {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1) :
    jkPoles (projSpindleMat (m := m) a b k) η =
      (univ.image fun i : Fin (m + 1) ↦ {Fin.castAdd (m + 1) 0, Fin.natAdd 2 i}) ∪
        (univ.image fun i : Fin (m + 1) ↦ {Fin.castAdd (m + 1) 1, Fin.natAdd 2 i}) := by
  let Q := projSpindleMat (m := m) a b k
  have h1c (p : Fin 2) : Q 1 (Fin.castAdd (m + 1) p) = 0 := by fin_cases p <;> rfl
  have h1n (i : Fin (m + 1)) : Q 1 (Fin.natAdd 2 i) = 1 := by simp [Q, projSpindleMat]
  ext I; rw [mem_union, mem_image, mem_image]; refine ⟨fun hI ↦ ?_, fun hI ↦ ?_⟩
  · obtain ⟨u, v, huv, rfl, hJK⟩ := (mem_jkPoles_rank_two_iff Q η I).mp hI
    induction u using Fin.addCases with
    | left p =>
      induction v using Fin.addCases with
      | left q => rw [isJKPole_pair_iff Q η huv] at hJK; exact absurd (by simp [h1c]) hJK.1
      | right i => fin_cases p; exacts [Or.inl ⟨i, mem_univ i, rfl⟩, Or.inr ⟨i, mem_univ i, rfl⟩]
    | right i =>
      induction v using Fin.addCases with
      | left p =>
        exfalso; rw [Fin.lt_def] at huv; simp only [Fin.val_natAdd, Fin.val_castAdd] at huv
        have := p.isLt; omega
      | right j =>
        exfalso; rw [isJKPole_pair_iff Q η huv] at hJK; rcases hJK with ⟨hd, _, hp1⟩
        have hij : i ≠ Fin.last m := by
          rw [Fin.lt_def] at huv; simp only [Fin.val_natAdd] at huv
          have := j.isLt; intro heq; rw [heq, Fin.val_last] at huv; omega
        have hq0u : Q 0 (Fin.natAdd 2 i) = 0 := by simp [Q, projSpindleMat, hij]
        have hq0v : Q 0 (Fin.natAdd 2 j) ≤ 0 := by
          simp only [Q, projSpindleMat, Matrix.of_apply, Matrix.cons_val_zero, Fin.addCases_right]
          split_ifs <;> linarith
        have hdet : Q 0 (Fin.natAdd 2 i) * Q 1 (Fin.natAdd 2 j) -
            Q 0 (Fin.natAdd 2 j) * Q 1 (Fin.natAdd 2 i) = -Q 0 (Fin.natAdd 2 j) := by
          rw [hq0u, h1n, h1n]; ring
        have hnum : -Q 1 (Fin.natAdd 2 i) * η 0 + Q 0 (Fin.natAdd 2 i) * η 1 = -η 0 := by
          rw [hq0u, h1n]; ring
        rw [hdet] at hd hp1; rw [hnum] at hp1
        exact absurd hp1 (not_lt.mpr (div_neg_of_neg_of_pos (by linarith)
          (lt_of_le_of_ne (by linarith) hd.symm)).le)
  · have hpair (p : Fin 2) (hp : 0 < (![a, b] : Fin 2 → ℝ) p) (i : Fin (m + 1)) :
        {Fin.castAdd (m + 1) p, Fin.natAdd 2 i} ∈ jkPoles Q η := by
      have hlt : Fin.castAdd (m + 1) p < Fin.natAdd 2 i := by
        rw [Fin.lt_def]; simp only [Fin.val_castAdd, Fin.val_natAdd]; have := p.isLt; omega
      have hqi : Q 0 (Fin.natAdd 2 i) ≤ 0 := by
        simp only [Q, projSpindleMat, Matrix.of_apply, Matrix.cons_val_zero, Fin.addCases_right]
        split_ifs <;> linarith
      refine mem_jkPoles_iff.mpr ((isJKPole_pair_iff Q η hlt).mpr ?_)
      have h0p : Q 0 (Fin.castAdd (m + 1) p) = (![a, b] : Fin 2 → ℝ) p := by
        simp [Q, projSpindleMat]
      rw [h0p, h1c, h1n]
      simp only [mul_one, mul_zero, sub_zero, neg_zero, zero_mul, zero_add]
      exact ⟨hp.ne', div_pos (by nlinarith) hp, div_pos (mul_pos hp hη₁) hp⟩
    rcases hI with ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
    · exact hpair 0 (by simpa using ha) i
    · exact hpair 1 (by simpa using hb) i

private lemma sdiff_projOverSpindle_pole {m : ℕ} (p p' : Fin 2) (hp : p ≠ p')
    (i : Fin (m + 1)) :
    (univ : Finset (Fin (2 + (m + 1)))) \ {Fin.castAdd (m + 1) p, Fin.natAdd 2 i} =
      insert (Fin.castAdd (m + 1) p') ((univ.erase i).image (Fin.natAdd 2)) := by
  ext u; induction u using Fin.addCases with
  | left q =>
    have h1 : ∀ j : Fin (m + 1), Fin.castAdd (m + 1) q ≠ Fin.natAdd 2 j := fun j h ↦ by
      have := Fin.ext_iff.mp h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      have := q.isLt; omega
    have h1' : ∀ j : Fin (m + 1), Fin.natAdd 2 j ≠ Fin.castAdd (m + 1) q := fun j ↦ (h1 j).symm
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, mem_image, mem_erase,
      Fin.castAdd_inj, h1, h1', or_false, and_false, exists_false]
    fin_cases p <;> fin_cases p' <;> fin_cases q <;> simp_all
  | right j =>
    have h2 : ∀ q : Fin 2, Fin.natAdd 2 j ≠ Fin.castAdd (m + 1) q := fun q h ↦ by
      have := Fin.ext_iff.mp h; simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      have := q.isLt; omega
    simp [h2, Fin.natAdd_inj]

private lemma equivariantVolume_projSpindleMat {m : ℕ} {a b k : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hk : 0 ≤ k) {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1) (t : Fin 2 → ℝ)
    (εa εb : ℝ) (ε : Fin (m + 1) → ℝ) :
    equivariantVolume (projSpindleMat (m := m) a b k) η t (Fin.addCases ![εa, εb] ε) =
      Real.exp (-εa * t 0 / a) / (a * εb - b * εa) *
          equivariantVolume (Matrix.of fun _ _ ↦ (1 : ℝ)) ![1] ![t 1]
            (fun i ↦ ε i + if i = Fin.last m then k / a * εa else 0) +
        Real.exp (-εb * t 0 / b) / (b * εa - a * εb) *
          equivariantVolume (Matrix.of fun _ _ ↦ (1 : ℝ)) ![1] ![t 1]
            (fun i ↦ ε i + if i = Fin.last m then k / b * εb else 0) := by
  let Q := projSpindleMat (m := m) a b k
  let εTot : Fin (2 + (m + 1)) → ℝ := Fin.addCases ![εa, εb] ε
  let S (p : Fin 2) : Finset (Finset (Fin (2 + (m + 1)))) :=
    univ.image fun i : Fin (m + 1) ↦ {Fin.castAdd (m + 1) p, Fin.natAdd 2 i}
  have h1c (p : Fin 2) : Q 1 (Fin.castAdd (m + 1) p) = 0 := by fin_cases p <;> rfl
  have h1n (i : Fin (m + 1)) : Q 1 (Fin.natAdd 2 i) = 1 := by simp [Q, projSpindleMat]
  have hdisj : Disjoint (S 0) (S 1) := by
    rw [disjoint_left]; intro I h0 h1
    obtain ⟨i, _, rfl⟩ := mem_image.mp h0; obtain ⟨j, _, heq⟩ := mem_image.mp h1
    have hmem : Fin.castAdd (m + 1) 0 ∈ ({Fin.castAdd (m + 1) 1, Fin.natAdd 2 j} : Finset _) :=
      heq ▸ mem_insert_self _ _
    simp only [mem_insert, mem_singleton, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at hmem
    omega
  have hinj (p : Fin 2) :
      Set.InjOn (fun i : Fin (m + 1) ↦ ({Fin.castAdd (m + 1) p, Fin.natAdd 2 i} : Finset _))
        (univ : Finset (Fin (m + 1))) := by
    intro i _ j _ heq; dsimp only at heq
    have hmem : Fin.natAdd 2 i ∈ ({Fin.castAdd (m + 1) p, Fin.natAdd 2 j} : Finset _) := by
      rw [← heq]; simp
    simp only [mem_insert, mem_singleton, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at hmem
    have := p.isLt; exact Fin.ext (by omega)
  have hbranch (p p' : Fin 2) (hpp : p ≠ p') (hp : 0 < (![a, b] : Fin 2 → ℝ) p) :
      (∑ I ∈ S p, poleResidueTerm Q I (fun φ ↦ Real.exp (∑ c : Fin 2, φ c * t c)) εTot) =
        Real.exp (-(![εa, εb] p) * t 0 / (![a, b] p)) /
          ((![a, b] p) * (![εa, εb] p') - (![a, b] p') * (![εa, εb] p)) *
          equivariantVolume (Matrix.of fun _ _ ↦ (1 : ℝ)) ![1] ![t 1]
            (fun i ↦ ε i + if i = Fin.last m then k / (![a, b] p) * (![εa, εb] p) else 0) := by
    let eShift : Fin (m + 1) → ℝ :=
      fun i ↦ ε i + if i = Fin.last m then k / (![a, b] p) * (![εa, εb] p) else 0
    have heShift (j : Fin (m + 1)) :
        ε j - Q 0 (Fin.natAdd 2 j) / (![a, b] p) * (![εa, εb] p) = eShift j := by
      simp only [Q, projSpindleMat, Matrix.of_apply, Matrix.cons_val_zero, Fin.addCases_right,
        eShift]; split_ifs <;> ring
    have heShift' (j : Fin (m + 1)) :
        ε j - (![εa, εb] p) / (![a, b] p) * Q 0 (Fin.natAdd 2 j) = eShift j := by
      simp only [Q, projSpindleMat, Matrix.of_apply, Matrix.cons_val_zero, Fin.addCases_right,
        eShift]; split_ifs <;> ring
    rw [equivariantVolume_projFiber m (t 1) eShift, Finset.mul_sum, sum_image (hinj p)]
    refine sum_congr rfl fun i _ ↦ ?_
    have hlt : Fin.castAdd (m + 1) p < Fin.natAdd 2 i := by
      rw [Fin.lt_def]; simp only [Fin.val_castAdd, Fin.val_natAdd]; have := p.isLt; omega
    have hnotmem : Fin.castAdd (m + 1) p' ∉ (univ.erase i).image (Fin.natAdd 2) := by
      rw [mem_image]; rintro ⟨j, _, hj⟩; have := Fin.ext_iff.mp hj
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this; have := p'.isLt; omega
    rw [poleResidueTerm_upper_pair Q hlt (by simpa [Q, projSpindleMat] using hp) (h1c p) (h1n i),
      sdiff_projOverSpindle_pole p p' hpp i, prod_insert hnotmem,
      prod_image fun x _ y _ hxy ↦ Fin.natAdd_injective _ _ hxy]
    have h0p (q : Fin 2) : Q 0 (Fin.castAdd (m + 1) q) = (![a, b] : Fin 2 → ℝ) q := by
      simp [Q, projSpindleMat]
    simp only [εTot, h0p, h1c, h1n, Fin.addCases_left, Fin.addCases_right, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero, mul_one, heShift, heShift']
    rw [div_mul_div_comm, ← Real.exp_add]
    exact congrArg₂ (· / ·) (congrArg Real.exp (by ring))
      (by rw [← mul_assoc]; congr 1; field_simp [hp.ne'])
  rw [equivariantVolume_def, jkResidue_def, jkPoles_projSpindleMat ha hb hk hη₀ hη₁,
    sum_union hdisj, hbranch 0 1 (by decide) (by simpa using ha),
    hbranch 1 0 (by decide) (by simpa using hb)]; rfl

private lemma genFun_projSpindleMat {m : ℕ} {a b k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 ≤ k)
    {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1) (lamA lamB : ℝ)
    (lam : Fin (m + 1) → ℝ) (εa εb : ℝ) (ε : Fin (m + 1) → ℝ) :
    equivariantIntersectionGenFun (projSpindleMat (m := m) a b k) η
        (Fin.addCases ![lamA, lamB] lam) (Fin.addCases ![εa, εb] ε) =
      Real.exp ((a * εb - b * εa) / a * lamB) / (a * εb - b * εa) *
          equivariantIntersectionGenFun (Matrix.of fun _ _ ↦ (1 : ℝ)) ![1] lam
            (fun i ↦ ε i + if i = Fin.last m then k / a * εa else 0) -
        Real.exp (-(a * εb - b * εa) / b * lamA) / (a * εb - b * εa) *
          equivariantIntersectionGenFun (Matrix.of fun _ _ ↦ (1 : ℝ)) ![1] lam
            (fun i ↦ ε i + if i = Fin.last m then k / b * εb else 0) := by
  let Qm : Matrix (Fin 1) (Fin (m + 1)) ℝ := Matrix.of fun _ _ ↦ 1
  let ePlus : Fin (m + 1) → ℝ := fun i ↦ ε i + if i = Fin.last m then k / a * εa else 0
  let eMinus : Fin (m + 1) → ℝ := fun i ↦ ε i + if i = Fin.last m then k / b * εb else 0
  rw [← exp_dot_equivariantVolume_eq_genFun]
  have ht : (fun c : Fin 2 ↦ ∑ u : Fin (2 + (m + 1)),
        projSpindleMat (m := m) a b k c u * Fin.addCases ![lamA, lamB] lam u) =
      ![a * lamA + b * lamB - k * lam (Fin.last m), ∑ i : Fin (m + 1), lam i] := by
    refine funext_iff.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · rw [Fin.sum_univ_add, Fin.sum_univ_two]
      simp only [projSpindleMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.addCases_left, Fin.addCases_right, ite_mul, zero_mul, sum_ite_eq', mem_univ,
        ↓reduceIte]; ring
    · rw [Fin.sum_univ_add, Fin.sum_univ_two]; simp [projSpindleMat]
  have hdot : (∑ u : Fin (2 + (m + 1)),
        Fin.addCases ![εa, εb] ε u * Fin.addCases ![lamA, lamB] lam u) =
      εa * lamA + εb * lamB + ∑ i : Fin (m + 1), ε i * lam i := by
    rw [Fin.sum_univ_add, Fin.sum_univ_two]; simp [add_assoc]
  have hexp (w ep c : ℝ) (hw : w ≠ 0) (eS : Fin (m + 1) → ℝ)
      (heS : ∀ i, eS i = ε i + if i = Fin.last m then k / w * ep else 0)
      (hc : εa * lamA + εb * lamB - ep * (a * lamA + b * lamB) / w = c) :
      Real.exp (εa * lamA + εb * lamB + ∑ i, ε i * lam i) *
        Real.exp (-ep * (a * lamA + b * lamB - k * lam (Fin.last m)) / w) =
        Real.exp c * Real.exp (∑ i, eS i * lam i) := by
    have hs : (∑ i, eS i * lam i) = (∑ i, ε i * lam i) + k / w * ep * lam (Fin.last m) := by
      simp [heS, add_mul, sum_add_distrib, ite_mul]
    rw [← Real.exp_add, ← Real.exp_add, hs]
    exact congrArg Real.exp (by rw [← hc]; field_simp [hw]; ring)
  have hgen (eS : Fin (m + 1) → ℝ) :
      Real.exp (∑ i, eS i * lam i) * equivariantVolume Qm ![1] ![∑ i, lam i] eS =
        equivariantIntersectionGenFun Qm ![1] lam eS := by
    rw [← exp_dot_equivariantVolume_eq_genFun Qm ![1] lam eS]
    congr 2; ext c; rcases Fin.eq_zero c with rfl; simp [Qm]
  rw [ht, hdot, equivariantVolume_projSpindleMat ha hb hk hη₀ hη₁]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  change Real.exp (εa * lamA + εb * lamB + ∑ i, ε i * lam i) *
      (Real.exp (-εa * (a * lamA + b * lamB - k * lam (Fin.last m)) / a) / (a * εb - b * εa) *
          equivariantVolume Qm ![1] ![∑ i, lam i] ePlus +
        Real.exp (-εb * (a * lamA + b * lamB - k * lam (Fin.last m)) / b) / (b * εa - a * εb) *
          equivariantVolume Qm ![1] ![∑ i, lam i] eMinus) =
    Real.exp ((a * εb - b * εa) / a * lamB) / (a * εb - b * εa) *
        equivariantIntersectionGenFun Qm ![1] lam ePlus -
      Real.exp (-(a * εb - b * εa) / b * lamA) / (a * εb - b * εa) *
        equivariantIntersectionGenFun Qm ![1] lam eMinus
  rw [mul_add, ← hgen ePlus, ← hgen eMinus,
    show Real.exp (εa * lamA + εb * lamB + ∑ i, ε i * lam i) *
        (Real.exp (-εa * (a * lamA + b * lamB - k * lam (Fin.last m)) / a) / (a * εb - b * εa) *
          equivariantVolume Qm ![1] ![∑ i, lam i] ePlus) =
      Real.exp ((a * εb - b * εa) / a * lamB) / (a * εb - b * εa) *
        (Real.exp (∑ i, ePlus i * lam i) * equivariantVolume Qm ![1] ![∑ i, lam i] ePlus) by
      rw [← mul_assoc, mul_div_assoc',
        hexp a εa ((a * εb - b * εa) / a * lamB) ha.ne' ePlus (fun _ ↦ rfl)
          (by field_simp [ha.ne']; ring)]; ring,
    show Real.exp (εa * lamA + εb * lamB + ∑ i, ε i * lam i) *
        (Real.exp (-εb * (a * lamA + b * lamB - k * lam (Fin.last m)) / b) / (b * εa - a * εb) *
          equivariantVolume Qm ![1] ![∑ i, lam i] eMinus) =
      -(Real.exp (-(a * εb - b * εa) / b * lamA) / (a * εb - b * εa) *
        (Real.exp (∑ i, eMinus i * lam i) * equivariantVolume Qm ![1] ![∑ i, lam i] eMinus)) by
      rw [show b * εa - a * εb = -(a * εb - b * εa) by ring, div_neg, ← mul_assoc, mul_neg,
        mul_div_assoc', hexp b εb (-(a * εb - b * εa) / b * lamA) hb.ne' eMinus (fun _ ↦ rfl)
          (by field_simp [hb.ne']; ring)]; ring, ← sub_eq_add_neg]

private lemma tendsto_exp_mul_sub_sum_div_pow (u : ℝ) (n : ℕ) :
    Tendsto (fun s : ℝ ↦ (Real.exp (s * u) -
      ∑ m ∈ range (n + 1), (s * u) ^ m / (m.factorial : ℝ)) / s ^ n) (nhds 0) (nhds 0) := by
  rcases eq_or_ne u 0 with rfl | hu
  · refine tendsto_const_nhds.congr fun s ↦ ?_; rw [mul_zero, Real.exp_zero, sum_range_succ']; simp
  · have hlin : Tendsto (fun s : ℝ ↦ s * u) (nhds 0) (nhds 0) := by
      simpa using (Filter.tendsto_id (x := nhds (0 : ℝ))).mul_const u
    have hmul := ((Real.exp_sub_sum_range_succ_isLittleO_pow n).comp_tendsto
      hlin).tendsto_div_nhds_zero.mul_const (u ^ n)
    rw [zero_mul] at hmul; refine hmul.congr fun s ↦ ?_; dsimp only [Function.comp_def]
    rw [mul_pow, div_mul_eq_div_div, div_mul_cancel₀ _ (pow_ne_zero n hu)]

private lemma tendsto_p1_rem (u₀ u₁ ν L : ℝ) (n : ℕ) :
    Tendsto (fun s : ℝ ↦ ν⁻¹ * ((Real.exp (s * u₀) -
      ∑ m ∈ range (n + 1), (s * u₀) ^ m / (m.factorial : ℝ)) / s ^ n -
      (Real.exp (s * u₁) - ∑ m ∈ range (n + 1), (s * u₁) ^ m / (m.factorial : ℝ)) / s ^ n) + L)
      (nhdsWithin 0 {0}ᶜ) (nhds L) := by
  simpa using ((((tendsto_exp_mul_sub_sum_div_pow u₀ n).sub
    (tendsto_exp_mul_sub_sum_div_pow u₁ n)).const_mul _).add_const L).mono_left nhdsWithin_le_nhds

/-! ### 1. Hirzebruch Surfaces $F_k$ (`main.tex` lines 2562–2612) -/

/-- Toric charge matrix $Q = \begin{pmatrix} 1 & 1 & 0 & -k \\ 0 & 0 & 1 & 1 \end{pmatrix}$ of the
$k$-th Hirzebruch surface $F_k$ (`main.tex` line 2566). -/
def hirzebruchCharge (k : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![1, 1, 0, -k], ![0, 0, 1, 1]]

theorem hirzebruchCharge_def (k : ℝ) :
    hirzebruchCharge k = Matrix.of ![![1, 1, 0, -k], ![0, 0, 1, 1]] := rfl

private lemma projSpindleMat_one_eq (a b k : ℝ) :
    projSpindleMat (m := 1) a b k = Matrix.of ![![a, b, 0, -k], ![0, 0, 1, 1]] := by
  ext r c; fin_cases r <;> fin_cases c <;> rfl

private lemma ones_one_eq_spindleCharge :
    (Matrix.of fun _ : Fin 1 ↦ fun _ : Fin (1 + 1) ↦ (1 : ℝ)) = spindleCharge 1 1 := by
  ext r c; fin_cases r; fin_cases c <;> rfl

private lemma fin4_addCases (v : Fin 4 → ℝ) :
    (fun i : Fin (2 + (1 + 1)) ↦ Fin.addCases ![v 0, v 1] ![v 2, v 3] i) = v := by
  ext c; fin_cases c <;> rfl

private lemma fin2_last_shift (e2 e3 δ : ℝ) :
    (fun i : Fin 2 ↦ ![e2, e3] i + if i = Fin.last 1 then δ else 0) = ![e2, e3 + δ] := by
  ext i; fin_cases i <;> simp

/-- Positive-chamber Jeffrey–Kirwan poles of `hirzebruchCharge k` (`main.tex` line 2582). -/
theorem jkPoles_hirzebruchCharge {k : ℝ} (hk : 0 ≤ k) {η : Fin 2 → ℝ}
    (hη₀ : 0 < η 0) (hη₁ : 0 < η 1) :
    jkPoles (hirzebruchCharge k) η = {{0, 2}, {0, 3}, {1, 2}, {1, 3}} := by
  rw [hirzebruchCharge_def, ← projSpindleMat_one_eq,
    jkPoles_projSpindleMat zero_lt_one zero_lt_one hk hη₀ hη₁]; decide

/-- Equivariant symplectic volume of $\mathbb{P}^1 = \mathbb{WP}^1_{1,1}$ in the positive chamber
$\eta_0 > 0$ (`main.tex` line 2576). -/
theorem equivariantVolume_p1 {η : Fin 1 → ℝ} (hη : 0 < η 0) (t : Fin 1 → ℝ) (ε : Fin 2 → ℝ) :
    equivariantVolume (spindleCharge 1 1) η t ε =
      Real.exp (-ε 0 * t 0) / (ε 1 - ε 0) + Real.exp (-ε 1 * t 0) / (ε 0 - ε 1) := by
  have hpoles : jkPoles (spindleCharge 1 1) η = {{0}, {1}} := by
    ext I; rw [mem_jkPoles_rank_one_pos (spindleCharge 1 1) hη, Fin.exists_fin_two]; simp
  rw [equivariantVolume_def, jkResidue_def, hpoles,
    sum_pair (by decide : ({0} : Finset (Fin 2)) ≠ {1}),
    poleResidueTerm_rank_one (spindleCharge 1 1) 0 (by simp),
    poleResidueTerm_rank_one (spindleCharge 1 1) 1 (by simp),
    show (univ : Finset (Fin 2)).erase 0 = {1} by decide,
    show (univ : Finset (Fin 2)).erase 1 = {0} by decide]; simp

/-- Fibered decomposition of the equivariant volume of the Hirzebruch surface $F_k$ for $k \ge 0$
and $\eta_0, \eta_1 > 0$ (`main.tex` lines 2582–2584). -/
theorem equivariantVolume_hirzebruch {k : ℝ} (hk : 0 ≤ k) {η : Fin 2 → ℝ}
    (hη₀ : 0 < η 0) (hη₁ : 0 < η 1) (t : Fin 2 → ℝ) (ε : Fin 4 → ℝ) :
    equivariantVolume (hirzebruchCharge k) η t ε =
      Real.exp (-ε 0 * t 0) / (ε 1 - ε 0) *
          equivariantVolume (spindleCharge 1 1) ![1] ![t 1] ![ε 2, ε 3 + k * ε 0] +
        Real.exp (-ε 1 * t 0) / (ε 0 - ε 1) *
          equivariantVolume (spindleCharge 1 1) ![1] ![t 1] ![ε 2, ε 3 + k * ε 1] := by
  have h := equivariantVolume_projSpindleMat (m := 1) zero_lt_one zero_lt_one hk hη₀ hη₁ t
    (ε 0) (ε 1) ![ε 2, ε 3]
  simpa only [projSpindleMat_one_eq, ← hirzebruchCharge_def, fin4_addCases,
    ones_one_eq_spindleCharge, fin2_last_shift, div_one, one_mul] using h

private lemma tendsto_twisted_p1_fibration_limit (t1 t2 k p ε1 ε2 ε3 ε4 ε5 : ℝ)
    (h12 : ε1 ≠ ε2) (h34_1 : ε3 ≠ ε4 + k * ε1) (h34_2 : ε3 ≠ ε4 + k * ε2) (h5 : ε5 ≠ 0) :
    Tendsto (fun s : ℝ ↦
        Real.exp (-(s * ε1) * t1) / (s * ε2 - s * ε1) *
          equivariantVolume (spindleCharge 1 1) ![1] ![t2] ![s * ε3, s * (ε4 + k * ε1)] *
          (1 / (ε5 + p * (s * ε1))) +
        Real.exp (-(s * ε2) * t1) / (s * ε1 - s * ε2) *
          equivariantVolume (spindleCharge 1 1) ![1] ![t2] ![s * ε3, s * (ε4 + k * ε2)] *
          (1 / (ε5 + p * (s * ε2))))
      (nhdsWithin 0 {0}ᶜ) (nhds (p * t2 / ε5 ^ 2 + t2 * (2 * t1 + k * t2) / (2 * ε5))) := by
  have hbranch (x : ℝ) (hx : ε3 ≠ ε4 + k * x) :
      Tendsto (fun s : ℝ ↦ (Real.exp (-(s * x) * t1) / (ε5 + p * (s * x)) *
          equivariantVolume (spindleCharge 1 1) ![1] ![t2] ![s * ε3, s * (ε4 + k * x)] -
          ε5⁻¹ * t2) / s) (nhdsWithin 0 {0}ᶜ)
        (nhds (((ε5 * (-x * t1) - p * x) / ε5 ^ 2) * t2 +
          ε5⁻¹ * (-(t2 ^ 2 / 2) * (ε3 + (ε4 + k * x))))) := by
    set b := ε4 + k * x; have hba : b - ε3 ≠ 0 := sub_ne_zero.mpr hx.symm
    have hsmul (s : ℝ) : equivariantVolume (spindleCharge 1 1) ![1] ![t2] ![s * ε3, s * b] =
        (Real.exp (s * (-ε3 * t2)) - Real.exp (s * (-b * t2))) / (s * (b - ε3)) := by
      rw [equivariantVolume_p1 (by norm_num : (0 : ℝ) < (![1] : Fin 1 → ℝ) 0)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show s * b - s * ε3 = s * (b - ε3) by ring,
        show s * ε3 - s * b = -(s * (b - ε3)) by ring, div_neg,
        show -(s * ε3) * t2 = s * (-ε3 * t2) by ring, show -(s * b) * t2 = s * (-b * t2) by ring,
        ← sub_eq_add_neg, sub_div]
    have hV0 : Tendsto (fun s ↦ equivariantVolume (spindleCharge 1 1) ![1] ![t2] ![s * ε3, s * b])
        (nhdsWithin 0 {0}ᶜ) (nhds t2) :=
      (tendsto_p1_rem (-ε3 * t2) (-b * t2) (b - ε3) t2 1).congr'
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ by
          have hs0 : s ≠ 0 := Set.mem_compl_singleton_iff.mp hs; dsimp only; rw [hsmul]
          simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one,
            Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one]
          set E₀ := Real.exp (s * (-ε3 * t2)); set E₁ := Real.exp (s * (-b * t2))
          field_simp [hba, hs0]; ring))
    have hV1 : Tendsto (fun s ↦
        (equivariantVolume (spindleCharge 1 1) ![1] ![t2] ![s * ε3, s * b] - t2) / s)
        (nhdsWithin 0 {0}ᶜ) (nhds (-(t2 ^ 2 / 2) * (ε3 + b))) :=
      (tendsto_p1_rem (-ε3 * t2) (-b * t2) (b - ε3) (-(t2 ^ 2 / 2) * (ε3 + b)) 2).congr'
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ by
          have hs0 : s ≠ 0 := Set.mem_compl_singleton_iff.mp hs; dsimp only; rw [hsmul]
          simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one,
            Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
            div_one]
          set E₀ := Real.exp (s * (-ε3 * t2)); set E₁ := Real.exp (s * (-b * t2))
          field_simp [hba, hs0]; ring))
    have hexp1 : Tendsto (fun s : ℝ ↦ (Real.exp (s * (-x * t1)) - 1) / s)
        (nhdsWithin 0 {0}ᶜ) (nhds (-x * t1)) := by
      have h := (tendsto_exp_mul_sub_sum_div_pow (-x * t1) 1).add_const (-x * t1)
      rw [zero_add] at h
      refine (h.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ ?_))
      have hs0 : s ≠ 0 := Set.mem_compl_singleton_iff.mp hs
      simp only [sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one,
        Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one]
      set E := Real.exp (s * (-x * t1)); field_simp [hs0]; ring
    have hden_cont : Tendsto (fun s : ℝ ↦ ε5 + p * (s * x)) (nhds 0) (nhds ε5) := by
      simpa using ((Filter.tendsto_id (x := nhds (0 : ℝ))).mul_const x |>.const_mul p).const_add ε5
    have hden_ne : ∀ᶠ s in nhdsWithin (0 : ℝ) {0}ᶜ, ε5 + p * (s * x) ≠ 0 :=
      (hden_cont.eventually_ne h5).filter_mono nhdsWithin_le_nhds
    have hA1 : Tendsto (fun s : ℝ ↦ (Real.exp (-(s * x) * t1) / (ε5 + p * (s * x)) - ε5⁻¹) / s)
        (nhdsWithin 0 {0}ᶜ) (nhds ((ε5 * (-x * t1) - p * x) / ε5 ^ 2)) := by
      have hrat : Tendsto (fun s : ℝ ↦ (ε5 * ((Real.exp (s * (-x * t1)) - 1) / s) - p * x) /
          (ε5 * (ε5 + p * (s * x)))) (nhdsWithin 0 {0}ᶜ)
          (nhds ((ε5 * (-x * t1) - p * x) / (ε5 * ε5))) :=
        ((hexp1.const_mul ε5).sub (tendsto_const_nhds (x := p * x))).div
          ((hden_cont.mono_left nhdsWithin_le_nhds).const_mul ε5) (mul_ne_zero h5 h5)
      rw [show ε5 * ε5 = ε5 ^ 2 by ring] at hrat
      refine hrat.congr' (hden_ne.mp (eventually_nhdsWithin_iff.mpr
        (Eventually.of_forall fun s hs hdnz ↦ ?_)))
      have hs0 : s ≠ 0 := Set.mem_compl_singleton_iff.mp hs
      have hdnz' : ε5 + s * p * x ≠ 0 := by rwa [show s * p * x = p * (s * x) by ring]
      dsimp only; rw [show -(s * x) * t1 = s * (-x * t1) by ring]
      set E := Real.exp (s * (-x * t1)); field_simp [h5, hdnz, hdnz', hs0]; ring
    refine ((hA1.mul hV0).add (hV1.const_mul ε5⁻¹)).congr'
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ ?_))
    have hs0 : s ≠ 0 := Set.mem_compl_singleton_iff.mp hs; dsimp only
    set A := Real.exp (-(s * x) * t1) / (ε5 + p * (s * x))
    set V := equivariantVolume (spindleCharge 1 1) ![1] ![t2] ![s * ε3, s * b]
    field_simp [hs0]; ring
  have h21 : ε2 - ε1 ≠ 0 := sub_ne_zero.mpr h12.symm
  have hcomb := ((hbranch ε1 h34_1).sub (hbranch ε2 h34_2)).const_mul (ε2 - ε1)⁻¹
  rw [show (ε2 - ε1)⁻¹ * ((((ε5 * (-ε1 * t1) - p * ε1) / ε5 ^ 2) * t2 +
        ε5⁻¹ * (-(t2 ^ 2 / 2) * (ε3 + (ε4 + k * ε1)))) -
      (((ε5 * (-ε2 * t1) - p * ε2) / ε5 ^ 2) * t2 +
        ε5⁻¹ * (-(t2 ^ 2 / 2) * (ε3 + (ε4 + k * ε2))))) =
      p * t2 / ε5 ^ 2 + t2 * (2 * t1 + k * t2) / (2 * ε5) by field_simp [h5, h21]; ring] at hcomb
  refine hcomb.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun s hs ↦ ?_))
  have hs0 : s ≠ 0 := Set.mem_compl_singleton_iff.mp hs; dsimp only
  set V₁ := equivariantVolume (spindleCharge 1 1) ![1] ![t2] ![s * ε3, s * (ε4 + k * ε1)]
  set V₂ := equivariantVolume (spindleCharge 1 1) ![1] ![t2] ![s * ε3, s * (ε4 + k * ε2)]
  set E₁ := Real.exp (-(s * ε1) * t1); set E₂ := Real.exp (-(s * ε2) * t1)
  set D₁ := ε5 + p * (s * ε1); set D₂ := ε5 + p * (s * ε2)
  field_simp [hs0, h21]; ring

/-- Non-equivariant compact volume limit
$\lim_{s \to 0} \mathrm{vol}_{F_k}(t, s \epsilon) = t^1 t^2 + \frac{k}{2} (t^2)^2$ of the $k$-th
Hirzebruch surface (`main.tex` line 2590). -/
theorem tendsto_equivariantVolume_hirzebruch {k : ℝ} (hk : 0 ≤ k) {η : Fin 2 → ℝ}
    (hη₀ : 0 < η 0) (hη₁ : 0 < η 1) (t : Fin 2 → ℝ) {ε : Fin 4 → ℝ}
    (h01 : ε 0 ≠ ε 1) (h23_0 : ε 2 ≠ ε 3 + k * ε 0) (h23_1 : ε 2 ≠ ε 3 + k * ε 1) :
    Tendsto (fun s : ℝ ↦ equivariantVolume (hirzebruchCharge k) η t (s • ε))
      (nhdsWithin 0 {0}ᶜ) (nhds (t 0 * t 1 + k * (t 1) ^ 2 / 2)) := by
  have h := tendsto_twisted_p1_fibration_limit (t 0) (t 1) k 0 (ε 0) (ε 1) (ε 2) (ε 3) 1
    h01 h23_0 h23_1 one_ne_zero
  rw [show 0 * t 1 / (1 : ℝ) ^ 2 + t 1 * (2 * t 0 + k * t 1) / (2 * 1) =
      t 0 * t 1 + k * (t 1) ^ 2 / 2 by ring] at h
  refine h.congr fun s ↦ ?_
  rw [equivariantVolume_hirzebruch hk hη₀ hη₁]
  simp only [Pi.smul_apply, smul_eq_mul, zero_mul, add_zero, div_one, mul_one]
  rw [show s * ε 3 + k * (s * ε 0) = s * (ε 3 + k * ε 0) by ring,
    show s * ε 3 + k * (s * ε 1) = s * (ε 3 + k * ε 1) by ring]

/-- Reduced equivariant intersection generating function
$\tilde{\mathbb{V}}_{\mathbb{P}^1}(\lambda^{3,4}, \nu) =
\frac{\mathrm{e}^{\nu \lambda^4} - \mathrm{e}^{-\nu \lambda^3}}{\nu}$ of $\mathbb{P}^1$
(`main.tex` line 2596). -/
def p1ReducedGenFun (lam34 : Fin 2 → ℝ) (ν : ℝ) : ℝ :=
  (Real.exp (ν * lam34 1) - Real.exp (-ν * lam34 0)) / ν

theorem p1ReducedGenFun_def (lam34 : Fin 2 → ℝ) (ν : ℝ) :
    p1ReducedGenFun lam34 ν = (Real.exp (ν * lam34 1) - Real.exp (-ν * lam34 0)) / ν := rfl

/-- Evaluated at $\nu = \epsilon_1 - \epsilon_0$, `p1ReducedGenFun` equals
`equivariantIntersectionGenFun (spindleCharge 1 1) η lam ε` for $\eta_0 > 0$
(`main.tex` line 2596). -/
theorem p1ReducedGenFun_eq_genFun {η : Fin 1 → ℝ} (hη : 0 < η 0) (lam ε : Fin 2 → ℝ) :
    p1ReducedGenFun lam (ε 1 - ε 0) =
      equivariantIntersectionGenFun (spindleCharge 1 1) η lam ε := by
  rw [← exp_dot_equivariantVolume_eq_genFun, equivariantVolume_p1 hη, p1ReducedGenFun_def]
  simp only [Fin.sum_univ_two, spindleCharge_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    one_mul]
  rw [show ε 0 - ε 1 = -(ε 1 - ε 0) by ring, div_neg, ← sub_eq_add_neg, ← sub_div,
    mul_div_assoc', mul_sub, ← Real.exp_add, ← Real.exp_add]
  exact congrArg₂ (· / ·) (congrArg₂ (· - ·)
    (congrArg Real.exp (by ring)) (congrArg Real.exp (by ring))) rfl

private lemma exp_mul_p1ReducedGenFun_eq_shift (c : ℝ) {ν : ℝ} (hν : ν ≠ 0) (l2 l3 : ℝ) :
    Real.exp c * p1ReducedGenFun ![l2, l3] ν =
      p1ReducedGenFun ![l2 - c / ν, l3 + c / ν] ν := by
  rw [p1ReducedGenFun_def, p1ReducedGenFun_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [mul_div_assoc', mul_sub, ← Real.exp_add, ← Real.exp_add]
  exact congrArg₂ (· / ·) (congrArg₂ (· - ·)
    (congrArg Real.exp (by field_simp [hν]; ring))
    (congrArg Real.exp (by field_simp [hν]; ring))) rfl

/-- Generating function $\mathbb{V}_{F_k}(\lambda, \epsilon)$ of equivariant intersection numbers
on the Hirzebruch surface $F_k$ (`main.tex` line 2596). -/
theorem equivariantIntersectionGenFun_hirzebruch {k : ℝ} (hk : 0 ≤ k) {η : Fin 2 → ℝ}
    (hη₀ : 0 < η 0) (hη₁ : 0 < η 1) (lam ε : Fin 4 → ℝ) :
    equivariantIntersectionGenFun (hirzebruchCharge k) η lam ε =
      Real.exp (lam 1 * (ε 1 - ε 0)) / (ε 1 - ε 0) *
          p1ReducedGenFun ![lam 2, lam 3] (ε 3 - ε 2 + k * ε 0) -
        Real.exp (-lam 0 * (ε 1 - ε 0)) / (ε 1 - ε 0) *
          p1ReducedGenFun ![lam 2, lam 3] (ε 3 - ε 2 + k * ε 1) := by
  have h1 : (0 : ℝ) < (![1] : Fin 1 → ℝ) 0 := by norm_num
  have h := genFun_projSpindleMat (m := 1) zero_lt_one zero_lt_one hk hη₀ hη₁
    (lam 0) (lam 1) ![lam 2, lam 3] (ε 0) (ε 1) ![ε 2, ε 3]
  simp only [projSpindleMat_one_eq, ← hirzebruchCharge_def, fin4_addCases,
    ones_one_eq_spindleCharge, fin2_last_shift, ← p1ReducedGenFun_eq_genFun h1,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, div_one] at h
  rw [h, show ε 3 + k * ε 0 - ε 2 = ε 3 - ε 2 + k * ε 0 by ring,
    show ε 3 + k * ε 1 - ε 2 = ε 3 - ε 2 + k * ε 1 by ring,
    show (ε 1 - ε 0) * lam 1 = lam 1 * (ε 1 - ε 0) by ring,
    show -(ε 1 - ε 0) * lam 0 = -lam 0 * (ε 1 - ε 0) by ring]

/-- North-pole shifted fiber Kähler parameters
$\lambda_+^{3,4} = \lambda^{3,4} \mp \frac{\bar{\nu}}{\epsilon_+} \lambda^2$ on $F_k$
(`main.tex` line 2604). -/
def hirzebruchShiftedLamPlus (k : ℝ) (lam ε : Fin 4 → ℝ) : Fin 2 → ℝ :=
  ![lam 2 - (ε 1 - ε 0) / (ε 3 - ε 2 + k * ε 0) * lam 1,
    lam 3 + (ε 1 - ε 0) / (ε 3 - ε 2 + k * ε 0) * lam 1]

theorem hirzebruchShiftedLamPlus_def (k : ℝ) (lam ε : Fin 4 → ℝ) :
    hirzebruchShiftedLamPlus k lam ε =
      ![lam 2 - (ε 1 - ε 0) / (ε 3 - ε 2 + k * ε 0) * lam 1,
        lam 3 + (ε 1 - ε 0) / (ε 3 - ε 2 + k * ε 0) * lam 1] := rfl

/-- South-pole shifted fiber Kähler parameters
$\lambda_-^{3,4} = \lambda^{3,4} \pm \frac{\bar{\nu}}{\epsilon_-} \lambda^1$ on $F_k$
(`main.tex` line 2604). -/
def hirzebruchShiftedLamMinus (k : ℝ) (lam ε : Fin 4 → ℝ) : Fin 2 → ℝ :=
  ![lam 2 + (ε 1 - ε 0) / (ε 3 - ε 2 + k * ε 1) * lam 0,
    lam 3 - (ε 1 - ε 0) / (ε 3 - ε 2 + k * ε 1) * lam 0]

theorem hirzebruchShiftedLamMinus_def (k : ℝ) (lam ε : Fin 4 → ℝ) :
    hirzebruchShiftedLamMinus k lam ε =
      ![lam 2 + (ε 1 - ε 0) / (ε 3 - ε 2 + k * ε 1) * lam 0,
        lam 3 - (ε 1 - ε 0) / (ε 3 - ε 2 + k * ε 1) * lam 0] := rfl

/-- Difference-of-fibers formula
$\mathbb{V}_{F_k} = \bar{\nu}^{-1}(\tilde{\mathbb{V}}_{\mathbb{P}^1}(\lambda_+^{3,4}, \epsilon_+) -
\tilde{\mathbb{V}}_{\mathbb{P}^1}(\lambda_-^{3,4}, \epsilon_-))$ for the Hirzebruch surface $F_k$
on the regular fiber locus $\epsilon_+ \ne 0$, $\epsilon_- \ne 0$
(`\label{eq:MZequivolHirzebruch}`, `main.tex` lines 2599–2610). -/
theorem equivariantIntersectionGenFun_hirzebruch_shifted {k : ℝ} (hk : 0 ≤ k) {η : Fin 2 → ℝ}
    (hη₀ : 0 < η 0) (hη₁ : 0 < η 1) (lam ε : Fin 4 → ℝ)
    (hεp : ε 3 - ε 2 + k * ε 0 ≠ 0) (hεm : ε 3 - ε 2 + k * ε 1 ≠ 0) :
    equivariantIntersectionGenFun (hirzebruchCharge k) η lam ε =
      (ε 1 - ε 0)⁻¹ *
        (p1ReducedGenFun (hirzebruchShiftedLamPlus k lam ε) (ε 3 - ε 2 + k * ε 0) -
          p1ReducedGenFun (hirzebruchShiftedLamMinus k lam ε) (ε 3 - ε 2 + k * ε 1)) := by
  rw [equivariantIntersectionGenFun_hirzebruch hk hη₀ hη₁,
    show Real.exp (lam 1 * (ε 1 - ε 0)) / (ε 1 - ε 0) *
          p1ReducedGenFun ![lam 2, lam 3] (ε 3 - ε 2 + k * ε 0) -
        Real.exp (-lam 0 * (ε 1 - ε 0)) / (ε 1 - ε 0) *
          p1ReducedGenFun ![lam 2, lam 3] (ε 3 - ε 2 + k * ε 1) =
      (ε 1 - ε 0)⁻¹ *
        (Real.exp (lam 1 * (ε 1 - ε 0)) * p1ReducedGenFun ![lam 2, lam 3] (ε 3 - ε 2 + k * ε 0) -
          Real.exp (-lam 0 * (ε 1 - ε 0)) *
            p1ReducedGenFun ![lam 2, lam 3] (ε 3 - ε 2 + k * ε 1)) by ring,
    exp_mul_p1ReducedGenFun_eq_shift _ hεp, exp_mul_p1ReducedGenFun_eq_shift _ hεm,
    hirzebruchShiftedLamPlus_def, hirzebruchShiftedLamMinus_def]
  congr 1; refine congrArg₂ (· - ·) (congrArg₂ p1ReducedGenFun ?_ rfl)
    (congrArg₂ p1ReducedGenFun ?_ rfl) <;>
    (refine funext_iff.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp <;> ring)

/-! ### 2. $\mathbb{P}^1$ and $\mathbb{P}^m$ Fibrations over $\mathbb{WP}^1_{a,b}$
(`main.tex` lines 2614–2655) -/

/-- Toric charge matrix $Q = \begin{pmatrix} a & b & 0 & -k \\ 0 & 0 & 1 & 1 \end{pmatrix}$ of a
$\mathbb{P}^1$ fibration $F_k^{(a,b)}$ over $\mathbb{WP}^1_{a,b}$ (`main.tex` line 2617). -/
def spindleHirzebruchCharge (a b k : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![a, b, 0, -k], ![0, 0, 1, 1]]

theorem spindleHirzebruchCharge_def (a b k : ℝ) :
    spindleHirzebruchCharge a b k = Matrix.of ![![a, b, 0, -k], ![0, 0, 1, 1]] := rfl

@[simp, grind =]
theorem spindleHirzebruchCharge_one_one (k : ℝ) :
    spindleHirzebruchCharge 1 1 k = hirzebruchCharge k := rfl

/-- Positive-chamber Jeffrey–Kirwan poles of `spindleHirzebruchCharge a b k` (`main.tex` 2625). -/
theorem jkPoles_spindleHirzebruchCharge {a b k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 ≤ k)
    {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1) :
    jkPoles (spindleHirzebruchCharge a b k) η = {{0, 2}, {0, 3}, {1, 2}, {1, 3}} := by
  rw [spindleHirzebruchCharge_def, ← projSpindleMat_one_eq,
    jkPoles_projSpindleMat ha hb hk hη₀ hη₁]; decide

/-- Equivariant volume decomposition of $F_k^{(a,b)}$ over $\mathbb{WP}^1_{a,b}$ for $a, b > 0$,
$k \ge 0$, and $\eta_0, \eta_1 > 0$ (`main.tex` lines 2625–2629). -/
theorem equivariantVolume_spindleHirzebruch {a b k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 ≤ k)
    {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1) (t : Fin 2 → ℝ) (ε : Fin 4 → ℝ) :
    equivariantVolume (spindleHirzebruchCharge a b k) η t ε =
      Real.exp (-ε 0 * t 0 / a) / (a * ε 1 - b * ε 0) *
          equivariantVolume (spindleCharge 1 1) ![1] ![t 1] ![ε 2, ε 3 + k / a * ε 0] +
        Real.exp (-ε 1 * t 0 / b) / (b * ε 0 - a * ε 1) *
          equivariantVolume (spindleCharge 1 1) ![1] ![t 1] ![ε 2, ε 3 + k / b * ε 1] := by
  have h := equivariantVolume_projSpindleMat (m := 1) ha hb hk hη₀ hη₁ t (ε 0) (ε 1) ![ε 2, ε 3]
  simpa only [projSpindleMat_one_eq, ← spindleHirzebruchCharge_def, fin4_addCases,
    ones_one_eq_spindleCharge, fin2_last_shift] using h

/-- Unshifted $\lambda$-parametrization of $\mathbb{V}_{F_k^{(a,b)}}(\lambda, \epsilon)$
(`main.tex` line 2631). -/
theorem equivariantIntersectionGenFun_spindleHirzebruch {a b k : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hk : 0 ≤ k) {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1) (lam ε : Fin 4 → ℝ) :
    equivariantIntersectionGenFun (spindleHirzebruchCharge a b k) η lam ε =
      Real.exp ((a * ε 1 - b * ε 0) / a * lam 1) / (a * ε 1 - b * ε 0) *
          p1ReducedGenFun ![lam 2, lam 3] (ε 3 - ε 2 + k / a * ε 0) -
        Real.exp (-(a * ε 1 - b * ε 0) / b * lam 0) / (a * ε 1 - b * ε 0) *
          p1ReducedGenFun ![lam 2, lam 3] (ε 3 - ε 2 + k / b * ε 1) := by
  have h1 : (0 : ℝ) < (![1] : Fin 1 → ℝ) 0 := by norm_num
  have h := genFun_projSpindleMat (m := 1) ha hb hk hη₀ hη₁
    (lam 0) (lam 1) ![lam 2, lam 3] (ε 0) (ε 1) ![ε 2, ε 3]
  simp only [projSpindleMat_one_eq, ← spindleHirzebruchCharge_def, fin4_addCases,
    ones_one_eq_spindleCharge, fin2_last_shift, ← p1ReducedGenFun_eq_genFun h1,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [h, show ε 3 + k / a * ε 0 - ε 2 = ε 3 - ε 2 + k / a * ε 0 by ring,
    show ε 3 + k / b * ε 1 - ε 2 = ε 3 - ε 2 + k / b * ε 1 by ring]

/-- Shifted $\lambda$-parametrization of $\mathbb{V}_{F_k^{(a,b)}}(\lambda, \epsilon)$ on the
regular fiber locus $\epsilon_+ \ne 0$, $\epsilon_- \ne 0$, generalizing
`\label{eq:MZequivolHirzebruch}` (`main.tex` line 2631). -/
theorem equivariantIntersectionGenFun_spindleHirzebruch_shifted {a b k : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hk : 0 ≤ k) {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1)
    (lam ε : Fin 4 → ℝ) (hεp : ε 3 - ε 2 + k / a * ε 0 ≠ 0)
    (hεm : ε 3 - ε 2 + k / b * ε 1 ≠ 0) :
    equivariantIntersectionGenFun (spindleHirzebruchCharge a b k) η lam ε =
      (a * ε 1 - b * ε 0)⁻¹ *
        (p1ReducedGenFun
            ![lam 2 - (a * ε 1 - b * ε 0) / (a * (ε 3 - ε 2 + k / a * ε 0)) * lam 1,
              lam 3 + (a * ε 1 - b * ε 0) / (a * (ε 3 - ε 2 + k / a * ε 0)) * lam 1]
            (ε 3 - ε 2 + k / a * ε 0) -
          p1ReducedGenFun
            ![lam 2 + (a * ε 1 - b * ε 0) / (b * (ε 3 - ε 2 + k / b * ε 1)) * lam 0,
              lam 3 - (a * ε 1 - b * ε 0) / (b * (ε 3 - ε 2 + k / b * ε 1)) * lam 0]
            (ε 3 - ε 2 + k / b * ε 1)) := by
  set νbar := a * ε 1 - b * ε 0
  set ep := ε 3 - ε 2 + k / a * ε 0; set em := ε 3 - ε 2 + k / b * ε 1
  rw [equivariantIntersectionGenFun_spindleHirzebruch ha hb hk hη₀ hη₁,
    show Real.exp (νbar / a * lam 1) / νbar * p1ReducedGenFun ![lam 2, lam 3] ep -
        Real.exp (-νbar / b * lam 0) / νbar * p1ReducedGenFun ![lam 2, lam 3] em =
      νbar⁻¹ * (Real.exp (νbar / a * lam 1) * p1ReducedGenFun ![lam 2, lam 3] ep -
        Real.exp (-νbar / b * lam 0) * p1ReducedGenFun ![lam 2, lam 3] em) by ring,
    exp_mul_p1ReducedGenFun_eq_shift _ hεp, exp_mul_p1ReducedGenFun_eq_shift _ hεm]
  congr 1; refine congrArg₂ (· - ·) (congrArg₂ p1ReducedGenFun ?_ rfl)
    (congrArg₂ p1ReducedGenFun ?_ rfl) <;>
    (refine funext_iff.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
      simp [div_eq_mul_inv] <;> ring)

/-- Toric charge matrix
$Q = \begin{pmatrix} a & b & 0 & \dots & 0 & -k \\ 0 & 0 & 1 & \dots & 1 & 1 \end{pmatrix}$ of a
$\mathbb{P}^m$ fibration over $\mathbb{WP}^1_{a,b}$ (`main.tex` line 2635). -/
def projOverSpindleCharge {m : ℕ} (a b k : ℝ) : Matrix (Fin 2) (Fin (2 + (m + 1))) ℝ :=
  Matrix.of ![Fin.addCases ![a, b] (fun i ↦ if i = Fin.last m then -k else 0),
    Fin.addCases ![0, 0] (fun _ ↦ 1)]

theorem projOverSpindleCharge_def {m : ℕ} (a b k : ℝ) :
    projOverSpindleCharge (m := m) a b k =
      Matrix.of ![Fin.addCases ![a, b] (fun i ↦ if i = Fin.last m then -k else 0),
        Fin.addCases ![0, 0] (fun _ ↦ 1)] := rfl

private lemma projOverSpindleCharge_eq_projSpindleMat {m : ℕ} (a b k : ℝ) :
    projOverSpindleCharge (m := m) a b k = projSpindleMat (m := m) a b k := rfl

@[simp, grind =]
theorem projOverSpindleCharge_one_eq_spindleHirzebruchCharge (a b k : ℝ) :
    projOverSpindleCharge (m := 1) a b k = spindleHirzebruchCharge a b k := by
  rw [projOverSpindleCharge_eq_projSpindleMat, spindleHirzebruchCharge_def]
  exact projSpindleMat_one_eq a b k

/-- For $a, b > 0$, $k \ge 0$, and $\eta_0, \eta_1 > 0$, the Jeffrey–Kirwan poles of
`projOverSpindleCharge (m := m) a b k` are $\{0, 2 + i\}$ and $\{1, 2 + i\}$ for
$i \in \mathrm{Fin}(m + 1)$ (`main.tex` line 2644). -/
theorem jkPoles_projOverSpindleCharge {m : ℕ} {a b k : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hk : 0 ≤ k) {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1) :
    jkPoles (projOverSpindleCharge (m := m) a b k) η =
      (univ.image fun i : Fin (m + 1) ↦ {Fin.castAdd (m + 1) 0, Fin.natAdd 2 i}) ∪
        (univ.image fun i : Fin (m + 1) ↦ {Fin.castAdd (m + 1) 1, Fin.natAdd 2 i}) := by
  rw [projOverSpindleCharge_eq_projSpindleMat]
  exact jkPoles_projSpindleMat ha hb hk hη₀ hη₁

/-- Equivariant symplectic volume decomposition of the $\mathbb{P}^m$ fibration over
$\mathbb{WP}^1_{a,b}$ (`main.tex` lines 2648–2651). -/
theorem equivariantVolume_projOverSpindle {m : ℕ} {a b k : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hk : 0 ≤ k) {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1) (t : Fin 2 → ℝ)
    (εa εb : ℝ) (ε : Fin (m + 1) → ℝ) :
    equivariantVolume (projOverSpindleCharge (m := m) a b k) η t (Fin.addCases ![εa, εb] ε) =
      Real.exp (-εa * t 0 / a) / (a * εb - b * εa) *
          equivariantVolume (Matrix.of fun _ _ ↦ (1 : ℝ)) ![1] ![t 1]
            (fun i ↦ ε i + if i = Fin.last m then k / a * εa else 0) +
        Real.exp (-εb * t 0 / b) / (b * εa - a * εb) *
          equivariantVolume (Matrix.of fun _ _ ↦ (1 : ℝ)) ![1] ![t 1]
            (fun i ↦ ε i + if i = Fin.last m then k / b * εb else 0) := by
  rw [projOverSpindleCharge_eq_projSpindleMat]
  exact equivariantVolume_projSpindleMat ha hb hk hη₀ hη₁ t εa εb ε

/-- Unshifted $\lambda$-parametrization of the equivariant intersection generating function for
$\mathbb{P}^m$ over $\mathbb{WP}^1_{a,b}$ (`main.tex` line 2654). -/
theorem equivariantIntersectionGenFun_projOverSpindle {m : ℕ} {a b k : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hk : 0 ≤ k) {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1)
    (lamA lamB : ℝ) (lam : Fin (m + 1) → ℝ) (εa εb : ℝ) (ε : Fin (m + 1) → ℝ) :
    equivariantIntersectionGenFun (projOverSpindleCharge (m := m) a b k) η
        (Fin.addCases ![lamA, lamB] lam) (Fin.addCases ![εa, εb] ε) =
      Real.exp ((a * εb - b * εa) / a * lamB) / (a * εb - b * εa) *
          equivariantIntersectionGenFun (Matrix.of fun _ _ ↦ (1 : ℝ)) ![1] lam
            (fun i ↦ ε i + if i = Fin.last m then k / a * εa else 0) -
        Real.exp (-(a * εb - b * εa) / b * lamA) / (a * εb - b * εa) *
          equivariantIntersectionGenFun (Matrix.of fun _ _ ↦ (1 : ℝ)) ![1] lam
            (fun i ↦ ε i + if i = Fin.last m then k / b * εb else 0) := by
  rw [projOverSpindleCharge_eq_projSpindleMat]
  exact genFun_projSpindleMat ha hb hk hη₀ hη₁ lamA lamB lam εa εb ε

/-- North-pole shifted fiber Kähler parameters $\lambda_+$ for $\mathbb{P}^m$ ($m \ge 1$) over
$\mathbb{WP}^1_{a,b}$ (`main.tex` line 2654). -/
def projOverSpindleShiftedLamPlus {m : ℕ} (a b k : ℝ) (lamB : ℝ) (lam : Fin (m + 1) → ℝ)
    (εa εb : ℝ) (ε : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  let δ := (a * εb - b * εa) / (a * (ε (Fin.last m) + k / a * εa - ε 0)) * lamB
  lam i + (if i = Fin.last m then δ else 0) - (if i = 0 then δ else 0)

/-- South-pole shifted fiber Kähler parameters $\lambda_-$ for $\mathbb{P}^m$ ($m \ge 1$) over
$\mathbb{WP}^1_{a,b}$ (`main.tex` line 2654). -/
def projOverSpindleShiftedLamMinus {m : ℕ} (a b k : ℝ) (lamA : ℝ) (lam : Fin (m + 1) → ℝ)
    (εa εb : ℝ) (ε : Fin (m + 1) → ℝ) (i : Fin (m + 1)) : ℝ :=
  let δ := (a * εb - b * εa) / (b * (ε (Fin.last m) + k / b * εb - ε 0)) * lamA
  lam i - (if i = Fin.last m then δ else 0) + (if i = 0 then δ else 0)

/-- Shifted difference-of-fibers formula generalizing `\label{eq:MZequivolHirzebruch}` to
$\mathbb{P}^m$ ($m \ge 1$) over $\mathbb{WP}^1_{a,b}$ (`main.tex` line 2654). -/
theorem equivariantIntersectionGenFun_projOverSpindle_shifted {m : ℕ} (hm : 0 < m)
    {a b k : ℝ} (ha : 0 < a) (hb : 0 < b) (hk : 0 ≤ k) {η : Fin 2 → ℝ}
    (hη₀ : 0 < η 0) (hη₁ : 0 < η 1) (lamA lamB : ℝ) (lam : Fin (m + 1) → ℝ)
    {εa εb : ℝ} {ε : Fin (m + 1) → ℝ}
    (hPlus : ε (Fin.last m) + k / a * εa ≠ ε 0) (hMinus : ε (Fin.last m) + k / b * εb ≠ ε 0) :
    equivariantIntersectionGenFun (projOverSpindleCharge (m := m) a b k) η
        (Fin.addCases ![lamA, lamB] lam) (Fin.addCases ![εa, εb] ε) =
      (a * εb - b * εa)⁻¹ *
        (equivariantIntersectionGenFun (Matrix.of fun _ _ ↦ (1 : ℝ)) ![1]
            (projOverSpindleShiftedLamPlus a b k lamB lam εa εb ε)
            (fun i ↦ ε i + if i = Fin.last m then k / a * εa else 0) -
          equivariantIntersectionGenFun (Matrix.of fun _ _ ↦ (1 : ℝ)) ![1]
            (projOverSpindleShiftedLamMinus a b k lamA lam εa εb ε)
            (fun i ↦ ε i + if i = Fin.last m then k / b * εb else 0)) := by
  let Qm : Matrix (Fin 1) (Fin (m + 1)) ℝ := Matrix.of fun _ _ ↦ 1
  have h0last : (0 : Fin (m + 1)) ≠ Fin.last m := fun h ↦ by
    have := Fin.ext_iff.mp h; simp only [Fin.val_zero, Fin.val_last] at this; omega
  have hshift (e : Fin (m + 1) → ℝ) (he : e (Fin.last m) - e 0 ≠ 0) (c : ℝ) :
      Real.exp c * equivariantIntersectionGenFun Qm ![1] lam e =
        equivariantIntersectionGenFun Qm ![1]
          (fun i ↦ lam i + (if i = Fin.last m then c / (e (Fin.last m) - e 0) else 0) -
            (if i = 0 then c / (e (Fin.last m) - e 0) else 0)) e := by
    set δ := c / (e (Fin.last m) - e 0)
    rw [← exp_dot_equivariantVolume_eq_genFun Qm ![1] lam e,
      ← exp_dot_equivariantVolume_eq_genFun Qm ![1] _ e, ← mul_assoc, ← Real.exp_add]
    refine congrArg₂ (· * ·) (congrArg Real.exp ?_) (congrArg₂ (equivariantVolume Qm ![1]) ?_ rfl)
    · simp only [mul_sub, mul_add, mul_ite, mul_zero, sum_sub_distrib, sum_add_distrib,
        sum_ite_eq', mem_univ, ↓reduceIte]; dsimp only [δ]; field_simp [he]; ring
    · ext r; rcases Fin.eq_zero r with rfl; simp [Qm, sum_sub_distrib, sum_add_distrib]
  let ePlus : Fin (m + 1) → ℝ := fun i ↦ ε i + if i = Fin.last m then k / a * εa else 0
  let eMinus : Fin (m + 1) → ℝ := fun i ↦ ε i + if i = Fin.last m then k / b * εb else 0
  have heP : ePlus (Fin.last m) - ePlus 0 = ε (Fin.last m) + k / a * εa - ε 0 := by
    simp [ePlus, h0last]
  have heM : eMinus (Fin.last m) - eMinus 0 = ε (Fin.last m) + k / b * εb - ε 0 := by
    simp [eMinus, h0last]
  rw [equivariantIntersectionGenFun_projOverSpindle ha hb hk hη₀ hη₁]
  change Real.exp ((a * εb - b * εa) / a * lamB) / (a * εb - b * εa) *
        equivariantIntersectionGenFun Qm ![1] lam ePlus -
      Real.exp (-(a * εb - b * εa) / b * lamA) / (a * εb - b * εa) *
        equivariantIntersectionGenFun Qm ![1] lam eMinus =
    (a * εb - b * εa)⁻¹ *
      (equivariantIntersectionGenFun Qm ![1]
          (projOverSpindleShiftedLamPlus a b k lamB lam εa εb ε) ePlus -
        equivariantIntersectionGenFun Qm ![1]
          (projOverSpindleShiftedLamMinus a b k lamA lam εa εb ε) eMinus)
  rw [show Real.exp ((a * εb - b * εa) / a * lamB) / (a * εb - b * εa) *
          equivariantIntersectionGenFun Qm ![1] lam ePlus -
        Real.exp (-(a * εb - b * εa) / b * lamA) / (a * εb - b * εa) *
          equivariantIntersectionGenFun Qm ![1] lam eMinus =
      (a * εb - b * εa)⁻¹ * (Real.exp ((a * εb - b * εa) / a * lamB) *
        equivariantIntersectionGenFun Qm ![1] lam ePlus -
        Real.exp (-(a * εb - b * εa) / b * lamA) *
          equivariantIntersectionGenFun Qm ![1] lam eMinus) by ring,
    hshift ePlus (by rw [heP]; exact sub_ne_zero.mpr hPlus),
    hshift eMinus (by rw [heM]; exact sub_ne_zero.mpr hMinus)]
  congr 1; refine congrArg₂ (· - ·) (congrArg₂ (equivariantIntersectionGenFun Qm ![1]) ?_ rfl)
    (congrArg₂ (equivariantIntersectionGenFun Qm ![1]) ?_ rfl)
  · ext i; simp only [heP, projOverSpindleShiftedLamPlus, div_eq_mul_inv, mul_inv]
    split_ifs <;> ring
  · ext i; simp only [heM, projOverSpindleShiftedLamMinus, div_eq_mul_inv, mul_inv]
    split_ifs <;> ring

/-! ### 3. $\mathbb{C} \times \mathbb{P}^1$ Fibrations over $\mathbb{P}^1$
(`main.tex` lines 2657–2715) -/

/-- Toric charge matrix
$Q = \begin{pmatrix} 1 & 1 & 0 & -n & -p \\ 0 & 0 & 1 & 1 & 0 \end{pmatrix}$ of the
$\mathbb{C} \times \mathbb{P}^1$ fibration over $\mathbb{P}^1$ (`main.tex` line 2662). -/
def lineTimesP1OverP1Charge (n p : ℝ) : Matrix (Fin 2) (Fin 5) ℝ :=
  Matrix.of ![![1, 1, 0, -n, -p], ![0, 0, 1, 1, 0]]

theorem lineTimesP1OverP1Charge_def (n p : ℝ) :
    lineTimesP1OverP1Charge n p = Matrix.of ![![1, 1, 0, -n, -p], ![0, 0, 1, 1, 0]] := rfl

/-- Positive-chamber Jeffrey–Kirwan poles $\{0, 2\}$, $\{1, 2\}$, $\{0, 3\}$, and $\{1, 3\}$ of
`lineTimesP1OverP1Charge n p` for $n, p \ge 0$ and $\eta_0, \eta_1 > 0$
(`main.tex` lines 2684–2689). -/
theorem jkPoles_lineTimesP1OverP1Charge {n p : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p) {η : Fin 2 → ℝ}
    (hη₀ : 0 < η 0) (hη₁ : 0 < η 1) :
    jkPoles (lineTimesP1OverP1Charge n p) η = {{0, 2}, {1, 2}, {0, 3}, {1, 3}} := by
  have hnη : 0 < η 0 + n * η 1 := add_pos_of_pos_of_nonneg hη₀ (mul_nonneg hn hη₁.le)
  ext I; refine ⟨fun hI ↦ ?_, fun hI ↦ ?_⟩
  · obtain ⟨i, j, hij, rfl, hJK⟩ :=
      (mem_jkPoles_rank_two_iff (lineTimesP1OverP1Charge n p) η I).mp hI
    have hneg {a b : ℝ} (hab : 0 < a / b) (ha : a < 0) (hb : 0 ≤ b) (hb0 : b ≠ 0) : False :=
      not_lt.mpr (div_neg_of_neg_of_pos ha (lt_of_le_of_ne hb (Ne.symm hb0))).le hab
    simp only [mem_insert, mem_singleton]; fin_cases i <;> fin_cases j <;> try (simp at hij; done)
    all_goals
      rw [isJKPole_pair_iff (lineTimesP1OverP1Charge n p) η (by decide)] at hJK
      dsimp [lineTimesP1OverP1Charge_def] at hJK
      first
      | (simp; done)
      | (exfalso; apply hJK.1; ring; done)
      | (exfalso; rcases hJK with ⟨hd, _, hp1⟩)
    · rw [show (0 : ℝ) * 1 - -n * 1 = n by ring] at hd hp1; exact hneg hp1 (by linarith) hn hd
    · rw [show (0 : ℝ) * 0 - -p * 1 = p by ring] at hd hp1; exact hneg hp1 (by linarith) hp hd
    · rw [show -n * 0 - -p * 1 = p by ring] at hd hp1
      rw [show -1 * η 0 + -n * η 1 = -(η 0 + n * η 1) by ring] at hp1
      exact hneg hp1 (by linarith) hp hd
  · simp only [mem_insert, mem_singleton] at hI; rcases hI with rfl | rfl | rfl | rfl <;>
      exact mem_jkPoles_iff.mpr ((isJKPole_pair_iff (lineTimesP1OverP1Charge n p) η
        (by decide)).mpr (by dsimp [lineTimesP1OverP1Charge_def]; norm_num
                             exact ⟨by linarith, by linarith⟩))

/-- Factorization of the equivariant symplectic volume of $\mathbb{C} \times \mathbb{P}^1$ over
$\mathbb{P}^1$ into $\mathrm{vol}_{\mathbb{P}^1}$ and $\mathrm{vol}_{\mathbb{C}}$
(`main.tex` lines 2676–2679). -/
theorem equivariantVolume_lineTimesP1OverP1 {n p : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p) {η : Fin 2 → ℝ}
    (hη₀ : 0 < η 0) (hη₁ : 0 < η 1) (t : Fin 2 → ℝ) (ε : Fin 5 → ℝ) :
    equivariantVolume (lineTimesP1OverP1Charge n p) η t ε =
      Real.exp (-ε 0 * t 0) / (ε 1 - ε 0) *
          equivariantVolume (spindleCharge 1 1) ![1] ![t 1] ![ε 2, ε 3 + n * ε 0] *
          equivariantVolume (complexSpaceCharge 1) ![] ![] ![ε 4 + p * ε 0] +
        Real.exp (-ε 1 * t 0) / (ε 0 - ε 1) *
          equivariantVolume (spindleCharge 1 1) ![1] ![t 1] ![ε 2, ε 3 + n * ε 1] *
          equivariantVolume (complexSpaceCharge 1) ![] ![] ![ε 4 + p * ε 1] := by
  have h1 : (0 : ℝ) < (![1] : Fin 1 → ℝ) 0 := by norm_num
  have hset : ({{0, 2}, {1, 2}, {0, 3}, {1, 3}} : Finset (Finset (Fin 5))) =
      {{0, 2}, {0, 3}, {1, 2}, {1, 3}} := by decide
  rw [equivariantVolume_def, jkResidue_def, jkPoles_lineTimesP1OverP1Charge hn hp hη₀ hη₁, hset,
    sum_insert (by decide), sum_insert (by decide), sum_pair (by decide),
    equivariantVolume_p1 h1, equivariantVolume_p1 h1,
    equivariantVolume_complexOne, equivariantVolume_complexOne]
  iterate 4 rw [poleResidueTerm_upper_pair (lineTimesP1OverP1Charge n p) (by decide)
    (by norm_num [lineTimesP1OverP1Charge_def]) (by norm_num [lineTimesP1OverP1Charge_def])
    (by norm_num [lineTimesP1OverP1Charge_def])]
  rw [show (univ : Finset (Fin 5)) \ {0, 2} = {1, 3, 4} by decide,
    show (univ : Finset (Fin 5)) \ {0, 3} = {1, 2, 4} by decide,
    show (univ : Finset (Fin 5)) \ {1, 2} = {0, 3, 4} by decide,
    show (univ : Finset (Fin 5)) \ {1, 3} = {0, 2, 4} by decide]
  iterate 4 rw [prod_insert (by decide), prod_pair (by decide)]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    lineTimesP1OverP1Charge_def, Matrix.of_apply, div_one, one_mul, mul_add, add_mul,
    div_mul_div_comm, ← Real.exp_add, ← add_assoc]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  all_goals exact congrArg₂ (· / ·) (by rw [mul_one]; exact congrArg Real.exp (by ring)) (by ring)

/-- Partial non-equivariant specialization $\epsilon_3 = \epsilon_4 = 0$ of the equivariant volume
of $\mathbb{C} \times \mathbb{P}^1$ over $\mathbb{P}^1$ (`main.tex` line 2695). -/
theorem equivariantVolume_lineTimesP1OverP1_fiberZero {n p : ℝ} (hn : 0 < n) (hp : 0 ≤ p)
    {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1) (t : Fin 2 → ℝ) (ε1 ε2 ε5 : ℝ) :
    equivariantVolume (lineTimesP1OverP1Charge n p) η t ![ε1, ε2, 0, 0, ε5] =
      (ε2 - ε1)⁻¹ *
        (Real.exp (-t 0 * ε1) * (1 - Real.exp (-n * t 1 * ε1)) / (n * ε1 * (ε5 + p * ε1)) -
          Real.exp (-t 0 * ε2) * (1 - Real.exp (-n * t 1 * ε2)) / (n * ε2 * (ε5 + p * ε2))) := by
  have h1 : (0 : ℝ) < (![1] : Fin 1 → ℝ) 0 := by norm_num
  rw [equivariantVolume_lineTimesP1OverP1 hn.le hp hη₀ hη₁, equivariantVolume_p1 h1,
    equivariantVolume_p1 h1, equivariantVolume_complexOne, equivariantVolume_complexOne]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, neg_zero, zero_mul,
    Real.exp_zero, zero_add, sub_zero, zero_sub]
  have hp1 (x : ℝ) : 1 / (n * x) + Real.exp (-(n * x) * t 1) / -(n * x) =
      (1 - Real.exp (-n * t 1 * x)) / (n * x) := by
    rw [div_neg, ← sub_eq_add_neg, sub_div, show -(n * x) * t 1 = -n * t 1 * x by ring]
  rw [hp1 ε1, hp1 ε2, show -ε1 * t 0 = -t 0 * ε1 by ring, show -ε2 * t 0 = -t 0 * ε2 by ring,
    show ε1 - ε2 = -(ε2 - ε1) by ring, div_neg]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Full compact non-equivariant limit
$\lim_{s \to 0} \mathrm{vol}(t, s \epsilon_1, s \epsilon_2, s \epsilon_3, s \epsilon_4, \epsilon_5)
= \frac{p t^2}{\epsilon_5^2} + \frac{t^2 (2 t^1 + n t^2)}{2 \epsilon_5}$ of
$\mathbb{C} \times \mathbb{P}^1$ over $\mathbb{P}^1$ (`main.tex` lines 2699–2700). -/
theorem tendsto_equivariantVolume_lineTimesP1OverP1_compact {n p : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p)
    {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1) (t : Fin 2 → ℝ)
    {ε1 ε2 ε3 ε4 ε5 : ℝ} (h12 : ε1 ≠ ε2) (h34_1 : ε3 ≠ ε4 + n * ε1)
    (h34_2 : ε3 ≠ ε4 + n * ε2) (h5 : ε5 ≠ 0) :
    Tendsto (fun s : ℝ ↦
        equivariantVolume (lineTimesP1OverP1Charge n p) η t ![s * ε1, s * ε2, s * ε3, s * ε4, ε5])
      (nhdsWithin 0 {0}ᶜ) (nhds (p * t 1 / ε5 ^ 2 + t 1 * (2 * t 0 + n * t 1) / (2 * ε5))) := by
  refine (tendsto_twisted_p1_fibration_limit (t 0) (t 1) n p ε1 ε2 ε3 ε4 ε5
    h12 h34_1 h34_2 h5).congr fun s ↦ ?_
  rw [equivariantVolume_lineTimesP1OverP1 hn hp hη₀ hη₁,
    equivariantVolume_complexOne, equivariantVolume_complexOne]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show s * ε4 + n * (s * ε1) = s * (ε4 + n * ε1) by ring,
    show s * ε4 + n * (s * ε2) = s * (ε4 + n * ε2) by ring]

/-- Generating function $\mathbb{V}(\lambda, \epsilon)$ of equivariant intersection numbers for
$\mathbb{C} \times \mathbb{P}^1$ over $\mathbb{P}^1$ (`main.tex` lines 2706–2709). -/
theorem equivariantIntersectionGenFun_lineTimesP1OverP1 {n p : ℝ} (hn : 0 ≤ n) (hp : 0 ≤ p)
    {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1) (lam ε : Fin 5 → ℝ) :
    equivariantIntersectionGenFun (lineTimesP1OverP1Charge n p) η lam ε =
      Real.exp (lam 1 * (ε 1 - ε 0)) / (ε 1 - ε 0) *
          p1ReducedGenFun ![lam 2, lam 3] (ε 3 - ε 2 + n * ε 0) *
          equivariantIntersectionGenFun (complexSpaceCharge 1) ![] ![lam 4] ![ε 4 + p * ε 0] -
        Real.exp (-lam 0 * (ε 1 - ε 0)) / (ε 1 - ε 0) *
          p1ReducedGenFun ![lam 2, lam 3] (ε 3 - ε 2 + n * ε 1) *
          equivariantIntersectionGenFun (complexSpaceCharge 1) ![] ![lam 4] ![ε 4 + p * ε 1] := by
  have h1 : (0 : ℝ) < (![1] : Fin 1 → ℝ) 0 := by norm_num
  have hp1_exp (e2 e3 l2 l3 : ℝ) : Real.exp (e2 * l2 + e3 * l3) *
      equivariantVolume (spindleCharge 1 1) ![1] ![l2 + l3] ![e2, e3] =
      p1ReducedGenFun ![l2, l3] (e3 - e2) := by
    have h := p1ReducedGenFun_eq_genFun h1 ![l2, l3] ![e2, e3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    rw [h, ← exp_dot_equivariantVolume_eq_genFun]
    refine congrArg₂ (· * ·) (congrArg Real.exp ?_)
      (congrArg₂ (equivariantVolume (spindleCharge 1 1) ![1]) ?_ rfl)
    · simp [Fin.sum_univ_two]
    · ext c; rcases Fin.eq_zero c with rfl; simp [Fin.sum_univ_two]
  rw [← exp_dot_equivariantVolume_eq_genFun, equivariantVolume_lineTimesP1OverP1 hn hp hη₀ hη₁,
    equivariantVolume_complexOne, equivariantVolume_complexOne,
    equivariantIntersectionGenFun_complexOne, equivariantIntersectionGenFun_complexOne]
  have ht0 : (∑ i : Fin 5, lineTimesP1OverP1Charge n p 0 i * lam i) =
      lam 0 + lam 1 - n * lam 3 - p * lam 4 := by
    simp only [Fin.sum_univ_five, lineTimesP1OverP1Charge_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have ht1 : (∑ i : Fin 5, lineTimesP1OverP1Charge n p 1 i * lam i) = lam 2 + lam 3 := by
    simp only [Fin.sum_univ_five, lineTimesP1OverP1Charge_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hexp0 : Real.exp (∑ i : Fin 5, ε i * lam i) *
        Real.exp (-ε 0 * (lam 0 + lam 1 - n * lam 3 - p * lam 4)) =
      Real.exp (lam 1 * (ε 1 - ε 0)) * Real.exp (ε 2 * lam 2 + (ε 3 + n * ε 0) * lam 3) *
        Real.exp ((ε 4 + p * ε 0) * lam 4) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Fin.sum_univ_five]
    exact congrArg Real.exp (by ring)
  have hexp1 : Real.exp (∑ i : Fin 5, ε i * lam i) *
        Real.exp (-ε 1 * (lam 0 + lam 1 - n * lam 3 - p * lam 4)) =
      Real.exp (-lam 0 * (ε 1 - ε 0)) * Real.exp (ε 2 * lam 2 + (ε 3 + n * ε 1) * lam 3) *
        Real.exp ((ε 4 + p * ε 1) * lam 4) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Fin.sum_univ_five]
    exact congrArg Real.exp (by ring)
  rw [ht0, ht1, mul_add]
  set V₀ := equivariantVolume (spindleCharge 1 1) ![1] ![lam 2 + lam 3] ![ε 2, ε 3 + n * ε 0]
  set V₁ := equivariantVolume (spindleCharge 1 1) ![1] ![lam 2 + lam 3] ![ε 2, ε 3 + n * ε 1]
  rw [show Real.exp (∑ i, ε i * lam i) *
        (Real.exp (-ε 0 * (lam 0 + lam 1 - n * lam 3 - p * lam 4)) / (ε 1 - ε 0) * V₀ *
          (1 / (ε 4 + p * ε 0))) =
      Real.exp (lam 1 * (ε 1 - ε 0)) / (ε 1 - ε 0) *
        (Real.exp (ε 2 * lam 2 + (ε 3 + n * ε 0) * lam 3) * V₀) *
        (Real.exp ((ε 4 + p * ε 0) * lam 4) / (ε 4 + p * ε 0)) by
      simp only [div_eq_mul_inv] at hexp0 ⊢
      linear_combination ((ε 1 - ε 0)⁻¹ * V₀ * (ε 4 + p * ε 0)⁻¹) * hexp0,
    show Real.exp (∑ i, ε i * lam i) *
        (Real.exp (-ε 1 * (lam 0 + lam 1 - n * lam 3 - p * lam 4)) / (ε 0 - ε 1) * V₁ *
          (1 / (ε 4 + p * ε 1))) =
      -(Real.exp (-lam 0 * (ε 1 - ε 0)) / (ε 1 - ε 0) *
        (Real.exp (ε 2 * lam 2 + (ε 3 + n * ε 1) * lam 3) * V₁) *
        (Real.exp ((ε 4 + p * ε 1) * lam 4) / (ε 4 + p * ε 1))) by
      rw [show ε 0 - ε 1 = -(ε 1 - ε 0) by ring, div_neg]
      simp only [div_eq_mul_inv] at hexp1 ⊢
      linear_combination -((ε 1 - ε 0)⁻¹ * V₁ * (ε 4 + p * ε 1)⁻¹) * hexp1,
    hp1_exp, hp1_exp, show ε 3 + n * ε 0 - ε 2 = ε 3 - ε 2 + n * ε 0 by ring,
    show ε 3 + n * ε 1 - ε 2 = ε 3 - ε 2 + n * ε 1 by ring, ← sub_eq_add_neg]

/-- Shifted $\lambda$-parametrization of $\mathbb{V}(\lambda, \epsilon)$ for
$\mathbb{C} \times \mathbb{P}^1$ over $\mathbb{P}^1$ on the regular fiber locus
$\epsilon_+ \ne 0$, $\epsilon_- \ne 0$, analogous to `\label{eq:MZequivolHirzebruch}`
(`main.tex` line 2711). -/
theorem equivariantIntersectionGenFun_lineTimesP1OverP1_shifted {n p : ℝ} (hn : 0 ≤ n)
    (hp : 0 ≤ p) {η : Fin 2 → ℝ} (hη₀ : 0 < η 0) (hη₁ : 0 < η 1) (lam ε : Fin 5 → ℝ)
    (hεp : ε 3 - ε 2 + n * ε 0 ≠ 0) (hεm : ε 3 - ε 2 + n * ε 1 ≠ 0) :
    equivariantIntersectionGenFun (lineTimesP1OverP1Charge n p) η lam ε =
      (ε 1 - ε 0)⁻¹ *
        (p1ReducedGenFun
            (hirzebruchShiftedLamPlus n ![lam 0, lam 1, lam 2, lam 3] ![ε 0, ε 1, ε 2, ε 3])
            (ε 3 - ε 2 + n * ε 0) *
            equivariantIntersectionGenFun (complexSpaceCharge 1) ![] ![lam 4] ![ε 4 + p * ε 0] -
          p1ReducedGenFun
            (hirzebruchShiftedLamMinus n ![lam 0, lam 1, lam 2, lam 3] ![ε 0, ε 1, ε 2, ε 3])
            (ε 3 - ε 2 + n * ε 1) *
            equivariantIntersectionGenFun (complexSpaceCharge 1) ![] ![lam 4]
              ![ε 4 + p * ε 1]) := by
  rw [equivariantIntersectionGenFun_lineTimesP1OverP1 hn hp hη₀ hη₁]
  set C₀ := equivariantIntersectionGenFun (complexSpaceCharge 1) ![] ![lam 4] ![ε 4 + p * ε 0]
  set C₁ := equivariantIntersectionGenFun (complexSpaceCharge 1) ![] ![lam 4] ![ε 4 + p * ε 1]
  rw [show Real.exp (lam 1 * (ε 1 - ε 0)) / (ε 1 - ε 0) *
          p1ReducedGenFun ![lam 2, lam 3] (ε 3 - ε 2 + n * ε 0) * C₀ -
        Real.exp (-lam 0 * (ε 1 - ε 0)) / (ε 1 - ε 0) *
          p1ReducedGenFun ![lam 2, lam 3] (ε 3 - ε 2 + n * ε 1) * C₁ =
      (ε 1 - ε 0)⁻¹ * ((Real.exp (lam 1 * (ε 1 - ε 0)) *
        p1ReducedGenFun ![lam 2, lam 3] (ε 3 - ε 2 + n * ε 0)) * C₀ -
        (Real.exp (-lam 0 * (ε 1 - ε 0)) *
          p1ReducedGenFun ![lam 2, lam 3] (ε 3 - ε 2 + n * ε 1)) * C₁) by ring,
    exp_mul_p1ReducedGenFun_eq_shift _ hεp, exp_mul_p1ReducedGenFun_eq_shift _ hεm,
    hirzebruchShiftedLamPlus_def, hirzebruchShiftedLamMinus_def]
  congr 1; refine congrArg₂ (· - ·) (congrArg₂ (· * ·) (congrArg₂ p1ReducedGenFun ?_ rfl) rfl)
    (congrArg₂ (· * ·) (congrArg₂ p1ReducedGenFun ?_ rfl) rfl) <;>
    (refine funext_iff.mpr (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;> simp <;> ring)

end Papers.arxiv_2502_20444
