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

public import Papers.arxiv_2504_09661.KasteleynEvaluation
public import Papers.arxiv_2504_09661.KasteleynTheorems

import Papers.arxiv_2504_09661.KasteleynCriticalLimit
import Papers.arxiv_2504_09661.KaufmanSpinorSpectrum

/-!
# Kasteleyn Toroidal Ising Partition Function, Four-Determinant Identity, and Onsager Limit

Formalization of the remaining Section 3.5 (`L1841–2093`) partition-function theorems of
"Ising 100: review of solutions" (`arXiv:2504.09661v1`), bridging the high-temperature Ising torus
partition function `torusPartition` to Fisher 6-site cluster dimer matchings, Kasteleyn's
four-determinant Pfaffian square-root formula, and Onsager's thermodynamic free-energy limit.

## Main definitions
- `IsFisher6DimerMatching`: predicate characterizing valid perfect matchings on the 6-site Fisher
  lattice `(Fin N × Fin M) × Fin 6` with horizontal bonds (`0 ↔ 1`), vertical bonds (`2 ↔ 3`),
  and internal `fisherCluster6` cluster edges.
- `fisher6ToTorusEdges`, `fisher6HorizCount`, `fisher6VertCount`, `fisher6PolygonEquiv`:
  global bijection between closed torus polygons `IsClosedPolygon E` and valid 6-site Fisher
  dimer matchings for all `N M : ℕ` (via `torusVertexExternalLegs`).
- `fisher6WeightMatrix`: symmetric dimer weight matrix on `(Fin N × Fin M) × Fin 6`.

## Main results
- `hafnian_fisher6WeightMatrix`, `torusPartition_eq_fisher6Hafnian`,
  `torusPartition_eq_fisher6DimerPartition`: global bijection and partition-sum identity
  connecting `torusPartition N M K₁ K₂` to valid 6-site Fisher dimer matchings and their Hafnian.
- `kasteleynIsingMat_det_im_eq_zero`, `kasteleynIsingMat_det_re_nonneg`,
  `kasteleynIsingMat_det_re_pos_antiperiodic`: reality, non-negativity, and antiperiodic strict
  positivity of the four toroidal Kasteleyn–Fisher determinants.
- `torusPartition_eq_kasteleyn_four_sqrt_det`: exact finite-torus four-determinant formula
  (eq. 2062) with exact sector signs (`if K₁ < dualCoupling K₂ then -1 else 1` on `(1, 1)` and
  `+1` on `(1, -1)`, `(-1, 1)`, `(-1, -1)`).
- `torusPartition_kasteleyn_bounds`, `tendsto_torusFreeEnergy_kasteleyn`,
  `tendsto_torusFreeEnergy_kasteleyn_tanh`: squeeze bounds and thermodynamic Onsager limit
  $-\beta F = \lim_{N,M \to \infty} \frac{1}{NM} \ln Z_{N,M}^{(t)}$ (eqs. 2070, 2077, 2086).

## References
- O. A. Ağırbaş et al., *Ising 100: review of solutions*, `arXiv:2504.09661v1` (2025), §3.5.
- M. E. Fisher, *On the dimer solution of planar Ising models*, J. Math. Phys. **7** (1966).
-/

public section

namespace Papers.arxiv_2504_09661

open Real Complex Filter
open scoped Matrix Topology

/-! ### 1. Global Fisher 6-Site Dimer Bijection & Partition Identity (Section 3.5, L1841–1882) -/

/-- Valid 6-site Fisher dimer matching on `(Fin N × Fin M) × Fin 6`: every site `u` is matched
either internally within its 6-site cluster via `fisherEdge` (`fisherCluster6 ≠ 0`), horizontally
along `0 ↔ 1` to `(finNext c)` or its predecessor, or vertically along `2 ↔ 3`. -/
def IsFisher6DimerMatching (N M : ℕ)
    (D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6)) : Prop :=
  ∀ u : (Fin N × Fin M) × Fin 6,
    let v := D.val u
    (u.1 = v.1 ∧ fisherEdge u.2 v.2 = true) ∨
    (u.1.1 = v.1.1 ∧ finNext u.1.2 = v.1.2 ∧ u.2 = 0 ∧ v.2 = 1) ∨
    (u.1.1 = v.1.1 ∧ finNext v.1.2 = u.1.2 ∧ u.2 = 1 ∧ v.2 = 0) ∨
    (u.1.2 = v.1.2 ∧ finNext u.1.1 = v.1.1 ∧ u.2 = 2 ∧ v.2 = 3) ∨
    (u.1.2 = v.1.2 ∧ finNext v.1.1 = u.1.1 ∧ u.2 = 3 ∧ v.2 = 2)

/-- Characterization of `IsFisher6DimerMatching` using non-zero entries of `fisherCluster6`. -/
theorem isFisher6DimerMatching_iff (N M : ℕ)
    (D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6)) :
    IsFisher6DimerMatching N M D ↔
      ∀ u : (Fin N × Fin M) × Fin 6,
        let v := D.val u
        (u.1 = v.1 ∧ fisherCluster6 u.2 v.2 ≠ 0) ∨
        (u.1.1 = v.1.1 ∧ finNext u.1.2 = v.1.2 ∧ u.2 = 0 ∧ v.2 = 1) ∨
        (u.1.1 = v.1.1 ∧ finNext v.1.2 = u.1.2 ∧ u.2 = 1 ∧ v.2 = 0) ∨
        (u.1.2 = v.1.2 ∧ finNext u.1.1 = v.1.1 ∧ u.2 = 2 ∧ v.2 = 3) ∨
        (u.1.2 = v.1.2 ∧ finNext v.1.1 = u.1.1 ∧ u.2 = 3 ∧ v.2 = 2) := by
  simp only [IsFisher6DimerMatching, fisherEdge_eq_true_iff]

/-- Decidability of `IsFisher6DimerMatching`. -/
instance instDecidableIsFisher6DimerMatching (N M : ℕ)
    (D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6)) :
    Decidable (IsFisher6DimerMatching N M D) :=
  inferInstanceAs (Decidable (∀ u : (Fin N × Fin M) × Fin 6,
    let v := D.val u
    (u.1 = v.1 ∧ fisherEdge u.2 v.2 = true) ∨
    (u.1.1 = v.1.1 ∧ finNext u.1.2 = v.1.2 ∧ u.2 = 0 ∧ v.2 = 1) ∨
    (u.1.1 = v.1.1 ∧ finNext v.1.2 = u.1.2 ∧ u.2 = 1 ∧ v.2 = 0) ∨
    (u.1.2 = v.1.2 ∧ finNext u.1.1 = v.1.1 ∧ u.2 = 2 ∧ v.2 = 3) ∨
    (u.1.2 = v.1.2 ∧ finNext v.1.1 = u.1.1 ∧ u.2 = 3 ∧ v.2 = 2)))

/-- Torus bond subset extracted from the external (`0 ↔ 1` and `2 ↔ 3`) dimers of `D`. -/
def fisher6ToTorusEdges {N M : ℕ}
    (D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6)) : Finset (TorusEdge N M) :=
  ((Finset.univ.filter fun p : Fin N × Fin M ↦ D.val (p, 0) = ((p.1, finNext p.2), 1)).image
      Sum.inl) ∪
    ((Finset.univ.filter fun p : Fin N × Fin M ↦ D.val (p, 2) = ((finNext p.1, p.2), 3)).image
      Sum.inr)

/-- Membership of a horizontal edge in `fisher6ToTorusEdges D`. -/
@[simp]
theorem mem_fisher6ToTorusEdges_inl {N M : ℕ}
    (D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6)) (p : Fin N × Fin M) :
    Sum.inl p ∈ fisher6ToTorusEdges D ↔ D.val (p, 0) = ((p.1, finNext p.2), 1) := by
  simp [fisher6ToTorusEdges]

/-- Membership of a vertical edge in `fisher6ToTorusEdges D`. -/
@[simp]
theorem mem_fisher6ToTorusEdges_inr {N M : ℕ}
    (D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6)) (p : Fin N × Fin M) :
    Sum.inr p ∈ fisher6ToTorusEdges D ↔ D.val (p, 2) = ((finNext p.1, p.2), 3) := by
  simp [fisher6ToTorusEdges]

/-- Number of occupied horizontal inter-cluster dimers (`0 ↔ 1`) in `D`. -/
def fisher6HorizCount {N M : ℕ}
    (D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6)) : ℕ :=
  (Finset.univ.filter fun p : Fin N × Fin M ↦ D.val (p, 0) = ((p.1, finNext p.2), 1)).card

/-- Number of occupied vertical inter-cluster dimers (`2 ↔ 3`) in `D`. -/
def fisher6VertCount {N M : ℕ}
    (D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6)) : ℕ :=
  (Finset.univ.filter fun p : Fin N × Fin M ↦ D.val (p, 2) = ((finNext p.1, p.2), 3)).card

/-- `fisher6HorizCount D` equals `horizBondCount (fisher6ToTorusEdges D)`. -/
theorem fisher6HorizCount_eq_horizBondCount {N M : ℕ}
    (D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6)) :
    fisher6HorizCount D = horizBondCount (fisher6ToTorusEdges D) := by
  rw [fisher6HorizCount]
  change _ = ((fisher6ToTorusEdges D).filter fun e ↦ e.isLeft = true).card
  refine Finset.card_bij (fun p _ ↦ Sum.inl p)
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(mem_fisher6ToTorusEdges_inl D p).mpr hp, rfl⟩)
    (fun _ _ _ _ h ↦ Sum.inl.inj h)
    (fun e he ↦ by
      simp only [Finset.mem_filter] at he
      rcases e with p | p
      · exact ⟨p, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (mem_fisher6ToTorusEdges_inl D p).mp he.1⟩, rfl⟩
      · simp at he)

/-- `fisher6VertCount D` equals `vertBondCount (fisher6ToTorusEdges D)`. -/
theorem fisher6VertCount_eq_vertBondCount {N M : ℕ}
    (D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6)) :
    fisher6VertCount D = vertBondCount (fisher6ToTorusEdges D) := by
  rw [fisher6VertCount]
  change _ = ((fisher6ToTorusEdges D).filter fun e ↦ e.isRight = true).card
  refine Finset.card_bij (fun p _ ↦ Sum.inr p)
    (fun p hp ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨(mem_fisher6ToTorusEdges_inr D p).mpr hp, rfl⟩)
    (fun _ _ _ _ h ↦ Sum.inr.inj h)
    (fun e he ↦ by
      simp only [Finset.mem_filter] at he
      rcases e with p | p
      · simp at he
      · exact ⟨p, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (mem_fisher6ToTorusEdges_inr D p).mp he.1⟩, rfl⟩)

private noncomputable def finPrev {K : ℕ} (i : Fin K) : Fin K :=
  (Equiv.ofBijective finNext (finNext_bijective K)).symm i

private lemma finNext_finPrev {K : ℕ} (i : Fin K) : finNext (finPrev i) = i :=
  (Equiv.ofBijective finNext (finNext_bijective K)).apply_symm_apply i

private lemma finPrev_finNext {K : ℕ} (i : Fin K) : finPrev (finNext i) = i :=
  (Equiv.ofBijective finNext (finNext_bijective K)).symm_apply_apply i

private lemma card_torusVertexExternalLegs {N M : ℕ} (E : Finset (TorusEdge N M))
    (v : Fin N × Fin M) :
    (torusVertexExternalLegs E v).card = torusVertexDeg E v := by
  classical
  have hfilt : torusVertexExternalLegs E v =
      Finset.univ.filter fun d : Fin 4 ↦ d ∈ torusVertexExternalLegs E v := by
    ext d; simp
  change _ = (if Sum.inl v ∈ E then 1 else 0) +
    (if ∃ c : Fin M, finNext c = v.2 ∧ Sum.inl (v.1, c) ∈ E then 1 else 0) +
    (if Sum.inr v ∈ E then 1 else 0) +
    (if ∃ r : Fin N, finNext r = v.1 ∧ Sum.inr (r, v.2) ∈ E then 1 else 0)
  rw [hfilt, Finset.card_filter, Fin.sum_univ_four]
  simp only [mem_torusVertexExternalLegs, Fin.reduceEq, false_and, true_and, false_or, or_false]

private lemma mem_torusVertexExternalLegs_zero {N M : ℕ} (E : Finset (TorusEdge N M))
    (v : Fin N × Fin M) : (0 : Fin 4) ∈ torusVertexExternalLegs E v ↔ Sum.inl v ∈ E := by
  simp [mem_torusVertexExternalLegs]

private lemma mem_torusVertexExternalLegs_one {N M : ℕ} (E : Finset (TorusEdge N M))
    (v : Fin N × Fin M) :
    (1 : Fin 4) ∈ torusVertexExternalLegs E v ↔ Sum.inl (v.1, finPrev v.2) ∈ E := by
  rw [mem_torusVertexExternalLegs]
  refine ⟨fun h ↦ ?_, fun hmem ↦ Or.inr (Or.inl ⟨rfl, finPrev v.2, finNext_finPrev v.2, hmem⟩)⟩
  rcases h with ⟨h0, _⟩ | ⟨_, c, hc, hmem⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
  · exact absurd h0 (by decide)
  · exact (show c = finPrev v.2 from
      (finNext_bijective M).1 (hc.trans (finNext_finPrev v.2).symm)) ▸ hmem
  · exact absurd h2 (by decide)
  · exact absurd h3 (by decide)

private lemma mem_torusVertexExternalLegs_two {N M : ℕ} (E : Finset (TorusEdge N M))
    (v : Fin N × Fin M) : (2 : Fin 4) ∈ torusVertexExternalLegs E v ↔ Sum.inr v ∈ E := by
  simp [mem_torusVertexExternalLegs]

private lemma mem_torusVertexExternalLegs_three {N M : ℕ} (E : Finset (TorusEdge N M))
    (v : Fin N × Fin M) :
    (3 : Fin 4) ∈ torusVertexExternalLegs E v ↔ Sum.inr (finPrev v.1, v.2) ∈ E := by
  rw [mem_torusVertexExternalLegs]
  refine ⟨fun h ↦ ?_,
    fun hmem ↦ Or.inr (Or.inr (Or.inr ⟨rfl, finPrev v.1, finNext_finPrev v.1, hmem⟩))⟩
  rcases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, r, hr, hmem⟩
  · exact absurd h0 (by decide)
  · exact absurd h1 (by decide)
  · exact absurd h2 (by decide)
  · exact (show r = finPrev v.1 from
      (finNext_bijective N).1 (hr.trans (finNext_finPrev v.1).symm)) ▸ hmem

private lemma fisherEdge_symm (a b : Fin 6) : fisherEdge a b = fisherEdge b a := by
  rw [Bool.eq_iff_iff, fisherEdge_eq_true_iff, fisherEdge_eq_true_iff]
  have h := congrFun (congrFun (Matrix.isAlternating_iff.mp fisherCluster6_isAlternating).1 a) b
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
  rw [h, neg_ne_zero]

private lemma fisherEdge_not_zero_one (a b : Fin 6) (h : fisherEdge a b = true) :
    ¬((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)) := by
  rw [fisherEdge_eq_true_iff, fisherCluster6_def] at h
  rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp at h

private lemma fin4_eq_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;> simp

private lemma fisher6Rem_closed {N M : ℕ}
    {D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6)}
    (hD : IsFisher6DimerMatching N M D) (v : Fin N × Fin M) {a : Fin 6}
    (ha : ∀ x ∈ torusVertexExternalLegs (fisher6ToTorusEdges D) v, a ≠ x.castAdd 2) :
    ∃ b : Fin 6, D.val (v, a) = (v, b) ∧ fisherEdge a b = true ∧
      (∀ x ∈ torusVertexExternalLegs (fisher6ToTorusEdges D) v, b ≠ x.castAdd 2) := by
  have hc := hD (v, a)
  dsimp only at hc
  rcases hc with ⟨hv1, hedge⟩ | ⟨hv1, hfn, ha0, hb1⟩ | ⟨hv1, hfn, ha1, hb0⟩ |
      ⟨hv2, hfn, ha2, hb3⟩ | ⟨hv2, hfn, ha3, hb2⟩
  · have hDa : D.val (v, a) = (v, (D.val (v, a)).2) := Prod.ext hv1.symm rfl
    refine ⟨(D.val (v, a)).2, hDa, hedge, fun x hx hbx ↦ ?_⟩
    have hDab : D.val (v, x.castAdd 2) = (v, a) := by rw [← hbx, ← hDa, D.apply_apply]
    rcases fin4_eq_cases x with rfl | rfl | rfl | rfl
    · have hbx0 : (D.val (v, a)).2 = 0 := hbx; rw [hbx0] at hedge
      have hmem := (mem_fisher6ToTorusEdges_inl D v).mp
        ((mem_torusVertexExternalLegs_zero _ v).mp hx)
      change D.val (v, 0) = (v, a) at hDab; rw [hmem] at hDab
      exact fisherEdge_not_zero_one a 0 hedge (Or.inr (Or.inl ⟨congrArg Prod.snd hDab.symm, rfl⟩))
    · have hbx1 : (D.val (v, a)).2 = 1 := hbx; rw [hbx1] at hedge
      have hmem := (mem_fisher6ToTorusEdges_inl D _).mp
        ((mem_torusVertexExternalLegs_one _ v).mp hx)
      have h' : D.val (v, 1) = ((v.1, finPrev v.2), 0) :=
        D.apply_eq_of_apply_eq (by simpa [finNext_finPrev] using hmem)
      change D.val (v, 1) = (v, a) at hDab; rw [h'] at hDab
      exact fisherEdge_not_zero_one a 1 hedge (Or.inl ⟨congrArg Prod.snd hDab.symm, rfl⟩)
    · have hbx2 : (D.val (v, a)).2 = 2 := hbx; rw [hbx2] at hedge
      have hmem := (mem_fisher6ToTorusEdges_inr D v).mp
        ((mem_torusVertexExternalLegs_two _ v).mp hx)
      change D.val (v, 2) = (v, a) at hDab; rw [hmem] at hDab
      exact fisherEdge_not_zero_one a 2 hedge
        (Or.inr (Or.inr (Or.inr ⟨congrArg Prod.snd hDab.symm, rfl⟩)))
    · have hbx3 : (D.val (v, a)).2 = 3 := hbx; rw [hbx3] at hedge
      have hmem := (mem_fisher6ToTorusEdges_inr D _).mp
        ((mem_torusVertexExternalLegs_three _ v).mp hx)
      have h' : D.val (v, 3) = ((finPrev v.1, v.2), 2) :=
        D.apply_eq_of_apply_eq (by simpa [finNext_finPrev] using hmem)
      change D.val (v, 3) = (v, a) at hDab; rw [h'] at hDab
      exact fisherEdge_not_zero_one a 3 hedge
        (Or.inr (Or.inr (Or.inl ⟨congrArg Prod.snd hDab.symm, rfl⟩)))
  · have hD0 : D.val (v, 0) = ((v.1, finNext v.2), 1) := by
      rw [← ha0]; exact Prod.ext (Prod.ext hv1.symm hfn.symm) hb1
    exact absurd ha0 (ha 0 ((mem_torusVertexExternalLegs_zero _ v).mpr
      ((mem_fisher6ToTorusEdges_inl _ v).mpr hD0)))
  · have hcol : (D.val (v, a)).1.2 = finPrev v.2 :=
      (finNext_bijective M).1 (hfn.trans (finNext_finPrev v.2).symm)
    have hD0 : D.val ((v.1, finPrev v.2), 0) = (v, 1) := D.apply_eq_of_apply_eq <| by
      rw [← ha1]; exact Prod.ext (Prod.ext hv1.symm hcol) hb0
    exact absurd ha1 (ha 1 ((mem_torusVertexExternalLegs_one _ v).mpr
      ((mem_fisher6ToTorusEdges_inl _ _).mpr (by simpa [finNext_finPrev] using hD0))))
  · have hD2 : D.val (v, 2) = ((finNext v.1, v.2), 3) := by
      rw [← ha2]; exact Prod.ext (Prod.ext hfn.symm hv2.symm) hb3
    exact absurd ha2 (ha 2 ((mem_torusVertexExternalLegs_two _ v).mpr
      ((mem_fisher6ToTorusEdges_inr _ v).mpr hD2)))
  · have hrow : (D.val (v, a)).1.1 = finPrev v.1 :=
      (finNext_bijective N).1 (hfn.trans (finNext_finPrev v.1).symm)
    have hD2 : D.val ((finPrev v.1, v.2), 2) = (v, 3) := D.apply_eq_of_apply_eq <| by
      rw [← ha3]; exact Prod.ext (Prod.ext hrow hv2.symm) hb2
    exact absurd ha3 (ha 3 ((mem_torusVertexExternalLegs_three _ v).mpr
      ((mem_fisher6ToTorusEdges_inr _ _).mpr (by simpa [finNext_finPrev] using hD2))))

private noncomputable def fisher6RestrictSite {N M : ℕ}
    {D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6)}
    (hD : IsFisher6DimerMatching N M D) (v : Fin N × Fin M) :
    TauCeti.PerfectMatching
      (FisherClusterRem (torusVertexExternalLegs (fisher6ToTorusEdges D) v)) :=
  TauCeti.PerfectMatching.ofInvolutive
    (f := fun a ↦ ⟨Classical.choose (fisher6Rem_closed hD v a.prop),
      (Classical.choose_spec (fisher6Rem_closed hD v a.prop)).2.2⟩)
    (fun a ↦ Subtype.ext <| by
      have ha1 := (Classical.choose_spec (fisher6Rem_closed hD v a.prop)).1
      have hb := (Classical.choose_spec (fisher6Rem_closed hD v a.prop)).2.2
      have hb1 := (Classical.choose_spec (fisher6Rem_closed hD v hb)).1
      exact congrArg Prod.snd (show (v, Classical.choose (fisher6Rem_closed hD v hb)) =
        (v, a.val) by rw [← hb1, ← ha1, D.apply_apply]))
    (fun a h ↦ by
      have ha1 := (Classical.choose_spec (fisher6Rem_closed hD v a.prop)).1
      have heq : Classical.choose (fisher6Rem_closed hD v a.prop) = a.val := congrArg Subtype.val h
      rw [heq] at ha1; exact D.apply_ne (v, a.val) ha1)

private lemma fisher6RestrictSite_apply {N M : ℕ}
    {D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6)}
    (hD : IsFisher6DimerMatching N M D) (v : Fin N × Fin M)
    (a : FisherClusterRem (torusVertexExternalLegs (fisher6ToTorusEdges D) v)) :
    ((fisher6RestrictSite hD v).val a).val = Classical.choose (fisher6Rem_closed hD v a.prop) :=
  congrArg Subtype.val (TauCeti.PerfectMatching.ofInvolutive_apply _ _ a)

private lemma fisher6RestrictSite_mem {N M : ℕ}
    {D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6)}
    (hD : IsFisher6DimerMatching N M D) (v : Fin N × Fin M) :
    fisher6RestrictSite hD v ∈
      fisherInternalMatchings (torusVertexExternalLegs (fisher6ToTorusEdges D) v) := by
  rw [mem_fisherInternalMatchings]
  intro a; rw [fisher6RestrictSite_apply, ← fisherEdge_eq_true_iff]
  exact (Classical.choose_spec (fisher6Rem_closed hD v a.prop)).2.1

/-- The torus bond set extracted from any valid 6-site Fisher dimer matching is a closed
Eulerian polygon configuration. -/
theorem isClosedPolygon_fisher6ToTorusEdges {N M : ℕ}
    {D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6)}
    (hD : IsFisher6DimerMatching N M D) :
    IsClosedPolygon (fisher6ToTorusEdges D) := by
  intro v
  have hne : (fisherInternalMatchings (torusVertexExternalLegs (fisher6ToTorusEdges D) v)).card ≠
      0 :=
    Finset.card_ne_zero_of_mem (fisher6RestrictSite_mem hD v)
  rw [card_fisherInternalMatchings] at hne
  have hev : Even (torusVertexExternalLegs (fisher6ToTorusEdges D) v).card := by
    by_contra hodd; simp [hodd] at hne
  rwa [← card_torusVertexExternalLegs]

private noncomputable def internalMatchingOfPolygon {N M : ℕ}
    (E : Finset (TorusEdge N M)) (hE : IsClosedPolygon E) (v : Fin N × Fin M) :
    TauCeti.PerfectMatching (FisherClusterRem (torusVertexExternalLegs E v)) :=
  Classical.choose
    (Finset.card_eq_one.mp (card_fisherInternalMatchings_of_isClosedPolygon hE v))

private lemma internalMatchingOfPolygon_spec {N M : ℕ}
    (E : Finset (TorusEdge N M)) (hE : IsClosedPolygon E) (v : Fin N × Fin M) :
    fisherInternalMatchings (torusVertexExternalLegs E v) =
      {internalMatchingOfPolygon E hE v} :=
  Classical.choose_spec
    (Finset.card_eq_one.mp (card_fisherInternalMatchings_of_isClosedPolygon hE v))

private noncomputable def polyToMatchingFun {N M : ℕ} (E : Finset (TorusEdge N M))
    (hE : IsClosedPolygon E) (u : (Fin N × Fin M) × Fin 6) : (Fin N × Fin M) × Fin 6 :=
  if ha : ∀ x ∈ torusVertexExternalLegs E u.1, u.2 ≠ x.castAdd 2 then
    (u.1, ((internalMatchingOfPolygon E hE u.1).val ⟨u.2, ha⟩).val)
  else if u.2 = 0 then ((u.1.1, finNext u.1.2), 1)
  else if u.2 = 1 then ((u.1.1, finPrev u.1.2), 0)
  else if u.2 = 2 then ((finNext u.1.1, u.1.2), 3)
  else ((finPrev u.1.1, u.1.2), 2)

private lemma polyToMatchingFun_internal {N M : ℕ} (E : Finset (TorusEdge N M))
    (hE : IsClosedPolygon E) {v : Fin N × Fin M} {a : Fin 6}
    (ha : ∀ x ∈ torusVertexExternalLegs E v, a ≠ x.castAdd 2) :
    polyToMatchingFun E hE (v, a) =
      (v, ((internalMatchingOfPolygon E hE v).val ⟨a, ha⟩).val) := by
  rw [polyToMatchingFun]; dsimp only; split_ifs; rfl

private lemma polyToMatchingFun_zero {N M : ℕ} (E : Finset (TorusEdge N M))
    (hE : IsClosedPolygon E) {v : Fin N × Fin M}
    (hv : (0 : Fin 4) ∈ torusVertexExternalLegs E v) :
    polyToMatchingFun E hE (v, 0) = ((v.1, finNext v.2), 1) := by
  rw [polyToMatchingFun, dite_eq_right_iff.mpr fun h ↦ absurd rfl (h 0 hv)]; simp

private lemma polyToMatchingFun_one {N M : ℕ} (E : Finset (TorusEdge N M))
    (hE : IsClosedPolygon E) {v : Fin N × Fin M}
    (hv : (1 : Fin 4) ∈ torusVertexExternalLegs E v) :
    polyToMatchingFun E hE (v, 1) = ((v.1, finPrev v.2), 0) := by
  rw [polyToMatchingFun, dite_eq_right_iff.mpr fun h ↦ absurd rfl (h 1 hv)]; simp

private lemma polyToMatchingFun_two {N M : ℕ} (E : Finset (TorusEdge N M))
    (hE : IsClosedPolygon E) {v : Fin N × Fin M}
    (hv : (2 : Fin 4) ∈ torusVertexExternalLegs E v) :
    polyToMatchingFun E hE (v, 2) = ((finNext v.1, v.2), 3) := by
  rw [polyToMatchingFun, dite_eq_right_iff.mpr fun h ↦ absurd rfl (h 2 hv)]; simp

private lemma polyToMatchingFun_three {N M : ℕ} (E : Finset (TorusEdge N M))
    (hE : IsClosedPolygon E) {v : Fin N × Fin M}
    (hv : (3 : Fin 4) ∈ torusVertexExternalLegs E v) :
    polyToMatchingFun E hE (v, 3) = ((finPrev v.1, v.2), 2) := by
  rw [polyToMatchingFun, dite_eq_right_iff.mpr fun h ↦ absurd rfl (h 3 hv)]; simp

private lemma polyToMatchingFun_involutive {N M : ℕ} (E : Finset (TorusEdge N M))
    (hE : IsClosedPolygon E) : Function.Involutive (polyToMatchingFun E hE) := by
  intro ⟨v, a⟩
  by_cases ha : ∀ x ∈ torusVertexExternalLegs E v, a ≠ x.castAdd 2
  · set b := (internalMatchingOfPolygon E hE v).val ⟨a, ha⟩
    rw [polyToMatchingFun_internal E hE ha, polyToMatchingFun_internal E hE b.prop]
    exact Prod.ext rfl
      (congrArg Subtype.val ((internalMatchingOfPolygon E hE v).apply_apply ⟨a, ha⟩))
  · have hEx : ∃ x ∈ torusVertexExternalLegs E v, a = x.castAdd 2 := by
      push Not at ha; exact ha
    rcases hEx with ⟨x, hx, rfl⟩
    rcases fin4_eq_cases x with rfl | rfl | rfl | rfl
    · have hmem' : (1 : Fin 4) ∈ torusVertexExternalLegs E (v.1, finNext v.2) :=
        (mem_torusVertexExternalLegs_one E _).mpr
          (by simpa [finPrev_finNext] using (mem_torusVertexExternalLegs_zero E v).mp hx)
      change polyToMatchingFun E hE (polyToMatchingFun E hE (v, 0)) = (v, 0)
      rw [polyToMatchingFun_zero E hE hx, polyToMatchingFun_one E hE hmem', finPrev_finNext]
    · have hmem' : (0 : Fin 4) ∈ torusVertexExternalLegs E (v.1, finPrev v.2) :=
        (mem_torusVertexExternalLegs_zero E _).mpr
          ((mem_torusVertexExternalLegs_one E v).mp hx)
      change polyToMatchingFun E hE (polyToMatchingFun E hE (v, 1)) = (v, 1)
      rw [polyToMatchingFun_one E hE hx, polyToMatchingFun_zero E hE hmem', finNext_finPrev]
    · have hmem' : (3 : Fin 4) ∈ torusVertexExternalLegs E (finNext v.1, v.2) :=
        (mem_torusVertexExternalLegs_three E _).mpr
          (by simpa [finPrev_finNext] using (mem_torusVertexExternalLegs_two E v).mp hx)
      change polyToMatchingFun E hE (polyToMatchingFun E hE (v, 2)) = (v, 2)
      rw [polyToMatchingFun_two E hE hx, polyToMatchingFun_three E hE hmem', finPrev_finNext]
    · have hmem' : (2 : Fin 4) ∈ torusVertexExternalLegs E (finPrev v.1, v.2) :=
        (mem_torusVertexExternalLegs_two E _).mpr
          ((mem_torusVertexExternalLegs_three E v).mp hx)
      change polyToMatchingFun E hE (polyToMatchingFun E hE (v, 3)) = (v, 3)
      rw [polyToMatchingFun_three E hE hx, polyToMatchingFun_two E hE hmem', finNext_finPrev]

private lemma polyToMatchingFun_ne {N M : ℕ} (E : Finset (TorusEdge N M))
    (hE : IsClosedPolygon E) (u : (Fin N × Fin M) × Fin 6) :
    polyToMatchingFun E hE u ≠ u := by
  rcases u with ⟨v, a⟩
  by_cases ha : ∀ x ∈ torusVertexExternalLegs E v, a ≠ x.castAdd 2
  · rw [polyToMatchingFun_internal E hE ha]
    intro h
    exact (internalMatchingOfPolygon E hE v).apply_ne ⟨a, ha⟩ (Subtype.ext (congrArg Prod.snd h))
  · have hEx : ∃ x ∈ torusVertexExternalLegs E v, a = x.castAdd 2 := by
      push Not at ha; exact ha
    rcases hEx with ⟨x, hx, rfl⟩
    rcases fin4_eq_cases x with rfl | rfl | rfl | rfl <;> intro h <;>
      have h2 := congrArg Prod.snd h
    · rw [show Fin.castAdd 2 (0 : Fin 4) = 0 from rfl, polyToMatchingFun_zero E hE hx] at h2
      simp at h2
    · rw [show Fin.castAdd 2 (1 : Fin 4) = 1 from rfl, polyToMatchingFun_one E hE hx] at h2
      simp at h2
    · rw [show Fin.castAdd 2 (2 : Fin 4) = 2 from rfl, polyToMatchingFun_two E hE hx] at h2
      simp at h2
    · rw [show Fin.castAdd 2 (3 : Fin 4) = 3 from rfl, polyToMatchingFun_three E hE hx] at h2
      simp at h2

private noncomputable def polyToMatching {N M : ℕ} (E : Finset (TorusEdge N M))
    (hE : IsClosedPolygon E) : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6) :=
  TauCeti.PerfectMatching.ofInvolutive (polyToMatchingFun_involutive E hE)
    (polyToMatchingFun_ne E hE)

private lemma polyToMatching_apply {N M : ℕ} (E : Finset (TorusEdge N M))
    (hE : IsClosedPolygon E) (u : (Fin N × Fin M) × Fin 6) :
    (polyToMatching E hE).val u = polyToMatchingFun E hE u :=
  TauCeti.PerfectMatching.ofInvolutive_apply _ _ u

private lemma polyToMatching_isValid {N M : ℕ} (E : Finset (TorusEdge N M))
    (hE : IsClosedPolygon E) : IsFisher6DimerMatching N M (polyToMatching E hE) := by
  intro ⟨v, a⟩; dsimp only; rw [polyToMatching_apply]
  by_cases ha : ∀ x ∈ torusVertexExternalLegs E v, a ≠ x.castAdd 2
  · left; rw [polyToMatchingFun_internal E hE ha, fisherEdge_eq_true_iff]
    refine ⟨rfl, ?_⟩
    have hmem : internalMatchingOfPolygon E hE v ∈
        fisherInternalMatchings (torusVertexExternalLegs E v) := by
      rw [internalMatchingOfPolygon_spec]; exact Finset.mem_singleton_self _
    exact (mem_fisherInternalMatchings.mp hmem) ⟨a, ha⟩
  · have hEx : ∃ x ∈ torusVertexExternalLegs E v, a = x.castAdd 2 := by
      push Not at ha; exact ha
    rcases hEx with ⟨x, hx, rfl⟩
    rcases fin4_eq_cases x with rfl | rfl | rfl | rfl
    · right; left; rw [show Fin.castAdd 2 (0 : Fin 4) = 0 from rfl, polyToMatchingFun_zero E hE hx]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · right; right; left
      rw [show Fin.castAdd 2 (1 : Fin 4) = 1 from rfl, polyToMatchingFun_one E hE hx]
      exact ⟨rfl, finNext_finPrev v.2, rfl, rfl⟩
    · right; right; right; left
      rw [show Fin.castAdd 2 (2 : Fin 4) = 2 from rfl, polyToMatchingFun_two E hE hx]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · right; right; right; right
      rw [show Fin.castAdd 2 (3 : Fin 4) = 3 from rfl, polyToMatchingFun_three E hE hx]
      exact ⟨rfl, finNext_finPrev v.1, rfl, rfl⟩

private lemma fisher6ToTorusEdges_polyToMatching {N M : ℕ} (E : Finset (TorusEdge N M))
    (hE : IsClosedPolygon E) : fisher6ToTorusEdges (polyToMatching E hE) = E := by
  ext e
  rcases e with p | p
  · rw [mem_fisher6ToTorusEdges_inl, polyToMatching_apply]
    by_cases hp : Sum.inl p ∈ E
    · rw [polyToMatchingFun_zero E hE ((mem_torusVertexExternalLegs_zero E p).mpr hp)]
      exact iff_of_true rfl hp
    · have ha : ∀ x ∈ torusVertexExternalLegs E p, (0 : Fin 6) ≠ x.castAdd 2 :=
        fun x hx h0 ↦ by
          rcases fin4_eq_cases x with rfl | rfl | rfl | rfl
          · exact hp ((mem_torusVertexExternalLegs_zero E p).mp hx)
          all_goals cases h0
      rw [polyToMatchingFun_internal E hE ha]
      refine iff_of_false (fun heq ↦ ?_) hp
      have hmem : internalMatchingOfPolygon E hE p ∈
          fisherInternalMatchings (torusVertexExternalLegs E p) := by
        rw [internalMatchingOfPolygon_spec]; exact Finset.mem_singleton_self _
      have hf := (mem_fisherInternalMatchings.mp hmem) ⟨0, ha⟩
      have hb1 : ((internalMatchingOfPolygon E hE p).val ⟨0, ha⟩).val = 1 :=
        congrArg Prod.snd heq
      rw [hb1, fisherCluster6_def] at hf; simp at hf
  · rw [mem_fisher6ToTorusEdges_inr, polyToMatching_apply]
    by_cases hp : Sum.inr p ∈ E
    · rw [polyToMatchingFun_two E hE ((mem_torusVertexExternalLegs_two E p).mpr hp)]
      exact iff_of_true rfl hp
    · have ha : ∀ x ∈ torusVertexExternalLegs E p, (2 : Fin 6) ≠ x.castAdd 2 :=
        fun x hx h2 ↦ by
          rcases fin4_eq_cases x with rfl | rfl | rfl | rfl
          · cases h2
          · cases h2
          · exact hp ((mem_torusVertexExternalLegs_two E p).mp hx)
          · cases h2
      rw [polyToMatchingFun_internal E hE ha]
      refine iff_of_false (fun heq ↦ ?_) hp
      have hmem : internalMatchingOfPolygon E hE p ∈
          fisherInternalMatchings (torusVertexExternalLegs E p) := by
        rw [internalMatchingOfPolygon_spec]; exact Finset.mem_singleton_self _
      have hf := (mem_fisherInternalMatchings.mp hmem) ⟨2, ha⟩
      have hb3 : ((internalMatchingOfPolygon E hE p).val ⟨2, ha⟩).val = 3 :=
        congrArg Prod.snd heq
      rw [hb3, fisherCluster6_def] at hf; simp at hf

private lemma polyToMatching_fisher6ToTorusEdges {N M : ℕ}
    {D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6)}
    (hD : IsFisher6DimerMatching N M D) :
    polyToMatching (fisher6ToTorusEdges D) (isClosedPolygon_fisher6ToTorusEdges hD) = D := by
  refine Subtype.ext (Equiv.ext fun ⟨v, a⟩ ↦ ?_)
  change (polyToMatching (fisher6ToTorusEdges D)
    (isClosedPolygon_fisher6ToTorusEdges hD)).val (v, a) = D.val (v, a)
  rw [polyToMatching_apply]
  set E := fisher6ToTorusEdges D
  set hE := isClosedPolygon_fisher6ToTorusEdges hD
  by_cases ha : ∀ x ∈ torusVertexExternalLegs E v, a ≠ x.castAdd 2
  · rw [polyToMatchingFun_internal E hE ha]
    have hmem : fisher6RestrictSite hD v ∈
        fisherInternalMatchings (torusVertexExternalLegs E v) :=
      fisher6RestrictSite_mem hD v
    rw [internalMatchingOfPolygon_spec E hE v, Finset.mem_singleton] at hmem
    rw [← hmem, fisher6RestrictSite_apply]
    exact (Classical.choose_spec (fisher6Rem_closed hD v ha)).1.symm
  · have hEx : ∃ x ∈ torusVertexExternalLegs E v, a = x.castAdd 2 := by
      push Not at ha; exact ha
    rcases hEx with ⟨x, hx, rfl⟩
    rcases fin4_eq_cases x with rfl | rfl | rfl | rfl
    · rw [show Fin.castAdd 2 (0 : Fin 4) = 0 from rfl, polyToMatchingFun_zero E hE hx]
      exact ((mem_fisher6ToTorusEdges_inl D v).mp
        ((mem_torusVertexExternalLegs_zero E v).mp hx)).symm
    · rw [show Fin.castAdd 2 (1 : Fin 4) = 1 from rfl, polyToMatchingFun_one E hE hx]
      have hmem := (mem_fisher6ToTorusEdges_inl D (v.1, finPrev v.2)).mp
        ((mem_torusVertexExternalLegs_one E v).mp hx)
      exact (D.apply_eq_of_apply_eq (by simpa [finNext_finPrev] using hmem)).symm
    · rw [show Fin.castAdd 2 (2 : Fin 4) = 2 from rfl, polyToMatchingFun_two E hE hx]
      exact ((mem_fisher6ToTorusEdges_inr D v).mp
        ((mem_torusVertexExternalLegs_two E v).mp hx)).symm
    · rw [show Fin.castAdd 2 (3 : Fin 4) = 3 from rfl, polyToMatchingFun_three E hE hx]
      have hmem := (mem_fisher6ToTorusEdges_inr D (finPrev v.1, v.2)).mp
        ((mem_torusVertexExternalLegs_three E v).mp hx)
      exact (D.apply_eq_of_apply_eq (by simpa [finNext_finPrev] using hmem)).symm

/-- **Global bijection** between closed Eulerian polygons on `TorusEdge N M` and valid 6-site
Fisher dimer matchings on `(Fin N × Fin M) × Fin 6`, valid for all `N M : ℕ`. -/
noncomputable def fisher6PolygonEquiv (N M : ℕ) :
    {E : Finset (TorusEdge N M) // IsClosedPolygon E} ≃
      {D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6) //
        IsFisher6DimerMatching N M D} where
  toFun E := ⟨polyToMatching E.1 E.2, polyToMatching_isValid E.1 E.2⟩
  invFun D := ⟨fisher6ToTorusEdges D.1, isClosedPolygon_fisher6ToTorusEdges D.2⟩
  left_inv E := Subtype.ext (fisher6ToTorusEdges_polyToMatching E.1 E.2)
  right_inv D := Subtype.ext (polyToMatching_fisher6ToTorusEdges D.2)

/-- Extracting torus edges from `fisher6PolygonEquiv N M E` recovers `E`. -/
@[simp]
theorem fisher6ToTorusEdges_fisher6PolygonEquiv (N M : ℕ)
    (E : {E : Finset (TorusEdge N M) // IsClosedPolygon E}) :
    fisher6ToTorusEdges (fisher6PolygonEquiv N M E).1 = E.1 := by
  rw [fisher6PolygonEquiv]; exact fisher6ToTorusEdges_polyToMatching E.1 E.2

/-- Inverse map of `fisher6PolygonEquiv` extracts `fisher6ToTorusEdges`. -/
@[simp]
theorem fisher6PolygonEquiv_symm_coe (N M : ℕ)
    (D : {D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6) //
      IsFisher6DimerMatching N M D}) :
    ((fisher6PolygonEquiv N M).symm D).1 = fisher6ToTorusEdges D.1 := by
  rw [fisher6PolygonEquiv]; rfl

/-- Symmetric dimer weight matrix on the 6-site Fisher lattice `(Fin N × Fin M) × Fin 6`,
assigning weight `z₁` to horizontal `0 ↔ 1` bonds, `z₂` to vertical `2 ↔ 3` bonds, and `1` to
internal `fisherEdge` bonds. -/
def fisher6WeightMatrix (N M : ℕ) (z₁ z₂ : ℝ) :
    Matrix ((Fin N × Fin M) × Fin 6) ((Fin N × Fin M) × Fin 6) ℝ :=
  Matrix.of fun u v ↦
    if u.1.1 = v.1.1 ∧ ((finNext u.1.2 = v.1.2 ∧ u.2 = 0 ∧ v.2 = 1) ∨
        (finNext v.1.2 = u.1.2 ∧ u.2 = 1 ∧ v.2 = 0)) then z₁
    else if u.1.2 = v.1.2 ∧ ((finNext u.1.1 = v.1.1 ∧ u.2 = 2 ∧ v.2 = 3) ∨
        (finNext v.1.1 = u.1.1 ∧ u.2 = 3 ∧ v.2 = 2)) then z₂
    else if u.1 = v.1 ∧ fisherEdge u.2 v.2 = true then 1
    else 0

/-- Symmetry `(fisher6WeightMatrix N M z₁ z₂)ᵀ = fisher6WeightMatrix N M z₁ z₂`. -/
theorem fisher6WeightMatrix_transpose (N M : ℕ) (z₁ z₂ : ℝ) :
    (fisher6WeightMatrix N M z₁ z₂)ᵀ = fisher6WeightMatrix N M z₁ z₂ := by
  ext u v; unfold fisher6WeightMatrix; simp only [Matrix.transpose_apply, Matrix.of_apply]
  have h1 : (v.1.1 = u.1.1 ∧ ((finNext v.1.2 = u.1.2 ∧ v.2 = 0 ∧ u.2 = 1) ∨
      (finNext u.1.2 = v.1.2 ∧ v.2 = 1 ∧ u.2 = 0))) ↔
      (u.1.1 = v.1.1 ∧ ((finNext u.1.2 = v.1.2 ∧ u.2 = 0 ∧ v.2 = 1) ∨
      (finNext v.1.2 = u.1.2 ∧ u.2 = 1 ∧ v.2 = 0))) := by
    constructor <;> rintro ⟨ha, ⟨hb, h0, h1⟩ | ⟨hb, h1, h0⟩⟩ <;>
      [exact ⟨ha.symm, Or.inr ⟨hb, h1, h0⟩⟩; exact ⟨ha.symm, Or.inl ⟨hb, h0, h1⟩⟩;
       exact ⟨ha.symm, Or.inr ⟨hb, h1, h0⟩⟩; exact ⟨ha.symm, Or.inl ⟨hb, h0, h1⟩⟩]
  have h2 : (v.1.2 = u.1.2 ∧ ((finNext v.1.1 = u.1.1 ∧ v.2 = 2 ∧ u.2 = 3) ∨
      (finNext u.1.1 = v.1.1 ∧ v.2 = 3 ∧ u.2 = 2))) ↔
      (u.1.2 = v.1.2 ∧ ((finNext u.1.1 = v.1.1 ∧ u.2 = 2 ∧ v.2 = 3) ∨
      (finNext v.1.1 = u.1.1 ∧ u.2 = 3 ∧ v.2 = 2))) := by
    constructor <;> rintro ⟨ha, ⟨hb, h2, h3⟩ | ⟨hb, h3, h2⟩⟩ <;>
      [exact ⟨ha.symm, Or.inr ⟨hb, h3, h2⟩⟩; exact ⟨ha.symm, Or.inl ⟨hb, h2, h3⟩⟩;
       exact ⟨ha.symm, Or.inr ⟨hb, h3, h2⟩⟩; exact ⟨ha.symm, Or.inl ⟨hb, h2, h3⟩⟩]
  have h3 : (v.1 = u.1 ∧ fisherEdge v.2 u.2 = true) ↔
      (u.1 = v.1 ∧ fisherEdge u.2 v.2 = true) := by
    rw [eq_comm (a := v.1), fisherEdge_symm]
  simp only [h1, h2, h3]

private lemma fisher6WeightMatrix_eq_zero_of_not_valid {N M : ℕ} (z₁ z₂ : ℝ)
    {u v : (Fin N × Fin M) × Fin 6}
    (h : ¬((u.1 = v.1 ∧ fisherEdge u.2 v.2 = true) ∨
      (u.1.1 = v.1.1 ∧ finNext u.1.2 = v.1.2 ∧ u.2 = 0 ∧ v.2 = 1) ∨
      (u.1.1 = v.1.1 ∧ finNext v.1.2 = u.1.2 ∧ u.2 = 1 ∧ v.2 = 0) ∨
      (u.1.2 = v.1.2 ∧ finNext u.1.1 = v.1.1 ∧ u.2 = 2 ∧ v.2 = 3) ∨
      (u.1.2 = v.1.2 ∧ finNext v.1.1 = u.1.1 ∧ u.2 = 3 ∧ v.2 = 2))) :
    fisher6WeightMatrix N M z₁ z₂ u v = 0 := by
  unfold fisher6WeightMatrix; rw [Matrix.of_apply]
  split_ifs with h1 h2 h3
  · rcases h1 with ⟨ha, hb | hb⟩
    · exact absurd (Or.inr (Or.inl ⟨ha, hb⟩)) h
    · exact absurd (Or.inr (Or.inr (Or.inl ⟨ha, hb⟩))) h
  · rcases h2 with ⟨ha, hb | hb⟩
    · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha, hb⟩)))) h
    · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hb⟩)))) h
  · exact absurd (Or.inl h3) h
  · rfl

private lemma fisher6WeightMatrix_eq_z1 {N M : ℕ} (z₁ z₂ : ℝ)
    {u v : (Fin N × Fin M) × Fin 6}
    (h : u.1.1 = v.1.1 ∧ ((finNext u.1.2 = v.1.2 ∧ u.2 = 0 ∧ v.2 = 1) ∨
      (finNext v.1.2 = u.1.2 ∧ u.2 = 1 ∧ v.2 = 0))) :
    fisher6WeightMatrix N M z₁ z₂ u v = z₁ := by
  unfold fisher6WeightMatrix; rw [Matrix.of_apply]
  split_ifs <;> rfl

private lemma fisher6WeightMatrix_eq_z2 {N M : ℕ} (z₁ z₂ : ℝ)
    {u v : (Fin N × Fin M) × Fin 6}
    (h : u.1.2 = v.1.2 ∧ ((finNext u.1.1 = v.1.1 ∧ u.2 = 2 ∧ v.2 = 3) ∨
      (finNext v.1.1 = u.1.1 ∧ u.2 = 3 ∧ v.2 = 2))) :
    fisher6WeightMatrix N M z₁ z₂ u v = z₂ := by
  have _hnot1 : ¬(u.1.1 = v.1.1 ∧ ((finNext u.1.2 = v.1.2 ∧ u.2 = 0 ∧ v.2 = 1) ∨
      (finNext v.1.2 = u.1.2 ∧ u.2 = 1 ∧ v.2 = 0))) := by
    rcases h with ⟨_, ⟨_, hu, _⟩ | ⟨_, hu, _⟩⟩ <;> simp [hu]
  unfold fisher6WeightMatrix; rw [Matrix.of_apply]
  split_ifs <;> first | rfl | contradiction

private lemma fisher6WeightMatrix_eq_one {N M : ℕ} (z₁ z₂ : ℝ)
    {u v : (Fin N × Fin M) × Fin 6} (h : u.1 = v.1 ∧ fisherEdge u.2 v.2 = true) :
    fisher6WeightMatrix N M z₁ z₂ u v = 1 := by
  have hbad := fisherEdge_not_zero_one u.2 v.2 h.2
  have _hnot1 : ¬(u.1.1 = v.1.1 ∧ ((finNext u.1.2 = v.1.2 ∧ u.2 = 0 ∧ v.2 = 1) ∨
      (finNext v.1.2 = u.1.2 ∧ u.2 = 1 ∧ v.2 = 0))) := fun ⟨_, hc⟩ ↦ hbad <| by
    rcases hc with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
  have _hnot2 : ¬(u.1.2 = v.1.2 ∧ ((finNext u.1.1 = v.1.1 ∧ u.2 = 2 ∧ v.2 = 3) ∨
      (finNext v.1.1 = u.1.1 ∧ u.2 = 3 ∧ v.2 = 2))) := fun ⟨_, hc⟩ ↦ hbad <| by
    rcases hc with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
  unfold fisher6WeightMatrix; rw [Matrix.of_apply]
  split_ifs <;> first | rfl | contradiction

private def isHorizStep {N M : ℕ}
    (D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6))
    (u : (Fin N × Fin M) × Fin 6) : Prop :=
  let v := D.val u
  u.1.1 = v.1.1 ∧ ((finNext u.1.2 = v.1.2 ∧ u.2 = 0 ∧ v.2 = 1) ∨
    (finNext v.1.2 = u.1.2 ∧ u.2 = 1 ∧ v.2 = 0))

private def isVertStep {N M : ℕ}
    (D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6))
    (u : (Fin N × Fin M) × Fin 6) : Prop :=
  let v := D.val u
  u.1.2 = v.1.2 ∧ ((finNext u.1.1 = v.1.1 ∧ u.2 = 2 ∧ v.2 = 3) ∨
    (finNext v.1.1 = u.1.1 ∧ u.2 = 3 ∧ v.2 = 2))

private lemma card_lower_edges_of_pair {α β : Type*} [DecidableEq α] [Fintype β] {n : ℕ}
    (e : α ≃ Fin (2 * n)) (D : TauCeti.PerfectMatching α)
    (f g : β → α) (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ p q, f p ≠ g q) (P : α → Prop) [DecidablePred P]
    (hP : ∀ u, P u ↔ ∃ p, D.val (f p) = g p ∧ (u = f p ∨ u = g p)) :
    (Finset.univ.filter fun i : Fin (2 * n) ↦
        i < (TauCeti.PerfectMatching.congr e D).val i ∧ P (e.symm i)).card =
      (Finset.univ.filter fun p : β ↦ D.val (f p) = g p).card := by
  classical
  symm
  refine Finset.card_bij
    (fun p _ ↦ if e (f p) < e (g p) then e (f p) else e (g p))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun i hi ↦ ?_)
  · have hp' : D.val (f p) = g p := (Finset.mem_filter.mp hp).2
    have hgp : D.val (g p) = f p := D.apply_eq_of_apply_eq hp'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hlt
    · exact ⟨by simp [hp', hlt], (hP _).mpr ⟨p, hp', Or.inl (Equiv.symm_apply_apply _ _)⟩⟩
    · have hgt : e (g p) < e (f p) :=
        (lt_or_gt_of_ne (e.injective.ne (hfg p p))).resolve_left hlt
      exact ⟨by simp [hgp, hgt], (hP _).mpr ⟨p, hp', Or.inr (Equiv.symm_apply_apply _ _)⟩⟩
  · have heq' := congrArg e.symm heq
    split_ifs at heq'
    · simp only [Equiv.symm_apply_apply] at heq'; exact hf heq'
    · simp only [Equiv.symm_apply_apply] at heq'; exact absurd heq' (hfg p₁ p₂)
    · simp only [Equiv.symm_apply_apply] at heq'; exact absurd heq'.symm (hfg p₂ p₁)
    · simp only [Equiv.symm_apply_apply] at heq'; exact hg heq'
  · obtain ⟨hlt, hPi⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨p, hp, hfg_u⟩ := (hP _).mp hPi
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, ?_⟩
    have hgp : D.val (g p) = f p := D.apply_eq_of_apply_eq hp
    rcases hfg_u with hu | hu
    · have hi_eq : i = e (f p) := ((Equiv.eq_symm_apply e).mp hu.symm).symm
      have hlt' : e (f p) < e (g p) := by
        simpa [hi_eq, TauCeti.PerfectMatching.congr_val_apply_apply, hp] using hlt
      simp [hi_eq, hlt']
    · have hi_eq : i = e (g p) := ((Equiv.eq_symm_apply e).mp hu.symm).symm
      have hgt' : e (g p) < e (f p) := by
        simpa [hi_eq, TauCeti.PerfectMatching.congr_val_apply_apply, hgp] using hlt
      simp [hi_eq, lt_asymm hgt']

private lemma isHorizStep_iff {N M : ℕ}
    (D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6)) (u : (Fin N × Fin M) × Fin 6) :
    isHorizStep D u ↔
      ∃ p : Fin N × Fin M, D.val (p, 0) = ((p.1, finNext p.2), 1) ∧
        (u = (p, 0) ∨ u = ((p.1, finNext p.2), 1)) := by
  constructor
  · rintro ⟨h1, ⟨h2, hu0, hv1⟩ | ⟨h2, hu1, hv0⟩⟩
    · have hu_eq : u = (u.1, 0) := Prod.ext rfl hu0
      refine ⟨u.1, ?_, Or.inl hu_eq⟩
      rw [← hu_eq]; exact Prod.ext (Prod.ext h1.symm h2.symm) hv1
    · have hu_eq : u = (((D.val u).1.1, finNext (D.val u).1.2), 1) :=
        Prod.ext (Prod.ext h1 h2.symm) hu1
      have hDu_eq : D.val u = ((D.val u).1, 0) := Prod.ext rfl hv0
      refine ⟨(D.val u).1, ?_, Or.inr hu_eq⟩
      rw [← hu_eq, ← hDu_eq, D.apply_apply]
  · rintro ⟨p, hp, rfl | rfl⟩
    · rw [isHorizStep, hp]; exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · rw [isHorizStep, D.apply_eq_of_apply_eq hp]; exact ⟨rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩

private lemma isVertStep_iff {N M : ℕ}
    (D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6)) (u : (Fin N × Fin M) × Fin 6) :
    isVertStep D u ↔
      ∃ p : Fin N × Fin M, D.val (p, 2) = ((finNext p.1, p.2), 3) ∧
        (u = (p, 2) ∨ u = ((finNext p.1, p.2), 3)) := by
  constructor
  · rintro ⟨h2, ⟨h1, hu2, hv3⟩ | ⟨h1, hu3, hv2⟩⟩
    · have hu_eq : u = (u.1, 2) := Prod.ext rfl hu2
      refine ⟨u.1, ?_, Or.inl hu_eq⟩
      rw [← hu_eq]; exact Prod.ext (Prod.ext h1.symm h2.symm) hv3
    · have hu_eq : u = ((finNext (D.val u).1.1, (D.val u).1.2), 3) :=
        Prod.ext (Prod.ext h1.symm h2) hu3
      have hDu_eq : D.val u = ((D.val u).1, 2) := Prod.ext rfl hv2
      refine ⟨(D.val u).1, ?_, Or.inr hu_eq⟩
      rw [← hu_eq, ← hDu_eq, D.apply_apply]
  · rintro ⟨p, hp, rfl | rfl⟩
    · rw [isVertStep, hp]; exact ⟨rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · rw [isVertStep, D.apply_eq_of_apply_eq hp]; exact ⟨rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩

private lemma matchingWeight_fisher6WeightMatrix {N M : ℕ}
    (e : (Fin N × Fin M) × Fin 6 ≃ Fin (2 * (3 * (N * M))))
    (z₁ z₂ : ℝ) (D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6)) :
    matchingWeight (Matrix.reindex e e (fisher6WeightMatrix N M z₁ z₂))
        (TauCeti.PerfectMatching.congr e D) =
      if IsFisher6DimerMatching N M D then
        z₁ ^ fisher6HorizCount D * z₂ ^ fisher6VertCount D
      else 0 := by
  classical
  set M' := TauCeti.PerfectMatching.congr e D
  by_cases hD : IsFisher6DimerMatching N M D
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hD h', matchingWeight_def]
    let S := Finset.univ.filter fun i : Fin (2 * (3 * (N * M))) ↦ i < M'.val i
    have hfactor : ∀ i ∈ S,
        (Matrix.reindex e e (fisher6WeightMatrix N M z₁ z₂)) i (M'.val i) =
          if isHorizStep D (e.symm i) then z₁
          else if isVertStep D (e.symm i) then z₂ else 1 := by
      intro i _
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, M',
        TauCeti.PerfectMatching.congr_val_apply, Equiv.symm_apply_apply]
      split_ifs with hh hv
      · exact fisher6WeightMatrix_eq_z1 z₁ z₂ hh
      · exact fisher6WeightMatrix_eq_z2 z₁ z₂ hv
      · rcases hD (e.symm i) with hi | hi | hi | hi | hi
        · exact fisher6WeightMatrix_eq_one z₁ z₂ hi
        · exact absurd ⟨hi.1, Or.inl hi.2⟩ hh
        · exact absurd ⟨hi.1, Or.inr hi.2⟩ hh
        · exact absurd ⟨hi.1, Or.inl hi.2⟩ hv
        · exact absurd ⟨hi.1, Or.inr hi.2⟩ hv
    rw [Finset.prod_congr rfl hfactor,
      ← Finset.prod_filter_mul_prod_filter_not S (fun i ↦ isHorizStep D (e.symm i))]
    have hH : (∏ i ∈ S.filter (fun i ↦ isHorizStep D (e.symm i)),
        (if isHorizStep D (e.symm i) then z₁
          else if isVertStep D (e.symm i) then z₂ else 1)) = z₁ ^ fisher6HorizCount D := by
      rw [Finset.prod_congr rfl fun i hi ↦
          ite_eq_left_iff.mpr fun h' ↦ absurd (Finset.mem_filter.mp hi).2 h', Finset.prod_const]
      congr 1
      rw [show S.filter (fun i ↦ isHorizStep D (e.symm i)) =
          Finset.univ.filter (fun i ↦ i < M'.val i ∧ isHorizStep D (e.symm i)) by
        ext i; simp [S, and_comm]]
      exact card_lower_edges_of_pair e D (fun p ↦ (p, 0)) (fun p ↦ ((p.1, finNext p.2), 1))
        (fun _ _ h ↦ (Prod.ext_iff.mp h).1)
        (fun p q h ↦ Prod.ext (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).1
          ((finNext_bijective M).1 (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).2))
        (fun _ _ h ↦ by have := congrArg Prod.snd h; simp at this)
        (isHorizStep D) (isHorizStep_iff D)
    have hV : (∏ i ∈ S.filter (fun i ↦ ¬isHorizStep D (e.symm i)),
        (if isHorizStep D (e.symm i) then z₁
          else if isVertStep D (e.symm i) then z₂ else 1)) = z₂ ^ fisher6VertCount D := by
      rw [← Finset.prod_filter_mul_prod_filter_not (S.filter fun i ↦ ¬isHorizStep D (e.symm i))
        (fun i ↦ isVertStep D (e.symm i))]
      have h1 : (∏ i ∈ (S.filter fun i ↦ ¬isHorizStep D (e.symm i)).filter
          (fun i ↦ ¬isVertStep D (e.symm i)),
          (if isHorizStep D (e.symm i) then z₁
            else if isVertStep D (e.symm i) then z₂ else 1)) = 1 :=
        Finset.prod_eq_one fun i hi ↦ by
          have hi2 := (Finset.mem_filter.mp hi).2
          have hi3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi3,
            ite_eq_right_iff.mpr fun h ↦ absurd h hi2]
      rw [h1, mul_one, Finset.prod_congr rfl fun i hi ↦ by
          have hi2 := (Finset.mem_filter.mp hi).2
          have hi3 := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi3,
            ite_eq_left_iff.mpr fun h ↦ absurd hi2 h], Finset.prod_const]
      congr 1
      have hnotH : ∀ i, isVertStep D (e.symm i) → ¬isHorizStep D (e.symm i) := by
        intro i hvi hhi
        rcases hvi with ⟨_, ⟨_, h2', _⟩ | ⟨_, h3', _⟩⟩ <;>
          rcases hhi with ⟨_, ⟨_, h0', _⟩ | ⟨_, h1', _⟩⟩ <;> simp_all
      rw [show (S.filter fun i ↦ ¬isHorizStep D (e.symm i)).filter
            (fun i ↦ isVertStep D (e.symm i)) =
          Finset.univ.filter (fun i ↦ i < M'.val i ∧ isVertStep D (e.symm i)) by
        ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, hnotH i h2⟩, h2⟩⟩]
      exact card_lower_edges_of_pair e D (fun p ↦ (p, 2)) (fun p ↦ ((finNext p.1, p.2), 3))
        (fun _ _ h ↦ (Prod.ext_iff.mp h).1)
        (fun p q h ↦ Prod.ext
          ((finNext_bijective N).1 (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).1)
          (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).2)
        (fun _ _ h ↦ by have := congrArg Prod.snd h; simp at this)
        (isVertStep D) (isVertStep_iff D)
    rw [hH, hV]
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hD, matchingWeight_def]
    obtain ⟨u, hu⟩ := not_forall.mp hD
    have hzero_u : fisher6WeightMatrix N M z₁ z₂ u (D.val u) = 0 :=
      fisher6WeightMatrix_eq_zero_of_not_valid z₁ z₂ hu
    have hzero_sym : fisher6WeightMatrix N M z₁ z₂ (D.val u) u = 0 := by
      have ht := congrFun (congrFun (fisher6WeightMatrix_transpose N M z₁ z₂) u) (D.val u)
      simpa [Matrix.transpose_apply, hzero_u] using ht
    rcases lt_or_gt_of_ne (e.injective.ne (D.apply_ne u).symm) with hlt | hgt
    · exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (e u),
          by simpa [M', TauCeti.PerfectMatching.congr_val_apply_apply] using hlt⟩)
        (by simpa [M', Matrix.reindex_apply, Matrix.submatrix_apply,
          TauCeti.PerfectMatching.congr_val_apply_apply] using hzero_u)
    · exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (e (D.val u)),
          by simpa [M', TauCeti.PerfectMatching.congr_val_apply_apply] using hgt⟩)
        (by simpa [M', Matrix.reindex_apply, Matrix.submatrix_apply,
          TauCeti.PerfectMatching.congr_val_apply_apply] using hzero_sym)

/-- **Hafnian of the 6-site Fisher lattice** for any vertex enumeration
`e : (Fin N × Fin M) × Fin 6 ≃ Fin (2 * (3 * (N * M)))`:
the Hafnian equals the weighted dimer partition sum over `IsFisher6DimerMatching N M D`. -/
theorem hafnian_fisher6WeightMatrix (N M : ℕ)
    (e : (Fin N × Fin M) × Fin 6 ≃ Fin (2 * (3 * (N * M)))) (z₁ z₂ : ℝ) :
    hafnian (Matrix.reindex e e (fisher6WeightMatrix N M z₁ z₂)) =
      ∑ D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6),
        if IsFisher6DimerMatching N M D then
          z₁ ^ fisher6HorizCount D * z₂ ^ fisher6VertCount D
        else 0 := by
  rw [hafnian_def, ← Equiv.sum_comp (TauCeti.PerfectMatching.congr e)]
  exact Finset.sum_congr rfl fun D _ ↦ matchingWeight_fisher6WeightMatrix e z₁ z₂ D

/-- **Ising torus partition function via valid 6-site Fisher dimer matchings** (Section 3.5,
L1841–1882): for all `N M : ℕ` and couplings `K₁ K₂ : ℝ`,
$$Z_{N,M}^{(t)}(K_1, K_2) = (2 \cosh K_1 \cosh K_2)^{NM}
  \sum_{\substack{D \in \mathcal{M}_6 \\ \text{valid}}}
    (\tanh K_1)^{\#_{\mathrm{horiz}}(D)} (\tanh K_2)^{\#_{\mathrm{vert}}(D)}.$$ -/
theorem torusPartition_eq_fisher6DimerPartition (N M : ℕ) (K₁ K₂ : ℝ) :
    torusPartition N M K₁ K₂ =
      (2 * Real.cosh K₁ * Real.cosh K₂) ^ (N * M) *
        ∑ D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6),
          if IsFisher6DimerMatching N M D then
            Real.tanh K₁ ^ fisher6HorizCount D * Real.tanh K₂ ^ fisher6VertCount D
          else 0 := by
  classical
  rw [torusPartition_highTemp_expansion N M K₁ K₂]; congr 1
  have hL : (∑ E : Finset (TorusEdge N M), if IsClosedPolygon E then
        Real.tanh K₁ ^ horizBondCount E * Real.tanh K₂ ^ vertBondCount E else 0) =
      ∑ E ∈ Finset.univ.filter IsClosedPolygon,
        Real.tanh K₁ ^ horizBondCount E * Real.tanh K₂ ^ vertBondCount E :=
    (Finset.sum_filter _ _).symm
  have hR : (∑ D : TauCeti.PerfectMatching ((Fin N × Fin M) × Fin 6),
        if IsFisher6DimerMatching N M D then
          Real.tanh K₁ ^ fisher6HorizCount D * Real.tanh K₂ ^ fisher6VertCount D else 0) =
      ∑ D ∈ Finset.univ.filter (IsFisher6DimerMatching N M),
        Real.tanh K₁ ^ fisher6HorizCount D * Real.tanh K₂ ^ fisher6VertCount D :=
    (Finset.sum_filter _ _).symm
  rw [hL, hR]
  refine Finset.sum_bij
    (fun E hE ↦ (fisher6PolygonEquiv N M ⟨E, (Finset.mem_filter.mp hE).2⟩).1)
    (fun E hE ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (fisher6PolygonEquiv N M ⟨E, (Finset.mem_filter.mp hE).2⟩).2⟩)
    (fun _ _ _ _ heq ↦ congrArg Subtype.val
      ((fisher6PolygonEquiv N M).injective (Subtype.ext heq)))
    (fun D hD ↦ ⟨((fisher6PolygonEquiv N M).symm ⟨D, (Finset.mem_filter.mp hD).2⟩).1,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ((fisher6PolygonEquiv N M).symm ⟨D, (Finset.mem_filter.mp hD).2⟩).2⟩,
      congrArg Subtype.val
        ((fisher6PolygonEquiv N M).apply_symm_apply ⟨D, (Finset.mem_filter.mp hD).2⟩)⟩)
    (fun E hE ↦ by
      rw [fisher6HorizCount_eq_horizBondCount, fisher6VertCount_eq_vertBondCount,
        fisher6ToTorusEdges_fisher6PolygonEquiv N M ⟨E, (Finset.mem_filter.mp hE).2⟩])

/-- **Ising torus partition function as the Hafnian of the 6-site Fisher lattice** for any
vertex ordering equivalence `e : (Fin N × Fin M) × Fin 6 ≃ Fin (2 * (3 * (N * M)))`. -/
theorem torusPartition_eq_fisher6Hafnian (N M : ℕ)
    (e : (Fin N × Fin M) × Fin 6 ≃ Fin (2 * (3 * (N * M)))) (K₁ K₂ : ℝ) :
    torusPartition N M K₁ K₂ =
      (2 * Real.cosh K₁ * Real.cosh K₂) ^ (N * M) *
        hafnian (Matrix.reindex e e (fisher6WeightMatrix N M (Real.tanh K₁) (Real.tanh K₂))) := by
  rw [torusPartition_eq_fisher6DimerPartition, hafnian_fisher6WeightMatrix]

/-! ### 2. Reality, Positivity & Four-Determinant Pfaffian Partition Identity (eq. 2062) -/

/-- For all `1 ≤ M`, `1 ≤ N`, and boundary signs `s₁, s₂ ∈ {1, -1}`, the determinant of
`kasteleynIsingMat M N (Real.tanh K₁) (Real.tanh K₂) s₁ s₂` has zero imaginary part. -/
theorem kasteleynIsingMat_det_im_eq_zero {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {s₁ s₂ : ℂ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) (K₁ K₂ : ℝ) :
    (kasteleynIsingMat M N (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ) s₁ s₂).det.im = 0 := by
  rw [det_kasteleynIsingMat hM hN hs₁ hs₂]; simp_rw [← Complex.ofReal_prod, Complex.ofReal_im]

/-- For all `1 ≤ M`, `1 ≤ N`, and boundary signs `s₁, s₂ ∈ {1, -1}`, the determinant of
`kasteleynIsingMat M N (Real.tanh K₁) (Real.tanh K₂) s₁ s₂` has non-negative real part. -/
theorem kasteleynIsingMat_det_re_nonneg {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {s₁ s₂ : ℂ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) (K₁ K₂ : ℝ) :
    0 ≤ (kasteleynIsingMat M N (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ) s₁ s₂).det.re := by
  rw [det_kasteleynIsingMat hM hN hs₁ hs₂]; simp_rw [← Complex.ofReal_prod, Complex.ofReal_re]
  refine Finset.prod_nonneg fun k _ ↦ Finset.prod_nonneg fun j _ ↦ ?_
  have hc : 0 < (Real.cosh K₁ * Real.cosh K₂) ^ 2 :=
    sq_pos_of_pos (mul_pos (Real.cosh_pos K₁) (Real.cosh_pos K₂))
  have hhyp := onsagerIntegrandHyp_nonneg K₁ K₂
    (kasteleynSectorAngle M s₁ k) (kasteleynSectorAngle N s₂ j)
  rw [← onsagerIntegrandHyp_eq_tanh] at hhyp; exact nonneg_of_mul_nonneg_right hhyp hc

/-- For `1 ≤ M`, `1 ≤ N`, `K₁ : ℝ`, `0 < K₂`, and any `s₁ ∈ {1, -1}`, the antiperiodic
vertical-sector determinant `det (kasteleynIsingMat M N (tanh K₁) (tanh K₂) s₁ (-1)).re` is
strictly positive (even on the critical curve). -/
theorem kasteleynIsingMat_det_re_pos_antiperiodic {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {s₁ : ℂ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (K₁ : ℝ) {K₂ : ℝ} (hK₂ : 0 < K₂) :
    0 < (kasteleynIsingMat M N (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ) s₁ (-1)).det.re := by
  let pos : Bool := if s₁ = 1 then false else true
  have hs1' : s₁ = if pos then (-1 : ℂ) else 1 := by rcases hs₁ with rfl | rfl <;> simp [pos]
  rw [hs1']
  have hsq := kasteleynIsingMat_det_re_eq_sq hM hN pos (Or.inr rfl) K₁ hK₂
  have hsh_pos : 0 < 2 * Real.sinh (2 * K₂) :=
    mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by linarith))
  have hrhs_pos : 0 < ((2 * Real.sinh (2 * K₂)) ^ (((N * M : ℕ) : ℝ) / 2) *
      ∏ r : Fin M, (2 * (if (-1 : ℂ) = 1 then
        Real.sinh (((N : ℝ) / 2) * kaufmanSectorGamma M pos K₁ (dualCoupling K₂) r)
      else
        Real.cosh (((N : ℝ) / 2) * kaufmanSectorGamma M pos K₁ (dualCoupling K₂) r)))) ^ 2 := by
    refine sq_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hsh_pos _) ?_)
    refine Finset.prod_pos fun r _ ↦ ?_
    simp [show (-1 : ℂ) ≠ 1 by norm_num, Real.cosh_pos]
  rw [← hsq] at hrhs_pos
  have hch_pos : 0 < (2 * Real.cosh K₁ * Real.cosh K₂) ^ (2 * (N * M)) :=
    pow_pos (mul_pos (mul_pos (by norm_num) (Real.cosh_pos K₁)) (Real.cosh_pos K₂)) _
  exact pos_of_mul_pos_right hrhs_pos hch_pos.le

/-- **Kasteleyn's exact four-determinant Pfaffian partition identity for the 2D Ising torus**
(Section 3.5, eq. 2062): for all `1 ≤ M`, `1 ≤ N`, `0 ≤ K₁`, and `0 < K₂`,
$$Z_{N,M}^{(t)}(K_1, K_2) = (2 \cosh K_1 \cosh K_2)^{NM} \frac{1}{2}
  \left( \sigma_{1,1} \sqrt{\det A_{1,1}} + \sqrt{\det A_{1,-1}}
    + \sqrt{\det A_{-1,1}} + \sqrt{\det A_{-1,-1}} \right),$$
where $\sigma_{1,1} = -1$ if $K_1 < K_2^*$ and $+1$ otherwise. -/
theorem torusPartition_eq_kasteleyn_four_sqrt_det {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 < K₂) :
    torusPartition N M K₁ K₂ =
      (2 * Real.cosh K₁ * Real.cosh K₂) ^ (N * M) * (1 / 2 : ℝ) *
        ((if K₁ < dualCoupling K₂ then (-1 : ℝ) else 1) *
            Real.sqrt ((kasteleynIsingMat M N (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ)
              1 1).det.re) +
          Real.sqrt ((kasteleynIsingMat M N (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ)
            1 (-1)).det.re) +
          Real.sqrt ((kasteleynIsingMat M N (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ)
            (-1) 1).det.re) +
          Real.sqrt ((kasteleynIsingMat M N (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ)
            (-1) (-1)).det.re)) := by
  let P := (2 * Real.sinh (2 * K₂)) ^ (((N * M : ℕ) : ℝ) / 2)
  let C := (2 * Real.cosh K₁ * Real.cosh K₂) ^ (N * M)
  let A (s₁ s₂ : ℂ) :=
    kasteleynIsingMat M N (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ) s₁ s₂
  have hrpow_nn : 0 ≤ P :=
    Real.rpow_nonneg (mul_nonneg (by norm_num) (Real.sinh_pos_iff.mpr (by linarith)).le) _
  have h1m : C * Real.sqrt (A 1 (-1)).det.re = P * ∏ r : Fin M,
      (2 * Real.cosh (((N : ℝ) / 2) * kaufmanSectorGamma M false K₁ (dualCoupling K₂) r)) := by
    have h := kasteleyn_sqrt_sector_eq hM hN false (Or.inr rfl) K₁ hK₂
    simp only [Bool.false_eq_true, ↓reduceIte, show (-1 : ℂ) ≠ 1 by norm_num] at h
    rw [show C * Real.sqrt (A 1 (-1)).det.re = _ from h, abs_of_nonneg (mul_nonneg hrpow_nn
      (Finset.prod_nonneg fun r _ ↦ mul_nonneg (by norm_num) (Real.cosh_pos _).le))]
  have hmm : C * Real.sqrt (A (-1) (-1)).det.re = P * ∏ r : Fin M,
      (2 * Real.cosh (((N : ℝ) / 2) * kaufmanSectorGamma M true K₁ (dualCoupling K₂) r)) := by
    have h := kasteleyn_sqrt_sector_eq hM hN true (Or.inr rfl) K₁ hK₂
    simp only [↓reduceIte, show (-1 : ℂ) ≠ 1 by norm_num] at h
    rw [show C * Real.sqrt (A (-1) (-1)).det.re = _ from h, abs_of_nonneg (mul_nonneg hrpow_nn
      (Finset.prod_nonneg fun r _ ↦ mul_nonneg (by norm_num) (Real.cosh_pos _).le))]
  have hm1 : C * Real.sqrt (A (-1) 1).det.re = P * ∏ r : Fin M,
      (2 * Real.sinh (((N : ℝ) / 2) * kaufmanSectorGamma M true K₁ (dualCoupling K₂) r)) := by
    have h := kasteleyn_sqrt_sector_eq hM hN true (Or.inl rfl) K₁ hK₂; simp only [↓reduceIte] at h
    have hnn : 0 ≤ P * ∏ r : Fin M, (2 * Real.sinh (((N : ℝ) / 2) *
        kaufmanSectorGamma M true K₁ (dualCoupling K₂) r)) := by
      refine mul_nonneg hrpow_nn (Finset.prod_nonneg fun r _ ↦ mul_nonneg (by norm_num) ?_)
      refine Real.sinh_nonneg_iff.mpr (mul_nonneg (by positivity) ?_)
      simp only [kaufmanSectorGamma_def, ↓reduceIte]; exact kaufmanGammaAngle_nonneg _ _ _
    rw [show C * Real.sqrt (A (-1) 1).det.re = _ from h, abs_of_nonneg hnn]
  have h11 : (if K₁ < dualCoupling K₂ then (-1 : ℝ) else 1) * (C * Real.sqrt (A 1 1).det.re) =
      P * ∏ r : Fin M, (2 * Real.sinh (((N : ℝ) / 2) *
        kaufmanSectorGamma M false K₁ (dualCoupling K₂) r)) := by
    have h := kasteleyn_sqrt_sector_eq hM hN false (Or.inl rfl) K₁ hK₂
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [show C * Real.sqrt (A 1 1).det.re = _ from h]
    have h0mem : (⟨0, hM⟩ : Fin M) ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ _
    have hrest_nn : 0 ≤ ∏ r ∈ Finset.univ.erase (⟨0, hM⟩ : Fin M), (2 * Real.sinh (((N : ℝ) / 2) *
        kaufmanSectorGamma M false K₁ (dualCoupling K₂) r)) := by
      refine Finset.prod_nonneg fun r hr ↦ mul_nonneg (by norm_num) ?_
      have hr0 : r.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hr).1 (Fin.ext h0)
      refine Real.sinh_nonneg_iff.mpr (mul_nonneg (by positivity) ?_)
      simp only [kaufmanSectorGamma_def, Bool.false_eq_true, ↓reduceIte, hr0]
      exact kaufmanGammaAngle_nonneg _ _ _
    have hsplit : (∏ r : Fin M, (2 * Real.sinh (((N : ℝ) / 2) *
          kaufmanSectorGamma M false K₁ (dualCoupling K₂) r))) =
        (2 * Real.sinh (((N : ℝ) / 2) * (2 * (K₁ - dualCoupling K₂)))) *
          ∏ r ∈ Finset.univ.erase (⟨0, hM⟩ : Fin M), (2 * Real.sinh (((N : ℝ) / 2) *
            kaufmanSectorGamma M false K₁ (dualCoupling K₂) r)) := by
      rw [← Finset.mul_prod_erase _ _ h0mem]; congr 1; simp [kaufmanSectorGamma_def]
    by_cases hlt : K₁ < dualCoupling K₂
    · have hsh0 : 2 * Real.sinh (((N : ℝ) / 2) * (2 * (K₁ - dualCoupling K₂))) ≤ 0 := by
        have _hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Real.sinh_nonpos_iff.mpr (by nlinarith))
      have hnp : P * ∏ r : Fin M, (2 * Real.sinh (((N : ℝ) / 2) *
          kaufmanSectorGamma M false K₁ (dualCoupling K₂) r)) ≤ 0 := by
        rw [hsplit]
        exact mul_nonpos_of_nonneg_of_nonpos hrpow_nn (mul_nonpos_of_nonpos_of_nonneg hsh0 hrest_nn)
      rw [ite_eq_left_iff.mpr fun h' ↦ absurd hlt h', abs_of_nonpos hnp]; ring
    · have hsh0 : 0 ≤ 2 * Real.sinh (((N : ℝ) / 2) * (2 * (K₁ - dualCoupling K₂))) := by
        have _hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have _hle : dualCoupling K₂ ≤ K₁ := le_of_not_gt hlt
        exact mul_nonneg (by norm_num) (Real.sinh_nonneg_iff.mpr (by nlinarith))
      have hnn : 0 ≤ P * ∏ r : Fin M, (2 * Real.sinh (((N : ℝ) / 2) *
          kaufmanSectorGamma M false K₁ (dualCoupling K₂) r)) := by
        rw [hsplit]; exact mul_nonneg hrpow_nn (mul_nonneg hsh0 hrest_nn)
      rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hlt, abs_of_nonneg hnn, one_mul]
  rw [torusPartition_eq_kaufman hN hM hK₁ hK₂]
  have hsum : P * (∏ r : Fin M, (2 * Real.cosh (((N : ℝ) / 2) *
          kaufmanSectorGamma M true K₁ (dualCoupling K₂) r)) +
        ∏ r : Fin M, (2 * Real.sinh (((N : ℝ) / 2) *
          kaufmanSectorGamma M true K₁ (dualCoupling K₂) r)) +
        ∏ r : Fin M, (2 * Real.cosh (((N : ℝ) / 2) *
          kaufmanSectorGamma M false K₁ (dualCoupling K₂) r)) +
        ∏ r : Fin M, (2 * Real.sinh (((N : ℝ) / 2) *
          kaufmanSectorGamma M false K₁ (dualCoupling K₂) r))) =
      C * ((if K₁ < dualCoupling K₂ then (-1 : ℝ) else 1) * Real.sqrt (A 1 1).det.re +
        Real.sqrt (A 1 (-1)).det.re + Real.sqrt (A (-1) 1).det.re +
        Real.sqrt (A (-1) (-1)).det.re) := by
    rw [mul_add, mul_add, mul_add, ← hmm, ← hm1, ← h1m, ← h11]; ring
  rw [show (1 / 2 : ℝ) * (2 * Real.sinh (2 * K₂)) ^ (((N * M : ℕ) : ℝ) / 2) * _ =
    (1 / 2 : ℝ) * (P * _) from mul_assoc _ _ _, hsum]; ring

/-! ### 3. Squeeze Bounds & Onsager Free-Energy Limit (eqs. 2070, 2077, 2086) -/

private lemma kasteleynIsingMat_det_re_le_antiperiodic_row {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {K₁ K₂ : ℝ} (hK₂ : 0 < K₂) (pos : Bool) :
    (kasteleynIsingMat M N (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ)
        (if pos then (-1 : ℂ) else 1) 1).det.re ≤
      (kasteleynIsingMat M N (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ)
        (if pos then (-1 : ℂ) else 1) (-1)).det.re := by
  have hch_pos : 0 < (2 * Real.cosh K₁ * Real.cosh K₂) ^ (2 * (N * M)) :=
    pow_pos (mul_pos (mul_pos (by norm_num) (Real.cosh_pos K₁)) (Real.cosh_pos K₂)) _
  refine le_of_mul_le_mul_left ?_ hch_pos
  rw [kasteleynIsingMat_det_re_eq_sq hM hN pos (Or.inl rfl) K₁ hK₂,
    kasteleynIsingMat_det_re_eq_sq hM hN pos (Or.inr rfl) K₁ hK₂]
  simp only [↓reduceIte, show (-1 : ℂ) ≠ 1 by norm_num, mul_pow]
  have hsh_nn : 0 ≤ ((2 * Real.sinh (2 * K₂)) ^ (((N * M : ℕ) : ℝ) / 2)) ^ 2 := sq_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ hsh_nn
  rw [← Finset.prod_pow, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun r _ ↦ sq_nonneg _) fun r _ ↦ ?_
  have hcs := Real.cosh_sq_sub_sinh_sq
    (((N : ℝ) / 2) * kaufmanSectorGamma M pos K₁ (dualCoupling K₂) r)
  nlinarith

private lemma kasteleynIsingMat_det_re_le_antiperiodic_col {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) {s₂ : ℂ} (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    (kasteleynIsingMat M N (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ) 1 s₂).det.re ≤
      (kasteleynIsingMat M N (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ) (-1) s₂).det.re := by
  rcases eq_or_lt_of_le hK₁ with rfl | hK₁pos
  · rw [det_kasteleynIsingMat hM hN (Or.inl rfl) hs₂,
      det_kasteleynIsingMat hM hN (Or.inr rfl) hs₂]
    simp_rw [← Complex.ofReal_prod, Complex.ofReal_re, Real.tanh_zero]
    refine le_of_eq (Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_)
    simp [onsagerIntegrandTanh_def]
  · have hch_pos : 0 < (2 * Real.cosh K₁ * Real.cosh K₂) ^ (2 * (N * M)) :=
      pow_pos (mul_pos (mul_pos (by norm_num) (Real.cosh_pos K₁)) (Real.cosh_pos K₂)) _
    refine le_of_mul_le_mul_left ?_ hch_pos
    have hform : ∀ {s₁ : ℂ}, (s₁ = 1 ∨ s₁ = -1) →
        (2 * Real.cosh K₁ * Real.cosh K₂) ^ (2 * (N * M)) *
          (kasteleynIsingMat M N (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ) s₁ s₂).det.re =
        (2 * Real.sinh (2 * K₁)) ^ (N * M) * ∏ j ∈ Finset.range N, ((2 : ℝ) ^ M *
          ∏ k ∈ Finset.range M,
            (Real.cosh (kaufmanGammaAngle K₂ (dualCoupling K₁) (kasteleynSectorAngle N s₂ j)) -
              Real.cos (kasteleynSectorAngle M s₁ k))) := by
      intro s₁ hs₁
      rw [det_kasteleynIsingMat hM hN hs₁ hs₂]; simp_rw [← Complex.ofReal_prod, Complex.ofReal_re]
      rw [Finset.prod_comm]
      have hpow : (2 * Real.cosh K₁ * Real.cosh K₂) ^ (2 * (N * M)) =
          ∏ _j ∈ Finset.range N, ∏ _k ∈ Finset.range M,
            (4 * (Real.cosh K₁ * Real.cosh K₂) ^ 2) := by
        simp only [Finset.prod_const, Finset.card_range, ← pow_mul]
        rw [show 4 * (Real.cosh K₁ * Real.cosh K₂) ^ 2 =
            (2 * Real.cosh K₁ * Real.cosh K₂) ^ 2 by ring, ← pow_mul, mul_comm M N]
      rw [hpow, ← Finset.prod_mul_distrib]; simp_rw [← Finset.prod_mul_distrib]
      rw [show (2 * Real.sinh (2 * K₁)) ^ (N * M) =
          ∏ _j ∈ Finset.range N, (2 * Real.sinh (2 * K₁)) ^ M by
        rw [Finset.prod_const, Finset.card_range, ← pow_mul, mul_comm M N],
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [← mul_assoc, ← mul_pow,
        show (2 * Real.sinh (2 * K₁) * 2) ^ M =
          ∏ _k ∈ Finset.range M, (2 * Real.sinh (2 * K₁) * 2) by simp,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [show 4 * (Real.cosh K₁ * Real.cosh K₂) ^ 2 *
          onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂)
            (kasteleynSectorAngle M s₁ k) (kasteleynSectorAngle N s₂ j) =
          4 * onsagerIntegrandHyp K₂ K₁
            (kasteleynSectorAngle N s₂ j) (kasteleynSectorAngle M s₁ k) by
        rw [mul_assoc (4 : ℝ), onsagerIntegrandHyp_eq_tanh, onsagerIntegrandHyp_def,
          onsagerIntegrandHyp_def]; ring,
        ← sinh_two_mul_cosh_kaufmanGammaAngle_sub_cos hK₁pos]; ring
    rw [hform (Or.inl rfl), hform (Or.inr rfl)]
    have hsh_nn : 0 ≤ (2 * Real.sinh (2 * K₁)) ^ (N * M) :=
      pow_nonneg (mul_nonneg (by norm_num) (Real.sinh_pos_iff.mpr (by linarith)).le) _
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun j _ ↦ ?_) fun j _ ↦ ?_) hsh_nn
    · refine mul_nonneg (by positivity) (Finset.prod_nonneg fun k _ ↦ ?_)
      linarith [Real.one_le_cosh (kaufmanGammaAngle K₂ (dualCoupling K₁)
        (kasteleynSectorAngle N s₂ j)), Real.cos_le_one (kasteleynSectorAngle M 1 k)]
    · have hne : (-1 : ℂ) ≠ 1 := by norm_num
      have hL : (2 : ℝ) ^ M * ∏ k ∈ Finset.range M,
          (Real.cosh (kaufmanGammaAngle K₂ (dualCoupling K₁) (kasteleynSectorAngle N s₂ j)) -
            Real.cos (kasteleynSectorAngle M 1 k)) =
          4 * Real.sinh ((M : ℝ) *
            kaufmanGammaAngle K₂ (dualCoupling K₁) (kasteleynSectorAngle N s₂ j) / 2) ^ 2 := by
        have h1 : ∀ k ∈ Finset.range M,
            Real.cosh (kaufmanGammaAngle K₂ (dualCoupling K₁) (kasteleynSectorAngle N s₂ j)) -
              Real.cos (kasteleynSectorAngle M 1 k) =
            Real.cosh (kaufmanGammaAngle K₂ (dualCoupling K₁) (kasteleynSectorAngle N s₂ j)) -
              Real.cos (2 * Real.pi * k / M) := fun k _ ↦ by
          rw [kasteleynSectorAngle_def M 1 k, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        rw [Finset.prod_congr rfl h1, prod_cosh_sub_cos_even M hM]
      have hR : (2 : ℝ) ^ M * ∏ k ∈ Finset.range M,
          (Real.cosh (kaufmanGammaAngle K₂ (dualCoupling K₁) (kasteleynSectorAngle N s₂ j)) -
            Real.cos (kasteleynSectorAngle M (-1) k)) =
          4 * Real.cosh ((M : ℝ) *
            kaufmanGammaAngle K₂ (dualCoupling K₁) (kasteleynSectorAngle N s₂ j) / 2) ^ 2 := by
        have h2 : ∀ k ∈ Finset.range M,
            Real.cosh (kaufmanGammaAngle K₂ (dualCoupling K₁) (kasteleynSectorAngle N s₂ j)) -
              Real.cos (kasteleynSectorAngle M (-1) k) =
            Real.cosh (kaufmanGammaAngle K₂ (dualCoupling K₁) (kasteleynSectorAngle N s₂ j)) -
              Real.cos ((2 * (k : ℝ) + 1) * Real.pi / M) := fun k _ ↦ by
          rw [kasteleynSectorAngle_def M (-1) k, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
          congr 2; ring
        rw [Finset.prod_congr rfl h2, prod_cosh_sub_cos_odd M hM]
      rw [hL, hR]
      have hcs := Real.cosh_sq_sub_sinh_sq
        ((M : ℝ) * kaufmanGammaAngle K₂ (dualCoupling K₁) (kasteleynSectorAngle N s₂ j) / 2)
      nlinarith

/-- **Finite-torus squeeze bounds** (Section 3.5, L2062–2070): for all `1 ≤ M`, `1 ≤ N`, `0 ≤ K₁`,
and `0 < K₂`, the torus Ising partition function satisfies
$$\frac{1}{2} (2\cosh K_1 \cosh K_2)^{NM} \sqrt{\mathrm{Re}\det A_{1,-1}}
  \le Z_{N,M}^{(t)}(K_1, K_2) \le
  2 (2\cosh K_1 \cosh K_2)^{NM} \sqrt{\mathrm{Re}\det A_{-1,-1}},$$
where $\sqrt{\mathrm{Re}\det A_{-1,-1}}$ is also the maximum of the four sector square roots. -/
theorem torusPartition_kasteleyn_bounds {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 < K₂) :
    (1 / 2 : ℝ) * (2 * Real.cosh K₁ * Real.cosh K₂) ^ (N * M) *
        Real.sqrt ((kasteleynIsingMat M N (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ)
          1 (-1)).det.re) ≤
      torusPartition N M K₁ K₂ ∧
    torusPartition N M K₁ K₂ ≤
      2 * (2 * Real.cosh K₁ * Real.cosh K₂) ^ (N * M) *
        Real.sqrt ((kasteleynIsingMat M N (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ)
          (-1) (-1)).det.re) := by
  let r11 := Real.sqrt ((kasteleynIsingMat M N (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ) 1 1).det.re)
  let r1m :=
    Real.sqrt ((kasteleynIsingMat M N (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ) 1 (-1)).det.re)
  let rm1 :=
    Real.sqrt ((kasteleynIsingMat M N (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ) (-1) 1).det.re)
  let rmm :=
    Real.sqrt ((kasteleynIsingMat M N (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ) (-1) (-1)).det.re)
  have h11_le_1m : r11 ≤ r1m := Real.sqrt_le_sqrt
    (by simpa using kasteleynIsingMat_det_re_le_antiperiodic_row hM hN hK₂ false)
  have hm1_le_mm : rm1 ≤ rmm := Real.sqrt_le_sqrt
    (by simpa using kasteleynIsingMat_det_re_le_antiperiodic_row hM hN hK₂ true)
  have h1m_le_mm : r1m ≤ rmm :=
    Real.sqrt_le_sqrt (kasteleynIsingMat_det_re_le_antiperiodic_col hM hN hK₁ (Or.inr rfl))
  have h11_nn : 0 ≤ r11 := Real.sqrt_nonneg _
  have hm1_nn : 0 ≤ rm1 := Real.sqrt_nonneg _
  have hch_nn : 0 ≤ (2 * Real.cosh K₁ * Real.cosh K₂) ^ (N * M) :=
    pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.cosh_pos K₁).le)
      (Real.cosh_pos K₂).le) _
  rw [torusPartition_eq_kasteleyn_four_sqrt_det hM hN hK₁ hK₂]
  have hsgn_lb : r1m ≤
      (if K₁ < dualCoupling K₂ then (-1 : ℝ) else 1) * r11 + r1m + rm1 + rmm := by
    split_ifs <;> linarith
  have hsgn_ub :
      (if K₁ < dualCoupling K₂ then (-1 : ℝ) else 1) * r11 + r1m + rm1 + rmm ≤ 4 * rmm := by
    split_ifs <;> linarith
  constructor
  · calc (1 / 2 : ℝ) * (2 * Real.cosh K₁ * Real.cosh K₂) ^ (N * M) * r1m =
          (2 * Real.cosh K₁ * Real.cosh K₂) ^ (N * M) * (1 / 2 : ℝ) * r1m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsgn_lb (mul_nonneg hch_nn (by norm_num))
  · calc _ ≤ (2 * Real.cosh K₁ * Real.cosh K₂) ^ (N * M) * (1 / 2 : ℝ) * (4 * rmm) :=
        mul_le_mul_of_nonneg_left hsgn_ub (mul_nonneg hch_nn (by norm_num))
      _ = _ := by ring

/-- **Thermodynamic limit of the 2D toroidal Ising free energy via Kasteleyn's method**
(Section 3.5, eqs. 2070, 2086): for all `0 ≤ K₁` and `0 < K₂` (both off criticality and at the
critical curve),
$$\lim_{N, M \to \infty} \frac{1}{NM} \ln Z_{N,M}^{(t)}(K_1, K_2) =
  \mathrm{onsagerFreeEnergy}(K_1, K_2).$$ -/
theorem tendsto_torusFreeEnergy_kasteleyn {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 < K₂) :
    Tendsto (fun p : ℕ × ℕ ↦
        (1 / ((p.1 : ℝ) * p.2)) * Real.log (torusPartition p.1 p.2 K₁ K₂))
      (atTop ×ˢ atTop) (𝓝 (onsagerFreeEnergy K₁ K₂)) := by
  let detRe (s₁ : ℂ) (p : ℕ × ℕ) : ℝ :=
    (kasteleynIsingMat p.2 p.1 (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ) s₁ (-1)).det.re
  let lb : ℕ × ℕ → ℝ := fun p ↦ (1 / ((p.1 : ℝ) * p.2)) * Real.log (1 / 2 : ℝ) +
    (1 / ((p.1 : ℝ) * p.2)) * Real.log ((2 * Real.cosh K₁ * Real.cosh K₂) ^ (p.1 * p.2) *
      Real.sqrt (detRe 1 p))
  let ub : ℕ × ℕ → ℝ := fun p ↦ (1 / ((p.1 : ℝ) * p.2)) * Real.log 2 +
    (1 / ((p.1 : ℝ) * p.2)) * Real.log ((2 * Real.cosh K₁ * Real.cosh K₂) ^ (p.1 * p.2) *
      Real.sqrt (detRe (-1) p))
  have hprod_atTop : Tendsto (fun p : ℕ × ℕ ↦ (p.1 : ℝ) * p.2) (atTop ×ˢ atTop) atTop :=
    (tendsto_natCast_atTop_atTop.comp tendsto_fst).atTop_mul_atTop₀
      (tendsto_natCast_atTop_atTop.comp tendsto_snd)
  have hinv_zero : Tendsto (fun p : ℕ × ℕ ↦ 1 / ((p.1 : ℝ) * p.2)) (atTop ×ˢ atTop) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hprod_atTop
  have hlb : Tendsto lb (atTop ×ˢ atTop) (𝓝 (onsagerFreeEnergy K₁ K₂)) := by
    have h1 := (hinv_zero.mul_const (Real.log (1 / 2 : ℝ))).add
      (tendsto_sector_freeEnergy_kaufman hK₁ hK₂ false)
    simpa [lb, detRe, zero_mul, zero_add] using h1
  have hub : Tendsto ub (atTop ×ˢ atTop) (𝓝 (onsagerFreeEnergy K₁ K₂)) := by
    have h1 := (hinv_zero.mul_const (Real.log 2)).add
      (tendsto_sector_freeEnergy_kaufman hK₁ hK₂ true)
    simpa [ub, detRe, zero_mul, zero_add] using h1
  have hch_pos : 0 < 2 * Real.cosh K₁ * Real.cosh K₂ :=
    mul_pos (mul_pos (by norm_num) (Real.cosh_pos K₁)) (Real.cosh_pos K₂)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlb hub ?_ ?_
  · filter_upwards [(eventually_ge_atTop 1).prod_mk (eventually_ge_atTop 1)] with p ⟨hN, hM⟩
    have hbd := (torusPartition_kasteleyn_bounds hM hN hK₁ hK₂).1
    have hdet_pos : 0 < detRe 1 p :=
      kasteleynIsingMat_det_re_pos_antiperiodic hM hN (Or.inl rfl) K₁ hK₂
    have hprod_pos : 0 < (2 * Real.cosh K₁ * Real.cosh K₂) ^ (p.1 * p.2) *
        Real.sqrt (detRe 1 p) :=
      mul_pos (pow_pos hch_pos _) (Real.sqrt_pos.mpr hdet_pos)
    have hL_pos : 0 < (1 / 2 : ℝ) * ((2 * Real.cosh K₁ * Real.cosh K₂) ^ (p.1 * p.2) *
        Real.sqrt (detRe 1 p)) := mul_pos (by norm_num) hprod_pos
    have hbd' : (1 / 2 : ℝ) * ((2 * Real.cosh K₁ * Real.cosh K₂) ^ (p.1 * p.2) *
        Real.sqrt (detRe 1 p)) ≤ torusPartition p.1 p.2 K₁ K₂ := by
      simpa only [mul_assoc] using hbd
    have hlog := Real.log_le_log hL_pos hbd'
    rw [Real.log_mul (by norm_num) hprod_pos.ne'] at hlog
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / ((p.1 : ℝ) * p.2)))
    dsimp only [lb]; ring
  · filter_upwards [(eventually_ge_atTop 1).prod_mk (eventually_ge_atTop 1)] with p ⟨hN, hM⟩
    have hbds := torusPartition_kasteleyn_bounds hM hN hK₁ hK₂
    have hdet1_pos : 0 < detRe 1 p :=
      kasteleynIsingMat_det_re_pos_antiperiodic hM hN (Or.inl rfl) K₁ hK₂
    have hdet2_pos : 0 < detRe (-1) p :=
      kasteleynIsingMat_det_re_pos_antiperiodic hM hN (Or.inr rfl) K₁ hK₂
    have hZ_pos : 0 < torusPartition p.1 p.2 K₁ K₂ := lt_of_lt_of_le
      (mul_pos (mul_pos (by norm_num) (pow_pos hch_pos _)) (Real.sqrt_pos.mpr hdet1_pos)) hbds.1
    have hprod_pos : 0 < (2 * Real.cosh K₁ * Real.cosh K₂) ^ (p.1 * p.2) *
        Real.sqrt (detRe (-1) p) :=
      mul_pos (pow_pos hch_pos _) (Real.sqrt_pos.mpr hdet2_pos)
    have hbd' : torusPartition p.1 p.2 K₁ K₂ ≤
        2 * ((2 * Real.cosh K₁ * Real.cosh K₂) ^ (p.1 * p.2) * Real.sqrt (detRe (-1) p)) := by
      simpa only [mul_assoc] using hbds.2
    have hlog := Real.log_le_log hZ_pos hbd'
    rw [Real.log_mul (by norm_num) hprod_pos.ne'] at hlog
    refine (mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / ((p.1 : ℝ) * p.2))).trans
      (le_of_eq ?_)
    dsimp only [ub]; ring

/-- **Thermodynamic limit in the $\tanh$-parameterized Onsager integral form** (eq. 2077),
for all `0 ≤ K₁` and `0 < K₂`. -/
theorem tendsto_torusFreeEnergy_kasteleyn_tanh {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 < K₂) :
    Tendsto (fun p : ℕ × ℕ ↦
        (1 / ((p.1 : ℝ) * p.2)) * Real.log (torusPartition p.1 p.2 K₁ K₂))
      (atTop ×ˢ atTop)
      (𝓝 (Real.log (2 * Real.cosh K₁ * Real.cosh K₂) + (1 / (8 * Real.pi ^ 2)) *
        ∫ w₁ in (0 : ℝ)..(2 * Real.pi), ∫ w₂ in (0 : ℝ)..(2 * Real.pi),
          Real.log (onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂) w₁ w₂))) := by
  rw [← onsagerFreeEnergy_eq_tanh_of_pos hK₁ hK₂]
  exact tendsto_torusFreeEnergy_kasteleyn hK₁ hK₂

end Papers.arxiv_2504_09661
