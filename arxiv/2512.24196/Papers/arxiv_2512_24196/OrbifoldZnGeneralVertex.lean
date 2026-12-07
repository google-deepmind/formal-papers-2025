module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijie Lin, "On the 1-leg Donaldson-Thomas
   $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex", arXiv:2512.24196, https://arxiv.org/abs/2512.24196.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24196.OrbifoldZnNotations
public import Papers.arxiv_2512_24196.OrbifoldZnFormula
public import Papers.arxiv_2512_24196.OrbifoldZnVertex
public import Papers.arxiv_2512_24196.OrbifoldZnChainBounds
import TauCeti.Algebra.BigOperators.ZPow

/-!
# General Three-Leg $\mathbb{Z}_n$-Vertex Formula (`arXiv:2512.24196v2`, Section 2.3)

Completion of the general three-leg Bryan–Cadman–Young $\mathbb{Z}_n$-vertex formula (Theorem
2.21, lines 557–568) of Yijie Lin, *"On the 1-leg Donaldson-Thomas
$\mathbb{Z}_2\times\mathbb{Z}_2$-vertex"* (`arXiv:2512.24196v2`), proved under standard Lean
axioms:

- **General $\mathbb{Z}_n$-vertex formula** (`dtZnVertex_general` and its $n = 4$ specialization
  `dtZnVertex_four_general`):
  $$V_{\lambda\mu\nu}^{\mathbb{Z}_n} = V_{\emptyset\emptyset\emptyset}^{\mathbb{Z}_n} \cdot
    \tilde{q}^{-A_\lambda} \cdot \overline{\tilde{q}^{-A_{\mu'}}} \cdot H_\nu \cdot O_\nu \cdot
    \sum_{\eta \subseteq \mu} \tilde{q}_0^{-|\eta|} \cdot
      \overline{s_{\lambda'/\eta}(\tilde{\mathbf{q}}_{\bullet - \nu})} \cdot
      s_{\mu/\eta}(\tilde{\mathbf{q}}_{\bullet - \nu'}).$$
- **Line-560 transcription counterexample** (`theorem2_21_line560_counterexample`): disproof of the
  literal line-560 display in `arXiv:2512.24196v2` with $(\nu', \nu)$ swapped inside the two skew
  Schur factors, witnessed at $n = 2$, $\lambda = (1)$, $\mu = \emptyset$, $\nu = (2)$.

## Formalization Notes

- **Theorem 2.21 (`On_the_one_leg_Donaldson-Thomas_Z2Z2_vertex.tex:560`, `arXiv:2512.24196v2`)**:
  the displayed formula swaps the subscripts $\nu$ and $\nu'$ in the skew Schur arguments, writing
  $\overline{s_{\lambda'/\eta}(\tilde{\mathbf{q}}_{\bullet - \nu'})} \cdot
  s_{\mu/\eta}(\tilde{\mathbf{q}}_{\bullet - \nu})$ instead of
  $\overline{s_{\lambda'/\eta}(\tilde{\mathbf{q}}_{\bullet - \nu})} \cdot
  s_{\mu/\eta}(\tilde{\mathbf{q}}_{\bullet - \nu'})$. Refuted by
  `theorem2_21_line560_counterexample` and repaired in `dtZnVertex_general`.
-/

public section

namespace Papers.arxiv_2512_24196

open MvPowerSeries AlgebraicGeometry
open scoped BigOperators

private abbrev PS (n : ℕ) := MvPowerSeries (ZMod n) ℚ

/-! ### 3. Renormalized leg factor and base-degree monomial identity -/

section LegFactorIdentity

private lemma card_filter_Icc_neg_mod (n : ℕ) [NeZero n] (j : ℕ) (k : Fin n) :
    ((Finset.Icc (-(j : ℤ)) (-1)).filter fun m : ℤ ↦ (m : ZMod n) = (k.1 : ZMod n)).card =
      (j + k.1) / n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  symm; rw [← Finset.card_range ((j + k.1) / n)]
  refine Finset.card_bij (fun q _ ↦ -((n * (q + 1) - k.1 : ℕ) : ℤ))
    (fun q hq ↦ ?_) (fun q₁ _ q₂ _ h ↦ ?_) (fun m hm ↦ ?_)
  · rw [Finset.mem_range] at hq
    have hklt : k.1 < n := k.isLt
    have hqle : n * (q + 1) ≤ j + k.1 := by
      have := Nat.mul_div_le (j + k.1) n; nlinarith
    have hge1 : 1 ≤ n * (q + 1) - k.1 := by
      have : n ≤ n * (q + 1) := Nat.le_mul_of_pos_right n (Nat.succ_pos q); omega
    have hsub_le : n * (q + 1) - k.1 ≤ j := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    have hcast : (-((n * (q + 1) - k.1 : ℕ) : ℤ)) =
        (k.1 : ℤ) - (n : ℤ) * ((q + 1 : ℕ) : ℤ) := by
      have : k.1 ≤ n * (q + 1) := by nlinarith
      omega
    rw [hcast]; push_cast; simp
  · have hklt : k.1 < n := k.isLt
    have h1 : k.1 ≤ n * (q₁ + 1) := by nlinarith
    have h2 : k.1 ≤ n * (q₂ + 1) := by nlinarith
    have hsub : n * (q₁ + 1) - k.1 = n * (q₂ + 1) - k.1 := by omega
    have hmul : n * (q₁ + 1) = n * (q₂ + 1) := by omega
    have hsucc := Nat.eq_of_mul_eq_mul_left hn hmul
    omega
  · obtain ⟨hIcc, hmod⟩ := Finset.mem_filter.mp hm; rw [Finset.mem_Icc] at hIcc
    set s : ℕ := (-m).toNat
    have hs1 : 1 ≤ s := by omega
    have hsj : s ≤ j := by omega
    have hm_eq : m = -(s : ℤ) := by omega
    have hdiv : n ∣ s + k.1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      have h' : (-(s : ZMod n)) = (k.1 : ZMod n) := by
        simpa [hm_eq] using hmod
      push_cast; rw [← h']; ring
    obtain ⟨t, ht⟩ := hdiv
    have ht1 : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      subst ht0; simp at ht; omega
    refine ⟨t - 1, Finset.mem_range.mpr ?_, ?_⟩
    · have : t ≤ (j + k.1) / n := (Nat.le_div_iff_mul_le hn).mpr (by nlinarith)
      omega
    · have : n * (t - 1 + 1) = s + k.1 := by rw [Nat.sub_add_cancel ht1]; omega
      omega

private lemma card_filter_Icc_pos_mod (n : ℕ) [NeZero n] (i : ℕ) (k : Fin n) :
    ((Finset.Icc (1 : ℤ) (i : ℤ)).filter fun m : ℤ ↦ (m : ZMod n) = -(k.1 : ZMod n)).card =
      (i + k.1) / n := by
  rw [← card_filter_Icc_neg_mod n i k]
  refine Finset.card_bij (fun m _ ↦ -m)
    (fun m hm ↦ by
      obtain ⟨hIcc, hmod⟩ := Finset.mem_filter.mp hm; rw [Finset.mem_Icc] at hIcc
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      push_cast; rw [hmod, neg_neg])
    (fun _ _ _ _ h ↦ neg_inj.mp h)
    (fun m hm ↦ by
      obtain ⟨hIcc, hmod⟩ := Finset.mem_filter.mp hm; rw [Finset.mem_Icc] at hIcc
      refine ⟨-m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, neg_neg m⟩
      push_cast; rw [hmod])

private lemma prod_Icc_neg_eq_znLegFactorA (n : ℕ) [NeZero n] (lam : YoungDiagram) :
    (∏ p ∈ lam.bcyCells, (∏ m ∈ Finset.Icc (-(p.1 : ℤ)) (-1), znQ n (m : ZMod n))⁻¹) =
      znLegFactorA n lam := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hinner (j : ℕ) : (∏ m ∈ Finset.Icc (-(j : ℤ)) (-1), znQ n (m : ZMod n))⁻¹ =
      ∏ k : Fin n, znQ n (k.1 : ZMod n) ^ (-(((j + k.1) / n : ℕ) : ℤ)) := by
    rw [← Finset.prod_fiberwise_of_maps_to
        (g := fun m : ℤ ↦ (⟨(m : ZMod n).val, ZMod.val_lt _⟩ : Fin n))
        (fun _ _ ↦ Finset.mem_univ _),
      ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hfilt : (Finset.Icc (-(j : ℤ)) (-1)).filter
          (fun m : ℤ ↦ (⟨(m : ZMod n).val, ZMod.val_lt _⟩ : Fin n) = k) =
        (Finset.Icc (-(j : ℤ)) (-1)).filter fun m : ℤ ↦ (m : ZMod n) = (k.1 : ZMod n) := by
      ext m; simp only [Finset.mem_filter, Fin.ext_iff]
      refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h, ZMod.val_natCast_of_lt k.isLt]⟩
      rw [← ZMod.natCast_zmod_val (m : ZMod n), h]
    rw [hfilt, Finset.prod_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2],
      Finset.prod_const, card_filter_Icc_neg_mod n j k, zpow_neg, zpow_natCast]
  simp_rw [hinner]
  rw [Finset.prod_comm, znLegFactorA_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [znLegExpA_def, ← Finset.sum_neg_distrib,
    ← Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (Ne.isUnit (znQ_ne_zero n (k.1 : ZMod n)))]

private lemma prod_Icc_pos_eq_conj_znLegFactorA (n : ℕ) [NeZero n] (μ : YoungDiagram) :
    (∏ q ∈ μ.transpose.bcyCells, (∏ m ∈ Finset.Icc (1 : ℤ) (q.1 : ℤ), znQ n (m : ZMod n))⁻¹) =
      znConjEquiv n (znLegFactorA n μ.transpose) := by
  have hinner (i : ℕ) : (∏ m ∈ Finset.Icc (1 : ℤ) (i : ℤ), znQ n (m : ZMod n))⁻¹ =
      ∏ k : Fin n, znQ n (-(k.1 : ZMod n)) ^ (-(((i + k.1) / n : ℕ) : ℤ)) := by
    rw [← Finset.prod_fiberwise_of_maps_to
        (g := fun m : ℤ ↦ (⟨(-(m : ZMod n)).val, ZMod.val_lt _⟩ : Fin n))
        (fun _ _ ↦ Finset.mem_univ _),
      ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hfilt : (Finset.Icc (1 : ℤ) (i : ℤ)).filter
          (fun m : ℤ ↦ (⟨(-(m : ZMod n)).val, ZMod.val_lt _⟩ : Fin n) = k) =
        (Finset.Icc (1 : ℤ) (i : ℤ)).filter fun m : ℤ ↦ (m : ZMod n) = -(k.1 : ZMod n) := by
      ext m; simp only [Finset.mem_filter, Fin.ext_iff]
      refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ by
        rw [h, neg_neg, ZMod.val_natCast_of_lt k.isLt]⟩
      have h1 : -(m : ZMod n) = (k.1 : ZMod n) := by
        rw [← ZMod.natCast_zmod_val (-(m : ZMod n)), h]
      rw [← neg_neg (m : ZMod n), h1]
    rw [hfilt, Finset.prod_congr rfl fun m hm ↦ by rw [(Finset.mem_filter.mp hm).2],
      Finset.prod_const, card_filter_Icc_pos_mod n i k, zpow_neg, zpow_natCast]
  simp_rw [hinner]
  rw [Finset.prod_comm, znLegFactorA_def, map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [map_zpow₀, znConjEquiv_znQ, znLegExpA_def, ← Finset.sum_neg_distrib,
    ← Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (Ne.isUnit (znQ_ne_zero n (-(k.1 : ZMod n))))]

private lemma renormCount_mul_prodY_prodX_eq_legFactor_mul_baseDeg (n : ℕ) [NeZero n]
    (lam μ ν : YoungDiagram) {B : ℕ} (hB : znLegBound lam μ ν < B) :
    (∏ g : ZMod n, znQ n g ^ (⊥ : Asymptotic3DPartition lam μ ν).renormCount (znColoring n) g) *
        algebraMap (PS n) (FormalSeriesField (ZMod n))
          (znProdY n B ^ lam.transpose.card * znProdX n B ^ μ.card) =
      znLegFactorA n lam * znConjEquiv n (znLegFactorA n μ.transpose) *
        algebraMap (PS n) (FormalSeriesField (ZMod n))
          (monomial (znBaseDeg n lam μ ν B) (1 : ℚ)) := by
  have hbL := le_max_left (max (lam.rowLen 0) (ν.colLen 0)) (max (μ.colLen 0) (ν.rowLen 0))
  have hbR := le_max_right (max (lam.rowLen 0) (ν.colLen 0)) (max (μ.colLen 0) (ν.rowLen 0))
  have hlam0 : lam.rowLen 0 < B := by
    have := le_max_left (lam.rowLen 0) (ν.colLen 0); rw [znLegBound_def] at hB; omega
  have hνc0 : ν.colLen 0 < B := by
    have := le_max_right (lam.rowLen 0) (ν.colLen 0); rw [znLegBound_def] at hB; omega
  have hμ0 : μ.colLen 0 < B := by
    have := le_max_left (μ.colLen 0) (ν.rowLen 0); rw [znLegBound_def] at hB; omega
  have hνr0 : ν.rowLen 0 < B := by
    have := le_max_right (μ.colLen 0) (ν.rowLen 0); rw [znLegBound_def] at hB; omega
  let Box := Finset.range (2 * B) ×ˢ Finset.range (2 * B) ×ˢ
    Finset.range (max (lam.colLen 0) (μ.rowLen 0))
  let SBox := Box.filter fun x ↦
    -(B : ℤ) ≤ (x.1 : ℤ) - (x.2.1 : ℤ) ∧ (x.1 : ℤ) - (x.2.1 : ℤ) ≤ B ∧
      x ∈ Asymptotic3DPartition.legUnion lam μ ν
  have hsub_dt : Asymptotic3DPartition.doubleTripleLegFinset lam μ ν ⊆ SBox := fun x hx ↦ by
    have hmem := Asymptotic3DPartition.mem_doubleTripleLegFinset.mp hx
    rw [Asymptotic3DPartition.doubleTripleLegFinset_def] at hx
    obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx1, hx23⟩ := Finset.mem_product.mp hprod
    obtain ⟨hx2, hx3⟩ := Finset.mem_product.mp hx23
    rw [Finset.mem_range] at hx1 hx2 hx3
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr hx3⟩⟩,
      by omega, by omega, hmem.1⟩
  have hR_eq : (∏ g : ZMod n,
        znQ n g ^ (⊥ : Asymptotic3DPartition lam μ ν).renormCount (znColoring n) g) =
      ∏ x ∈ SBox, znQ n (znColoring n x) ^ Asymptotic3DPartition.boxWeight lam μ ν x := by
    have h1 : (∏ g : ZMod n,
          znQ n g ^ (⊥ : Asymptotic3DPartition lam μ ν).renormCount (znColoring n) g) =
        ∏ x ∈ Asymptotic3DPartition.doubleTripleLegFinset lam μ ν,
          znQ n (znColoring n x) ^ Asymptotic3DPartition.boxWeight lam μ ν x := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun x ↦ znColoring n x)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun g _ ↦ ?_
      rw [Asymptotic3DPartition.renormCount_bot_eq_sum,
        ← Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (Ne.isUnit (znQ_ne_zero n g))]
      exact Finset.prod_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]
    rw [h1]; refine Finset.prod_subset hsub_dt fun x hx hnot ↦ ?_
    have hlu := (Finset.mem_filter.mp hx).2.2.2
    have hbw : Asymptotic3DPartition.boxWeight lam μ ν x = 0 := by
      by_contra hne; exact hnot (Asymptotic3DPartition.mem_doubleTripleLegFinset.mpr ⟨hlu, hne⟩)
    rw [hbw, zpow_zero]
  have hbase_eq : algebraMap (PS n) (FormalSeriesField (ZMod n))
        (monomial (znBaseDeg n lam μ ν B) (1 : ℚ)) =
      ∏ x ∈ SBox, znQ n (znColoring n x) ^ (if ¬ ν.memBCY (x.1, x.2.1) then (1 : ℤ) else 0) := by
    have hmon : monomial (znBaseDeg n lam μ ν B) (1 : ℚ) =
        ∏ m ∈ Finset.Icc (-(B : ℤ)) B,
          (MvPowerSeries.X (m : ZMod n) : PS n) ^
            ((⊥ : Asymptotic3DPartition lam μ ν).diagSlice m).card := by
      rw [znBaseDeg_def, prod_X_pow_eq_monomial_sum]
    have hcard_slice (m : ℤ) (hm : m ∈ Finset.Icc (-(B : ℤ)) B) :
        ((⊥ : Asymptotic3DPartition lam μ ν).diagSlice m).card =
          (SBox.filter fun x ↦ (x.1 : ℤ) - (x.2.1 : ℤ) = m ∧ ¬ ν.memBCY (x.1, x.2.1)).card := by
      rw [Finset.mem_Icc] at hm
      refine Finset.card_bij
        (fun p _ ↦ ((ν.sliceRay m p.1).1, (ν.sliceRay m p.1).2, p.2))
        (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun x hx ↦ ?_)
      · have hp' := (Asymptotic3DPartition.mem_iff_lt_colHeight (ν.not_memBCY_sliceRay m p.1)).mpr
          ((Asymptotic3DPartition.rowLen_diagSlice _ m p.1) ▸
            YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells p).mp hp))
        have hlu : ((ν.sliceRay m p.1).1, (ν.sliceRay m p.1).2, p.2) ∈
            Asymptotic3DPartition.legUnion lam μ ν := Asymptotic3DPartition.mem_bot.mp hp'
        have hsub := ν.fst_sub_snd_sliceRay m p.1
        have hnot3 := ν.not_memBCY_sliceRay m p.1
        have hbox : ((ν.sliceRay m p.1).1, (ν.sliceRay m p.1).2, p.2) ∈ Box := by
          rw [Asymptotic3DPartition.mem_legUnion] at hlu
          dsimp only at hlu
          rcases hlu with h1 | h2 | h3
          · have hj : (ν.sliceRay m p.1).2 < lam.rowLen 0 :=
              lt_of_lt_of_le h1 (lam.rowLen_anti 0 p.2 (Nat.zero_le p.2))
            have hk : p.2 < lam.colLen 0 :=
              lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp
                (YoungDiagram.mem_iff_lt_rowLen.mpr h1)) (lam.colLen_anti 0 _ (Nat.zero_le _))
            exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
              Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
                Finset.mem_range.mpr (lt_of_lt_of_le hk (le_max_left _ _))⟩⟩
          · have hi : (ν.sliceRay m p.1).1 < μ.colLen 0 :=
              lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.mp
                (YoungDiagram.mem_iff_lt_rowLen.mpr h2)) (μ.colLen_anti 0 _ (Nat.zero_le _))
            have hk : p.2 < μ.rowLen 0 :=
              lt_of_lt_of_le h2 (μ.rowLen_anti 0 _ (Nat.zero_le _))
            exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
              Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
                Finset.mem_range.mpr (lt_of_lt_of_le hk (le_max_right _ _))⟩⟩
          · exact absurd (YoungDiagram.memBCY_iff.mpr h3) hnot3
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨hbox, by dsimp only; omega, by dsimp only; omega, hlu⟩, hsub, hnot3⟩
      · have h1 := congrArg Prod.fst h; have h3 := congrArg (fun x ↦ x.2.2) h
        dsimp only at h1 h3; simp only [YoungDiagram.sliceRay_def] at h1; ext <;> omega
      · obtain ⟨hxS, hxm, hnot3⟩ := Finset.mem_filter.mp hx
        have hlu := (Finset.mem_filter.mp hxS).2.2.2
        have hray : ν.sliceRay m (min x.1 x.2.1 - ν.bcyDiagCount m) = (x.1, x.2.1) := by
          simpa only [hxm] using ν.sliceRay_sub_bcyDiagCount hnot3
        refine ⟨(min x.1 x.2.1 - ν.bcyDiagCount m, x.2.2), ?_, by dsimp only; rw [hray]⟩
        rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
          Asymptotic3DPartition.rowLen_diagSlice, hray,
          ← Asymptotic3DPartition.mem_iff_lt_colHeight hnot3]
        exact Asymptotic3DPartition.mem_bot.mpr hlu
    rw [hmon, map_prod]
    have hstep1 : (∏ m ∈ Finset.Icc (-(B : ℤ)) B,
          algebraMap (PS n) (FormalSeriesField (ZMod n))
            ((MvPowerSeries.X (m : ZMod n) : PS n) ^
              ((⊥ : Asymptotic3DPartition lam μ ν).diagSlice m).card)) =
        ∏ x ∈ SBox.filter (fun x ↦ ¬ ν.memBCY (x.1, x.2.1)), znQ n (znColoring n x) := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun x : ℕ × ℕ × ℕ ↦ (x.1 : ℤ) - (x.2.1 : ℤ))
        (fun x hx ↦ by
          have h := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
          exact Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩)]
      refine Finset.prod_congr rfl fun m hm ↦ ?_
      rw [map_pow, ← qVar_def, ← znQ_def, hcard_slice m hm, ← Finset.prod_const]
      refine Finset.prod_congr (by ext x; simp only [Finset.mem_filter]; tauto) fun x hx ↦ ?_
      have hxm := (Finset.mem_filter.mp hx).2
      rw [znColoring_apply, ← hxm]; push_cast; rfl
    rw [hstep1]
    symm
    rw [← Finset.prod_filter_mul_prod_filter_not SBox (fun x ↦ ¬ ν.memBCY (x.1, x.2.1))]
    rw [Finset.prod_eq_one (s := SBox.filter (fun x ↦ ¬ ¬ ν.memBCY (x.1, x.2.1))) fun x hx ↦ by
        rw [ite_eq_right (Finset.mem_filter.mp hx).2, zpow_zero], mul_one]
    exact Finset.prod_congr rfl fun x hx ↦ by
      rw [ite_eq_left (Finset.mem_filter.mp hx).2, zpow_one]
  have hdiv : (∏ g : ZMod n,
        znQ n g ^ (⊥ : Asymptotic3DPartition lam μ ν).renormCount (znColoring n) g) /
      algebraMap (PS n) (FormalSeriesField (ZMod n))
        (monomial (znBaseDeg n lam μ ν B) (1 : ℚ)) =
      (∏ x ∈ SBox.filter (fun x ↦ lam.memBCY (x.2.1, x.2.2)), (znQ n (znColoring n x))⁻¹) *
        (∏ x ∈ SBox.filter (fun x ↦ μ.memBCY (x.2.2, x.1)), (znQ n (znColoring n x))⁻¹) := by
    rw [hR_eq, hbase_eq, ← Finset.prod_div_distrib]
    have hpt : (∏ x ∈ SBox,
          znQ n (znColoring n x) ^ Asymptotic3DPartition.boxWeight lam μ ν x /
            znQ n (znColoring n x) ^ (if ¬ ν.memBCY (x.1, x.2.1) then (1 : ℤ) else 0)) =
        (∏ x ∈ SBox, znQ n (znColoring n x) ^
          (-(if lam.memBCY (x.2.1, x.2.2) then (1 : ℤ) else 0))) *
        (∏ x ∈ SBox, znQ n (znColoring n x) ^
          (-(if μ.memBCY (x.2.2, x.1) then (1 : ℤ) else 0))) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [← zpow_sub₀ (znQ_ne_zero n _), ← zpow_add₀ (znQ_ne_zero n _)]
      congr 1; rw [Asymptotic3DPartition.boxWeight_def]; split_ifs <;> ring
    rw [hpt]; congr 1
    · rw [← Finset.prod_filter_mul_prod_filter_not SBox (fun x ↦ lam.memBCY (x.2.1, x.2.2))]
      rw [Finset.prod_eq_one (s := SBox.filter (fun x ↦ ¬ lam.memBCY (x.2.1, x.2.2))) fun x hx ↦ by
          rw [ite_eq_right (Finset.mem_filter.mp hx).2, neg_zero, zpow_zero], mul_one]
      exact Finset.prod_congr rfl fun x hx ↦ by
        rw [ite_eq_left (Finset.mem_filter.mp hx).2, zpow_neg_one]
    · rw [← Finset.prod_filter_mul_prod_filter_not SBox (fun x ↦ μ.memBCY (x.2.2, x.1))]
      rw [Finset.prod_eq_one (s := SBox.filter (fun x ↦ ¬ μ.memBCY (x.2.2, x.1))) fun x hx ↦ by
          rw [ite_eq_right (Finset.mem_filter.mp hx).2, neg_zero, zpow_zero], mul_one]
      exact Finset.prod_congr rfl fun x hx ↦ by
        rw [ite_eq_left (Finset.mem_filter.mp hx).2, zpow_neg_one]
  have hleg1 : (∏ x ∈ SBox.filter (fun x ↦ lam.memBCY (x.2.1, x.2.2)),
        (znQ n (znColoring n x))⁻¹) =
      znLegFactorA n lam *
        (algebraMap (PS n) (FormalSeriesField (ZMod n)) (znProdY n B))⁻¹ ^ lam.transpose.card := by
    have hbij : (∏ x ∈ SBox.filter (fun x ↦ lam.memBCY (x.2.1, x.2.2)),
          (znQ n (znColoring n x))⁻¹) =
        ∏ p ∈ lam.bcyCells, ∏ m ∈ Finset.Icc (-(p.1 : ℤ)) B, (znQ n (m : ZMod n))⁻¹ := by
      rw [Finset.prod_sigma']
      refine Finset.prod_bij (fun x _ ↦ ⟨(x.2.1, x.2.2), (x.1 : ℤ) - (x.2.1 : ℤ)⟩)
        (fun x hx ↦ by
          obtain ⟨hxS, hlam⟩ := Finset.mem_filter.mp hx
          have hI := (Finset.mem_filter.mp hxS).2
          exact Finset.mem_sigma.mpr ⟨YoungDiagram.mem_bcyCells.mpr hlam,
            Finset.mem_Icc.mpr ⟨by dsimp only; omega, hI.2.1⟩⟩)
        (fun x₁ _ x₂ _ h ↦ by
          have h1 := congrArg Sigma.fst h; have h2 := congrArg Sigma.snd h
          dsimp only at h1 h2
          obtain ⟨hj, hk⟩ := Prod.mk.inj h1
          ext <;> [omega; exact hj; exact hk])
        (fun ⟨p, m⟩ hpm ↦ by
          obtain ⟨hp, hm⟩ := Finset.mem_sigma.mp hpm
          dsimp only at hp hm; rw [Finset.mem_Icc] at hm
          have hlam := YoungDiagram.mem_bcyCells.mp hp
          have hp1 : p.1 < lam.rowLen 0 := lt_of_lt_of_le (YoungDiagram.memBCY_iff.mp hlam)
            (lam.rowLen_anti 0 p.2 (Nat.zero_le p.2))
          have hp2 : p.2 < lam.colLen 0 := lt_of_lt_of_le
            (YoungDiagram.memBCY_iff_lt_colLen.mp hlam) (lam.colLen_anti 0 p.1 (Nat.zero_le p.1))
          refine ⟨((m + (p.1 : ℤ)).toNat, p.1, p.2), ?_,
            Sigma.ext rfl (heq_of_eq (by dsimp only; omega))⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
              Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
                Finset.mem_range.mpr (lt_of_lt_of_le hp2 (le_max_left _ _))⟩⟩,
              by dsimp only; omega, by dsimp only; omega,
              Asymptotic3DPartition.mem_legUnion.mpr (Or.inl (YoungDiagram.memBCY_iff.mp hlam))⟩,
            hlam⟩)
        (fun x _ ↦ by dsimp only; rw [znColoring_apply]; push_cast; rfl)
    have hPY_Icc : (∏ m ∈ Finset.Icc (0 : ℤ) B, znQ n (m : ZMod n)) =
        algebraMap (PS n) (FormalSeriesField (ZMod n)) (znProdY n B) := by
      rw [znProdY_def, map_prod]; symm
      refine Finset.prod_bij (fun s _ ↦ (s : ℤ))
        (fun s hs ↦ by rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ ⟨m.toNat, by rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega,
          by rw [Finset.mem_Icc] at hm; omega⟩)
        (fun _ _ ↦ by rw [znQ_def, qVar_def]; push_cast; rfl)
    rw [hbij, ← prod_Icc_neg_eq_znLegFactorA n lam]
    have hsplit (p : ℕ × ℕ) : (∏ m ∈ Finset.Icc (-(p.1 : ℤ)) B, (znQ n (m : ZMod n))⁻¹) =
        (∏ m ∈ Finset.Icc (-(p.1 : ℤ)) (-1), znQ n (m : ZMod n))⁻¹ *
          (algebraMap (PS n) (FormalSeriesField (ZMod n)) (znProdY n B))⁻¹ := by
      rw [← hPY_Icc, Finset.prod_inv_distrib, ← mul_inv_rev,
        mul_comm (∏ m ∈ Finset.Icc (0 : ℤ) B, _),
        ← Finset.prod_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
          rw [Finset.mem_Icc] at h1 h2; omega),
        show Finset.Icc (-(p.1 : ℤ)) (-1) ∪ Finset.Icc (0 : ℤ) B =
            Finset.Icc (-(p.1 : ℤ)) B by
          ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega]
    simp_rw [hsplit]; rw [Finset.prod_mul_distrib, Finset.prod_const, YoungDiagram.bcyCells_def]
  have hleg2 : (∏ x ∈ SBox.filter (fun x ↦ μ.memBCY (x.2.2, x.1)),
        (znQ n (znColoring n x))⁻¹) =
      znConjEquiv n (znLegFactorA n μ.transpose) *
        (algebraMap (PS n) (FormalSeriesField (ZMod n)) (znProdX n B))⁻¹ ^ μ.card := by
    have hmem_tr (i k : ℕ) : μ.transpose.memBCY (i, k) ↔ μ.memBCY (k, i) := by
      rw [YoungDiagram.memBCY_iff, YoungDiagram.rowLen_transpose,
        ← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.memBCY_iff]
    have hbij : (∏ x ∈ SBox.filter (fun x ↦ μ.memBCY (x.2.2, x.1)),
          (znQ n (znColoring n x))⁻¹) =
        ∏ q ∈ μ.transpose.bcyCells, ∏ m ∈ Finset.Icc (-(B : ℤ)) (q.1 : ℤ),
          (znQ n (m : ZMod n))⁻¹ := by
      rw [Finset.prod_sigma']
      refine Finset.prod_bij (fun x _ ↦ ⟨(x.1, x.2.2), (x.1 : ℤ) - (x.2.1 : ℤ)⟩)
        (fun x hx ↦ by
          obtain ⟨hxS, hμ⟩ := Finset.mem_filter.mp hx
          have hI := (Finset.mem_filter.mp hxS).2
          exact Finset.mem_sigma.mpr ⟨YoungDiagram.mem_bcyCells.mpr ((hmem_tr _ _).mpr hμ),
            Finset.mem_Icc.mpr ⟨hI.1, by dsimp only; omega⟩⟩)
        (fun x₁ _ x₂ _ h ↦ by
          have h1 := congrArg Sigma.fst h; have h2 := congrArg Sigma.snd h
          dsimp only at h1 h2
          obtain ⟨hi, hk⟩ := Prod.mk.inj h1
          ext <;> [exact hi; omega; exact hk])
        (fun ⟨q, m⟩ hqm ↦ by
          obtain ⟨hq, hm⟩ := Finset.mem_sigma.mp hqm
          dsimp only at hq hm; rw [Finset.mem_Icc] at hm
          have hμ : μ.memBCY (q.2, q.1) := (hmem_tr _ _).mp (YoungDiagram.mem_bcyCells.mp hq)
          have hq1 : q.1 < μ.colLen 0 := lt_of_lt_of_le
            (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr
              (YoungDiagram.memBCY_iff.mp hμ))) (μ.colLen_anti 0 q.2 (Nat.zero_le q.2))
          have hq2 : q.2 < μ.rowLen 0 := lt_of_lt_of_le (YoungDiagram.memBCY_iff.mp hμ)
            (μ.rowLen_anti 0 q.1 (Nat.zero_le q.1))
          refine ⟨(q.1, ((q.1 : ℤ) - m).toNat, q.2), ?_,
            Sigma.ext rfl (heq_of_eq (by dsimp only; omega))⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
              Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
                Finset.mem_range.mpr (lt_of_lt_of_le hq2 (le_max_right _ _))⟩⟩,
              by dsimp only; omega, by dsimp only; omega,
              Asymptotic3DPartition.mem_legUnion.mpr
                (Or.inr (Or.inl (YoungDiagram.memBCY_iff.mp hμ)))⟩,
            hμ⟩)
        (fun x _ ↦ by dsimp only; rw [znColoring_apply]; push_cast; rfl)
    have hPX_Icc : (∏ m ∈ Finset.Icc (-(B : ℤ)) 0, znQ n (m : ZMod n)) =
        algebraMap (PS n) (FormalSeriesField (ZMod n)) (znProdX n B) := by
      rw [znProdX_def, map_prod]; symm
      refine Finset.prod_bij (fun s _ ↦ -(s : ℤ))
        (fun s hs ↦ by rw [Finset.mem_range] at hs; rw [Finset.mem_Icc]; omega)
        (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ ⟨(-m).toNat, by rw [Finset.mem_Icc] at hm; rw [Finset.mem_range]; omega,
          by rw [Finset.mem_Icc] at hm; omega⟩)
        (fun _ _ ↦ by rw [znQ_def, qVar_def]; push_cast; rfl)
    rw [hbij, ← prod_Icc_pos_eq_conj_znLegFactorA n μ]
    have hsplit (q : ℕ × ℕ) : (∏ m ∈ Finset.Icc (-(B : ℤ)) (q.1 : ℤ), (znQ n (m : ZMod n))⁻¹) =
        (∏ m ∈ Finset.Icc (1 : ℤ) (q.1 : ℤ), znQ n (m : ZMod n))⁻¹ *
          (algebraMap (PS n) (FormalSeriesField (ZMod n)) (znProdX n B))⁻¹ := by
      rw [← hPX_Icc, Finset.prod_inv_distrib, ← mul_inv_rev,
        ← Finset.prod_union (Finset.disjoint_left.mpr fun m h1 h2 ↦ by
          rw [Finset.mem_Icc] at h1 h2; omega),
        show Finset.Icc (-(B : ℤ)) 0 ∪ Finset.Icc (1 : ℤ) (q.1 : ℤ) =
            Finset.Icc (-(B : ℤ)) (q.1 : ℤ) by
          ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega]
    simp_rw [hsplit]; rw [Finset.prod_mul_distrib, Finset.prod_const, YoungDiagram.bcyCells_def,
      YoungDiagram.transpose_transpose]
  have hbase_ne : algebraMap (PS n) (FormalSeriesField (ZMod n))
      (monomial (znBaseDeg n lam μ ν B) (1 : ℚ)) ≠ 0 := by
    rw [hbase_eq]; exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ zpow_ne_zero _ (znQ_ne_zero n _)
  have hPY_ne : algebraMap (PS n) (FormalSeriesField (ZMod n)) (znProdY n B) ≠ 0 := by
    rw [algebraMap_znProdY]; exact mul_ne_zero (znBoldQ_ne_zero n B) (znQ_ne_zero n 0)
  have hPX_ne : algebraMap (PS n) (FormalSeriesField (ZMod n)) (znProdX n B) ≠ 0 := by
    rw [algebraMap_znProdX]; exact inv_ne_zero (znBoldQ_ne_zero n _)
  rw [hleg1, hleg2] at hdiv
  rw [map_mul, map_pow, map_pow]
  have hdiv' := congrArg (· *
      algebraMap (PS n) (FormalSeriesField (ZMod n))
        (monomial (znBaseDeg n lam μ ν B) (1 : ℚ)) *
      (algebraMap (PS n) (FormalSeriesField (ZMod n)) (znProdY n B) ^ lam.transpose.card *
        algebraMap (PS n) (FormalSeriesField (ZMod n)) (znProdX n B) ^ μ.card)) hdiv
  rw [div_mul_cancel₀ _ hbase_ne] at hdiv'
  rw [hdiv']; simp only [inv_pow]
  field_simp [hPY_ne, hPX_ne]

end LegFactorIdentity

/-! ### 4. General three-leg $\mathbb{Z}_n$-vertex formula (`dtZnVertex_general`) -/

section GeneralZnVertex

private lemma dtZnVertex_bot_bot_eq_algebraMap_extra (n : ℕ) [NeZero n] (ν : YoungDiagram) :
    dtZnVertex n ⊥ ⊥ ν =
      algebraMap (PS n) (FormalSeriesField (ZMod n))
        (extraPartitionSeries (znColoring n) ⊥ ⊥ ν) := by
  have hdbl : Asymptotic3DPartition.doubleTripleLegFinset ⊥ ⊥ ν = ∅ := by
    ext x; rw [Asymptotic3DPartition.mem_doubleTripleLegFinset,
      Asymptotic3DPartition.mem_legUnion_and_boxWeight_ne_zero_iff]; simp
  rw [dtZnVertex_def, orbifoldVertex_eq_prod]
  suffices h1 : (∏ g : ZMod n,
        (algebraMap (PS n) (FormalSeriesField (ZMod n)) (MvPowerSeries.X g)) ^
          ((⊥ : Asymptotic3DPartition ⊥ ⊥ ν).renormCount (znColoring n) g)) = 1 by
    rw [h1, one_mul]
  exact Finset.prod_eq_one fun g _ ↦ by
    rw [Asymptotic3DPartition.renormCount_bot_eq_sum, hdbl, Finset.filter_empty, Finset.sum_empty,
      zpow_zero]

private lemma znLegFactorA_eq_prod_zmod (n : ℕ) [NeZero n] (lam : YoungDiagram) :
    znLegFactorA n lam = ∏ g : ZMod n, znQ n g ^ (-znLegExpA lam g.val n) := by
  rw [znLegFactorA_def]
  exact Finset.prod_bij (fun k _ ↦ (k.1 : ZMod n)) (fun _ _ ↦ Finset.mem_univ _)
    (fun k₁ _ k₂ _ h ↦ Fin.ext <| by
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt k₁.isLt, ZMod.val_natCast_of_lt k₂.isLt] at hv)
    (fun g _ ↦ ⟨⟨g.val, ZMod.val_lt g⟩, Finset.mem_univ _, ZMod.natCast_zmod_val g⟩)
    (fun k _ ↦ by rw [ZMod.val_natCast_of_lt k.isLt])

private lemma znConjEquiv_znLegFactorA_eq_prod_zmod (n : ℕ) [NeZero n] (μ : YoungDiagram) :
    znConjEquiv n (znLegFactorA n μ) = ∏ g : ZMod n, znQ n g ^ (-znLegExpA μ (-g).val n) := by
  rw [znLegFactorA_eq_prod_zmod, map_prod]
  refine (Equiv.prod_comp (Equiv.neg (ZMod n)) _).symm.trans (Finset.prod_congr rfl fun g _ ↦ ?_)
  simp only [Equiv.neg_apply, map_zpow₀, znConjEquiv_znQ, neg_neg]

/-- General three-leg Bryan–Cadman–Young formula for the orbifold Donaldson–Thomas
$\mathbb{Z}_n$-vertex $V_{\lambda\mu\nu}^{\mathbb{Z}_n}$ with repaired $(\nu, \nu')$ skew-Schur
specializations. -/
theorem dtZnVertex_general (n : ℕ) [NeZero n] (lam μ ν : YoungDiagram) :
    dtZnVertex n lam μ ν =
      znZeroLegFormula n * znLegFactorA n lam * znConjEquiv n (znLegFactorA n μ.transpose) *
        znFactorH n ν * znFactorO n ν *
        ∑ η ∈ μ.subdiagrams, znQ n 0 ^ (-(η.card : ℤ)) *
          znConjEquiv n (znSkewSchurEval n lam.transpose η ν) *
          znSkewSchurEval n μ η ν.transpose := by
  let rExp (g : ZMod n) : ℤ := (⊥ : Asymptotic3DPartition lam μ ν).renormCount (znColoring n) g
  let aExp (g : ZMod n) : ℤ := -znLegExpA lam g.val n - znLegExpA μ.transpose (-g).val n
  let nFix (g : ZMod n) : ℕ := (rExp g).natAbs + (aExp g).natAbs
  let eN : ZMod n →₀ ℕ := ∑ g : ZMod n, Finsupp.single g (nFix g)
  let eL : ZMod n →₀ ℕ := ∑ g : ZMod n, Finsupp.single g (rExp g + nFix g).toNat
  let eR : ZMod n →₀ ℕ := ∑ g : ZMod n, Finsupp.single g (aExp g + nFix g).toNat
  have hmap_mon (f : ZMod n → ℕ) :
      algebraMap (PS n) (FormalSeriesField (ZMod n))
          (monomial (∑ g : ZMod n, Finsupp.single g (f g)) (1 : ℚ)) =
        ∏ g : ZMod n, znQ n g ^ f g := by
    rw [← prod_X_pow_eq_monomial_sum, map_prod]
    exact Finset.prod_congr rfl fun g _ ↦ by rw [map_pow, znQ_def, qVar_def]
  have hR_clear : algebraMap (PS n) (FormalSeriesField (ZMod n)) (monomial eL (1 : ℚ)) =
      algebraMap (PS n) (FormalSeriesField (ZMod n)) (monomial eN (1 : ℚ)) *
        ∏ g : ZMod n, znQ n g ^ rExp g := by
    rw [hmap_mon, hmap_mon, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun g _ ↦ ?_
    rw [← zpow_natCast (znQ n g), ← zpow_natCast (znQ n g), ← zpow_add₀ (znQ_ne_zero n g)]
    congr 1; dsimp only [nFix]; omega
  have hM_clear : algebraMap (PS n) (FormalSeriesField (ZMod n)) (monomial eR (1 : ℚ)) =
      algebraMap (PS n) (FormalSeriesField (ZMod n)) (monomial eN (1 : ℚ)) *
        (znLegFactorA n lam * znConjEquiv n (znLegFactorA n μ.transpose)) := by
    rw [hmap_mon, hmap_mon, znLegFactorA_eq_prod_zmod, znConjEquiv_znLegFactorA_eq_prod_zmod,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun g _ ↦ ?_
    rw [← zpow_natCast (znQ n g), ← zpow_natCast (znQ n g), ← zpow_add₀ (znQ_ne_zero n g),
      ← zpow_add₀ (znQ_ne_zero n g)]
    congr 1; dsimp only [aExp, nFix]; omega
  have hps_eq : monomial eL (1 : ℚ) * znClearedDen n lam μ ν *
        extraPartitionSeries (znColoring n) lam μ ν =
      monomial eR (1 : ℚ) *
        (extraPartitionSeries (znColoring n) ⊥ ⊥ ν * znSkewSumCleared n lam μ ν) := by
    ext d
    let K := d.degree
    let B := znLegBound lam μ ν + znLegBound ⊥ ⊥ ν + K + 1
    have hB_gt : znLegBound lam μ ν < B := by dsimp only [B]; omega
    have hmon_B : monomial eL (1 : ℚ) *
          (znProdY n B ^ lam.transpose.card * znProdX n B ^ μ.card) =
        monomial eR (1 : ℚ) * monomial (znBaseDeg n lam μ ν B) (1 : ℚ) := by
      apply algebraMap_injective_formalSeriesField (ZMod n)
      rw [map_mul (algebraMap (PS n) (FormalSeriesField (ZMod n))) (monomial eL (1 : ℚ)),
        map_mul (algebraMap (PS n) (FormalSeriesField (ZMod n))) (monomial eR (1 : ℚ)),
        hR_clear, hM_clear, mul_assoc, mul_assoc,
        renormCount_mul_prodY_prodX_eq_legFactor_mul_baseDeg n lam μ ν hB_gt]
    have hstep_B : monomial eL (1 : ℚ) * znClearedDen n lam μ ν *
          znStepChainDivBase n lam μ ν B =
        monomial eR (1 : ℚ) *
          ((znCommDen n ν.transpose.edgeSeq (-(B : ℤ) - 1) B)⁻¹ *
            znSkewSumTrunc n lam μ ν B) := by
      apply mul_left_cancel_monomial_one (e := znBaseDeg n lam μ ν B)
      calc monomial (znBaseDeg n lam μ ν B) (1 : ℚ) *
              (monomial eL (1 : ℚ) * znClearedDen n lam μ ν * znStepChainDivBase n lam μ ν B)
          = monomial eL (1 : ℚ) *
              (znClearedDen n lam μ ν *
                (monomial (znBaseDeg n lam μ ν B) (1 : ℚ) * znStepChainDivBase n lam μ ν B)) := by
              ring
        _ = monomial eL (1 : ℚ) *
              (znClearedDen n lam μ ν *
                znStepChain n ν.transpose.edgeSeq B μ (2 * B + 1) lam.transpose) := by
              rw [← znStepChain_eq_monomial_mul_divBase n lam μ ν hB_gt]
        _ = (monomial eL (1 : ℚ) * (znProdY n B ^ lam.transpose.card * znProdX n B ^ μ.card)) *
              ((znCommDen n ν.transpose.edgeSeq (-(B : ℤ) - 1) B)⁻¹ *
                znSkewSumTrunc n lam μ ν B) := by
              rw [znClearedDen_mul_znStepChain_eq n lam μ ν hB_gt]; ring
        _ = (monomial eR (1 : ℚ) * monomial (znBaseDeg n lam μ ν B) (1 : ℚ)) *
              ((znCommDen n ν.transpose.edgeSeq (-(B : ℤ) - 1) B)⁻¹ *
                znSkewSumTrunc n lam μ ν B) := by
              rw [hmon_B]
        _ = _ := by ring
    have hlhs : coeff d (monomial eL (1 : ℚ) * znClearedDen n lam μ ν *
          extraPartitionSeries (znColoring n) lam μ ν) =
        coeff d (monomial eL (1 : ℚ) * znClearedDen n lam μ ν *
          znStepChainDivBase n lam μ ν B) :=
      coeff_mul_eq_of_le (fun _ _ ↦ rfl) (fun e he ↦
        (coeff_extraPartitionSeries_eq_znStepChain n lam μ ν (B := B)
          (by dsimp only [B, K] at *; omega)).trans (coeff_znStepChainDivBase n lam μ ν B e).symm)
        le_rfl
    have hrhs : coeff d (monomial eR (1 : ℚ) *
          (extraPartitionSeries (znColoring n) ⊥ ⊥ ν * znSkewSumCleared n lam μ ν)) =
        coeff d (monomial eR (1 : ℚ) *
          ((znCommDen n ν.transpose.edgeSeq (-(B : ℤ) - 1) B)⁻¹ *
            znSkewSumTrunc n lam μ ν B)) :=
      coeff_mul_eq_of_le (fun _ _ ↦ rfl) (fun e he ↦
        coeff_mul_eq_of_le
          (fun f hf ↦ coeff_extraPartitionSeries_bot_bot_eq_inv_znCommDen n ν
            (by dsimp only [B, K] at *; omega))
          (fun f hf ↦ (coeff_znSkewSumTrunc_eq n lam μ ν (B := B) (K := K)
            (by dsimp only [B]; omega) hf).symm)
          he) le_rfl
    rw [hlhs, hrhs, hstep_B]
  have hden_ne : algebraMap (PS n) (FormalSeriesField (ZMod n))
      (monomial eN (1 : ℚ) * znClearedDen n lam μ ν) ≠ 0 := by
    rw [map_mul, hmap_mon, znClearedDen_def, map_mul, map_mul, map_pow, map_pow, map_pow,
      ← renameFormalSeriesFieldEquiv_algebraMap, ← znConjEquiv_def, ← qVar_def, ← znQ_def]
    exact mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (znQ_ne_zero n _))
      (mul_ne_zero
        (mul_ne_zero (pow_ne_zero _ (znQ_ne_zero n 0))
          (pow_ne_zero _ ((znConjEquiv n).map_ne_zero_iff.mpr (algebraMap_znClearW_ne_zero n ν))))
        (pow_ne_zero _ (algebraMap_znClearW_ne_zero n ν.transpose)))
  apply mul_left_cancel₀ hden_ne
  have hfield := congrArg (algebraMap (PS n) (FormalSeriesField (ZMod n))) hps_eq
  simp only [map_mul] at hfield
  rw [hR_clear, hM_clear, algebraMap_znSkewSumCleared, ← dtZnVertex_bot_bot_eq_algebraMap_extra,
    dtZnVertex_bot_bot] at hfield
  rw [dtZnVertex_def, orbifoldVertex_eq_prod, map_mul]
  simp_rw [← qVar_def, ← znQ_def]
  calc algebraMap (PS n) (FormalSeriesField (ZMod n)) (monomial eN (1 : ℚ)) *
          algebraMap (PS n) (FormalSeriesField (ZMod n)) (znClearedDen n lam μ ν) *
          ((∏ g : ZMod n, znQ n g ^ rExp g) *
            algebraMap (PS n) (FormalSeriesField (ZMod n))
              (extraPartitionSeries (znColoring n) lam μ ν))
      = algebraMap (PS n) (FormalSeriesField (ZMod n)) (monomial eN (1 : ℚ)) *
          (∏ g : ZMod n, znQ n g ^ rExp g) *
          algebraMap (PS n) (FormalSeriesField (ZMod n)) (znClearedDen n lam μ ν) *
          algebraMap (PS n) (FormalSeriesField (ZMod n))
            (extraPartitionSeries (znColoring n) lam μ ν) := by ring
    _ = algebraMap (PS n) (FormalSeriesField (ZMod n)) (monomial eN (1 : ℚ)) *
          (znLegFactorA n lam * znConjEquiv n (znLegFactorA n μ.transpose)) *
          (znZeroLegFormula n * znFactorO n ν * znFactorH n ν *
            (algebraMap (PS n) (FormalSeriesField (ZMod n)) (znClearedDen n lam μ ν) * _)) :=
          hfield
    _ = _ := by ring

/-- Specialization of the general three-leg orbifold vertex formula to $n = 4$ in terms of
`z4ZeroLegFormula`. -/
theorem dtZnVertex_four_general (lam μ ν : YoungDiagram) :
    dtZnVertex 4 lam μ ν =
      z4ZeroLegFormula (znQ 4 0) (znQ 4 1) (znQ 4 2) (znQ 4 3) *
        znLegFactorA 4 lam * znConjEquiv 4 (znLegFactorA 4 μ.transpose) *
        znFactorH 4 ν * znFactorO 4 ν *
        ∑ η ∈ μ.subdiagrams, znQ 4 0 ^ (-(η.card : ℤ)) *
          znConjEquiv 4 (znSkewSchurEval 4 lam.transpose η ν) *
          znSkewSchurEval 4 μ η ν.transpose := by
  rw [dtZnVertex_general 4 lam μ ν, znZeroLegFormula_four_eq_z4ZeroLegFormula]

end GeneralZnVertex

/-! ### 5. Counterexample to the literal line-560 display with swapped $(\nu', \nu)$ -/

section Line560Counterexample

/-- Counterexample refuting the literal display with swapped $(\nu', \nu)$ subscripts inside the
two skew Schur arguments, witnessed at $n = 2$, $\lambda = (1)$, $\mu = \emptyset$, and
$\nu = (2)$. -/
theorem theorem2_21_line560_counterexample :
    let lam := YoungDiagram.ofRowLens [1] (by decide)
    let ν := YoungDiagram.ofRowLens [2] (by decide)
    dtZnVertex 2 lam ⊥ ν ≠
      znZeroLegFormula 2 * znLegFactorA 2 lam *
        znConjEquiv 2 (znLegFactorA 2 (⊥ : YoungDiagram).transpose) *
        znFactorH 2 ν * znFactorO 2 ν *
        ∑ η ∈ (⊥ : YoungDiagram).subdiagrams, znQ 2 0 ^ (-(η.card : ℤ)) *
          znConjEquiv 2 (znSkewSchurEval 2 lam.transpose η ν.transpose) *
          znSkewSchurEval 2 ⊥ η ν := by
  dsimp only
  set lam := YoungDiagram.ofRowLens [1] (by decide)
  set ν := YoungDiagram.ofRowLens [2] (by decide)
  intro heq
  rw [dtZnVertex_general 2 lam ⊥ ν] at heq
  have hpre_ne : znZeroLegFormula 2 * znLegFactorA 2 lam *
      znConjEquiv 2 (znLegFactorA 2 (⊥ : YoungDiagram).transpose) *
      znFactorH 2 ν * znFactorO 2 ν ≠ 0 := by
    have h1 : znZeroLegFormula 2 * znFactorO 2 ν * znFactorH 2 ν ≠ 0 := by
      rw [← dtZnVertex_bot_bot 2 ν]; exact dtZnVertex_ne_zero 2 ⊥ ⊥ ν
    have hre : znZeroLegFormula 2 * znLegFactorA 2 lam *
        znConjEquiv 2 (znLegFactorA 2 (⊥ : YoungDiagram).transpose) *
        znFactorH 2 ν * znFactorO 2 ν =
      (znZeroLegFormula 2 * znFactorO 2 ν * znFactorH 2 ν) * znLegFactorA 2 lam *
        znConjEquiv 2 (znLegFactorA 2 (⊥ : YoungDiagram).transpose) := by ring
    rw [hre]
    exact mul_ne_zero (mul_ne_zero h1 (znLegFactorA_ne_zero 2 lam))
      ((znConjEquiv 2).map_ne_zero_iff.mpr (znLegFactorA_ne_zero 2 _))
  have hsum := mul_left_cancel₀ hpre_ne heq
  have hbot_card : (⊥ : YoungDiagram).card = 0 := rfl
  simp only [YoungDiagram.subdiagrams_bot, Finset.sum_singleton, hbot_card,
    Nat.cast_zero, neg_zero, zpow_zero, one_mul, znSkewSchurEval_self, mul_one] at hsum
  have hskew := (znConjEquiv 2).injective hsum
  have hlam_mem : ∀ c : ℕ × ℕ, c ∈ lam ↔ c = (0, 0) := fun ⟨i, j⟩ ↦ by
    dsimp only [lam]; rw [YoungDiagram.mem_ofRowLens]
    cases i with
    | zero => simp [Prod.ext_iff]
    | succ i => simp
  have hlam_tr : lam.transpose = lam := by
    ext ⟨i, j⟩; simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, hlam_mem,
      Prod.ext_iff]; tauto
  have hlam_card : lam.transpose.card = 1 := by
    rw [hlam_tr]; change lam.cells.card = 1
    rw [show lam.cells = {(0, 0)} by ext c; simp [YoungDiagram.mem_cells, hlam_mem]]
    exact Finset.card_singleton _
  have hν_row0 : ν.rowLen 0 = 2 :=
    YoungDiagram.rowLen_ofRowLens (w := [2]) (hw := by decide) ⟨0, by decide⟩
  have hν_col0 : ν.transpose.rowLen 0 = 1 := by
    rw [YoungDiagram.rowLen_transpose]
    refine le_antisymm (not_lt.mp fun hlt ↦ ?_) (by
      exact YoungDiagram.mem_iff_lt_colLen.mp
        (YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [hν_row0]; omega)))
    have h10 : (1, 0) ∈ ν := YoungDiagram.mem_iff_lt_colLen.mpr hlt
    dsimp only [ν] at h10; rw [YoungDiagram.mem_ofRowLens] at h10; simp at h10
  have hWν : znClearW 2 ν = MvPowerSeries.X (0 : ZMod 2) * MvPowerSeries.X (1 : ZMod 2) := by
    rw [znClearW_def, hν_row0, show Finset.range 2 = {0, 1} by decide,
      Finset.prod_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.prod_singleton]
    have h0 : -((0 : ℕ) : ZMod 2) = 0 := by decide
    have h1 : -((1 : ℕ) : ZMod 2) = 1 := by decide
    rw [h0, h1]
  have hWν' : znClearW 2 ν.transpose = MvPowerSeries.X (0 : ZMod 2) := by
    rw [znClearW_def, hν_col0, show Finset.range 1 = {0} by decide, Finset.prod_singleton]
    have h0 : -((0 : ℕ) : ZMod 2) = 0 := by decide
    rw [h0]
  rw [znSkewSchurEval_def, znSkewSchurEval_def, hlam_card, hbot_card, Nat.sub_zero,
    pow_one, pow_one, hWν, hWν', map_mul] at hskew
  have hq0_ne : algebraMap (PS 2) (FormalSeriesField (ZMod 2)) (MvPowerSeries.X (0 : ZMod 2)) ≠ 0 :=
    qVar_ne_zero (0 : ZMod 2)
  have hq1_ne : algebraMap (PS 2) (FormalSeriesField (ZMod 2)) (MvPowerSeries.X (1 : ZMod 2)) ≠ 0 :=
    qVar_ne_zero (1 : ZMod 2)
  have hps : znSkewSchurCleared 2 lam.transpose ⊥ ν =
      MvPowerSeries.X (1 : ZMod 2) * znSkewSchurCleared 2 lam.transpose ⊥ ν.transpose := by
    apply algebraMap_injective_formalSeriesField (ZMod 2)
    rw [map_mul]; field_simp [hq0_ne, hq1_ne] at hskew; linear_combination hskew
  have hc0 := congrArg (coeff (0 : ZMod 2 →₀ ℕ)) hps
  have hrhs0 : coeff (0 : ZMod 2 →₀ ℕ)
      (MvPowerSeries.X (1 : ZMod 2) * znSkewSchurCleared 2 lam.transpose ⊥ ν.transpose) = 0 := by
    rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]
  rw [hrhs0, coeff_znSkewSchurCleared_eq 2 lam.transpose ⊥ ν (M := 1) (by simp)] at hc0
  have hcv0 : znClearedVar 2 ν 0 = 1 := by
    apply algebraMap_injective_formalSeriesField (ZMod 2)
    rw [algebraMap_znClearedVar, hν_row0, map_one, hWν, map_mul,
      show ((0 : ℕ) : ℤ) - (2 : ℕ) = -2 by norm_num, znBoldQ_of_neg 2 (by omega),
      show (-(-2 : ℤ)).toNat = 2 by omega, show Finset.range 2 = {0, 1} by decide,
      Finset.prod_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.prod_singleton]
    have h0 : -((0 : ℕ) : ZMod 2) = 0 := by decide
    have h1 : -((1 : ℕ) : ZMod 2) = 1 := by decide
    rw [h0, h1, znQ_def, znQ_def, qVar_def, qVar_def]
    exact mul_inv_cancel₀ (mul_ne_zero hq0_ne hq1_ne)
  have hfn1 : (fun r : Fin 1 ↦ znClearedVar 2 ν r.1) = fun _ ↦ (1 : PS 2) :=
    funext fun r ↦ by rw [Fin.eq_zero r]; exact hcv0
  rw [hfn1, TauCeti.skewSchurPoly_eq_sum, map_sum, map_sum] at hc0
  have hterm (T : TauCeti.BoundedSkewSSYT 1 ⊥ lam.transpose) :
      coeff (0 : ZMod 2 →₀ ℕ)
        (MvPolynomial.aeval (fun _ : Fin 1 ↦ (1 : PS 2))
          (MvPolynomial.monomial T.weight (1 : ℚ))) = 1 := by
    rw [MvPolynomial.aeval_monomial, map_one, one_mul,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    simp only [one_pow, Finset.prod_const_one, coeff_one, ite_true]
  simp_rw [hterm, Finset.sum_const, nsmul_eq_mul, mul_one] at hc0
  have hT0 : Nonempty (TauCeti.BoundedSkewSSYT 1 ⊥ lam.transpose) :=
    ⟨⟨{ entry := fun _ _ ↦ 0
        le := bot_le
        row_weak' := fun _ _ _ ↦ le_rfl
        col_strict' := fun {i₁ i₂ j} hi _ h₂ ↦ by
          rw [hlam_tr, hlam_mem] at h₂; have : i₂ = 0 := congrArg Prod.fst h₂; omega
        zeros_inner' := fun _ ↦ rfl
        zeros' := fun _ ↦ rfl },
      fun _ _ _ ↦ Nat.zero_lt_one⟩⟩
  have hpos : (0 : ℚ) < (Fintype.card (TauCeti.BoundedSkewSSYT 1 ⊥ lam.transpose) : ℚ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  exact hpos.ne' hc0

end Line560Counterexample

end Papers.arxiv_2512_24196
