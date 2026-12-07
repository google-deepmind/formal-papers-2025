module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis F. Abanto-Leon, Setareh Maghsudi,
   "Resilient Full-Duplex ISAC in the Face of Imperfect SI Cancellation: Globally Optimal
   Timeslot Allocation and Beam Selection", arXiv:2510.15810 (v2),
   https://arxiv.org/abs/2510.15810v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15810.ReformulationDefs

/-!
# Worst-Case Combinatorial Complexity Counts for Resilient Full-Duplex ISAC

Formalizes the combinatorial search-space cardinality counts from the Remark in Section III
(`sec:proposed-approach`) of `arXiv:2510.15810v2` (Abanto-Leon and Maghsudi, 2025).

## Main declarations

- `Papers.arxiv_2510_15810.arbitrarySensingSlots_worstCase_card`: Exact cardinality
  $\binom{S}{M_{\mathrm{sen}}} L_{\mathrm{rx}}^{M_{\mathrm{sen}}}
  L_{\mathrm{tx}}^{S - M_{\mathrm{sen}}}$ of `SlotBeamSchedule S Msen Ltx Lrx`.
- `Papers.arxiv_2510_15810.fixedSensingSlots_worstCase_card`: Reduced search-space
  cardinality $L_{\mathrm{rx}}^{M_{\mathrm{sen}}} L_{\mathrm{tx}}^{S - M_{\mathrm{sen}}}$
  when the first $M_{\mathrm{sen}}$ timeslots are fixed for sensing.

## Source correspondence

- `sections/proposed-approach.tex` (Remark at end of `sec:proposed-approach`):
  `arbitrarySensingSlots_worstCase_card`, `fixedSensingSlots_worstCase_card`.

## Formalization Notes

- The worst-case count claimed for $\mathcal{P}'(\boldsymbol{\Omega}')$ in the Remark is
  examined in `README.md#formalization-notes` and witnessed in
  `Papers/arxiv_2510_15810/Errata.lean`.
-/

public section

namespace Papers.arxiv_2510_15810

open scoped BigOperators

/-- Worst-case search space cardinality in the Remark when sensing slots are arbitrary subsets
of size $M_{\mathrm{sen}}$ and remaining slots use communication transmit beams:
$\binom{S}{M_{\mathrm{sen}}} L_{\mathrm{rx}}^{M_{\mathrm{sen}}}
L_{\mathrm{tx}}^{S - M_{\mathrm{sen}}}$. -/
theorem arbitrarySensingSlots_worstCase_card (S Msen Ltx Lrx : ℕ) :
    Nat.card (SlotBeamSchedule S Msen Ltx Lrx) =
      Nat.choose S Msen * Lrx ^ Msen * Ltx ^ (S - Msen) := by
  classical
  let e : SlotBeamSchedule S Msen Ltx Lrx ≃
      Σ T : {T : Finset (Fin S) // T.card = Msen},
        (T.1 → Fin Lrx) × ((Finset.univ \ T.1 : Finset (Fin S)) → Fin Ltx) :=
    { toFun := fun x ↦ ⟨x.senSlots, x.rxChoice, x.txChoice⟩
      invFun := fun y ↦ ⟨y.1, y.2.1, y.2.2⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_sigma]
  have hfiber : ∀ T : {T : Finset (Fin S) // T.card = Msen},
      Nat.card ((T.1 → Fin Lrx) × ((Finset.univ \ T.1 : Finset (Fin S)) → Fin Ltx)) =
        Lrx ^ Msen * Ltx ^ (S - Msen) := by
    intro ⟨T, hT⟩
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fun]
    have hcardT : Nat.card T = Msen := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, hT]
    have hcardC : Nat.card (Finset.univ \ T : Finset (Fin S)) = S - Msen := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_sdiff,
        Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hT]
    rw [hcardT, hcardC, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_fin, Fintype.card_fin]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ]
  have hpowset : Fintype.card {T : Finset (Fin S) // T.card = Msen} = Nat.choose S Msen := by
    rw [← Nat.card_eq_fintype_card]
    let e2 : {T : Finset (Fin S) // T.card = Msen} ≃
        {T : Finset (Fin S) // T ∈ (Finset.univ : Finset (Fin S)).powersetCard Msen} :=
      { toFun := fun T ↦ ⟨T.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, T.2⟩⟩
        invFun := fun T ↦ ⟨T.1, (Finset.mem_powersetCard.mp T.2).2⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    rw [Nat.card_congr e2, Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [smul_eq_mul, hpowset]
  ring

/-- Reduced worst-case search space cardinality in the Remark when the first $M_{\mathrm{sen}}$
timeslots are fixed for sensing and the remaining $S - M_{\mathrm{sen}}$ for communication:
$L_{\mathrm{rx}}^{M_{\mathrm{sen}}} L_{\mathrm{tx}}^{S - M_{\mathrm{sen}}}$. -/
theorem fixedSensingSlots_worstCase_card (S Msen Ltx Lrx : ℕ) :
    Nat.card ((Fin Msen → Fin Lrx) × (Fin (S - Msen) → Fin Ltx)) =
      Lrx ^ Msen * Ltx ^ (S - Msen) := by
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fun]
  simp

end Papers.arxiv_2510_15810
