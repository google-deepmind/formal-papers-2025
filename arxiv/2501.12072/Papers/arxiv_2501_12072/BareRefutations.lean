module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Gupta, Mainak Bhattacharyya, Ritik
   Jain, Ankur Raina, "Bare-ancilla fault-tolerant syndrome extraction: General extensions of
   distance-three codes and structural criteria for graph codes", arXiv:2501.12072 (v4),
   https://arxiv.org/abs/2501.12072v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12072.Defs
public import Papers.arxiv_2501_12072.BareAncillaTheory
import Papers.arxiv_2501_12072.BitmaskBridge

/-!
# Non-Sufficiency of Syndrome-Space Capacity Bounds (`[[5,1,3]]` Extensions)

Formal witnesses of `revised4_arxiv.tex:673-674` (`arXiv:2501.12072v4`), showing that satisfying
the syndrome-space and coset capacity bounds is not sufficient for fault tolerance without
`Valid_S = 1`, under standard Lean axioms:
1. Ancilla-only model `M_a` (`[[5,1,3]] ⊗ ⟨Z_5⟩`): satisfies the `[[6,1,3]]` non-CSS code
   hypotheses, no inter-generator 1q collisions, `4 ≤ 15 = S_u`, and the coset capacity bound
   `N_a ≤ min N_free 4`, yet fails `IsOneQubitAncillaFT` for `seqs513Z5` and for **every**
   equivalent stabilizer basis and ordered Pauli sequence.
2. Correlated model `M_c` (`[[5,1,3]] ⊗ ⟨Z_5, Z_6⟩`): satisfies the `[[7,1,3]]` non-CSS code
   hypotheses, `24 ≤ 46 = S_u`, and the coset capacity bound `N_c ≤ min N_free 24`, yet fails
   `IsTwoQubitGateFT` for `seqs513Z5Z6` and for **every** equivalent stabilizer basis and ordered
   Pauli sequence.
-/

public section

namespace Papers.arxiv_2501_12072

open QuantumCode PaperLib.QuantumCode _root_.Matrix

/-! ### 1. Shared Universal All-Basis Obstruction on `[[5,1,3]]` Extensions -/

section SharedObstruction

private lemma zmod2_add_self_cancel_right {α : Type*} (x y : α → ZMod 2) : (x + y) + y = x := by
  ext i; simp only [Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]

private lemma zmod2_eq_of_add_eq_zero {α : Type*} {x y : α → ZMod 2} (h : x + y = 0) : x = y := by
  simpa [zmod2_add_self_cancel_right] using congrArg (· + y) h

private lemma row_mem_checkRowSpace {r ι : Type*} [Finite r]
    (HX HZ : Matrix r ι (ZMod 2)) (i : r) :
    (HX.row i, HZ.row i) ∈ checkRowSpace HX HZ := by
  classical
  have : Fintype r := Fintype.ofFinite r
  rw [mem_checkRowSpace_iff]
  refine ⟨Pi.single i 1, Prod.ext ?_ ?_⟩ <;>
    (ext q; simp only [Matrix.row_apply, Matrix.vecMul, dotProduct]
     rw [Finset.sum_eq_single i (fun _ _ hji ↦ by simp [Pi.single_eq_of_ne hji])
       (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp)

private def fin5Weight {n : ℕ} (h5 : 5 ≤ n) (e : (Fin n → ZMod 2) × (Fin n → ZMod 2)) : ℕ :=
  (Finset.univ.filter fun q : Fin 5 ↦
    e.1 (Fin.castLE h5 q) ≠ 0 ∨ e.2 (Fin.castLE h5 q) ≠ 0).card

private lemma fin5Weight_add_le {n : ℕ} (h5 : 5 ≤ n)
    (e₁ e₂ : (Fin n → ZMod 2) × (Fin n → ZMod 2)) :
    fin5Weight h5 (e₁ + e₂) ≤ fin5Weight h5 e₁ + fin5Weight h5 e₂ := by
  refine le_trans (Finset.card_le_card fun q hq ↦ ?_) (Finset.card_union_le _ _)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Prod.fst_add,
    Prod.snd_add, Pi.add_apply] at hq ⊢
  by_contra h; push Not at h
  rcases h with ⟨⟨h1x, h1z⟩, ⟨h2x, h2z⟩⟩; simp [h1x, h1z, h2x, h2z] at hq

private lemma fin5Weight_pauliLabelPair_le {n : ℕ} (h5 : 5 ≤ n) (q : Fin n) (p : PauliLabel) :
    fin5Weight h5 (pauliLabelPair q p) ≤ 1 := by
  by_cases hq : q.1 < 5
  · refine le_trans (Finset.card_le_card (t := {⟨q.1, hq⟩}) fun j hj ↦ ?_) (by simp)
    rw [Finset.mem_filter] at hj; rw [Finset.mem_singleton]; by_contra hne
    have hne' : Fin.castLE h5 j ≠ q := fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h))
    simp [Pi.single_eq_of_ne hne'] at hj
  · suffices fin5Weight h5 (pauliLabelPair q p) = 0 by omega
    rw [fin5Weight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j _
    have hne' : Fin.castLE h5 j ≠ q := fun h ↦ hq (by rw [← congrArg Fin.val h]; exact j.2)
    simp [Pi.single_eq_of_ne hne']

private lemma exists_ancillaHook_fin5Weight_two {n : ℕ} (h5 : 5 ≤ n) (s : PauliSeq (Fin n))
    (h4 : fin5Weight h5 (seqPair s) = 4) :
    ∃ k, 1 ≤ k ∧ k < s.length ∧ fin5Weight h5 (ancillaHookError s k) = 2 := by
  have hstep : ∀ d ≤ s.length, 2 ≤ fin5Weight h5 (ancillaHookError s (s.length - d)) →
      ∃ k, s.length - d ≤ k ∧ k < s.length ∧ fin5Weight h5 (ancillaHookError s k) = 2 := by
    intro d; induction d with
    | zero =>
      intro _ hge; rw [Nat.sub_zero, ancillaHookError_def, List.drop_length] at hge
      simp [fin5Weight] at hge
    | succ d ih =>
      intro hd hge; set k := s.length - (d + 1); have hklt : k < s.length := by omega
      by_cases hge2 : 2 ≤ fin5Weight h5 (ancillaHookError s (k + 1))
      · obtain ⟨j, hj1, hj2, hjeq⟩ := ih (by omega) ((show k + 1 = s.length - d by omega) ▸ hge2)
        exact ⟨j, by omega, hj2, hjeq⟩
      · have h1 := fin5Weight_add_le h5 (pauliLabelPair (s[k]'hklt).1 (s[k]'hklt).2)
          (ancillaHookError s (k + 1))
        have h2 := fin5Weight_pauliLabelPair_le h5 (s[k]'hklt).1 (s[k]'hklt).2
        rw [show pauliLabelPair (s[k]'hklt).1 (s[k]'hklt).2 + ancillaHookError s (k + 1) =
          ancillaHookError s k by
          rw [ancillaHookError_def, ancillaHookError_def, List.drop_eq_getElem_cons hklt,
            seqPair_cons]] at h1
        exact ⟨k, le_rfl, hklt, by omega⟩
  obtain ⟨k, _, hklt, hkeq⟩ :=
    hstep s.length le_rfl (by rw [Nat.sub_self, ancillaHookError_zero, h4]; omega)
  have hk0 : k ≠ 0 := by rintro rfl; rw [ancillaHookError_zero] at hkeq; omega
  exact ⟨k, by omega, hklt, hkeq⟩

private lemma seqX_drop_eq_zero_of_valid {n : ℕ} {s : PauliSeq (Fin n)}
    (hval : IsValidPauliSeq s) {q : Fin n} (hq : seqX s q = 0) (k : ℕ) :
    seqX (s.drop k) q = 0 := by
  by_cases hmem : q ∈ (s.drop k).map Prod.fst
  · have hnd : ((s.take k).map Prod.fst ++ (s.drop k).map Prod.fst).Nodup := by
      simpa [← List.map_append, List.take_append_drop] using (isValidPauliSeq_def s).mp hval
    have hnot : q ∉ (s.take k).map Prod.fst :=
      fun ht ↦ (List.nodup_append.mp hnd).2.2 q ht q hmem rfl
    have hsum := congrFun (congrArg Prod.fst (seqPair_take_add_drop s k)) q
    simp only [seqPair_fst, Prod.fst_add, Pi.add_apply, seqX_eq_zero_of_notMem hnot,
      zero_add] at hsum
    exact hsum.trans hq
  · exact seqX_eq_zero_of_notMem hmem

private def hx513Core : Matrix (Fin 4) (Fin 5) (ZMod 2) :=
  ![![1, 0, 0, 1, 0], ![0, 1, 0, 0, 1], ![1, 0, 1, 0, 0], ![0, 1, 0, 1, 0]]

private def hz513Core : Matrix (Fin 4) (Fin 5) (ZMod 2) :=
  ![![0, 1, 1, 0, 0], ![0, 0, 1, 1, 0], ![0, 0, 0, 1, 1], ![1, 0, 0, 0, 1]]

private lemma exists_single_syn_code513Core (σ : Fin 4 → ZMod 2) (hσ : σ ≠ 0) :
    ∃ (q : Fin 5) (p : PauliLabel), ∀ i : Fin 4,
      (match p with
        | .X => hz513Core i q
        | .Z => hx513Core i q
        | .Y => hx513Core i q + hz513Core i q) = σ i := by
  revert σ hσ; decide

private lemma code513Core_rowspace_weights (c : Fin 4 → ZMod 2) :
    pauliSymplecticWeight (c ᵥ* hx513Core) (c ᵥ* hz513Core) = 0 ∨
      pauliSymplecticWeight (c ᵥ* hx513Core) (c ᵥ* hz513Core) = 4 := by
  have h : ∀ c : Fin 4 → ZMod 2,
      (Finset.univ.filter fun q : Fin 5 ↦ (c ᵥ* hx513Core) q ≠ 0 ∨ (c ᵥ* hz513Core) q ≠ 0).card
        = 0 ∨
      (Finset.univ.filter fun q : Fin 5 ↦ (c ᵥ* hx513Core) q ≠ 0 ∨ (c ᵥ* hz513Core) q ≠ 0).card
        = 4 := by decide
  simpa [pauliSymplecticWeight_def] using h c

private lemma not_isOneQubitAncillaFT_of_code513_ext {n r : ℕ} (h5 : 5 ≤ n) (h4 : 4 ≤ r)
    {HX HZ HX' HZ' : Matrix (Fin r) (Fin n) (ZMod 2)} {seqs' : Fin r → PauliSeq (Fin n)}
    (hsymp : IsSymplecticCheckPair HX HZ)
    (hd3 : ∀ a b : Fin n → ZMod 2, checkPairSyndrome HX HZ a b = 0 →
      (a, b) ∉ checkRowSpace HX HZ → 3 ≤ pauliSymplecticWeight a b)
    (hproj_row : ∀ e : (Fin n → ZMod 2) × (Fin n → ZMod 2),
      (∀ q : Fin n, 5 ≤ q.1 → e.1 q = 0) →
      e + (e.1, fun q ↦ if q.1 < 5 then e.2 q else 0) ∈ checkRowSpace HX HZ)
    (hx_eq : ∀ (i : Fin r) (q : Fin n),
      HX i q = if h : i.1 < 4 ∧ q.1 < 5 then hx513Core ⟨i.1, h.1⟩ ⟨q.1, h.2⟩ else 0)
    (hz_core : ∀ (i : Fin 4) (q : Fin 5), HZ (Fin.castLE h4 i) (Fin.castLE h5 q) = hz513Core i q)
    (hz_tail : ∀ (i : Fin r), 4 ≤ i.1 → ∀ (q : Fin 5), HZ i (Fin.castLE h5 q) = 0)
    (hrow : checkRowSpace HX' HZ' = checkRowSpace HX HZ)
    (hord : IsOrderedBasis HX' HZ' seqs') :
    ¬ IsOneQubitAncillaFT HX' HZ' seqs' := by
  have hwt_inv : ∀ v ∈ checkRowSpace HX HZ,
      (fin5Weight h5 v = 0 ∨ fin5Weight h5 v = 4) ∧ ∀ q : Fin n, 5 ≤ q.1 → v.1 q = 0 := by
    intro v hv; rw [mem_checkRowSpace_iff] at hv; obtain ⟨c, rfl⟩ := hv
    let c4 : Fin 4 → ZMod 2 := fun i ↦ c (Fin.castLE h4 i)
    have hsum_core : ∀ (M : Matrix (Fin r) (Fin n) (ZMod 2)) (C : Matrix (Fin 4) (Fin 5) (ZMod 2)),
        (∀ (i : Fin 4) (q : Fin 5), M (Fin.castLE h4 i) (Fin.castLE h5 q) = C i q) →
        (∀ (i : Fin r), 4 ≤ i.1 → ∀ (q : Fin 5), M i (Fin.castLE h5 q) = 0) →
        ∀ q : Fin 5, (c ᵥ* M) (Fin.castLE h5 q) = (c4 ᵥ* C) q := fun M C hc ht q ↦ by
      simp only [Matrix.vecMul, dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE h4)))]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective h4 h)]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hc]
      · intro i _ hi
        have hge : 4 ≤ i.1 := by
          by_contra hlt; exact hi (Finset.mem_image.mpr ⟨⟨i.1, by omega⟩, Finset.mem_univ _, rfl⟩)
        rw [ht i hge q, mul_zero]
    have hx5 := hsum_core HX hx513Core
      (fun i q ↦ by rw [hx_eq, dite_eq_left ⟨i.2, q.2⟩]; rfl)
      (fun i hi q ↦ by rw [hx_eq, dite_eq_right (by omega)])
    have hz5 := hsum_core HZ hz513Core hz_core hz_tail
    refine ⟨?_, fun q hq ↦ by
      simp only [Matrix.vecMul, dotProduct]
      exact Finset.sum_eq_zero fun i _ ↦ by
        rw [hx_eq i q, dite_eq_right (by omega), mul_zero]⟩
    have hw : fin5Weight h5 (c ᵥ* HX, c ᵥ* HZ) =
        pauliSymplecticWeight (c4 ᵥ* hx513Core) (c4 ᵥ* hz513Core) := by
      rw [fin5Weight, pauliSymplecticWeight_def]; congr 1; ext q; simp [hx5, hz5]
    rw [hw]; exact code513Core_rowspace_weights c4
  intro hft; rw [isOrderedBasis_def] at hord
  rw [isOneQubitAncillaFT_def, hasLookupTableDecoder_iff] at hft
  have hrow_mem : ∀ i : Fin r, (HX'.row i, HZ'.row i) ∈ checkRowSpace HX HZ :=
    fun i ↦ hrow ▸ row_mem_checkRowSpace HX' HZ' i
  have hex_wt4 : ∃ i : Fin r, fin5Weight h5 (HX'.row i, HZ'.row i) = 4 := by
    by_contra hall; push Not at hall
    have hzero : ∀ i : Fin r, ∀ q : Fin 5,
        HX'.row i (Fin.castLE h5 q) = 0 ∧ HZ'.row i (Fin.castLE h5 q) = 0 := fun i q ↦ by
      have h0 := (hwt_inv _ (hrow_mem i)).1.resolve_right (hall i)
      rw [fin5Weight, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      have hq := h0 (Finset.mem_univ q); push Not at hq; exact hq
    have hg0_mem : (HX.row ⟨0, by omega⟩, HZ.row ⟨0, by omega⟩) ∈ checkRowSpace HX' HZ' :=
      hrow ▸ row_mem_checkRowSpace HX HZ ⟨0, by omega⟩
    rw [mem_checkRowSpace_iff] at hg0_mem; obtain ⟨c, hc⟩ := hg0_mem
    have h00 := congrFun (congrArg Prod.fst hc) ⟨0, by omega⟩
    have hrhs : (c ᵥ* HX') ⟨0, by omega⟩ = 0 := by
      simp only [Matrix.vecMul, dotProduct]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi := (hzero i ⟨0, by omega⟩).1; simp only [Matrix.row_apply] at hi
      rw [show (⟨0, by omega⟩ : Fin n) = Fin.castLE h5 ⟨0, by omega⟩ from rfl, hi, mul_zero]
    dsimp only at h00
    rw [hrhs, Matrix.row_apply, hx_eq, dite_eq_left ⟨by simp, by simp⟩] at h00
    change hx513Core 0 0 = 0 at h00
    exact absurd h00 (by decide)
  obtain ⟨i, hi4⟩ := hex_wt4; have hord_i := hord i
  obtain ⟨k, _, hklt, hk2⟩ :=
    exists_ancillaHook_fin5Weight_two h5 (seqs' i) (by rw [hord_i.2]; exact hi4)
  set e := ancillaHookError (seqs' i) k
  have he_mem : e ∈ ({ e | pauliSymplecticWeight e.1 e.2 ≤ 1 } ∪ oneQubitAncillaErrorSet seqs' :
      Set _) := by right; rw [oneQubitAncillaErrorSet_def]; exact ⟨i, k, hklt, rfl⟩
  have he_x_hi : ∀ q : Fin n, 5 ≤ q.1 → e.1 q = 0 := fun q hq ↦ by
    have hx_orig : seqX (seqs' i) q = 0 := by
      have h := (hwt_inv _ (hrow_mem i)).2 q hq; rwa [← hord_i.2, seqPair_fst] at h
    rw [show e.1 q = seqX ((seqs' i).drop k) q by simp [e, ancillaHookError_def]]
    exact seqX_drop_eq_zero_of_valid hord_i.1 hx_orig k
  let e5 : (Fin n → ZMod 2) × (Fin n → ZMod 2) := (e.1, fun q ↦ if q.1 < 5 then e.2 q else 0)
  have he5_fin5 : fin5Weight h5 e5 = 2 := by
    simpa [fin5Weight, e5] using hk2
  have he5_wt : pauliSymplecticWeight e5.1 e5.2 ≤ 2 := by
    rw [pauliSymplecticWeight_def]
    have hsub : (Finset.univ.filter fun q : Fin n ↦ e5.1 q ≠ 0 ∨ e5.2 q ≠ 0) ⊆
        (Finset.univ.filter fun q : Fin 5 ↦
          e5.1 (Fin.castLE h5 q) ≠ 0 ∨ e5.2 (Fin.castLE h5 q) ≠ 0).map
          ⟨Fin.castLE h5, Fin.castLE_injective h5⟩ := by
      intro q hq; rw [Finset.mem_filter] at hq
      have hq5 : q.1 < 5 := by
        by_contra hge; simp [e5, he_x_hi q (by omega), show ¬ q.1 < 5 by omega] at hq
      exact Finset.mem_map.mpr ⟨⟨q.1, hq5⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using hq.2⟩, Fin.ext rfl⟩
    exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_map]; exact he5_fin5.le)
  have hsyn5_nz : checkPairSyndrome HX HZ e5.1 e5.2 ≠ 0 := fun h0 ↦ by
    have hin : e5 ∈ checkRowSpace HX HZ := by
      by_contra hnot; have h3 := hd3 e5.1 e5.2 h0 hnot; omega
    have hwf := (hwt_inv e5 hin).1; omega
  have hsyn_hi : ∀ j : Fin r, 4 ≤ j.1 → checkPairSyndrome HX HZ e5.1 e5.2 j = 0 := fun j hj ↦ by
    rw [checkPairSyndrome_apply, Pi.add_apply]
    have h1 : (HZ *ᵥ e5.1) j = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun q _ ↦ by
        by_cases hq : q.1 < 5
        · rw [show q = Fin.castLE h5 ⟨q.1, hq⟩ from Fin.ext rfl, hz_tail j hj ⟨q.1, hq⟩, zero_mul]
        · rw [he_x_hi q (by omega), mul_zero]
    have h2 : (HX *ᵥ e5.2) j = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun q _ ↦ by
        rw [hx_eq j q, dite_eq_right (by omega), zero_mul]
    rw [h1, h2, add_zero]
  let σ4 : Fin 4 → ZMod 2 := fun j ↦ checkPairSyndrome HX HZ e5.1 e5.2 (Fin.castLE h4 j)
  have hσ4_nz : σ4 ≠ 0 := fun h0 ↦ hsyn5_nz <| funext fun j ↦ by
    by_cases hj : j.1 < 4
    · simpa [σ4] using congrFun h0 ⟨j.1, hj⟩
    · exact hsyn_hi j (by omega)
  obtain ⟨q5, p, hqp⟩ := exists_single_syn_code513Core σ4 hσ4_nz
  let qn : Fin n := Fin.castLE h5 q5
  have hsyn_eq5 : checkPairSyndrome HX HZ e5.1 e5.2 =
      checkPairSyndrome HX HZ (pauliLabelPair qn p).1 (pauliLabelPair qn p).2 := by
    ext j; rw [← pauliLabelSyndrome_def]
    by_cases hj : j.1 < 4
    · rw [show j = Fin.castLE h4 ⟨j.1, hj⟩ from Fin.ext rfl]
      change σ4 ⟨j.1, hj⟩ = _
      rw [← hqp ⟨j.1, hj⟩]
      cases p with
      | X => rw [pauliLabelSyndrome_apply_X, hz_core]
      | Z => rw [pauliLabelSyndrome_apply_Z, hx_eq, dite_eq_left ⟨by simpa using hj, q5.2⟩]; rfl
      | Y =>
        rw [pauliLabelSyndrome_apply_Y, hx_eq, dite_eq_left ⟨by simpa using hj, q5.2⟩, hz_core]
        rfl
    · rw [hsyn_hi j (by omega)]
      cases p with
      | X => rw [pauliLabelSyndrome_apply_X, hz_tail j (by omega) q5]
      | Z => rw [pauliLabelSyndrome_apply_Z, hx_eq, dite_eq_right (fun h ↦ hj h.1)]
      | Y => rw [pauliLabelSyndrome_apply_Y, hx_eq, dite_eq_right (fun h ↦ hj h.1),
          hz_tail j (by omega) q5, add_zero]
  have hsyn_e_e5 : checkPairSyndrome HX HZ e.1 e.2 = checkPairSyndrome HX HZ e5.1 e5.2 :=
    zmod2_eq_of_add_eq_zero (by
      simpa [checkPairSyndrome_add] using
        checkPairSyndrome_eq_zero_of_mem_checkRowSpace hsymp (hproj_row e he_x_hi))
  have hsyn_eq' : checkPairSyndrome HX' HZ' e.1 e.2 =
      checkPairSyndrome HX' HZ' (pauliLabelPair qn p).1 (pauliLabelPair qn p).2 :=
    (checkPairSyndrome_eq_iff_of_checkRowSpace_eq hrow e (pauliLabelPair qn p)).mpr
      (hsyn_e_e5.trans hsyn_eq5)
  have hsum_row : e + pauliLabelPair qn p ∈ checkRowSpace HX HZ :=
    hrow ▸ hft.2 e he_mem (pauliLabelPair qn p)
      (Or.inl (le_of_eq (pauliSymplecticWeight_pauliLabelPair qn p))) hsyn_eq'
  have hsum_wt := (hwt_inv (e + pauliLabelPair qn p) hsum_row).1
  have hle3 : fin5Weight h5 (e + pauliLabelPair qn p) ≤ 3 :=
    le_trans (fin5Weight_add_le h5 e _) (by have := fin5Weight_pauliLabelPair_le h5 qn p; omega)
  have hge1 : 1 ≤ fin5Weight h5 (e + pauliLabelPair qn p) := by
    have h1 := fin5Weight_add_le h5 (e + pauliLabelPair qn p) (pauliLabelPair qn p)
    have hcancel : (e + pauliLabelPair qn p) + pauliLabelPair qn p = e :=
      Prod.ext (zmod2_add_self_cancel_right _ _) (zmod2_add_self_cancel_right _ _)
    rw [hcancel, hk2] at h1; have := fin5Weight_pauliLabelPair_le h5 qn p; omega
  omega

end SharedObstruction

/-! ### 2. Ancilla-Only Model `M_a` (`[[5,1,3]] ⊗ ⟨Z_5⟩`, `revised4_arxiv.tex:673-674`) -/

section AncillaOnlyModel

/-- `X` parity-check matrix of `[[5,1,3]] ⊗ ⟨Z_5⟩` (`Fin 5 → Fin 6`). -/
@[nolint defsWithUnderscore]
def hx513Z5 : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  ![![1, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 1, 0], ![1, 0, 1, 0, 0, 0],
    ![0, 1, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0]]

theorem hx513Z5_def : hx513Z5 =
    ![![1, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 1, 0], ![1, 0, 1, 0, 0, 0],
      ![0, 1, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0]] := by rfl

/-- `Z` parity-check matrix of `[[5,1,3]] ⊗ ⟨Z_5⟩` (`Fin 5 → Fin 6`). -/
@[nolint defsWithUnderscore]
def hz513Z5 : Matrix (Fin 5) (Fin 6) (ZMod 2) :=
  ![![0, 1, 1, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 1, 0],
    ![1, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]]

theorem hz513Z5_def : hz513Z5 =
    ![![0, 1, 1, 0, 0, 0], ![0, 0, 1, 1, 0, 0], ![0, 0, 0, 1, 1, 0],
      ![1, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]] := by rfl

/-- Canonical ordered Pauli basis for `[[5,1,3]] ⊗ ⟨Z_5⟩`. -/
@[nolint defsWithUnderscore]
def seqs513Z5 : Fin 5 → PauliSeq (Fin 6)
  | 0 => [(0, .X), (1, .Z), (2, .Z), (3, .X)] | 1 => [(1, .X), (2, .Z), (3, .Z), (4, .X)]
  | 2 => [(0, .X), (2, .X), (3, .Z), (4, .Z)] | 3 => [(0, .Z), (1, .X), (3, .X), (4, .Z)]
  | 4 => [(5, .Z)]

theorem seqs513Z5_def (i : Fin 5) :
    seqs513Z5 i = match i with
      | 0 => [(0, .X), (1, .Z), (2, .Z), (3, .X)] | 1 => [(1, .X), (2, .Z), (3, .Z), (4, .X)]
      | 2 => [(0, .X), (2, .X), (3, .Z), (4, .Z)] | 3 => [(0, .Z), (1, .X), (3, .X), (4, .Z)]
      | 4 => [(5, .Z)] := by fin_cases i <;> rfl

private def hx513Z5Nat : ℕ → ℕ
  | 0 => 0b001001 | 1 => 0b010010 | 2 => 0b000101 | 3 => 0b001010 | _ => 0

private def hz513Z5Nat : ℕ → ℕ
  | 0 => 0b000110 | 1 => 0b001100 | 2 => 0b011000 | 3 => 0b010001 | 4 => 0b100000 | _ => 0

private lemma hx513Z5_bm :
    (fun m ↦ if h : m < 5 then bmOfVec (hx513Z5.row ⟨m, h⟩) else 0) = hx513Z5Nat := by
  funext m; match m with | 0 | 1 | 2 | 3 | 4 => decide | _ + 5 => simp [hx513Z5Nat]

private lemma hz513Z5_bm :
    (fun m ↦ if h : m < 5 then bmOfVec (hz513Z5.row ⟨m, h⟩) else 0) = hz513Z5Nat := by
  funext m; match m with | 0 | 1 | 2 | 3 | 4 => decide | _ + 5 => simp [hz513Z5Nat]

theorem isSymplecticCheckPair_code513Z5 : IsSymplecticCheckPair hx513Z5 hz513Z5 := by
  rw [isSymplecticCheckPair_iff]; decide

theorem not_isCSSPair_code513Z5 : ¬ IsCSSPair hx513Z5 hz513Z5 := by rw [isCSSPair_iff]; decide

theorem linearIndependent_code513Z5 :
    LinearIndependent (ZMod 2) (fun i : Fin 5 ↦ (hx513Z5.row i, hz513Z5.row i)) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hx : ∀ j, (∑ i : Fin 5, g i * hx513Z5 i j) = 0 := fun j ↦ by
    simpa [Prod.fst_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply] using
      congrFun (congrArg Prod.fst hg) j
  have hz : ∀ j, (∑ i : Fin 5, g i * hz513Z5 i j) = 0 := fun j ↦ by
    simpa [Prod.snd_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply] using
      congrFun (congrArg Prod.snd hg) j
  have h4 : g 4 = 0 := by simpa [Fin.sum_univ_five, hz513Z5] using hz 5
  have h3 : g 3 = 0 := by simpa [Fin.sum_univ_five, hz513Z5] using hz 0
  have h0 : g 0 = 0 := by simpa [Fin.sum_univ_five, hz513Z5] using hz 1
  have h2 : g 2 = 0 := by simpa [Fin.sum_univ_five, hx513Z5, h0] using hx 0
  have h1 : g 1 = 0 := by simpa [Fin.sum_univ_five, hx513Z5, h3] using hx 1
  intro i; fin_cases i <;> assumption

theorem isStabilizerSubgroup_code513Z5 :
    IsStabilizerSubgroup (checkStabilizerSubgroup hx513Z5 hz513Z5) :=
  isStabilizerSubgroup_checkStabilizerSubgroup isSymplecticCheckPair_code513Z5
    linearIndependent_code513Z5

theorem finrank_stabilizerCodespace_code513Z5 :
    Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup hx513Z5 hz513Z5)) = 2 := by
  rw [finrank_stabilizerCodespace_checkStabilizerSubgroup isSymplecticCheckPair_code513Z5
    linearIndependent_code513Z5 (by decide)]; norm_num

private def log513Z5A : Fin 6 → ZMod 2 := ![1, 0, 0, 0, 0, 0]
private def log513Z5B : Fin 6 → ZMod 2 := ![1, 0, 1, 1, 0, 0]

private lemma log513Z5_syn : checkPairSyndrome hx513Z5 hz513Z5 log513Z5A log513Z5B = 0 := by
  rw [checkPairSyndrome_def]; decide

private lemma log513Z5_not_row : (log513Z5A, log513Z5B) ∉ checkRowSpace hx513Z5 hz513Z5 := by
  rw [← bmInRowSpace_iff, hx513Z5_bm, hz513Z5_bm]; decide

theorem stabilizerMinDist_code513Z5 :
    stabilizerMinDist (checkStabilizerSubgroup hx513Z5 hz513Z5) = 3 :=
  stabilizerMinDist_eq_three_of_witness isSymplecticCheckPair_code513Z5 linearIndependent_code513Z5
    hx513Z5_bm hz513Z5_bm log513Z5A log513Z5B log513Z5_syn log513Z5_not_row
    (by rw [pauliSymplecticWeight_def]; decide) (by decide)

theorem isOrderedBasis_code513Z5 : IsOrderedBasis hx513Z5 hz513Z5 seqs513Z5 :=
  isOrderedBasis_of_bm (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)

theorem unusedSyndromeCount_code513Z5 : unusedSyndromeCount hx513Z5 hz513Z5 = 15 := by
  rw [unusedSyndromeCount_def, distinctSingleSyndromeCount_eq_bmKappa, hx513Z5_bm, hz513Z5_bm]
  decide

theorem noInterGen1qCollisions_code513Z5 :
    ∀ m t : Fin 5, m ≠ t →
      ∀ e₁ ∈ uncorrectableAncillaHooks hx513Z5 hz513Z5 (seqs513Z5 m),
      ∀ e₂ ∈ uncorrectableAncillaHooks hx513Z5 hz513Z5 (seqs513Z5 t),
      checkPairSyndrome hx513Z5 hz513Z5 e₁.1 e₁.2 =
        checkPairSyndrome hx513Z5 hz513Z5 e₂.1 e₂.2 →
      e₁ + e₂ ∈ checkRowSpace hx513Z5 hz513Z5 := by
  apply noInterGen1qCollisions_of_bm; rw [hx513Z5_bm, hz513Z5_bm]; decide

theorem syndromeCount_le_unusedSyndromeCount_code513Z5 :
    (∑ i : Fin 5, if 3 < (seqs513Z5 i).length then (seqs513Z5 i).length - 3 else 0) ≤
      unusedSyndromeCount hx513Z5 hz513Z5 := by rw [unusedSyndromeCount_code513Z5]; decide

theorem stabilizerCosetCount_le_capacity_code513Z5 :
    stabilizerCosetCount hx513Z5 hz513Z5
        (Finset.univ.biUnion fun i : Fin 5 ↦
          uncorrectableAncillaHooks hx513Z5 hz513Z5 (seqs513Z5 i)) ≤
      min (nFreeSyndromes hx513Z5 hz513Z5) 4 := by
  have hcard : ∀ i : Fin 5, (uncorrectableAncillaHooks hx513Z5 hz513Z5 (seqs513Z5 i)).card ≤
      if 3 < (seqs513Z5 i).length then (seqs513Z5 i).length - 3 else 0 := fun i ↦ by
    have hrow := ((isOrderedBasis_def _ _ _).mp isOrderedBasis_code513Z5 i).2 ▸
      row_mem_checkRowSpace hx513Z5 hz513Z5 i
    split_ifs with hw
    · exact lemma1_uncorrectableAncillaHooks_card_le _ _ _ hw hrow
    · rw [lemma1_uncorrectableAncillaHooks_eq_empty_of_le_three _ _ _ (by omega) hrow]; rfl
  have hle : stabilizerCosetCount hx513Z5 hz513Z5 (Finset.univ.biUnion fun i : Fin 5 ↦
      uncorrectableAncillaHooks hx513Z5 hz513Z5 (seqs513Z5 i)) ≤ 4 :=
    le_trans (stabilizerCosetCount_le_card _ _ _) (le_trans Finset.card_biUnion_le
      (le_trans (Finset.sum_le_sum fun i _ ↦ hcard i) (by simp [Fin.sum_univ_five, seqs513Z5])))
  rw [nFreeSyndromes_eq_unusedSyndromeCount, unusedSyndromeCount_code513Z5]
  exact le_min (by omega) hle

/-- Joint standing-hypothesis and capacity-bound non-vacuity witness on `[[5,1,3]] ⊗ ⟨Z_5⟩`. -/
theorem ancillaOnly_capacityBound_nonvacuity :
    IsSymplecticCheckPair hx513Z5 hz513Z5 ∧
    LinearIndependent (ZMod 2) (fun i : Fin 5 ↦ (hx513Z5.row i, hz513Z5.row i)) ∧
    ¬ IsCSSPair hx513Z5 hz513Z5 ∧
    IsStabilizerSubgroup (checkStabilizerSubgroup hx513Z5 hz513Z5) ∧
    Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup hx513Z5 hz513Z5)) = 2 ∧
    stabilizerMinDist (checkStabilizerSubgroup hx513Z5 hz513Z5) = 3 ∧
    IsOrderedBasis hx513Z5 hz513Z5 seqs513Z5 ∧
    (∀ m t : Fin 5, m ≠ t →
      ∀ e₁ ∈ uncorrectableAncillaHooks hx513Z5 hz513Z5 (seqs513Z5 m),
      ∀ e₂ ∈ uncorrectableAncillaHooks hx513Z5 hz513Z5 (seqs513Z5 t),
      checkPairSyndrome hx513Z5 hz513Z5 e₁.1 e₁.2 =
        checkPairSyndrome hx513Z5 hz513Z5 e₂.1 e₂.2 →
      e₁ + e₂ ∈ checkRowSpace hx513Z5 hz513Z5) ∧
    (∑ i : Fin 5, if 3 < (seqs513Z5 i).length then (seqs513Z5 i).length - 3 else 0) ≤
      unusedSyndromeCount hx513Z5 hz513Z5 ∧
    stabilizerCosetCount hx513Z5 hz513Z5
        (Finset.univ.biUnion fun i : Fin 5 ↦
          uncorrectableAncillaHooks hx513Z5 hz513Z5 (seqs513Z5 i)) ≤
      min (nFreeSyndromes hx513Z5 hz513Z5) 4 :=
  ⟨isSymplecticCheckPair_code513Z5, linearIndependent_code513Z5, not_isCSSPair_code513Z5,
   isStabilizerSubgroup_code513Z5, finrank_stabilizerCodespace_code513Z5,
   stabilizerMinDist_code513Z5, isOrderedBasis_code513Z5, noInterGen1qCollisions_code513Z5,
   syndromeCount_le_unusedSyndromeCount_code513Z5, stabilizerCosetCount_le_capacity_code513Z5⟩

/-- Fixed-basis witness of `revised4_arxiv.tex:673-674` for `M_a`: `[[5,1,3]] ⊗ ⟨Z_5⟩` with its
canonical ordered basis satisfies the capacity bounds yet is not single-qubit ancilla
fault-tolerant. -/
theorem ancillaOnly_capacityBound_insufficient_fixed_basis :
    ¬ IsOneQubitAncillaFT hx513Z5 hz513Z5 seqs513Z5 := by
  intro hft; have hbm := bmCheckLookupFT_of_isOneQubitAncillaFT hft
  rw [hx513Z5_bm, hz513Z5_bm] at hbm; exact absurd hbm (by decide)

/-- Universal all-bases witness of `revised4_arxiv.tex:673-674` for `M_a`: for **any** check
pair `(HX', HZ')` generating the same stabilizer rowspace as `[[5,1,3]] ⊗ ⟨Z_5⟩` and **any** valid
ordered Pauli basis `seqs'`, single-qubit ancilla fault tolerance fails. -/
theorem ancillaOnly_capacityBound_insufficient_all_bases
    (HX' HZ' : Matrix (Fin 5) (Fin 6) (ZMod 2)) (seqs' : Fin 5 → PauliSeq (Fin 6))
    (hrow : checkRowSpace HX' HZ' = checkRowSpace hx513Z5 hz513Z5)
    (hord : IsOrderedBasis HX' HZ' seqs') :
    ¬ IsOneQubitAncillaFT HX' HZ' seqs' := by
  have hd3 := (le_stabilizerMinDist_checkStabilizerSubgroup_iff (d := 3)
    isSymplecticCheckPair_code513Z5 linearIndependent_code513Z5
    ⟨log513Z5A, log513Z5B, log513Z5_syn, log513Z5_not_row⟩).mp stabilizerMinDist_code513Z5.ge
  refine not_isOneQubitAncillaFT_of_code513_ext (by omega) (by omega)
    isSymplecticCheckPair_code513Z5 hd3 (fun e _ ↦ ?_)
    (by intro i q; fin_cases i <;> fin_cases q <;> decide)
    (by intro i q; fin_cases i <;> fin_cases q <;> rfl)
    (by intro i hi q; fin_cases i <;> (dsimp at hi; try omega); fin_cases q <;> decide)
    hrow hord
  rw [mem_checkRowSpace_iff]
  refine ⟨Pi.single 4 (e.2 5), Prod.ext ?_ ?_⟩ <;>
    (ext q; fin_cases q <;>
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_five, hx513Z5, hz513Z5,
        CharTwo.add_self_eq_zero])

end AncillaOnlyModel

/-! ### 3. Correlated Model `M_c` (`[[5,1,3]] ⊗ ⟨Z_5, Z_6⟩`, `revised4_arxiv.tex:673-674`) -/

section CorrelatedModel

/-- `X` parity-check matrix of `[[5,1,3]] ⊗ ⟨Z_5, Z_6⟩` (`Fin 6 → Fin 7`). -/
@[nolint defsWithUnderscore]
def hx513Z5Z6 : Matrix (Fin 6) (Fin 7) (ZMod 2) :=
  ![![1, 0, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 1, 0, 0], ![1, 0, 1, 0, 0, 0, 0],
    ![0, 1, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]]

theorem hx513Z5Z6_def : hx513Z5Z6 =
    ![![1, 0, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 1, 0, 0], ![1, 0, 1, 0, 0, 0, 0],
      ![0, 1, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0]] := by rfl

/-- `Z` parity-check matrix of `[[5,1,3]] ⊗ ⟨Z_5, Z_6⟩` (`Fin 6 → Fin 7`). -/
@[nolint defsWithUnderscore]
def hz513Z5Z6 : Matrix (Fin 6) (Fin 7) (ZMod 2) :=
  ![![0, 1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0, 0], ![0, 0, 0, 1, 1, 0, 0],
    ![1, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 1]]

theorem hz513Z5Z6_def : hz513Z5Z6 =
    ![![0, 1, 1, 0, 0, 0, 0], ![0, 0, 1, 1, 0, 0, 0], ![0, 0, 0, 1, 1, 0, 0],
      ![1, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 1]] := by rfl

/-- Canonical ordered Pauli basis for `[[5,1,3]] ⊗ ⟨Z_5, Z_6⟩`. -/
@[nolint defsWithUnderscore]
def seqs513Z5Z6 : Fin 6 → PauliSeq (Fin 7)
  | 0 => [(0, .X), (1, .Z), (2, .Z), (3, .X)] | 1 => [(1, .X), (2, .Z), (3, .Z), (4, .X)]
  | 2 => [(0, .X), (2, .X), (3, .Z), (4, .Z)] | 3 => [(0, .Z), (1, .X), (3, .X), (4, .Z)]
  | 4 => [(5, .Z)] | 5 => [(6, .Z)]

theorem seqs513Z5Z6_def (i : Fin 6) :
    seqs513Z5Z6 i = match i with
      | 0 => [(0, .X), (1, .Z), (2, .Z), (3, .X)] | 1 => [(1, .X), (2, .Z), (3, .Z), (4, .X)]
      | 2 => [(0, .X), (2, .X), (3, .Z), (4, .Z)] | 3 => [(0, .Z), (1, .X), (3, .X), (4, .Z)]
      | 4 => [(5, .Z)] | 5 => [(6, .Z)] := by fin_cases i <;> rfl

private def hx513Z5Z6Nat : ℕ → ℕ
  | 0 => 0b0001001 | 1 => 0b0010010 | 2 => 0b0000101 | 3 => 0b0001010 | _ => 0

private def hz513Z5Z6Nat : ℕ → ℕ
  | 0 => 0b0000110 | 1 => 0b0001100 | 2 => 0b0011000 | 3 => 0b0010001
  | 4 => 0b0100000 | 5 => 0b1000000 | _ => 0

private lemma hx513Z5Z6_bm :
    (fun m ↦ if h : m < 6 then bmOfVec (hx513Z5Z6.row ⟨m, h⟩) else 0) = hx513Z5Z6Nat := by
  funext m; match m with | 0 | 1 | 2 | 3 | 4 | 5 => decide | _ + 6 => simp [hx513Z5Z6Nat]

private lemma hz513Z5Z6_bm :
    (fun m ↦ if h : m < 6 then bmOfVec (hz513Z5Z6.row ⟨m, h⟩) else 0) = hz513Z5Z6Nat := by
  funext m; match m with | 0 | 1 | 2 | 3 | 4 | 5 => decide | _ + 6 => simp [hz513Z5Z6Nat]

theorem isSymplecticCheckPair_code513Z5Z6 : IsSymplecticCheckPair hx513Z5Z6 hz513Z5Z6 := by
  rw [isSymplecticCheckPair_iff]; decide

theorem not_isCSSPair_code513Z5Z6 : ¬ IsCSSPair hx513Z5Z6 hz513Z5Z6 := by
  rw [isCSSPair_iff]; decide

theorem linearIndependent_code513Z5Z6 :
    LinearIndependent (ZMod 2) (fun i : Fin 6 ↦ (hx513Z5Z6.row i, hz513Z5Z6.row i)) := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hx : ∀ j, (∑ i : Fin 6, g i * hx513Z5Z6 i j) = 0 := fun j ↦ by
    simpa [Prod.fst_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply] using
      congrFun (congrArg Prod.fst hg) j
  have hz : ∀ j, (∑ i : Fin 6, g i * hz513Z5Z6 i j) = 0 := fun j ↦ by
    simpa [Prod.snd_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply] using
      congrFun (congrArg Prod.snd hg) j
  have h5 : g 5 = 0 := by simpa [Fin.sum_univ_six, hz513Z5Z6] using hz 6
  have h4 : g 4 = 0 := by simpa [Fin.sum_univ_six, hz513Z5Z6] using hz 5
  have h3 : g 3 = 0 := by simpa [Fin.sum_univ_six, hz513Z5Z6] using hz 0
  have h0 : g 0 = 0 := by simpa [Fin.sum_univ_six, hz513Z5Z6] using hz 1
  have h2 : g 2 = 0 := by simpa [Fin.sum_univ_six, hx513Z5Z6, h0] using hx 0
  have h1 : g 1 = 0 := by simpa [Fin.sum_univ_six, hx513Z5Z6, h3] using hx 1
  intro i; fin_cases i <;> assumption

theorem isStabilizerSubgroup_code513Z5Z6 :
    IsStabilizerSubgroup (checkStabilizerSubgroup hx513Z5Z6 hz513Z5Z6) :=
  isStabilizerSubgroup_checkStabilizerSubgroup isSymplecticCheckPair_code513Z5Z6
    linearIndependent_code513Z5Z6

theorem finrank_stabilizerCodespace_code513Z5Z6 :
    Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup hx513Z5Z6 hz513Z5Z6)) = 2 := by
  rw [finrank_stabilizerCodespace_checkStabilizerSubgroup isSymplecticCheckPair_code513Z5Z6
    linearIndependent_code513Z5Z6 (by decide)]; norm_num

private def log513Z5Z6A : Fin 7 → ZMod 2 := ![1, 0, 0, 0, 0, 0, 0]
private def log513Z5Z6B : Fin 7 → ZMod 2 := ![1, 0, 1, 1, 0, 0, 0]

private lemma log513Z5Z6_syn :
    checkPairSyndrome hx513Z5Z6 hz513Z5Z6 log513Z5Z6A log513Z5Z6B = 0 := by
  rw [checkPairSyndrome_def]; decide

private lemma log513Z5Z6_not_row :
    (log513Z5Z6A, log513Z5Z6B) ∉ checkRowSpace hx513Z5Z6 hz513Z5Z6 := by
  rw [← bmInRowSpace_iff, hx513Z5Z6_bm, hz513Z5Z6_bm]; decide

theorem stabilizerMinDist_code513Z5Z6 :
    stabilizerMinDist (checkStabilizerSubgroup hx513Z5Z6 hz513Z5Z6) = 3 :=
  stabilizerMinDist_eq_three_of_witness isSymplecticCheckPair_code513Z5Z6
    linearIndependent_code513Z5Z6 hx513Z5Z6_bm hz513Z5Z6_bm log513Z5Z6A log513Z5Z6B
    log513Z5Z6_syn log513Z5Z6_not_row (by rw [pauliSymplecticWeight_def]; decide) (by decide)

theorem isOrderedBasis_code513Z5Z6 : IsOrderedBasis hx513Z5Z6 hz513Z5Z6 seqs513Z5Z6 :=
  isOrderedBasis_of_bm (fun i ↦ by fin_cases i <;> decide) (fun i ↦ by fin_cases i <;> decide)

theorem unusedSyndromeCount_code513Z5Z6 : unusedSyndromeCount hx513Z5Z6 hz513Z5Z6 = 46 := by
  rw [unusedSyndromeCount_def, distinctSingleSyndromeCount_eq_bmKappa, hx513Z5Z6_bm, hz513Z5Z6_bm]
  decide

theorem syndromeCount2q_le_unusedSyndromeCount_code513Z5Z6 :
    (∑ i : Fin 6, if 3 ≤ (seqs513Z5Z6 i).length then 3 * ((seqs513Z5Z6 i).length - 2) else 0) ≤
      unusedSyndromeCount hx513Z5Z6 hz513Z5Z6 := by rw [unusedSyndromeCount_code513Z5Z6]; decide

theorem stabilizerCosetCount_le_capacity_code513Z5Z6 :
    stabilizerCosetCount hx513Z5Z6 hz513Z5Z6
        (Finset.univ.biUnion fun i : Fin 6 ↦
          uncorrectableTwoQubitHooks hx513Z5Z6 hz513Z5Z6 (seqs513Z5Z6 i)) ≤
      min (nFreeSyndromes hx513Z5Z6 hz513Z5Z6) 24 := by
  have hcard : ∀ i : Fin 6, (uncorrectableTwoQubitHooks hx513Z5Z6 hz513Z5Z6 (seqs513Z5Z6 i)).card ≤
      if 3 ≤ (seqs513Z5Z6 i).length then 3 * ((seqs513Z5Z6 i).length - 2) else 0 := fun i ↦ by
    have hrow := ((isOrderedBasis_def _ _ _).mp isOrderedBasis_code513Z5Z6 i).2 ▸
      row_mem_checkRowSpace hx513Z5Z6 hz513Z5Z6 i
    split_ifs with hw
    · exact lemma2_uncorrectableTwoQubitHooks_card_le _ _ _ hw hrow
    · rw [lemma2_uncorrectableTwoQubitHooks_eq_empty_of_le_two _ _ _ (by omega) hrow]; rfl
  have hle : stabilizerCosetCount hx513Z5Z6 hz513Z5Z6 (Finset.univ.biUnion fun i : Fin 6 ↦
      uncorrectableTwoQubitHooks hx513Z5Z6 hz513Z5Z6 (seqs513Z5Z6 i)) ≤ 24 :=
    le_trans (stabilizerCosetCount_le_card _ _ _) (le_trans Finset.card_biUnion_le
      (le_trans (Finset.sum_le_sum fun i _ ↦ hcard i) (by simp [Fin.sum_univ_six, seqs513Z5Z6])))
  rw [nFreeSyndromes_eq_unusedSyndromeCount, unusedSyndromeCount_code513Z5Z6]
  exact le_min (by omega) hle

/-- Joint standing-hypothesis and capacity-bound non-vacuity witness on
`[[5,1,3]] ⊗ ⟨Z_5, Z_6⟩`. -/
theorem correlated_capacityBound_nonvacuity :
    IsSymplecticCheckPair hx513Z5Z6 hz513Z5Z6 ∧
    LinearIndependent (ZMod 2) (fun i : Fin 6 ↦ (hx513Z5Z6.row i, hz513Z5Z6.row i)) ∧
    ¬ IsCSSPair hx513Z5Z6 hz513Z5Z6 ∧
    IsStabilizerSubgroup (checkStabilizerSubgroup hx513Z5Z6 hz513Z5Z6) ∧
    Module.finrank ℂ (stabilizerCodespace (checkStabilizerSubgroup hx513Z5Z6 hz513Z5Z6)) = 2 ∧
    stabilizerMinDist (checkStabilizerSubgroup hx513Z5Z6 hz513Z5Z6) = 3 ∧
    IsOrderedBasis hx513Z5Z6 hz513Z5Z6 seqs513Z5Z6 ∧
    (∑ i : Fin 6, if 3 ≤ (seqs513Z5Z6 i).length then 3 * ((seqs513Z5Z6 i).length - 2) else 0) ≤
      unusedSyndromeCount hx513Z5Z6 hz513Z5Z6 ∧
    stabilizerCosetCount hx513Z5Z6 hz513Z5Z6
        (Finset.univ.biUnion fun i : Fin 6 ↦
          uncorrectableTwoQubitHooks hx513Z5Z6 hz513Z5Z6 (seqs513Z5Z6 i)) ≤
      min (nFreeSyndromes hx513Z5Z6 hz513Z5Z6) 24 :=
  ⟨isSymplecticCheckPair_code513Z5Z6, linearIndependent_code513Z5Z6, not_isCSSPair_code513Z5Z6,
   isStabilizerSubgroup_code513Z5Z6, finrank_stabilizerCodespace_code513Z5Z6,
   stabilizerMinDist_code513Z5Z6, isOrderedBasis_code513Z5Z6,
   syndromeCount2q_le_unusedSyndromeCount_code513Z5Z6,
   stabilizerCosetCount_le_capacity_code513Z5Z6⟩

/-- Universal all-bases witness of `revised4_arxiv.tex:673-674` for `M_c`: for **any** check
pair `(HX', HZ')` generating the same stabilizer rowspace as `[[5,1,3]] ⊗ ⟨Z_5, Z_6⟩` and **any**
valid ordered Pauli basis `seqs'`, two-qubit gate fault tolerance fails. -/
theorem correlated_capacityBound_insufficient_all_bases
    (HX' HZ' : Matrix (Fin 6) (Fin 7) (ZMod 2)) (seqs' : Fin 6 → PauliSeq (Fin 7))
    (hrow : checkRowSpace HX' HZ' = checkRowSpace hx513Z5Z6 hz513Z5Z6)
    (hord : IsOrderedBasis HX' HZ' seqs') :
    ¬ IsTwoQubitGateFT HX' HZ' seqs' := by
  intro h2q
  have hsymp' : IsSymplecticCheckPair HX' HZ' := by
    rw [isSymplecticCheckPair_iff]; ext i j
    have h0 := (checkPairSyndrome_eq_zero_iff_of_checkRowSpace_eq hrow (HX'.row j) (HZ'.row j)).mpr
      (checkPairSyndrome_eq_zero_of_mem_checkRowSpace isSymplecticCheckPair_code513Z5Z6
        (hrow ▸ row_mem_checkRowSpace HX' HZ' j))
    have hi := congrFun h0 i
    rw [checkPairSyndrome_apply, Pi.add_apply, Matrix.mulVec, Matrix.mulVec] at hi
    simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, add_comm]
      using hi
  have hft := isOneQubitAncillaFT_of_isTwoQubitGateFT hsymp' hord h2q
  have hd3 := (le_stabilizerMinDist_checkStabilizerSubgroup_iff (d := 3)
    isSymplecticCheckPair_code513Z5Z6 linearIndependent_code513Z5Z6
    ⟨log513Z5Z6A, log513Z5Z6B, log513Z5Z6_syn, log513Z5Z6_not_row⟩).mp
    stabilizerMinDist_code513Z5Z6.ge
  refine not_isOneQubitAncillaFT_of_code513_ext (by omega) (by omega)
    isSymplecticCheckPair_code513Z5Z6 hd3 (fun e _ ↦ ?_)
    (by intro i q; fin_cases i <;> fin_cases q <;> decide)
    (by intro i q; fin_cases i <;> fin_cases q <;> rfl)
    (by intro i hi q; fin_cases i <;> (dsimp at hi; try omega) <;> fin_cases q <;> decide)
    hrow hord hft
  rw [mem_checkRowSpace_iff]
  refine ⟨Pi.single 4 (e.2 5) + Pi.single 5 (e.2 6), Prod.ext ?_ ?_⟩ <;>
    (ext q; fin_cases q <;>
      simp [Matrix.vecMul, dotProduct, Fin.sum_univ_six, hx513Z5Z6, hz513Z5Z6,
        CharTwo.add_self_eq_zero])

/-- Fixed-basis witness of `revised4_arxiv.tex:673-674` for `M_c`: `[[5,1,3]] ⊗ ⟨Z_5, Z_6⟩` with
its canonical ordered basis satisfies the capacity bounds yet is not two-qubit gate
fault-tolerant. -/
theorem correlated_capacityBound_insufficient_fixed_basis :
    ¬ IsTwoQubitGateFT hx513Z5Z6 hz513Z5Z6 seqs513Z5Z6 :=
  correlated_capacityBound_insufficient_all_bases hx513Z5Z6 hz513Z5Z6 seqs513Z5Z6 rfl
    isOrderedBasis_code513Z5Z6

end CorrelatedModel

end Papers.arxiv_2501_12072
