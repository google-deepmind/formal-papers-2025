module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Whiting, "Boundary measurements of
   positive networks on a cylinder of maximal rank 2 and 3", arXiv:2503.19275,
   https://arxiv.org/abs/2503.19275. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19275.AxialDecomposition

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Isolated-Vertex Pruning and Full `Proposition 3.5`

This module completes the full bidirectional `Proposition 3.5` (`main.tex`, lines 399–407) of
David Whiting, *Boundary measurements of positive networks on a cylinder of maximal rank 2 and 3*
(`arXiv:2503.19275`), extending
`isPosConstructibleFrom_one_of_nonIsolated` to arbitrary cylindrical networks (allowing isolated
sources and isolated sinks via `Re-scale` by `a = 0`):

- `isConstructibleFrom_one_of_isBoundaryMeasurementMatrix`: forward direction
  `IsBoundaryMeasurementMatrix M → IsConstructibleFrom M I_m` for `0 < m` and `0 < n`.
- `prop_construct_network`: full equivalence `IsBoundaryMeasurementMatrix M ↔
  IsConstructibleFrom M I_m` (`0 < m`, `0 < n`).
-/

public section

namespace Papers.arxiv_2503_19275

section FullProposition35

private theorem liftOrderEmbSuccAbove_aux {k w : ℕ} (i₀ : Fin (w + 1))
    (f : Fin k ↪o Fin (w + 1)) (hi₀ : i₀ ∉ Set.range f) (r : Fin k) :
    ∃ y : Fin w, i₀.succAbove y = f r := by
  have hne : f r ≠ i₀ := fun h ↦ hi₀ ⟨r, h⟩
  by_cases hlt : (f r).val < i₀.val
  · refine ⟨⟨(f r).val, by omega⟩, ?_⟩
    exact Fin.succAbove_of_castSucc_lt i₀ ⟨(f r).val, by omega⟩ (Fin.lt_def.mpr hlt)
  · have hgt : i₀.val < (f r).val :=
      lt_of_le_of_ne (Nat.not_lt.mp hlt) fun h ↦ hne (Fin.ext h.symm)
    refine ⟨⟨(f r).val - 1, by omega⟩, ?_⟩
    rw [Fin.succAbove_of_le_castSucc i₀ ⟨(f r).val - 1, by omega⟩
      (Fin.le_def.mpr (by dsimp only [Fin.val_castSucc]; omega))]
    exact Fin.ext (by dsimp only [Fin.val_succ]; omega)

private noncomputable def liftOrderEmbSuccAbove {k w : ℕ} (i₀ : Fin (w + 1))
    (f : Fin k ↪o Fin (w + 1)) (hi₀ : i₀ ∉ Set.range f) : Fin k ↪o Fin w :=
  OrderEmbedding.ofMapLEIff (fun r ↦ (liftOrderEmbSuccAbove_aux i₀ f hi₀ r).choose) fun r₁ r₂ ↦ by
    rw [← (Fin.succAboveOrderEmb i₀).le_iff_le]
    change i₀.succAbove _ ≤ i₀.succAbove _ ↔ r₁ ≤ r₂
    rw [(liftOrderEmbSuccAbove_aux i₀ f hi₀ r₁).choose_spec,
        (liftOrderEmbSuccAbove_aux i₀ f hi₀ r₂).choose_spec, f.le_iff_le]

private theorem liftOrderEmbSuccAbove_spec {k w : ℕ} (i₀ : Fin (w + 1))
    (f : Fin k ↪o Fin (w + 1)) (hi₀ : i₀ ∉ Set.range f) (r : Fin k) :
    i₀.succAbove (liftOrderEmbSuccAbove i₀ f hi₀ r) = f r :=
  (liftOrderEmbSuccAbove_aux i₀ f hi₀ r).choose_spec

/-- Any column submatrix `B.submatrix id f` indexed by an order embedding `f : Fin k ↪o Fin w`
with `0 < k` is constructible from `B` by rescaling excluded columns to `0` and deleting them. -/
private theorem isConstructibleFrom_submatrix_orderEmb {m₀ k : ℕ} (hk : 0 < k) :
    ∀ {w : ℕ} (B : Matrix (Fin m₀) (Fin w) ℝ) (f : Fin k ↪o Fin w),
      IsConstructibleFrom (B.submatrix id f) B
  | 0, _, f => (f ⟨0, hk⟩).elim0
  | 1, B, f => by
      have hk_le : k ≤ 1 := by
        simpa using Fintype.card_le_of_injective f f.injective
      have hk1 : k = 1 := by omega
      subst hk1
      have heq : B.submatrix id f = B := by
        ext r j
        have hj0 : j = 0 := Subsingleton.elim _ _
        have hf0 : f j = 0 := Subsingleton.elim _ _
        rw [Matrix.submatrix_apply, id_eq, hf0, hj0]
      rw [heq]
      exact IsConstructibleFrom.refl B
  | w + 2, B, f => by
      by_cases hall : ∀ i : Fin (w + 2), i ∈ Set.range f
      · have hsurj : Function.Surjective f := hall
        have hbij : Function.Bijective f := ⟨f.injective, hsurj⟩
        let eqv := Equiv.ofBijective f hbij
        have hkw : k = w + 2 := by simpa using Fintype.card_congr eqv
        subst hkw
        have hid : ∀ j : Fin (w + 2), f j = j :=
          strictMono_perm_eq_id (Equiv.ofBijective f hbij) f.strictMono
        have heq : B.submatrix id f = B := by ext r j; simp [hid j]
        rw [heq]
        exact IsConstructibleFrom.refl B
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        let B' := colRescale B i₀ 0
        have hstep_res : IsConstructibleFrom B' B :=
          (ColOpStep.rescale B i₀ le_rfl).toIsConstructibleFrom
        have hz_i₀ : B'.col i₀ = 0 := by ext r; simp [B']
        have hstep_del : IsConstructibleFrom (colDelete B' i₀) B' :=
          isConstructibleFrom_colDelete_of_col_eq_zero B' i₀ hz_i₀
        let f' := liftOrderEmbSuccAbove i₀ f hi₀
        have hsub_eq : (colDelete B' i₀).submatrix id f' = B.submatrix id f := by
          ext r q
          have hfq_ne : f q ≠ i₀ := fun h ↦ hi₀ ⟨q, h⟩
          simp [f', colDelete_apply, liftOrderEmbSuccAbove_spec, B', colRescale_apply, hfq_ne]
        rw [← hsub_eq]
        exact (isConstructibleFrom_submatrix_orderEmb hk (colDelete B' i₀) f').trans
          (hstep_del.trans hstep_res)

/-- Reconstruct `M` from `M.submatrix id f` (`0 < k`) when all columns outside `Set.range f` are
zero. -/
private theorem isConstructibleFrom_of_zero_compl {m₀ k : ℕ} (hk : 0 < k) :
    ∀ {w : ℕ} (M : Matrix (Fin m₀) (Fin w) ℝ) (f : Fin k ↪o Fin w),
      (∀ j : Fin w, j ∉ Set.range f → M.col j = 0) →
        IsConstructibleFrom M (M.submatrix id f)
  | 0, _, f, _ => (f ⟨0, hk⟩).elim0
  | 1, M, f, _ => by
      have hk_le : k ≤ 1 := by
        simpa using Fintype.card_le_of_injective f f.injective
      have hk1 : k = 1 := by omega
      subst hk1
      have heq : M.submatrix id f = M := by
        ext r j
        have hj0 : j = 0 := Subsingleton.elim _ _
        have hf0 : f j = 0 := Subsingleton.elim _ _
        rw [Matrix.submatrix_apply, id_eq, hf0, hj0]
      rw [heq]
      exact IsConstructibleFrom.refl M
  | w + 2, M, f, hz => by
      by_cases hall : ∀ j : Fin (w + 2), j ∈ Set.range f
      · have hbij : Function.Bijective f := ⟨f.injective, hall⟩
        let eqv := Equiv.ofBijective f hbij
        have hkw : k = w + 2 := by simpa using Fintype.card_congr eqv
        subst hkw
        have hid : ∀ j : Fin (w + 2), f j = j :=
          strictMono_perm_eq_id (Equiv.ofBijective f hbij) f.strictMono
        have heq : M.submatrix id f = M := by ext r j; simp [hid j]
        rw [heq]
        exact IsConstructibleFrom.refl M
      · push Not at hall
        obtain ⟨j₀, hj₀⟩ := hall
        have hz_j₀ : ∀ r, M r j₀ = 0 := fun r ↦ congrFun (hz j₀ hj₀) r
        have hins : IsConstructibleFrom M (colDelete M j₀) :=
          isConstructibleFrom_colDelete_zero M j₀ hz_j₀
        let f' := liftOrderEmbSuccAbove j₀ f hj₀
        have hsub_eq : (colDelete M j₀).submatrix id f' = M.submatrix id f := by
          ext r q
          simp [f', colDelete_apply, liftOrderEmbSuccAbove_spec]
        have hz' : ∀ y : Fin (w + 1), y ∉ Set.range f' → (colDelete M j₀).col y = 0 := by
          intro y hy
          have hy_succ : j₀.succAbove y ∉ Set.range f := by
            rintro ⟨q, hq⟩
            apply hy
            exact ⟨q, Fin.succAbove_right_injective (by rw [liftOrderEmbSuccAbove_spec, hq])⟩
          ext r
          exact congrFun (hz (j₀.succAbove y) hy_succ) r
        have hih := isConstructibleFrom_of_zero_compl hk (colDelete M j₀) f' hz'
        rw [hsub_eq] at hih
        exact hins.trans hih

/-- **Proposition 3.5 (forward direction)**: Every `m × n`
boundary measurement matrix `M` (`0 < m`, `0 < n`) of a cylindrical network is constructible from
`I_m` via Join, Double, Cyclic Shift, and Re-scale (`0 ≤ a`). -/
theorem isConstructibleFrom_one_of_isBoundaryMeasurementMatrix {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsBoundaryMeasurementMatrix M) :
    IsConstructibleFrom M (1 : Matrix (Fin m) (Fin m) ℝ) := by
  obtain ⟨N, srcs, snks, hsrc, hsnk, hsrc_surj, hsnk_surj, hcoh, rfl⟩ := hM
  have inc_case : ∀ (s : Fin m ↪ N.V) (t : Fin n ↪ N.V) (θ_s θ_t : ℝ),
      (∀ i, N.IsSource (s i)) → (∀ j, N.IsSink (t j)) →
      (∀ v, N.IsSource v → v ∈ Set.range s) →
      (∀ v, N.IsSink v → v ∈ Set.range t) →
      (∀ i₁ i₂ : Fin m, i₁ < i₂ →
        Complex.arg ((Circle.exp (-θ_s) * (N.embedV (s i₁)).1 : Circle) : ℂ) <
          Complex.arg ((Circle.exp (-θ_s) * (N.embedV (s i₂)).1 : Circle) : ℂ)) →
      (∀ j₁ j₂ : Fin n, j₁ < j₂ →
        Complex.arg ((Circle.exp (-θ_t) * (N.embedV (t j₁)).1 : Circle) : ℂ) <
          Complex.arg ((Circle.exp (-θ_t) * (N.embedV (t j₂)).1 : Circle) : ℂ)) →
      IsConstructibleFrom (N.boundaryMatrix s t) (1 : Matrix (Fin m) (Fin m) ℝ) := by
    intro s t θ_s θ_t hs ht hs_surj ht_surj hinc_s hinc_t
    by_cases hE_ne : Nonempty N.E
    · obtain ⟨e₀⟩ := hE_ne
      let V_live := { v : N.V // 0 < N.degree v }
      let N_live : CylindricalNetwork :=
        { V := V_live
          E := N.E
          src := fun e ↦ ⟨N.src e, degree_pos_src N e⟩
          dst := fun e ↦ ⟨N.dst e, degree_pos_dst N e⟩
          weight := N.weight
          a := N.a
          b := N.b
          hab := N.hab
          embedV := (Function.Embedding.subtype _).trans N.embedV
          embedE := N.embedE
          embedE_zero := fun e ↦ N.embedE_zero e
          embedE_one := fun e ↦ N.embedE_one e
          embedE_interior := fun e τ h0 h1 ⟨v, hv⟩ ↦ N.embedE_interior e τ h0 h1 ⟨v.1, hv⟩
          embedE_disjoint := N.embedE_disjoint
          embedE_strictMono := N.embedE_strictMono
          boundary_in := fun v hv e hd ↦ N.boundary_in v.1 hv e (congrArg Subtype.val hd)
          boundary_out := fun v hv e hsr ↦ N.boundary_out v.1 hv e (congrArg Subtype.val hsr)
          interior_in := fun v hva hvb ↦ by
            obtain ⟨e, he⟩ := N.interior_in v.1 hva hvb
            exact ⟨e, Subtype.ext he⟩
          interior_out := fun v hva hvb ↦ by
            obtain ⟨e, he⟩ := N.interior_out v.1 hva hvb
            exact ⟨e, Subtype.ext he⟩
          acyclic := fun v p ↦ by
            have liftW : ∀ {x y : V_live},
                DirectedWalk (fun e ↦ (⟨N.src e, degree_pos_src N e⟩ : V_live))
                  (fun e ↦ (⟨N.dst e, degree_pos_dst N e⟩ : V_live)) x y →
                DirectedWalk N.src N.dst x.1 y.1 := by
              intro x y w
              induction w with
              | nil => exact .nil
              | cons e _ ih => exact .cons e ih
            cases p with
            | nil => rfl
            | cons e q =>
                have hnil := N.acyclic (N.src e) (.cons e (liftW q))
                nomatch hnil }
      have hdeg_live : ∀ v : N_live.V, N_live.degree v = N.degree v.1 := by
        intro v
        have hin : N_live.inDegree v = N.inDegree v.1 := by
          rw [CylindricalNetwork.inDegree_def, CylindricalNetwork.inDegree_def]
          dsimp only [N_live]
          congr 1; ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Subtype.ext_iff
        have hout : N_live.outDegree v = N.outDegree v.1 := by
          rw [CylindricalNetwork.outDegree_def, CylindricalNetwork.outDegree_def]
          dsimp only [N_live]
          congr 1; ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Subtype.ext_iff
        rw [CylindricalNetwork.degree_def, CylindricalNetwork.degree_def, hin, hout]
      have hwalk_live : ∀ (L : ℕ) (u w : N_live.V),
          N_live.walkWeightSumOfLen L u w = N.walkWeightSumOfLen L u.1 w.1 := by
        intro L
        induction L with
        | zero =>
            intro u w
            rw [CylindricalNetwork.walkWeightSumOfLen_zero,
              CylindricalNetwork.walkWeightSumOfLen_zero]
            by_cases h : u = w
            · subst h; simp
            · have h1 : u.1 ≠ w.1 := fun heq ↦ h (Subtype.ext heq)
              simp [h, h1]
        | succ L ih =>
            intro u w
            rw [CylindricalNetwork.walkWeightSumOfLen_succ,
              CylindricalNetwork.walkWeightSumOfLen_succ]
            have hfilt : (Finset.univ.filter fun e : N.E ↦ N_live.src e = u) =
                Finset.univ.filter fun e : N.E ↦ N.src e = u.1 := by
              ext e
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact Subtype.ext_iff
            rw [hfilt]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [ih (N_live.dst e) w]
      have hbm_live : ∀ (u w : N_live.V),
          N_live.boundaryMeasurement u w = N.boundaryMeasurement u.1 w.1 := by
        intro u w
        have hle_card : Fintype.card N_live.V ≤ Fintype.card N.V := by
          dsimp [N_live, V_live]; exact Fintype.card_subtype_le _
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle_card
        rw [CylindricalNetwork.boundaryMeasurement_def,
          CylindricalNetwork.boundaryMeasurement_def, hd, Finset.sum_range_add]
        have htail : ∑ x ∈ Finset.range d,
            N.walkWeightSumOfLen (Fintype.card N_live.V + x) u.1 w.1 = 0 := by
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          rw [← hwalk_live (Fintype.card N_live.V + x) u w]
          by_contra hne
          have hex : ∀ (L : ℕ) (x₁ y₁ : N_live.V),
              N_live.walkWeightSumOfLen L x₁ y₁ ≠ 0 →
                ∃ p : DirectedWalk N_live.src N_live.dst x₁ y₁, p.length = L := by
            intro L
            induction L with
            | zero =>
                intro x₁ y₁ hx
                rw [CylindricalNetwork.walkWeightSumOfLen_zero] at hx
                by_cases hxy : x₁ = y₁
                · subst hxy; exact ⟨.nil, rfl⟩
                · simp [hxy] at hx
            | succ L ihL =>
                intro x₁ y₁ hx
                rw [CylindricalNetwork.walkWeightSumOfLen_succ] at hx
                obtain ⟨e', he'_mem, he'_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
                have he'_src : N_live.src e' = x₁ := (Finset.mem_filter.mp he'_mem).2
                obtain ⟨q, hq⟩ := ihL (N_live.dst e') y₁ (right_ne_zero_of_mul he'_ne)
                subst he'_src
                exact ⟨.cons e' q, by simp [hq]⟩
          obtain ⟨p, hp⟩ := hex _ u w hne
          have hlt := p.length_lt_card N_live.acyclic
          omega
        rw [htail, add_zero]
        exact Finset.sum_congr rfl fun L _ ↦ hwalk_live L u w
      let S_src : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 0 < N.degree (s i)
      let S_snk : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ 0 < N.degree (t j)
      let m_live := S_src.card
      let n_live := S_snk.card
      obtain ⟨⟨u₀, hu₀_src, hu₀_deg⟩, ⟨w₀, hw₀_snk, hw₀_deg⟩⟩ :=
        exists_live_source_and_sink_of_edge N e₀
      have hm_live : 0 < m_live := by
        obtain ⟨i₀, rfl⟩ := hs_surj u₀ hu₀_src
        exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hu₀_deg⟩⟩
      have hn_live : 0 < n_live := by
        obtain ⟨j₀, rfl⟩ := ht_surj w₀ hw₀_snk
        exact Finset.card_pos.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hw₀_deg⟩⟩
      let idx_src : Fin m_live ↪o Fin m := S_src.orderEmbOfFin rfl
      let idx_snk : Fin n_live ↪o Fin n := S_snk.orderEmbOfFin rfl
      have hidx_src_deg : ∀ r : Fin m_live, 0 < N.degree (s (idx_src r)) :=
        fun r ↦ (Finset.mem_filter.mp (S_src.orderEmbOfFin_mem rfl r)).2
      have hidx_snk_deg : ∀ c : Fin n_live, 0 < N.degree (t (idx_snk c)) :=
        fun c ↦ (Finset.mem_filter.mp (S_snk.orderEmbOfFin_mem rfl c)).2
      let srcs_live : Fin m_live ↪ N_live.V :=
        { toFun := fun r ↦ ⟨s (idx_src r), hidx_src_deg r⟩
          inj' := fun r₁ r₂ h ↦
            idx_src.injective (s.injective (congrArg Subtype.val h)) }
      let snks_live : Fin n_live ↪ N_live.V :=
        { toFun := fun c ↦ ⟨t (idx_snk c), hidx_snk_deg c⟩
          inj' := fun c₁ c₂ h ↦
            idx_snk.injective (t.injective (congrArg Subtype.val h)) }
      have hpos_live : IsPosConstructibleFrom
          (N_live.boundaryMatrix srcs_live snks_live)
          (1 : Matrix (Fin m_live) (Fin m_live) ℝ) :=
        isPosConstructibleFrom_one_of_nonIsolated hm_live N_live srcs_live snks_live
          (fun r ↦ hs (idx_src r))
          (fun c ↦ ht (idx_snk c))
          (fun v hv ↦ by
            obtain ⟨i, hi⟩ := hs_surj v.1 hv
            have hi_mem : i ∈ (S_src : Set (Fin m)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.symm ▸ v.2⟩
            rw [← Finset.range_orderEmbOfFin S_src rfl] at hi_mem
            obtain ⟨r, hr⟩ := hi_mem
            exact ⟨r, Subtype.ext ((congrArg s hr).trans hi)⟩)
          (fun v hv ↦ by
            obtain ⟨j, hj⟩ := ht_surj v.1 hv
            have hj_mem : j ∈ (S_snk : Set (Fin n)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj.symm ▸ v.2⟩
            rw [← Finset.range_orderEmbOfFin S_snk rfl] at hj_mem
            obtain ⟨c, hc⟩ := hj_mem
            exact ⟨c, Subtype.ext ((congrArg t hc).trans hj)⟩)
          ⟨θ_s, θ_t, Or.inl
            ⟨fun r₁ r₂ hlt ↦ hinc_s (idx_src r₁) (idx_src r₂) (idx_src.strictMono hlt),
             fun c₁ c₂ hlt ↦ hinc_t (idx_snk c₁) (idx_snk c₂) (idx_snk.strictMono hlt)⟩⟩
          (fun v _ ↦ by rw [hdeg_live v]; exact v.2)
      let P : Matrix (Fin m) (Fin m_live) ℝ :=
        (1 : Matrix (Fin m) (Fin m) ℝ).submatrix id idx_src
      have hP_cons : IsConstructibleFrom P (1 : Matrix (Fin m) (Fin m) ℝ) :=
        isConstructibleFrom_submatrix_orderEmb hm_live (1 : Matrix (Fin m) (Fin m) ℝ) idx_src
      have hPM_eq : P * N_live.boundaryMatrix srcs_live snks_live =
          (N.boundaryMatrix s t).submatrix id idx_snk := by
        ext i c
        rw [Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
        by_cases hi_mem : i ∈ Set.range idx_src
        · obtain ⟨r₀, rfl⟩ := hi_mem
          rw [Finset.sum_eq_single r₀]
          · simp only [P, Matrix.submatrix_apply, id_eq, Matrix.one_apply, ↓reduceIte, one_mul,
              CylindricalNetwork.boundaryMatrix_apply]
            exact hbm_live (srcs_live r₀) (snks_live c)
          · intro r _ hr_ne
            have hne_i : idx_src r₀ ≠ idx_src r := fun h ↦ hr_ne (idx_src.injective h).symm
            simp [P, hne_i]
          · intro habs; exact absurd (Finset.mem_univ r₀) habs
        · have hlhs : ∑ r : Fin m_live,
              P i r * N_live.boundaryMatrix srcs_live snks_live r c = 0 := by
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            have hne : i ≠ idx_src r := fun h ↦ hi_mem ⟨r, h.symm⟩
            simp [P, hne]
          rw [hlhs]
          have hdeg0 : N.degree (s i) = 0 := by
            by_contra hne0
            have hmem_S : i ∈ (S_src : Set (Fin m)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hne0⟩
            rw [← Finset.range_orderEmbOfFin S_src rfl] at hmem_S
            exact hi_mem hmem_S
          have hout0 : N.outDegree (s i) = 0 := by
            rw [CylindricalNetwork.degree_def] at hdeg0; omega
          have hbm0 : N.boundaryMeasurement (s i) (t (idx_snk c)) = 0 := by
            rw [CylindricalNetwork.boundaryMeasurement_def]
            refine Finset.sum_eq_zero fun L _ ↦ ?_
            rcases L with _ | L
            · rw [CylindricalNetwork.walkWeightSumOfLen_zero, ite_eq_right]
              intro heq
              have ha : ((N.embedV (s i)).2 : ℝ) = N.a := hs i
              have hb : ((N.embedV (t (idx_snk c))).2 : ℝ) = N.b := ht (idx_snk c)
              rw [heq] at ha
              exact N.hab.ne (ha.symm.trans hb)
            · rw [CylindricalNetwork.walkWeightSumOfLen_succ]
              have hemp : (Finset.univ.filter fun e : N.E ↦ N.src e = s i) = ∅ :=
                Finset.card_eq_zero.mp hout0
              simp [hemp]
          simp [CylindricalNetwork.boundaryMatrix_apply, hbm0]
      have hsub_cons : IsConstructibleFrom ((N.boundaryMatrix s t).submatrix id idx_snk)
          (1 : Matrix (Fin m) (Fin m) ℝ) := by
        have hmul := hpos_live.toIsConstructibleFrom.mul_left P
        rw [hPM_eq, Matrix.mul_one] at hmul
        exact hmul.trans hP_cons
      have hz_snk : ∀ j : Fin n, j ∉ Set.range idx_snk → (N.boundaryMatrix s t).col j = 0 := by
        intro j hj_not
        have hdeg0 : N.degree (t j) = 0 := by
          by_contra hne0
          have hmem_S : j ∈ (S_snk : Set (Fin n)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hne0⟩
          rw [← Finset.range_orderEmbOfFin S_snk rfl] at hmem_S
          exact hj_not hmem_S
        have hin0 : N.inDegree (t j) = 0 := by
          rw [CylindricalNetwork.degree_def] at hdeg0; omega
        ext i
        simp only [Matrix.col_apply, Pi.zero_apply, CylindricalNetwork.boundaryMatrix_apply]
        have hnot_src : ¬ N.IsSource (t j) := fun hsj ↦
          N.hab.ne (hsj.symm.trans (ht j))
        rw [boundaryMeasurement_eq_sum_inEdges N (s i) (t j) (hs i) hnot_src]
        have hemp : (Finset.univ.filter fun e : N.E ↦ N.dst e = t j) = ∅ :=
          Finset.card_eq_zero.mp hin0
        simp [hemp]
      exact (isConstructibleFrom_of_zero_compl hn_live (N.boundaryMatrix s t) idx_snk hz_snk).trans
        hsub_cons
    · rw [not_nonempty_iff] at hE_ne
      have hmat_zero : N.boundaryMatrix s t = 0 := by
        ext i j
        simp only [CylindricalNetwork.boundaryMatrix_apply, Matrix.zero_apply]
        have hnot_src : ¬ N.IsSource (t j) := fun hsj ↦
          N.hab.ne (hsj.symm.trans (ht j))
        rw [boundaryMeasurement_eq_sum_inEdges N (s i) (t j) (hs i) hnot_src]
        refine Finset.sum_eq_zero fun e _ ↦ isEmptyElim e
      rw [hmat_zero]
      exact isConstructibleFrom_zero_one hm hn
  obtain ⟨θ_s, θ_t, h_inc | h_dec⟩ := hcoh
  · exact inc_case srcs snks θ_s θ_t hsrc hsnk hsrc_surj hsnk_surj h_inc.1 h_inc.2
  · let srcs_r : Fin m ↪ N.V := Fin.revPerm.toEmbedding.trans srcs
    let snks_r : Fin n ↪ N.V := Fin.revPerm.toEmbedding.trans snks
    have hrev := inc_case srcs_r snks_r θ_s θ_t
      (fun i ↦ hsrc i.rev) (fun j ↦ hsnk j.rev)
      (fun v hv ↦ by obtain ⟨i, rfl⟩ := hsrc_surj v hv; exact ⟨i.rev, by simp [srcs_r]⟩)
      (fun v hv ↦ by obtain ⟨j, rfl⟩ := hsnk_surj v hv; exact ⟨j.rev, by simp [snks_r]⟩)
      (fun i₁ i₂ hlt ↦ h_dec.1 i₂.rev i₁.rev (Fin.rev_lt_rev.mpr hlt))
      (fun j₁ j₂ hlt ↦ h_dec.2 j₂.rev j₁.rev (Fin.rev_lt_rev.mpr hlt))
    have hback := hrev.submatrix_revPerm_revPerm_one
    have heq : (N.boundaryMatrix srcs_r snks_r).submatrix Fin.revPerm Fin.revPerm =
        N.boundaryMatrix srcs snks := by
      ext r j; simp [srcs_r, snks_r, CylindricalNetwork.boundaryMatrix_apply]
    rwa [heq] at hback

/-- **Proposition 3.5**: For `0 < m` and `0 < n`, an `m × n`
matrix `M` is a boundary measurement matrix for a cylindrical network if and only if `M` can be
constructed from the `m × m` identity matrix `I_m` using Join, Double, Cyclic Shift, and Re-scale
(`0 ≤ a`). -/
theorem prop_construct_network {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    IsBoundaryMeasurementMatrix M ↔
      IsConstructibleFrom M (1 : Matrix (Fin m) (Fin m) ℝ) :=
  ⟨isConstructibleFrom_one_of_isBoundaryMeasurementMatrix hm hn,
   isBoundaryMeasurementMatrix_of_isConstructibleFrom_one⟩

/-- **Proposition 3.5 (`0 × 0` degenerate case)**: for `m = n = 0`, the unique `0 × 0` matrix
equals `I₀` and satisfies both `IsBoundaryMeasurementMatrix` and `IsConstructibleFrom _ I₀`. -/
theorem prop_construct_network_zero_zero (M : Matrix (Fin 0) (Fin 0) ℝ) :
    IsBoundaryMeasurementMatrix M ↔
      IsConstructibleFrom M (1 : Matrix (Fin 0) (Fin 0) ℝ) := by
  have hM1 : M = (1 : Matrix (Fin 0) (Fin 0) ℝ) := Subsingleton.elim _ _
  rw [hM1]
  exact ⟨fun _ ↦ IsConstructibleFrom.refl _, fun _ ↦ isBoundaryMeasurementMatrix_one 0⟩

private noncomputable def isolatedBoundaryEmptyNetwork (k : ℕ) (z : Set.Icc (0 : ℝ) 1)
    (hz : (z : ℝ) = 0 ∨ (z : ℝ) = 1) : CylindricalNetwork where
  V := Fin k
  E := Empty
  src := Empty.elim
  dst := Empty.elim
  weight := Empty.elim
  a := 0
  b := 1
  hab := zero_lt_one
  embedV :=
    ⟨fun r ↦ (Circle.exp ((r : ℝ) / ((k : ℝ) + 1)), z), by
      intro u v huv
      have hc := congrArg Prod.fst huv
      dsimp only at hc
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hu : (u : ℝ) < (k : ℝ) + 1 := by
        have : (u : ℝ) < (k : ℝ) := Nat.cast_lt.mpr u.isLt; linarith
      have hv : (v : ℝ) < (k : ℝ) + 1 := by
        have : (v : ℝ) < (k : ℝ) := Nat.cast_lt.mpr v.isLt; linarith
      have hpi : (1 : ℝ) - 0 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      have heq := Circle.exp_injOn_Ico hpi
        ⟨div_nonneg (Nat.cast_nonneg _) hk_pos.le, (div_lt_one hk_pos).mpr hu⟩
        ⟨div_nonneg (Nat.cast_nonneg _) hk_pos.le, (div_lt_one hk_pos).mpr hv⟩ hc
      exact Fin.ext (Nat.cast_injective ((div_left_inj₀ hk_pos.ne').mp heq))⟩
  embedE := Empty.elim
  embedE_zero := fun e ↦ e.elim
  embedE_one := fun e ↦ e.elim
  embedE_interior := fun e ↦ e.elim
  embedE_disjoint := fun {e₁} ↦ e₁.elim
  embedE_strictMono := fun e ↦ e.elim
  boundary_in := fun _ _ e ↦ e.elim
  boundary_out := fun _ _ e ↦ e.elim
  interior_in := fun _ hva hvb ↦ by
    rcases hz with h0 | h1 <;> change _ < (z : ℝ) at hva <;> change (z : ℝ) < _ at hvb <;> linarith
  interior_out := fun _ hva hvb ↦ by
    rcases hz with h0 | h1 <;> change _ < (z : ℝ) at hva <;> change (z : ℝ) < _ at hvb <;> linarith
  acyclic := fun _ p ↦ match p with | .nil => rfl | .cons e _ => e.elim

private theorem colOpStep_width_pos_iff {m n₁ n₂ : ℕ}
    {M₁ : Matrix (Fin m) (Fin n₁) ℝ} {M₂ : Matrix (Fin m) (Fin n₂) ℝ}
    (hstep : ColOpStep M₁ M₂) : 0 < n₁ ↔ 0 < n₂ := by
  cases hstep with
  | join => exact ⟨fun _ ↦ Nat.zero_lt_succ _, fun _ ↦ Nat.zero_lt_succ _⟩
  | double _ i => exact ⟨fun _ ↦ Nat.zero_lt_succ _, fun _ ↦ i.pos⟩
  | shift => exact Iff.rfl
  | rescale => exact Iff.rfl

private theorem isConstructibleFrom_width_pos_iff {m n₁ n₂ : ℕ}
    {M₂ : Matrix (Fin m) (Fin n₂) ℝ} {M₁ : Matrix (Fin m) (Fin n₁) ℝ}
    (h : IsConstructibleFrom M₂ M₁) : 0 < n₁ ↔ 0 < n₂ := by
  induction h with
  | refl => exact Iff.rfl
  | step h₁₂ _ ih => exact (colOpStep_width_pos_iff h₁₂).trans ih

/-- Sharpness of `hn : 0 < n` in `prop_construct_network`: for `0 < m` and `n = 0`, the unique
`m × 0` matrix is a boundary measurement matrix (realized by `m` isolated sources and `0` edges),
yet cannot be constructed from `I_m` (`m > 0` columns) because no elementary column operation
reduces a positive column count to `0`. -/
theorem exists_fin0_col_boundary_not_constructibleFrom {m : ℕ} (hm : 0 < m) :
    IsBoundaryMeasurementMatrix (0 : Matrix (Fin m) (Fin 0) ℝ) ∧
      ¬ IsConstructibleFrom (0 : Matrix (Fin m) (Fin 0) ℝ) (1 : Matrix (Fin m) (Fin m) ℝ) := by
  let N := isolatedBoundaryEmptyNetwork m ⟨0, le_rfl, zero_le_one⟩ (Or.inl rfl)
  let srcs : Fin m ↪ N.V := Function.Embedding.refl _
  let snks : Fin 0 ↪ N.V := ⟨Fin.elim0, fun a ↦ a.elim0⟩
  have hbm : IsBoundaryMeasurementMatrix (0 : Matrix (Fin m) (Fin 0) ℝ) := by
    refine ⟨N, srcs, snks, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; rfl
    · intro j; exact j.elim0
    · intro v _; exact ⟨v, rfl⟩
    · intro v hv; change (0 : ℝ) = 1 at hv; norm_num at hv
    · refine ⟨0, 0, Or.inl ⟨fun i₁ i₂ hlt ↦ ?_, fun j₁ ↦ j₁.elim0⟩⟩
      simp only [neg_zero, Circle.exp_zero, one_mul]
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      have harg : ∀ r : Fin m,
          Complex.arg (((N.embedV (srcs r)).1 : Circle) : ℂ) = (r : ℝ) / ((m : ℝ) + 1) := by
        intro r
        have hr : (r : ℝ) < (m : ℝ) + 1 := by
          have : (r : ℝ) < (m : ℝ) := Nat.cast_lt.mpr r.isLt; linarith
        change Complex.arg ((Circle.exp ((r : ℝ) / ((m : ℝ) + 1)) : Circle) : ℂ) =
          (r : ℝ) / ((m : ℝ) + 1)
        exact Circle.arg_exp (by linarith [div_nonneg (Nat.cast_nonneg r.val) hm_pos.le])
          (by linarith [(div_lt_one hm_pos).mpr hr])
      rw [harg i₁, harg i₂]
      exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) hm_pos
    · ext i j; exact j.elim0
  refine ⟨hbm, fun hcons ↦ ?_⟩
  have hpos := (isConstructibleFrom_width_pos_iff hcons).mp hm
  omega

/-- Sharpness of `hm : 0 < m` in `prop_construct_network`: for `m = 0` and `0 < n`, the unique
`0 × n` matrix is a boundary measurement matrix (realized by `n` isolated sinks and `0` edges), yet
cannot be constructed from `I₀` (`0` columns) because no elementary column operation creates
columns from `0` columns. -/
theorem exists_fin0_row_boundary_not_constructibleFrom {n : ℕ} (hn : 0 < n) :
    IsBoundaryMeasurementMatrix (0 : Matrix (Fin 0) (Fin n) ℝ) ∧
      ¬ IsConstructibleFrom (0 : Matrix (Fin 0) (Fin n) ℝ) (1 : Matrix (Fin 0) (Fin 0) ℝ) := by
  let N := isolatedBoundaryEmptyNetwork n ⟨1, zero_le_one, le_rfl⟩ (Or.inr rfl)
  let srcs : Fin 0 ↪ N.V := ⟨Fin.elim0, fun a ↦ a.elim0⟩
  let snks : Fin n ↪ N.V := Function.Embedding.refl _
  have hbm : IsBoundaryMeasurementMatrix (0 : Matrix (Fin 0) (Fin n) ℝ) := by
    refine ⟨N, srcs, snks, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; exact i.elim0
    · intro j; rfl
    · intro v hv; change (1 : ℝ) = 0 at hv; norm_num at hv
    · intro v _; exact ⟨v, rfl⟩
    · refine ⟨0, 0, Or.inl ⟨fun i₁ ↦ i₁.elim0, fun j₁ j₂ hlt ↦ ?_⟩⟩
      simp only [neg_zero, Circle.exp_zero, one_mul]
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      have harg : ∀ r : Fin n,
          Complex.arg (((N.embedV (snks r)).1 : Circle) : ℂ) = (r : ℝ) / ((n : ℝ) + 1) := by
        intro r
        have hr : (r : ℝ) < (n : ℝ) + 1 := by
          have : (r : ℝ) < (n : ℝ) := Nat.cast_lt.mpr r.isLt; linarith
        change Complex.arg ((Circle.exp ((r : ℝ) / ((n : ℝ) + 1)) : Circle) : ℂ) =
          (r : ℝ) / ((n : ℝ) + 1)
        exact Circle.arg_exp (by linarith [div_nonneg (Nat.cast_nonneg r.val) hn_pos.le])
          (by linarith [(div_lt_one hn_pos).mpr hr])
      rw [harg j₁, harg j₂]
      exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hlt) hn_pos
    · ext i j; exact i.elim0
  refine ⟨hbm, fun hcons ↦ ?_⟩
  have hpos := (isConstructibleFrom_width_pos_iff hcons).mpr hn
  omega

end FullProposition35

end Papers.arxiv_2503_19275
