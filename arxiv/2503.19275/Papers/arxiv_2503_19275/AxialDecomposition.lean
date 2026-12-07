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

public import Papers.arxiv_2503_19275.SliceOperations

import Mathlib.Data.Finset.Sort
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Axial Level-Circle Decomposition of Non-Isolated Cylindrical Networks

This module establishes the critical-height axial decomposition of cylindrical networks in
`Section 3` (`Definition 3.1`, `Remark 3.2`, `Proposition 3.5`) of David Whiting,
*Boundary measurements of positive networks on a cylinder of maximal rank 2 and 3*
(`arXiv:2503.19275`):

- `boundaryMeasurement_source_eq_ite`, `boundaryMeasurement_eq_sum_inEdges`: recurrence of
  `boundaryMeasurement` along incoming edges of any non-source vertex.
- `exists_eps_edge_crossArg_near`: uniform angular clustering of crossing edges around any
  critical axial height `z_* ∈ [a, b]` via continuous angle lifts (`Circle.exists_lift`) and
  `edgeAxialHomeo`.
- `isPosConstructibleFrom_one_of_nonIsolated`: for every cylindrical network `N` without isolated
  boundary vertices (`0 < m`), `N.boundaryMatrix srcs snks` is positively constructible from
  `I_m` (`IsPosConstructibleFrom`, strictly positive rescalings `0 < a`).
-/

public section

namespace Papers.arxiv_2503_19275

section BoundaryRecurrence

/-- Walk weight sum into a source `v` reduces to the zero-length walk `if u = v then 1 else 0`. -/
theorem boundaryMeasurement_source_eq_ite (N : CylindricalNetwork) (u v : N.V)
    (hv : N.IsSource v) :
    N.boundaryMeasurement u v = if u = v then 1 else 0 := by
  have hpos : 0 < Fintype.card N.V := Fintype.card_pos_iff.mpr ⟨u⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [CylindricalNetwork.boundaryMeasurement_def, hd, Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range d, N.walkWeightSumOfLen (k + 1) u v = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [CylindricalNetwork.walkWeightSumOfLen_succ_dst]
    refine Finset.sum_eq_zero fun e he ↦ ?_
    exact absurd (Finset.mem_filter.mp he).2 (N.boundary_in v hv e)
  rw [hrest, zero_add, CylindricalNetwork.walkWeightSumOfLen_zero]

/-- For any source `u` and non-source vertex `v`, `N.boundaryMeasurement u v` equals the sum over
all incoming edges `e` into `v` of `N.boundaryMeasurement u (N.src e) * w(e)`. -/
theorem boundaryMeasurement_eq_sum_inEdges (N : CylindricalNetwork) (u v : N.V)
    (hu : N.IsSource u) (hv : ¬ N.IsSource v) :
    N.boundaryMeasurement u v =
      ∑ e ∈ Finset.univ.filter (fun e : N.E ↦ N.dst e = v),
        N.boundaryMeasurement u (N.src e) * (N.weight e : ℝ) := by
  have huv : u ≠ v := fun h ↦ hv (h ▸ hu)
  have hpos : 0 < Fintype.card N.V := Fintype.card_pos_iff.mpr ⟨u⟩
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  have hlast_zero : ∀ e : N.E, N.dst e = v → N.walkWeightSumOfLen d u (N.src e) = 0 := by
    intro e he_dst
    by_contra hne
    have hex : ∀ (s : ℕ) (x y : N.V), N.walkWeightSumOfLen s x y ≠ 0 →
        ∃ p : DirectedWalk N.src N.dst x y, p.length = s := by
      intro s
      induction s with
      | zero =>
          intro x y hx
          rw [CylindricalNetwork.walkWeightSumOfLen_zero] at hx
          by_cases hxy : x = y
          · subst hxy; exact ⟨.nil, rfl⟩
          · simp [hxy] at hx
      | succ s ih =>
          intro x y hx
          rw [CylindricalNetwork.walkWeightSumOfLen_succ] at hx
          obtain ⟨e', he'_mem, he'_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
          have he'_src : N.src e' = x := (Finset.mem_filter.mp he'_mem).2
          obtain ⟨q, hq⟩ := ih (N.dst e') y (right_ne_zero_of_mul he'_ne)
          subst he'_src
          exact ⟨.cons e' q, by simp [hq]⟩
    obtain ⟨p, hp⟩ := hex d u (N.src e) hne
    let p_full : DirectedWalk N.src N.dst u (N.dst e) := p.append (.cons e .nil)
    have hlt := p_full.length_lt_card N.acyclic
    have hlen : p_full.length = d + 1 := by simp [p_full, hp]
    omega
  rw [CylindricalNetwork.boundaryMeasurement_def, hd, Finset.sum_range_succ',
    CylindricalNetwork.walkWeightSumOfLen_zero, ite_eq_right huv, add_zero]
  simp_rw [CylindricalNetwork.walkWeightSumOfLen_succ_dst]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have he_dst : N.dst e = v := (Finset.mem_filter.mp he).2
  rw [← Finset.sum_mul, CylindricalNetwork.boundaryMeasurement_def, hd, Finset.sum_range_succ,
    hlast_zero e he_dst, add_zero]

private theorem list_ofFn_sum_apply {m k : ℕ} (g : Fin k → (Fin m → ℝ)) (r : Fin m) :
    (List.ofFn g).sum r = ∑ j : Fin k, g j r := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [List.ofFn_succ, List.sum_cons, Pi.add_apply, ih, Fin.sum_univ_succ]

private theorem list_ofFn_eq_singleton {α : Type*} {c : ℕ} (hc : c = 1) (f : Fin c → α)
    (x : α) (hf : ∀ j, f j = x) :
    List.ofFn f = [x] := by
  subst hc
  simp [hf 0]

private theorem sliceCol_sum_of_equiv_inEdges {m : ℕ} (N : CylindricalNetwork)
    (srcs : Fin m ↪ N.V) (hsrc : ∀ r : Fin m, N.IsSource (srcs r))
    (v : N.V) (hv : ¬ N.IsSource v) {S : Type*} [Fintype S]
    (eqv : S ≃ { e : N.E // N.dst e = v })
    (ord : Fin (Fintype.card S) ≃ S) :
    (List.ofFn fun j : Fin (Fintype.card S) ↦ sliceCol N srcs (eqv (ord j)).1).sum =
      fun r : Fin m ↦ N.boundaryMeasurement (srcs r) v := by
  ext r
  rw [list_ofFn_sum_apply, boundaryMeasurement_eq_sum_inEdges N (srcs r) v (hsrc r) hv]
  have h1 : (∑ j : Fin (Fintype.card S), sliceCol N srcs (eqv (ord j)).1 r) =
      ∑ x : { e : N.E // N.dst e = v }, sliceCol N srcs x.1 r :=
    Fintype.sum_equiv (ord.trans eqv) _ _ fun _ ↦ rfl
  have h2 : (∑ x : { e : N.E // N.dst e = v }, sliceCol N srcs x.1 r) =
      ∑ e ∈ Finset.univ.filter (fun e : N.E ↦ N.dst e = v), sliceCol N srcs e r :=
    Finset.sum_bij (fun x _ ↦ x.1)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [h1, h2]
  rfl

end BoundaryRecurrence

section UniformClustering

/-- Finite intersection of downward-closed positive-radius predicates over a finite type. -/
private theorem exists_pos_forall_of_fintype {ι : Type*} [Finite ι] {P : ι → ℝ → Prop}
    (hmono : ∀ (i : ι) {ε₁ ε₂ : ℝ}, ε₁ ≤ ε₂ → P i ε₂ → P i ε₁)
    (hex : ∀ i : ι, ∃ ε : ℝ, 0 < ε ∧ P i ε) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i : ι, P i ε := by
  by_cases hne : Nonempty ι
  · classical
    cases nonempty_fintype ι
    let rad : ι → ℝ := fun i ↦ (hex i).choose
    have hrad_pos : ∀ i : ι, 0 < rad i := fun i ↦ (hex i).choose_spec.1
    have hrad_P : ∀ i : ι, P i (rad i) := fun i ↦ (hex i).choose_spec.2
    let S : Finset ℝ := Finset.univ.image rad
    have hS_ne : S.Nonempty := by
      obtain ⟨i₀⟩ := hne
      exact ⟨rad i₀, Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩⟩
    let ε := S.min' hS_ne
    have hε_pos : 0 < ε := by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem S hS_ne)
      dsimp only [ε]
      rw [← hi]
      exact hrad_pos i
    refine ⟨ε, hε_pos, fun i ↦ hmono i ?_ (hrad_P i)⟩
    exact Finset.min'_le S (rad i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  · rw [not_nonempty_iff] at hne
    exact ⟨1, zero_lt_one, fun i ↦ isEmptyElim i⟩

/-- If an edge `e` meets height `z₀ ∈ [z(src e), z(dst e)]` at circle point `c₀` whose shifted
principal argument `α = Complex.arg (exp(-θ) * c₀)` lies in `(-π + δ, π - δ)`, then for all
heights `t` sufficiently close to `z₀` that cross `e`, `crossArg N θ t ⟨e, _⟩ ∈ (α - δ, α + δ)`. -/
theorem exists_eps_edge_crossArg_near (N : CylindricalNetwork) (e : N.E) (z₀ : ℝ)
    (hz₁ : ((N.embedV (N.src e)).2 : ℝ) ≤ z₀)
    (hz₂ : z₀ ≤ ((N.embedV (N.dst e)).2 : ℝ))
    (θ δ : ℝ) (hδ : 0 < δ)
    (hbnd :
      let s₀ := (edgeAxialHomeo N e).symm ⟨z₀, hz₁, hz₂⟩;
      let c₀ := (N.embedE e s₀).1;
      -Real.pi + δ < Complex.arg ((Circle.exp (-θ) * c₀ : Circle) : ℂ) ∧
        Complex.arg ((Circle.exp (-θ) * c₀ : Circle) : ℂ) < Real.pi - δ) :
    let s₀ := (edgeAxialHomeo N e).symm ⟨z₀, hz₁, hz₂⟩
    let α := Complex.arg ((Circle.exp (-θ) * (N.embedE e s₀).1 : Circle) : ℂ)
    ∃ ε : ℝ, 0 < ε ∧ ∀ (t : ℝ)
      (he : ((N.embedV (N.src e)).2 : ℝ) < t ∧ t < ((N.embedV (N.dst e)).2 : ℝ)),
      |t - z₀| < ε →
        α - δ < crossArg N θ t ⟨e, he⟩ ∧ crossArg N θ t ⟨e, he⟩ < α + δ := by
  intro s₀ α
  let y₀ : Set.Icc ((N.embedV (N.src e)).2 : ℝ) ((N.embedV (N.dst e)).2 : ℝ) := ⟨z₀, hz₁, hz₂⟩
  let c₀ : Circle := (N.embedE e s₀).1
  let p : Path (N.embedE e ⟨0, le_rfl, zero_le_one⟩).1
      (N.embedE e ⟨1, zero_le_one, le_rfl⟩).1 :=
    { toFun := fun τ : unitInterval ↦ (N.embedE e τ).1
      continuous_toFun := continuous_fst.comp (N.embedE e).continuous
      source' := rfl
      target' := rfl }
  obtain ⟨ψ_raw, hψ_raw⟩ := Circle.exists_lift p
  let ψ : Set.Icc (0 : ℝ) 1 → ℝ := fun s ↦ ψ_raw s - ψ_raw s₀ + (θ + α)
  have hψ_cont : Continuous ψ := by fun_prop
  have hψ_exp : ∀ s : Set.Icc (0 : ℝ) 1, Circle.exp (ψ s) = (N.embedE e s).1 := by
    intro s
    have hexp_α : Circle.exp (θ + α) = c₀ := by
      change Circle.exp (θ + Complex.arg ((Circle.exp (-θ) * c₀ : Circle) : ℂ)) = c₀
      rw [Circle.exp_add, Circle.exp_arg, ← mul_assoc, ← Circle.exp_add, add_neg_cancel,
        Circle.exp_zero, one_mul]
    have hexp_s : Circle.exp (ψ_raw s₀) = c₀ := hψ_raw s₀
    have hlin : ψ s = ψ_raw s + (-(ψ_raw s₀) + (θ + α)) := by dsimp [ψ]; ring
    rw [hlin, Circle.exp_add, hψ_raw s, Circle.exp_add, Circle.exp_neg, hexp_s, hexp_α,
      inv_mul_cancel, mul_one]
    rfl
  let g : Set.Icc ((N.embedV (N.src e)).2 : ℝ) ((N.embedV (N.dst e)).2 : ℝ) → ℝ :=
    fun y ↦ ψ ((edgeAxialHomeo N e).symm y) - θ
  have hg_cont : Continuous g :=
    (hψ_cont.comp (edgeAxialHomeo N e).continuous_symm).sub continuous_const
  have hg_star : g y₀ = α := by
    dsimp [g, ψ, s₀, y₀]
    ring
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.continuous_iff.mp hg_cont y₀ δ hδ
  refine ⟨ε, hε_pos, fun t he ht ↦ ?_⟩
  let y : Set.Icc ((N.embedV (N.src e)).2 : ℝ) ((N.embedV (N.dst e)).2 : ℝ) :=
    ⟨t, he.1.le, he.2.le⟩
  have hdist_y : dist y y₀ < ε := by
    change |t - z₀| < ε
    exact ht
  have hdist_g : |g y - α| < δ := by
    have h := hε_ball y hdist_y
    rwa [hg_star, Real.dist_eq] at h
  have hgy_bounds : α - δ < g y ∧ g y < α + δ := by
    rw [abs_lt] at hdist_g
    exact ⟨by linarith, by linarith⟩
  have hexp_gy : Circle.exp (g y) = Circle.exp (-θ) * crossPt N t ⟨e, he⟩ := by
    have hlin : g y = -θ + ψ ((edgeAxialHomeo N e).symm y) := by dsimp [g]; ring
    rw [hlin, Circle.exp_add, hψ_exp]
    rfl
  have harg_gy : crossArg N θ t ⟨e, he⟩ = g y := by
    change Complex.arg ((Circle.exp (-θ) * crossPt N t ⟨e, he⟩ : Circle) : ℂ) = g y
    rw [← hexp_gy]
    exact Circle.arg_exp (by linarith [hbnd.1, hgy_bounds.1])
      (by linarith [hbnd.2, hgy_bounds.2])
  rw [harg_gy]
  exact hgy_bounds

private theorem edgeAxialHomeo_symm_src (N : CylindricalNetwork) (e : N.E) :
    (edgeAxialHomeo N e).symm
        ⟨((N.embedV (N.src e)).2 : ℝ), le_rfl, (N.src_snd_lt_dst_snd e).le⟩ =
      ⟨0, le_rfl, zero_le_one⟩ := by
  apply (edgeAxialHomeo N e).injective
  rw [(edgeAxialHomeo N e).apply_symm_apply]
  ext
  change (((N.embedV (N.src e)).2 : ℝ)) = ((N.embedE e ⟨0, le_rfl, zero_le_one⟩).2 : ℝ)
  rw [N.embedE_zero e]

private theorem edgeAxialHomeo_symm_dst (N : CylindricalNetwork) (e : N.E) :
    (edgeAxialHomeo N e).symm
        ⟨((N.embedV (N.dst e)).2 : ℝ), (N.src_snd_lt_dst_snd e).le, le_rfl⟩ =
      ⟨1, zero_le_one, le_rfl⟩ := by
  apply (edgeAxialHomeo N e).injective
  rw [(edgeAxialHomeo N e).apply_symm_apply]
  ext
  change (((N.embedV (N.dst e)).2 : ℝ)) = ((N.embedE e ⟨1, zero_le_one, le_rfl⟩).2 : ℝ)
  rw [N.embedE_one e]

end UniformClustering

section LocalCriticalTransitions

theorem degree_pos_src (N : CylindricalNetwork) (e : N.E) :
    0 < N.degree (N.src e) := by
  rw [CylindricalNetwork.degree_def, CylindricalNetwork.outDegree_def]
  have hpos : 0 < (Finset.univ.filter fun e' : N.E ↦ N.src e' = N.src e).card :=
    Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩⟩
  omega

theorem degree_pos_dst (N : CylindricalNetwork) (e : N.E) :
    0 < N.degree (N.dst e) := by
  rw [CylindricalNetwork.degree_def, CylindricalNetwork.inDegree_def]
  have hpos : 0 < (Finset.univ.filter fun e' : N.E ↦ N.dst e' = N.dst e).card :=
    Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩⟩
  omega

/-- Every network with at least one edge has a non-isolated source and a non-isolated sink. -/
theorem exists_live_source_and_sink_of_edge (N : CylindricalNetwork) (e₀ : N.E) :
    (∃ u : N.V, N.IsSource u ∧ 0 < N.degree u) ∧
      (∃ w : N.V, N.IsSink w ∧ 0 < N.degree w) := by
  let S : Finset N.V := Finset.univ.filter fun v : N.V ↦ 0 < N.degree v
  have hsrc_mem : N.src e₀ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, degree_pos_src N e₀⟩
  have hdst_mem : N.dst e₀ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, degree_pos_dst N e₀⟩
  obtain ⟨u, hu_S, hu_min⟩ :=
    Finset.exists_min_image S (fun v : N.V ↦ ((N.embedV v).2 : ℝ)) ⟨N.src e₀, hsrc_mem⟩
  obtain ⟨w, hw_S, hw_max⟩ :=
    Finset.exists_max_image S (fun v : N.V ↦ ((N.embedV v).2 : ℝ)) ⟨N.dst e₀, hdst_mem⟩
  have hu_lt_b : ((N.embedV u).2 : ℝ) < N.b :=
    lt_of_le_of_lt (hu_min (N.src e₀) hsrc_mem)
      (lt_of_lt_of_le (N.src_snd_lt_dst_snd e₀) (N.embedV (N.dst e₀)).2.2.2)
  have hu_src : N.IsSource u := by
    by_contra hns
    have ha_lt : N.a < ((N.embedV u).2 : ℝ) :=
      lt_of_le_of_ne (N.embedV u).2.2.1 (Ne.symm hns)
    obtain ⟨e, he_dst⟩ := N.interior_in u ha_lt hu_lt_b
    have hlt := N.src_snd_lt_dst_snd e
    rw [he_dst] at hlt
    have he_S : N.src e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, degree_pos_src N e⟩
    linarith [hu_min (N.src e) he_S]
  have hw_gt_a : N.a < ((N.embedV w).2 : ℝ) :=
    lt_of_lt_of_le
      (lt_of_le_of_lt (N.embedV (N.src e₀)).2.2.1 (N.src_snd_lt_dst_snd e₀))
      (hw_max (N.dst e₀) hdst_mem)
  have hw_snk : N.IsSink w := by
    by_contra hnt
    have hlt_b : ((N.embedV w).2 : ℝ) < N.b :=
      lt_of_le_of_ne (N.embedV w).2.2.2 hnt
    obtain ⟨e, he_src⟩ := N.interior_out w hw_gt_a hlt_b
    have hlt := N.src_snd_lt_dst_snd e
    rw [he_src] at hlt
    have he_S : N.dst e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, degree_pos_dst N e⟩
    linarith [hw_max (N.dst e) he_S]
  exact ⟨⟨u, hu_src, (Finset.mem_filter.mp hu_S).2⟩,
    ⟨w, hw_snk, (Finset.mem_filter.mp hw_S).2⟩⟩

/-- **Source Transition (`z_* = N.a`)**: for a network without isolated sources (`0 < m`), there
exists `ε_a > 0` with `3 * ε_a ≤ z(v) - N.a` for all non-sources `v` and an angle `θ_a` such that
`sliceMatrix N srcs θ_a (N.a + ε_a)` is positively constructible from `I_m`. -/
private theorem exists_source_slice_posConstructible {m : ℕ} (hm : 0 < m)
    (N : CylindricalNetwork) (srcs : Fin m ↪ N.V) (θ_src : ℝ)
    (hsrc : ∀ i : Fin m, N.IsSource (srcs i))
    (hsrc_surj : ∀ v : N.V, N.IsSource v → v ∈ Set.range srcs)
    (hinc_s : ∀ i₁ i₂ : Fin m, i₁ < i₂ →
      Complex.arg ((Circle.exp (-θ_src) * (N.embedV (srcs i₁)).1 : Circle) : ℂ) <
        Complex.arg ((Circle.exp (-θ_src) * (N.embedV (srcs i₂)).1 : Circle) : ℂ))
    (hnoniso_src : ∀ i : Fin m, 0 < N.degree (srcs i)) :
    ∃ (θ_a ε_a : ℝ), 0 < ε_a ∧ N.a + 3 * ε_a ≤ N.b ∧
      (∀ v : N.V, ¬ N.IsSource v → N.a + 3 * ε_a ≤ ((N.embedV v).2 : ℝ)) ∧
      IsPosConstructibleFrom (sliceMatrix N srcs θ_a (N.a + ε_a))
        (1 : Matrix (Fin m) (Fin m) ℝ) := by
  obtain ⟨η_v, hη_v_pos, hη_v⟩ := exists_pos_forall_of_fintype
    (ι := { v : N.V // ¬ N.IsSource v })
    (P := fun v η ↦ N.a + 3 * η ≤ ((N.embedV v.1).2 : ℝ))
    (fun _ _ _ hle h ↦ by linarith)
    (fun v ↦ by
      have hgt : N.a < ((N.embedV v.1).2 : ℝ) :=
        lt_of_le_of_ne (N.embedV v.1).2.2.1 (Ne.symm v.2)
      exact ⟨(((N.embedV v.1).2 : ℝ) - N.a) / 3, by linarith, by linarith⟩)
  obtain ⟨θ_a, δ_a, hδ_a, hbnd_a, hsep_a⟩ :=
    exists_branch_free_shift hm (fun i : Fin m ↦ (N.embedV (srcs i)).1) θ_src hinc_s
  let α_a : Fin m → ℝ := fun i ↦
    Complex.arg ((Circle.exp (-θ_a) * (N.embedV (srcs i)).1 : Circle) : ℂ)
  let SrcE := { e : N.E // N.IsSource (N.src e) }
  have hex_idx : ∀ e : SrcE, ∃ i : Fin m, srcs i = N.src e.1 :=
    fun e ↦ hsrc_surj (N.src e.1) e.2
  let idxSrc : SrcE → Fin m := fun e ↦ (hex_idx e).choose
  have hidxSrc_eq : ∀ e : SrcE, srcs (idxSrc e) = N.src e.1 :=
    fun e ↦ (hex_idx e).choose_spec
  obtain ⟨ε_ang, hε_ang_pos, hε_ang⟩ := exists_pos_forall_of_fintype
    (ι := SrcE)
    (P := fun e ε ↦ ∀ (t : ℝ)
      (he : ((N.embedV (N.src e.1)).2 : ℝ) < t ∧ t < ((N.embedV (N.dst e.1)).2 : ℝ)),
      |t - N.a| < ε →
        α_a (idxSrc e) - δ_a < crossArg N θ_a t ⟨e.1, he⟩ ∧
          crossArg N θ_a t ⟨e.1, he⟩ < α_a (idxSrc e) + δ_a)
    (fun _ _ _ hle h t he ht ↦ h t he (lt_of_lt_of_le ht hle))
    (fun e ↦ by
      have hz_src : ((N.embedV (N.src e.1)).2 : ℝ) = N.a := e.2
      have hz₁ : ((N.embedV (N.src e.1)).2 : ℝ) ≤ N.a := hz_src.le
      have hz₂ : N.a ≤ ((N.embedV (N.dst e.1)).2 : ℝ) := by
        linarith [hz_src, N.src_snd_lt_dst_snd e.1]
      have hs_eq : (edgeAxialHomeo N e.1).symm ⟨N.a, hz₁, hz₂⟩ =
          ⟨0, le_rfl, zero_le_one⟩ := by
        have hsub : (⟨N.a, hz₁, hz₂⟩ :
            Set.Icc ((N.embedV (N.src e.1)).2 : ℝ) ((N.embedV (N.dst e.1)).2 : ℝ)) =
          ⟨((N.embedV (N.src e.1)).2 : ℝ), le_rfl, (N.src_snd_lt_dst_snd e.1).le⟩ := by
          ext; exact hz_src.symm
        rw [hsub, edgeAxialHomeo_symm_src]
      have hc_eq : (N.embedE e.1 ((edgeAxialHomeo N e.1).symm ⟨N.a, hz₁, hz₂⟩)).1 =
          (N.embedV (srcs (idxSrc e))).1 := by
        rw [hs_eq, N.embedE_zero e.1, hidxSrc_eq e]
      obtain ⟨ε, hε_pos, hε⟩ := exists_eps_edge_crossArg_near N e.1 N.a hz₁ hz₂ θ_a δ_a hδ_a
        (by dsimp only; rw [hc_eq]; exact hbnd_a (idxSrc e))
      refine ⟨ε, hε_pos, fun t he ht ↦ ?_⟩
      have h := hε t he ht
      rwa [hc_eq] at h)
  let ε_a : ℝ := min (min η_v ((N.b - N.a) / 3)) (ε_ang / 2)
  have hε_a_pos : 0 < ε_a := by
    dsimp [ε_a]
    refine lt_min (lt_min hη_v_pos ?_) (by linarith)
    linarith [N.hab]
  have hε_a_le_η : ε_a ≤ η_v := (min_le_left _ _).trans (min_le_left _ _)
  have hε_a_le_ba : N.a + 3 * ε_a ≤ N.b := by
    have h : ε_a ≤ (N.b - N.a) / 3 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hε_a_vert : ∀ v : N.V, ¬ N.IsSource v → N.a + 3 * ε_a ≤ ((N.embedV v).2 : ℝ) := by
    intro v hv
    have h := hη_v ⟨v, hv⟩
    linarith
  let t_a : ℝ := N.a + ε_a
  have hcross_src : ∀ e : CrossE N t_a, N.IsSource (N.src e.1) := by
    intro e
    by_contra hns
    have hge := hε_a_vert (N.src e.1) hns
    linarith [e.2.1]
  let grp : CrossE N t_a → Fin m := fun e ↦ idxSrc ⟨e.1, hcross_src e⟩
  have hclus : ∀ e : CrossE N t_a,
      α_a (grp e) - δ_a < crossArg N θ_a t_a e ∧
        crossArg N θ_a t_a e < α_a (grp e) + δ_a := by
    intro e
    have ht_lt : |t_a - N.a| < ε_ang := by
      have h : ε_a ≤ ε_ang / 2 := min_le_right _ _
      rw [show t_a - N.a = ε_a by dsimp [t_a]; ring, abs_of_pos hε_a_pos]
      linarith
    exact hε_ang ⟨e.1, hcross_src e⟩ t_a e.2 ht_lt
  obtain ⟨hlen_blk, hslice_eq⟩ :=
    sliceMatrix_eq_blocks_of_clusters N srcs θ_a t_a α_a δ_a hsep_a grp hclus
  let block : Fin m → List (Fin m → ℝ) := fun i ↦
    let S_i := { e : CrossE N t_a // grp e = i }
    let e_i := (Fintype.equivFin S_i).symm
    let ord_i := (Tuple.sort (fun j ↦ crossArg N θ_a t_a (e_i j).1)).trans e_i
    List.ofFn fun j : Fin (Fintype.card S_i) ↦ sliceCol N srcs (ord_i j).1.1
  let e_col : Fin m → (Fin m → ℝ) := fun i ↦ (1 : Matrix (Fin m) (Fin m) ℝ).col i
  have hsliceCol_src : ∀ (i : Fin m) (e : N.E), N.src e = srcs i →
      sliceCol N srcs e = (N.weight e : ℝ) • e_col i := by
    intro i e he_src
    ext r
    simp only [sliceCol_apply, he_src,
      boundaryMeasurement_source_eq_ite N (srcs r) (srcs i) (hsrc i),
      srcs.injective.eq_iff, Pi.smul_apply, smul_eq_mul, e_col, Matrix.col_apply, Matrix.one_apply]
    split_ifs <;> ring
  let pairs : List (List (Fin m → ℝ) × List (Fin m → ℝ)) :=
    List.ofFn fun i : Fin m ↦ ([e_col i], block i)
  have hpairs : ∀ p ∈ pairs, p.1 ≠ [] ∧
      (p.2 = p.1 ∨ ∃ ws : List ℝ, ws ≠ [] ∧ (∀ w ∈ ws, 0 < w) ∧ p.2 = ws.map (· • p.1.sum)) := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    refine ⟨List.cons_ne_nil _ _, Or.inr ?_⟩
    let S_i := { e : CrossE N t_a // grp e = i }
    let e_i := (Fintype.equivFin S_i).symm
    let ord_i := (Tuple.sort (fun j ↦ crossArg N θ_a t_a (e_i j).1)).trans e_i
    have hdeg_i : 0 < N.outDegree (srcs i) := by
      have hin0 : N.inDegree (srcs i) = 0 := by
        rw [CylindricalNetwork.inDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _; exact N.boundary_in (srcs i) (hsrc i) e
      have hd := hnoniso_src i
      rw [CylindricalNetwork.degree_def, hin0, zero_add] at hd
      exact hd
    obtain ⟨e₀, he₀_mem⟩ := Finset.card_pos.mp hdeg_i
    have he₀_src : N.src e₀ = srcs i := (Finset.mem_filter.mp he₀_mem).2
    have he₀_cross : ((N.embedV (N.src e₀)).2 : ℝ) < t_a ∧
        t_a < ((N.embedV (N.dst e₀)).2 : ℝ) := by
      have hs : ((N.embedV (N.src e₀)).2 : ℝ) = N.a := he₀_src ▸ hsrc i
      have hnd : ¬ N.IsSource (N.dst e₀) := fun hd ↦ N.boundary_in _ hd e₀ rfl
      have hd := hε_a_vert (N.dst e₀) hnd
      exact ⟨by dsimp [t_a]; linarith, by dsimp [t_a]; linarith⟩
    have he₀_grp : grp ⟨e₀, he₀_cross⟩ = i :=
      srcs.injective ((hidxSrc_eq ⟨e₀, he₀_src ▸ hsrc i⟩).trans he₀_src)
    have hSi_pos : 0 < Fintype.card S_i :=
      Fintype.card_pos_iff.mpr ⟨⟨⟨e₀, he₀_cross⟩, he₀_grp⟩⟩
    let ws : List ℝ := List.ofFn fun j : Fin (Fintype.card S_i) ↦ (N.weight (ord_i j).1.1 : ℝ)
    refine ⟨ws, List.ne_nil_of_length_pos (by dsimp [ws]; rw [List.length_ofFn]; exact hSi_pos),
      ?_, ?_⟩
    · intro w hw
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
      exact (N.weight _).2
    · change (List.ofFn fun j : Fin (Fintype.card S_i) ↦ sliceCol N srcs (ord_i j).1.1) =
        ws.map (· • [e_col i].sum)
      dsimp only [ws]
      rw [List.map_ofFn]
      congr 1
      ext j r
      have hj_src : N.src (ord_i j).1.1 = srcs i := by
        have hg : grp (ord_i j).1 = i := (ord_i j).2
        rw [← hidxSrc_eq ⟨(ord_i j).1.1, hcross_src (ord_i j).1⟩]
        exact congrArg srcs hg
      have hsum_single : ([e_col i] : List (Fin m → ℝ)).sum = e_col i := by simp
      simp only [Function.comp_apply, hsum_single, hsliceCol_src i (ord_i j).1.1 hj_src]
  have hrep := isPosConstructibleFrom_blockReplace pairs hpairs
  have hfst_eq : concatBlocks (pairs.map Prod.fst) = List.ofFn e_col := by
    have haux : ∀ (L : List (Fin m → ℝ)),
        concatBlocks (L.map fun x ↦ [x]) = L := by
      intro L
      induction L with
      | nil => rfl
      | cons x tl ih => simp [ih]
    have hmap : pairs.map Prod.fst = (List.ofFn e_col).map (fun x ↦ [x]) := by
      dsimp [pairs]; rw [List.map_ofFn, List.map_ofFn]; rfl
    rw [hmap, haux]
  have hsnd_eq : concatBlocks (pairs.map Prod.snd) = concatBlocks (List.ofFn block) := by
    have hmap : pairs.map Prod.snd = List.ofFn block := by
      dsimp [pairs]; rw [List.map_ofFn]; rfl
    rw [hmap]
  have hone_len : (List.ofFn e_col).length = m := List.length_ofFn
  have hone_mat : (ofColList (List.ofFn e_col)).submatrix id (finCongr hone_len.symm) =
      (1 : Matrix (Fin m) (Fin m) ℝ) := by
    ext r j
    simp only [Matrix.submatrix_apply, id_eq, finCongr_apply, ofColList_def, Matrix.of_apply,
      List.getElem_ofFn, e_col, Matrix.col_apply]
    exact congrArg ((1 : Matrix (Fin m) (Fin m) ℝ) r) (Fin.ext rfl)
  have hstep_fst : IsPosConstructibleFrom (ofColList (concatBlocks (pairs.map Prod.fst)))
      (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [← hone_mat]
    exact (isPosConstructibleFrom_ofColList_of_eq hfst_eq.symm).trans
      (isPosConstructibleFrom_submatrix_finCongr (ofColList (List.ofFn e_col)) hone_len.symm)
  have hstep_full : IsPosConstructibleFrom (sliceMatrix N srcs θ_a t_a)
      (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [hslice_eq]
    have hstep_snd : IsPosConstructibleFrom
        ((ofColList (concatBlocks (List.ofFn block))).submatrix id (finCongr hlen_blk.symm))
        (ofColList (concatBlocks (pairs.map Prod.snd))) :=
      (isPosConstructibleFrom_submatrix_finCongr_symm _ hlen_blk.symm).trans
        (isPosConstructibleFrom_ofColList_of_eq hsnd_eq)
    exact hstep_snd.trans (hrep.trans hstep_fst)
  exact ⟨θ_a, ε_a, hε_a_pos, hε_a_le_ba, hε_a_vert, hstep_full⟩

/-- **Sink Transition (`z_* = N.b`)**: for a network without isolated sinks (`0 < n`), there
exists `ε_b > 0` with `3 * ε_b ≤ N.b - z(v)` for all non-sinks `v` and an angle `θ_b` such that
`N.boundaryMatrix srcs snks` is positively constructible from
`sliceMatrix N srcs θ_b (N.b - ε_b)`. -/
private theorem exists_sink_slice_posConstructible {m n : ℕ} (hn : 0 < n)
    (N : CylindricalNetwork) (srcs : Fin m ↪ N.V) (snks : Fin n ↪ N.V) (θ_snk : ℝ)
    (hsrc : ∀ i : Fin m, N.IsSource (srcs i))
    (hsnk : ∀ j : Fin n, N.IsSink (snks j))
    (hsnk_surj : ∀ v : N.V, N.IsSink v → v ∈ Set.range snks)
    (hinc_t : ∀ j₁ j₂ : Fin n, j₁ < j₂ →
      Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks j₁)).1 : Circle) : ℂ) <
        Complex.arg ((Circle.exp (-θ_snk) * (N.embedV (snks j₂)).1 : Circle) : ℂ))
    (hnoniso_snk : ∀ j : Fin n, 0 < N.degree (snks j)) :
    ∃ (θ_b ε_b : ℝ), 0 < ε_b ∧ N.a ≤ N.b - 3 * ε_b ∧
      (∀ v : N.V, ¬ N.IsSink v → ((N.embedV v).2 : ℝ) ≤ N.b - 3 * ε_b) ∧
      IsPosConstructibleFrom (N.boundaryMatrix srcs snks)
        (sliceMatrix N srcs θ_b (N.b - ε_b)) := by
  obtain ⟨η_v, hη_v_pos, hη_v⟩ := exists_pos_forall_of_fintype
    (ι := { v : N.V // ¬ N.IsSink v })
    (P := fun v η ↦ ((N.embedV v.1).2 : ℝ) ≤ N.b - 3 * η)
    (fun _ _ _ hle h ↦ by linarith)
    (fun v ↦ by
      have hlt : ((N.embedV v.1).2 : ℝ) < N.b :=
        lt_of_le_of_ne (N.embedV v.1).2.2.2 v.2
      exact ⟨(N.b - ((N.embedV v.1).2 : ℝ)) / 3, by linarith, by linarith⟩)
  obtain ⟨θ_b, δ_b, hδ_b, hbnd_b, hsep_b⟩ :=
    exists_branch_free_shift hn (fun j : Fin n ↦ (N.embedV (snks j)).1) θ_snk hinc_t
  let α_b : Fin n → ℝ := fun j ↦
    Complex.arg ((Circle.exp (-θ_b) * (N.embedV (snks j)).1 : Circle) : ℂ)
  let SnkE := { e : N.E // N.IsSink (N.dst e) }
  have hex_idx : ∀ e : SnkE, ∃ j : Fin n, snks j = N.dst e.1 :=
    fun e ↦ hsnk_surj (N.dst e.1) e.2
  let idxSnk : SnkE → Fin n := fun e ↦ (hex_idx e).choose
  have hidxSnk_eq : ∀ e : SnkE, snks (idxSnk e) = N.dst e.1 :=
    fun e ↦ (hex_idx e).choose_spec
  obtain ⟨ε_ang, hε_ang_pos, hε_ang⟩ := exists_pos_forall_of_fintype
    (ι := SnkE)
    (P := fun e ε ↦ ∀ (t : ℝ)
      (he : ((N.embedV (N.src e.1)).2 : ℝ) < t ∧ t < ((N.embedV (N.dst e.1)).2 : ℝ)),
      |t - N.b| < ε →
        α_b (idxSnk e) - δ_b < crossArg N θ_b t ⟨e.1, he⟩ ∧
          crossArg N θ_b t ⟨e.1, he⟩ < α_b (idxSnk e) + δ_b)
    (fun _ _ _ hle h t he ht ↦ h t he (lt_of_lt_of_le ht hle))
    (fun e ↦ by
      have hz_dst : ((N.embedV (N.dst e.1)).2 : ℝ) = N.b := e.2
      have hz₁ : ((N.embedV (N.src e.1)).2 : ℝ) ≤ N.b := by
        linarith [hz_dst, N.src_snd_lt_dst_snd e.1]
      have hz₂ : N.b ≤ ((N.embedV (N.dst e.1)).2 : ℝ) := hz_dst.symm.le
      have hs_eq : (edgeAxialHomeo N e.1).symm ⟨N.b, hz₁, hz₂⟩ =
          ⟨1, zero_le_one, le_rfl⟩ := by
        have hsub : (⟨N.b, hz₁, hz₂⟩ :
            Set.Icc ((N.embedV (N.src e.1)).2 : ℝ) ((N.embedV (N.dst e.1)).2 : ℝ)) =
          ⟨((N.embedV (N.dst e.1)).2 : ℝ), (N.src_snd_lt_dst_snd e.1).le, le_rfl⟩ := by
          ext; exact hz_dst.symm
        rw [hsub, edgeAxialHomeo_symm_dst]
      have hc_eq : (N.embedE e.1 ((edgeAxialHomeo N e.1).symm ⟨N.b, hz₁, hz₂⟩)).1 =
          (N.embedV (snks (idxSnk e))).1 := by
        rw [hs_eq, N.embedE_one e.1, hidxSnk_eq e]
      obtain ⟨ε, hε_pos, hε⟩ := exists_eps_edge_crossArg_near N e.1 N.b hz₁ hz₂ θ_b δ_b hδ_b
        (by dsimp only; rw [hc_eq]; exact hbnd_b (idxSnk e))
      refine ⟨ε, hε_pos, fun t he ht ↦ ?_⟩
      have h := hε t he ht
      rwa [hc_eq] at h)
  let ε_b : ℝ := min (min η_v ((N.b - N.a) / 3)) (ε_ang / 2)
  have hε_b_pos : 0 < ε_b := by
    dsimp [ε_b]
    refine lt_min (lt_min hη_v_pos ?_) (by linarith)
    linarith [N.hab]
  have hε_b_le_η : ε_b ≤ η_v := (min_le_left _ _).trans (min_le_left _ _)
  have hε_b_ge_a : N.a ≤ N.b - 3 * ε_b := by
    have h : ε_b ≤ (N.b - N.a) / 3 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hε_b_vert : ∀ v : N.V, ¬ N.IsSink v → ((N.embedV v).2 : ℝ) ≤ N.b - 3 * ε_b := by
    intro v hv
    have h := hη_v ⟨v, hv⟩
    linarith
  let t_b : ℝ := N.b - ε_b
  have hcross_snk : ∀ e : CrossE N t_b, N.IsSink (N.dst e.1) := by
    intro e
    by_contra hnt
    have hle := hε_b_vert (N.dst e.1) hnt
    linarith [e.2.2]
  let grp : CrossE N t_b → Fin n := fun e ↦ idxSnk ⟨e.1, hcross_snk e⟩
  have hclus : ∀ e : CrossE N t_b,
      α_b (grp e) - δ_b < crossArg N θ_b t_b e ∧
        crossArg N θ_b t_b e < α_b (grp e) + δ_b := by
    intro e
    have ht_lt : |t_b - N.b| < ε_ang := by
      have h : ε_b ≤ ε_ang / 2 := min_le_right _ _
      rw [show t_b - N.b = -ε_b by dsimp [t_b]; ring, abs_neg, abs_of_pos hε_b_pos]
      linarith
    exact hε_ang ⟨e.1, hcross_snk e⟩ t_b e.2 ht_lt
  obtain ⟨hlen_blk, hslice_eq⟩ :=
    sliceMatrix_eq_blocks_of_clusters N srcs θ_b t_b α_b δ_b hsep_b grp hclus
  let block : Fin n → List (Fin m → ℝ) := fun j ↦
    let S_j := { e : CrossE N t_b // grp e = j }
    let e_j := (Fintype.equivFin S_j).symm
    let ord_j := (Tuple.sort (fun q ↦ crossArg N θ_b t_b (e_j q).1)).trans e_j
    List.ofFn fun q : Fin (Fintype.card S_j) ↦ sliceCol N srcs (ord_j q).1.1
  let m_col : Fin n → (Fin m → ℝ) := fun j ↦ (N.boundaryMatrix srcs snks).col j
  let pairs : List (List (Fin m → ℝ) × List (Fin m → ℝ)) :=
    List.ofFn fun j : Fin n ↦ (block j, [m_col j])
  have hpairs : ∀ p ∈ pairs, p.1 ≠ [] ∧
      (p.2 = p.1 ∨ ∃ ws : List ℝ, ws ≠ [] ∧ (∀ w ∈ ws, 0 < w) ∧ p.2 = ws.map (· • p.1.sum)) := by
    intro p hp
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
    let S_j := { e : CrossE N t_b // grp e = j }
    let e_j := (Fintype.equivFin S_j).symm
    let ord_j := (Tuple.sort (fun q ↦ crossArg N θ_b t_b (e_j q).1)).trans e_j
    have hdeg_j : 0 < N.inDegree (snks j) := by
      have hout0 : N.outDegree (snks j) = 0 := by
        rw [CylindricalNetwork.outDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro e _; exact N.boundary_out (snks j) (hsnk j) e
      have hd := hnoniso_snk j
      rw [CylindricalNetwork.degree_def, hout0, add_zero] at hd
      exact hd
    let heqv_in : S_j ≃ { e : N.E // N.dst e = snks j } :=
      { toFun := fun x ↦ ⟨x.1.1, by
          have hg : grp x.1 = j := x.2
          rw [← hidxSnk_eq ⟨x.1.1, hcross_snk x.1⟩]
          exact congrArg snks hg⟩
        invFun := fun y ↦
          have hns_src : ¬ N.IsSink (N.src y.1) := fun hs ↦ N.boundary_out _ hs y.1 rfl
          have hle_src := hε_b_vert (N.src y.1) hns_src
          have hdst_b : N.IsSink (N.dst y.1) := by rw [y.2]; exact hsnk j
          have hdst_eq : ((N.embedV (N.dst y.1)).2 : ℝ) = N.b := hdst_b
          have hcr : ((N.embedV (N.src y.1)).2 : ℝ) < t_b ∧
              t_b < ((N.embedV (N.dst y.1)).2 : ℝ) :=
            ⟨by dsimp [t_b]; linarith, by dsimp [t_b]; linarith⟩
          ⟨⟨y.1, hcr⟩, snks.injective ((hidxSnk_eq ⟨y.1, hdst_b⟩).trans y.2)⟩
        left_inv := fun x ↦ by ext; rfl
        right_inv := fun y ↦ by ext; rfl }
    obtain ⟨e₀, he₀_mem⟩ := Finset.card_pos.mp hdeg_j
    have he₀_dst : N.dst e₀ = snks j := (Finset.mem_filter.mp he₀_mem).2
    have hSj_pos : 0 < Fintype.card S_j :=
      Fintype.card_pos_iff.mpr ⟨heqv_in.symm ⟨e₀, he₀_dst⟩⟩
    have hblk_ne : block j ≠ [] :=
      List.ne_nil_of_length_pos (by dsimp [block]; rw [List.length_ofFn]; exact hSj_pos)
    have hnot_src : ¬ N.IsSource (snks j) := by
      intro hs
      have hb : ((N.embedV (snks j)).2 : ℝ) = N.b := hsnk j
      have ha : ((N.embedV (snks j)).2 : ℝ) = N.a := hs
      exact N.hab.ne (ha.symm.trans hb)
    have hsum_j : (block j).sum = m_col j := by
      have hs := sliceCol_sum_of_equiv_inEdges N srcs hsrc (snks j) hnot_src heqv_in ord_j
      have hblk_eq : block j = List.ofFn fun q ↦ sliceCol N srcs (heqv_in (ord_j q)).1 := rfl
      ext r
      rw [hblk_eq]
      dsimp only [m_col]
      rw [Matrix.col_apply, CylindricalNetwork.boundaryMatrix_apply]
      exact congrFun hs r
    refine ⟨hblk_ne, Or.inr ⟨[1], List.cons_ne_nil _ _, ?_, ?_⟩⟩
    · intro w hw
      simp only [List.mem_singleton] at hw
      subst hw; exact zero_lt_one
    · simp [hsum_j]
  have hrep := isPosConstructibleFrom_blockReplace pairs hpairs
  have hfst_eq : concatBlocks (pairs.map Prod.fst) = concatBlocks (List.ofFn block) := by
    have hmap : pairs.map Prod.fst = List.ofFn block := by
      dsimp [pairs]; rw [List.map_ofFn]; rfl
    rw [hmap]
  have hsnd_eq : concatBlocks (pairs.map Prod.snd) = List.ofFn m_col := by
    have haux : ∀ (L : List (Fin m → ℝ)),
        concatBlocks (L.map fun x ↦ [x]) = L := by
      intro L
      induction L with
      | nil => rfl
      | cons x tl ih => simp [ih]
    have hmap : pairs.map Prod.snd = (List.ofFn m_col).map (fun x ↦ [x]) := by
      dsimp [pairs]; rw [List.map_ofFn, List.map_ofFn]; rfl
    rw [hmap, haux]
  have hm_len : (List.ofFn m_col).length = n := List.length_ofFn
  have hm_mat : (ofColList (List.ofFn m_col)).submatrix id (finCongr hm_len.symm) =
      N.boundaryMatrix srcs snks := by
    ext r j
    simp only [Matrix.submatrix_apply, id_eq, finCongr_apply, ofColList_def, Matrix.of_apply,
      Fin.val_cast, List.getElem_ofFn, Fin.eta, m_col, Matrix.col_apply]
  have hstep_snd : IsPosConstructibleFrom (N.boundaryMatrix srcs snks)
      (ofColList (concatBlocks (pairs.map Prod.snd))) := by
    rw [← hm_mat]
    exact (isPosConstructibleFrom_submatrix_finCongr_symm _ hm_len.symm).trans
      (isPosConstructibleFrom_ofColList_of_eq hsnd_eq)
  have hstep_full : IsPosConstructibleFrom (N.boundaryMatrix srcs snks)
      (sliceMatrix N srcs θ_b t_b) := by
    rw [hslice_eq]
    have hstep_fst : IsPosConstructibleFrom (ofColList (concatBlocks (pairs.map Prod.fst)))
        ((ofColList (concatBlocks (List.ofFn block))).submatrix id (finCongr hlen_blk.symm)) :=
      (isPosConstructibleFrom_ofColList_of_eq hfst_eq.symm).trans
        (isPosConstructibleFrom_submatrix_finCongr _ hlen_blk.symm)
    exact hstep_snd.trans (hrep.trans hstep_fst)
  exact ⟨θ_b, ε_b, hε_b_pos, hε_b_ge_a, hε_b_vert, hstep_full⟩

/-- **Interior Critical-Height Transition (`z₀ ∈ (N.a, N.b)`)**: at any height `z₀ ∈ (N.a, N.b)`
containing at least one interior vertex, there exist `θ₀` and `ε₀ > 0` with
`3 * ε₀ ≤ |z(v) - z₀|` for all vertices with `z(v) ≠ z₀`, `N.a + 3 * ε₀ ≤ z₀`,
`z₀ + 3 * ε₀ ≤ N.b`, such that `sliceMatrix N srcs θ₀ (z₀ + ε₀)` is positively constructible
from `sliceMatrix N srcs θ₀ (z₀ - ε₀)`. -/
private theorem exists_interior_slice_posConstructible {m : ℕ}
    (N : CylindricalNetwork) (srcs : Fin m ↪ N.V)
    (hsrc : ∀ i : Fin m, N.IsSource (srcs i))
    (z₀ : ℝ) (hza : N.a < z₀) (hzb : z₀ < N.b)
    (hvert_ne : ∃ v₀ : N.V, ((N.embedV v₀).2 : ℝ) = z₀) :
    ∃ (θ₀ ε₀ : ℝ), 0 < ε₀ ∧ N.a + 3 * ε₀ ≤ z₀ ∧ z₀ + 3 * ε₀ ≤ N.b ∧
      (∀ v : N.V, ((N.embedV v).2 : ℝ) ≠ z₀ →
        3 * ε₀ ≤ |((N.embedV v).2 : ℝ) - z₀|) ∧
      IsPosConstructibleFrom (sliceMatrix N srcs θ₀ (z₀ + ε₀))
        (sliceMatrix N srcs θ₀ (z₀ - ε₀)) := by
  obtain ⟨η_sep, hη_sep_pos, hη_sep⟩ := exists_pos_forall_of_fintype
    (ι := { v : N.V // ((N.embedV v).2 : ℝ) ≠ z₀ })
    (P := fun v η ↦ 3 * η ≤ |((N.embedV v.1).2 : ℝ) - z₀|)
    (fun _ _ _ hle h ↦ by linarith)
    (fun v ↦ by
      have hpos : 0 < |((N.embedV v.1).2 : ℝ) - z₀| := abs_pos.mpr (sub_ne_zero.mpr v.2)
      exact ⟨|((N.embedV v.1).2 : ℝ) - z₀| / 3, by linarith, by linarith⟩)
  let VertAt := { v : N.V // ((N.embedV v).2 : ℝ) = z₀ }
  let Item := VertAt ⊕ CrossE N z₀
  let itemPt : Item → Circle := fun x ↦
    match x with
    | Sum.inl v => (N.embedV v.1).1
    | Sum.inr e => crossPt N z₀ e
  have hitemPt_inj : Function.Injective itemPt := by
    intro x₁ x₂ heq
    rcases x₁ with v₁ | e₁ <;> rcases x₂ with v₂ | e₂
    · have hz : (N.embedV v₁.1).2 = (N.embedV v₂.1).2 := Subtype.ext (v₁.2.trans v₂.2.symm)
      exact congrArg Sum.inl (Subtype.ext (N.embedV.injective (Prod.ext heq hz)))
    · exfalso
      dsimp only [itemPt] at heq; rw [crossPt_def] at heq
      have hb := edgeAxialHomeo_symm_mem_Ioo N e₂.1 ⟨z₀, e₂.2.1.le, e₂.2.2.le⟩ e₂.2.1 e₂.2.2
      have hz : (N.embedE e₂.1 (sCross N z₀ e₂)).2 = (N.embedV v₁.1).2 := by
        ext
        rw [sCross_def, edgeAxialHomeo_symm_snd, v₁.2]
      exact N.embedE_interior e₂.1 (sCross N z₀ e₂) hb.1 hb.2
        ⟨v₁.1, (Prod.ext heq.symm hz).symm⟩
    · exfalso
      dsimp only [itemPt] at heq; rw [crossPt_def] at heq
      have hb := edgeAxialHomeo_symm_mem_Ioo N e₁.1 ⟨z₀, e₁.2.1.le, e₁.2.2.le⟩ e₁.2.1 e₁.2.2
      have hz : (N.embedE e₁.1 (sCross N z₀ e₁)).2 = (N.embedV v₂.1).2 := by
        ext
        rw [sCross_def, edgeAxialHomeo_symm_snd, v₂.2]
      exact N.embedE_interior e₁.1 (sCross N z₀ e₁) hb.1 hb.2
        ⟨v₂.1, (Prod.ext heq hz).symm⟩
    · exact congrArg Sum.inr (crossPt_injective N z₀ heq)
  let L := Fintype.card Item
  have hL_pos : 0 < L := by
    obtain ⟨v₀, hv₀⟩ := hvert_ne
    exact Fintype.card_pos_iff.mpr ⟨Sum.inl ⟨v₀, hv₀⟩⟩
  let eqv0 : Fin L ≃ Item := (Fintype.equivFin Item).symm
  obtain ⟨σ, θ₀, δ₀, hδ₀, hbnd₀, hsep₀⟩ :=
    exists_branch_free_order hL_pos (itemPt ∘ eqv0) (hitemPt_inj.comp eqv0.injective)
  let ordItem : Fin L ≃ Item := σ.trans eqv0
  let α : Fin L → ℝ := fun a ↦
    Complex.arg ((Circle.exp (-θ₀) * itemPt (ordItem a) : Circle) : ℂ)
  let SpanE := { e : N.E // ((N.embedV (N.src e)).2 : ℝ) ≤ z₀ ∧
    z₀ ≤ ((N.embedV (N.dst e)).2 : ℝ) }
  let spanItem : SpanE → Item := fun e ↦
    if hs : ((N.embedV (N.src e.1)).2 : ℝ) = z₀ then
      Sum.inl ⟨N.src e.1, hs⟩
    else if hd : ((N.embedV (N.dst e.1)).2 : ℝ) = z₀ then
      Sum.inl ⟨N.dst e.1, hd⟩
    else
      Sum.inr ⟨e.1, lt_of_le_of_ne e.2.1 hs, lt_of_le_of_ne e.2.2 (Ne.symm hd)⟩
  have hspan_pt : ∀ e : SpanE,
      (N.embedE e.1 ((edgeAxialHomeo N e.1).symm ⟨z₀, e.2.1, e.2.2⟩)).1 =
        itemPt (spanItem e) := by
    intro e
    dsimp only [spanItem]
    split_ifs with hs hd
    · have hsub : (⟨z₀, e.2.1, e.2.2⟩ :
          Set.Icc ((N.embedV (N.src e.1)).2 : ℝ) ((N.embedV (N.dst e.1)).2 : ℝ)) =
        ⟨((N.embedV (N.src e.1)).2 : ℝ), le_rfl, (N.src_snd_lt_dst_snd e.1).le⟩ := by
        ext; exact hs.symm
      rw [hsub, edgeAxialHomeo_symm_src, N.embedE_zero e.1]
    · have hsub : (⟨z₀, e.2.1, e.2.2⟩ :
          Set.Icc ((N.embedV (N.src e.1)).2 : ℝ) ((N.embedV (N.dst e.1)).2 : ℝ)) =
        ⟨((N.embedV (N.dst e.1)).2 : ℝ), (N.src_snd_lt_dst_snd e.1).le, le_rfl⟩ := by
        ext; exact hd.symm
      rw [hsub, edgeAxialHomeo_symm_dst, N.embedE_one e.1]
    · rfl
  obtain ⟨ε_ang, hε_ang_pos, hε_ang⟩ := exists_pos_forall_of_fintype
    (ι := SpanE)
    (P := fun e ε ↦ ∀ (t : ℝ)
      (he : ((N.embedV (N.src e.1)).2 : ℝ) < t ∧ t < ((N.embedV (N.dst e.1)).2 : ℝ)),
      |t - z₀| < ε →
        α (ordItem.symm (spanItem e)) - δ₀ < crossArg N θ₀ t ⟨e.1, he⟩ ∧
          crossArg N θ₀ t ⟨e.1, he⟩ < α (ordItem.symm (spanItem e)) + δ₀)
    (fun _ _ _ hle h t he ht ↦ h t he (lt_of_lt_of_le ht hle))
    (fun e ↦ by
      have hc_eq : (N.embedE e.1 ((edgeAxialHomeo N e.1).symm ⟨z₀, e.2.1, e.2.2⟩)).1 =
          itemPt (ordItem (ordItem.symm (spanItem e))) := by
        rw [ordItem.apply_symm_apply, hspan_pt e]
      obtain ⟨ε, hε_pos, hε⟩ := exists_eps_edge_crossArg_near N e.1 z₀ e.2.1 e.2.2 θ₀ δ₀ hδ₀
        (by dsimp only; rw [hc_eq]; exact hbnd₀ (ordItem.symm (spanItem e)))
      refine ⟨ε, hε_pos, fun t he ht ↦ ?_⟩
      have h := hε t he ht
      rwa [hc_eq] at h)
  let ε₀ : ℝ := min (min η_sep (min ((z₀ - N.a) / 3) ((N.b - z₀) / 3))) (ε_ang / 2)
  have hε₀_pos : 0 < ε₀ := by
    dsimp [ε₀]
    refine lt_min (lt_min hη_sep_pos (lt_min (by linarith) (by linarith))) (by linarith)
  have hε_le_sep : ε₀ ≤ η_sep := (min_le_left _ _).trans (min_le_left _ _)
  have hε_za : N.a + 3 * ε₀ ≤ z₀ := by
    have h : ε₀ ≤ (z₀ - N.a) / 3 :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith
  have hε_zb : z₀ + 3 * ε₀ ≤ N.b := by
    have h : ε₀ ≤ (N.b - z₀) / 3 :=
      ((min_le_left _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith
  have hε_vert : ∀ v : N.V, ((N.embedV v).2 : ℝ) ≠ z₀ →
      3 * ε₀ ≤ |((N.embedV v).2 : ℝ) - z₀| := by
    intro v hv
    have h := hη_sep ⟨v, hv⟩
    linarith
  let t_m : ℝ := z₀ - ε₀
  let t_p : ℝ := z₀ + ε₀
  have hm_span : ∀ e : CrossE N t_m,
      ((N.embedV (N.src e.1)).2 : ℝ) < z₀ ∧ z₀ ≤ ((N.embedV (N.dst e.1)).2 : ℝ) := by
    intro e
    refine ⟨by dsimp [t_m] at e; linarith [e.2.1], ?_⟩
    by_contra hlt
    push Not at hlt
    have hsep_v := hε_vert (N.dst e.1) hlt.ne
    rw [abs_of_neg (by linarith)] at hsep_v
    have h2 := e.2.2
    dsimp [t_m] at h2
    linarith
  have hp_span : ∀ e : CrossE N t_p,
      ((N.embedV (N.src e.1)).2 : ℝ) ≤ z₀ ∧ z₀ < ((N.embedV (N.dst e.1)).2 : ℝ) := by
    intro e
    refine ⟨?_, by dsimp [t_p] at e; linarith [e.2.2]⟩
    by_contra hgt
    push Not at hgt
    have hsep_v := hε_vert (N.src e.1) hgt.ne'
    rw [abs_of_pos (by linarith)] at hsep_v
    have h1 := e.2.1
    dsimp [t_p] at h1
    linarith
  let grp_m : CrossE N t_m → Fin L := fun e ↦
    ordItem.symm (spanItem ⟨e.1, (hm_span e).1.le, (hm_span e).2⟩)
  let grp_p : CrossE N t_p → Fin L := fun e ↦
    ordItem.symm (spanItem ⟨e.1, (hp_span e).1, (hp_span e).2.le⟩)
  have hclus_m : ∀ e : CrossE N t_m,
      α (grp_m e) - δ₀ < crossArg N θ₀ t_m e ∧
        crossArg N θ₀ t_m e < α (grp_m e) + δ₀ := by
    intro e
    have ht_lt : |t_m - z₀| < ε_ang := by
      have h : ε₀ ≤ ε_ang / 2 := min_le_right _ _
      rw [show t_m - z₀ = -ε₀ by dsimp [t_m]; ring, abs_neg, abs_of_pos hε₀_pos]
      linarith
    exact hε_ang ⟨e.1, (hm_span e).1.le, (hm_span e).2⟩ t_m e.2 ht_lt
  have hclus_p : ∀ e : CrossE N t_p,
      α (grp_p e) - δ₀ < crossArg N θ₀ t_p e ∧
        crossArg N θ₀ t_p e < α (grp_p e) + δ₀ := by
    intro e
    have ht_lt : |t_p - z₀| < ε_ang := by
      have h : ε₀ ≤ ε_ang / 2 := min_le_right _ _
      rw [show t_p - z₀ = ε₀ by dsimp [t_p]; ring, abs_of_pos hε₀_pos]
      linarith
    exact hε_ang ⟨e.1, (hp_span e).1, (hp_span e).2.le⟩ t_p e.2 ht_lt
  obtain ⟨hlen_m, hslice_m⟩ :=
    sliceMatrix_eq_blocks_of_clusters N srcs θ₀ t_m α δ₀ hsep₀ grp_m hclus_m
  obtain ⟨hlen_p, hslice_p⟩ :=
    sliceMatrix_eq_blocks_of_clusters N srcs θ₀ t_p α δ₀ hsep₀ grp_p hclus_p
  let block_m : Fin L → List (Fin m → ℝ) := fun a ↦
    let S_a := { e : CrossE N t_m // grp_m e = a }
    let e_a := (Fintype.equivFin S_a).symm
    let ord_a := (Tuple.sort (fun j ↦ crossArg N θ₀ t_m (e_a j).1)).trans e_a
    List.ofFn fun j : Fin (Fintype.card S_a) ↦ sliceCol N srcs (ord_a j).1.1
  let block_p : Fin L → List (Fin m → ℝ) := fun a ↦
    let S_a := { e : CrossE N t_p // grp_p e = a }
    let e_a := (Fintype.equivFin S_a).symm
    let ord_a := (Tuple.sort (fun j ↦ crossArg N θ₀ t_p (e_a j).1)).trans e_a
    List.ofFn fun j : Fin (Fintype.card S_a) ↦ sliceCol N srcs (ord_a j).1.1
  let pairs : List (List (Fin m → ℝ) × List (Fin m → ℝ)) :=
    List.ofFn fun a : Fin L ↦ (block_m a, block_p a)
  have hpairs : ∀ p ∈ pairs, p.1 ≠ [] ∧
      (p.2 = p.1 ∨ ∃ ws : List ℝ, ws ≠ [] ∧ (∀ w ∈ ws, 0 < w) ∧ p.2 = ws.map (· • p.1.sum)) := by
    intro p hp
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hp
    rcases hitem : ordItem a with vp | ep
    · -- Interior vertex `vp` at height `z₀`
      let S_m := { e : CrossE N t_m // grp_m e = a }
      let e_m := (Fintype.equivFin S_m).symm
      let ord_m := (Tuple.sort (fun j ↦ crossArg N θ₀ t_m (e_m j).1)).trans e_m
      let S_p := { e : CrossE N t_p // grp_p e = a }
      let e_p := (Fintype.equivFin S_p).symm
      let ord_p := (Tuple.sort (fun j ↦ crossArg N θ₀ t_p (e_p j).1)).trans e_p
      let heqv_m : S_m ≃ { e : N.E // N.dst e = vp.1 } :=
        { toFun := fun x ↦ ⟨x.1.1, by
            have hg : spanItem ⟨x.1.1, (hm_span x.1).1.le, (hm_span x.1).2⟩ = Sum.inl vp :=
              calc spanItem ⟨x.1.1, (hm_span x.1).1.le, (hm_span x.1).2⟩
                  = ordItem (grp_m x.1) := (ordItem.apply_symm_apply _).symm
                _ = ordItem a := congrArg ordItem x.2
                _ = Sum.inl vp := hitem
            have hns : ((N.embedV (N.src x.1.1)).2 : ℝ) ≠ z₀ := (hm_span x.1).1.ne
            dsimp [spanItem] at hg
            rw [dite_eq_right hns] at hg
            by_cases hd : ((N.embedV (N.dst x.1.1)).2 : ℝ) = z₀
            · rw [dite_eq_left hd] at hg
              exact congrArg Subtype.val (Sum.inl.inj hg)
            · rw [dite_eq_right hd] at hg
              nomatch hg⟩
          invFun := fun y ↦
            have hdst_z : ((N.embedV (N.dst y.1)).2 : ℝ) = z₀ := by rw [y.2]; exact vp.2
            have hsrc_lt_z : ((N.embedV (N.src y.1)).2 : ℝ) < z₀ := by
              linarith [hdst_z, N.src_snd_lt_dst_snd y.1]
            have hsep_src := hε_vert (N.src y.1) hsrc_lt_z.ne
            have hcr : ((N.embedV (N.src y.1)).2 : ℝ) < t_m ∧
                t_m < ((N.embedV (N.dst y.1)).2 : ℝ) := by
              rw [abs_of_neg (by linarith)] at hsep_src
              exact ⟨by dsimp [t_m]; linarith, by dsimp [t_m]; linarith⟩
            ⟨⟨y.1, hcr⟩, by
              apply ordItem.injective
              rw [ordItem.apply_symm_apply, hitem]
              dsimp [spanItem]
              rw [dite_eq_right hsrc_lt_z.ne, dite_eq_left hdst_z]
              exact congrArg Sum.inl (Subtype.ext y.2)⟩
          left_inv := fun x ↦ by ext; rfl
          right_inv := fun y ↦ by ext; rfl }
      let heqv_p : S_p ≃ { e : N.E // N.src e = vp.1 } :=
        { toFun := fun x ↦ ⟨x.1.1, by
            have hg : spanItem ⟨x.1.1, (hp_span x.1).1, (hp_span x.1).2.le⟩ = Sum.inl vp :=
              calc spanItem ⟨x.1.1, (hp_span x.1).1, (hp_span x.1).2.le⟩
                  = ordItem (grp_p x.1) := (ordItem.apply_symm_apply _).symm
                _ = ordItem a := congrArg ordItem x.2
                _ = Sum.inl vp := hitem
            have hnd : ((N.embedV (N.dst x.1.1)).2 : ℝ) ≠ z₀ := (hp_span x.1).2.ne'
            dsimp [spanItem] at hg
            by_cases hs : ((N.embedV (N.src x.1.1)).2 : ℝ) = z₀
            · rw [dite_eq_left hs] at hg
              exact congrArg Subtype.val (Sum.inl.inj hg)
            · rw [dite_eq_right hs, dite_eq_right hnd] at hg
              nomatch hg⟩
          invFun := fun y ↦
            have hsrc_z : ((N.embedV (N.src y.1)).2 : ℝ) = z₀ := by rw [y.2]; exact vp.2
            have hdst_gt_z : z₀ < ((N.embedV (N.dst y.1)).2 : ℝ) := by
              linarith [hsrc_z, N.src_snd_lt_dst_snd y.1]
            have hsep_dst := hε_vert (N.dst y.1) hdst_gt_z.ne'
            have hcr : ((N.embedV (N.src y.1)).2 : ℝ) < t_p ∧
                t_p < ((N.embedV (N.dst y.1)).2 : ℝ) := by
              rw [abs_of_pos (by linarith)] at hsep_dst
              exact ⟨by dsimp [t_p]; linarith, by dsimp [t_p]; linarith⟩
            ⟨⟨y.1, hcr⟩, by
              apply ordItem.injective
              rw [ordItem.apply_symm_apply, hitem]
              dsimp [spanItem]
              rw [dite_eq_left hsrc_z]
              exact congrArg Sum.inl (Subtype.ext y.2)⟩
          left_inv := fun x ↦ by ext; rfl
          right_inv := fun y ↦ by ext; rfl }
      obtain ⟨e_in, he_in⟩ := N.interior_in vp.1 (by linarith [vp.2]) (by linarith [vp.2])
      obtain ⟨e_out, he_out⟩ := N.interior_out vp.1 (by linarith [vp.2]) (by linarith [vp.2])
      have hSm_pos : 0 < Fintype.card S_m :=
        Fintype.card_pos_iff.mpr ⟨heqv_m.symm ⟨e_in, he_in⟩⟩
      have hSp_pos : 0 < Fintype.card S_p :=
        Fintype.card_pos_iff.mpr ⟨heqv_p.symm ⟨e_out, he_out⟩⟩
      have hbm_ne : block_m a ≠ [] :=
        List.ne_nil_of_length_pos (by dsimp [block_m]; rw [List.length_ofFn]; exact hSm_pos)
      have hvp_not_src : ¬ N.IsSource vp.1 := by
        intro hs; exact hza.ne (hs.symm.trans vp.2)
      have hsum_vp : (block_m a).sum = fun r : Fin m ↦ N.boundaryMeasurement (srcs r) vp.1 := by
        have hbm_eq : block_m a = List.ofFn fun q ↦ sliceCol N srcs (heqv_m (ord_m q)).1 := rfl
        rw [hbm_eq]
        exact sliceCol_sum_of_equiv_inEdges N srcs hsrc vp.1 hvp_not_src heqv_m ord_m
      let ws : List ℝ := List.ofFn fun j : Fin (Fintype.card S_p) ↦ (N.weight (ord_p j).1.1 : ℝ)
      refine ⟨hbm_ne, Or.inr ⟨ws, List.ne_nil_of_length_pos
        (by dsimp [ws]; rw [List.length_ofFn]; exact hSp_pos), ?_, ?_⟩⟩
      · intro w hw
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
        exact (N.weight _).2
      · change (List.ofFn fun j : Fin (Fintype.card S_p) ↦ sliceCol N srcs (ord_p j).1.1) =
          ws.map (· • (block_m a).sum)
        dsimp only [ws]
        rw [List.map_ofFn]
        congr 1
        ext j r
        have hj_src : N.src (ord_p j).1.1 = vp.1 := (heqv_p (ord_p j)).2
        simp only [Function.comp_apply, hsum_vp, Pi.smul_apply, smul_eq_mul, sliceCol_apply,
          hj_src, mul_comm]
    · -- Passing edge `ep : CrossE N z₀`
      let S_m := { e : CrossE N t_m // grp_m e = a }
      let S_p := { e : CrossE N t_p // grp_p e = a }
      have hcr_m : ((N.embedV (N.src ep.1)).2 : ℝ) < t_m ∧
          t_m < ((N.embedV (N.dst ep.1)).2 : ℝ) := by
        have hs_sep := hε_vert (N.src ep.1) ep.2.1.ne
        rw [abs_of_neg (by linarith [ep.2.1])] at hs_sep
        exact ⟨by dsimp [t_m]; linarith, by dsimp [t_m]; linarith [ep.2.2]⟩
      have hcr_p : ((N.embedV (N.src ep.1)).2 : ℝ) < t_p ∧
          t_p < ((N.embedV (N.dst ep.1)).2 : ℝ) := by
        have hd_sep := hε_vert (N.dst ep.1) ep.2.2.ne'
        rw [abs_of_pos (by linarith [ep.2.2])] at hd_sep
        exact ⟨by dsimp [t_p]; linarith [ep.2.1], by dsimp [t_p]; linarith⟩
      have hgrp_m_ep : grp_m ⟨ep.1, hcr_m⟩ = a := by
        apply ordItem.injective
        rw [ordItem.apply_symm_apply, hitem]
        dsimp [spanItem]
        rw [dite_eq_right ep.2.1.ne, dite_eq_right ep.2.2.ne']
        exact congrArg Sum.inr (Subtype.ext rfl)
      have hgrp_p_ep : grp_p ⟨ep.1, hcr_p⟩ = a := by
        apply ordItem.injective
        rw [ordItem.apply_symm_apply, hitem]
        dsimp [spanItem]
        rw [dite_eq_right ep.2.1.ne, dite_eq_right ep.2.2.ne']
        exact congrArg Sum.inr (Subtype.ext rfl)
      let xm₀ : S_m := ⟨⟨ep.1, hcr_m⟩, hgrp_m_ep⟩
      let xp₀ : S_p := ⟨⟨ep.1, hcr_p⟩, hgrp_p_ep⟩
      have hSm_uniq : ∀ x : S_m, x = xm₀ := by
        intro x
        have hg : spanItem ⟨x.1.1, (hm_span x.1).1.le, (hm_span x.1).2⟩ = Sum.inr ep :=
          calc spanItem ⟨x.1.1, (hm_span x.1).1.le, (hm_span x.1).2⟩
              = ordItem (grp_m x.1) := (ordItem.apply_symm_apply _).symm
            _ = ordItem a := congrArg ordItem x.2
            _ = Sum.inr ep := hitem
        dsimp [spanItem] at hg
        by_cases hs : ((N.embedV (N.src x.1.1)).2 : ℝ) = z₀
        · rw [dite_eq_left hs] at hg; nomatch hg
        · rw [dite_eq_right hs] at hg
          by_cases hd : ((N.embedV (N.dst x.1.1)).2 : ℝ) = z₀
          · rw [dite_eq_left hd] at hg; nomatch hg
          · rw [dite_eq_right hd] at hg
            have hep : x.1.1 = ep.1 := congrArg Subtype.val (Sum.inr.inj hg)
            exact Subtype.ext (Subtype.ext hep)
      have hSp_uniq : ∀ x : S_p, x = xp₀ := by
        intro x
        have hg : spanItem ⟨x.1.1, (hp_span x.1).1, (hp_span x.1).2.le⟩ = Sum.inr ep :=
          calc spanItem ⟨x.1.1, (hp_span x.1).1, (hp_span x.1).2.le⟩
              = ordItem (grp_p x.1) := (ordItem.apply_symm_apply _).symm
            _ = ordItem a := congrArg ordItem x.2
            _ = Sum.inr ep := hitem
        dsimp [spanItem] at hg
        by_cases hs : ((N.embedV (N.src x.1.1)).2 : ℝ) = z₀
        · rw [dite_eq_left hs] at hg; nomatch hg
        · rw [dite_eq_right hs] at hg
          by_cases hd : ((N.embedV (N.dst x.1.1)).2 : ℝ) = z₀
          · rw [dite_eq_left hd] at hg; nomatch hg
          · rw [dite_eq_right hd] at hg
            have hep : x.1.1 = ep.1 := congrArg Subtype.val (Sum.inr.inj hg)
            exact Subtype.ext (Subtype.ext hep)
      have hcm1 : Fintype.card S_m = 1 := Fintype.card_eq_one_iff.mpr ⟨xm₀, hSm_uniq⟩
      have hcp1 : Fintype.card S_p = 1 := Fintype.card_eq_one_iff.mpr ⟨xp₀, hSp_uniq⟩
      have hbm_eq : block_m a = [sliceCol N srcs ep.1] :=
        list_ofFn_eq_singleton hcm1 _ (sliceCol N srcs ep.1) fun _ ↦
          congrArg (fun u : S_m ↦ sliceCol N srcs u.1.1) (hSm_uniq _)
      have hbp_eq : block_p a = [sliceCol N srcs ep.1] :=
        list_ofFn_eq_singleton hcp1 _ (sliceCol N srcs ep.1) fun _ ↦
          congrArg (fun u : S_p ↦ sliceCol N srcs u.1.1) (hSp_uniq _)
      rw [hbm_eq, hbp_eq]
      exact ⟨List.cons_ne_nil _ _, Or.inl rfl⟩
  have hrep := isPosConstructibleFrom_blockReplace pairs hpairs
  have hfst_eq : concatBlocks (pairs.map Prod.fst) = concatBlocks (List.ofFn block_m) := by
    have hmap : pairs.map Prod.fst = List.ofFn block_m := by
      dsimp [pairs]; rw [List.map_ofFn]; rfl
    rw [hmap]
  have hsnd_eq : concatBlocks (pairs.map Prod.snd) = concatBlocks (List.ofFn block_p) := by
    have hmap : pairs.map Prod.snd = List.ofFn block_p := by
      dsimp [pairs]; rw [List.map_ofFn]; rfl
    rw [hmap]
  have hstep_full : IsPosConstructibleFrom (sliceMatrix N srcs θ₀ t_p)
      (sliceMatrix N srcs θ₀ t_m) := by
    rw [hslice_p, hslice_m]
    have h1 : IsPosConstructibleFrom
        ((ofColList (concatBlocks (List.ofFn block_p))).submatrix id (finCongr hlen_p.symm))
        (ofColList (concatBlocks (pairs.map Prod.snd))) :=
      (isPosConstructibleFrom_submatrix_finCongr_symm _ hlen_p.symm).trans
        (isPosConstructibleFrom_ofColList_of_eq hsnd_eq)
    have h2 : IsPosConstructibleFrom (ofColList (concatBlocks (pairs.map Prod.fst)))
        ((ofColList (concatBlocks (List.ofFn block_m))).submatrix id (finCongr hlen_m.symm)) :=
      (isPosConstructibleFrom_ofColList_of_eq hfst_eq.symm).trans
        (isPosConstructibleFrom_submatrix_finCongr _ hlen_m.symm)
    exact h1.trans (hrep.trans h2)
  exact ⟨θ₀, ε₀, hε₀_pos, hε_za, hε_zb, hε_vert, hstep_full⟩

/-- **Global Positive Constructibility for Non-Isolated Networks**: If `N` has `0 < m` sources and
no isolated boundary vertices (`∀ v, (N.IsSource v ∨ N.IsSink v) → 0 < N.degree v`), then for any
coherent boundary ordering `(srcs, snks)`, `N.boundaryMatrix srcs snks` is positively constructible
from `I_m` (`IsPosConstructibleFrom`, strictly positive rescalings `0 < a`). -/
theorem isPosConstructibleFrom_one_of_nonIsolated {m n : ℕ} (hm : 0 < m)
    (N : CylindricalNetwork) (srcs : Fin m ↪ N.V) (snks : Fin n ↪ N.V)
    (hsrc : ∀ i : Fin m, N.IsSource (srcs i))
    (hsnk : ∀ j : Fin n, N.IsSink (snks j))
    (hsrc_surj : ∀ v : N.V, N.IsSource v → v ∈ Set.range srcs)
    (hsnk_surj : ∀ v : N.V, N.IsSink v → v ∈ Set.range snks)
    (hcoh : N.IsCoherentBoundaryOrder srcs snks)
    (hnoniso : ∀ v : N.V, (N.IsSource v ∨ N.IsSink v) → 0 < N.degree v) :
    IsPosConstructibleFrom (N.boundaryMatrix srcs snks) (1 : Matrix (Fin m) (Fin m) ℝ) := by
  have hn : 0 < n := by
    have hd0 : 0 < N.degree (srcs ⟨0, hm⟩) := hnoniso _ (Or.inl (hsrc ⟨0, hm⟩))
    have hin0 : N.inDegree (srcs ⟨0, hm⟩) = 0 := by
      rw [CylindricalNetwork.inDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _; exact N.boundary_in _ (hsrc _) e
    rw [CylindricalNetwork.degree_def, hin0, zero_add] at hd0
    obtain ⟨e₀, _⟩ := Finset.card_pos.mp hd0
    obtain ⟨_, ⟨w, hw_snk, _⟩⟩ := exists_live_source_and_sink_of_edge N e₀
    obtain ⟨j, _⟩ := hsnk_surj w hw_snk
    exact Nat.zero_lt_of_lt j.isLt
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
      IsPosConstructibleFrom (N.boundaryMatrix s t) (1 : Matrix (Fin m) (Fin m) ℝ) := by
    intro s t θ_s θ_t hs ht hs_surj ht_surj hinc_s hinc_t
    obtain ⟨θ_a, ε_a, hε_a, hba_a, hvert_a, hstep_a⟩ :=
      exists_source_slice_posConstructible hm N s θ_s hs hs_surj hinc_s
        (fun i ↦ hnoniso (s i) (Or.inl (hs i)))
    obtain ⟨θ_b, ε_b, hε_b, hba_b, hvert_b, hstep_b⟩ :=
      exists_sink_slice_posConstructible hn N s t θ_t hs ht ht_surj hinc_t
        (fun j ↦ hnoniso (t j) (Or.inr (ht j)))
    let Z_set : Finset ℝ :=
      (Finset.univ.filter fun v : N.V ↦ N.IsInterior v).image fun v ↦ ((N.embedV v).2 : ℝ)
    let k := Z_set.card
    let z : Fin k ↪o ℝ := Z_set.orderEmbOfFin rfl
    have hz_mem : ∀ q : Fin k, z q ∈ Z_set := fun q ↦ Z_set.orderEmbOfFin_mem rfl q
    have hz_int : ∀ q : Fin k, N.a < z q ∧ z q < N.b ∧
        ∃ v₀ : N.V, ((N.embedV v₀).2 : ℝ) = z q := by
      intro q
      obtain ⟨v₀, hv₀_mem, hv₀_eq⟩ := Finset.mem_image.mp (hz_mem q)
      have hv₀_int : N.IsInterior v₀ := (Finset.mem_filter.mp hv₀_mem).2
      exact ⟨hv₀_eq ▸ hv₀_int.1, hv₀_eq ▸ hv₀_int.2, v₀, hv₀_eq⟩
    by_cases hk : k = 0
    · -- No interior vertices
      have hle_ab : N.a + ε_a ≤ N.b - ε_b := by linarith
      have hfree_ab : ∀ v : N.V,
          ((N.embedV v).2 : ℝ) < N.a + ε_a ∨ N.b - ε_b < ((N.embedV v).2 : ℝ) := by
        intro v
        by_cases hsv : N.IsSource v
        · left; have hv : ((N.embedV v).2 : ℝ) = N.a := hsv; linarith
        · by_cases htv : N.IsSink v
          · right; have hv : ((N.embedV v).2 : ℝ) = N.b := htv; linarith
          · exfalso
            have hint : N.IsInterior v :=
              ⟨lt_of_le_of_ne (N.embedV v).2.2.1 (Ne.symm hsv),
               lt_of_le_of_ne (N.embedV v).2.2.2 htv⟩
            have hmem : ((N.embedV v).2 : ℝ) ∈ Z_set :=
              Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hint⟩, rfl⟩
            have hpos_k : 0 < k := Finset.card_pos.mpr ⟨_, hmem⟩
            omega
      have hmid := isPosConstructibleFrom_sliceMatrix_of_no_vert N s θ_a θ_b
        (N.a + ε_a) (N.b - ε_b) hle_ab hfree_ab
      exact hstep_b.trans (hmid.trans hstep_a)
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
      have hex_q : ∀ q : Fin k, ∃ (θ_q ε_q : ℝ), 0 < ε_q ∧
          N.a + 3 * ε_q ≤ z q ∧ z q + 3 * ε_q ≤ N.b ∧
          (∀ v : N.V, ((N.embedV v).2 : ℝ) ≠ z q → 3 * ε_q ≤ |((N.embedV v).2 : ℝ) - z q|) ∧
          IsPosConstructibleFrom (sliceMatrix N s θ_q (z q + ε_q))
            (sliceMatrix N s θ_q (z q - ε_q)) := fun q ↦
        exists_interior_slice_posConstructible N s hs (z q)
          (hz_int q).1 (hz_int q).2.1 (hz_int q).2.2
      let θ_mid : Fin k → ℝ := fun q ↦ (hex_q q).choose
      let ε_mid : Fin k → ℝ := fun q ↦ (hex_q q).choose_spec.choose
      have hε_mid_pos : ∀ q, 0 < ε_mid q := fun q ↦ (hex_q q).choose_spec.choose_spec.1
      have hza_mid : ∀ q, N.a + 3 * ε_mid q ≤ z q :=
        fun q ↦ (hex_q q).choose_spec.choose_spec.2.1
      have hzb_mid : ∀ q, z q + 3 * ε_mid q ≤ N.b :=
        fun q ↦ (hex_q q).choose_spec.choose_spec.2.2.1
      have hvert_mid : ∀ q (v : N.V), ((N.embedV v).2 : ℝ) ≠ z q →
          3 * ε_mid q ≤ |((N.embedV v).2 : ℝ) - z q| :=
        fun q ↦ (hex_q q).choose_spec.choose_spec.2.2.2.1
      have hstep_mid : ∀ q,
          IsPosConstructibleFrom (sliceMatrix N s (θ_mid q) (z q + ε_mid q))
            (sliceMatrix N s (θ_mid q) (z q - ε_mid q)) :=
        fun q ↦ (hex_q q).choose_spec.choose_spec.2.2.2.2
      have hvert_class : ∀ v : N.V,
          N.IsSource v ∨ N.IsSink v ∨ ∃ q : Fin k, ((N.embedV v).2 : ℝ) = z q := by
        intro v
        by_cases hsv : N.IsSource v
        · exact Or.inl hsv
        · by_cases htv : N.IsSink v
          · exact Or.inr (Or.inl htv)
          · right; right
            have hint : N.IsInterior v :=
              ⟨lt_of_le_of_ne (N.embedV v).2.2.1 (Ne.symm hsv),
               lt_of_le_of_ne (N.embedV v).2.2.2 htv⟩
            have hmem : ((N.embedV v).2 : ℝ) ∈ (Z_set : Set ℝ) :=
              Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hint⟩, rfl⟩
            rw [← Finset.range_orderEmbOfFin Z_set rfl] at hmem
            obtain ⟨q, hq⟩ := hmem
            exact ⟨q, hq.symm⟩
      have hchain : ∀ (r : ℕ) (hr : r < k),
          IsPosConstructibleFrom
            (sliceMatrix N s (θ_mid ⟨r, hr⟩) (z ⟨r, hr⟩ + ε_mid ⟨r, hr⟩))
            (1 : Matrix (Fin m) (Fin m) ℝ) := by
        intro r
        induction r with
        | zero =>
            intro hr0
            let q₀ : Fin k := ⟨0, hr0⟩
            obtain ⟨v₀, hv₀⟩ := (hz_int q₀).2.2
            have hv₀_ns : ¬ N.IsSource v₀ := fun hs0 ↦ (hz_int q₀).1.ne (hs0.symm.trans hv₀)
            have ha_le_z0 : N.a + 3 * ε_a ≤ z q₀ := hv₀ ▸ hvert_a v₀ hv₀_ns
            have hz0_ge_a := hza_mid q₀
            have hle_0 : N.a + ε_a ≤ z q₀ - ε_mid q₀ := by
              linarith [hε_a, hε_mid_pos q₀]
            have hfree_0 : ∀ v : N.V,
                ((N.embedV v).2 : ℝ) < N.a + ε_a ∨ z q₀ - ε_mid q₀ < ((N.embedV v).2 : ℝ) := by
              intro v
              rcases hvert_class v with hsv | htv | ⟨q, hq⟩
              · left; have hv : ((N.embedV v).2 : ℝ) = N.a := hsv; linarith [hε_a]
              · right; have hv : ((N.embedV v).2 : ℝ) = N.b := htv
                linarith [(hz_int q₀).2.1, hε_mid_pos q₀]
              · right
                have hle_zq : z q₀ ≤ z q := z.monotone (Fin.le_def.mpr (Nat.zero_le q.val))
                linarith [hε_mid_pos q₀]
            have hgap0 := isPosConstructibleFrom_sliceMatrix_of_no_vert N s θ_a (θ_mid q₀)
              (N.a + ε_a) (z q₀ - ε_mid q₀) hle_0 hfree_0
            exact (hstep_mid q₀).trans (hgap0.trans hstep_a)
        | succ r ihr =>
            intro hr_succ
            let q₁ : Fin k := ⟨r, Nat.lt_of_succ_lt hr_succ⟩
            let q₂ : Fin k := ⟨r + 1, hr_succ⟩
            have hq_lt : q₁ < q₂ := Fin.lt_def.mpr (Nat.lt_succ_self r)
            have hz_lt : z q₁ < z q₂ := z.strictMono hq_lt
            obtain ⟨v₁, hv₁⟩ := (hz_int q₁).2.2
            obtain ⟨v₂, hv₂⟩ := (hz_int q₂).2.2
            have hsep1 : 3 * ε_mid q₁ ≤ z q₂ - z q₁ := by
              have h := hvert_mid q₁ v₂ (by rw [hv₂]; exact hz_lt.ne')
              rw [hv₂, abs_of_pos (by linarith)] at h
              linarith
            have hsep2 : 3 * ε_mid q₂ ≤ z q₂ - z q₁ := by
              have h := hvert_mid q₂ v₁ (by rw [hv₁]; exact hz_lt.ne)
              rw [hv₁, abs_of_neg (by linarith)] at h
              linarith
            have hle_gap : z q₁ + ε_mid q₁ ≤ z q₂ - ε_mid q₂ := by
              linarith [hε_mid_pos q₁, hε_mid_pos q₂]
            have hfree_gap : ∀ v : N.V,
                ((N.embedV v).2 : ℝ) < z q₁ + ε_mid q₁ ∨
                  z q₂ - ε_mid q₂ < ((N.embedV v).2 : ℝ) := by
              intro v
              rcases hvert_class v with hsv | htv | ⟨q, hq⟩
              · left; have hv : ((N.embedV v).2 : ℝ) = N.a := hsv
                linarith [(hz_int q₁).1, hε_mid_pos q₁]
              · right; have hv : ((N.embedV v).2 : ℝ) = N.b := htv
                linarith [(hz_int q₂).2.1, hε_mid_pos q₂]
              · by_cases hle : q.val ≤ r
                · left
                  have hzq : z q ≤ z q₁ := z.monotone (Fin.le_def.mpr hle)
                  linarith [hε_mid_pos q₁]
                · right
                  have hge : r + 1 ≤ q.val := by omega
                  have hzq : z q₂ ≤ z q := z.monotone (Fin.le_def.mpr hge)
                  linarith [hε_mid_pos q₂]
            have hgap := isPosConstructibleFrom_sliceMatrix_of_no_vert N s (θ_mid q₁) (θ_mid q₂)
              (z q₁ + ε_mid q₁) (z q₂ - ε_mid q₂) hle_gap hfree_gap
            exact (hstep_mid q₂).trans (hgap.trans (ihr (Nat.lt_of_succ_lt hr_succ)))
      let q_last : Fin k := ⟨k - 1, by omega⟩
      obtain ⟨v_last, hv_last⟩ := (hz_int q_last).2.2
      have hv_last_nt : ¬ N.IsSink v_last :=
        fun ht_l ↦ (hz_int q_last).2.1.ne (hv_last.symm.trans ht_l)
      have hz_last_le_b : z q_last ≤ N.b - 3 * ε_b := hv_last ▸ hvert_b v_last hv_last_nt
      have hz_last_mid := hzb_mid q_last
      have hle_end : z q_last + ε_mid q_last ≤ N.b - ε_b := by
        linarith [hε_mid_pos q_last, hε_b]
      have hfree_end : ∀ v : N.V,
          ((N.embedV v).2 : ℝ) < z q_last + ε_mid q_last ∨ N.b - ε_b < ((N.embedV v).2 : ℝ) := by
        intro v
        rcases hvert_class v with hsv | htv | ⟨q, hq⟩
        · left; have hv : ((N.embedV v).2 : ℝ) = N.a := hsv
          linarith [(hz_int q_last).1, hε_mid_pos q_last]
        · right; have hv : ((N.embedV v).2 : ℝ) = N.b := htv; linarith [hε_b]
        · left
          have hle_q : q ≤ q_last := Fin.le_def.mpr (by dsimp [q_last]; omega)
          have hzq : z q ≤ z q_last := z.monotone hle_q
          linarith [hε_mid_pos q_last]
      have hgap_end := isPosConstructibleFrom_sliceMatrix_of_no_vert N s (θ_mid q_last) θ_b
        (z q_last + ε_mid q_last) (N.b - ε_b) hle_end hfree_end
      exact hstep_b.trans (hgap_end.trans (hchain (k - 1) (by omega)))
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

end LocalCriticalTransitions

end Papers.arxiv_2503_19275
