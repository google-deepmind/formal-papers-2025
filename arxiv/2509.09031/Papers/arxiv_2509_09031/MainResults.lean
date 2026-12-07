module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Alex Scott, Paul Seymour,
   "Asymptotic structure. II. Path-width and additive quasi-isometry", arXiv:2509.09031 (v3),
   https://arxiv.org/abs/2509.09031v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09031.Defs
public import Papers.arxiv_2509_09031.FiniteAndCounterexamples
public import Papers.arxiv_2509_09031.SpanningGeodesic
public import Papers.arxiv_2509_09031.ReductionAndFinite

/-!
# Main Results: Path-Width, Line-Width, and Additive Quasi-Isometry (`as2.tex` Sections 1–2, 5)

Formalizes the main theorems and Section 1 connections of Tung Nguyen, Alex Scott, and Paul
Seymour (*Asymptotic structure. II. Path-width and additive quasi-isometry*, `arXiv:2509.09031v3`)
under standard Lean axioms:

* Theorem `2.1`: `weightedline`, bounded-size edge weights yielding a
  `(1, C')`-quasi-isometry with the same vertex map for arbitrary graphs of line-width `≤ k`.
* Theorem `1.7`: `weightedlinewidth`.
* Theorem `1.4`: `weightedpathwidth` (integer-indexed
  path-decompositions `HasIntPathwidthLe`, matching `as2.tex:136-148`) and
  `weightedpathwidth_fin` (`HasPathwidthLe`).
* Theorem `1.3`: `pathwidth`, `pathwidth_linewidth`, and `pathwidth_fin` via
  the subdivision-contraction bridge `exists_isSubdivisionContraction_quasiIsometry_of_weighted`.
* Theorem `1.1`: `kerr` and `kerr_real` via
  `exists_one_quasiIsometry_tree_of_isTree`.
* Section 1 necessity & open conjectures (`1.2`, `1.5`, `1.6`):
  `isWeightedGraphQuasiIsometry_to_real` and `weightedlinewidth_requires_hypothesis` (showing
  `DaviesHatzelHickingbothamHypothesis` rules out dropping bounded line-width/path-width even with
  real edge weights and arbitrary vertex maps), plus joint non-vacuity checks on
  `exampleGraphRepaired → hasse ℤ` and `pathGraph 3`.
-/

public section

namespace Papers.arxiv_2509_09031

open SimpleGraph

universe u v

/-! ### 1. Main inductive theorem `2.1` (`weightedline`) -/

/-- Theorem `2.1` (`\label{weightedline}`, `as2.tex:250-254` and Section 5, `as2.tex:997-1024`):
for all integers `L, C, k : ℕ`, there exist `C', W : ℕ` such that whenever `H` has line-width at
most `k` and `φ : V → W_g` is an `(L, C)`-quasi-isometry from `G` to `H`, there exists a weight
assignment `w : Sym2 W_g → ℕ` of size at most `W` such that the same map `φ` is a
`(1, C')`-quasi-isometry from `G` to `(H, w)`. -/
theorem weightedline (L C k : ℕ) :
    ∃ C' W : ℕ,
      ∀ {V : Type v} {W_g : Type u} {G : SimpleGraph V} {H : SimpleGraph W_g} {φ : V → W_g},
        H.HasLinewidthLe k → G.IsNatGraphQuasiIsometry H L C φ →
        ∃ w : Sym2 W_g → ℕ, HasWeightSizeLe H w W ∧ G.IsWeightedGraphQuasiIsometry H w 1 C' φ := by
  induction k generalizing L C with
  | zero =>
    exact ⟨C, 0, fun hH0 hφ ↦ weightedline_zero L C hH0 hφ⟩
  | succ k ih =>
    let C_eff : ℕ := max (max ((2 * C + 1) * L) C + 1) 2
    have hC_eff_2 : 2 ≤ C_eff := le_max_right _ _
    let C₀ : ℕ := (C_eff - 1) * (4 * C_eff ^ 2 + 2) + 2 * C_eff
    have hC₀_1 : 1 ≤ C₀ := by dsimp [C₀]; omega
    have hD_pos : 1 ≤ 6 * C_eff ^ 2 := by nlinarith
    have hih' : ∀ c₁ : ℕ, 1 ≤ c₁ → ∃ C'' : ℕ,
        ∀ {V : Type v} {W_g : Type u} {G : SimpleGraph V} {H : SimpleGraph W_g} {φ : V → W_g},
          H.HasLinewidthLe ((k + 1) - 1) →
          G.IsNatGraphQuasiIsometry H (c₁ - 1) c₁ φ →
          ∃ w : Sym2 W_g → ℕ, HasWeightSizeLe H w C'' ∧
            G.IsWeightedGraphQuasiIsometry H w 1 C'' φ := by
      intro c₁ _
      obtain ⟨C'₁, W₁, hW₁⟩ := ih (c₁ - 1) c₁
      refine ⟨max C'₁ W₁, fun hlw hφ ↦ ?_⟩
      obtain ⟨w, hw1, hw2⟩ := hW₁ hlw hφ
      exact ⟨w, hw1.mono (le_max_right _ _), hw2.mono le_rfl (le_max_left _ _)⟩
    obtain ⟨C', hC'⟩ := halfinduct.{u, v, u} (show 1 ≤ k + 1 by omega) hih' C₀ (6 * C_eff ^ 2)
      hC₀_1 hD_pos
    refine ⟨C', C', fun {V W_g G H φ} hH_lw hφ ↦ ?_⟩
    obtain ⟨H₁, φ₁, hH₁_lw, hφ₁_surj, hφ₁_qi, hback⟩ := reducetosur_aux hH_lw hφ
    have hcomp := component_reduce (L := (2 * C + 1) * L) (C := C) (C' := C') (W := C')
      (fun {W'} H' ↦ H'.HasLinewidthLe (k + 1))
      (fun H' S h ↦ h.induce S)
      (fun {V' W' G' H' φ'} hH'_conn hH'_lw hsurj' hqi' ↦ by
        let _ : Nonempty W' := hH'_conn.nonempty
        obtain ⟨T', _, _, B', hB'_nn, hB'_w⟩ := hH'_lw.exists_nowhereNull
        have hqi'_eff : G'.IsNatGraphQuasiIsometry H' (C_eff - 1) C_eff φ' :=
          hqi'.mono (by omega) (by omega)
        obtain ⟨V'', G'', ι, ψ, I, P, _, hψ_inv, hed_inl, hP_geo, _, hψ_qi, hP_near⟩ :=
          addgeo0 hH'_conn hB'_nn hB'_w hC_eff_2 hqi'_eff hsurj'
        have hcomp_max :
            max ((C_eff - 1) * (4 * C_eff ^ 2 + 2) + 2 * C_eff)
              (1 * C_eff + (4 * C_eff ^ 2 + 2)) ≤ C₀ := by
          refine max_le le_rfl ?_
          have hsub : (C_eff - 1) + 1 = C_eff := Nat.sub_add_cancel (by omega)
          dsimp [C₀]
          nlinarith
        have hC_eff_le_C₀ : C_eff ≤ C₀ := by
          have hsub : (C_eff - 1) + 1 = C_eff := Nat.sub_add_cancel (by omega)
          dsimp [C₀]
          nlinarith
        have hθ_qi : G''.IsNatGraphQuasiIsometry H' (C₀ - 1) C₀ (φ' ∘ ψ) :=
          (compose hqi'_eff hψ_qi hcomp_max).mono (by omega) le_rfl
        have hnear' : ∀ t : T',
            G''.vertexSetEdist (Set.range P.vert) ((φ' ∘ ψ) ⁻¹' B' t) ≤
              ((6 * C_eff ^ 2 : ℕ) : ℕ∞) :=
          fun t ↦ by
            obtain ⟨p, hp, _, ⟨x, hx, rfl⟩, hpx⟩ := (vertexSetEdist_le_iff_exists _).mp (hP_near t)
            exact (vertexSetEdist_le_iff_exists _).mpr
              ⟨p, hp, ι x, by simpa [Function.comp_apply, hψ_inv] using hx, hpx⟩
        obtain ⟨w, hw_size, hw_qi⟩ := hC' P hθ_qi hB'_w hP_geo hnear'
        refine ⟨w, hw_size, isWeightedGraphQuasiIsometry_iff.mpr ⟨?_, ?_, ?_⟩⟩
        · intro u v huv
          have h1 := (isWeightedGraphQuasiIsometry_iff.mp hw_qi).1 (ι u) (ι v)
            (by rw [hed_inl]; exact huv)
          simpa [Function.comp_apply, hψ_inv, hed_inl] using h1
        · intro u v huv
          have h1 := (isWeightedGraphQuasiIsometry_iff.mp hw_qi).2.1 (ι u) (ι v)
            (by simpa [Function.comp_apply, hψ_inv] using huv)
          simpa [Function.comp_apply, hψ_inv, hed_inl] using h1
        · intro y
          obtain ⟨v, rfl⟩ := hsurj' y
          exact ⟨v, by simp⟩)
      hH₁_lw hφ₁_surj hφ₁_qi
    obtain ⟨w₁, hw₁_size, hw₁_qi⟩ := hcomp
    exact hback C' C' w₁ hw₁_size hw₁_qi

/-! ### 2. Main theorems from Section 1 (`1.7`, `1.4`, `1.3`, `1.1`) -/

/-- Theorem `1.7` (`\label{weightedlinewidth}`, `as2.tex:209-213`): for all `L, C, k : ℕ`, there
exists `C' : ℕ` such that every `(L, C)`-quasi-isometry `φ : V → W` into a graph `H` of
line-width at most `k` is a `(1, C')`-quasi-isometry from `G` to `(H, w)` for some
`w : Sym2 W → ℕ`. -/
theorem weightedlinewidth (L C k : ℕ) :
    ∃ C' : ℕ,
      ∀ {V : Type v} {W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W},
        H.HasLinewidthLe k → G.IsNatGraphQuasiIsometry H L C φ →
        ∃ w : Sym2 W → ℕ, G.IsWeightedGraphQuasiIsometry H w 1 C' φ := by
  obtain ⟨C', _, h⟩ := weightedline L C k
  exact ⟨C', fun hH hφ ↦ let ⟨w, _, hw⟩ := h hH hφ; ⟨w, hw⟩⟩

/-- Theorem `1.4` (`\label{weightedpathwidth}`, `as2.tex:165-169`): for all `L, C, k : ℕ`, there
exists `C' : ℕ` such that every `(L, C)`-quasi-isometry `φ : V → W` into a (finite or infinite)
graph `H` of integer-indexed path-width at most `k` (`as2.tex:136-148`) is a
`(1, C')`-quasi-isometry from `G` to `(H, w)` for some `w : Sym2 W → ℕ`. -/
theorem weightedpathwidth (L C k : ℕ) :
    ∃ C' : ℕ,
      ∀ {V : Type v} {W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W},
        H.HasIntPathwidthLe k → G.IsNatGraphQuasiIsometry H L C φ →
        ∃ w : Sym2 W → ℕ, G.IsWeightedGraphQuasiIsometry H w 1 C' φ := by
  obtain ⟨C', h⟩ := weightedlinewidth.{u, v} L C k
  exact ⟨C', fun hH hφ ↦ h hH.hasLinewidthLe hφ⟩

/-- Finite-indexed `HasPathwidthLe` variant of Theorem `1.4` (`weightedpathwidth`). -/
theorem weightedpathwidth_fin (L C k : ℕ) :
    ∃ C' : ℕ,
      ∀ {V : Type v} {W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W},
        H.HasPathwidthLe k → G.IsNatGraphQuasiIsometry H L C φ →
        ∃ w : Sym2 W → ℕ, G.IsWeightedGraphQuasiIsometry H w 1 C' φ := by
  obtain ⟨C', h⟩ := weightedlinewidth.{u, v} L C k
  exact ⟨C', fun hH hφ ↦ h hH.hasLinewidthLe hφ⟩

/-- Theorem `1.3` (`\label{pathwidth}`, `as2.tex:150-153`): for all `L, C, k : ℕ`, there exists
`C' : ℕ` such that if `G` is `(L, C)`-quasi-isometric to a graph `H` of (possibly infinite)
path-width at most `k`, then `G` is `(1, C')`-quasi-isometric to a graph `H'` obtained from `H`
by subdividing and contracting edges (`SimpleGraph.IsSubdivisionContraction`). -/
theorem pathwidth (L C k : ℕ) :
    ∃ C' : ℕ,
      ∀ {V : Type v} {W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W},
        H.HasIntPathwidthLe k → G.IsNatGraphQuasiIsometry H L C φ →
        ∃ (W' : Type u) (H' : SimpleGraph W') (ψ : V → W'),
          IsSubdivisionContraction H H' ∧ G.IsNatGraphQuasiIsometry H' 1 C' ψ := by
  obtain ⟨C', W_bd, h⟩ := weightedline.{u, v} L C k
  refine ⟨C' + W_bd, fun hH hφ ↦ ?_⟩
  obtain ⟨w, hw_size, hw_qi⟩ := h hH.hasLinewidthLe hφ
  exact exists_isSubdivisionContraction_quasiIsometry_of_weighted
    ((hasWeightSizeLe_iff).mp hw_size) hw_qi

/-- Line-width generalization of Theorem `1.3` (`as2.tex:207`). -/
theorem pathwidth_linewidth (L C k : ℕ) :
    ∃ C' : ℕ,
      ∀ {V : Type v} {W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W},
        H.HasLinewidthLe k → G.IsNatGraphQuasiIsometry H L C φ →
        ∃ (W' : Type u) (H' : SimpleGraph W') (ψ : V → W'),
          IsSubdivisionContraction H H' ∧ G.IsNatGraphQuasiIsometry H' 1 C' ψ := by
  obtain ⟨C', W_bd, h⟩ := weightedline.{u, v} L C k
  refine ⟨C' + W_bd, fun hH hφ ↦ ?_⟩
  obtain ⟨w, hw_size, hw_qi⟩ := h hH hφ
  exact exists_isSubdivisionContraction_quasiIsometry_of_weighted
    ((hasWeightSizeLe_iff).mp hw_size) hw_qi

/-- Finite-indexed `HasPathwidthLe` variant of Theorem `1.3` (`pathwidth`). -/
theorem pathwidth_fin (L C k : ℕ) :
    ∃ C' : ℕ,
      ∀ {V : Type v} {W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W},
        H.HasPathwidthLe k → G.IsNatGraphQuasiIsometry H L C φ →
        ∃ (W' : Type u) (H' : SimpleGraph W') (ψ : V → W'),
          IsSubdivisionContraction H H' ∧ G.IsNatGraphQuasiIsometry H' 1 C' ψ := by
  obtain ⟨C', h⟩ := pathwidth_linewidth.{u, v} L C k
  exact ⟨C', fun hH hφ ↦ h hH.hasLinewidthLe hφ⟩

/-- Theorem `1.1` (`\label{kerr}`, `as2.tex:105-108`, Chepoi–Dragan–Newman–Rabinovich–Vaxès /
Kerr): for all `L, C : ℕ`, there exists `C' : ℕ` such that every graph `(L, C)`-quasi-isometric
to a tree admits a `(1, C')`-quasi-isometry to a tree. -/
theorem kerr (L C : ℕ) :
    ∃ C' : ℕ,
      ∀ {V : Type v} {W : Type u} {G : SimpleGraph V} {T : SimpleGraph W} {ψ : V → W},
        T.IsTree → G.IsNatGraphQuasiIsometry T L C ψ →
        ∃ (V' : Type v) (T' : SimpleGraph V') (φ : V → V'),
          T'.IsTree ∧ G.IsNatGraphQuasiIsometry T' 1 C' φ :=
  ⟨6 * L * (L + C) + 3 * C, fun hT hψ ↦ exists_one_quasiIsometry_tree_of_isTree hT hψ⟩

/-- Real-parameter version of Theorem `1.1` (`kerr`). -/
theorem kerr_real (L C : ℝ) :
    ∃ C' : ℝ,
      ∀ {V : Type v} {W : Type u} {G : SimpleGraph V} {T : SimpleGraph W} {ψ : V → W},
        T.IsTree → G.IsGraphQuasiIsometry T L C ψ →
        ∃ (V' : Type v) (T' : SimpleGraph V') (φ : V → V'),
          T'.IsTree ∧ G.IsGraphQuasiIsometry T' 1 C' φ :=
  ⟨((6 * Nat.ceil L * (Nat.ceil L + Nat.ceil C) + 3 * Nat.ceil C : ℕ) : ℝ),
    fun hT hψ ↦ exists_one_graphQuasiIsometry_tree_of_isTree hT hψ⟩

/-! ### 3. Section 1 necessity (Theorem `1.5`) and open conjectures (`1.2`, `1.6`) -/

/-- Any `ℕ`-weighted `(L, C)`-quasi-isometry `G → (H, w)` restricts to a real-weighted
`(L, C)`-quasi-isometry `G → (H, fun e ↦ (w e : ℝ))` with respect to `SimpleGraph.realPathEdist`.
-/
theorem isWeightedGraphQuasiIsometry_to_real {V : Type*} {W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {w : Sym2 W → ℕ} {L C : ℕ} {φ : V → W}
    (hφ : G.IsWeightedGraphQuasiIsometry H w L C φ) :
    G.IsRealWeightedGraphQuasiIsometry H (fun e ↦ (w e : ℝ)) L C φ := by
  rcases isWeightedGraphQuasiIsometry_iff.mp hφ with ⟨h1, h2, h3⟩
  refine isRealWeightedGraphQuasiIsometry_iff.mpr
    ⟨Nat.cast_nonneg L, Nat.cast_nonneg C, ?_, ?_, ?_⟩
  · intro u v huv
    have hbd := h1 u v huv
    rw [← (reachable_of_edist_ne_top huv.ne).coe_dist_eq_edist] at hbd
    have hlt : H.edistWeight w (φ u) (φ v) < ⊤ :=
      hbd.trans_lt (ENat.natCast_lt_top (L * G.dist u v + C))
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hlt.ne
    have hnat : d ≤ L * G.dist u v + C := by
      rw [← hd] at hbd
      exact_mod_cast hbd
    rw [realPathEdist_natCast w hd.symm]
    exact_mod_cast hnat
  · intro u v huv
    have hr : H.Reachable (φ u) (φ v) := by
      by_contra hnr
      have htop : H.realPathEdist (fun e ↦ (w e : ℝ)) (φ u) (φ v) = ⊤ := by
        rw [realPathEdist_def, iInf_eq_top]
        intro p
        exact absurd ⟨p⟩ hnr
      exact huv.ne htop
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (edistWeight_lt_top_iff.mpr hr).ne
    have hlt_w : H.edistWeight w (φ u) (φ v) < ⊤ := by rw [← hd]; exact ENat.natCast_lt_top d
    have hbd := h2 u v hlt_w
    rw [← hd] at hbd
    have hG_lt : G.edist u v < ⊤ :=
      hbd.trans_lt (by norm_cast; exact ENat.natCast_lt_top (L * d + C))
    rw [← (reachable_of_edist_ne_top hG_lt.ne).coe_dist_eq_edist] at hbd
    have hnat : G.dist u v ≤ L * d + C := by exact_mod_cast hbd
    refine ⟨(d : ℝ), realPathEdist_natCast w hd.symm, hG_lt, ?_⟩
    exact_mod_cast hnat
  · intro y
    obtain ⟨v, hv⟩ := h3 y
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (hv.trans_lt (ENat.natCast_lt_top C)).ne
    rw [← hd, Nat.cast_le] at hv
    refine ⟨v, ?_⟩
    rw [realPathEdist_natCast w hd.symm]
    exact_mod_cast hv

/-- Assuming the Davies–Hatzel–Hickingbotham theorem (`1.5` / `\label{daviesthm}`,
`arXiv:2503.07448`), the bounded line-width/path-width hypothesis in Theorems `1.4` and `1.7`
cannot be omitted, even when real edge weights and changing the vertex map are allowed. -/
theorem weightedlinewidth_requires_hypothesis
    (hdavies : DaviesHatzelHickingbothamHypothesis) :
    ¬ ∃ C' : ℕ,
      ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W},
        G.IsNatGraphQuasiIsometry H 2 1 φ →
        ∃ (w : Sym2 W → ℕ) (ψ : V → W), G.IsWeightedGraphQuasiIsometry H w 1 C' ψ := by
  rintro ⟨C', hC'⟩
  obtain ⟨V, W, G, H, φ, hqi_real, hno_real⟩ :=
    (daviesHatzelHickingbothamHypothesis_iff.mp hdavies) (max C' 1) (by positivity) 1 zero_lt_one
  have hqi_nat : G.IsNatGraphQuasiIsometry H 2 1 φ := by
    rw [isNatGraphQuasiIsometry_iff_isGraphQuasiIsometry]
    have h2 : ((2 : ℕ) : ℝ) = 1 + 1 := by norm_num
    have h1 : ((1 : ℕ) : ℝ) = 1 := by norm_num
    rwa [h2, h1]
  obtain ⟨w, ψ, hψ⟩ := hC' hqi_nat
  have hψ' : G.IsWeightedGraphQuasiIsometry H w 1 (max C' 1) ψ :=
    hψ.mono le_rfl (le_max_left C' 1)
  exact hno_real ⟨fun e ↦ (w e : ℝ), ψ, by simpa using isWeightedGraphQuasiIsometry_to_real hψ'⟩

/-- Exported canonical statement of Conjecture `1.2` (`\label{wildconj}`, `as2.tex:125-129`). -/
theorem wildconj_statement_iff :
    SubdivisionContractionQuasiIsometryConjecture ↔
      ∀ (P : ∀ {V : Type}, SimpleGraph V → Prop),
        (∀ {V : Type} {G : SimpleGraph V}, P G → G.Connected) →
        (∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W},
          P G → IsSubdivisionContraction G H → P H) →
        ∀ L C : ℕ, ∃ C' : ℕ,
          ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W},
            P H → G.IsNatGraphQuasiIsometry H L C φ →
            ∃ (W' : Type) (H' : SimpleGraph W') (ψ : V → W'),
              P H' ∧ G.IsNatGraphQuasiIsometry H' 1 C' ψ :=
  subdivisionContractionQuasiIsometryConjecture_iff

/-- Exported canonical statement of Conjecture `1.6` (`\label{tw2conj}`, `as2.tex:190-193`). -/
theorem tw2conj_statement_iff :
    TreewidthTwoQuasiIsometryConjecture ↔
      ∀ L C : ℕ, ∃ C' k : ℕ,
        ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W},
          H.HasBoundedTreewidth 2 → G.IsNatGraphQuasiIsometry H L C φ →
          ∃ (W' : Type) (H' : SimpleGraph W') (ψ : V → W'),
            H'.HasBoundedTreewidth k ∧ G.IsNatGraphQuasiIsometry H' 1 C' ψ :=
  treewidthTwoQuasiIsometryConjecture_iff

/-! ### 4. Joint non-vacuity checks on genuine domain witnesses -/

/-- Joint non-vacuity check: `(exampleGraphRepaired, hasse ℤ, examplePhi)` simultaneously
satisfies `(1, 3)`-quasi-isometry, surjectivity, `HasIntPathwidthLe 1`, `HasLinewidthLe 1`,
and the absence of any spanning geodesic (`exampleGraphRepaired_no_spanning_geodesic`). -/
theorem joint_nonvacuity_exampleGraphRepaired_hasse :
    exampleGraphRepaired.IsNatGraphQuasiIsometry (hasse ℤ) 1 3 examplePhi ∧
      Function.Surjective examplePhi ∧
      (hasse ℤ).HasIntPathwidthLe 1 ∧
      (hasse ℤ).HasLinewidthLe 1 ∧
      ∀ D : ℕ, ¬ ∃ (I : Set ℤ) (P : IndexedPath exampleGraphRepaired I),
        IsIndexedGeodesic P ∧
        ∀ t : ℤ, exampleGraphRepaired.vertexSetEdist (Set.range P.vert)
          (examplePhi ⁻¹' ({t, t + 1} : Set ℤ)) ≤ (D : ℕ∞) :=
  ⟨exampleGraphRepaired_qi.1, exampleGraphRepaired_qi.2, hasIntPathwidthLe_hasse_int,
    hasLinewidthLe_hasse_int, exampleGraphRepaired_no_spanning_geodesic⟩

/-- Instantiates `weightedline` on the infinite non-spanning-geodesic witness
`examplePhi : exampleGraphRepaired → hasse ℤ`. -/
theorem weightedline_on_exampleGraphRepaired :
    ∃ (C' W : ℕ) (w : Sym2 ℤ → ℕ),
      HasWeightSizeLe (hasse ℤ) w W ∧
      exampleGraphRepaired.IsWeightedGraphQuasiIsometry (hasse ℤ) w 1 C' examplePhi := by
  obtain ⟨C', W, h⟩ := weightedline 1 3 1
  obtain ⟨w, hw1, hw2⟩ := h hasLinewidthLe_hasse_int exampleGraphRepaired_qi.1
  exact ⟨C', W, w, hw1, hw2⟩

private lemma isTree_pathGraph_three : (pathGraph 3).IsTree := by
  have h01 : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 3).Adj 1 2 := by simp [pathGraph_adj]
  have hconn : (pathGraph 3).Connected := by
    refine ⟨fun u v ↦ ?_⟩
    fin_cases u <;> fin_cases v
    · exact Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
    · exact h01.symm.reachable
    · exact Reachable.refl 1
    · exact h12.reachable
    · exact h12.symm.reachable.trans h01.symm.reachable
    · exact h12.symm.reachable
    · exact Reachable.refl 2
  refine ⟨hconn, fun u c hc ↦ ?_⟩
  have hlen : 3 ≤ c.length := hc.three_le_length
  have hnd : c.support.tail.Nodup := hc.support_nodup
  have hcard : c.support.tail.length ≤ 3 := by
    have hsub := hnd.length_le_card
    simpa using hsub
  have hlen_eq : c.length = 3 := by
    have : c.support.tail.length = c.length := by simp
    omega
  cases c with
  | nil => simp at hlen_eq
  | cons hadj1 c1 =>
    rename_i v₁
    cases c1 with
    | nil => simp at hlen_eq
    | cons hadj2 c2 =>
      rename_i v₂
      cases c2 with
      | nil => simp at hlen_eq
      | cons hadj3 c3 =>
        cases c3 with
        | nil =>
          fin_cases u <;> fin_cases v₁ <;> fin_cases v₂ <;>
            simp [pathGraph_adj] at hadj1 hadj2 hadj3
        | cons _ _ => simp at hlen_eq

/-- Joint non-vacuity check for `kerr` and `weightedpathwidth_fin` on `pathGraph 3`. -/
theorem kerr_and_weightedpathwidth_on_pathGraph_three :
    ∃ (C₁ C₂ : ℕ) (V' : Type) (T' : SimpleGraph V') (φ : Fin 3 → V') (w : Sym2 (Fin 3) → ℕ),
      T'.IsTree ∧
      (pathGraph 3).IsNatGraphQuasiIsometry T' 1 C₁ φ ∧
      (pathGraph 3).IsWeightedGraphQuasiIsometry (pathGraph 3) w 1 C₂ id := by
  obtain ⟨C₁, h1⟩ := kerr 1 0
  obtain ⟨V', T', φ, hT', hφ⟩ :=
    h1 isTree_pathGraph_three (isNatGraphQuasiIsometry_id (pathGraph 3))
  obtain ⟨C₂, h2⟩ := weightedpathwidth_fin 1 0 1
  have hpw : (pathGraph 3).HasPathwidthLe 1 :=
    (pathwidth_pathGraph_of_two_le (n := 3) (by decide)) ▸ (pathGraph 3).hasPathwidthLe_pathwidth
  obtain ⟨w, hw⟩ := h2 hpw (isNatGraphQuasiIsometry_id (pathGraph 3))
  exact ⟨C₁, C₂, V', T', φ, w, hT', hφ, hw⟩

/-- Joint non-vacuity check for Section 6 line-decomposition predicates (`connected` `6.1`,
`getupfinal` / `getdownfinal` `6.2`, `IsUpPervasive.of_infinite_subset` `6.3`) on the two-way
infinite path `hasse ℤ` with bags `B t = {t, t + 1}` and initial interval `J = Set.Iic 0`. -/
theorem joint_nonvacuity_hasse_int_line_decomposition :
    let B : ℤ → Set ℤ := fun t ↦ {t, t + 1}
    let J : Set ℤ := Set.Iic 0
    (hasse ℤ).Connected ∧
      (hasse ℤ).IsNowhereNullLineDecomposition ℤ B ∧
      (hasse ℤ).IsLineDecompositionOfWidthLe ℤ B 1 ∧
      IsUpperOpen B ∧
      IsLowerOpen B ∧
      IsInitialInterval J ∧
      J.Nonempty ∧
      Jᶜ.Nonempty ∧
      (∃ v : ℤ, IsSouthernBorderVertex B Jᶜ v) ∧
      (∃ seq : ℕ → ℤ, StrictMono seq ∧
        IsUpfinal (Set.range seq) ∧
        IsUpPervasive B (⋃ i : ℕ, B (seq i)) ∧
        IsUpPervasive B ((⋃ i : ℕ, B (seq i)) \ {0})) := by
  dsimp only
  let B : ℤ → Set ℤ := fun t ↦ {t, t + 1}
  let J : Set ℤ := Set.Iic 0
  have hconn : (hasse ℤ).Connected := isTree_hasse_int.connected
  have hLD : (hasse ℤ).IsLineDecomposition ℤ B := by
    refine (isLineDecomposition_iff).mpr ⟨?_, ?_, ?_⟩
    · ext z; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      exact ⟨z, Set.mem_insert z _⟩
    · intro u v hadj
      rcases hasse_adj.mp hadj with hcov | hcov
      · have hlt : u < v := hcov.lt
        have hv : v = u + 1 := by
          by_contra hne; exact hcov.2 (by omega : u < u + 1) (by omega : u + 1 < v)
        exact ⟨u, Set.mem_insert _ _, Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr hv)⟩
      · have hlt : v < u := hcov.lt
        have hu : u = v + 1 := by
          by_contra hne; exact hcov.2 (by omega : v < v + 1) (by omega : v + 1 < u)
        exact ⟨v, Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr hu), Set.mem_insert _ _⟩
    · intro t₁ t₂ t₃ h12 h23 x ⟨hx1, hx3⟩
      simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hx1 hx3 ⊢
      omega
  have hB_nn : (hasse ℤ).IsNowhereNullLineDecomposition ℤ B :=
    (isNowhereNullLineDecomposition_iff).mpr ⟨hLD, fun t ↦ ⟨t, Set.mem_insert t _⟩⟩
  have hB_w : (hasse ℤ).IsLineDecompositionOfWidthLe ℤ B 1 :=
    (isLineDecompositionOfWidthLe_iff).mpr ⟨hLD, fun t ↦
      ⟨(Set.finite_singleton _).insert _, (Set.ncard_insert_le _ _).trans (by simp)⟩⟩
  have hup_open : IsUpperOpen B := by
    rw [isUpperOpen_iff]
    intro x hx
    obtain ⟨t', ht', y, hyx, hyB⟩ := (isUpPervasive_iff.mp hx).1 (x + 1)
    rw [Set.mem_singleton_iff] at hyx
    subst hyx
    simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hyB
    omega
  have hdown_open : IsLowerOpen B := by
    rw [isLowerOpen_iff]
    intro x hx
    obtain ⟨t', ht', y, hyx, hyB⟩ := (isDownPervasive_iff.mp hx).1 (x - 2)
    rw [Set.mem_singleton_iff] at hyx
    subst hyx
    simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hyB
    omega
  have hJ_init : IsInitialInterval J := by
    rw [isInitialInterval_iff]
    intro i j hij hj
    exact hij.trans hj
  have hJ_ne : J.Nonempty := ⟨0, show (0 : ℤ) ≤ 0 from le_rfl⟩
  have hJc_ne : Jᶜ.Nonempty := ⟨1, by simp [J]⟩
  obtain ⟨hborder, _⟩ := connected hconn hB_nn hB_w hJ_init hJ_ne hJc_ne
  obtain ⟨seq, _, hmono, _, _, _, _, hupfinal, _, hperv, _, hinf⟩ :=
    getupfinal hconn hB_nn hB_w hup_open (0 : ℤ)
  have hsub_inf : ((⋃ i : ℕ, B (seq i)) \ {0}).Infinite :=
    hinf.sdiff (Set.finite_singleton 0)
  have hperv_diff : IsUpPervasive B ((⋃ i : ℕ, B (seq i)) \ {0}) :=
    hperv.of_infinite_subset hLD Set.sdiff_subset hsub_inf
  exact ⟨hconn, hB_nn, hB_w, hup_open, hdown_open, hJ_init, hJ_ne, hJc_ne,
    hborder, seq, hmono, hupfinal, hperv, hperv_diff⟩

/-- Joint non-vacuity check for Section 2 geodesic and local-weighting predicates (`IndexedPath`,
`IsIndexedGeodesic`, `IsIntInterval`, `IsIntCofinal`, `IsWeightedPathGeodesic`, `HasWeightSizeLe`)
on the two-way infinite path `hasse ℤ`. -/
theorem joint_nonvacuity_hasse_int_geodesic_weighting :
    let P : IndexedPath (hasse ℤ) Set.univ :=
      { vert := fun i ↦ i.1
        injective := fun _ _ h ↦ Subtype.ext h
        adj_succ := fun i hi hi1 ↦
          hasse_adj.mpr (.inl ⟨show (⟨i, hi⟩ : Set.univ).1 < (⟨i + 1, hi1⟩ : Set.univ).1 by
            dsimp; omega, fun x hx1 hx2 ↦ by dsimp at hx1 hx2; omega⟩) }
    IsIndexedGeodesic P ∧
      ∃ (w : Sym2 ℤ → ℕ) (K : Set ℤ) (Q : IndexedPath (hasse ℤ) K) (J : Set ℤ)
        (_ : J ⊆ Set.univ) (k : J → K),
        HasWeightSizeLe (hasse ℤ) w (32 * 4 ^ 4) ∧
        IsIntInterval K ∧
        IsIntCofinal J Set.univ ∧
        IsWeightedPathGeodesic w Q := by
  dsimp only
  let P : IndexedPath (hasse ℤ) Set.univ :=
    { vert := fun i ↦ i.1
      injective := fun _ _ h ↦ Subtype.ext h
      adj_succ := fun i hi hi1 ↦
        hasse_adj.mpr (.inl ⟨show (⟨i, hi⟩ : Set.univ).1 < (⟨i + 1, hi1⟩ : Set.univ).1 by
          dsimp; omega, fun x hx1 hx2 ↦ by dsimp at hx1 hx2; omega⟩) }
  have hP : IsIndexedGeodesic P := by
    rw [isIndexedGeodesic_iff]
    refine ⟨(isIntInterval_iff _).mpr fun _ _ _ _ _ _ _ ↦ trivial, fun i j ↦ ?_⟩
    change (hasse ℤ).edist i.1 j.1 = ((j.1 - i.1).natAbs : ℕ∞)
    have hreach : (hasse ℤ).Reachable i.1 j.1 := isTree_hasse_int.connected i.1 j.1
    rw [← hreach.coe_dist_eq_edist, dist_hasse_int]
    exact congrArg Nat.cast (by rw [← Int.natAbs_neg (i.1 - j.1), neg_sub])
  have hguard : (Set.univ : Set ℤ).Subsingleton ∨
      ∀ (i : ℤ) (_ : i ∈ (Set.univ : Set ℤ)),
        ∃ x : ℤ, (hasse ℤ).Adj (P.vert ⟨i, trivial⟩) x :=
    Or.inr fun i _ ↦ ⟨i + 1, hasse_adj.mpr
      (.inl ⟨show P.vert ⟨i, trivial⟩ < i + 1 by dsimp [P]; omega,
        fun x hx1 hx2 ↦ by dsimp [P] at hx1; omega⟩)⟩
  obtain ⟨w, K, Q, J, hJI, k, hw, hK, hcof, _, _, hwQ, _⟩ :=
    fixgeo0 (by omega : 4 ≤ 4)
      ((isNatGraphQuasiIsometry_id (hasse ℤ)).mono (by omega : 1 ≤ 4 - 1) (by omega : 0 ≤ 4))
      ⟨0, trivial⟩ hP hguard
  exact ⟨hP, w, K, Q, J, hJI, k, hw, hK, hcof, hwQ⟩

/-- Non-vacuity producer witness for `IsAdditiveBounder`: by `weightedline`, every class of graphs
of line-width at most `k` admits an additive bounder `κ : ℕ → ℕ`. -/
theorem exists_isAdditiveBounder_hasLinewidthLe (k : ℕ) :
    ∃ κ : ℕ → ℕ,
      IsAdditiveBounder.{u, v} (fun {W : Type u} (H : SimpleGraph W) ↦ H.HasLinewidthLe k) κ := by
  have h : ∀ c : ℕ, ∃ m : ℕ,
      ∀ {V : Type v} {W : Type u} {G : SimpleGraph V} {H : SimpleGraph W} {φ : V → W},
        H.HasLinewidthLe k → G.IsNatGraphQuasiIsometry H (c - 1) c φ →
        ∃ w : Sym2 W → ℕ, HasWeightSizeLe H w m ∧ G.IsWeightedGraphQuasiIsometry H w 1 m φ := by
    intro c
    obtain ⟨C', W, hCW⟩ := weightedline.{u, v} (c - 1) c k
    refine ⟨max C' W, fun hH hφ ↦ ?_⟩
    obtain ⟨w, hw, hqi⟩ := hCW hH hφ
    exact ⟨w, hw.mono (le_max_right C' W), hqi.mono le_rfl (le_max_left C' W)⟩
  choose κ hκ using h
  exact ⟨κ, (isAdditiveBounder_iff _ _).mpr fun c _ _ _ _ _ _ hH hφ ↦ hκ c hH hφ⟩

end Papers.arxiv_2509_09031
