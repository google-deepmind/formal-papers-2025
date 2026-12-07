module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Naudts, Jun Zhang, "Pairs of Subspaces,
   Split Quaternions and the Modular Operator", arXiv:2501.04010 (v2),
   https://arxiv.org/abs/2501.04010. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04010.ComplexifiedHilbert
public import Papers.arxiv_2501_04010.EuclideanExample
public import Papers.arxiv_2501_04010.SplitQuaternionGroup

/-!
# Doubled Subspaces, Generic Position, and Antilinear Polar Decomposition

Formalization of Section 3.6 (doubled subspaces, Proposition 3.2 with Section 3.6 note repair and
counterexample, and Proposition 3.3) of Jan Naudts and Jun Zhang,
*Pairs of Subspaces, Split Quaternions and the Modular Operator* (`arXiv:2501.04010v2`),
under standard Lean axioms.

* Doubled subspaces $\mathscr{K}_\oplus = K \oplus K^\perp$,
  $\mathscr{L}_\oplus = L \oplus L^\perp$ (`kPlusSubmodule`, `lPlusSubmodule`, `kPlus`, `lPlus`)
  and block projections $\hat p = \mathrm{diag}(P, 1 - P)$, $\hat q = \mathrm{diag}(Q, 1 - Q)$.
* Proposition 3.2, Section 3.6 note generic-position equivalences
  (`isGenericPair_kPlusSubmodule_iff`, `kPlusSubmodule_inf_orthogonal_eq_iff`,
  `kPlusSubmodule_pairwise_inf_eq_bot_iff`), unconditional `sesqForm` orthogonality, $\mathbb{R}^3$
  counterexample and universal negations (`not_forall_kPlusSubmodule_inf_orthogonal_eq_bot`,
  `not_forall_finiteDimensional_kPlusSubmodule_inf_orthogonal_eq_bot`,
  `not_forall_finiteDimensional_orthogonal_kPlusSubmodule_inf_eq_bot`), and $\mathbb{R}^2$
  non-degenerate generic-pair witnesses.
* Proposition 3.3: antilinear polar decomposition $\hat p - \hat q = \hat m [T : 0]$ and
  uniqueness (`polar_decomposition_antilinearOp_sub`).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_04010

open ContinuousLinearMap
open scoped InnerProduct InnerProductSpace

/-! ### Section 3.6: Doubled Subspaces and Orthogonal Projections $\hat p, \hat q$ -/

section DoubledSubspaces

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The real subspace $\mathscr{K}_\oplus = K \oplus K^\perp \subseteq V \times V$. -/
def kPlusSubmodule (K : Submodule ℝ V) : Submodule ℝ (WithLp 2 (V × V)) where
  carrier := {w | w.fst ∈ K ∧ w.snd ∈ Kᗮ}
  zero_mem' := ⟨K.zero_mem, Kᗮ.zero_mem⟩
  add_mem' hx hy := ⟨K.add_mem hx.1 hy.1, Kᗮ.add_mem hx.2 hy.2⟩
  smul_mem' c _ hx := ⟨K.smul_mem c hx.1, Kᗮ.smul_mem c hx.2⟩

theorem kPlusSubmodule_def (K : Submodule ℝ V) :
    (kPlusSubmodule K : Set (WithLp 2 (V × V))) = {w | w.fst ∈ K ∧ w.snd ∈ Kᗮ} := by rfl

@[simp, grind =]
theorem mem_kPlusSubmodule_iff {K : Submodule ℝ V} {w : WithLp 2 (V × V)} :
    w ∈ kPlusSubmodule K ↔ w.fst ∈ K ∧ w.snd ∈ Kᗮ := Iff.rfl

/-- The real subspace $\mathscr{L}_\oplus = L \oplus L^\perp \subseteq V \times V$. -/
def lPlusSubmodule (L : Submodule ℝ V) : Submodule ℝ (WithLp 2 (V × V)) := kPlusSubmodule L

theorem lPlusSubmodule_def (L : Submodule ℝ V) : lPlusSubmodule L = kPlusSubmodule L := by rfl

@[simp, grind =]
theorem mem_lPlusSubmodule_iff {L : Submodule ℝ V} {w : WithLp 2 (V × V)} :
    w ∈ lPlusSubmodule L ↔ w.fst ∈ L ∧ w.snd ∈ Lᗮ := Iff.rfl

theorem isClosed_kPlusSubmodule (K : Submodule ℝ V) [K.HasOrthogonalProjection] :
    IsClosed (kPlusSubmodule K : Set (WithLp 2 (V × V))) :=
  ((Submodule.isClosed_of_hasOrthogonalProjection K).preimage
      (WithLp.fstL 2 ℝ V V).continuous).inter
    ((Submodule.isClosed_orthogonal K).preimage (WithLp.sndL 2 ℝ V V).continuous)

scoped instance instHasOrthogonalProjectionKPlusSubmodule [CompleteSpace V] (K : Submodule ℝ V)
    [K.HasOrthogonalProjection] : (kPlusSubmodule K).HasOrthogonalProjection :=
  Submodule.hasOrthogonalProjection_iff_isClosed.2 (isClosed_kPlusSubmodule K)

scoped instance instHasOrthogonalProjectionLPlusSubmodule [CompleteSpace V] (L : Submodule ℝ V)
    [L.HasOrthogonalProjection] : (lPlusSubmodule L).HasOrthogonalProjection :=
  instHasOrthogonalProjectionKPlusSubmodule L

/-- Block projection $\hat p = \mathrm{diag}(P, 1 - P)$ on `WithLp 2 (V × V)`. -/
def phat (P : V →L[ℝ] V) : WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V) := blockOp P 0 0 (1 - P)

theorem phat_def (P : V →L[ℝ] V) : phat P = blockOp P 0 0 (1 - P) := by rfl

@[simp, grind =]
theorem phat_apply (P : V →L[ℝ] V) (w : WithLp 2 (V × V)) :
    phat P w = WithLp.toLp 2 (P w.fst, w.snd - P w.snd) := by simp [phat_def]

/-- Block projection $\hat q = \mathrm{diag}(Q, 1 - Q)$ on `WithLp 2 (V × V)`. -/
def qhat (Q : V →L[ℝ] V) : WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V) := phat Q

theorem qhat_def (Q : V →L[ℝ] V) : qhat Q = phat Q := by rfl

@[simp, grind =]
theorem qhat_apply (Q : V →L[ℝ] V) (w : WithLp 2 (V × V)) :
    qhat Q w = WithLp.toLp 2 (Q w.fst, w.snd - Q w.snd) := by simp [qhat_def]

private lemma starProjection_eq_of_mem_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Submodule ℝ E) [U.HasOrthogonalProjection]
    {A : E →L[ℝ] E} (hmem : ∀ x, A x ∈ U) (horth : ∀ x, x - A x ∈ Uᗮ) :
    U.starProjection = A := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have h1 : U.starProjection (A x) = A x := Submodule.starProjection_eq_self_iff.2 (hmem x)
  have h2 : U.starProjection (x - A x) = 0 :=
    LinearMap.mem_ker.1 (Submodule.ker_starProjection U ▸ horth x)
  conv_lhs => rw [(add_sub_cancel (A x) x).symm]
  rw [map_add, h1, h2, add_zero]

section CompleteDoubled

variable [CompleteSpace V]

theorem isStarProjection_phat {P : V →L[ℝ] V} (hP : IsStarProjection P) :
    IsStarProjection (phat P) where
  isIdempotentElem := by
    rw [IsIdempotentElem, phat_def, blockOp_mul_blockOp]
    simp [← mul_def, hP.isIdempotentElem.eq, hP.one_sub.isIdempotentElem.eq]
  isSelfAdjoint := by
    rw [phat_def, isSelfAdjoint_blockOp_iff]
    exact ⟨hP.isSelfAdjoint, hP.one_sub.isSelfAdjoint, by simp⟩

theorem isStarProjection_qhat {Q : V →L[ℝ] V} (hQ : IsStarProjection Q) :
    IsStarProjection (qhat Q) :=
  qhat_def Q ▸ isStarProjection_phat hQ

theorem starProjection_kPlusSubmodule (K : Submodule ℝ V) [K.HasOrthogonalProjection] :
    (kPlusSubmodule K).starProjection = phat K.starProjection := by
  refine starProjection_eq_of_mem_sub (kPlusSubmodule K) (fun w ↦ ⟨by simp, by simp⟩) fun w ↦ ?_
  rw [Submodule.mem_orthogonal]
  rintro u ⟨huK, huKorth⟩
  have h1 : ⟪u.fst, (w - phat K.starProjection w).fst⟫_ℝ = 0 := by
    simpa [sub_apply] using
      (K.mem_orthogonal _).1 (K.sub_starProjection_mem_orthogonal w.fst) u.fst huK
  have h2 : ⟪u.snd, (w - phat K.starProjection w).snd⟫_ℝ = 0 := by
    simpa [sub_apply, sub_sub_cancel, real_inner_comm] using
      (K.mem_orthogonal u.snd).1 huKorth _ (Submodule.starProjection_apply_mem K w.snd)
  change ⟪u.fst, (w - phat K.starProjection w).fst⟫_ℝ +
    ⟪u.snd, (w - phat K.starProjection w).snd⟫_ℝ = 0
  rw [h1, h2, add_zero]

theorem starProjection_lPlusSubmodule (L : Submodule ℝ V) [L.HasOrthogonalProjection] :
    (lPlusSubmodule L).starProjection = qhat L.starProjection :=
  (starProjection_kPlusSubmodule L).trans (qhat_def L.starProjection).symm

theorem starProjection_orthogonal_kPlusSubmodule (K : Submodule ℝ V)
    [K.HasOrthogonalProjection] :
    (kPlusSubmodule K)ᗮ.starProjection = 1 - phat K.starProjection := by
  rw [Submodule.starProjection_orthogonal', starProjection_kPlusSubmodule]

theorem starProjection_orthogonal_kPlusSubmodule_eq_blockOp (K : Submodule ℝ V)
    [K.HasOrthogonalProjection] :
    (kPlusSubmodule K)ᗮ.starProjection =
      blockOp (1 - K.starProjection) 0 0 K.starProjection := by
  rw [starProjection_orthogonal_kPlusSubmodule, phat_def, ← blockOp_one, ← blockOp_sub]; simp

theorem starProjection_orthogonal_lPlusSubmodule_eq_blockOp (L : Submodule ℝ V)
    [L.HasOrthogonalProjection] :
    (lPlusSubmodule L)ᗮ.starProjection =
      blockOp (1 - L.starProjection) 0 0 L.starProjection :=
  starProjection_orthogonal_kPlusSubmodule_eq_blockOp L

theorem mem_orthogonal_kPlusSubmodule_iff (K : Submodule ℝ V) [K.HasOrthogonalProjection]
    {w : WithLp 2 (V × V)} :
    w ∈ (kPlusSubmodule K)ᗮ ↔ w.fst ∈ Kᗮ ∧ w.snd ∈ K := by
  rw [← Submodule.ker_starProjection, LinearMap.mem_ker, coe_coe,
    starProjection_kPlusSubmodule, phat_apply]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hw1, hw2⟩ ↦ ?_⟩
  · rw [← Submodule.ker_starProjection]; exact LinearMap.mem_ker.2 (congrArg WithLp.fst h)
  · exact Submodule.starProjection_eq_self_iff.1 (sub_eq_zero.1 (congrArg WithLp.snd h)).symm
  · have hfst : K.starProjection w.fst = 0 :=
      LinearMap.mem_ker.1 (Submodule.ker_starProjection K ▸ hw1)
    have hsnd : w.snd - K.starProjection w.snd = 0 := by
      rw [Submodule.starProjection_eq_self_iff.2 hw2, sub_self]
    exact WithLp.ofLp_injective 2 (Prod.ext hfst hsnd)

theorem mem_orthogonal_lPlusSubmodule_iff (L : Submodule ℝ V) [L.HasOrthogonalProjection]
    {w : WithLp 2 (V × V)} :
    w ∈ (lPlusSubmodule L)ᗮ ↔ w.fst ∈ Lᗮ ∧ w.snd ∈ L :=
  mem_orthogonal_kPlusSubmodule_iff L

/-- The real subspace $\mathscr{K}_\oplus = K \oplus K^\perp$ viewed inside $\mathscr{H}$. -/
def kPlus (K L : Submodule ℝ V) [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]
    (hKL : IsCompl K L) : Submodule ℝ (ComplexifiedHilbert K L hKL) where
  carrier := {z | z.fst ∈ K ∧ z.snd ∈ Kᗮ}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' hx hy := ⟨by simpa using K.add_mem hx.1 hy.1, by simpa using Kᗮ.add_mem hx.2 hy.2⟩
  smul_mem' c z hz := ⟨by simpa [ComplexifiedHilbert.fst_def] using K.smul_mem c hz.1,
    by simpa [ComplexifiedHilbert.snd_def] using Kᗮ.smul_mem c hz.2⟩

theorem kPlus_def (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    (kPlus K L hKL : Set (ComplexifiedHilbert K L hKL)) = {z | z.fst ∈ K ∧ z.snd ∈ Kᗮ} := by rfl

@[simp, grind =]
theorem mem_kPlus_iff {K L : Submodule ℝ V} [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] {hKL : IsCompl K L} {z : ComplexifiedHilbert K L hKL} :
    z ∈ kPlus K L hKL ↔ z.fst ∈ K ∧ z.snd ∈ Kᗮ := Iff.rfl

/-- The real subspace $\mathscr{L}_\oplus = L \oplus L^\perp$ viewed inside $\mathscr{H}$. -/
def lPlus (K L : Submodule ℝ V) [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]
    (hKL : IsCompl K L) : Submodule ℝ (ComplexifiedHilbert K L hKL) where
  carrier := {z | z.fst ∈ L ∧ z.snd ∈ Lᗮ}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' hx hy := ⟨by simpa using L.add_mem hx.1 hy.1, by simpa using Lᗮ.add_mem hx.2 hy.2⟩
  smul_mem' c z hz := ⟨by simpa [ComplexifiedHilbert.fst_def] using L.smul_mem c hz.1,
    by simpa [ComplexifiedHilbert.snd_def] using Lᗮ.smul_mem c hz.2⟩

theorem lPlus_def (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    (lPlus K L hKL : Set (ComplexifiedHilbert K L hKL)) = {z | z.fst ∈ L ∧ z.snd ∈ Lᗮ} := by rfl

@[simp, grind =]
theorem mem_lPlus_iff {K L : Submodule ℝ V} [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] {hKL : IsCompl K L} {z : ComplexifiedHilbert K L hKL} :
    z ∈ lPlus K L hKL ↔ z.fst ∈ L ∧ z.snd ∈ Lᗮ := Iff.rfl

end CompleteDoubled

end DoubledSubspaces

/-! ### Section 3.6 (Proposition 3.2): Sums, Intersections, Generic Position,
  and Cross-Intersection Note -/

section Proposition3_2

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem kPlusSubmodule_sup_eq_top (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    kPlusSubmodule K ⊔ kPlusSubmodule L = ⊤ := by
  rw [eq_top_iff]; intro w _
  rcases Submodule.mem_sup.1 (hKL.codisjoint.eq_top ▸ Submodule.mem_top : w.fst ∈ K ⊔ L) with
    ⟨u, hu, v, hv, huv⟩
  rcases Submodule.mem_sup.1
    ((orthogonal_sup_orthogonal_eq_top K L hKL) ▸ Submodule.mem_top : w.snd ∈ Kᗮ ⊔ Lᗮ) with
    ⟨y, hy, z, hz, hyz⟩
  have hw : WithLp.toLp 2 (u, y) + WithLp.toLp 2 (v, z) = w :=
    WithLp.ofLp_injective 2 (Prod.ext huv hyz)
  exact hw ▸ Submodule.add_mem_sup ⟨hu, hy⟩ ⟨hv, hz⟩

theorem kPlusSubmodule_sup_lPlusSubmodule (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    kPlusSubmodule K ⊔ lPlusSubmodule L = ⊤ :=
  kPlusSubmodule_sup_eq_top K L hKL

theorem kPlus_sup_lPlus_eq_top (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    kPlus K L hKL ⊔ lPlus K L hKL = ⊤ := by
  rw [eq_top_iff]; intro z _
  have hz : z.toProd ∈ kPlusSubmodule K ⊔ lPlusSubmodule L :=
    (kPlusSubmodule_sup_lPlusSubmodule K L hKL).symm ▸ Submodule.mem_top
  rcases Submodule.mem_sup.1 hz with ⟨u, hu, v, hv, huv⟩
  have hz_eq : (⟨u⟩ : ComplexifiedHilbert K L hKL) + ⟨v⟩ = z := by
    ext <;> simp [ComplexifiedHilbert.fst_def, ComplexifiedHilbert.snd_def, huv]
  exact hz_eq ▸ Submodule.add_mem_sup
    (by simpa [ComplexifiedHilbert.fst_def, ComplexifiedHilbert.snd_def] using hu)
    (by simpa [ComplexifiedHilbert.fst_def, ComplexifiedHilbert.snd_def] using hv)

theorem orthogonal_kPlusSubmodule_sup_eq_top (K L : Submodule ℝ V)
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    (kPlusSubmodule K)ᗮ ⊔ (kPlusSubmodule L)ᗮ = ⊤ := by
  rw [eq_top_iff]; intro w _
  rcases Submodule.mem_sup.1
    ((orthogonal_sup_orthogonal_eq_top K L hKL) ▸ Submodule.mem_top : w.fst ∈ Kᗮ ⊔ Lᗮ) with
    ⟨u, hu, v, hv, huv⟩
  rcases Submodule.mem_sup.1 (hKL.codisjoint.eq_top ▸ Submodule.mem_top : w.snd ∈ K ⊔ L) with
    ⟨y, hy, z, hz, hyz⟩
  have hw : WithLp.toLp 2 (u, y) + WithLp.toLp 2 (v, z) = w :=
    WithLp.ofLp_injective 2 (Prod.ext huv hyz)
  exact hw ▸ Submodule.add_mem_sup
    ((mem_orthogonal_kPlusSubmodule_iff K).2 ⟨hu, hy⟩)
    ((mem_orthogonal_kPlusSubmodule_iff L).2 ⟨hv, hz⟩)

omit [CompleteSpace V] in
theorem kPlusSubmodule_inf_eq_bot (K L : Submodule ℝ V) (hKL : IsCompl K L) :
    kPlusSubmodule K ⊓ kPlusSubmodule L = ⊥ := by
  rw [eq_bot_iff]; rintro w ⟨⟨hK1, hK2⟩, ⟨hL1, hL2⟩⟩
  have h1 : w.fst ∈ K ⊓ L := ⟨hK1, hL1⟩
  have h2 : w.snd ∈ Kᗮ ⊓ Lᗮ := ⟨hK2, hL2⟩
  rw [disjoint_iff.1 hKL.disjoint, Submodule.mem_bot] at h1
  rw [orthogonal_inf_orthogonal_eq_bot K L hKL.codisjoint.eq_top, Submodule.mem_bot] at h2
  exact (Submodule.mem_bot ℝ).2 (WithLp.ofLp_injective 2 (Prod.ext h1 h2))

omit [CompleteSpace V] in
theorem kPlusSubmodule_inf_lPlusSubmodule (K L : Submodule ℝ V) (hKL : IsCompl K L) :
    kPlusSubmodule K ⊓ lPlusSubmodule L = ⊥ :=
  kPlusSubmodule_inf_eq_bot K L hKL

theorem kPlus_inf_lPlus_eq_bot (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    kPlus K L hKL ⊓ lPlus K L hKL = ⊥ := by
  rw [eq_bot_iff]; rintro z ⟨hzK, hzL⟩
  simp only [SetLike.mem_coe, mem_kPlus_iff, ComplexifiedHilbert.fst_def,
    ComplexifiedHilbert.snd_def] at hzK
  simp only [SetLike.mem_coe, mem_lPlus_iff, ComplexifiedHilbert.fst_def,
    ComplexifiedHilbert.snd_def] at hzL
  have hmem : z.toProd ∈ kPlusSubmodule K ⊓ lPlusSubmodule L := ⟨hzK, hzL⟩
  rw [kPlusSubmodule_inf_lPlusSubmodule K L hKL, Submodule.mem_bot] at hmem
  exact (Submodule.mem_bot ℝ).2 (by ext <;> simp [ComplexifiedHilbert.fst_def,
    ComplexifiedHilbert.snd_def, hmem])

theorem orthogonal_kPlusSubmodule_inf_eq_bot (K L : Submodule ℝ V)
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    (kPlusSubmodule K)ᗮ ⊓ (kPlusSubmodule L)ᗮ = ⊥ :=
  orthogonal_inf_orthogonal_eq_bot _ _ (kPlusSubmodule_sup_eq_top K L hKL)

theorem isGenericPair_kPlusSubmodule_iff (K L : Submodule ℝ V)
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] :
    IsGenericPair (kPlusSubmodule K) (lPlusSubmodule L) ↔ IsGenericPair K L := by
  have hfst (U W : Submodule ℝ (WithLp 2 (V × V))) (hUW : U ⊓ W = ⊥) :
      {x : V | WithLp.toLp 2 (x, (0 : V)) ∈ U ∧ WithLp.toLp 2 (x, (0 : V)) ∈ W} ⊆ {0} := by
    intro x ⟨h1, h2⟩
    have hm : WithLp.toLp 2 (x, (0 : V)) ∈ U ⊓ W := ⟨h1, h2⟩
    rw [hUW, Submodule.mem_bot] at hm; exact congrArg WithLp.fst hm
  have hprod (A B : Submodule ℝ V) (hA : A = ⊥) (hB : B = ⊥) : A.prod B = ⊥ := by
    rw [eq_bot_iff]; rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [hA, SetLike.mem_coe, Submodule.mem_bot] at hx
    rw [hB, SetLike.mem_coe, Submodule.mem_bot] at hy
    exact (Submodule.mem_bot ℝ).2 (Prod.ext hx hy)
  have hmk (A B : Submodule ℝ V) (hAB : A.prod B = ⊥) {w : WithLp 2 (V × V)}
      (h1 : w.fst ∈ A) (h2 : w.snd ∈ B) : w ∈ (⊥ : Submodule ℝ (WithLp 2 (V × V))) := by
    have hm : (w.fst, w.snd) ∈ A.prod B := ⟨h1, h2⟩
    rw [hAB, Submodule.mem_bot] at hm
    exact (Submodule.mem_bot ℝ).2 (WithLp.ofLp_injective 2 hm)
  rw [isGenericPair_iff, isGenericPair_iff]
  refine ⟨fun ⟨h00, h01, h10, h11⟩ ↦ ⟨?_, ?_, ?_, ?_⟩,
    fun ⟨h00, h01, h10, h11⟩ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · exact eq_bot_iff.2 fun x ⟨hxK, hxL⟩ ↦
      hfst _ _ h00 ⟨⟨hxK, Kᗮ.zero_mem⟩, ⟨hxL, Lᗮ.zero_mem⟩⟩
  · exact eq_bot_iff.2 fun x ⟨hxK, hxL⟩ ↦
      hfst _ _ h01 ⟨⟨hxK, Kᗮ.zero_mem⟩, (mem_orthogonal_lPlusSubmodule_iff L).2 ⟨hxL, L.zero_mem⟩⟩
  · exact eq_bot_iff.2 fun x ⟨hxK, hxL⟩ ↦
      hfst _ _ h10 ⟨(mem_orthogonal_kPlusSubmodule_iff K).2 ⟨hxK, K.zero_mem⟩, ⟨hxL, Lᗮ.zero_mem⟩⟩
  · exact eq_bot_iff.2 fun x ⟨hxK, hxL⟩ ↦ hfst _ _ h11
      ⟨(mem_orthogonal_kPlusSubmodule_iff K).2 ⟨hxK, K.zero_mem⟩,
       (mem_orthogonal_lPlusSubmodule_iff L).2 ⟨hxL, L.zero_mem⟩⟩
  · exact eq_bot_iff.2 fun w ⟨hwK, hwL⟩ ↦
      hmk _ _ (hprod _ _ h00 h11) ⟨hwK.1, hwL.1⟩ ⟨hwK.2, hwL.2⟩
  · exact eq_bot_iff.2 fun w ⟨hwK, hwL⟩ ↦ by
      rw [SetLike.mem_coe, mem_orthogonal_lPlusSubmodule_iff L] at hwL
      exact hmk _ _ (hprod _ _ h01 h10) ⟨hwK.1, hwL.1⟩ ⟨hwK.2, hwL.2⟩
  · exact eq_bot_iff.2 fun w ⟨hwK, hwL⟩ ↦ by
      rw [SetLike.mem_coe, mem_orthogonal_kPlusSubmodule_iff K] at hwK
      exact hmk _ _ (hprod _ _ h10 h01) ⟨hwK.1, hwL.1⟩ ⟨hwK.2, hwL.2⟩
  · exact eq_bot_iff.2 fun w ⟨hwK, hwL⟩ ↦ by
      rw [SetLike.mem_coe, mem_orthogonal_kPlusSubmodule_iff K] at hwK
      rw [SetLike.mem_coe, mem_orthogonal_lPlusSubmodule_iff L] at hwL
      exact hmk _ _ (hprod _ _ h11 h00) ⟨hwK.1, hwL.1⟩ ⟨hwK.2, hwL.2⟩

theorem kPlusSubmodule_inf_orthogonal_eq_iff (K L : Submodule ℝ V)
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    kPlusSubmodule K ⊓ (kPlusSubmodule L)ᗮ = ⊥ ↔ IsGenericPair K L := by
  have h00 : K ⊓ L = ⊥ := disjoint_iff.1 hKL.disjoint
  have h11 : Kᗮ ⊓ Lᗮ = ⊥ := orthogonal_inf_orthogonal_eq_bot K L hKL.codisjoint.eq_top
  rw [isGenericPair_iff, eq_bot_iff]
  refine ⟨fun h ↦ ⟨h00, eq_bot_iff.2 fun x hx ↦ ?_, eq_bot_iff.2 fun y hy ↦ ?_, h11⟩,
    fun ⟨_, hKLorth, hKorthL, _⟩ w ⟨hwK, hwL⟩ ↦ ?_⟩
  · have hmem : WithLp.toLp 2 (x, (0 : V)) ∈ kPlusSubmodule K ⊓ (kPlusSubmodule L)ᗮ :=
      ⟨⟨hx.1, Kᗮ.zero_mem⟩, (mem_orthogonal_kPlusSubmodule_iff L).2 ⟨hx.2, L.zero_mem⟩⟩
    exact (Submodule.mem_bot ℝ).2 (congrArg WithLp.fst ((Submodule.mem_bot ℝ).1 (h hmem)))
  · have hmem : WithLp.toLp 2 ((0 : V), y) ∈ kPlusSubmodule K ⊓ (kPlusSubmodule L)ᗮ :=
      ⟨⟨K.zero_mem, hy.1⟩, (mem_orthogonal_kPlusSubmodule_iff L).2 ⟨Lᗮ.zero_mem, hy.2⟩⟩
    exact (Submodule.mem_bot ℝ).2 (congrArg WithLp.snd ((Submodule.mem_bot ℝ).1 (h hmem)))
  · rw [SetLike.mem_coe, mem_orthogonal_kPlusSubmodule_iff L] at hwL
    have h1 : w.fst ∈ K ⊓ Lᗮ := ⟨hwK.1, hwL.1⟩
    have h2 : w.snd ∈ Kᗮ ⊓ L := ⟨hwK.2, hwL.2⟩
    rw [hKLorth, Submodule.mem_bot] at h1; rw [hKorthL, Submodule.mem_bot] at h2
    exact (Submodule.mem_bot ℝ).2 (WithLp.ofLp_injective 2 (Prod.ext h1 h2))

theorem orthogonal_kPlusSubmodule_inf_eq_iff (K L : Submodule ℝ V)
    [K.HasOrthogonalProjection] (hKL : IsCompl K L) :
    (kPlusSubmodule K)ᗮ ⊓ kPlusSubmodule L = ⊥ ↔ IsGenericPair K L := by
  rw [inf_comm, kPlusSubmodule_inf_orthogonal_eq_iff L K hKL.symm, isGenericPair_iff,
    isGenericPair_iff]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [inf_comm] at h1 h2 h3 h4 ⊢ <;> assumption

theorem kPlusSubmodule_pairwise_inf_eq_bot_iff (K L : Submodule ℝ V)
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    (kPlusSubmodule K ⊓ kPlusSubmodule L = ⊥ ∧
        kPlusSubmodule K ⊓ (kPlusSubmodule K)ᗮ = ⊥ ∧
        kPlusSubmodule K ⊓ (kPlusSubmodule L)ᗮ = ⊥ ∧
        kPlusSubmodule L ⊓ (kPlusSubmodule K)ᗮ = ⊥ ∧
        kPlusSubmodule L ⊓ (kPlusSubmodule L)ᗮ = ⊥ ∧
        (kPlusSubmodule K)ᗮ ⊓ (kPlusSubmodule L)ᗮ = ⊥) ↔
      IsGenericPair K L := by
  refine ⟨fun ⟨_, _, h3, _⟩ ↦ (kPlusSubmodule_inf_orthogonal_eq_iff K L hKL).1 h3, fun hg ↦ ?_⟩
  exact ⟨kPlusSubmodule_inf_eq_bot K L hKL, (kPlusSubmodule K).inf_orthogonal_eq_bot,
    (kPlusSubmodule_inf_orthogonal_eq_iff K L hKL).2 hg,
    by rw [inf_comm]; exact (orthogonal_kPlusSubmodule_inf_eq_iff K L hKL).2 hg,
    (kPlusSubmodule L).inf_orthogonal_eq_bot, orthogonal_kPlusSubmodule_inf_eq_bot K L hKL⟩

/-- Valid `sesqForm`-orthogonal complement property matching the paper's proof on lines
1779--1805 (`kms24v5.tex`): any vector in $\mathscr{K}_\oplus$ complex-orthogonal to
$\mathscr{L}_\oplus$ is zero. -/
theorem eq_zero_of_mem_kPlus_of_forall_sesqForm_lPlus_eq_zero {K L : Submodule ℝ V}
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] {hKL : IsCompl K L}
    {z : ComplexifiedHilbert K L hKL} (hz : z ∈ kPlus K L hKL)
    (horth : ∀ w ∈ lPlus K L hKL, sesqForm K L hKL z w = 0) : z = 0 := by
  rcases mem_kPlus_iff.1 hz with ⟨hxK, hyKorth⟩
  let J := opJ K.starProjection L.starProjection
  have hJyL : J z.snd ∈ L := by
    rw [← map_opJ_right K L hKL] at hyKorth
    rcases Submodule.mem_map.1 hyKorth with ⟨u, hu, huJ⟩
    simpa [J, ← huJ, opJ_apply_opJ_apply K L hKL] using hu
  have hJxLorth : J z.fst ∈ Lᗮ := by
    rw [← map_opJ_left K L hKL]; exact Submodule.mem_map_of_mem hxK
  have him1 := congrArg Complex.im (horth (mkComplexified K L hKL (J z.snd) 0) (by simp [hJyL]))
  have him2 := congrArg Complex.im
    (horth (mkComplexified K L hKL 0 (J z.fst)) (by simp [hJxLorth]))
  rw [symplecticForm_eq_im_sesqForm, symplecticForm_def] at him1 him2
  simp only [fst_mkComplexified, snd_mkComplexified, map_zero, inner_zero_right, zero_sub,
    Complex.zero_im, neg_eq_zero] at him1
  simp only [fst_mkComplexified, snd_mkComplexified, inner_zero_right, sub_zero, Complex.zero_im,
    J, opJ_apply_opJ_apply K L hKL] at him2
  have hy0 : z.snd = 0 := by
    simpa [J, opJ_apply_opJ_apply K L hKL] using congrArg J (inner_self_eq_zero.1 him1)
  have hx0 : z.fst = 0 := inner_self_eq_zero.1 him2
  ext <;> simp [hx0, hy0]

/-- Symmetric `sesqForm`-orthogonal complement property: any vector in $\mathscr{L}_\oplus$
complex-orthogonal to $\mathscr{K}_\oplus$ is zero. -/
theorem eq_zero_of_mem_lPlus_of_forall_sesqForm_kPlus_eq_zero {K L : Submodule ℝ V}
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] {hKL : IsCompl K L}
    {z : ComplexifiedHilbert K L hKL} (hz : z ∈ lPlus K L hKL)
    (horth : ∀ w ∈ kPlus K L hKL, sesqForm K L hKL z w = 0) : z = 0 := by
  rcases mem_lPlus_iff.1 hz with ⟨hxL, hyLorth⟩
  let J := opJ K.starProjection L.starProjection
  have hJyK : J z.snd ∈ K := by
    rw [← map_opJ_left K L hKL] at hyLorth
    rcases Submodule.mem_map.1 hyLorth with ⟨u, hu, huJ⟩
    simpa [J, ← huJ, opJ_apply_opJ_apply K L hKL] using hu
  have hJxKorth : J z.fst ∈ Kᗮ := by
    rw [← map_opJ_right K L hKL]; exact Submodule.mem_map_of_mem hxL
  have him1 := congrArg Complex.im (horth (mkComplexified K L hKL (J z.snd) 0) (by simp [hJyK]))
  have him2 := congrArg Complex.im
    (horth (mkComplexified K L hKL 0 (J z.fst)) (by simp [hJxKorth]))
  rw [symplecticForm_eq_im_sesqForm, symplecticForm_def] at him1 him2
  simp only [fst_mkComplexified, snd_mkComplexified, map_zero, inner_zero_right, zero_sub,
    Complex.zero_im, neg_eq_zero] at him1
  simp only [fst_mkComplexified, snd_mkComplexified, inner_zero_right, sub_zero, Complex.zero_im,
    J, opJ_apply_opJ_apply K L hKL] at him2
  have hy0 : z.snd = 0 := by
    simpa [J, opJ_apply_opJ_apply K L hKL] using congrArg J (inner_self_eq_zero.1 him1)
  have hx0 : z.fst = 0 := inner_self_eq_zero.1 him2
  ext <;> simp [hx0, hy0]

/-- Concrete $\mathbb{R}^3$ counterexample showing that for the complementary subspaces
`euclidK` and `euclidL` of Section 2.8, the real cross-intersections
$\mathscr{K}_\oplus \cap \mathscr{L}_\oplus^\perp$ and
$\mathscr{K}_\oplus^\perp \cap \mathscr{L}_\oplus$ are nontrivial
(`kms24v5.tex`, Proposition 3.2, lines 1745--1752). -/
theorem euclid_kPlusSubmodule_inf_lPlusSubmodule_orthogonal_ne_bot :
    kPlusSubmodule euclidK ⊓ (kPlusSubmodule euclidL)ᗮ ≠ ⊥ ∧
      (kPlusSubmodule euclidK)ᗮ ⊓ kPlusSubmodule euclidL ≠ ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · exact not_isGenericPair_euclidK_euclidL
      ((kPlusSubmodule_inf_orthogonal_eq_iff euclidK euclidL isCompl_euclidK_euclidL).1 h)
  · exact not_isGenericPair_euclidK_euclidL
      ((orthogonal_kPlusSubmodule_inf_eq_iff euclidK euclidL isCompl_euclidK_euclidL).1 h)

/-- Universal negation showing that complementarity `IsCompl K L` alone does not imply
$\mathscr{K}_\oplus \cap \mathscr{L}_\oplus^\perp = \{0\}$
(`kms24v5.tex`, Proposition 3.2, lines 1745--1752). -/
theorem not_forall_kPlusSubmodule_inf_orthogonal_eq_bot :
    ¬ ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      (K L : Submodule ℝ V) [K.HasOrthogonalProjection] [L.HasOrthogonalProjection],
      IsCompl K L → kPlusSubmodule K ⊓ (kPlusSubmodule L)ᗮ = ⊥ := by
  intro h
  exact euclid_kPlusSubmodule_inf_lPlusSubmodule_orthogonal_ne_bot.1
    (h (EuclideanSpace ℝ (Fin 3)) euclidK euclidL isCompl_euclidK_euclidL)

/-- Strengthened universal negation showing that even for finite-dimensional real inner
product spaces and nontrivial subspaces $K \ne \{0\}$, $L \ne \{0\}$, complementarity
`IsCompl K L` does not imply $\mathscr{K}_\oplus \cap \mathscr{L}_\oplus^\perp = \{0\}$
(`kms24v5.tex`, Proposition 3.2, lines 1745--1752). -/
theorem not_forall_finiteDimensional_kPlusSubmodule_inf_orthogonal_eq_bot :
    ¬ ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (K L : Submodule ℝ V),
      IsCompl K L → K ≠ ⊥ → L ≠ ⊥ → kPlusSubmodule K ⊓ (kPlusSubmodule L)ᗮ = ⊥ := by
  intro h
  have hK : euclidK ≠ ⊥ := fun hk ↦ by
    have hf := finrank_euclidK
    rw [hk, finrank_bot] at hf
    norm_num at hf
  have hL : euclidL ≠ ⊥ := fun hl ↦ by
    have hf := finrank_euclidL
    rw [hl, finrank_bot] at hf
    norm_num at hf
  exact euclid_kPlusSubmodule_inf_lPlusSubmodule_orthogonal_ne_bot.1
    (h (EuclideanSpace ℝ (Fin 3)) euclidK euclidL isCompl_euclidK_euclidL hK hL)

/-- Strengthened universal negation showing that even for finite-dimensional real inner
product spaces and nontrivial subspaces $K \ne \{0\}$, $L \ne \{0\}$, complementarity
`IsCompl K L` does not imply $\mathscr{K}_\oplus^\perp \cap \mathscr{L}_\oplus = \{0\}$
(`kms24v5.tex`, Proposition 3.2, lines 1745--1752). -/
theorem not_forall_finiteDimensional_orthogonal_kPlusSubmodule_inf_eq_bot :
    ¬ ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (K L : Submodule ℝ V),
      IsCompl K L → K ≠ ⊥ → L ≠ ⊥ → (kPlusSubmodule K)ᗮ ⊓ kPlusSubmodule L = ⊥ := by
  intro h
  have hK : euclidK ≠ ⊥ := fun hk ↦ by
    have hf := finrank_euclidK
    rw [hk, finrank_bot] at hf
    norm_num at hf
  have hL : euclidL ≠ ⊥ := fun hl ↦ by
    have hf := finrank_euclidL
    rw [hl, finrank_bot] at hf
    norm_num at hf
  exact euclid_kPlusSubmodule_inf_lPlusSubmodule_orthogonal_ne_bot.2
    (h (EuclideanSpace ℝ (Fin 3)) euclidK euclidL isCompl_euclidK_euclidL hK hL)

/-- Concrete non-degenerate $\mathbb{R}^2$ witness $K = \mathbb{R} \cdot (1, 0)$,
$L = \mathbb{R} \cdot (1, 1)$ showing `IsCompl K L` and `IsGenericPair K L` are jointly
satisfiable on non-trivial closed subspaces. -/
theorem exists_isGenericPair_nondegenerate :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : CompleteSpace V)
      (K L : Submodule ℝ V) (_ : K.HasOrthogonalProjection) (_ : L.HasOrthogonalProjection),
      IsCompl K L ∧ IsGenericPair K L ∧ K ≠ ⊥ ∧ L ≠ ⊥ := by
  let V := EuclideanSpace ℝ (Fin 2)
  let vK : V := WithLp.toLp 2 fun | ⟨0, _⟩ => (1 : ℝ) | ⟨1, _⟩ => (0 : ℝ)
  let vL : V := WithLp.toLp 2 fun | ⟨0, _⟩ => (1 : ℝ) | ⟨1, _⟩ => (1 : ℝ)
  let K : Submodule ℝ V := ℝ ∙ vK
  let L : Submodule ℝ V := ℝ ∙ vL
  have vec_ext : ∀ {x y : V}, x 0 = y 0 → x 1 = y 1 → x = y := fun {x y} h0 h1 ↦
    WithLp.ofLp_injective 2 (funext fun i ↦ match i with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1)
  have inner_eq : ∀ x y : V, ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := fun x y ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hKL_inf : K ⊓ L = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hxK, hxL⟩
    rcases Submodule.mem_span_singleton.1 hxK with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.1 hxL with ⟨b, hb⟩
    have hb0 : b = 0 := by have hb1 : b * (1 : ℝ) = a * (0 : ℝ) := congr($hb 1); linarith
    rw [hb0, zero_smul] at hb; exact hb ▸ Submodule.zero_mem ⊥
  have hKL_sup : K ⊔ L = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hdecomp : (x 0 - x 1) • vK + x 1 • vL = x := vec_ext
      (by change (x 0 - x 1) * (1 : ℝ) + x 1 * (1 : ℝ) = x 0; ring)
      (by change (x 0 - x 1) * (0 : ℝ) + x 1 * (1 : ℝ) = x 1; ring)
    exact hdecomp ▸ Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  have hKLorth : K ⊓ Lᗮ = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hxK, hxL⟩
    rcases Submodule.mem_span_singleton.1 hxK with ⟨a, rfl⟩
    have hin : ⟪vL, a • vK⟫_ℝ = 0 := (L.mem_orthogonal _).1 hxL vL (Submodule.subset_span rfl)
    rw [inner_eq] at hin
    have ha0 : a = 0 := by change (1 : ℝ) * (a * 1) + 1 * (a * 0) = 0 at hin; linarith
    rw [ha0, zero_smul]; exact Submodule.zero_mem ⊥
  have hKorthL : Kᗮ ⊓ L = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hxK, hxL⟩
    rcases Submodule.mem_span_singleton.1 hxL with ⟨b, rfl⟩
    have hin : ⟪vK, b • vL⟫_ℝ = 0 := (K.mem_orthogonal _).1 hxK vK (Submodule.subset_span rfl)
    rw [inner_eq] at hin
    have hb0 : b = 0 := by change (1 : ℝ) * (b * 1) + 0 * (b * 1) = 0 at hin; linarith
    rw [hb0, zero_smul]; exact Submodule.zero_mem ⊥
  refine ⟨V, inferInstance, inferInstance, inferInstance, K, L,
    inferInstance, inferInstance, ⟨disjoint_iff.2 hKL_inf, codisjoint_iff.2 hKL_sup⟩,
    isGenericPair_iff.2 ⟨hKL_inf, hKLorth, hKorthL, orthogonal_inf_orthogonal_eq_bot K L hKL_sup⟩,
    fun hK ↦ ?_, fun hL ↦ ?_⟩
  · have h0 : (1 : ℝ) = 0 := congr($(show vK = 0 from (Submodule.mem_bot ℝ).1
      (hK ▸ (Submodule.subset_span rfl : vK ∈ K))) 0)
    norm_num at h0
  · have h0 : (1 : ℝ) = 0 := congr($(show vL = 0 from (Submodule.mem_bot ℝ).1
      (hL ▸ (Submodule.subset_span rfl : vL ∈ L))) 0)
    norm_num at h0

/-- Concrete non-degenerate $\mathbb{R}^2$ witness showing that the doubled subspaces
`kPlusSubmodule K` and `lPlusSubmodule L` can form a generic pair (`IsGenericPair`). -/
theorem exists_isGenericPair_kPlusSubmodule :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : CompleteSpace V)
      (K L : Submodule ℝ V) (_ : K.HasOrthogonalProjection) (_ : L.HasOrthogonalProjection),
      IsCompl K L ∧ IsGenericPair (kPlusSubmodule K) (lPlusSubmodule L) ∧ K ≠ ⊥ ∧ L ≠ ⊥ := by
  obtain ⟨V, _, _, _, K, L, _, _, hKL, hgen, hK, hL⟩ := exists_isGenericPair_nondegenerate
  exact ⟨V, inferInstance, inferInstance, inferInstance, K, L, inferInstance, inferInstance,
    hKL, (isGenericPair_kPlusSubmodule_iff K L).2 hgen, hK, hL⟩

/-- Concrete non-degenerate $\mathbb{R}^2$ witness showing that `IsCompl K L` and
`IsUnit (opC K.starProjection L.starProjection)` are jointly satisfiable on non-trivial
closed subspaces (Proposition 3.4 non-vacuity). -/
theorem exists_isUnit_opC_nondegenerate :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : CompleteSpace V)
      (K L : Submodule ℝ V) (_ : K.HasOrthogonalProjection) (_ : L.HasOrthogonalProjection),
      IsCompl K L ∧ IsUnit (opC K.starProjection L.starProjection) ∧ K ≠ ⊥ ∧ L ≠ ⊥ := by
  let V := EuclideanSpace ℝ (Fin 2)
  let vK : V := WithLp.toLp 2 fun | ⟨0, _⟩ => (1 : ℝ) | ⟨1, _⟩ => (0 : ℝ)
  let vL : V := WithLp.toLp 2 fun | ⟨0, _⟩ => (1 : ℝ) | ⟨1, _⟩ => (1 : ℝ)
  let K : Submodule ℝ V := ℝ ∙ vK
  let L : Submodule ℝ V := ℝ ∙ vL
  have vec_ext : ∀ {x y : V}, x 0 = y 0 → x 1 = y 1 → x = y := fun {x y} h0 h1 ↦
    WithLp.ofLp_injective 2 (funext fun i ↦ match i with | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1)
  have inner_eq : ∀ x y : V, ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := fun x y ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have hKL_inf : K ⊓ L = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hxK, hxL⟩
    rcases Submodule.mem_span_singleton.1 hxK with ⟨a, rfl⟩
    rcases Submodule.mem_span_singleton.1 hxL with ⟨b, hb⟩
    have hb0 : b = 0 := by have hb1 : b * (1 : ℝ) = a * (0 : ℝ) := congr($hb 1); linarith
    rw [hb0, zero_smul] at hb; exact hb ▸ Submodule.zero_mem ⊥
  have hKL_sup : K ⊔ L = ⊤ := by
    rw [eq_top_iff]; intro x _
    have hdecomp : (x 0 - x 1) • vK + x 1 • vL = x := vec_ext
      (by change (x 0 - x 1) * (1 : ℝ) + x 1 * (1 : ℝ) = x 0; ring)
      (by change (x 0 - x 1) * (0 : ℝ) + x 1 * (1 : ℝ) = x 1; ring)
    exact hdecomp ▸ Submodule.add_mem_sup
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
  have hKLorth : K ⊓ Lᗮ = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hxK, hxL⟩
    rcases Submodule.mem_span_singleton.1 hxK with ⟨a, rfl⟩
    have hin : ⟪vL, a • vK⟫_ℝ = 0 := (L.mem_orthogonal _).1 hxL vL (Submodule.subset_span rfl)
    rw [inner_eq] at hin
    have ha0 : a = 0 := by change (1 : ℝ) * (a * 1) + 1 * (a * 0) = 0 at hin; linarith
    rw [ha0, zero_smul]; exact Submodule.zero_mem ⊥
  have hKorthL : Kᗮ ⊓ L = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hxK, hxL⟩
    rcases Submodule.mem_span_singleton.1 hxL with ⟨b, rfl⟩
    have hin : ⟪vK, b • vL⟫_ℝ = 0 := (K.mem_orthogonal _).1 hxK vK (Submodule.subset_span rfl)
    rw [inner_eq] at hin
    have hb0 : b = 0 := by change (1 : ℝ) * (b * 1) + 0 * (b * 1) = 0 at hin; linarith
    rw [hb0, zero_smul]; exact Submodule.zero_mem ⊥
  have hKL : IsCompl K L := ⟨disjoint_iff.2 hKL_inf, codisjoint_iff.2 hKL_sup⟩
  have hgen : IsGenericPair K L :=
    isGenericPair_iff.2 ⟨hKL_inf, hKLorth, hKorthL, orthogonal_inf_orthogonal_eq_bot K L hKL_sup⟩
  refine ⟨V, inferInstance, inferInstance, inferInstance, K, L, inferInstance, inferInstance,
    hKL, isUnit_opC_of_isGenericPair K L hKL hgen, fun hK ↦ ?_, fun hL ↦ ?_⟩
  · have h0 : (1 : ℝ) = 0 := congr($(show vK = 0 from (Submodule.mem_bot ℝ).1
      (hK ▸ (Submodule.subset_span rfl : vK ∈ K))) 0)
    norm_num at h0
  · have h0 : (1 : ℝ) = 0 := congr($(show vL = 0 from (Submodule.mem_bot ℝ).1
      (hL ▸ (Submodule.subset_span rfl : vL ∈ L))) 0)
    norm_num at h0

end Proposition3_2

/-! ### Section 3.6 (Proposition 3.3): Polar Decomposition of $\hat p - \hat q$ -/

section Proposition3_3

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (K L : Submodule ℝ V) [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]
  (hKL : IsCompl K L)

/-- The modular conjugation operator $\hat m = [J \cdot\cdot 0]$ on $\mathscr{H}$. -/
def mhat : ComplexifiedHilbert K L hKL →SL[starRingEnd ℂ] ComplexifiedHilbert K L hKL :=
  antilinearOp K L hKL (opJ K.starProjection L.starProjection) 0

theorem mhat_def :
    mhat K L hKL = antilinearOp K L hKL (opJ K.starProjection L.starProjection) 0 := by rfl

theorem mhat_apply (z : ComplexifiedHilbert K L hKL) :
    mhat K L hKL z = antilinearOp K L hKL (opJ K.starProjection L.starProjection) 0 z := by rfl

@[simp]
theorem fst_mhat_apply (z : ComplexifiedHilbert K L hKL) :
    (mhat K L hKL z).fst = opJ K.starProjection L.starProjection z.fst := by
  rw [mhat_apply, fst_antilinearOp_apply]; simp

@[simp]
theorem snd_mhat_apply (z : ComplexifiedHilbert K L hKL) :
    (mhat K L hKL z).snd = -(opJ K.starProjection L.starProjection z.snd) := by
  rw [mhat_apply, snd_antilinearOp_apply]; simp [opJ_apply_opJ_apply K L hKL]

theorem toProd_complexOp_opT_zero (z : ComplexifiedHilbert K L hKL) :
    (complexOp K L hKL (opT K.starProjection L.starProjection) 0 z).toProd =
      blockOp (opT K.starProjection L.starProjection) 0 0
        (opT K.starProjection L.starProjection) z.toProd := by
  have hP := (isStarProjection_starProjection (E := V) (U := K)).isSelfAdjoint
  have hQ := (isStarProjection_starProjection (E := V) (U := L)).isSelfAdjoint
  exact toProd_complexOp_zero_right_of_commute K L hKL (commute_opJ_opT hP hQ).symm z

theorem isStrictlyPositive_complexOp_opT_zero :
    IsStrictlyPositive (complexOp K L hKL (opT K.starProjection L.starProjection) 0) :=
  isStrictlyPositive_complexOp_of_isStrictlyPositive K L hKL (isStrictlyPositive_opT K L hKL)

theorem toProd_antilinearOp_opJ_zero (z : ComplexifiedHilbert K L hKL) :
    (antilinearOp K L hKL (opJ K.starProjection L.starProjection) 0 z).toProd =
        opm (opJ K.starProjection L.starProjection) z.toProd ∧
      opm (opJ K.starProjection L.starProjection) z.toProd =
        blockOp (opJ K.starProjection L.starProjection) 0 0
          (-opJ K.starProjection L.starProjection) z.toProd :=
  ⟨(table2_correspondences K L hKL z).2.2.1, by rw [opm_def]⟩

theorem toProd_mhat_apply (z : ComplexifiedHilbert K L hKL) :
    (mhat K L hKL z).toProd = opm (opJ K.starProjection L.starProjection) z.toProd :=
  (toProd_antilinearOp_opJ_zero K L hKL z).1

theorem antilinearOp_opJ_zero_comp_self :
    (antilinearOp K L hKL (opJ K.starProjection L.starProjection) 0).comp
        (antilinearOp K L hKL (opJ K.starProjection L.starProjection) 0) =
      (1 : ComplexifiedHilbert K L hKL →L[ℂ] ComplexifiedHilbert K L hKL) := by
  rw [antilinearOp_comp_antilinearOp]; simp [opJ_mul_opJ_eq_one K L hKL]

theorem mhat_comp_mhat :
    (mhat K L hKL).comp (mhat K L hKL) =
      (1 : ComplexifiedHilbert K L hKL →L[ℂ] ComplexifiedHilbert K L hKL) := by
  rw [mhat_def]; exact antilinearOp_opJ_zero_comp_self K L hKL

theorem antilinearAdjoint_antilinearOp_opJ_zero :
    antilinearAdjoint (antilinearOp K L hKL (opJ K.starProjection L.starProjection) 0) =
      antilinearOp K L hKL (opJ K.starProjection L.starProjection) 0 :=
  (odd_ops_antilinearAdjoint_eq_self K L hKL).2.2.1

theorem antilinearAdjoint_mhat : antilinearAdjoint (mhat K L hKL) = mhat K L hKL := by
  rw [mhat_def]; exact antilinearAdjoint_antilinearOp_opJ_zero K L hKL

theorem isometry_antilinearOp_opJ_zero :
    Isometry (antilinearOp K L hKL (opJ K.starProjection L.starProjection) 0) := by
  let m := antilinearOp K L hKL (opJ K.starProjection L.starProjection) 0
  refine AddMonoidHomClass.isometry_of_norm m fun z ↦ ?_
  have hin : ⟪m z, m z⟫_ℂ = ⟪z, z⟫_ℂ := by
    rw [inner_antilinearAdjoint m z (m z), antilinearAdjoint_antilinearOp_opJ_zero K L hKL]
    change ⟪z, (m.comp m) z⟫_ℂ = ⟪z, z⟫_ℂ
    rw [antilinearOp_opJ_zero_comp_self K L hKL, one_apply_eq_self]
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_re_inner (𝕜 := ℂ),
    norm_sq_eq_re_inner (𝕜 := ℂ), hin]

theorem isometry_mhat : Isometry (mhat K L hKL) := by
  rw [mhat_def]; exact isometry_antilinearOp_opJ_zero K L hKL

theorem phat_sub_qhat_eq_toProd_antilinearOp (z : ComplexifiedHilbert K L hKL) :
    (phat K.starProjection - qhat L.starProjection) z.toProd =
        ((antilinearOp K L hKL (opJ K.starProjection L.starProjection) 0).comp
          (complexOp K L hKL (opT K.starProjection L.starProjection) 0) z).toProd ∧
      (phat K.starProjection - qhat L.starProjection) z.toProd =
        (antilinearOp K L hKL (K.starProjection - L.starProjection) 0 z).toProd := by
  let P := K.starProjection; let Q := L.starProjection
  let T := opT P Q; let J := opJ P Q
  have hcomp : (antilinearOp K L hKL J 0).comp (complexOp K L hKL T 0) =
      antilinearOp K L hKL (P - Q) 0 := by
    rw [antilinearOp_comp_complexOp]; simp [J, T, opJ_mul_opT P Q]
  have hJsubJ : -J * (P - Q) * J = -(P - Q) := by
    calc -J * (P - Q) * J = -(J * (J * T) * J) := by rw [opJ_mul_opT]; noncomm_ring
      _ = -(T * J) := by rw [← mul_assoc, opJ_mul_opJ_eq_one K L hKL, one_mul]
      _ = -(P - Q) := by
        rw [opT_mul_opJ (isStarProjection_starProjection (U := K)).isSelfAdjoint
          (isStarProjection_starProjection (U := L)).isSelfAdjoint]
  have hblk : phat P - qhat Q = blockOp (P - Q) 0 0 (-J * (P - Q) * J) := by
    rw [phat_def, qhat_def, phat_def, ← blockOp_sub, hJsubJ, blockOp_eq_iff]
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp
  refine ⟨?_, ?_⟩
  · rw [hcomp, toProd_antilinearOp_apply, hblk]; simp [P, Q, J]
  · rw [toProd_antilinearOp_apply, hblk]; simp [P, Q, J]

theorem sesqForm_antilinearOp_sub (z w : ComplexifiedHilbert K L hKL) :
    sesqForm K L hKL (antilinearOp K L hKL (K.starProjection - L.starProjection) 0 z)
        (antilinearOp K L hKL (K.starProjection - L.starProjection) 0 w) =
      sesqForm K L hKL (complexOp K L hKL (opT K.starProjection L.starProjection) 0 w)
        (complexOp K L hKL (opT K.starProjection L.starProjection) 0 z) := by
  let P := K.starProjection; let Q := L.starProjection
  let T := opT P Q; let J := opJ P Q
  have hfac : antilinearOp K L hKL (P - Q) 0 =
      (antilinearOp K L hKL J 0).comp (complexOp K L hKL T 0) := by
    rw [antilinearOp_comp_complexOp]; simp [J, T, opJ_mul_opT P Q]
  rw [hfac, comp_apply, comp_apply, sesqForm_def, sesqForm_def, inner_antilinearAdjoint,
    antilinearAdjoint_antilinearOp_opJ_zero K L hKL]
  change ⟪complexOp K L hKL T 0 z,
      ((antilinearOp K L hKL J 0).comp (antilinearOp K L hKL J 0))
        (complexOp K L hKL T 0 w)⟫_ℂ = _
  rw [antilinearOp_opJ_zero_comp_self K L hKL, one_apply_eq_self]

theorem sesqForm_phat_sub_qhat (z w : ComplexifiedHilbert K L hKL) :
    sesqForm K L hKL
        (mkComplexified K L hKL ((phat K.starProjection - qhat L.starProjection) z.toProd).fst
          ((phat K.starProjection - qhat L.starProjection) z.toProd).snd)
        (mkComplexified K L hKL ((phat K.starProjection - qhat L.starProjection) w.toProd).fst
          ((phat K.starProjection - qhat L.starProjection) w.toProd).snd) =
      sesqForm K L hKL (complexOp K L hKL (opT K.starProjection L.starProjection) 0 w)
        (complexOp K L hKL (opT K.starProjection L.starProjection) 0 z) := by
  have hmk (u : ComplexifiedHilbert K L hKL) :
      mkComplexified K L hKL ((phat K.starProjection - qhat L.starProjection) u.toProd).fst
        ((phat K.starProjection - qhat L.starProjection) u.toProd).snd =
        antilinearOp K L hKL (K.starProjection - L.starProjection) 0 u := by
    have heq := (phat_sub_qhat_eq_toProd_antilinearOp K L hKL u).2
    ext
    · rw [fst_mkComplexified, ComplexifiedHilbert.fst_def, ← heq]
    · rw [snd_mkComplexified, ComplexifiedHilbert.snd_def, ← heq]
  rw [hmk z, hmk w, sesqForm_antilinearOp_sub]

theorem antilinearAdjoint_antilinearOp_sub_comp_self :
    (antilinearAdjoint (antilinearOp K L hKL (K.starProjection - L.starProjection) 0)).comp
        (antilinearOp K L hKL (K.starProjection - L.starProjection) 0) =
      complexOp K L hKL (opT K.starProjection L.starProjection) 0 ^ 2 := by
  have hP := (isStarProjection_starProjection (E := V) (U := K)).isSelfAdjoint
  have hQ := (isStarProjection_starProjection (E := V) (U := L)).isSelfAdjoint
  rw [antilinearAdjoint_antilinearOp, map_zero, antilinearOp_comp_antilinearOp,
    (hP.sub hQ).adjoint_eq, mul_zero, zero_mul, add_zero, sub_zero, ← sq,
    ← opT_sq_eq_sub_sq hP hQ, sq, sq, complexOp_mul_complexOp]
  simp only [mul_zero, zero_mul, sub_zero, add_zero]

include hKL in
theorem phat_sub_qhat_mul_blockOp_inv_opT :
    (phat K.starProjection - qhat L.starProjection) *
        blockOp (Ring.inverse (opT K.starProjection L.starProjection)) 0 0
          (Ring.inverse (opT K.starProjection L.starProjection)) =
      opm (opJ K.starProjection L.starProjection) := by
  let P := K.starProjection; let Q := L.starProjection
  let T := opT P Q; let J := opJ P Q
  have hTinv : (P - Q) * Ring.inverse T = J := by
    rw [← opJ_mul_opT P Q, mul_assoc,
      Ring.mul_inverse_cancel T (isUnit_opT_of_isCompl K L hKL), mul_one]
  rw [phat_def, qhat_def, phat_def, ← blockOp_sub, blockOp_mul_blockOp, opm_def, blockOp_eq_iff]
  refine ⟨by simp [P, Q, T, J, ← mul_def, hTinv], by simp, by simp, ?_⟩
  simp only [← mul_def, mul_zero, zero_add]
  have hQP : (1 : V →L[ℝ] V) - P - (1 - Q) = -(P - Q) := by noncomm_ring
  change (1 - P - (1 - Q)) * Ring.inverse T = -J
  rw [hQP, neg_mul, hTinv]

theorem antilinearOp_sub_comp_inv_complexOp_opT :
    (antilinearOp K L hKL (K.starProjection - L.starProjection) 0).comp
        (Ring.inverse (complexOp K L hKL (opT K.starProjection L.starProjection) 0)) =
      antilinearOp K L hKL (opJ K.starProjection L.starProjection) 0 := by
  let P := K.starProjection; let Q := L.starProjection; let T := opT P Q
  have hinv : Ring.inverse (complexOp K L hKL T 0) = complexOp K L hKL (Ring.inverse T) 0 := by
    refine Ring.inverse_unit
      ⟨complexOp K L hKL T 0, complexOp K L hKL (Ring.inverse T) 0,
        by rw [complexOp_mul_complexOp, Ring.mul_inverse_cancel T (isUnit_opT_of_isCompl K L hKL)]
           simp,
        by rw [complexOp_mul_complexOp, Ring.inverse_mul_cancel T (isUnit_opT_of_isCompl K L hKL)]
           simp⟩
  rw [hinv, antilinearOp_comp_complexOp]
  have hTinv : (P - Q) * Ring.inverse T = opJ P Q := by
    rw [← opJ_mul_opT P Q, mul_assoc,
      Ring.mul_inverse_cancel T (isUnit_opT_of_isCompl K L hKL), mul_one]
  simp [T, P, Q, hTinv]

/-- Uniqueness of the antilinear polar decomposition of $\hat p - \hat q = [P - Q \cdot\cdot 0]$
on $\mathscr{H}$. -/
theorem eq_of_isometry_comp_nonneg_eq_antilinearOp_sub
    (U : ComplexifiedHilbert K L hKL →SL[starRingEnd ℂ] ComplexifiedHilbert K L hKL)
    (M : ComplexifiedHilbert K L hKL →L[ℂ] ComplexifiedHilbert K L hKL)
    (hU : Isometry U) (hM : 0 ≤ M)
    (hUM : U.comp M = antilinearOp K L hKL (K.starProjection - L.starProjection) 0) :
    M = complexOp K L hKL (opT K.starProjection L.starProjection) 0 ∧
      U = antilinearOp K L hKL (opJ K.starProjection L.starProjection) 0 := by
  let T := opT K.starProjection L.starProjection
  let T₀ := complexOp K L hKL T 0
  let A := antilinearOp K L hKL (K.starProjection - L.starProjection) 0
  have hnorm (x : ComplexifiedHilbert K L hKL) : ‖U x‖ = ‖x‖ := by
    simpa using (hU.dist_eq x 0).trans (by simp)
  have hU_re (z w : ComplexifiedHilbert K L hKL) :
      (⟪U z, U w⟫_ℂ).re = (⟪z, w⟫_ℂ).re := by
    have hadd : ‖U (z + w)‖ ^ 2 = ‖z + w‖ ^ 2 := by rw [hnorm]
    have hsub : ‖U (z - w)‖ ^ 2 = ‖z - w‖ ^ 2 := by rw [hnorm]
    rw [map_add, norm_add_sq (𝕜 := ℂ)] at hadd; rw [norm_add_sq (𝕜 := ℂ)] at hadd
    rw [map_sub, norm_sub_sq (𝕜 := ℂ)] at hsub; rw [norm_sub_sq (𝕜 := ℂ)] at hsub
    rw [hnorm z, hnorm w] at hadd hsub
    simp only [RCLike.re_to_complex] at hadd hsub; linarith
  have hU_inner (z w : ComplexifiedHilbert K L hKL) : ⟪U z, U w⟫_ℂ = ⟪w, z⟫_ℂ := by
    apply Complex.ext
    · rw [hU_re z w, ← Complex.conj_re, inner_conj_symm]
    · have him := hU_re ((Complex.I : ℂ) • z) w
      have hUI : U ((Complex.I : ℂ) • z) = -((Complex.I : ℂ) • U z) := by
        rw [U.map_smulₛₗ, Complex.conj_I, neg_smul]
      rw [hUI, inner_neg_left, inner_smul_left, inner_smul_left, Complex.conj_I] at him
      simp only [Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        zero_mul, one_mul, zero_sub, neg_neg, neg_mul] at him
      have hconj := congrArg Complex.im (inner_conj_symm w z)
      simp only [Complex.conj_im] at hconj; linarith
  have hT0_pos : T₀.IsPositive :=
    nonneg_iff_isPositive.1 (isStrictlyPositive_complexOp_opT_zero K L hKL).nonneg
  have hMsa : M† = M := (nonneg_iff_isPositive.1 hM).isSelfAdjoint.adjoint_eq
  have hMgram : M ∘L M = T₀† ∘L T₀ := by
    refine ContinuousLinearMap.ext fun z ↦ ext_inner_left ℂ fun w ↦ ?_
    have h1 : ⟪w, (M ∘L M) z⟫_ℂ = ⟪M w, M z⟫_ℂ := by
      calc ⟪w, (M ∘L M) z⟫_ℂ = ⟪w, (M†) (M z)⟫_ℂ := by rw [comp_apply, hMsa]
        _ = ⟪M w, M z⟫_ℂ := adjoint_inner_right M w (M z)
    have h2 : ⟪M w, M z⟫_ℂ = ⟪A z, A w⟫_ℂ := by
      have hUMw : U (M w) = A w := congr($(hUM) w)
      have hUMz : U (M z) = A z := congr($(hUM) z)
      rw [← hUMw, ← hUMz, hU_inner]
    have h3 : ⟪A z, A w⟫_ℂ = ⟪w, ((antilinearAdjoint A).comp A) z⟫_ℂ := by
      rw [comp_apply, (inner_antilinearAdjoint A w (A z)).symm]
    have h4 : (antilinearAdjoint A).comp A = T₀† ∘L T₀ := by
      rw [antilinearAdjoint_antilinearOp_sub_comp_self K L hKL, sq]
      change T₀ * T₀ = T₀† ∘L T₀; rw [hT0_pos.isSelfAdjoint.adjoint_eq]; rfl
    rw [h1, h2, h3, h4]
  have hMeq : M = T₀ :=
    (eq_modulus_iff.2 ⟨nonneg_iff_isPositive.1 hM, hMgram⟩).trans hT0_pos.modulus_eq
  refine ⟨hMeq, ?_⟩
  rw [hMeq] at hUM
  have hunit : IsUnit T₀ := isStrictlyPositive_complexOp_opT_zero K L hKL |>.isUnit
  have hcomp : U = A.comp (Ring.inverse T₀) := by
    refine ContinuousLinearMap.ext fun z ↦ ?_
    have h1 : U (T₀ (Ring.inverse T₀ z)) = A (Ring.inverse T₀ z) := congr($(hUM) _)
    have h2 : T₀ (Ring.inverse T₀ z) = z := by
      simpa [mul_apply_eq_comp] using congr($(Ring.mul_inverse_cancel T₀ hunit) z)
    rwa [h2] at h1
  exact hcomp.trans (antilinearOp_sub_comp_inv_complexOp_opT K L hKL)

/-- Bundled Proposition 3.3 (`kms24v5.tex`, lines 1817--1907): antilinear polar decomposition
$\hat p - \hat q = \hat m [T : 0]$ on $\mathscr{H}$, combining isometry of $\hat m$, strict
positivity of $[T : 0]$, the `toProd` factorization of $\hat p - \hat q$, and uniqueness of the
antilinear polar decomposition. -/
theorem polar_decomposition_antilinearOp_sub :
    Isometry (mhat K L hKL) ∧
      IsStrictlyPositive (complexOp K L hKL (opT K.starProjection L.starProjection) 0) ∧
      (∀ z : ComplexifiedHilbert K L hKL,
        (phat K.starProjection - qhat L.starProjection) z.toProd =
          ((mhat K L hKL).comp
            (complexOp K L hKL (opT K.starProjection L.starProjection) 0) z).toProd ∧
        (phat K.starProjection - qhat L.starProjection) z.toProd =
          (antilinearOp K L hKL (K.starProjection - L.starProjection) 0 z).toProd) ∧
      ∀ (U : ComplexifiedHilbert K L hKL →SL[starRingEnd ℂ] ComplexifiedHilbert K L hKL)
        (M : ComplexifiedHilbert K L hKL →L[ℂ] ComplexifiedHilbert K L hKL),
        Isometry U → 0 ≤ M →
        U.comp M = antilinearOp K L hKL (K.starProjection - L.starProjection) 0 →
        M = complexOp K L hKL (opT K.starProjection L.starProjection) 0 ∧
          U = mhat K L hKL :=
  ⟨isometry_mhat K L hKL, isStrictlyPositive_complexOp_opT_zero K L hKL,
    phat_sub_qhat_eq_toProd_antilinearOp K L hKL,
    eq_of_isometry_comp_nonneg_eq_antilinearOp_sub K L hKL⟩

end Proposition3_3

end Papers.arxiv_2501_04010
