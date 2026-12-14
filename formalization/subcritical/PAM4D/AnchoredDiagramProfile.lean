import PAM4D.DiagramIntegration
import PAM4D.PhysicalDiagonalWeight

open Finset MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

namespace PAM4D

section AnchoredProfile

variable {V : Type*} [Fintype V] [DecidableEq V]
  {L : ℝ} [Fact (0 < L)]

abbrev UVDiagramFreeVertex (root : V) := {v : V // v ≠ root}

def uvAnchoredDiagramAmplitude (root : V) (mandatory covariance : Finset (V × V))
    (kind : V × V → UVDiagramEdge) (J : UVDiagramEdge → PAMTorus L → ℂ)
    (y : UVDiagramFreeVertex root → PAMTorus L) : ℂ :=
  let z := uvAnchoredAssign root 0 y
  (∏ e ∈ mandatory, J (kind e) (z e.1 - z e.2)) *
    ∏ e ∈ covariance, J .covariance (z e.1 - z e.2)

omit [Fintype V] [Fact (0 < L)] in
theorem uvAnchoredDiagramAmplitude_measurable (root : V) (mandatory covariance : Finset (V × V))
    (kind : V × V → UVDiagramEdge) (J : UVDiagramEdge → PAMTorus L → ℂ)
    (hJ : ∀ k, Measurable (J k)) : Measurable (uvAnchoredDiagramAmplitude root mandatory covariance kind J) := by
  have hCoord (v : V) : Measurable (fun y : UVDiagramFreeVertex root → PAMTorus L => uvAnchoredAssign root 0 y v) := by
    by_cases h : v = root
    · simpa only [uvAnchoredAssign, dif_pos h] using measurable_const
    · simpa only [uvAnchoredAssign, dif_neg h] using measurable_pi_apply (⟨v,h⟩ : UVDiagramFreeVertex root)
  exact (Finset.measurable_prod _ fun e _ => (hJ (kind e)).comp ((hCoord e.1).sub (hCoord e.2))).mul
    (Finset.measurable_prod _ fun e _ => (hJ .covariance).comp ((hCoord e.1).sub (hCoord e.2)))

/-- Integrate all non-exterior coordinates of a fixed anchored diagram. -/
def uvAnchoredDiagramProfile (root : V) (p : UVDiagramFreeVertex root → Prop) [DecidablePred p]
    (mandatory covariance : Finset (V × V)) (kind : V × V → UVDiagramEdge)
    (J : UVDiagramEdge → PAMTorus L → ℂ) (z : Subtype p → PAMTorus L) : ℂ :=
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : UVDiagramFreeVertex root => PAMTorus L) p
  ∫ u : {v : UVDiagramFreeVertex root // ¬p v} → PAMTorus L,
    uvAnchoredDiagramAmplitude root mandatory covariance kind J (e.symm (z, u))

private theorem uvExteriorWeight_le_full (P : ℕ) {n : ℕ} (root : V)
    (v : Fin n → UVDiagramFreeVertex root) (u : UVDiagramFreeVertex root → PAMTorus L) :
    uvExteriorWeight P (fun j => u (v j)) ≤
      (1 + uvLabeledDiameter root (uvAnchoredAssign root 0 u)) ^ P := by
  let a := uvAnchoredAssign root 0 u
  let b : Fin (n + 1) → PAMTorus L := Fin.cons 0 (fun j => u (v j))
  let embed : Fin (n + 1) → V := Fin.cons root (fun j => (v j).1)
  have h (j : Fin (n + 1)) : b j = a (embed j) := by
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [b, a, embed, uvAnchoredAssign]
    · simp [b, a, embed, uvAnchoredAssign, (v j).2]
  have hDiam : uvVertexDiameter b ≤ uvLabeledDiameter root a := by
    unfold uvVertexDiameter
    apply Finset.sup'_le
    intro edge _
    rw [h, h]
    exact Finset.le_sup' (fun e : V × V => dist (a e.1) (a e.2))
      (mem_univ (embed edge.1, embed edge.2))
  exact pow_le_pow_left₀ (by linarith [uvVertexDiameter_nonneg b]) (add_le_add_left hDiam 1) _

/-- Every signed exterior profile is bounded by the absolute diagram mass
    on the actual product of anchored coordinates. -/
theorem uvAnchoredDiagramProfile_weighted_le (P : ℕ) {n : ℕ} (root : V)
    (p : UVDiagramFreeVertex root → Prop) [DecidablePred p] (ord : Fin n ≃ Subtype p)
    (mandatory covariance : Finset (V × V)) (kind : V × V → UVDiagramEdge)
    (J : UVDiagramEdge → PAMTorus L → ℂ) (hJ : ∀ k, Measurable (J k)) :
    (∫⁻ z : Subtype p → PAMTorus L, ENNReal.ofReal (uvExteriorWeight P (fun j => z (ord j))) *
      ‖uvAnchoredDiagramProfile root p mandatory covariance kind J z‖ₑ) ≤
        uvFullDiagramMass volume (P : ℝ) root mandatory covariance kind J 0 := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : UVDiagramFreeVertex root => PAMTorus L) p
  let A := Subtype p → PAMTorus L
  let Z := {v : UVDiagramFreeVertex root // ¬p v} → PAMTorus L
  let w (a : A) := ENNReal.ofReal (uvExteriorWeight P (fun j => a (ord j)))
  let f (z : A × Z) := uvAnchoredDiagramAmplitude root mandatory covariance kind J (e.symm z)
  have hw : Measurable w := ((uvExteriorWeight_continuous P L).measurable.comp
    (measurable_pi_lambda _ fun j => measurable_pi_apply (ord j))).ennreal_ofReal
  have hf : Measurable f := (uvAnchoredDiagramAmplitude_measurable root mandatory covariance kind J hJ).comp
    e.symm.measurable
  have hInt := diagram_weighted_norm_sum_le (volume : Measure A) (volume : Measure Z)
    ({()} : Finset Unit) w hw (fun _ => f) (fun _ _ => hf)
  simp only [Finset.sum_singleton] at hInt
  change (∫⁻ z : A, w z * ‖∫ u : Z, f (z, u)‖ₑ) ≤ _
  refine hInt.trans ?_
  let g (u : UVDiagramFreeVertex root → PAMTorus L) :=
    w (fun v => u v.1) * ‖uvAnchoredDiagramAmplitude root mandatory covariance kind J u‖ₑ
  have hMP : MeasurePreserving e.symm :=
    (volume_preserving_piEquivPiSubtypeProd (fun _ : UVDiagramFreeVertex root => PAMTorus L) p).symm
  have he (z : A × Z) (v : Subtype p) : e.symm z v.1 = z.1 v :=
    congrFun (congrArg Prod.fst (e.apply_symm_apply z)) v
  calc
    _ = ∫⁻ z : A × Z, g (e.symm z) := by
      apply lintegral_congr
      intro z
      simp only [g, w, f, he]
    _ = ∫⁻ u, g u := hMP.lintegral_comp_emb e.symm.measurableEmbedding g
    _ ≤ _ := by
      unfold uvFullDiagramMass
      rw [← volume_pi]
      apply lintegral_mono
      intro u
      change w (fun v => u v.1) * ‖uvAnchoredDiagramAmplitude root mandatory covariance kind J u‖ₑ ≤
        ENNReal.ofReal ((1 + uvLabeledDiameter root (uvAnchoredAssign root 0 u)) ^ (P : ℝ) *
          ‖uvAnchoredDiagramAmplitude root mandatory covariance kind J u‖)
      have hDiam : 0 ≤ uvLabeledDiameter root (uvAnchoredAssign root 0 u) := by
        unfold uvLabeledDiameter
        have h := Finset.le_sup' (fun e : V × V => dist (uvAnchoredAssign root 0 u e.1)
          (uvAnchoredAssign root 0 u e.2)) (mem_univ (root, root))
        simpa only [dist_self] using h
      have hWeight : 0 ≤ (1 + uvLabeledDiameter root (uvAnchoredAssign root 0 u)) ^ P :=
        pow_nonneg (add_nonneg zero_le_one hDiam) _
      rw [Real.rpow_natCast, ENNReal.ofReal_mul hWeight, ofReal_norm_eq_enorm]
      apply mul_le_mul_right'
      exact ENNReal.ofReal_le_ofReal (uvExteriorWeight_le_full P root (fun j => (ord j).1) u)

/-- Put the exterior variables in the same order across different diagrams. -/
def uvOrderedAnchoredDiagramProfile {n : ℕ} (root : V)
    (p : UVDiagramFreeVertex root → Prop) [DecidablePred p] (ord : Fin n ≃ Subtype p)
    (mandatory covariance : Finset (V × V)) (kind : V × V → UVDiagramEdge)
    (J : UVDiagramEdge → PAMTorus L → ℂ) (z : Fin n → PAMTorus L) : ℂ :=
  uvAnchoredDiagramProfile root p mandatory covariance kind J (fun v => z (ord.symm v))

theorem uvOrderedAnchoredDiagramProfile_weighted_le (P : ℕ) {n : ℕ} (root : V)
    (p : UVDiagramFreeVertex root → Prop) [DecidablePred p] (ord : Fin n ≃ Subtype p)
    (mandatory covariance : Finset (V × V)) (kind : V × V → UVDiagramEdge)
    (J : UVDiagramEdge → PAMTorus L → ℂ) (hJ : ∀ k, Measurable (J k)) :
    (∫⁻ z : Fin n → PAMTorus L, ENNReal.ofReal (uvExteriorWeight P z) *
      ‖uvOrderedAnchoredDiagramProfile root p ord mandatory covariance kind J z‖ₑ) ≤
        uvFullDiagramMass volume (P : ℝ) root mandatory covariance kind J 0 := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Subtype p => PAMTorus L) ord
  have hMP : MeasurePreserving e := volume_measurePreserving_piCongrLeft _ ord
  have he (z : Fin n → PAMTorus L) : e z = fun v => z (ord.symm v) := by
    funext v
    obtain ⟨j, rfl⟩ := ord.surjective v
    rw [MeasurableEquiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply]
  let g (z : Subtype p → PAMTorus L) := ENNReal.ofReal (uvExteriorWeight P (fun j => z (ord j))) *
    ‖uvAnchoredDiagramProfile root p mandatory covariance kind J z‖ₑ
  have hEq (z : Fin n → PAMTorus L) : g (e z) = ENNReal.ofReal (uvExteriorWeight P z) *
      ‖uvOrderedAnchoredDiagramProfile root p ord mandatory covariance kind J z‖ₑ := by
    simp [g, he, uvOrderedAnchoredDiagramProfile]
  calc
    _ = ∫⁻ z : Fin n → PAMTorus L, g (e z) := lintegral_congr fun z => (hEq z).symm
    _ = ∫⁻ z, g z := hMP.lintegral_comp_emb e.measurableEmbedding g
    _ ≤ _ := uvAnchoredDiagramProfile_weighted_le P root p ord mandatory covariance kind J hJ

theorem uvOrderedAnchoredDiagramProfile_measurable {n : ℕ} (root : V)
    (p : UVDiagramFreeVertex root → Prop) [DecidablePred p] (ord : Fin n ≃ Subtype p)
    (mandatory covariance : Finset (V × V)) (kind : V × V → UVDiagramEdge)
    (J : UVDiagramEdge → PAMTorus L → ℂ) (hJ : ∀ k, Measurable (J k)) :
    Measurable (uvOrderedAnchoredDiagramProfile root p ord mandatory covariance kind J) := by
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : UVDiagramFreeVertex root => PAMTorus L) p
  let Z := {v : UVDiagramFreeVertex root // ¬p v} → PAMTorus L
  let proj (z : Fin n → PAMTorus L) (v : Subtype p) := z (ord.symm v)
  have hProj : Measurable proj := measurable_pi_lambda _ (fun v => measurable_pi_apply (ord.symm v))
  have hf : Measurable (fun z : (Fin n → PAMTorus L) × Z =>
      uvAnchoredDiagramAmplitude root mandatory covariance kind J (e.symm (proj z.1, z.2))) :=
    (uvAnchoredDiagramAmplitude_measurable root mandatory covariance kind J hJ).comp
      (e.symm.measurable.comp ((hProj.comp measurable_fst).prodMk measurable_snd))
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem uvOrderedAnchoredDiagramProfile_integrable_weighted (P : ℕ) {n : ℕ} (root : V)
    (p : UVDiagramFreeVertex root → Prop) [DecidablePred p] (ord : Fin n ≃ Subtype p)
    (mandatory covariance : Finset (V × V)) (kind : V × V → UVDiagramEdge)
    (J : UVDiagramEdge → PAMTorus L → ℂ) (hJ : ∀ k, Measurable (J k))
    (hFinite : uvFullDiagramMass volume (P : ℝ) root mandatory covariance kind J 0 < ∞) :
    let F := uvOrderedAnchoredDiagramProfile root p ord mandatory covariance kind J
    Integrable F ∧ Integrable (fun z => uvExteriorWeight P z * ‖F z‖) ∧
      uvWeightedL1 volume (uvExteriorWeight P) F ≤
        (uvFullDiagramMass volume (P : ℝ) root mandatory covariance kind J 0).toReal := by
  let F := uvOrderedAnchoredDiagramProfile root p ord mandatory covariance kind J
  let W := uvExteriorWeight P (n := n) (L := L)
  let g (z : Fin n → PAMTorus L) := W z * ‖F z‖
  have hF : Measurable F := uvOrderedAnchoredDiagramProfile_measurable root p ord mandatory covariance kind J hJ
  have hg : Measurable g := (uvExteriorWeight_continuous P L).measurable.mul hF.norm
  have h₀ (z : Fin n → PAMTorus L) : 0 ≤ g z :=
    mul_nonneg (zero_le_one.trans (uvExteriorWeight_one_le P z)) (norm_nonneg _)
  have hBound := uvOrderedAnchoredDiagramProfile_weighted_le P root p ord mandatory covariance kind J hJ
  have hOfReal (z : Fin n → PAMTorus L) : ENNReal.ofReal (g z) = ENNReal.ofReal (W z) * ‖F z‖ₑ := by
    change ENNReal.ofReal (W z * ‖F z‖) = _
    rw [ENNReal.ofReal_mul (zero_le_one.trans (uvExteriorWeight_one_le P z)), ofReal_norm_eq_enorm]
  have hRealMass : (∫⁻ z, ENNReal.ofReal (g z)) ≤ uvFullDiagramMass volume (P : ℝ) root mandatory covariance kind J 0 := by
    simp_rw [hOfReal]
    exact hBound
  have hgI : Integrable g := by
    refine ⟨hg.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
    have hEnorm (z : Fin n → PAMTorus L) : ‖g z‖ₑ = ENNReal.ofReal (g z) := by
      rw [← ofReal_norm_eq_enorm, Real.norm_of_nonneg (h₀ z)]
    simp_rw [hEnorm]
    exact hRealMass.trans_lt hFinite
  refine ⟨hgI.mono' hF.aestronglyMeasurable (.of_forall fun z =>
    le_mul_of_one_le_left (norm_nonneg _) (uvExteriorWeight_one_le P z)), hgI, ?_⟩
  change (∫ z, g z) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall h₀) hg.aestronglyMeasurable]
  exact ENNReal.toReal_mono hFinite.ne hRealMass

end AnchoredProfile

theorem uvChainCovarianceEdges_prod {K X : Type*} [DecidableEq K] [CommMonoid X]
    (ℓ : K → ℕ) [LinearOrder (UVChainInsertion ℓ)] {s : Finset (UVChainInsertion ℓ)}
    {pairs : List (UVChainInsertion ℓ × UVChainInsertion ℓ)} (hp : pairs ∈ diagramWickMatchingLists s)
    (J : UVChainVertex ℓ × UVChainVertex ℓ → X) :
    (∏ e ∈ uvChainCovarianceEdges ℓ pairs, J e) =
      (pairs.map (fun e => J (Sum.inl e.1, Sum.inl e.2))).prod := by
  let embed (e : UVChainInsertion ℓ × UVChainInsertion ℓ) : UVChainVertex ℓ × UVChainVertex ℓ :=
    (Sum.inl e.1, Sum.inl e.2)
  have hEmbed : Function.Injective embed := fun a b h =>
    Prod.ext (Sum.inl.inj (congrArg Prod.fst h)) (Sum.inl.inj (congrArg Prod.snd h))
  have hNoDup : (pairs.map embed).Nodup := (diagramWickMatchingLists_nodup_endpoints hp).1.map hEmbed
  change (pairs.map embed).toFinset.prod J = _
  rw [List.prod_toFinset J hNoDup, List.map_map]
  rfl

end PAM4D
