import PAM4D.TaggedThirdProfile
import PAM4D.EndpointSmoothing

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

noncomputable section

namespace PAM4D

variable {L : ℝ} [Fact (0 < L)]

private theorem taggedMap_withDensity {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f) {g : Y → ℝ≥0∞} (hg : Measurable g) :
    (μ.map f).withDensity g = (μ.withDensity (g ∘ f)).map f := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hf hs,
    withDensity_apply _ (hf hs), setLIntegral_map hs hg hf]
  rfl

def taggedSplitSlots4 (q : Fin 3) (flip : Bool)
    (p : (Fin 4 → PAMTorus L) × (Fin 4 → PAMTorus L)) : Fin 3 → PAMTorus L × PAMTorus L :=
  let c := (p.1 0,p.2 1)
  let l := (p.1 2,p.1 3)
  let r := (p.2 2,p.2 3)
  if q = 0 then if flip then ![c,r,l] else ![c,l,r]
  else if q = 1 then if flip then ![r,c,l] else ![l,c,r]
  else if flip then ![r,l,c] else ![l,r,c]

def taggedSplitEndpoints4 (q : Fin 3) (flip : Bool)
    (p : (Fin 4 → PAMTorus L) × (Fin 4 → PAMTorus L)) : Fin 6 → PAMTorus L :=
  let u := taggedSplitSlots4 q flip p
  ![(u 0).1,(u 0).2,(u 1).1,(u 1).2,(u 2).1,(u 2).2]

/-- Anchor the first displayed endpoint after joining two daughters.
    In the left block the central slot uses coordinates 0 and 1 and
    the other slot uses coordinates 2 and 3. The right block uses the
    same ordering, with its coordinate 0 at the connector. -/
def taggedDiagonalSplitRelative4 (q : Fin 3) (flip : Bool)
    (p : (Fin 4 → PAMTorus L) × (Fin 4 → PAMTorus L)) : Fin 5 → PAMTorus L :=
  let z := taggedSplitEndpoints4 q flip p
  fun j => z j.succ - z 0

omit [Fact (0 < L)] in
theorem taggedDiagonalSplitRelative4_measurable (q : Fin 3) (flip : Bool) :
    Measurable (taggedDiagonalSplitRelative4 (L := L) q flip) := by
  let Y := Fin 4 → PAMTorus L
  have hL (i : Fin 4) : Measurable (fun p : Y × Y => p.1 i) := (measurable_pi_apply i).comp measurable_fst
  have hR (i : Fin 4) : Measurable (fun p : Y × Y => p.2 i) := (measurable_pi_apply i).comp measurable_snd
  have hU (i : Fin 3) : Measurable (fun p : Y × Y => taggedSplitSlots4 q flip p i) := by
    fin_cases q <;> cases flip <;> fin_cases i
    all_goals first | exact (hL 0).prodMk (hR 1) | exact (hL 2).prodMk (hL 3) | exact (hR 2).prodMk (hR 3)
  have hZ (i : Fin 6) : Measurable (fun p : Y × Y => taggedSplitEndpoints4 q flip p i) := by
    fin_cases i
    · exact measurable_fst.comp (hU 0)
    · exact measurable_snd.comp (hU 0)
    · exact measurable_fst.comp (hU 1)
    · exact measurable_snd.comp (hU 1)
    · exact measurable_fst.comp (hU 2)
    · exact measurable_snd.comp (hU 2)
  apply measurable_pi_lambda
  intro j
  exact (hZ j.succ).sub (hZ 0)

omit [Fact (0 < L)] in
theorem taggedThirdRelativePlacement_measurable (q : Fin 3) (flip : Bool) :
    Measurable (fun d : PAMTorus L => taggedThirdRelativePlacement d q flip) := by
  have h (d : PAMTorus L) : taggedThirdRelativePlacement d q flip =
      taggedDiagonalSplitRelative4 q flip (fun _ => 0, fun _ => d) := by
    funext j
    fin_cases q <;> cases flip <;> fin_cases j <;> rfl
  simp_rw [h]
  exact (taggedDiagonalSplitRelative4_measurable q flip).comp
    ((measurable_const : Measurable (fun _ : PAMTorus L => (0 : Fin 4 → PAMTorus L))).prodMk
      (measurable_pi_lambda _ fun _ => measurable_id))

/-- A raw third-profile summand as an actual anchored measure on the five
    free exterior coordinates. -/
def taggedThirdAnchoredRawMeasure4 (K : PAMTorus L → ℝ≥0) (q : Fin 3) (flip : Bool) :
    Measure (Fin 5 → PAMTorus L) :=
  Measure.map (fun d => taggedThirdRelativePlacement d q flip)
    (volume.withDensity (fun d => (K d : ℝ≥0∞)))

/-- The left daughter is its diagonal measure at the fixed anchor. The
    right daughter is the full Haar diagonal. Multiplying their product
    by the connector and forgetting the two internal endpoints gives the
    raw anchored binary $(2,2)$ attachment. -/
def taggedDiagonalBinaryAttachment4 (H : PAMTorus L → ℝ≥0) (q : Fin 3) (flip : Bool) :
    Measure (Fin 5 → PAMTorus L) :=
  Measure.map (taggedDiagonalSplitRelative4 q flip)
    (((Measure.dirac (0 : Fin 4 → PAMTorus L)).prod (compactFullDiagonal4 4 L)).withDensity
      fun p => (H (p.1 1 - p.2 0) : ℝ≥0∞))

/-- The binary split of the two diagonal covariance measures leaves exactly
    the single free displacement of the raw leading third-profile measure. -/
theorem taggedDiagonalBinaryAttachment4_eq_raw (H : PAMTorus L → ℝ≥0) (hH : Measurable H)
    (heven : ∀ d, H (-d) = H d) (q : Fin 3) (flip : Bool) :
    taggedDiagonalBinaryAttachment4 H q flip = taggedThirdAnchoredRawMeasure4 H q flip := by
  let X := PAMTorus L
  let Y := Fin 4 → X
  let p (d : X) : Y × Y := (0, fun _ => d)
  let g (p : Y × Y) := (H (p.1 1 - p.2 0) : ℝ≥0∞)
  have hp : Measurable p := measurable_const.prodMk (measurable_pi_lambda _ fun _ => measurable_id)
  have hg : Measurable g := (hH.comp
    (((measurable_pi_apply 1).comp measurable_fst).sub ((measurable_pi_apply 0).comp measurable_snd))).coe_nnreal_ennreal
  have hd : Measurable (fun d : X => (fun _ : Fin 4 => d) : X → Y) :=
    measurable_pi_lambda _ fun _ => measurable_id
  have hμ : (Measure.dirac (0 : Y)).prod (compactFullDiagonal4 4 L) = (volume : Measure X).map p := by
    rw [Measure.dirac_prod, compactFullDiagonal4,
      Measure.map_map measurable_prodMk_left hd]
    rfl
  have hCoords : taggedDiagonalSplitRelative4 q flip ∘ p = fun d => taggedThirdRelativePlacement d q flip := by
    funext d j
    fin_cases q <;> cases flip <;> fin_cases j <;> rfl
  have hWeight : g ∘ p = fun d => (H d : ℝ≥0∞) := by
    funext d
    change (H (0 - d) : ℝ≥0∞) = _
    rw [zero_sub, heven]
  unfold taggedDiagonalBinaryAttachment4 taggedThirdAnchoredRawMeasure4
  change Measure.map (taggedDiagonalSplitRelative4 q flip)
    (((Measure.dirac (0 : Y)).prod (compactFullDiagonal4 4 L)).withDensity g) = _
  rw [hμ, taggedMap_withDensity volume hp hg, Measure.map_map (taggedDiagonalSplitRelative4_measurable q flip) hp,
    hCoords, hWeight]

/-- Integrating any measurable test of the raw anchored measure reduces to its
    one genuine displacement, with the original connector weight. -/
theorem taggedThirdAnchoredRawMeasure4_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {K : PAMTorus L → ℝ≥0}
    (hK : Measurable K) (q : Fin 3) (flip : Bool) {F : (Fin 5 → PAMTorus L) → E} (hF : Measurable F) :
    (∫ z, F z ∂taggedThirdAnchoredRawMeasure4 K q flip) =
      ∫ d, (K d : ℝ) • F (taggedThirdRelativePlacement d q flip) := by
  unfold taggedThirdAnchoredRawMeasure4
  rw [integral_map (taggedThirdRelativePlacement_measurable q flip).aemeasurable hF.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul hK]
  simp only [NNReal.smul_def]

/-- The raw anchored measure has exactly the relative heat smoothing used
    in the weighted third-profile estimate. -/
theorem taggedThirdAnchoredRawMeasure4_smooth (s : ℝ) {K : PAMTorus L → ℝ≥0}
    (hK : Measurable K) (q : Fin 3) (flip : Bool) (z : Fin 5 → PAMTorus L) :
    (∫ w, compactDiagonalProfile4 L s (z - w) ∂taggedThirdAnchoredRawMeasure4 K q flip) =
      taggedThirdSmoothedPlacement L s (fun d => (K d : ℝ)) q flip z := by
  have hF : Measurable (fun w : Fin 5 → PAMTorus L => compactDiagonalProfile4 L s (z - w)) :=
    (compactDiagonalProfile4_measurable L s).comp (measurable_const.sub measurable_id)
  rw [taggedThirdAnchoredRawMeasure4_integral hK q flip hF]
  unfold taggedThirdSmoothedPlacement
  apply integral_congr_ae
  exact .of_forall fun _ => mul_comm _ _

omit [Fact (0 < L)] in
private theorem taggedThirdRelativePlacement_connector (d : PAMTorus L) (q : Fin 3) (flip : Bool) :
    taggedThirdRelativePlacement d q flip 0 - taggedThirdRelativePlacement d q flip 1 =
      (thirdProfilePlacement d q flip 0).2 - (thirdProfilePlacement d q flip 1).1 := by
  let u := thirdProfilePlacement d q flip
  change ((u 0).2 - (u 0).1) - ((u 1).1 - (u 0).1) = (u 0).2 - (u 1).1
  abel

/-- In the upward split the first two free coordinates are the two
    internal endpoints. Tested contraction removes them pointwise while
    retaining all three other relative coordinates. -/
theorem taggedThirdAnchoredRawMeasure4_upward_tested {K : PAMTorus L → ℝ≥0}
    (hK : Measurable K) (H : PAMTorus L → ℂ) (hH : Measurable H)
    (q : Fin 3) (flip : Bool) (ψ : (Fin 3 → PAMTorus L) → ℂ) (hψ : Measurable ψ) :
    let keep (z : Fin 5 → PAMTorus L) : Fin 3 → PAMTorus L := ![z 2,z 3,z 4]
    (∫ z, H (z 0 - z 1) * ψ (keep z) ∂taggedThirdAnchoredRawMeasure4 K q flip) =
      ∫ d, (K d : ℝ) • (H ((thirdProfilePlacement d q flip 0).2 -
        (thirdProfilePlacement d q flip 1).1) * ψ (keep (taggedThirdRelativePlacement d q flip))) := by
  intro keep
  have hKeep : Measurable keep := measurable_pi_lambda _ fun j => by
    fin_cases j
    · exact measurable_pi_apply 2
    · exact measurable_pi_apply 3
    · exact measurable_pi_apply 4
  have hTest : Measurable (fun z : Fin 5 → PAMTorus L => H (z 0 - z 1) * ψ (keep z)) :=
    (hH.comp ((measurable_pi_apply 0).sub (measurable_pi_apply 1))).mul (hψ.comp hKeep)
  rw [taggedThirdAnchoredRawMeasure4_integral hK q flip hTest]
  apply integral_congr_ae
  exact .of_forall fun d => by
    dsimp only
    rw [taggedThirdRelativePlacement_connector]

/-- The two real connector masses of the anchored third-profile summands. -/
def taggedThirdRawConnectorMass4 (K : PAMTorus L → ℝ≥0) (H : PAMTorus L → ℝ) (q : Fin 3) : ℝ :=
  (∫ z, H (z 0 - z 1) ∂taggedThirdAnchoredRawMeasure4 K q false) +
    ∫ z, H (z 0 - z 1) ∂taggedThirdAnchoredRawMeasure4 K q true

/-- The mass table from formal endpoint placements computes the masses of
    the actual anchored measures. -/
theorem taggedThirdRawConnectorMass4_eq_placement {K : PAMTorus L → ℝ≥0}
    (hKm : Measurable K) (hK : Integrable (fun d => (K d : ℝ))) (H : PAMTorus L → ℝ)
    (hH : Measurable H) (heven : ∀ d, H (-d) = H d)
    (hKH : Integrable (fun d => (K d : ℝ) * H d)) (q : Fin 3) :
    taggedThirdRawConnectorMass4 K H q = thirdProfileMass volume (fun d => (K d : ℝ)) H q := by
  have hPull (flip : Bool) :
      (∫ z, H (z 0 - z 1) ∂taggedThirdAnchoredRawMeasure4 K q flip) =
        ∫ d, (K d : ℝ) * thirdProfileConnector H d q flip := by
    have hF : Measurable (fun z : Fin 5 → PAMTorus L => H (z 0 - z 1)) :=
      hH.comp ((measurable_pi_apply 0).sub (measurable_pi_apply 1))
    rw [taggedThirdAnchoredRawMeasure4_integral hKm q flip hF]
    apply integral_congr_ae
    exact .of_forall fun d => by
      dsimp only
      rw [taggedThirdRelativePlacement_connector]
      rfl
  have hTerm (flip : Bool) : Integrable (fun d => (K d : ℝ) * thirdProfileConnector H d q flip) := by
    have hH0 := hK.mul_const (H 0)
    fin_cases q <;> cases flip
    all_goals first
      | simpa [thirdProfileConnector, thirdProfilePlacement, heven] using hKH
      | simpa [thirdProfileConnector, thirdProfilePlacement, heven] using hH0
  unfold taggedThirdRawConnectorMass4 thirdProfileMass
  rw [hPull false, hPull true, ← integral_add (hTerm false) (hTerm true)]
  simp only [mul_add]

set_option maxHeartbeats 1000000 in
theorem taggedFreePropagator4_measurable (L s : ℝ) [Fact (0 < L)] :
    Measurable (taggedFreePropagator4 L s) := by
  have hswap : Measurable (fun z : PAMTorus L × ℝ => (z.2, z.1)) :=
    measurable_snd.prodMk measurable_fst
  have hK : Measurable (fun z : PAMTorus L × ℝ => compactTorusHeat4 L z.2 z.1) := by
    change Measurable ((fun z : ℝ × PAMTorus L => compactTorusHeat4 L z.1 z.2) ∘
      (fun z : PAMTorus L × ℝ => (z.2, z.1)))
    exact (compactTorusHeat4_joint_measurable L).comp hswap
  let ν : Measure ℝ := volume.restrict (Ioc 0 s)
  have hInt : StronglyMeasurable (fun d : PAMTorus L => ∫ t : ℝ, compactTorusHeat4 L t d ∂ν) :=
    hK.stronglyMeasurable.integral_prod_right' (ν := ν)
  change Measurable (fun d : PAMTorus L => ∫ t : ℝ, compactTorusHeat4 L t d ∂ν)
  exact hInt.measurable

theorem taggedFreePropagator4_real_nonneg (L s : ℝ) [Fact (0 < L)] (d : PAMTorus L) :
    0 ≤ taggedFreePropagator4 L s d := integral_nonneg fun _ => periodHeat4Real_nonneg _ _ _

/-- Contracting an actual raw anchored profile gives the Euclidean-loop
    constants with the torus heat-image factors already included in
    `taggedHeatI` and `taggedHeatJ`. -/
theorem taggedThirdFreeRawConnectorMass4_table (L : ℝ) [Fact (0 < L)] {s : ℝ} (hs : 0 < s) :
    let K (d : PAMTorus L) := (taggedFreePropagator4 L s d).toNNReal
    let H (d : PAMTorus L) := 2 * s * compactTorusHeat4 L s d
    (taggedThirdRawConnectorMass4 K H 0, taggedThirdRawConnectorMass4 K H 1,
      taggedThirdRawConnectorMass4 K H 2) =
      (taggedHeatI L s + taggedHeatJ L s, taggedHeatI L s + taggedHeatJ L s, 2 * taggedHeatI L s) := by
  let K (d : PAMTorus L) := (taggedFreePropagator4 L s d).toNNReal
  let H (d : PAMTorus L) := 2 * s * compactTorusHeat4 L s d
  have hKval (d : PAMTorus L) : (K d : ℝ) = taggedFreePropagator4 L s d :=
    Real.coe_toNNReal _ (taggedFreePropagator4_real_nonneg L s d)
  have hK : Integrable (fun d => (K d : ℝ)) :=
    (taggedFreePropagator4_integrable L s).congr (.of_forall fun d => (hKval d).symm)
  have hKm : Measurable K := (taggedFreePropagator4_measurable L s).real_toNNReal
  have hH : Measurable H := (compactTorusHeat4_measurable L s).const_mul _
  have hEven (d : PAMTorus L) : H (-d) = H d := by simp [H, compactTorusHeat4_even]
  obtain ⟨B,hB,hHeat⟩ := periodHeat4Real_uniform
  have hKH : Integrable (fun d => (K d : ℝ) * H d) := by
    refine (hK.norm.mul_const (2 * s * (B * (s⁻¹ ^ 2 + L⁻¹ ^ 4)))).mono'
      (hK.aestronglyMeasurable.mul hH.aestronglyMeasurable) (.of_forall fun d => ?_)
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    change ‖2 * s * compactTorusHeat4 L s d‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
      (show 0 ≤ compactTorusHeat4 L s d from periodHeat4Real_nonneg L s _))]
    exact mul_le_mul_of_nonneg_left (hHeat Fact.out hs _) (by positivity)
  change (taggedThirdRawConnectorMass4 K H 0, taggedThirdRawConnectorMass4 K H 1,
    taggedThirdRawConnectorMass4 K H 2) = _
  simp_rw [taggedThirdRawConnectorMass4_eq_placement hKm hK H hH hEven hKH, hKval]
  exact taggedFreeProfile_mass_table L hs

end PAM4D
