import Critical.SpatialFourthRestricted

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthCorridorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthCorridorProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
namespace Gate
open Method.MeanPath
variable {x : UnitTorus} {R w s t τ n A B C D M T : ℝ} {u : UnitTorusL2}


open scoped ContinuousMap

/-- On the selected output set every input bit occurring in the local
formula lies in V. Integrating over the two restricted measures therefore
only costs one observation volume. -/
theorem mass_restricted (Q : C(UnitTorus,ℝ)) (h : 0 < R+2*w)
    {U V : Set UnitTorus} (hu : MeasurableSet U) 
    (link : ∀ x ∈ U, region x R w ⊆ V) :
    (∫ x in U, (mass x R w Q)^2 ∂ν) ≤ (4*(R+2*w))^4 * restricted V Q ^2 := by
  let f (z : UnitTorus × UnitTorus) := (Q z.2)^2
  let E := {z : UnitTorus × UnitTorus | dist z.2 z.1 ≤ R+2*w}
  have hE : MeasurableSet E := measurableSet_le
    (continuous_snd.dist continuous_fst).measurable measurable_const
  have hc : Continuous f := (Q.continuous.comp continuous_snd).pow 2
  have hf : Integrable f (((ν).restrict U).prod ((ν).restrict V)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let F (x y : UnitTorus) := E.indicator f (x,y)
  have he : Integrable (Function.uncurry F) (((ν).restrict U).prod ((ν).restrict V)) :=
    hf.indicator hE
  have eq : (∫ x in U, (mass x R w Q)^2 ∂ν) =
      ∫ x in U, ∫ y in V, F x y ∂ν ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hu] with x hx
    have hr : MeasurableSet (region x R w) := measurableSet_closedBall
    have h₀ : (ν).restrict (region x R w) = ((ν).restrict V).restrict (region x R w) := by
      rw [Measure.restrict_restrict hr, Set.inter_eq_self_of_subset_left (link x hx)]
    rw [mass,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),h₀,
      ← integral_indicator hr]
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    have hxy : (x,y) ∈ E ↔ y ∈ region x R w := Iff.rfl
    unfold F
    by_cases hit : (x,y) ∈ E
    · simp [hit,hxy.mp hit,f]
    · simp [hit,mt hxy.mpr hit]
  rw [eq,integral_integral_swap he,restricted_sq,← integral_const_mul]
  have hi : Integrable (fun y => (Q y)^2) ((ν).restrict V) :=
    (Q.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine integral_mono he.integral_prod_right (hi.const_mul _) (fun y => ?_)
  have eq' : (∫ x in U, F x y ∂ν) = ((ν).restrict U).real (region y R w) * (Q y)^2 := by
    rw [← smul_eq_mul,← setIntegral_const,← integral_indicator (show MeasurableSet (region y R w) from measurableSet_closedBall)]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    have hxy : (x,y) ∈ E ↔ x ∈ region y R w := by
      change dist y x ≤ _ ↔ dist x y ≤ _
      rw [dist_comm]
    unfold F
    by_cases hit : (x,y) ∈ E
    · simp [hit,hxy.mp hit,f]
    · simp [hit,mt hxy.mpr hit]
  rw [eq']
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [Measure.real,Measure.restrict_apply (show MeasurableSet (region y R w)
    from measurableSet_closedBall)]
  have hm := Seed.ball_upper y (mul_pos (by norm_num : (0:ℝ) < 2) h)
  exact (measureReal_mono (Set.inter_subset_left.trans (Metric.closedBall_subset_ball
    (show R+2*w < 2*(R+2*w) by linarith)))).trans (hm.trans_eq (by ring))

end Gate
end Critical.Shield.Spatial
