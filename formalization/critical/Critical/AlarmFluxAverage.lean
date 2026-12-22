import Critical.AlarmFluxConvolution

/-! Obtain the second relative moment from the exponential bound on
the actual marked kernel.  Its radius is the earlier stamp, whereas
the test function uses the observation radius. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400

open scoped ComplexConjugate
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

local notation "ν" => (volume : Measure UnitTorus)
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))

open Trajectory.FirstContact.Contact

theorem second_moment {b H : ℝ} (hb : 0 < b) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {w : ℝ}, 0 < w → ∀ g : UnitTorus → ℝ, Continuous g →
    (∀ y, |g y| ≤ H*w⁻¹^4*edge b w 0 y) → (∫ y, ‖y‖^2 * |g y|) ≤ C*w^2 := by
  obtain ⟨A,hA,h⟩ := edges (half_pos hb)
  refine ⟨H*(4/b)^2*A,by positivity,?_⟩
  intro w hw g hc hg
  let k := H*w⁻¹^4*(4*w/b)^2
  have hk : 0 ≤ k := by unfold k; positivity
  have hi {f : UnitTorus → ℝ} (h : Continuous f) : Integrable f ν :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := hi (show Continuous (edge (b/2) w 0) by unfold edge; fun_prop)
  refine (integral_mono (hi (show Continuous (fun y => ‖y‖^2*|g y|) by fun_prop))
    (he.const_mul k) ?_).trans ?_
  · intro y
    have hu : ‖y‖ ≤ (4*w/b)*Real.exp (b*(‖y‖/w)/4) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (by positivity))
      field_simp
      rw [le_div_iff₀ (by positivity)]
      exact le_of_eq (by ring)
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu 2) (hg y)
      (abs_nonneg _) (sq_nonneg _)).trans_eq ?_
    dsimp only [k,edge]
    rw [dist_zero_left,mul_pow,← Real.exp_nat_mul]
    rw [show -(b/2)*(‖y‖/w) = (2:ℕ)*(b*(‖y‖/w)/4) + -b*(‖y‖/w) by push_cast; ring,
      Real.exp_add]
    ring
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (h hw 0) hk).trans_eq ?_
    unfold k
    field_simp
    ring

variable {Z : Type} [MeasurableSpace Z] {V : Z → UnitTorusOperator}
  (μ : Measure Z) [IsProbabilityMeasure μ] {U : UnitTorusOperator}
  {t : ℝ}

theorem averaged (hc : HeatBudget.Controlled V)
    (hu : ∀ f g, ⟪f,U g⟫_ℂ = ∫ z, ⟪f,V z g⟫_ℂ ∂μ) (f g : UnitTorusL2) :
    (⟪f,U g⟫_ℂ).re = ∫ z, (⟪f,V z g⟫_ℂ).re ∂μ := by
  obtain ⟨A,hA⟩ := hc.measured f g
  have hi : Integrable (fun z => ⟪f,V z g⟫_ℂ) μ :=
    (integrable_const A).mono' hA.meas.aestronglyMeasurable (.of_forall hA.size)
  rw [hu]
  exact (integral_re hi).symm

omit [IsProbabilityMeasure μ] in
theorem flat_of_average (ht : 0 < t)
    (hu : ∀ f g, ⟪f,U g⟫_ℂ = ∫ z, ⟪f,V z g⟫_ℂ ∂μ)
    (hs : ∀ x : ℝ, Force.Stationary μ V x)
    (a x y : UnitTorus) :
    (physicalHeatSmoothedKernel ht U (x+a,y+a)).re =
      (physicalHeatSmoothedKernel ht U (x,y)).re := by
  let s := Real.log (Real.sqrt (16*t))
  have he : t = radiusTime s/16 := by
    unfold radiusTime s
    rw [Real.exp_log (by positivity : 0 < Real.sqrt (16*t)),Real.sq_sqrt (by positivity)]
    ring
  suffices hh : ∀ s, (physicalHeatSmoothedKernel (Force.peeling s) U (x+a,y+a)).re =
      (physicalHeatSmoothedKernel (Force.peeling s) U (x,y)).re from by
    revert ht
    rw [he]
    intro ht
    exact hh s
  intro r
  let z : Force.Ends (Fin 1) := fun i => if i.2 then y else x
  have h := hs r 1 a z
  simp only [Force.tensor,physicalHeatCumulant,uvOrderedCumulant_fin_one,
    physicalHeatSmoothedKernel] at h
  unfold physicalHeatSmoothedKernel
  rw [hu,hu]
  exact congrArg Complex.re h

end Critical.Shield.Alarm.OffBall.Source.Mark
