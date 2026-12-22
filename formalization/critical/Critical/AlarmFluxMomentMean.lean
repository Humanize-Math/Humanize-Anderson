import Critical.AlarmFluxAverage
import Critical.AlarmFluxCell

/-! A first absolute moment of the normalized, heated kernel bounds
the unheated spatial constant mode. The same estimate applies to a
jump, a continuous derivative or the error at the first stamp. -/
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

theorem mode_error :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ],
    ∀ {t w L A S : ℝ}, 0 < w → 1 ≤ L → 0 ≤ A → 0 ≤ S →
    ∀ (ht : 0 < t) (V : Z → UnitTorusOperator), HeatBudget.Controlled V →
      Moments μ id (fun z => (w^2)⁻¹ • raw ht (V z)) w L A S →
      |∫ z, (⟪unitVector,V z unitVector⟫_ℂ).re ∂μ| ≤ D * A * amount L S 1 := by
  obtain ⟨D,hD,hh⟩ := exists_integral_physicalNonlinearWeight_le
  refine ⟨D,hD,?_⟩
  intro Z _ μ _ t w L A S hw hl ha hs ht V hV h
  letI : Fact (0 < 1/w) := ⟨by positivity⟩
  obtain ⟨U,hu⟩ := hV.avg_exists μ
  let K := physicalHeatSmoothedKernel ht U
  have hc : Continuous K := continuous_physicalHeatSmoothedKernel ht U
  let E := A * amount L S 1
  have he : 0 ≤ E := mul_nonneg ha (bound hl hs 1)
  have he' : (∫ z, (⟪unitVector,V z unitVector⟫_ℂ).re ∂μ) = ∫ p, (K p).re ∂ρ := by
    rw [← averaged μ hV hu,show (∫ p, (K p).re ∂ρ) = _ from integral_re (hc.integrable_of_hasCompactSupport
      (μ := ρ) (HasCompactSupport.of_compactSpace _))]
    unfold K
    rw [integral_physicalHeatSmoothedKernel_eq_constant]
    rfl
  let W (p : UnitTorus × UnitTorus) := physicalNonlinearWeight w (dist p.1 p.2)
  have hi : Integrable W ρ :=
    (continuous_physicalNonlinearWeight_dist hw).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hW : (∫ p, W p ∂ρ) ≤ D*w^4 := by
    rw [integral_prod W hi]
    refine (integral_mono hi.integral_prod_left (integrable_const _) (fun x => hh hw x)).trans_eq ?_
    rw [integral_const,measureReal_univ_eq_one,one_smul]
  rw [he',← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hi.const_mul (E/w^4)) (.of_forall fun p => ?_)).trans ?_
  · obtain ⟨x,y⟩ := p
    have hh := (h x y 1 Nat.one_pos).2
    let B := w^4*(1+dist x y/w)^16
    have hb : 0 < B := by unfold B; positivity
    have eq (z : Z) : envelopeAt (fun z => (w^2)⁻¹ • raw ht (V z)) id w x y z =
        B*(physicalHeatSmoothedKernel ht (V z) (x,y)).re := by
      change w^6 * (1+dist x y/w)^16 * ((w^2)⁻¹ * (physicalHeatSmoothedKernel ht (V z) (x,y)).re) =
        B*_
      unfold B
      field_simp
      ring
    simp only [eq,pow_one] at hh
    have hbnd := abs_integral_le_integral_abs.trans hh
    rw [integral_const_mul,abs_mul,abs_of_pos hb] at hbnd
    change ‖(physicalHeatSmoothedKernel ht U (x,y)).re‖ ≤ E/w^4 * physicalNonlinearWeight w (dist x y)
    rw [Real.norm_eq_abs,physicalHeatSmoothedKernel,averaged μ hV hu,
      physicalNonlinearWeight,← div_eq_mul_inv,div_div]
    exact (le_div_iff₀ hb).mpr ((mul_comm _ _).trans_le hbnd)
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ E/w^4)).trans_eq
      (by unfold E; field_simp; ring)

end Critical.Shield.Alarm.OffBall.Source.Mark
