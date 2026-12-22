import Critical.TransitArcLegFree
import Critical.AlarmTransportSlot

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local notation "ν₁" => (volume : Measure UnitTorus)
local instance arcSpanMaximumFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcSpanMaximumSpace : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm.Mass Tangent.Even Stay.Source
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Q : Ω → Op} {r t A B C : ℝ} {a : Coordinates.Kinetic}
  {x y : UnitTorus} {hr : 0 < r}


open Trajectory.Body

theorem span_ball (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) {u : E₀} (hA : 0 ≤ A)
    (hu : u ∈ supBall A) : greenColumn t a ha u ∈ supBall (t*A) := by
  rcases hA.eq_or_lt with he|hA
  · subst A
    have hu' := norm_le_zero_iff.mp (supBall_norm le_rfl hu)
    rw [hu',map_zero,mul_zero]
    filter_upwards [Lp.coeFn_zero ℂ 2 ν₁] with z hz
    simp [hz]
  let c := (A:ℂ)
  have hc : ‖c‖ = A := by rw [show c = (A:ℂ) from rfl,Complex.norm_real,Real.norm_of_nonneg hA.le]
  have hc' : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact hA.ne')
  have hv : c⁻¹ • u ∈ supBall 1 := by
    filter_upwards [hu,Lp.coeFn_smul c⁻¹ u] with z hz he
    rw [he,Pi.smul_apply,norm_smul,norm_inv,hc]
    exact (inv_mul_le_iff₀ hA).mpr (by simpa using hz)
  obtain ⟨v,hv',he⟩ := green_average_bound (Modes.matrixHeat _ (cube (0,0,a) ha)) (cube (0,0,a) ha) rfl ht hv
  have he' : greenColumn t a ha u = c • ((t:ℂ) • v) := by
    rw [← he,← map_smul,smul_inv_smul₀ hc']
    rfl
  rw [he',smul_smul]
  filter_upwards [hv',Lp.coeFn_smul (c*(t:ℂ)) v] with z hz hv
  rw [hv,Pi.smul_apply,norm_smul,norm_mul,hc,Complex.norm_real,Real.norm_of_nonneg ht.le,
    mul_comm A]
  exact mul_le_of_le_one_right (by positivity) hz

theorem span_maximum (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hr : 0 < r)
    (u : E₀) (hA : 0 ≤ A) (hu : ∀ z, ‖⟪physicalHeatVector hr z,u⟫_ℂ‖ ≤ A)
    (x : UnitTorus) :
    ‖⟪physicalHeatVector hr x,greenColumn t a ha u⟫_ℂ‖ ≤ t*A := by
  have hv : torusFourierHeat r hr.le u ∈ supBall A := by
    filter_upwards [physicalHeat_apply_eventuallyEq_inner hr u] with z hz
    rw [hz]
    exact hu z
  have he : greenColumn t a ha (torusFourierHeat r hr.le u) =
      torusFourierHeat r hr.le (greenColumn t a ha u) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    simp only [greenColumn,green_repr _ ht,torusFourierHeat_repr]
    rw [mul_left_comm]
  have hh := span_ball ht ha hA hv
  rw [he] at hh
  have hm : (fun z => max ‖⟪physicalHeatVector hr z,greenColumn t a ha u⟫_ℂ‖ (t*A)) =ᵐ[ν₁]
      (fun _ => t*A) := by
    filter_upwards [physicalHeat_apply_eventuallyEq_inner hr (greenColumn t a ha u),hh]
      with z hz hi
    rw [← hz,max_eq_right hi]
  exact max_eq_right_iff.mp (congrFun (Measure.eq_of_ae_eq hm
    (((continuous_physicalHeatVector hr).inner continuous_const).norm.max continuous_const)
    continuous_const) x)

end Critical.LinearFlow.Meter
