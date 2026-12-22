import PaperAlignment.PowerSigmaCold
import Critical.TransitArcGreenTop

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentRatioParticleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β : ℝ}
variable [HeatRatio]
namespace Gauge
namespace Board
open Tangent Tangent.Cubic.Warm Room
local notation "H₀" => UnitTorusL2
local notation "ν" => (volume : Measure UnitTorus)
def scanConst : ℝ := let K := exists_physicalHeatVector_norm_le_inverse.choose
  max ratioConst ((4/heatRatio)^3*K^2)

theorem scan_const_nonneg : 0 ≤ scanConst := by
  unfold scanConst
  exact ratio_const_nonneg.trans (le_max_left _ _)

def scanParticle (a : Contact (ℕ → Ω) β) (x : UnitTorus) : H₀ :=
  ((a.S^2:ℝ):ℂ) • Shot.ratioSource a x

theorem scan_particle_bound (a : Contact (ℕ → Ω) β) (hu : a.S ≤ 1) (x : UnitTorus) :
    ‖scanParticle a x‖ ≤ scanConst := by
  have hs := a.positive
  rw [scanParticle,norm_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  rw [mul_comm,← le_div_iff₀ (sq_pos_of_pos hs)]
  exact (ratio_source a hu x).trans (div_le_div_of_nonneg_right
    (le_max_left _ _) (sq_nonneg _))

theorem scan_particle_sup (a : Contact (ℕ → Ω) β) (hu : a.S ≤ 1) (x : UnitTorus) :
    ∀ᵐ y ∂ν, ‖scanParticle a x y‖ ≤ scanConst/a.S := by
  have hs := a.positive
  have hσ := heatRatio_pos
  let t := a.S/4*heatRatio
  have ht : 0 < t := by unfold t; positivity
  have hr : t ≤ 1 := by unfold t; nlinarith only [hs,hσ,hu,heatRatio_le]
  let T := torusFourierHeat (L:=1) t ht.le
  let E := ratioHat a.a hs hu
  let k := exists_physicalHeatVector_norm_le_inverse.choose
  have hk : 0 ≤ k := exists_physicalHeatVector_norm_le_inverse.choose_spec.1
  let f := physicalHeatVector (L:=1) ht
  have hb (y : UnitTorus) : ‖f y‖ ≤ k*t⁻¹ :=
    exists_physicalHeatVector_norm_le_inverse.choose_spec.2 ht hr y
  have he : T (E (f x)) = E (T (f x)) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext i
    rw [show T = torusFourierHeat (L:=1) t ht.le from rfl,torusFourierHeat_repr,
      show E = ratioHat a.a hs hu from rfl,ratioHat,torusFourierMultiplier_repr,
      torusFourierMultiplier_repr,torusFourierHeat_repr,mul_left_comm]
  have h₁ : T (f x) = physicalHeatVector
      (show 0 < a.S/2*heatRatio by positivity) x := by
    rw [show T (f x) = physicalHeatVector (add_pos ht ht) x from
      physicalHeatVector_add ht ht x]
    congr 2
    unfold t
    ring
  have hm : scanParticle a x = T ((a.S:ℂ) • E (f x)) := by
    rw [map_smul,he,h₁,show E = ratioHat a.a hs hu from rfl,Shot.ratioHat_source,smul_smul,
      scanParticle,Complex.ofReal_pow,pow_two]
  rw [hm]
  filter_upwards [physicalHeat_apply_eventuallyEq_inner ht ((a.S:ℂ) • E (f x))] with y hy
  change T _ y = ⟪f y,_⟫_ℂ at hy
  rw [hy]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hs.le]
  have hv : ‖E (f x)‖ ≤ (4/heatRatio)*(k*t⁻¹) :=
    (E.le_of_opNorm_le (ratioHat_norm a.a hs hu) _).trans (mul_le_mul_of_nonneg_left (hb x)
      (by positivity))
  refine (mul_le_mul (hb y) (mul_le_mul_of_nonneg_left hv hs.le)
    (by positivity) (by positivity)).trans ?_
  calc
    _ = (4/heatRatio)^3*k^2/a.S := by unfold t; field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) hs.le


end Board
end Gauge
end Critical.Shield.Method.Vary

end

