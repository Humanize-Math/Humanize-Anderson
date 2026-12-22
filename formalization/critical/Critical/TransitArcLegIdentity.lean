import Critical.TransitArcLegSwitched

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegIdentitySeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {F G : (ℕ → Ω) → E₀} {t w A B K D κ R : ℝ} {b : Seed.Cover w}
local notation "ν₀" => Seed.product P

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
local notation "μ₀" => (Seed.product P : Measure (ℕ → Ω))
variable {f : Fin b.n → (ℕ → Ω) → E₀}

open RealAxis
variable {a₀ : HeatSymbol} {a L : Coordinates.Kinetic} {s η σ N Z : ℝ}
  {p : Seed.Cover (Real.sqrt t)} {d : Modes.Sample (ℕ → Ω)} {Q : (ℕ → Ω) → Op}




open Trajectory.Body
local instance arcLegIdentityOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {x : Coordinates.Kinetic}
local notation "I" => Grid 4


theorem switched_same (ht : 0 < t) (hx : ‖x‖ ≤ 1/8) :
    switchedGreen ht hx hx = greenColumn t x hx := by
  apply ContinuousLinearMap.ext
  intro u
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  have he : (switchedMass t x x k)⁻¹ = cutoffGreenSymbol t (refSymbol x k) :=
    (eq_inv_of_mul_eq_one_left (cutoffGreenSymbol_mul_regularized ht (refSymbol_pos hx k))).symm
  rw [switched_repr,he,greenColumn,green_repr _ ht]
  rfl

theorem scalar_exchange {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (he : p-q = r)
    (z : ℂ) : ((q⁻¹:ℝ):ℂ)*z-((p⁻¹:ℝ):ℂ)*z =
      ((p⁻¹:ℝ):ℂ)*((r:ℂ)*(((q⁻¹:ℝ):ℂ)*z)) := by
  have hh : q⁻¹-p⁻¹ = p⁻¹*r*q⁻¹ := by
    rw [← he]
    field_simp
    exact Or.inl (mul_comm _ _)
  rw [← sub_mul,← Complex.ofReal_sub,hh,Complex.ofReal_mul,Complex.ofReal_mul,mul_assoc,mul_assoc]

theorem switched_resolvent (ht : 0 < t) (hx : ‖x‖ ≤ 1/8) (ha : ‖a‖ ≤ 1/8) :
    switchedGreen ht hx ha-greenColumn t x hx =
      greenColumn t x hx*(screen t x-screen t a)*switchedGreen ht hx ha := by
  rw [← switched_same ht hx]
  apply ContinuousLinearMap.ext
  intro u
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,map_sub,lp.coeFn_sub,
    Pi.sub_apply,switched_repr,screen,harmonics_repr (shift_sum ht hx),
    harmonics_repr (shift_sum ht ha)]
  rw [← mul_sub,← sub_mul (refShift t x k:ℂ),← Complex.ofReal_sub]
  exact scalar_exchange ((show 0 < (1:ℝ)/2 by norm_num).trans_le (switchedMass_half ht hx hx k))
    ((show 0 < (1:ℝ)/2 by norm_num).trans_le (switchedMass_half ht hx ha k))
    (by rw [switchedMass,switchedMass,add_sub_add_left_eq_sub]) _

end Critical.LinearFlow.Meter
