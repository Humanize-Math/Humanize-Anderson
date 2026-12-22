import Critical.TransitArcLegFree

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegSwitchedSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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
local instance arcLegSwitchedOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


variable {x : Coordinates.Kinetic}
local notation "I" => Grid 4

def switchedMass (t : ℝ) (x a : Coordinates.Kinetic) (k : I) := refSymbol x k + refShift t a k

theorem switchedMass_half (ht : 0 < t) (hx : ‖x‖ ≤ 1/8) (ha : ‖a‖ ≤ 1/8) (k : I) :
    1/2 ≤ switchedMass t x a k := by
  have hh : 1 ≤ massiveFrequency 1 k := by
    change 1 ≤ 1+frequency k
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have he : 0 < refShift t a k := correctionSymbol_pos ht (refSymbol_pos ha k)
  unfold switchedMass
  linarith only [hh,refSymbol_low hx k,he]

theorem switchedMass_zero (t : ℝ) (x a : Coordinates.Kinetic) :
    switchedMass t x a 0 = refSum t a 0 := by
  have he (b : Coordinates.Kinetic) : refSymbol b 0 = 1 := by
    simp [refSymbol,Modes.matrixSymbol,Modes.matrixForm,periodicFrequency,gridPoint]
  rw [switchedMass,refSum,he,he]

def switchedGreen (ht : 0 < t) (hx : ‖x‖ ≤ 1/8) (ha : ‖a‖ ≤ 1/8) : Op :=
  torusFourierMultiplier (fun k => (((switchedMass t x a k)⁻¹:ℝ):ℂ)) zero_le_two (fun k => by
    have hh := switchedMass_half ht hx ha k
    have hp : 0 < switchedMass t x a k := lt_of_lt_of_le (by norm_num) hh
    rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_le_iff_one_le_mul₀ hp]
    linarith only [hh])

theorem switched_repr (ht : 0 < t) (hx : ‖x‖ ≤ 1/8) (ha : ‖a‖ ≤ 1/8)
    (u : E₀) (k : I) :
    (torusOperatorFourierBasis 1).repr (switchedGreen ht hx ha u) k =
      (((switchedMass t x a k)⁻¹:ℝ):ℂ) * (torusOperatorFourierBasis 1).repr u k := by
  rw [switchedGreen,torusFourierMultiplier_repr]

theorem switchedGreen_mode (ht : 0 < t) (hx : ‖x‖ ≤ 1/8) (ha : ‖a‖ ≤ 1/8) (k : I) :
    switchedGreen ht hx ha (torusOperatorMode 1 k) =
      (((switchedMass t x a k)⁻¹:ℝ):ℂ) • torusOperatorMode 1 k := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext l
  rw [switched_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases he : l = k
  · rw [he]
  rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
    (torusOperatorMode_orthonormal 1).inner_eq_zero he,mul_zero,mul_zero]

end Critical.LinearFlow.Meter
