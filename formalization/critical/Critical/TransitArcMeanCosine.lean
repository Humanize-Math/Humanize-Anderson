import Critical.TransitArcShapeEnergy
import Critical.TransitArcPinPrice

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcMeanCosineSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

theorem cosine_average {μ : Measure Ω} {F : I → Ω → ℝ} {Y : Ω → ℝ}
    (hf : ∀ k, Integrable (F k) μ) (hy : Integrable Y μ)
    (hh : ∀ᵐ z ∂μ, |cosine (fun k => F k z) i j| ≤ Y z) :
    |cosine (mean μ F) i j| ≤ ∫ z, Y z ∂μ := by
  let k := direction i j
  have he : cosine (mean μ F) i j = ∫ z, cosine (fun l => F l z) i j ∂μ := by
    change ((∫ z, F 0 z ∂μ) - ((∫ z, F k z ∂μ)+(∫ z, F (-k) z ∂μ))/2)/unit =
      ∫ z, (F 0 z - (F k z+F (-k) z)/2)/unit ∂μ
    have hq : Integrable (fun z => (F k z + F (-k) z)/2) μ :=
      ((hf k).add (hf (-k))).div_const 2
    rw [integral_div,integral_sub (hf 0) hq,integral_div,integral_add (hf k) (hf (-k))]
  rw [he,← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hy (by simpa only [Real.norm_eq_abs] using hh)

theorem mean_price (hp : 0 < p) (hp' : 1/2 ≤ p) (hq : 0 < q) (he : |q-p| ≤ 512) :
    |q^2/p-p| ≤ 525312 := by
  rw [show q^2/p-p = (q-p)*((q+p)/p) by field_simp; ring,
    abs_mul,abs_of_pos (by positivity : 0 < (q+p)/p)]
  have hh : (q+p)/p ≤ 1026 := (div_le_iff₀ hp).mpr (by linarith only [hp',(abs_le.mp he).2])
  exact (mul_le_mul he hh (by positivity) (by norm_num)).trans (by norm_num)

end Critical.LinearFlow.Meter
