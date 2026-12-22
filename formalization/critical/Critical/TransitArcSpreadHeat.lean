import Critical.TransitArcSpreadSymbol
import Critical.TransitArcSpreadPin

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcSpreadHeatSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

variable {μ : Measure Ω} {κ δ : ℝ}
open Trajectory.FirstContact.Outer.Residual


variable {P : Ω → Op} {H N : ℝ} {D : Ω → ℝ}

open Seed Shield.Alarm.Mass
variable {b : Seed.Cover (Real.sqrt t)} {W : Fin b.n → ℝ}

variable {α β γ v₀ : ℝ}


open RealAxis
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable (a₀ : HeatSymbol)

def stripHeat (t : ℝ) : Op :=
  ((heatRefund a₀ (t/512) 0):ℂ) • heat a₀ (t/512)

theorem strip_symmetric (t : ℝ) : Symmetric (stripHeat a₀ t) := by
  intro f g
  simp only [stripHeat,ContinuousLinearMap.smul_apply,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Shield.Spatial.heat_symm]

theorem strip_repr (ht : 0 < t) (f : E₀) (k : I) :
    (torusOperatorFourierBasis 1).repr (stripHeat a₀ t f) k =
    (Real.exp (-stripRate a₀ t k):ℂ) * (torusOperatorFourierBasis 1).repr f k := by
  rw [stripHeat,ContinuousLinearMap.smul_apply,map_smul,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul,heat_repr a₀ (show 0 < t/512 by positivity),← mul_assoc,← Complex.ofReal_mul]
  unfold heatRefund freeHeatSymbol stripRate
  rw [← Real.exp_neg,← Real.exp_add]
  congr 3
  ring

theorem strip_zero (ht : 0 < t) : stripHeat a₀ t e₀ = e₀ := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [strip_repr a₀ ht]
  by_cases hk : k = 0
  · simp [hk,stripRate]
  rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
    (torusOperatorMode_orthonormal 1).inner_eq_zero hk,mul_zero]

theorem strip_screen (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (L : Coordinates.Kinetic) :
    SplitScreen (stripHeat a₀ t) (stripJet a₀ t a L) (screenJet t a L) := by
  refine ⟨strip_symmetric a₀ t,strip_zero a₀ ht,?_⟩
  apply ContinuousLinearMap.ext
  intro f
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,strip_repr a₀ ht,stripJet,
    harmonics_repr (strip_sum a₀ ht ha L),strip_repr a₀ ht,screenJet,
    harmonics_repr (slopeAt_sum ht ha L),← mul_assoc,← mul_assoc,← Complex.ofReal_mul,
    ← Complex.ofReal_mul]
  have he (v b : ℝ) : Real.exp (-v)*(b*Real.exp (2*v))*Real.exp (-v) = b := by
    rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add,
      show -v+2*v+-v=0 by ring,Real.exp_zero,mul_one]
  rw [stripSymbol,he]

theorem strip_connector (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hs : s ∈ Icc (0:ℝ) 1) :
    SplitScreen (stripHeat a₀ t) (stripJet a₀ t (line a s) (-a)) (connector t a s) :=
  strip_screen a₀ ht (line_norm ha hs) (-a)

end Critical.LinearFlow.Meter
