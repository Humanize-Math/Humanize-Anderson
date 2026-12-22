import Critical.ClockFrozenJacobi

/-! Frozen-parameter measurements for a single physical sample. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Frozen
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}

open Quadrature Trajectory.Body LinearFlow.Meter
variable {d : Modes.Sample Z} {b v : Trajectory.Body} {M t : ℝ}
local notation "πₖ" => Trajectory.Body.kinetic
local notation "e" => torusOperatorMode 1

open Return.Difference

def measured (μ : Measure Z) (d : Modes.Sample Z) (x : ℝ) (b : Trajectory.Body) (k : Grid 4) :=
  ∫ z, ordinary d (radiusTime x) (πₖ b) k z ∂μ

def measuredMatrix (μ : Measure Z) (d : Modes.Sample Z) (x : ℝ) (b : Trajectory.Body) :=
  G b + matrix (measured μ d x b)

def measuredVar (μ : Measure Z) (d : Modes.Sample Z) (x : ℝ) (b : Trajectory.Body) :=
  ProbabilityTheory.variance (ordinary d (radiusTime x) (πₖ b) 0) μ

def measuredClock (μ : Measure Z) (d : Modes.Sample Z) (x : ℝ) (b : Trajectory.Body) :=
  Real.sqrt (measuredMatrix μ d x b).det / (Return.d₀ * measuredVar μ d x b)

theorem matrix_change {F : ℝ → Grid 4 → ℝ} {Y : Grid 4 → ℝ}
    (h : ∀ k, HasDerivAt (fun u => F u k) (Y k) 0) (i j : Fin 4) :
    HasDerivAt (fun u => matrix (F u) i j) (matrix Y i j) 0 := by
  have hd (i j : Fin 4) : HasDerivAt (fun u => diff (F u) i j) (diff Y i j) 0 :=
    ((h 0).sub (((h (direction i j)).add (h (-(direction i j)))).div_const 2)).div_const unit
  by_cases he : i = j
  · simp only [matrix,Matrix.of_apply,Critical.Coordinates.extract,if_pos he]
    exact hd i i
  simp only [matrix,Matrix.of_apply,Critical.Coordinates.extract,if_neg he]
  exact (((hd i j).sub (hd i i)).sub (hd j j)).div_const 2

theorem principal_change (b v : Trajectory.Body) (i j : Fin 4) :
    HasDerivAt (fun u : ℝ => G (b+u • v) i j) ((G (b+v)-G b) i j) 0 := by
  simp only [G,Matrix.of_apply,Matrix.sub_apply,Prod.snd_add,
    Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_sub_add_left_eq_sub,add_sub_cancel_left]
  simpa only [one_mul] using ((((hasDerivAt_id' (0:ℝ)).mul_const
    (v.2.2 (index i j))).const_add (b.2.2 (index i j))).const_add ((1:KineticMatrix) i j))

variable (h : Secure d (radiusTime x) (πₖ b) M) (g : LinearFlow.Meter.Frame d (πₖ b))
    (hb : ‖πₖ b‖ < 1/8)
include h g hb

theorem matrix_derivative (μ : Measure Z) [IsProbabilityMeasure μ] (v : Trajectory.Body)
    (i j : Fin 4) :
    HasDerivAt (fun u : ℝ => measuredMatrix μ d x (b+u • v) i j)
      (matrixDot μ (field d x b) (G b) (G (b+v)-G b) x i j) 0 := by
  have hh (k : Grid 4) : HasDerivAt (fun u : ℝ => measured μ d x (b+u • v) k)
      (meanDot μ (field d x b) (G b) (G (b+v)-G b) x k) 0 := by
    simp only [measured,map_add,map_smul]
    exact mean_derivative h g hb μ v k
  exact (principal_change b v i j).add
    (matrix_change (F:=fun u => measured μ d x (b+u • v)) hh i j)

theorem clock_derivative (μ : Measure Z) [IsProbabilityMeasure μ] (v : Trajectory.Body)
    (hc : matrixCube (measuredMatrix μ d x b) (1/32)) (hp : 0 < measuredVar μ d x b) :
    HasDerivAt (fun u : ℝ => measuredClock μ d x (b+u • v))
      (measuredClock μ d x b * (((measuredMatrix μ d x b)⁻¹ *
        matrixDot μ (field d x b) (G b) (G (b+v)-G b) x).trace/2 -
          varianceDot μ (field d x b) (G b) (G (b+v)-G b) x / measuredVar μ d x b)) 0 := by
  have hd : HasDerivAt (fun u : ℝ => measuredVar μ d x (b+u • v))
      (varianceDot μ (field d x b) (G b) (G (b+v)-G b) x) 0 := by
    simp only [measuredVar,map_add,map_smul]
    exact variance_derivative h g hb μ v
  have hh := clock_deriv (Q:=fun u => measuredMatrix μ d x (b+u • v))
    (by simpa only [zero_smul,add_zero] using hc)
    (by simpa only [zero_smul,add_zero] using hp) hd (matrix_derivative h g hb μ v)
  simpa only [measuredClock,zero_smul,add_zero] using hh

end Critical.TwoLoop.Physical.Frozen
