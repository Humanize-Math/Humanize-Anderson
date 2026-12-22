import Critical.ClockFrozenLow

/-! Cancellation of the direct principal form against the explicit reference matrix. -/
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

open Character Quadrature Return.Difference
variable {G J : KineticMatrix} {η : ℝ}

open Shield.Alarm.Mass.Force.Mean PairPath
variable {d C : ℝ}

theorem difference_bound (hi : Inputs V D a x) (hs : Stationary μ V x)
    (r : Rule G (radiusTime x) d) (hg : 1/2 ≤ Real.sqrt G.det) (hJ : ∀ i j, |J i j| ≤ η)
    (ht : radiusTime x ≤ 1) (i j : Fin 4) :
    let m := direction i j
    let q := fun k => meanDot μ V G J x k - axisValue J k - boundary μ V G J x k
    |q 0 - (q m + q (-m))/2| ≤ 1088 * η * Character.allowance * Mean.pairCost μ V x := by
  let m := direction i j
  have hh := mean_series hi hs r hJ
  have hc (k : Grid 4) : gauss G (radiusTime x) (1/2) k * |secondDiff μ V k m| ≤
      Character.allowance*radiusTime x * Mean.pairCost μ V x := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
      (Pin.angular hi hs r.wide ht k i j)
    rw [Stable.damp,gauss,Real.exp_le_exp]
    linarith only [arg_nonneg r.wide r.time k]
  have hw := r.time
  refine le_trans (weighted r hg hJ (Y:=fun k => secondDiff μ V k m) ?_ hc)
    (le_of_eq (by field_simp; ring))
  refine ((hh 0).sub (((hh m).add (hh (-m))).div_const 2)).congr_fun fun k => ?_
  unfold secondDiff
  ring

theorem scalar_bound (hi : Inputs V D a x) (hs : Stationary μ V x)
    (r : Rule G (radiusTime x) d) (hg : 1/2 ≤ Real.sqrt G.det) (hJ : ∀ i j, |J i j| ≤ η)
    (ht : radiusTime x ≤ 1/256)
    (hc : fullCost μ V x physicalMeanEndpointOrder ≤ C) (i j : Fin 4) :
    |diff (fun k => meanDot μ V G J x k - axisValue J k) i j| ≤
      1088 * η * Character.allowance * Mean.pairCost μ V x + 2048*η*(C+C^2) := by
  have hu := difference_bound hi hs r hg hJ (ht.trans (by norm_num)) i j
  have hz : boundary μ V G J x 0 = 0 := by
    simp only [boundary,linear_zero,connector_zero,zero_mul,add_zero]
  dsimp only at hu
  rw [hz,sub_zero] at hu
  have h₁ := boundary_bound hi hs r.wide ht hJ hc (direction_bound i j)
  have hk : squareSum (periodicFrequency 1 (-(direction i j))) ≤ 128 := by
    simpa only [squareSum,periodicFrequency,gridPoint,Pi.neg_apply,Int.cast_neg,
      mul_neg,neg_sq] using direction_bound i j
  have h₂ := boundary_bound hi hs r.wide ht hJ hc hk
  unfold diff
  dsimp only
  rw [abs_div,abs_of_pos (zero_lt_one.trans_le unit_range.1)]
  refine (div_le_self (abs_nonneg _) unit_range.1).trans ?_
  rw [abs_le] at hu h₁ h₂ ⊢
  constructor <;> linarith only [hu,h₁,h₂]

theorem cancel (hJ : ∀ i j, J i j = J j i) (f : Grid 4 → ℝ) :
    J + matrix f = matrix (fun k => f k - axisValue J k) := by
  have he : J + matrix f = matrix (bowl J) + matrix f := by rw [bowl_matrix hJ]
  rw [he]
  ext i j
  simp only [matrix,Matrix.of_apply,Matrix.add_apply,Critical.Coordinates.extract,diff,
    bowl,axisValue]
  split <;> ring

theorem matrix_bound (hi : Inputs V D a x) (hs : Stationary μ V x)
    (r : Rule G (radiusTime x) d) (hg : 1/2 ≤ Real.sqrt G.det) (hJ : ∀ i j, |J i j| ≤ η)
    (hj : ∀ i j, J i j = J j i) (ht : radiusTime x ≤ 1/256)
    (hc : fullCost μ V x physicalMeanEndpointOrder ≤ C) (i j : Fin 4) :
    |matrixDot μ V G J x i j| ≤
      2 * (1088 * η * Character.allowance * Mean.pairCost μ V x + 2048*η*(C+C^2)) := by
  have hu := scalar_bound hi hs r hg hJ ht hc
  rw [matrixDot,cancel hj,matrix,Matrix.of_apply,Critical.Coordinates.extract]
  split
  · exact (hu i i).trans (le_mul_of_one_le_left ((abs_nonneg _).trans (hu i i)) one_le_two)
  · have h₁ := abs_le.mp (hu i j)
    have h₂ := abs_le.mp (hu i i)
    have h₃ := abs_le.mp (hu j j)
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,h₃]

end Critical.TwoLoop.Physical.Frozen
