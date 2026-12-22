import Critical.ModulationTranslate
import Critical.ModulationSlope
import Critical.ModulationContact

/-! Uniform commutator estimates at the physical heat time on
all ten measurement axes and their negatives. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance modGreenFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modGreenTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → Op}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

variable {Q : KineticMatrix}
open TwoLoop.Return.Difference

theorem translated_short (h : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q h) :
    Translated (y.a.shortGreen y.s) 0 (greenAt Q y.S) := by
  intro u j
  rw [zero_add,hy,RealAxis.HeatSymbol.shortGreen,torusFourierMultiplier_repr]
  rfl

theorem short_bound (h : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q h)
    (hk : squareSum (periodicFrequency 1 k) ≤ 128) (hp : 1024 ≤ p) :
    SmoothAt (shift k) (y.a.shortGreen y.s) (Real.sqrt y.S) (p*y.S) := by
  have ht := y.positive
  have hp₀ : 0 < p := by linarith only [hp]
  have hv := translated_short y h hy
  constructor
  · apply hv.norm (by positivity)
    intro j
    have hj : 0 < matrixSymbol Q j := (matrixHeat Q h).pos j
    rw [greenAt,abs_of_pos (cutoffGreenSymbol_pos ht hj)]
    exact (cutoffGreenSymbol_le_time hj).trans (le_mul_of_one_le_left ht.le
      (by linarith only [hp]))
  · apply (hv.next k).norm (by positivity)
    intro j
    refine (green_step ht.le h j hk).trans ?_
    rw [mul_left_comm (Real.sqrt _),mul_assoc (128:ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hp]) (by positivity)
  · apply (hv.twice k).norm (by positivity)
    intro j
    have hz := green_bound ht.le h (k+j) hk
    rw [Difference.green,show k+j+k=k+(k+j) by abel,show k+j-k=j by abel] at hz
    rw [Real.sq_sqrt ht.le]
    refine le_trans ?_ (show 1024*y.S^2 ≤ y.S*(p*y.S) by
      rw [mul_left_comm,← sq]; exact mul_le_mul_of_nonneg_right hp (sq_nonneg _))
    unfold greenAt
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hz]

theorem negative_small (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    squareSum (periodicFrequency 1 (-k)) ≤ 128 := by
  simpa [squareSum,periodicFrequency,gridPoint] using hk

end Critical.Trajectory.FirstContact.Outer.Modulation
