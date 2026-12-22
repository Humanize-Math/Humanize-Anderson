import Critical.WardOrthogonal

/-! Quadratic and mixed contributions for one finite set.
The same weights occur in the two contractions. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance WardQuadraticFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance WardQuadraticProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 146000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Ward
open Wick

def quadraticSum (Q : KineticMatrix) (τ : ℝ) (s : Finset I) :=
  Wick.series s (greenAt Q τ) (second φ W i)

def crossSum (Q : KineticMatrix) (τ : ℝ) (s : Finset I) :=
  ∑ v ∈ s ×ˢ s, cubicWeight Q τ v * triple_pair φ W i v.1 v.2

def squareSumAt (Q : KineticMatrix) (τ : ℝ) (s : Finset I) :=
  ∑ v ∈ s ×ˢ s, cubicWeight Q τ v * double_pair φ W i v.1 v.2

variable (s : Finset I)

theorem second_moment : Corr μ (quadraticSum φ W i Q τ s) (quadraticSum φ W i Q τ s)
    (squareSumAt φ W i Q τ s) := by
  have hh (v : I × I) : Integrable (gram (second φ W i) v) μ :=
    (wick_cross φ W i 0 v.1 v.2).1
  obtain ⟨hi,he⟩ := Wick.gram_int s (greenAt Q τ) _ hh
  exact Corr.of_diag hi he

theorem unit_cubic : Corr μ (ξ φ W i 0) (cubicSum φ W i Q τ s) (crossSum φ W i Q τ s) :=
  Corr.sum (f := fun v : I × I => triple_pair φ W i v.1 v.2) (cubic_corr φ W i) _ _

theorem unit_quadratic : Corr μ (ξ φ W i 0) (quadraticSum φ W i Q τ s) 0 :=
  Corr.zero_sum (unit_second φ W i) _ _

theorem cubic_quadratic : Corr μ (cubicSum φ W i Q τ s) (quadraticSum φ W i Q τ s) 0 := by
  apply Corr.zero_sum
  intro j
  apply Corr.flip
  exact Corr.zero_sum (fun v => (cubic_second φ W i v j).flip) _ _

theorem combined_moment :
    squareSumAt φ W i Q τ s + 2*crossSum φ W i Q τ s =
      ∑ v ∈ s ×ˢ s, fourthTerm φ W i Q τ v := by
  rw [squareSumAt,crossSum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold fourthTerm cubicWeight
  ring

end Critical.Trajectory.FirstContact.Outer
