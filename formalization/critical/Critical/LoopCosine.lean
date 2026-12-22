import Critical.LoopTensor
import Critical.LoopFiniteLow

/-! The ten measurements can be taken on the same finite
set of modes as the mean and variance. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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
open TwoLoop.Return.Difference

def cosTable (Q : KineticMatrix) (τ : ℝ) (s : Finset I) (l j : Fin 4) :=
  let d := Difference.direction l j
  (∑ k ∈ s, (rawCov φ W i (-k) k).re *
    (greenAt Q τ k - (greenAt Q τ (k+d)+greenAt Q τ (k-d))/2)) / Difference.unit

def cosMatrix (Q : KineticMatrix) (τ : ℝ) (s : Finset I) : KineticMatrix :=
  Matrix.of (Critical.Coordinates.extract (cosTable φ W i Q τ s))

theorem cosTable_limit (ht : 0 ≤ τ) (hQ : matrixCube Q (1/8))
    (hf : Summable (covariance φ i.ε)) (l j : Fin 4) :
    Tendsto (fun s => cosTable φ W i Q τ s l j) atTop
      (𝓝 (Difference.value φ i.ε τ Q l j)) := by
  let d := Difference.direction l j
  have hh : HasSum (fun k => Difference.green Q τ k d * covariance φ i.ε k)
      (Difference.read φ i.ε τ Q d) :=
    (read_bound φ ht hQ hf le_rfl (direction_bound l j)).1.hasSum
  have hs : HasSum (fun k => (rawCov φ W i (-k) k).re *
      (greenAt Q τ k - (greenAt Q τ (k+d)+greenAt Q τ (k-d))/2))
      (Difference.read φ i.ε τ Q d/2) := by
    refine (hh.div_const 2).congr_fun fun k => ?_
    rw [diagonal_noise,Complex.ofReal_re]
    unfold greenAt Difference.green
    ring
  unfold Difference.value
  rw [← div_div]
  exact Filter.Tendsto.div_const hs Difference.unit

theorem cosMatrix_limit (ht : 0 ≤ τ) (hQ : matrixCube Q (1/8))
    (hf : Summable (covariance φ i.ε)) (l j : Fin 4) :
    Tendsto (fun s => cosMatrix φ W i Q τ s l j) atTop
      (𝓝 (Difference.tensor φ i.ε τ Q l j)) := by
  have hh := cosTable_limit φ W i ht hQ hf
  simp only [cosMatrix,Matrix.of_apply,Difference.tensor,Critical.Coordinates.extract]
  by_cases h : l=j
  · simp only [if_pos h]
    exact hh l l
  simp only [if_neg h]
  exact (((hh l j).sub (hh l l)).sub (hh j j)).div_const _

end Critical.Trajectory.FirstContact.Outer
