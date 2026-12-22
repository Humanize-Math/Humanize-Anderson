import Critical.WardCentered

/-! The finite cubic return before centering. The deterministic
terms are written in the physical scalar c − 1. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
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

def cubicRaw (Q : KineticMatrix) (τ g q c : ℝ) (s : Finset I) (x : Ω) : ℂ :=
  (g:ℂ)*ξ φ W i 0 x - ((c-1:ℝ):ℂ) +
    (q:ℂ)*Wick.series s (greenAt Q τ) (monomial φ W i 0) x -
    (2*g*(c-1)*greenAt Q τ 0 : ℝ)*ξ φ W i 0 x + (g*q:ℝ)*cubicSum φ W i Q τ s x

def constant (Q : KineticMatrix) (τ q c : ℝ) (s : Finset I) :=
  q * (∑ k ∈ s, secondTerm φ W i Q τ k) - (c-1)

theorem second_mean (k : I) :
    (∫ x, monomial φ W i 0 k x ∂μ) = rawCov φ W i (-k) k := by
  unfold monomial rawCov
  simp_rw [zero_sub,mul_comm (ξ φ W i k _)]

theorem remove_second (s : Finset I) (x : Ω) :
    quadraticSum φ W i Q τ s x =
      Wick.series s (greenAt Q τ) (monomial φ W i 0) x -
      ↑(∑ k ∈ s, secondTerm φ W i Q τ k) := by
  unfold quadraticSum series second centeredPair
  rw [Complex.ofReal_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [second_mean,secondTerm,diagonal_noise,Complex.ofReal_re,Complex.ofReal_mul]
  ring

theorem raw_expansion (g q c : ℝ) (s : Finset I) (x : Ω) :
    cubicRaw φ W i Q τ g q c s x = cubicApprox φ W i Q τ g q c s x +
      (constant φ W i Q τ q c s : ℂ) := by
  unfold cubicRaw cubicApprox centeredCubic linearPair constant
  rw [remove_second]
  push_cast
  ring

theorem raw_mean (g q c : ℝ) (s : Finset I) :
    Integrable (cubicRaw φ W i Q τ g q c s) μ ∧
    (∫ x, cubicRaw φ W i Q τ g q c s x ∂μ) = (constant φ W i Q τ q c s : ℂ) := by
  have hh := centered_approx (Q := Q) (τ := τ) φ W i g q c s
  have he := funext (raw_expansion (Q := Q) (τ := τ) φ W i g q c s)
  rw [he]
  refine ⟨hh.int.add (integrable_const _),?_⟩
  rw [integral_add hh.int (integrable_const _),hh.mean,integral_const]
  simp

end Critical.Trajectory.FirstContact.Outer
