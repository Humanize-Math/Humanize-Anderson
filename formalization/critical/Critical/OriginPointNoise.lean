import Critical.OriginPointParts
import Critical.OriginGaussianMean
import Critical.LoopWick

/-! The leading constant mode of the clipped perturbation uses the
exact unit Gaussian variance, independently of microscopic scale. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originPointNoiseInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 160000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P

theorem clipped_value (z : ℕ → Ω) : ‖Shot.quadratic (h.clippedJet z) (e 0)‖ ≤ |w.2.1.2.1| * ‖Outer.ξ φ (Seed.copy W 0) h.data.i 0 z‖ := by
      rw [clippedJet]
      split
      · rw [Shot.quadratic,roughAt,ContinuousLinearMap.neg_apply,inner_neg_left,norm_neg,
          raw,map_smul,ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,norm_mul,
          Complex.norm_real,Real.norm_eq_abs]
        rw [norm_inner_symm]
        have hh : retain (h.noise z) = h.noise z :=
          Gaussian.retain_sample φ (Seed.copy W 0) h.data.i z
        rw [hh]
        exact le_rfl
      · simp only [Shot.quadratic,ContinuousLinearMap.zero_apply,inner_zero_left,norm_zero]
        positivity

private theorem elementary {Z : Type} [MeasurableSpace Z] {Q : ProbabilityMeasure Z}
    (X Y : Z → ℂ) (u : ℝ)
    (hp : (∫ z, ‖X z‖^2 ∂(Q : Measure Z)) = 1)
    (hb : ∀ z, ‖Y z‖ ≤ |u| * ‖X z‖) : Majorized Q Y |u| := by
  have hi : Integrable (fun z => ‖X z‖^2) (Q : Measure Z) := by
    by_contra hn
    rw [integral_undef hn] at hp
    norm_num at hp
  have hi' : Integrable (fun z => ‖X z‖^2+1) (Q : Measure Z) :=
    hi.add (integrable_const (1:ℝ))
  refine ⟨fun z => |u|/2 * (‖X z‖^2+1),hi'.const_mul _,?_,fun z => ?_⟩
  · rw [integral_const_mul,integral_add hi (integrable_const (1:ℝ)),hp]
    simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    exact le_of_eq (by ring)
  · refine (hb z).trans ?_
    nlinarith only [mul_nonneg (abs_nonneg u) (sq_nonneg (‖X z‖-1))]

private theorem zero_mode {Z : Type} [MeasurableSpace Z] {Q : ProbabilityMeasure Z}
    (W' : WhiteNoiseLaw (volume : Measure UnitTorus) (Q : Measure Z))
    (φ : UnitTorusMollifier) (i : Cutoff) :
    (∫ z, ‖Outer.ξ φ W' i 0 z‖^2 ∂(Q : Measure Z)) = 1 := by
  have hp := Outer.noise_power φ W' i 0
  unfold Outer.power at hp
  simp_rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply] at hp
  exact hp.trans (Outer.covariance_zero _ _)

theorem clipped_average :
    Majorized ν₁ (fun z => Shot.quadratic (h.clippedJet z) (e 0)) |w.2.1.2.1| :=
  elementary _ _ _ (zero_mode (Seed.copy W 0) φ h.data.i) h.clipped_value

end Room
end Gauge
end Critical.Shield.Method.Vary
