import Critical.OriginTail
import Critical.WardDominated

/-! Removing the common finite frequency truncation in the cubic
observation, including its nonnegative degree-six term. -/
noncomputable section
namespace Critical.Tangent.Origin
open Filter Topology
set_option maxHeartbeats 370000

variable {N A L θ g t C H J ℓ M d w a : ℝ}

open PAM4D FixedMass Modes TwoLoop TwoLoop.Return
variable {φ : UnitTorusMollifier} {Q G : KineticMatrix} {ε c : ℝ}


open Trajectory.FirstContact.Outer MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  {i j : Cutoff} {h : ℝ}
local notation "μ" => (P : Measure Ω)

theorem full_limit {τ : ℝ} (hQ : matrixCube Q (1/8)) (ht : 0 < τ) (g q c : ℝ) :
    Tendsto (varianceActual φ W i Q τ g q c) atTop
      (𝓝 (∫ x, ‖Trajectory.centeredRead P (diagValue φ W i hQ τ g q c 0) x‖^2 ∂μ)) := by
  have hh := raw_dominated φ W i hQ ht g q c
  have hi : Integrable (fun _ : Ω => ‖(0:ℂ)‖^2) μ := integrable_const _
  have hv := (hh.distance (integrable_const (0:ℂ)) hi).2
  simp only [zero_sub,norm_neg,Trajectory.centeredRead,raw_center] at hv
  exact hv

def wave (φ : UnitTorusMollifier) (hQ : matrixCube Q (1/8)) (ε ℓ c g a w h : ℝ)
    (i : Cutoff) :=
  let τ := (ε*ℓ)^2
  let q := g^2+h*w
  diagValue φ W i hQ τ (Real.sqrt q) q (c+h*a/τ) 0

def firstMoment (φ : UnitTorusMollifier) (hQ : matrixCube Q (1/8)) (ε ℓ c g a w h : ℝ)
    (i : Cutoff) :=
  (ε*ℓ)^2 * (∫ x, wave W φ hQ ε ℓ c g a w h i x ∂μ).re

def secondMoment (φ : UnitTorusMollifier) (hQ : matrixCube Q (1/8)) (ε ℓ c g a w h : ℝ)
    (i : Cutoff) :=
  ∫ x, ‖Trajectory.centeredRead P (wave W φ hQ ε ℓ c g a w h i) x‖^2 ∂μ

theorem limit_first (hQ : matrixCube Q (1/8)) (ht : 0 < (ε*ℓ)^2) :
    Tendsto (changedMean W φ Q ε ℓ c g a w h i) atTop
      (𝓝 (firstMoment W φ hQ ε ℓ c g a w h i)) := by
  let q := g^2+h*w
  let τ := (ε*ℓ)^2
  have hh := raw_dominated φ W i hQ ht (Real.sqrt q) q (c+h*a/τ)
  exact (Complex.continuous_re.continuousAt.tendsto.comp hh.mean).const_mul _

theorem limit_second (hQ : matrixCube Q (1/8)) (ht : 0 < (ε*ℓ)^2) :
    Tendsto (fullVariance W φ Q ε ℓ c g a w h i) atTop
      (𝓝 (secondMoment W φ hQ ε ℓ c g a w h i)) :=
  full_limit W hQ ht _ _ _

end Critical.Tangent.Origin
