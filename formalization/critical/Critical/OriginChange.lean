import Critical.OriginMovable

/-! Finite-mode representations near the original parameters.
The variance and the scaled mass vary affinely. The square root is
applied only after varying the variance. -/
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

def changedMean (φ : UnitTorusMollifier) (Q : KineticMatrix) (ε ℓ c g a w h : ℝ)
    (i : Cutoff) :=
  let τ := (ε*ℓ)^2
  let q := g^2+h*w
  scaledMean φ W i Q τ (Real.sqrt q) q (c+h*a/τ)

def changedVariance (φ : UnitTorusMollifier) (Q : KineticMatrix) (ε ℓ c g a w h : ℝ)
    (i : Cutoff) :=
  let τ := (ε*ℓ)^2
  let q := g^2+h*w
  corrected φ W i Q τ (Real.sqrt q) q (c+h*a/τ)

theorem changes (h₁ : 2 < ε⁻¹) (h₂ : 4*φ.radius < ε⁻¹)
    (ht : 0 < (ε*ℓ)^2) (hu : (ε*ℓ)^2 ≤ 1) (hQ : matrixCube Q (1/8))
    (hg : 0 < g) (c a w : ℝ) :
    ∀ᶠ h : ℝ in 𝓝 0, ∃ i : Cutoff, i.ε = ε * Real.exp (-h) ∧
      Tendsto (changedMean W φ Q ε ℓ c g a w h i) atTop (𝓝 (meanCurve φ Q ε ℓ c g a w h)) ∧
      Tendsto (changedVariance W φ Q ε ℓ c g a w h i) atTop
        (𝓝 (varianceCurve φ Q ε ℓ c g a w h)) := by
  let τ := (ε*ℓ)^2
  have hp : ∀ᶠ h : ℝ in 𝓝 0, 0 < g^2+h*w :=
    (show Continuous (fun h => g^2+h*w) by fun_prop).continuousAt.eventually
      (eventually_gt_nhds (by dsimp; rw [zero_mul,add_zero]; positivity))
  filter_upwards [movable h₁ h₂ ht hu hQ,hp] with h hh hq
  obtain ⟨i,hi,hs,hz⟩ := hh
  have hm := scaled_limit φ W i hs (Real.sqrt (g^2+h*w)) (g^2+h*w) (c+h*a/τ)
  have hv := corrected_limit φ W i (Real.sq_sqrt hq.le) (c+h*a/τ) hs hz
  have he : τ * ((g^2+h*w) * sumI φ i.ε τ Q - (c+h*a/τ-1)) =
      meanCurve φ Q ε ℓ c g a w h := by
    rw [hi,meanCurve]
    unfold τ
    field_simp
    ring
  rw [he] at hm
  refine ⟨i,hi,hm,?_⟩
  unfold changedVariance
  convert hv using 2
  rw [varianceCurve,← he,← hi,zeroWeight]
  unfold τ
  field_simp
  ring

end Critical.Tangent.Origin
