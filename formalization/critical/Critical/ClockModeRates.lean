import Critical.ClockModeVelocity
import Critical.ClockShiftRemainder

/-! Normalized spectral velocities on a smooth arc. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}




open Return.Difference


variable {t : ℝ}





def flux (r : v.Retained) (j : ℕ) (t : ℝ) :=
  Moment.drift μ (r.X j t) (r.Y j t)

def slopePair (r : v.Retained) (j : ℕ) (t : ℝ) (m k : Grid 4) :=
  pairSpeed r j m k t / r.profile j t -
    flux r j t / r.profile j t * axisRatio r j t m k

def slopeThird (r : v.Retained) (j : ℕ) (t : ℝ) (k : Grid 4) :=
  thirdSpeed r j k t / (radiusTime t * (r.profile j t)^2) -
    2 * (flux r j t / r.profile j t) * thirdRatio r j t k

namespace Valid
variable [IsProbabilityMeasure μ] (h : Valid r j)
include h
local notation "I" => Icc (r.logRadius j) (r.logRadius (j+1))
local notation "I'" => Ioo (r.logRadius j) (r.logRadius (j+1))

theorem flux_deriv (ht : t ∈ I') :
    HasDerivAt (r.profile j) (flux r j t) t := by
  obtain ⟨⟨x⟩,⟨y⟩⟩ := h.moments 0
  exact x.variance_deriv y (fun _ hs z => h.deriv 0 hs z) ht

theorem axis_deriv (m k : Grid 4) (ht : t ∈ I') (hp : 0 < r.profile j t) :
    HasDerivAt (fun s => axisRatio r j s m k) (slopePair r j t m k) t := by
  convert (h.pair_deriv m k ht).div (h.flux_deriv ht) hp.ne' using 1
  unfold slopePair axisRatio
  field_simp
  ring

theorem ratio_deriv (k : Grid 4) (ht : t ∈ I') (hp : 0 < r.profile j t) :
    HasDerivAt (fun s => thirdRatio r j s k) (slopeThird r j t k-2*thirdRatio r j t k) t := by
  have hh := Mass.pos t
  convert (h.third_deriv k ht).div
    ((radius_deriv t).mul ((h.flux_deriv ht).pow 2)) (by positivity) using 1
  unfold slopeThird thirdRatio
  field_simp
  ring

theorem axis_cont (m k : Grid 4)
    (hp : ∀ t ∈ I, 0 < r.profile j t) :
    ContinuousOn (fun s => axisRatio r j s m k) I :=
  ((h.powerCurve m k).value.some.mean_cont (μ := μ)).div
    ((h.diagonalCurve 0).value.some.variance_cont (μ := μ)) (fun s hs => (hp s hs).ne')

theorem ratio_cont (k : Grid 4)
    (hp : ∀ t ∈ I, 0 < r.profile j t) :
    ContinuousOn (fun s => thirdRatio r j s k) I := by
  have he := h.diagonalCurve 0
  have hh : ContinuousOn (fun s => Mass.component μ (r.field j s) k) I :=
    ((he.sub (he.average μ)).mul (h.powerCurve 0 k)).value.some.mean_cont (μ := μ)
  refine hh.div ((by unfold radiusTime; fun_prop : ContinuousOn radiusTime I).mul
    ((he.value.some.variance_cont (μ := μ)).pow 2)) ?_
  intro s hs
  change radiusTime s * (r.profile j s)^2 ≠ 0
  exact (mul_pos (Mass.pos s) (sq_pos_of_pos (hp s hs))).ne'

end Valid
end Critical.TwoLoop.Physical

