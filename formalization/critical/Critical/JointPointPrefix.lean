import Critical.JointHighSequence
import Critical.JointResidualCells

/-! Uniform point estimate before computing the current covariance.
Its exponent is fixed before the provisional moment bounds. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut

theorem estimates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates)
    (hm : MovingProbes m) (hT : TalentiSharpSobolev4)
    {V D d : ℝ} (hv : 0 ≤ V) (hD : 0 ≤ D) (hd : 0 < d) :
    ∃ c > 0, ∀ e : TailRange, e.z ≤ 1 → e.c ≤ c →
      PointCut.Profiles W φ m L B J rates e V D →
      LocalStep W φ m L B J rates e d → PointStep W φ m L B J rates e := by
  obtain ⟨c,hc,h⟩ := split_step W φ m L B J rates hm hd
  obtain ⟨c',hc',h'⟩ := positive W φ m L B J hT hv hD
  refine ⟨min c c',lt_min hc hc',?_⟩
  intro e hu he ha hi
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp he
  exact h e hu h₁ (h' rates e hu h₂ ha) (hi.small hd hu)

end PointCut
end Critical.Shield.Method

