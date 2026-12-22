import Critical.JointHighDelayed

/-! The high-threshold projection input consists solely of
exponentially rare deviations for fixed physical test pairs. -/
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
  {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source


namespace PointCut
open Point.High Set

def DelayedStep (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ)
    (rates : Contact.Rates) (e : TailRange) : Prop :=
  ∀ (K t : ℝ) (v : ℕ → Look Ω m), 0 < K → t ∈ Ioc 0 e.z →
    Tendsto (fun n => (v n).z) atTop (𝓝 t) →
    ∀ a : Look.Journey v W φ L B J rates e K,
    ∃ d : RareWeightedProbeFamily, a.Changes d (e.c*t^2)

theorem DelayedStep.long (hs : DelayedStep W φ m L B J rates e) :
    LongStep W φ m L B J rates e := by
  intro K t v hK ht hN hz hv hj
  obtain ⟨ρ,hρ,⟨a⟩⟩ := Look.journey hv hN hj
  obtain ⟨d,hd⟩ := hs K t (v ∘ ρ) hK ht (hz.comp hρ.tendsto_atTop) a
  exact ⟨ρ,hρ,a.identifies d hd⟩

theorem DelayedStep.profiles (hs : DelayedStep W φ m L B J rates e) (hm : MovingProbes m)
    (hu : e.z ≤ 1) (hc : e.c < min (β/4) 3) :
    PointCut.Profiles W φ m L B J rates e (Look.budget rates) β⁻¹ :=
  hs.long.profiles hm hu hc

end PointCut
end Critical.Shield.Method
