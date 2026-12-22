import Critical.StripAssigned

/-! Selection of the chart's shooting plan. Both the detector
readings and the mass used at each stage come from this same batch. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)
namespace Batch
variable {r : Rules} {k : ℕ} {b : MassBox φ}

def install (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b))
    (A : ℝ) (v : Chart) : Chart :=
  {v with plan := p.plan f A}

theorem construct (r : Rules) (hr : ∀ᶠ N in atTop, r.Local N)
    (hg : ∀ᶠ N in atTop, Nonempty (Gauge W φ m B N))
    (hp : m.Profiles) (hb : 2*β ≤ 1) (b : MassBox φ) (J : ℝ) :
    ∀ᶠ k in atTop, ∃ p : Batch W φ m B r k,
      ∀ (u A : ℝ) (f : ∀ i, Option (Launch W i b)),
      p.Estimates u J A f → ∀ v : Chart, (p.install f A v).Continues φ W u q m B J A k f := by
  filter_upwards [generate r hr hg,assigned (W := W) r hp hb b B J] with k ⟨p⟩ h
  exact ⟨p,fun u A f he v => h p u A f he (p.install f A v) rfl⟩

end Batch
end Critical.Shield.Method.Vary
