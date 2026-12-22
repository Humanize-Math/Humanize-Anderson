import Critical.TransitArcEstimates

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance sensorSelectionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

def SensorControl (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (e : Method q.setup)
    (B J V : ℝ) (r : Rules) (κ : ℝ) : Prop :=
  ∃ᶠ R in atTop, ∃ᶠ T in atTop, FullWindow W φ e B R T →
    ∃ δ > 0, δ < 1 ∧ ∃ L > 0, ∃ ξ, 2*ξ+δ < 1/2 ∧
      ∃ᶠ K in atTop, SensorEstimates W φ m e B J V R T r κ K δ L ξ

theorem SensorControl.bounds (h : SensorControl W φ m e B J V r κ)
    (he : FastSource φ W e B) (hγ : d.s.β ≤ γ) (hn : OffNodes γ q.setup.g B) :
    SensorBounds W φ m B J V r κ := by
  obtain ⟨R,hR,hh⟩ := (h.and_eventually he.2.2).exists
  obtain ⟨T,ht,hw⟩ := (hR.and_eventually hh).exists
  obtain ⟨δ,hd,hu,L,hl,ξ,hξ,hk⟩ := ht hw
  obtain ⟨K,hK,ha,h₁,h₂⟩ :=
    (hk.and_eventually (ample_large.and ((eventually_ge_atTop (1:ℝ)).and
      (eventually_ge_atTop (8*L))))).exists
  exact ⟨γ,q,e,R,T,K,δ,L,ξ,hγ,h₁,hd,hu,hl,hξ,ha,by linarith only [h₂],hw.fast,
    hK.costs he hw hγ hn⟩

end Batch
end Critical.Shield.Method.Vary
