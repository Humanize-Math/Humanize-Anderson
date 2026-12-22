import PaperAlignment.FiniteEndpoint
import PaperAlignment.FiniteClock
import Critical.ClockCutBox

/-! The finite part evaluated on the original retained profile, for every
aligned choice of the intermediate partition and observation time. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance clockPathFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
variable {s : Gauge W φ m B L} {x : State} {e : TwoLoop.Endpoint}
open TwoLoop.Return

open Trajectory (Rules)
open Trajectory.Body (AtPoint)
open TwoLoop (Endpoint)
open TwoLoop.Physical
variable {rates : Contact.Rates} {tail : TailRange}

namespace Gauge.TreeData
variable {δ : ℝ}

def clockDifference (p : s.TreeData x K N δ) : ℝ :=
  couplingClock p.finalValue - Real.log (1 / Real.exp p.finish) -
    (couplingClock (Trajectory.Body.clock x) - L +
      Trajectory.paperCoefficient φ (Trajectory.Chart.entries (Trajectory.Body.G x)))

theorem uniform_clock (h : PeelControl W φ q m 2 B J rates tail) (hb : 0 < B)
    (d : Family m) (hj : 0 ≤ J) (hβ : β ≤ 1) :
    ∃ K₀ : ℝ, ∀ r : Rules, K₀ ≤ r.K → r.δ ≤ 1/100 → ∃ D : ℝ,
      ∀ᶠ N in atTop, ∀ {L R y : ℝ} {s : Gauge W φ m B L} {x : State},
        N ≤ L → L ≤ 2*N → Trajectory.Body.Safe β J L x →
        Inward (s.sample x) P R (rates.height φ β J) → Through (s.sample x) P y R → y < 0 →
        ∀ p : s.TreeData x r.K N r.δ, p.Aligned y rates J →
          |p.clockDifference| ≤ D * N^(-r.δ) := by
  obtain ⟨K₁,h₁⟩ := Trajectory.original_estimate φ (Seed.copy W 0)
  obtain ⟨K₂,h₂⟩ := Trajectory.clock_explicit φ
  refine ⟨max K₁ K₂,fun r hk hd => ?_⟩
  obtain ⟨hk₁,hk₂⟩ := max_le_iff.mp hk
  obtain ⟨D,hD⟩ := h₂ r.K hk₂ r.δ ⟨r.power,hd⟩
  have ht := (tendsto_rpow_neg_atTop r.power).const_mul r.K
  rw [mul_zero] at ht
  refine ⟨D,?_⟩
  filter_upwards [hD,operator_value h hb d hj r hd,h₁,ht.eventually (ge_mem_nhds zero_lt_one),
    Trajectory.operator_readings φ (Seed.copy W 0) J,eventually_gt_atTop (0:ℝ)]
    with N hc ho hu htime hv hn
  intro L R y s x hl hl' hx hi ht hy p hp
  obtain ⟨e,he,hf,te,ve⟩ := ho hl hl' hx hi ht hy p hp
  have hw := hu r.K hk₁ r.δ ⟨r.power,hd⟩ htime hl hβ hx he
    (hv hl hβ hx he r.basic.1 ⟨r.power,hd⟩ hf)
  have he' := hc hl (by linarith only [hn,hl']) hβ hx he hw
  rw [Trajectory.clockError,te,ve] at he'
  exact he'

end Gauge.TreeData
end Critical.Shield.Method.Vary
