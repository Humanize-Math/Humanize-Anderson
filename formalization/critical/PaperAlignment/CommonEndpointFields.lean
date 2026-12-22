import PaperAlignment.ReferenceComplete
import PaperAlignment.CommonEndpointClock

/-! The same field and the same fixed reference control the entire closed
trajectory; the reference tolerance can have any positive power. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance endpointFieldsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 730000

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
variable {n : ℕ} {C α Z η : ℝ} {r : Rules}


open Trajectory (StripPoint fromPaper)
open Trajectory.Rules (PaperField)
open RealAxis (Controlled)

open Trajectory.Chart (fieldCost)
open scoped ENNReal

variable [StandardBorelSpace Ω] [Nonempty Ω]

def ClosedPowerFields (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B α : ℝ) : Prop :=
  ∃ᶠ R in atTop, ∃ᶠ J in atTop, ∃ (r : Rules) (C θ K M : ℝ), 0 < M ∧
    0 < θ ∧ θ ≤ 1/5000 ∧ r.δ ≤ 1/400 ∧ 0 ≤ K ∧ CappedClocks W φ m B J R ∧
    ∀ ε > (0:ℝ),
    ∀ E : ℝ, ∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (2*Z),
      ClosedPowerRegular W φ m B J R N ε ∧
      PowerWindow W φ m B J R N ε ∧
      DecayOnStrip W φ m B J R N C θ M r ∧
      PowerPointTests W φ m B J R N C θ M Z K α E ε r ∧
      Gauge.PatchTests W φ m B J R N r ∧
      Gauge.FixedTests W φ m B J R N r ∧
      ∀ n : ℕ, activeStrip N n → N < (n:ℝ)+1 →
      ∃ v : PaperField r N n (1/Real.sqrt (2*N)), StripEstimates W φ m B J R α C θ K Z N n r v ∧
        PowerTrack W φ m B J R N (1/Real.sqrt (2*N)) ε n r v
        ∧ ClosedPowerTrack W φ m B J R N (1/Real.sqrt (2*N)) ε n r v

theorem PowerFields.closed (hd : PowerFields W φ m B α)
    (hu : β ≤ 1/100000000) (hb : 0 < B) :
    ClosedPowerFields W φ m B α := by
  refine hd.mono fun R hR => hR.mono ?_
  rintro J ⟨r,C,θ,K,M,hm,ht,ht',hδ,hk,hp,hz⟩
  refine ⟨r,C,θ,K,M,hm,ht,ht',hδ,hk,hp,?_⟩
  intro ε he E
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (closed_power_regular W φ m J R hb hu he)
  filter_upwards [hz ε he E,eventually_ge_atTop N₀,eventually_gt_atTop (0:ℝ)] with Z hZ hn hz
  intro N hN
  have hc : ClosedPowerRegular W φ m B J R N ε := hN₀ N (hn.trans hN.1)
  obtain ⟨hw,h₁,h₂,h₃,h₄,h₅⟩ := hZ N hN
  refine ⟨hc,hw,h₁,h₂,h₃,h₄,?_⟩
  intro n ha hl
  obtain ⟨v,hv,href⟩ := h₅ n ha hl
  exact ⟨v,hv,href,href.closed hc hw (hz.trans_le hN.1)⟩

end Critical.Shield.Method.Vary

namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance endpointCompleteFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open Alarm.Selection

variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {φ W u d s}


variable {β : ℝ} {a : Seed.Plan β} {m : Method a.setup}

theorem paper_closed_power_fields (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) :
    ∃ α > 0, ∃ᶠ β in 𝓝[>] (0:ℝ),
      ∃ᶠ B in atTop, ∃ (s : Seed.Plan β) (m : Method s.setup),
        β ≤ 10*s.δ ∧ s.δ ≤ β ∧ Nonempty (Alarm.Family m) ∧ 103 < m.H ∧
        m.ReadyBasis φ (2+1) B ∧ Gauge.InitialOnStrips W φ m B ∧ ClosedPowerFields W φ m B α ∧
      β ≤ 1/100000000 ∧ 0 < B ∧ ClockFamily W φ m B := by
  obtain ⟨α,ha,hh⟩ := paper_power_fields φ W
  refine ⟨α,ha,hh.mono fun β hβ => hβ.mono ?_⟩
  rintro B ⟨s,m,h₁,h₂,hd,h₃,h₄,h₅,hf,hu,hb,hc⟩
  exact ⟨s,m,h₁,h₂,hd,h₃,h₄,h₅,hf.closed hu hb,hu,hb,hc⟩

#print axioms paper_closed_power_fields

end Critical.Trajectory.Chart
