import PaperAlignment.FiniteComplete
import PaperAlignment.ReferenceRange
import PaperAlignment.CommonPowerUniform

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance referenceFieldPowerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def PowerFields (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B α : ℝ) : Prop :=
  ∃ᶠ R in atTop, ∃ᶠ J in atTop, ∃ (r : Rules) (C θ K M : ℝ), 0 < M ∧
    0 < θ ∧ θ ≤ 1/5000 ∧ r.δ ≤ 1/400 ∧ 0 ≤ K ∧ CappedClocks W φ m B J R ∧
    ∀ ε > (0:ℝ),
    ∀ E : ℝ, ∀ᶠ Z : ℝ in atTop, ∀ N ∈ Icc Z (2*Z),
      PowerWindow W φ m B J R N ε ∧
      DecayOnStrip W φ m B J R N C θ M r ∧
      PowerPointTests W φ m B J R N C θ M Z K α E ε r ∧
      Gauge.PatchTests W φ m B J R N r ∧
      Gauge.FixedTests W φ m B J R N r ∧
      ∀ n : ℕ, activeStrip N n → N < (n:ℝ)+1 →
      ∃ v : PaperField r N n (1/Real.sqrt (2*N)), StripEstimates W φ m B J R α C θ K Z N n r v ∧
        PowerTrack W φ m B J R N (1/Real.sqrt (2*N)) ε n r v

theorem DampedFields.power (hd : DampedFields W φ m B α)
    (hu : β ≤ 1/100000000) (hb : 0 < B) (d : Family m)
    (hc : Trajectory.Chart.ClockFamily W φ m B) : PowerFields W φ m B α := by
  refine (hd.and_eventually hc).mono ?_
  rintro R ⟨hR,hc⟩
  refine (hR.and_eventually hc).mono ?_
  rintro J ⟨⟨r,C,θ,K,M,hm,ht,ht',hd,hk,hz⟩,hp,rates,e,h,hg⟩
  refine ⟨r,C,θ,K,M,hm,ht,ht',hd,hk,hp,?_⟩
  intro ε he E
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp
    (power_window hu he (Gauge.site_power_uniform h hb hu d he) hg)
  filter_upwards [hz E,eventually_ge_atTop N₀] with Z hZ hn
  intro N hN
  have hw : PowerWindow W φ m B J R N ε := hN₀ N (hn.trans hN.1)
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hZ N hN
  refine ⟨hw,h₁,h₂.power hw,h₃,h₄,?_⟩
  intro n ha hl
  obtain ⟨v,hv,href⟩ := h₅ n ha hl
  exact ⟨v,hv,href.power hw⟩

end Critical.Shield.Method.Vary
