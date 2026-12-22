import PaperAlignment.CommonSafeConstruction
import PaperAlignment.CommonSegmentPaper

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance commonSafeWindowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge

open Trajectory.Body.Link
variable {A R T D₀ l r L : ℝ} {p z : State} {v : Gauge W φ m B L}


open Secant.Mass OffBall


open LinearFlow LinearFlow.GridLine Coordinates
variable {m₀ : Coordinates.Kinetic} {C δ ξ ε H : ℝ} {Y₁ Y₂ : ℝ} {U₁ U₂ : Coordinates.Kinetic}
local notation "μ₀" => (supply P : Measure (Space Ω))


open TwoLoop.Physical TwoLoop.Return
open Trajectory.Chart (entries)
local notation "Input" => ℝ × State × State
variable {b x : State}



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


open Meter.Trace.Growth
local notation "I₀" => continuum

variable {S : Meter.Table (Space Ω)} {a U : Coordinates.Kinetic} {V d Z η : ℝ} {w₀ w₁ : Fast}
local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))



variable [StandardBorelSpace Ω] [Nonempty Ω]



def SafeOrbitWindows (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B δ ξ : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ Q ≥ (0:ℝ), ∃ H : ℝ, ∀ᶠ N in atTop,
    ∀ {L : ℝ}, N ≤ L → L ≤ 2*N →
      ∀ v : Gauge W φ m B L, ∃ o : SafeOrbitRange v (-N/100) N J R δ ξ Q, o.H = H

end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance commonSafePaperFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1150000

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

theorem paper_safe_orbit_models {ξ δ : ℝ} (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1/100000) (hδ : 0 < δ) (hδ' : δ < 1/200) :
    ∃ α > 0, ∃ᶠ β in 𝓝[>] (0:ℝ),
      ∃ᶠ B in atTop, ∃ (s : Seed.Plan β) (m : Method s.setup),
        β ≤ 10*s.δ ∧ s.δ ≤ β ∧ Nonempty (Alarm.Family m) ∧ 103 < m.H ∧
        m.ReadyBasis φ (2+1) B ∧ Gauge.InitialOnStrips W φ m B ∧ DetectorFields W φ m B α ∧
        SingleDetectorFields W φ m B α ∧ IntegerDetectorFields W φ m B α ∧
        ClosedPowerFields W φ m B α ∧
      β ≤ 1/100000000 ∧ 0 < B ∧ ClockFamily W φ m B ∧ Gauge.MeasuredSecants W φ m B ∧
        Gauge.TestedSecants W φ m B ∧ FreeFamily W φ m B ∧ Gauge.SafeOrbitWindows W φ m B δ ξ := by
  obtain ⟨a,b,hr⟩ := ((grid_bounds_complete φ W FixedMass.talenti_sharp_sobolev_four).family
    FixedMass.talenti_sharp_sobolev_four).reference FixedMass.talenti_sharp_sobolev_four
  obtain ⟨_,p,_⟩ := hr.exists
  refine ⟨a,p.rate,hr.mono ?_⟩
  rintro β ⟨p₀,he⟩
  have hj := he.clipped_property (fun _ m B => Gauge.SafeOrbitWindows W φ m B δ ξ)
    (paper_safe_orbit_ranges φ W p₀ hξ hξ' hδ' hδ.le)
  refine (hj.and_eventually (Gauge.prepared_secants W φ p₀.tiny)).mono ?_
  rintro B ⟨⟨s,m,h₁,h₂,hd,h₃,h₄,h₅,hf,hu,hb,hc,hl,hr,hfree,horbit⟩,hs⟩
  have hp := (dampedFields hf (by linarith only [hu])).power hu hb hd.some hc
  have hv := detector_fields hf hu hb hd.some hc
  have h₀ := Gauge.measured_secants hd.some h₄.normalized h₃ hb h₂ hu hl hr hc
      (hs s m hd.some h₃ h₁ h₂ h₄.normalized hb hl hr hc)
  exact ⟨s,m,h₁,h₂,hd,h₃,h₄,h₅,hv,hv.single,hv.single.integers,hp.closed hu hb,hu,hb,hc,
    h₀,Gauge.tested_secants hd.some h₄.normalized h₃ hb h₂ hu hl hr hc h₀,hfree,horbit⟩

#print axioms paper_safe_orbit_models
end Critical.Trajectory.Chart
