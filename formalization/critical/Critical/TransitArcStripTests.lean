import Critical.TransitArcMeasurements

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance stripRunArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {j : ℕ} {A A' : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

open Trajectory (Slot StripField activeStrip NearLip Ray direction)
local notation "Input" => ℝ × State × State


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Modes4" => Grid 4 → (ℕ → Ω) → ℝ
variable {n : ℕ} {w : Input} {a b : ℝ} {C E : ℝ}

def StripEstimates (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (e : Method q.setup)
    (B J V R T : ℝ) (r : Rules) (κ K δ L ξ : ℝ) : Prop :=
  ∀ A A' : ℝ, 5*R ≤ A → 5*R ≤ A' → ∀ D > (0:ℝ), ∃ D' > (0:ℝ), ∀ᶠ j in atTop,
    ∀ (g : Gauge W φ e B (scale j)) (g' : Gauge W φ e.half B (scale (j+1))),
      (∀ w y, Ends (γ/2) D j w y → g.ModeCosts R T w y K (scale j) δ L ξ) ∧
      (∀ w y, Ends (γ/2) D (j+1) w y → g'.ModeCosts R T w y K (scale j) δ L ξ) ∧
      ∀ h : StripRange W φ m B J γ (scale j),
        StripMeasurements h V r g g' R T A A' D' (modePrice κ (scale j))


theorem StripEstimates.sensor (h : StripEstimates W φ m e B J V R T r κ K δ L ξ)
    (hg : ∀ᶠ A in atTop, Nonempty (Gauge W φ m.half B A))
    (hj : 0 < J) (hb : 2*d.s.β ≤ γ) (hu : γ ≤ 1/4) (hk : 0 < κ) :
    SensorEstimates W φ m e B J V R T r κ K δ L ξ := by
  intro A A' hA hA' D hD
  obtain ⟨D',hd,h₀⟩ := h A A' hA hA' D hD
  obtain ⟨C,hC⟩ := Meter.control_exists hd
  filter_upwards [h₀,scale_tendsto.eventually (strip_ranges m hg hj hb hu),
    scale_tendsto.eventually (mode_budget hk C)] with j h₁ hr he g g'
  obtain ⟨hl,hh,hp⟩ := h₁ g g'
  exact ⟨hl,hh,hr.picked V,(hp hr).span hC (Real.exp_pos _).le he⟩

def StripControl (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (e : Method q.setup)
    (B J V : ℝ) (r : Rules) (κ : ℝ) : Prop :=
  ∃ᶠ R in atTop, ∃ᶠ T in atTop, FullWindow W φ e B R T →
    ∃ δ > 0, δ < 1 ∧ ∃ L > 0, ∃ ξ, 2*ξ+δ < 1/2 ∧
      ∃ᶠ K in atTop, StripEstimates W φ m e B J V R T r κ K δ L ξ


theorem StripControl.sensor (h : StripControl W φ m e B J V r κ)
    (hg : ∀ᶠ A in atTop, Nonempty (Gauge W φ m.half B A))
    (hj : 0 < J) (hb : 2*d.s.β ≤ γ) (hu : γ ≤ 1/4) (hk : 0 < κ) :
    SensorControl W φ m e B J V r κ := by
  refine h.mono fun R hR => hR.mono fun T hT hw => ?_
  obtain ⟨δ,hd,hd',L,hL,ξ,hξ,h₀⟩ := hT hw
  exact ⟨δ,hd,hd',L,hL,ξ,hξ,h₀.mono fun _ h₁ => h₁.sensor hg hj hb hu hk⟩

end Batch
end Critical.Shield.Method.Vary
