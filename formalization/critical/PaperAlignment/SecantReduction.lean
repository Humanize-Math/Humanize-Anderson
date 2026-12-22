import PaperAlignment.SecantCoupling
import PaperAlignment.ReferenceFields

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantReductionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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



def SecantAt (v : Gauge W φ m B L) (J R T N ε : ℝ) : Prop :=
  v.SameCoupling N J R ε (Real.exp (-(2*(1/400))*N)) ∧
  (∀ b : State, ∃ E : ℝ≥0, LipschitzOnWith E (v.normalizedReadout N b) (v.ReadingDomain N J R ε b)) ∧
  (∀ (p z : State), Trajectory.Body.Safe β J L p → Trajectory.Body.Safe β J L z →
    ∃ c : ℝ → ℝ, v.ZeroMassTrack J R T p z c) ∧
  ∀ C K δ D₀ ξ, Meter.Control D₀ C → 2*ξ+δ ≤ ε → 1 ≤ K → 0 < δ →
    ∀ b p z : State, p ∈ v.ReadingDomain N J R ε b → z ∈ v.ReadingDomain N J R ε b →
    v.ChordJets J R T p z b N K δ D₀ ξ →
    v.secantError N p z b ≤
      2*(lineCost C D₀ K*N^(-δ))*(‖kinetic z-kinetic p‖ + N⁻¹*|clock z-clock p|) +
        Real.exp (-(1/400)*N)

def SecantStrips (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ T in atTop, ∀ᶠ J in atTop,
    ∀ ε > (0:ℝ), ∀ᶠ N in atTop, ∀ {L} (v : Gauge W φ m B L), N ≤ L → L ≤ 2*N →
      v.SecantAt J R T N ε

theorem secant_strips (d : Family m) (norms : Collar.normalized m) (hh : 103 < m.H)
    (hb : 0 < B) (hδ : q.δ ≤ β) (hu : β ≤ 1/100000000)
    (hc : Clipping W φ 64 B) (hc' : Clipping W φ (|m.badRate|+12) B)
    (hclock : Trajectory.Chart.ClockFamily W φ m B)
    (hs : ∀ R J : ℝ, 0 < R → ∀ ε > (0:ℝ), ∀ᶠ N in atTop,
      PowerWindow W φ m B J R N (ε/2) →
      ∀ {L} (v : Gauge W φ m B L), N ≤ L → L ≤ 2*N →
        v.SameCoupling N J R ε (Real.exp (-(2*(1/400))*N))) :
    SecantStrips W φ m B := by
  filter_upwards [chord_strips W φ m d norms hh hb (by linarith only [q.beta,hδ]) hu hc hc',
    hclock,eventually_gt_atTop (0:ℝ)] with R hR hr hpos
  filter_upwards [hR] with T ht
  filter_upwards [ht,hr] with J ⟨A,hA⟩ ⟨_,rates,e,h,hg⟩
  intro ε he
  obtain ⟨L₀,hL⟩ := eventually_atTop.mp hA
  have he' := half_pos he
  filter_upwards [power_window hu he' (site_power_uniform h hb hu d he') hg,
    hs R J hpos ε he,reading_regular W φ m J R hb hu he,
    hold_budget (by norm_num : (0:ℝ) < 1/400),eventually_ge_atTop (2:ℝ),
    eventually_ge_atTop L₀] with N hw hc hr hh hn h₀
  intro L v hl ht
  have w := hL L (h₀.trans hl) v
  have h₁ := hc hw v hl ht
  have h₂ := hr hw v hl ht
  refine ⟨h₁,h₂,fun _ _ hp hz => w.zero_mass hp hz,?_⟩
  intro C K δ D₀ ξ hC hξ hK hδ b p z hp hz hf
  exact hf.estimate w hn ht hp hz (h₂ b) h₁ hC hξ hK hδ hh

end Gauge
end Critical.Shield.Method.Vary
