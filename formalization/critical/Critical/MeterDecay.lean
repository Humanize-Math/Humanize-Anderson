import Critical.MeterAnnuli

/-! A batch of measurements with terminal contraction yields the
physical observables for the rolling paths. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent

open Trajectory (Rules stateBox activeStrip velocities direction)
open Trajectory.Chart (moveCost)
variable {r : Rules}

def Decays (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N C : ℝ) (r : Rules) : Prop :=
  ∀ n : ℕ, activeStrip N n → ∀ w ∈ stateBox n,
    ∃ d ∈ velocities kinetic (moveCost r.K N r.δ), ∀ᶠ u in 𝓝[stateBox n] w,
      d ∈ (r.tests N n).good u ∧
      ∀ {L A : ℝ} (g : Gauge W φ m B A), ⌊A⌋₊ = n → N ≤ A → A ≤ -u.1 →
        Site W φ m B J R N L n u → ∀ p : g.Shot (-β*L), p.Terminal u (direction d) C

theorem decays (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R : ℝ)
    (hu : β ≤ 1/100000000)
    (hc : OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N in atTop, ∀ r : Rules, r.c ≤ 1/16 →
      Decays W φ m B J R N C r → Diagnostics W φ m B J R N r := by
  obtain ⟨T,ht⟩ := hc
  filter_upwards [Gauge.rooms W φ m B J R,eventually_ge_atTop T,
    eventually_ge_atTop |q.setup.loss.K|,eventually_ge_atTop (32*C*(1+8/β)^2)] with N hn hT hk hN
  intro r hr h n h₁ w h₂
  obtain ⟨d,hd,h₃⟩ := h n h₁ w h₂
  refine ⟨d,hd,?_⟩
  filter_upwards [h₃] with u hu'
  refine ⟨hu'.1,?_⟩
  intro L A g he ha hw hs p
  refine (hu'.2 g he ha hw hs p).checked (hn g he ha u hw hs) hu hC hr hN ha
    (by linarith only [mul_le_mul_of_nonneg_left hs.short q.beta.le]) (hk.trans ha) ?_
  intro h
  have hl : h.data.i.length = -u.1 := record_length h.pos u.2.1
  have hh := ht h.data.i (hT.trans (ha.trans (hw.trans hl.ge))) h.data.size.strength
  refine hh.trans (Real.exp_le_exp.mpr ?_)
  rw [show Gauge.crudePrice m+2+1 = Gauge.crudePrice m+3 by ring]
  exact mul_le_mul_of_nonpos_left (hw.trans hl.ge)
    (by linarith only [Gauge.crudePrice_ge m,abs_nonneg m.badRate])

theorem terminal_measures (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R : ℝ)
    (hu : β ≤ 1/100000000)
    (hc : OffBall.Clipping W φ (Gauge.crudePrice m + 2) (B/2))
    {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ N in atTop, ∀ r : Rules, r.c ≤ 1/16 →
      Decays W φ m B J R N C r → Measures W φ m B J R N r := by
  filter_upwards [decays W φ m J R hu hc hC,diagnostics W φ m J R hc] with N hn ht
  exact fun r hr h => ht r (hn r hr h)

end Critical.Shield.Method.Vary
