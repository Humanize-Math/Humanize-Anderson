import Critical.TransitArcScalarEighthAmbient
import Critical.TransitArcScalarEighthHeat
import Critical.TangentFlowPulseOrdinary
import Critical.TangentFlowPulseBook

/-! The unmarked factor of an adjusted slot, both on a regular arc
and for localization at half the price of an insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcEighthOrdinaryInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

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
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source
open Tangent.Even
variable {rates : Contact.Rates} {e : TailRange}



open Cubic.Warm

private theorem eighth_slot_price {M y : ℝ} (hC : 0 ≤ C) (hm : 1 ≤ M)
    (hu : C*Arc.Scale.price M 8 ≤ Cubic.Warm.reach N*g/2) (p : Ends) :
    Arc.weight (Real.exp y) p.1 p.2*(C*Arc.Scale.price M 8/(Real.exp y)^6) ≤
      Cubic.Warm.reach N*g/(radiusTime y)^3/2 := by
  have hw : Arc.weight (Real.exp y) p.1 p.2 ≤ 1 := by
    unfold Arc.weight physicalNonlinearWeight
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  have hp := Arc.Scale.pos hm 8
  exact ((mul_le_of_le_one_left (by positivity) hw).trans
    (div_le_div_of_nonneg_right hu (by positivity : 0 ≤ (Real.exp y)^6))).trans_eq
      (by unfold radiusTime; ring)

theorem ordinary_eight (hc : PeelControl W φ q m 2 B J rates e) (hz : e.z ≤ 1)
    (hmv : MovingProbes m) (hm : m.Profiles) :
    ∃ D c : ℝ, 1 ≤ D ∧ 0 < c ∧ ∀ᶠ N in atTop, ∀ {A : ℝ} {s : Gauge W φ m B A}
    {w : Input} (h : s.Room w) (b : Gauge W φ m B (-w.1)),
    N ≤ A → A ≤ -w.1 → -w.1 ≤ 2*N → ⌊-w.1⌋₊ = ⌊A⌋₊ →
    ∀ {j : ℕ} (hj : j < s.grid.k), PointCut.BeforeRecord W φ m B J rates (b.sample w.2.1) j →
      ∀ {y : ℝ} (hy : y ∈ s.grid.arc j), y < -β*(-w.1) →
      (b.sample w.2.1).r.logPoint 0 ≤ y-Real.log 2/2 → h.data.i.ε^2 ≤ radiusTime y →
    ∀ {θ f d g : ℝ}, 0 ≤ θ → f ≤ c → D ≤ d → 0 < g → 1 ≤ g*Real.sqrt (-w.1) →
    ∀ (U : (ℕ → Ω) → Op) (a : ℝ) (v : Input) (p : Ends),
      let X := (h.adjustedForm U a hj.le hy v (Cubic.Warm.sample p)).value
      Cubic.Warm.MixedWindow W X 8 p N θ f d (radiusTime y) (Cubic.Warm.reach N*g/(radiusTime y)^3) ∧
      EighthLocal W X p N θ f d (radiusTime y)
        ((insertionRate N*g^2*g/(radiusTime y)^3)/2) := by
  obtain ⟨C,hC,h₁⟩ := prefix_cold hc hz hmv hm
  obtain ⟨D,E,c,hD,hE,hc',h₂⟩ := eighth_ambient W φ m hm B
  obtain ⟨A₀,h₀⟩ := eventually_atTop.mp (h₁.and h₂)
  refine ⟨max D 7,c,hD.trans (le_max_left _ _),hc',?_⟩
  filter_upwards [eventually_ge_atTop A₀,heat_eighth hC.le,zone_price E] with N hn hN he
  intro A s w h b hl hv hu hf j hj ho y hy hy' hs ht θ f d g hθ hcf hd hg hM U a v p X
  have hx := hn.trans hl
  have hL := hl.trans hv
  have hq := he.1.trans hL
  have hs' := Alarm.Mass.pos y
  have hscale := he.2.2 hu hg hM hs' ((le_max_right _ _).trans hd)
  have hd' := (le_max_left _ _).trans hd
  have hr := zero_lt_one.trans_le he.2.1
  have hn' := zero_lt_one.trans_le he.1
  refine ⟨EighthLocal.window ((h₀ A hx).2 h hj hy ht he.1 hθ hcf hd' (by positivity)
    hscale.1 U a v p) ?_,(h₀ A hx).2 h hj hy ht he.1 hθ hcf hd'
      (by unfold insertionRate; positivity) hscale.2 U a v p⟩
  have hb := (h₀ _ (hx.trans hv)).1 h b rfl hv hf hj ho hy hy' hs 8 (by decide) p.1 p.2
  have hh := hb.mono (eighth_slot_price hC.le hq (hN hL hu hg hM) p)
  have hEq : X = fun u => physicalHeatSmoothedKernel
      (show 0 < radiusTime y/32 by positivity) ((h.contact hj.le hy).field u) p :=
    funext (h.pulse_read hj.le hy U a v p)
  rw [hEq]
  exact hh

end Room
end Gauge
end Critical.Shield.Method.Vary
