import Critical.TangentFlowPulseRounded
import Critical.TangentFlowPulseInsert
import Critical.TangentFlowPulseSupply

/-! Ordinary samples from any allowed probe on a measured plate.
At an insertion the same test sees a difference, with the smaller jump budget. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentPulseCollectorInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure Collected (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R D c N : ℝ) : Prop where
  whole : Unmarked W φ m B J R D c N
  jump : ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input}, N ≤ A → A ≤ 2*N →
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) → w ∈ Plate β J A →
    Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
    ∀ {j : ℕ} (hj : j+1 < s.grid.k), 2*Real.pi*Real.sqrt (s.grid.t (j+1)) ≤ 1 →
      hw.self_of_nhds.Activation (j+1) (Real.exp (-β*A)) →
    ∀ {y : ℝ}, y = s.grid.logPoint (j+1) →
    ∀ (hy : y ∈ s.grid.arc j) (hy' : y ∈ s.grid.arc (j+1)),
    -A ≤ y → y ≤ -A/100 → ∀ {θ f d : ℝ}, 0 ≤ θ → f ≤ c → D ≤ d →
    ∀ (U V : (ℕ → Ω) → Op) (a : ℝ) (v : Input) (p : Ends),
      let g := w.2.1.2.1
      let h := hw.self_of_nhds
      let X := (h.adjustedForm U a (Nat.lt_of_succ_lt hj).le hy v (Cubic.Warm.sample p)).value
      let Y := (h.adjustedForm V a hj.le hy' v (Cubic.Warm.sample p)).value
      Cubic.Warm.Window W (Y-X) p N θ f d (radiusTime y)
        (insertionRate N*g^2*g/(radiusTime y)^3)

theorem collected (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ 4*β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ J in atTop, ∃ D c : ℝ, 1 ≤ D ∧ 0 < c ∧
      ∀ᶠ N in atTop, Collected W φ m B J R D c N := by
  filter_upwards [supply_cold W φ m hB d hT hh hδ hu hg hR] with J hJ
  obtain ⟨C,hC,h₁⟩ := hJ
  obtain ⟨D,c,hD,hc,h₂⟩ := unmarked_heat d.profiles hC h₁
  obtain ⟨N₀,h₀⟩ := eventually_atTop.mp (insert_price q)
  refine ⟨D,c,hD,hc,?_⟩
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop (1:ℝ),h₂] with N hN hn he
  refine ⟨he,?_⟩
  intro A s w hl hL hw hp hv j hj hs ha y hy hyl hyr h₃ h₄ θ f d hθ hf hd U V a v p
  let h := hw.self_of_nhds
  have h₅ := (he hl hL hw hp hv (Nat.lt_of_succ_lt hj) hyl h₃ h₄ hθ hf hd U a v p).2
  have h₆ := (he hl hL hw hp hv hj hyr h₃ h₄ hθ hf hd V a v p).2
  have h₇ := (unmarked_strength hp (hn.trans hl)).2.2.1
  exact (h₆.jump h₅).window (h₀ A (hN.trans hl) h hj hs ha hn hl h₇ hy hyl hyr p U V a v)

end Room
end Gauge
end Critical.Shield.Method.Vary
