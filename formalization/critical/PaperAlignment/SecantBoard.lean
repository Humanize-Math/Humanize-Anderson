import PaperAlignment.SecantBounded

import Critical.TransitBoardSpeed

noncomputable section

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance secantBoardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



variable {c : ℝ → ℝ} {i k l₁ : ℕ} {t y : ℝ}


local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))

open Tangent
open Trajectory (RightSlope)
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {Q X σ : ℝ} {e : State}
local notation "line₀" => secantPath p z c k i
local notation "pt₀" => secantInput L (line₀) r

open Tangent.Radii Tangent.Cylindrical.Local.Lattice

variable {θ S U V : ℝ} {f : ℝ → State} {h : v.Room (-L,f r,0)}
namespace FlatBoard
variable (b₀ : FlatBoard h θ S) (ρ : Regime C L θ) (hg : 0 < (f r).2.1)
    (hq : (f r).2.1^2 * L ≤ 64)

/-- Use the terminal rows from the physical recorded board, together
with the actual last jumps and projected heat increments. -/
def SecantRows (e : State) (U V : ℝ) : Prop :=
  let d := b₀.tape ρ hg hq
  let X := fixedColumn d.start (f r).2.1 e
  let H := b₀.recordedHeight ρ hg hq X (1601*U)
  (∀ i < b₀.grid.part.count, d.RecordedStep i X H) ∧
  (∀ i ≤ b₀.grid.part.count, ‖b₀.terminalRows.z i X‖ ≤ 1601*U + d.plan.slack H) ∧
  (∀ i < b₀.grid.part.count, |b₀.terminalRows.b i X| ≤ V/L*H) ∧
  ∀ j, v.terminalCut ≤ j → j < v.grid.k → v.grid.logPoint (j+1) = -β*L →
    RightSlope (fun u => v.jumpAt j (f u)) r ((d.plan.slack H/2)/2)

variable {b₀ ρ hg hq}

theorem SecantRows.panels (hw : b₀.SecantRows ρ hg hq e U V)
    (h₁ : 1 ≤ (f r).2.1 * Real.sqrt L)
    (hK : 1 ≤ K) (hk : K ≤ C) (hu : 0 ≤ U)
    (hv : 100*C*V ≤ L^(1/4:ℝ))
    (hc : Tangent.Reading.charge ≤ C)
    (hs : Tangent.Reading.charge*(f r).2.1 ≤ L^(-1/8:ℝ)/2) :
    v.SecantPanels f r e K C U := by
  let d := b₀.tape ρ hg hq
  let X := fixedColumn d.start (f r).2.1 e
  let H := b₀.recordedHeight ρ hg hq X (1601*U)
  obtain ⟨hstep,hz,hb,hj⟩ := hw
  have hh : 0 ≤ H := le_trans (by positivity) (b₀.recorded_large ρ hg hq X (1601*U))
  have hC := hK.trans hk
  refine ⟨h,_,_,_,d,d.heatBill,hk,le_rfl,
    d.heat_begins (b₀.begins ρ hg hq d.cubic d.projected),
    fun i _ => d.heat_fourth_nonneg i X,?_,hz,?_,hj⟩
  · intro i hi
    exact (hstep i hi).stationary hi hC hc hs hh rfl
  · intro i hi
    exact b₀.recorded_covariance ρ hg hq hC h₁ hh hv (hb i hi)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
