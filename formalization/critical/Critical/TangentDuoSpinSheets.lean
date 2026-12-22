import Critical.TangentDuoSpinPricing
import Critical.TangentDuoSpinDischarge
import Critical.AnnulusFreeTwinFee
import Critical.AnnulusFreeSheet

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinSheetsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1080000
set_option maxRecDepth 3500
set_option synthInstance.maxHeartbeats 120000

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
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}


open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus

open Shot.Backheat Shot.Thermal Room Even Board
local notation "Op" => UnitTorusOperator
variable {c κ : ℝ}


open FreeSum
local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h


open Lens.Annular LinearFlow.Meter Even.Pieces
open scoped Classical


local notation "L₁" => annulus A θ
local instance duoSpinSheetsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinSheetsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ


local notation "r₁" => b.grid.scale i
local notation "q₁" => s.flat_shot b.grid i


local notation "S₁" => Real.exp (-256*((historyExponent m+62)*A))
local notation "M₀" => Real.exp ((historyExponent m+18)*A)

variable {j : ℕ} {Y : ℝ}


def SpinSheet (hi : i < endIndex) (X : Column) (g H : ℝ) : Prop :=
  ∀ (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000),
    letI := b.turn_pos hi
    let v := b.turnView hi hl hu
    ∀ᵐ t ∂(volume : Measure UnitTorus),
      TwinBudget (OffBall.regions W) t
        (fun j z => Shot.factor A (r₀) w.2.1.2.1 X * b.spinValue hi X t j z -
          v.raw t (b.spinDirection i X z) j)
        (fun j z => v.raw t (b.spinBackground i z) j) ((g*H/A^6)/4) ∧
      v.Exterior ((ν₀).restrict (h.safe ((level) (i+1))))
        (fun z => b.spinRead i X z + b.turnTest i z (b.spinTotal hi X t z))
        (D₀*Real.log A) ((Board.reserve A H/2)/(2+4*v.envelope))

theorem spin_points (hi : i < endIndex) (hmv : MovingProbes m)
    (hn : 64 ≤ A) (hh : 0 ≤ H)
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hq : Shortage A θ D₀)
    (hg : 0 < g) (ha : 1 ≤ g*A) (hu : θ ≤ 1) (hD : (load₀).D i X ≤ H)
    (hf : SpinTowerBudget h) (h₁ : Reading.report_bound.choose ≤ A) (hl : 400 ≤ Real.log A)
    (ht₁ : g ≤ 1) (hM : 1 ≤ D₀) (hθ : θ ≤ 1/100000000)
    (hp₀ : FreeSum.Price A θ (c₁))
    (hc : Clearance A θ (c₁) (b.grid.cells ⟨i,hi⟩) (L₁))
    (hθ₀ : 0 < θ) (hk : FreeSum.colours (FreeSum.depth A (c₁))^2 ≤ FreeSum.allowance A θ)
    (hd₀ : g/4 ≤ |b.spinDen i|) (hσ : normal256 ≤ A) (hτ : Turn.stop ≤ A)
    (hb : SpinBudget (h:=h))
    (hhi : b.SpinSharp i X (Real.exp ((historyExponent m+52)*A)*H))
    (hcost : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A)
    (hrare : (ν₀).real b.goodᶜ ≤ Real.exp (-256*((historyExponent m+62)*A)))
    (hs : letI := b.turn_pos hi; ∀ t, b.SpinSupply hi X H t)
    (htrk : b.SpinTrack i g) (hind : b.SpinIndependent hi g)
    (hnear : b.SpinNear hi X H) (p : b.SpinSheet hi X g H) :
    b.SpinPoints hi X g H := by
  intro hl' hu'
  letI := b.turn_pos hi
  let v := b.turnView hi hl' hu'
  filter_upwards [p hl' hu'] with t hs'
  intro H₁ hm he
  obtain ⟨κ,Y,hy⟩ := b.spin_stable hi hq.large htrk hind hl' hu' t
  have hold : (1/((b.grid.cells ⟨i,hi⟩):ℝ))^2 ≤ v.old := by
    change _ ≤ (b.front i).S
    rw [b.front_time,two_mul,Real.exp_add,←sq]
    exact pow_le_pow_left₀ (by positivity) (b.spin_round hi).1 _
  have hκ := hy.rates hi hold (b.spin_probe_apply hi hl' hu' t) hf h₁ hq hu hl hg ht₁ hM
  have hsup := hs t
  have ha' := hκ.pair hi hf h₁ hq hu hg ha hn hl hh hD hsup hm he
  have hw₁ := b.spin_span hi hl' hu'
  have he' := v.envelope_limit hn hθ hp₀ hw₁
  have hn' := v.envelope_nn
  have hg₁ := hy.traces hi (b.spin_probe_apply hi hl' hu' t) hf h₁ hq hu hg hM
  have hpaid := hg₁.paid hi hq hu hl hg ht₁ hc hk hd₀ hsup
    hm he hv hh hD ha hn hθ₀ hσ hτ (scaled_fee hn hh hn' he') (h.safe ((level) (i+1)))
  have hfields := b.spin_pricing hi v rfl hmv hn hh hM hθ hq hc.large hb hhi hcost hrare hnear
    (v.envelope_small hn hθ hp₀ hw₁) t
  have ht₀ := hy.localize hi hold hf h₁ hq hu hl hg ht₁ hM hc hk hd₀ hsup
    hm he hv hh hD ha hn hθ₀ hσ hτ (half_fee hn hh hn' he') _ hfields
  have htotal (j : FreeSum.Cell (b.grid.cells ⟨i,hi⟩)) :
      FreeSum.Bill ((ν₀).restrict (h.safe ((level) (i+1)))) (fun z =>
      (b.turnView hi hl' hu').cellMean (D₀*Real.log A) t (b.turnTest i z (b.spinTotal hi X t z)) j -
      b.spinScreen hi t H₁ ((c₁)*Real.log A/((b.grid.cells ⟨i,hi⟩):ℝ))
        (localCap A θ/8*g) j z (b.spinTotal hi X t z))
      (((Board.reserve A H/2)/(2+4*v.envelope))/8) := by
    simp only [←b.spin_probe_apply hi hl' hu' t]
    exact hpaid j
  exact ⟨ha'.1,ha'.2,hs'.1.test (fun R => (OffBall.rawInfo W R).le),
    ht₀,htotal,hs'.2⟩

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
