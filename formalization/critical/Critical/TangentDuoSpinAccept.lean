import Critical.TangentDuoSpinPrice
import Critical.TangentDuoSpinChecks
import Critical.SpatialRestartOrbitTerminalDriver
import Critical.TangentDuoPanelIdle

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinAcceptInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinAcceptSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinAcceptBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ


open Cubic.Warm

theorem spin_quiet_size (hf : forward (r₀) w.2.1.2.1 X = 0)
    (hH : 0 ≤ H) (i : ℕ) :
    b.EarlierSize i X (forward (r₀) w.2.1.2.1 X)
      (Shot.factor A (r₀) w.2.1.2.1 X) H (2*historyExponent m+60) := by
  refine ⟨?_,?_⟩
  · rw [hf,norm_zero]
    positivity
  intro l _
  refine ⟨_,(Bound.zero (H:=ℝ)).mono (by positivity),?_⟩
  filter_upwards [b.quiet_response hf i l] with z hz
  simp [earlierJet,Room.correctedJet,hf,hz]

theorem spin_accept (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    {θ D₀ : ℝ} (ht : 0 < θ) (hu : θ ≤ 1/100000000) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      {h : s.Room (-A,x,0)} (p : FlatBoard h θ D₀)
      {i : ℕ} (hi : i < p.grid.part.count) {X : Column} {H : ℝ},
      0 ≤ H → 0 < x.2.1 → 1 ≤ A*x.2.1 → p.terminalRows.D i X ≤ H →
      x.2.1/4 ≤ |p.spinDen i| →
      p.EarlierSize i X (forward (Tangent.Radii.radius A A θ 0) x.2.1 X)
        (Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X) H (2*historyExponent m+60) →
      (ν₀).real (h.safe (s.grid.firstFace (p.grid.atTime i)))ᶜ ≤ Real.exp (-(crudePrice m+2)*A) →
      p.SpinProjected hi X x.2.1 H → p.SpinReceipt hi X H →
      p.SpinChecks i X x.2.1 H (256*(1+|D₀|)) := by
  have hc : 0 < 256*(1+|D₀|) := by positivity
  have hnorm : ∀ᶠ A : ℝ in atTop, normalPrice ≤ FreeSum.allowance A θ :=
    (tendsto_rpow_atTop (show 0 < θ/128 by positivity)).eventually (eventually_ge_atTop _)
  filter_upwards [Gauge.account W φ m B,Room.coord_small (W:=W) (B:=B) φ m,
    annular_powers ht hc,FreeSum.eventual_clearance ht hc,spin_palette ht hc,
    FreeSum.price ht hc.le,FreeSum.shortage D₀ ht,hnorm,
    eventually_ge_atTop (64:ℝ),eventually_ge_atTop (Real.exp 100),
    eventually_ge_atTop (Shot.transportStart β),eventually_ge_atTop (4*φ.radius),
    Real.tendsto_exp_atTop.eventually
      (eventually_ge_atTop (Reading.report_bound.choose * (4/β^2)))]
    with A ha hb hpow hc₁ hc₂ hp hq hw hn hn' hT hφ hr s x h p i hi X H hH hg hA hD hd he hs hj hk
  letI := p.turn_pos hi
  have hε : h.data.i.ε * φ.radius < 1 / 2 := by
    have hu : h.data.i.ε = Real.exp (-(-(-A))) := record_scale h.pos x
    rw [hu,neg_neg,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [s.pos,hφ,Real.add_one_le_exp A]
  have hden : 1/(4*A) ≤ |p.spinDen i| := by
    refine le_trans ?_ hd
    rw [div_le_div_iff₀ (by linarith only [hn] : (0:ℝ)<4*A) (by norm_num : (0:ℝ)<4)]
    linarith only [hA]
  exact p.projected_checks hi hn hH hg ht hu hD hd hden
    (hb h hε _) hT hn' hp hq
    (hc₁ hpow.2.2.2.2.1 (p.ready.cells ⟨i,hi⟩))
    (hc₂ hpow.2.2.2.2.1 (p.ready.cells ⟨i,hi⟩))
    (p.spin_supply hi hn he hH (ha s) hr hs hq hw) hj hk

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
