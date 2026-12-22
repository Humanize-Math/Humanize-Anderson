import Critical.SpatialRestartOrbitTerminalSpin
import Critical.SpatialRestartOrbitTerminalLedger
import Critical.AnnulusFreeCompleted











noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitTerminalRegisteredInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance orbitTerminalRegisteredSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance orbitTerminalRegisteredBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


local notation "load₀" => b.terminalRows

def spinRead (i : ℕ) (X : Column) :=
  (b.spinRoot_meas i X).mk (b.spinRoot i X)

theorem spinRead_strong (i : ℕ) (X : Column) : StronglyMeasurable (b.spinRead i X) :=
  (b.spinRoot_meas i X).stronglyMeasurable_mk

theorem spinRead_eq (i : ℕ) (X : Column) :
    b.spinRoot i X =ᵐ[(ν₀).restrict (h.safe ((level) (i+1)))] b.spinRead i X :=
  (b.spinRoot_meas i X).ae_eq_mk

theorem spinRead_meas (i : ℕ) (X : Column) :
    StronglyMeasurable (fun u : UnitTorus × (ℕ → Ω) =>
      b.spinRead i X u.2 + b.turnTest i u.2 (b.turnStep i X u.1 u.2)) :=
  ((b.spinRead_strong i X).comp_measurable measurable_snd).add <|
    (continuous_fst.clm_apply continuous_snd).comp_stronglyMeasurable
      (((b.turnTest_meas i).comp_measurable measurable_snd).prodMk (b.turnStep_strong i X))

theorem spin_step (hi : i < endIndex) (X : Column) (t : UnitTorus) :
    b.turnStep i X t =ᵐ[ν₀] FreeSum.schedule (b.ready.cells ⟨i,hi⟩)
      (b.spinValue hi X) (b.spinNoise hi) (b.spinBasis hi) (b.spinGradient hi X)
      (b.spinDen i) (Shot.factor A (r₀) w.2.1.2.1 X) t := by
  filter_upwards [b.spin_whirl hi X t] with z hz
  exact congrArg (fun u => Shot.factor A (r₀) w.2.1.2.1 X • u) hz

def SpinChecks (i : ℕ) (X : Column) (g H C : ℝ) : Prop :=
  ∀ (hi : i < endIndex) (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000),
    letI := b.turn_pos hi
    ∀ p : Atom, FreeSum.Checks (OffBall.regions W).completed C ((load₀).D i X+Board.reserve A H/2)
      g (b.spinDen i) (-((load₀).b i X)) (Board.reserve A H/2)
      (Shot.factor A (r₀) w.2.1.2.1 X) (b.ready.cells ⟨i,hi⟩)
      (b.turnView hi hl hu) p (b.spinValue hi X) (b.spinNoise hi) (b.spinBasis hi)
      (b.spinGradient hi X) (b.spinRead i X) (b.turnTest i)
      (h.safe ((level) (i+1)))

variable {b}

theorem spin_registered (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (ht : 0 < θ) (hu : θ ≤ 1/50000) (hc : 0 < C) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {h : s.Room w}
      {D₀ : ℝ} (b : FlatBoard h θ D₀) {i : ℕ} {X : Column} {g H : ℝ},
      i < b.grid.part.count → 0 < g → 0 ≤ H → 0 ≤ b.terminalRows.D i X →
      b.SpinChecks i X g H C → ∀ p : Atom, Capped ((ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime (i+1))))) 128
        (b.returnedRow i X p) (flatPropagation A θ g (b.terminalRows.D i X)
          (b.terminalRows.b i X)+Board.reserve A H) := by
  filter_upwards [annular_powers ht hc, FreeSum.displaces ht hc.le,
    FreeSum.eventual_clearance ht hc,FreeSum.price ht hc.le,eventually_ge_atTop (1:ℝ)] with A hh hd hq hp hA
  intro s w h D₀ b i X g H hi hg hH hD hs p
  letI := b.turn_pos hi
  let v := b.turnView hi hh.2.1 hu
  have ha := s.pos
  have hy := hs hi hh.2.1 hu p
  have hv := ((v.touch p).continuous.comp_stronglyMeasurable (b.spinRead_meas i X)).norm.measurable
  have hd' : b.spinDen i ≠ 0 :=
    abs_pos.mp ((Real.exp_pos _).trans_le ((s.flat_shot b.grid i).denominator_lower h))
  have hres : 0 ≤ Board.reserve A H := by unfold Board.reserve; positivity
  have hK := add_nonneg hD (div_nonneg hres (by norm_num : (0:ℝ) ≤ 2))
  have hr := hy.spin hp hh.2.2.2.2.2 hd (hq hh.2.2.2.2.1 (b.ready.cells ⟨i,hi⟩)) hK hd'
    (fun k y => move_lower (Nat.pos_of_ne_zero (NeZero.ne _)) (b.ready.cells ⟨i,hi⟩) k y)
    (b.spin_step hi X) (ae_restrict_of_ae (b.turnStep_integrable i X)) hv.aemeasurable
  have h' : (A^θ)^(1/8:ℝ) * (A^θ)⁻¹ ≤ 1 := by
    have hb : 1 ≤ A^θ := Real.one_le_rpow hA ht.le
    rw [← div_eq_mul_inv,div_le_one (zero_lt_one.trans_le hb)]
    exact (Real.rpow_le_rpow_of_exponent_le hb (by norm_num : (1/8:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _)
  have he := mul_le_mul_of_nonneg_right h' hres
  refine Bound.capped ⟨by unfold flatPropagation Board.reserve; positivity,
    b.turn_return_meas i X p, ?_⟩
  rw [b.turn_pair hi hh.2.1 hu X p]
  refine le_trans (eLpNorm_congr_ae ?_).le (hr.trans (ENNReal.ofReal_le_ofReal ?_))
  · filter_upwards [ae_restrict_of_ae (b.spin_formula i X),b.spinRead_eq i X] with z hz hz'
    change v.paired p (b.turnCentered i X) z =
      v.touch p (b.spinRead i X z + ∫ t, b.turnTest i z (b.turnStep i X t z))
    rw [← hz',← hz,v.touch_test]
    rfl
  · rw [abs_neg]
    unfold flatPropagation
    linarith only [he]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
