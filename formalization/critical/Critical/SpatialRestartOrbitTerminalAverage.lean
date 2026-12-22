import Critical.SpatialRestartOrbitTerminalView
import Critical.SpatialRestartMacroTerminal
import Critical.TransitArcGreenOffsets


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitTerminalAverageInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- Only cells joining the two consecutive terminal displacements remain. -/
def turnStep (i : ℕ) (X : Column) (t : UnitTorus) (z : ℕ → Ω) : D₁ :=
  Shot.factor A (r₀) w.2.1.2.1 X •
    ∑ e ∈ b.batch (i+1) i, (b.terminalMotion (i+1) X).perturb.term t e z

def turnShift (i : ℕ) (X : Column) (p : Atom) (t : UnitTorus) (z : ℕ → Ω) : ℂ :=
  let a := b.front i
  ((a.S^3:ℝ):ℂ) * h.heatLine a ((level) i) z (normalPulse a) p (b.turnStep i X t z)

theorem turn_integral (i : ℕ) (X : Column) (p : Atom) :
    ∀ᵐ z ∂ν₀, b.turnReport i X p z - b.terminalEntry i X p z =
      ∫ t, b.turnShift i X p t z := by
  let a := b.front i
  let r := s.flat_shot b.grid i
  let v := forward (r₀) w.2.1.2.1 X
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  filter_upwards [b.prefix_average (Nat.le_succ i) X,b.term_integrable (i+1) X] with z he hf
  let F := (b.terminalMotion (i+1) X).perturb
  let G := (b.terminalMotion i X).perturb
  let T := h.heatLine a ((level) i) z (normalPulse a) p
  let f (t : UnitTorus) := ∑ e ∈ b.batch (i+1) i, F.term t e z
  have hu : Integrable f volume :=
    integrable_finset_sum _ (fun e h => hf e (Finset.mem_filter.mp h).1)
  have he₁ : (∫ t, b.turnShift i X p t z) =
      ((a.S^3:ℝ):ℂ) * T (c • (F.average volume z - G.average volume z)) := by
    change (∫ t, ((a.S^3:ℝ):ℂ) * T (c • f t)) = _
    rw [integral_const_mul,T.integral_comp_comm (show Integrable (fun t => c • f t) volume from hu.smul c),integral_smul]
    exact congrArg (fun u => ((a.S^3:ℝ):ℂ) * T (c • u)) he.symm
  have hh : b.terminalEntry i X p z =
      Reading.report a.positive (b.earlierMark i X v c r z) p :=
    congrArg (fun U => Reading.report a.positive U p) (b.full_row i X r z)
  have hδ : b.terminalDelta i (i+1) X ((level) i) z =
      -(h.jointRate (π₁) ((level) i) z (c • (F.average volume z - G.average volume z))) := by
    let U := h.jointRate (π₁) ((level) i) z
    change (c:ℂ) • (U (G.average volume z) - U (F.average volume z)) =
      -(U (c • (F.average volume z - G.average volume z)))
    rw [map_smul,map_sub,←smul_neg,neg_sub]
    apply ContinuousLinearMap.ext
    intro u
    simp only [ContinuousLinearMap.smul_apply,Complex.coe_smul]
  rw [hh,he₁]
  change Reading.report a.positive (b.earlierMark (i+1) X v c r z) p -
    Reading.report a.positive (b.earlierMark i X v c r z) p = _
  have hx := b.terminal_report_delta i (i+1) X v r p z
  dsimp only at hx
  rw [hx,hδ,ContinuousLinearMap.neg_apply,inner_neg_right,mul_neg,neg_neg]
  rfl

theorem turn_average (i : ℕ) (X : Column) (p : Atom) {D H : ℝ} (hD : 0 ≤ D)
    (hH : 0 ≤ H) (hd : b.terminalRows.D i X ≤ D)
    (hm : Measurable (Function.uncurry (b.turnShift i X p)))
    (hs : ∀ᵐ t ∂(volume : Measure UnitTorus), eLpNorm (b.turnShift i X p t) 128
      ((ν₀).restrict (h.safe ((level) (i+1)))) ≤
      ENNReal.ofReal H) :
    Capped ((ν₀).restrict (h.safe ((level) (i+1)))) 128 (b.turnReport i X p) (D+H) := by
  let μ := (ν₀).restrict (h.safe ((level) (i+1)))
  let f := b.turnShift i X p
  have hc := (b.observedDepth_iff i X (s.flat_shot b.grid i) rfl hD).mp hd p
  have he : Capped μ 128 (b.terminalEntry i X p) D := by
    obtain ⟨Y,hY,hh⟩ := hc.mono_measure (Measure.restrict_mono
      (h.heat_safe (b.terminal_levels (Nat.le_succ i))) le_rfl)
    refine ⟨Y,hY,?_⟩
    filter_upwards [hh] with z hz
    change ‖Reading.report (b.front i).positive _ p‖ ≤ _
    rw [b.full_row]
    exact hz
  have hf : Measurable (Function.uncurry (fun t z => ‖f t z‖)) := hm.norm
  letI : IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩
  have ha := FreeSum.average_bill_ae (μ:=μ) (ν:=(volume : Measure UnitTorus))
    (Y:=fun t z => ‖f t z‖) hf hH (by simpa only [eLpNorm_norm] using hs)
  have hh : Bound μ 128 (fun z => ∫ t, ‖f t z‖) H :=
    ⟨hH,ha.meas.aestronglyMeasurable,by simpa only [Nat.cast_ofNat] using ha.bound⟩
  have hu : μ ≤ ν₀ := Measure.restrict_le_self
  have hq : Capped μ 128 (b.turnReport i X p - b.terminalEntry i X p) H := by
    refine ⟨_,hh,?_⟩
    filter_upwards [ae_mono hu (b.turn_integral i X p)] with z hz
    rw [Pi.sub_apply,hz]
    exact norm_integral_le_integral_norm _
  simpa only [Pi.sub_apply, sub_add_cancel, add_comm H D] using hq.add he (by decide)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end
