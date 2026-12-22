import Critical.TangentDuoSpinPaired
import Critical.AnnulusFreeTerminalPrecise
import Critical.AnnulusFreeRareCoupled
import Critical.AnnulusFreePointPrecision
import Critical.SpatialRestartMacroAlarm
import Critical.TangentSlotNearEvent

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinAlarmsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 380000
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
local instance duoSpinAlarmsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinAlarmsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ





open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A




open Even



/-- Only the last few levels enter the exclusion. -/
def spinQuiet (k i : ℕ) (x : UnitTorus) :=
  h.safe ((level) i) ∩ {z | Rest h k ((level) i) x (A^3*b.grid.scale i) z}

def SpinCalm (hi : i < endIndex) (X : Column) (H : ℝ) (k : ℕ) : Prop :=
  ∀ (t : UnitTorus) (u : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))),
    let Q := b.spinQuiet k i (tile t u)
    let ν := (Twin.law (ν₀) (b.spin_local_le hi t u)).restrict (Q ×ˢ Q)
    ∀ p : Atom, dist p.1 (tile t u) ≤ 3/2*((ℓ₀)*(b.grid.scale i)) →
      dist p.2 (tile t u) ≤ 3/2*((ℓ₀)*(b.grid.scale i)) →
      Capped ν 128 (fun z =>
        Reading.report (b.front i).positive (b.spinEarlier i X z.1) p -
          Reading.report (b.front i).positive (b.spinEarlier i X z.2) p) (A^(-80:ℝ)*H)

/-- On the exceptional set only one scalar report has to be controlled. -/
def SpinExcursions (hi : i < endIndex) (X : Column) (H : ℝ) (k : ℕ) : Prop :=
  let S := h.safe ((level) i)
  ∀ (t : UnitTorus) (u : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))),
    let E := S \ b.spinQuiet k i (tile t u)
    let ρ := Twin.law (ν₀) (b.spin_local_le hi t u)
    ∀ ν : Measure (ℕ → Ω), ν ≤ (ν₀).restrict S → ν.real Set.univ ≤ Real.exp (-(β*A/4)) →
      (∀ D, MeasurableSet D →
       ν.real D ≤ (ν₀).real (D ∩ E) ∨ ν.real D ≤ ρ.real (E ×ˢ D)) →
      ∀ p : Atom, dist p.1 (tile t u) ≤ 3/2*((ℓ₀)*(b.grid.scale i)) →
        dist p.2 (tile t u) ≤ 3/2*((ℓ₀)*(b.grid.scale i)) →
        Capped ν 128 (fun z => Reading.report (b.front i).positive
          (b.spinEarlier i X z) p) (A^(-1/5:ℝ)*H)

private theorem paired_prices (hb : 0 < β) :
    ∀ᶠ A : ℝ in atTop, ∀ {H : ℝ}, 0 ≤ H →
      A^(-80:ℝ)*H + 4*(A^(-1/5:ℝ)*H) ≤ A^(-1/6:ℝ)*H ∧
      A^(-80:ℝ)*H + A^(-1/6:ℝ)*H*(Real.exp (-(β*A/4)))^(1/(2:ℝ)-1/128)
        ≤ A^(-64:ℝ)*H := by
  have he := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).tendsto_div_nhds_zero.eventually
    (ge_mem_nhds (show (0:ℝ) < β/1000 by positivity))
  filter_upwards [eventually_ge_atTop (4:ℝ),he,
    (tendsto_rpow_atTop (show (0:ℝ) < 1/30 by norm_num)).eventually
      (eventually_ge_atTop 5)] with A hA he hr H hh
  have hn : 1 ≤ A := by linarith
  have ha := zero_lt_one.trans_le hn
  rw [Real.rpow_one,div_le_iff₀ ha] at he
  constructor
  · have hl := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn
      (by norm_num : (-80:ℝ) ≤ -1/5)) hh
    have hu := mul_le_mul_of_nonneg_right hr (show 0 ≤ A^(-1/5:ℝ)*H by positivity)
    rw [←mul_assoc (A^(1/30:ℝ)), ←Real.rpow_add ha,show (1/30:ℝ)+ -1/5 = -1/6 by norm_num] at hu
    linarith only [hl,hu]
  have hs : (Real.exp (-(β*A/4)))^(1/(2:ℝ)-1/128) ≤ A^(-80:ℝ) := by
    rw [←Real.exp_mul,Real.rpow_def_of_pos ha,Real.exp_le_exp]
    linarith only [he,mul_pos hb ha]
  have hw : A^(-1/6:ℝ)*H ≤ H := mul_le_of_le_one_left hh
    (Real.rpow_le_one_of_one_le_of_nonpos hn (by norm_num))
  have hg : 4*A^(-80:ℝ) ≤ A^(-64:ℝ) := by
    have hu := hA.trans (le_self_pow₀ hn (by decide : (16:ℕ) ≠ 0))
    refine (mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ A^(-80:ℝ))).trans_eq ?_
    rw [←Real.rpow_natCast,←Real.rpow_add ha]
    norm_num
  linarith only [mul_le_mul_of_nonneg_right hg hh,
    mul_le_mul hw hs (by positivity) hh, show 0 ≤ A^(-80:ℝ)*H by positivity]

theorem spin_coupled (m : Method q.setup) (d : ℕ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {h : s.Room w}
      {θ D₀ : ℝ} (b : FlatBoard h θ D₀) {i : ℕ} (hi : i < b.grid.part.count)
      {X : Column} {H : ℝ} {k : ℕ},
      0 ≤ H → s.grid.firstFace (b.grid.atTime i) < s.grid.k →
      h.Activation (s.grid.firstFace (b.grid.atTime i)) (Real.exp (-β*A)) →
      s.grid.t (s.grid.firstFace (b.grid.atTime i)) ≤ A^(2*d)*s.grid.t k →
      b.SpinCalm hi X H k → b.SpinExcursions hi X H k →
      b.SpinNear hi X H ∧ b.SpinPrecise hi X H := by
  filter_upwards [Room.terminal_faults (W:=W) (φ:=φ) (B:=B) m d,paired_prices q.beta]
    with A ha hp s w h θ D₀ b i hi X H k hh hl hact hk hq hv
  obtain ⟨hp₁,hp₂⟩ := hp hh
  let S := h.safe (s.grid.firstFace (b.grid.atTime i))
  have hs := h.safe_meas hl.le
  have hbad (x : UnitTorus) :
      2*(ν₀).real (S \ b.spinQuiet k i x) ≤ Real.exp (-(β*A/4)) := by
    obtain ⟨E,_,he,hf⟩ := ha h hl (s.flat_shot b.grid i).arc hact hk x
    refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) zero_le_two) he
    exact fun z hz => Classical.byContradiction fun hn => hz.2 ⟨hz.1,hf z hn⟩
  have hm (x : UnitTorus) : MeasurableSet (b.spinQuiet k i x) :=
    hs.inter (rest_event _ _ _ _ _)
  have hc : b.SpinNear hi X H := by
    intro t u ν p hp₁' hp₂'
    refine Capped.mono (coupled_alarm (F:=fun z => Reading.report
      (b.front i).positive (b.spinEarlier i X z) p)
      (b.spin_local_le hi t u) hs (hm (tile t u)) (hbad (tile t u))
      (hq t u p hp₁' hp₂') ?_) hp₁
    exact fun μ hμ ht hv' => hv t u μ hμ ht hv' p hp₁' hp₂'
  refine ⟨hc,?_⟩
  intro t u ν p h₁ h₂
  exact (precision_on_quiet (Twin.first (ν₀) (b.spin_local_le hi t u))
    (Twin.second _ _) hs (hm (tile t u)) (hbad (tile t u))
    (hq t u p h₁ h₂) (hc t u p h₁ h₂)).mono hp₂

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
