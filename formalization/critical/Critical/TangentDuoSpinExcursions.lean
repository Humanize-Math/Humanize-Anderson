import Critical.TangentDuoSpinConditional
import Critical.TransitArcGreenSubpieces
import Critical.TransitArcGreenSmall
import Critical.TransitArcGreenLocalized
import Critical.SpatialRestartOrbitTerminalTransfer
import Critical.TangentDuoCell
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinExcursionsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoSpinExcursionsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinExcursionsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even


open Alarm.OffBall

def SpinAllExcursions (hi : i < endIndex) (X : Column) (H : ℝ) (k : ℕ) : Prop :=
  let S := h.safe ((level) i)
  ∀ (t : UnitTorus) (u : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩))),
    let E := S \ b.spinQuiet k i (tile t u)
    let ρ := Twin.law (ν₀) (b.spin_local_le hi t u)
    ∀ ν : Measure (ℕ → Ω), ν ≤ (ν₀).restrict S → ν.real Set.univ ≤ Real.exp (-(β*A/4)) →
      (∀ D, MeasurableSet D →
       ν.real D ≤ (ν₀).real (D ∩ E) ∨ ν.real D ≤ ρ.real (E ×ˢ D)) →
      ∀ p : Atom, Capped ν 128 (fun z => Reading.report (b.front i).positive
          (b.spinEarlier i X z) p) (A^(-15:ℝ)*H)

theorem SpinAllExcursions.near {b : FlatBoard h θ D₀} {hi : i < b.grid.part.count} {k : ℕ}
    (hμ : b.SpinAllExcursions hi X H k) (hH : 0 ≤ H) : b.SpinExcursions hi X H k := by
  intro t u _ _ ν hν hτ hp p _ _
  exact (hμ t u ν hν hτ hp p).mono (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by linarith only [s.large]) (by norm_num)) hH)

theorem spin_excursions_late (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    {χ : ℝ} (hχ : 0 < χ) (D n : ℕ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {h : s.Room w}
      {θ D₀ : ℝ} (b : FlatBoard h θ D₀) {i : ℕ} (hi : i+1 < b.grid.part.count)
      {X : Column} {H ρ c u : ℝ} {k : ℕ},
      0 ≤ H → h.RawCells (s.grid.firstFace (b.grid.atTime (i+1))) χ u →
      256*(c+2)+1 ≤ u →
      (∀ l < s.grid.firstFace (b.grid.atTime (i+1)), k ≤ l →
        max s.buffer ρ ≤ χ*Real.sqrt (s.grid.t (l+1))) →
      (∀ l < s.grid.firstFace (b.grid.atTime (i+1)), k ≤ l →
        b.grid.scale (i+1) ≤ A^n*Real.sqrt (s.grid.t (l+1))) →
      b.TurnPieces i X ρ H c D →
      b.SpinAllExcursions hi X H k := by
  filter_upwards [green_refresh_price q hχ D (n+1),green_fee D,eventually_ge_atTop (2:ℝ)]
    with A hv hf ha s w h θ D₀ b i hi X H ρ c u k hH hc hu hr hs hpieces
  intro t a E η ν hν _ hcross p
  have hx := (s.flat_shot b.grid (i+1)).bound
  have hm := h.safe_meas hx
  have hE : MeasurableSet E := hm.diff (hm.inter (rest_event _ _ _ _ _))
  have heq : b.terminalEntry (i+1) X p =
      (fun z => Reading.report (b.front (i+1)).positive (b.spinEarlier (i+1) X z) p) := by
    funext z
    exact congrArg (fun T => Reading.report (b.front (i+1)).positive T p)
      (b.full_row (i+1) X (s.flat_shot b.grid (i+1)) z)
  rw [←heq]
  have hprice : (A^32)⁻¹*H ≤ A^(-15:ℝ)*H := by
    apply mul_le_mul_of_nonneg_right _ hH
    rw [Real.rpow_neg s.pos.le,show (15:ℝ) = ((15:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    exact (inv_le_inv₀ (pow_pos s.pos _) (pow_pos s.pos _)).mpr (pow_le_pow_right₀ (by linarith) (by decide))
  refine Capped.mono ?_ hprice
  refine (hpieces p).2.submeasure (κ:=greenRate D A) (A:=A) (H:=256*(c+2)) Measure.restrict_le_self
    hν (b.spin_cross hi t a hE (Real.exp_pos _).le (Real.exp_pos _).le hcross ?_) ?_
  · intro y T hT
    have hh := hv ((Nat.cast_le.mpr hx).trans s.grid.count) hu
      (show 0 ≤ (ν₀).real T from measureReal_nonneg)
    refine (b.spin_conditional_quiet hc (tile t a) y hT hr hs).trans (hh.trans ?_)
    exact add_le_add (mul_le_mul_of_nonneg_right
      (div_le_self (Real.exp_pos _).le (by norm_num)) measureReal_nonneg)
      (div_le_self (Real.exp_pos _).le (by norm_num))
  refine (le_mul_of_one_le_left ?_ (by norm_num : (1:ℝ) ≤ 7^4)).trans (hf hH)
  have hA := s.pos
  unfold Even.fee
  positivity

theorem spin_excursions_early (q : Plan β) (D : ℕ) :
    ∀ᶠ A in atTop, ∀ {m : Method q.setup} {s : Gauge W φ m B A} {w : Input} {h : s.Room w}
      {θ D₀ : ℝ} (b : FlatBoard h θ D₀) {i : ℕ} (hi : i < b.grid.part.count)
      {X : Column} {H : ℝ} {k : ℕ},
      0 ≤ H → (∀ p : Atom, Capped ((ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime i))))
        256 (fun z => Reading.report (b.front i).positive (b.spinEarlier i X z) p) (A^D*H)) →
      b.SpinAllExcursions hi X H k := by
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(D+15:ℕ)) (β/(4*256))
    (by have := q.beta;positivity)).eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [hh,eventually_ge_atTop (1:ℝ)] with A hA ha m s w h θ D₀ b i hi X H k hH hcost
  intro _t _u _E _ρ ν hν hτ _hcross p
  have hlimit : ν.real Set.univ ≤ Real.exp (-256*(β*A/(4*256))) := by
    rw [show -256*(β*A/(4*256)) = -(β*A/4) by ring]
    exact hτ
  have hc := (hcost p).mono_measure hν
  letI : IsFiniteMeasure ν := isFiniteMeasure_of_le _ hν
  have ht := hc.short Set.univ (K:=β*A/(4*256)) hlimit
  rw [Measure.restrict_univ] at ht
  apply ht.mono
  rw [Real.rpow_natCast,pow_add,show -(β/(4*256))*A = -(β*A/(4*256)) by ring] at hA
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ hH
  rw [Real.rpow_neg s.pos.le,show (15:ℝ) = ((15:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    ←one_div,le_div_iff₀ (pow_pos s.pos _),mul_right_comm]
  exact hA

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
