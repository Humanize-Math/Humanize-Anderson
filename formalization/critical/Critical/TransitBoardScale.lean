import Critical.TransitFlatBoardLevel
import Critical.TangentDuoIncrement
import Critical.TransitArcMeanRow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitBoardScaleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 710000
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

variable (r : Regime C A θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*A ≤ 64)

local notation "d₁" => b.tape r hg hq

/-- The height uses the grid conditioned on the recorded channels. -/
def recordedHeight (X : Column) (U : ℝ) :=
  ((d₁).rows (d₁).bill).flatHeight (d₁).plan X U

theorem recorded_large (X : Column) (U : ℝ) :
    U + |X.2.1| ≤ b.recordedHeight r hg hq X U := by
  let d := d₁
  have hd : 0 ≤ (d.rows d.bill).D 0 X := ENNReal.toReal_nonneg
  exact le_add_of_nonneg_right (hd.trans
    (((d.rows d.bill).series X).le_largest (Nat.zero_le d.plan.J)))

theorem recorded_depth (X : Column) {U : ℝ} (hu : 0 ≤ U) (i : ℕ) (hi : i ≤ endIndex) :
    (d₁).depth i X ≤ ENNReal.ofReal (b.recordedHeight r hg hq X U) := by
  let d := d₁
  exact (d.measured d.bill X i hi).trans (ENNReal.ofReal_le_ofReal
    (le_add_of_nonneg_left (add_nonneg hu (abs_nonneg _))))

theorem recorded_scale (h₁ : 1 ≤ w.2.1.2.1 * Real.sqrt A) :
    (d₁).plan.R / (d₁).plan.g ≤ A^(3/4:ℝ) := by
  have ha := zero_lt_one.trans_le r.ready.large
  have h₀ : (A^θ)^(1/8:ℝ) ≤ A^(1/4:ℝ) := by
    rw [← Real.rpow_mul ha.le]
    exact Real.rpow_le_rpow_of_exponent_le r.ready.large (by linarith only [r.short])
  change (A^θ)^(1/8:ℝ) / w.2.1.2.1 ≤ _
  rw [div_le_iff₀ hg]
  refine h₀.trans ((le_mul_of_one_le_right (Real.rpow_nonneg ha.le _) h₁).trans_eq ?_)
  rw [Real.sqrt_eq_rpow,mul_comm w.2.1.2.1,← mul_assoc,← Real.rpow_add ha]
  norm_num

theorem recorded_covariance {V H : ℝ} {i : ℕ} {X : Column}
    (hc : 1 ≤ C) (h₁ : 1 ≤ w.2.1.2.1 * Real.sqrt A) (hh : 0 ≤ H)
    (hv : 100*C*V ≤ A^(1/4:ℝ))
    (h₂ : |b.terminalRows.b i X| ≤ V/A*H) :
    (d₁).plan.R * (|((d₁).rows (d₁).bill).b i X|/(d₁).plan.g) ≤ (d₁).plan.slack H := by
  let p := (d₁).plan
  have hp := zero_lt_one.trans_le hc
  have ha := zero_lt_one.trans_le r.ready.large
  have he : A^(3/4:ℝ)*(V/A*H) ≤ H/(100*C) := by
    rw [le_div_iff₀ (by positivity : 0 < 100*C)]
    calc
      _ = A^(3/4:ℝ)*(100*C*V)*H/A := by ring
      _ ≤ A^(3/4:ℝ)*A^(1/4:ℝ)*H/A := by gcongr
      _ = H := by rw [← Real.rpow_add ha]; norm_num; field_simp
  change p.R * (|b.terminalRows.b i X|/p.g) ≤ H/(100*C)
  rw [show p.R * (|b.terminalRows.b i X|/p.g) =
    (p.R / p.g)*|b.terminalRows.b i X| by ring]
  exact (mul_le_mul (b.recorded_scale r hg hq h₁) h₂ (abs_nonneg _)
    (Real.rpow_nonneg ha.le _)).trans he

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem fixed_reading (a g : ℝ) (v : State) :
    fixedColumn a g v = readingVelocity a g (-v) := by
  simp only [fixedColumn,readingVelocity,Prod.fst_neg,Prod.snd_neg,mul_comm]

/-- The paired signal depends only on the shot, independently of the choice of
conditioning used for the noise motion. -/
theorem recorded_increment (i : ℕ) (X : Column) :
    (d₁).increment i X = b.terminalIncrement i X := rfl

theorem recorded_mean {i : ℕ} {X : Column} {H : ℝ}
    (hs : Real.exp (b.grid.atTime i)^2 * |b.terminalIncrement i X 0| ≤
      A^(1/5000:ℝ)*w.2.1.2.1*H)
    (hp : TwoLoop.Return.Difference.Fourth.Estimate (b.terminalIncrement i X)
      (Real.exp (b.grid.atTime (i+1))^2 * (A^(1/5000:ℝ)*w.2.1.2.1*H))) :
    (d₁).MeanStep i X H := ⟨hs,hp⟩

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
