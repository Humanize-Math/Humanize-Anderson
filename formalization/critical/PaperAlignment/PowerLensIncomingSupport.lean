import PaperAlignment.PowerLensTransportRaw
import PaperAlignment.EarlierTrialResult
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcLensIncomingSupportFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1000000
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


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

open Shot
open scoped ProbabilityTheory

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem prefix_internal_report {t : ℝ} (ht : 0 < t) (T : UnitTorusOperator) (p : PT) :
    Reading.shortReport ht (by norm_num : (0:ℝ) < 1/16) T p = Reading.report ht T p := by
  unfold Reading.shortReport Reading.report
  simp only [one_div,inv_mul_eq_div]

theorem internal_source (hj : j < endIndex) (X : TangentV) (p : PT) :
    d.shortEntry (by norm_num : (0:ℝ) < 1/16) hj X p = d.sourceEntry hj X p := by
  funext z
  exact prefix_internal_report _ _ _

theorem internal_row (hj : j < endIndex) (X : TangentV) (p : PT) :
    let e := s.scheduled d.fit d.small hj.le
    d.shortEntry (by norm_num : (0:ℝ) < 1/16) hj X p =
      d.rowEntry hj.le X e.bound e.arc p := by
  intro e
  rw [d.short_entry_scheduled]
  funext z
  exact prefix_internal_report _ _ _

theorem internal_price {K₁ : ℝ} {a : ℕ} (hj : j < endIndex) (X : TangentV)
    (hn : 2 ≤ N) (hN : 100 ≤ Real.log N) (hK : 2 ≤ K₁) (hH : 0 ≤ H)
    (hp : d.JumpPaper (s.scheduled d.fit d.small hj.le) X j a H K₁ c) :
    d.PrefixRawIncoming (by norm_num : (0:ℝ) < 1/16) hj X (2*(a:ℝ)+2) c K₁
      (d.paperMajor X H j) H := by
  let Q := d.paperMajor X H j
  let D := 2*(a:ℝ)+2
  have ha := s.pos
  have h₀' := zero_lt_one.trans d.fit.positive
  have hQ : 0 ≤ Q := (d.charge_nn hj.le X).trans (d.charge_le_paperMajor hj.le X hH)
  have he : Real.exp (-(K₁+2)*A)*H ≤ Q :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith only [hK,ha])) hH).trans
      (d.floor_le_paperMajor hj.le X hH hN)
  have he' : Real.exp (-(K₁+2)*A)*H ≤ Real.exp (-K₁*N)*H :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by nlinarith only [hK,ha,d.fit.low,h₀'])) hH
  have hprice : A^a + 1 ≤ N^D := by
    have hu := prefix_power_le a hn ha.le d.fit.high
    have h₁ := Real.one_le_rpow d.fit.positive.le (by positivity : 0 ≤ 2*(a:ℝ)+1)
    rw [show D = 2*(a:ℝ)+1+1 by unfold D;ring,Real.rpow_add h₀',Real.rpow_one]
    linarith only [mul_le_mul_of_nonneg_left hn (zero_le_one.trans h₁),hu,h₁]
  intro p V
  have hv := hp le_rfl (Nat.le_succ _) hj.le p
  dsimp only at hv
  rw [←d.internal_row hj X p,Real.exp_log (d.fit.pos hj.le)] at hv
  constructor
  · have hs := (hv 0 le_rfl).1 (by rw [zero_mul]; exact dist_nonneg)
    refine hs.mono ?_
    rw [mul_zero,neg_zero,Real.exp_zero,one_mul]
    refine (add_le_add le_rfl he).trans ?_
    simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hprice hQ
  intro u hu S
  have hD : 1 ≤ D := by unfold D; linarith only [Nat.cast_nonneg (α:=ℝ) a]
  have hcost : A^a ≤ D*N^D := ((le_add_of_nonneg_right zero_le_one).trans hprice).trans
    (le_mul_of_one_le_left (by positivity) hD)
  have hc : A^a*(Real.exp (-(c*u))*Q) + Real.exp (-(K₁+2)*A)*H ≤ S := by
    unfold S
    rw [neg_mul c,← mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcost (Real.exp_pos _).le) hQ) he'
  obtain ⟨hf,hh⟩ := hv u hu.le
  exact ⟨fun hd => (hf hd.le).mono hc,fun _ => (hh _ (by simp)).mono hc⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
