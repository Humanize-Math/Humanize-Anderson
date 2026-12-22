import Critical.AnnulusEvenMask

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularEvenNumberFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 120000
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


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

def credit (m : Method q.setup) :=
  q.setup.loss.K*q.setup.M*(responseGain m*m.d.squareConstant*6^4)*2

theorem credit_limit (m : Method q.setup) {H : ℝ} (hh : 0 ≤ H) (hN : 1 ≤ N)
    (hA : N ≤ A) (hb : credit m * (16 * coefficient β) ≤ A) :
    (q.setup.loss.K*A)*(q.setup.M*A^2*(fluctuation m A*(2*((A^32)⁻¹*H)))) ≤
      reserve N H/2 / coefficient β := by
  have ha := hN.trans hA
  have ht := zero_lt_one.trans_le ha
  have hc := coefficient_pos q.beta
  have hl := q.setup.loss.pos
  have hm := q.setup.nonneg
  have hv := responseGain_nonneg m
  have hs := m.d.squareConstant_nonneg
  have h₁ : fluctuation m A ≤ responseGain m*m.d.squareConstant*6^4*A^16 := by
    unfold fluctuation
    have hu := pow_le_pow_left₀ (by positivity)
      (by linarith only [one_le_pow₀ (n:=4) ha] : 2*(A^4+2) ≤ 6*A^4) 4
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring)
  have he : N⁻¹ ≤ N^(1/5000:ℝ)*N^(-1/8:ℝ) := by
    rw [←Real.rpow_add (zero_lt_one.trans_le hN),←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  have hr : H/A/8 ≤ reserve N H := by
    unfold reserve
    rw [div_eq_inv_mul H A]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((inv_anti₀ (zero_lt_one.trans_le hN) hA).trans he) hh)
        (by norm_num)
  refine le_trans (b:=H/A/8/2/coefficient β) ?_
    (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hr (by norm_num)) hc.le)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₁ (by positivity)) (by positivity))
      (by positivity)).trans ?_
  have hi : credit m * (16 * coefficient β) ≤ A^12 := hb.trans (le_self_pow₀ ha (by decide))
  rw [le_div_iff₀ hc]
  refine le_trans (b:=credit m * (16 * coefficient β) * (H/(16*A^13)))
    (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hi (by positivity)).trans_eq ?_)
  · unfold credit
    field_simp
    ring
  field_simp
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary

