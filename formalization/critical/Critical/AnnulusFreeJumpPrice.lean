import Critical.AnnulusEvenNumber
import Critical.AnnulusEvenQuote

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sharpAnnulusJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def jumpLimit (N H : ℝ) := N⁻¹*H/8

theorem jumpLimit_le (hN : 1 ≤ N) (hh : 0 ≤ H) : jumpLimit N H ≤ reserve N H := by
  have he : N⁻¹ ≤ N^(1/5000:ℝ)*N^(-1/8:ℝ) := by
    rw [←Real.rpow_add (zero_lt_one.trans_le hN),←Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he hh) (by norm_num : (0:ℝ) ≤ 8)

theorem jump_credit (m : Method q.setup) {H : ℝ} (hh : 0 ≤ H) (hN : 1 ≤ N)
    (hA : N ≤ A) (hb : credit m * (16 * coefficient β) ≤ A) :
    (q.setup.loss.K*A)*(q.setup.M*A^2*(fluctuation m A*(2*((A^32)⁻¹*H)))) ≤
      jumpLimit N H/2 / coefficient β := by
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
  have hr : H/A/8 ≤ jumpLimit N H := by
    unfold jumpLimit
    rw [div_eq_inv_mul H A]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (inv_anti₀ (zero_lt_one.trans_le hN) hA) hh)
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

theorem jump_far {T : ℝ} (hβ : 0 < β)
    (hc : 64*(Reading.pulseCost/β) ≤ A) (hn : 1 ≤ N) (ha : N ≤ A)
    (hh : 0 ≤ H) (ht : T ≤ Real.exp (13*A)*H) :
    (4*(Reading.pulseCost/β))*(Real.exp (-(16:ℝ)*A)*T) ≤ jumpLimit N H/2 := by
  have hn' := zero_lt_one.trans_le hn
  have hh' := Reading.pulseCost_nn
  have he : N ≤ Real.exp (2*A) := by linarith only [Real.add_one_le_exp (2*A),hn,ha]
  have h₁ : 64*(Reading.pulseCost/β) ≤ Real.exp A := by linarith only [hc,Real.add_one_le_exp A]
  have h₂ : Real.exp (-(2*A)) ≤ N⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ hn' he
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le)
    (by positivity)).trans ?_
  unfold jumpLimit
  rw [←mul_assoc (Real.exp _) (Real.exp _),←Real.exp_add]
  have h₄ := mul_le_mul_of_nonneg_right h₁
    (Real.exp_pos (-16*A+13*A)).le
  rw [←Real.exp_add,show A+(-16*A+13*A)= -(2*A) by ring] at h₄
  linarith only [mul_le_mul_of_nonneg_right (h₄.trans h₂) hh]

theorem jump_adjacent {R : ℝ} (hN : 1 ≤ N) (hH : 0 ≤ H) (hR : R ≤ N^(1/100:ℝ)*H) :
    jumpLimit N R ≤ N^(-1/5:ℝ)*H := by
  have hn := zero_lt_one.trans_le hN
  have ht : N⁻¹*N^(1/100:ℝ) ≤ N^(-1/5:ℝ) := by
    rw [←Real.rpow_neg_one,←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  unfold jumpLimit
  have hh := mul_le_mul_of_nonneg_left hR (inv_nonneg.mpr hn.le)
  rw [←mul_assoc] at hh
  linarith only [hh.trans (mul_le_mul_of_nonneg_right ht hH),
    mul_nonneg (Real.rpow_nonneg hn.le (-1/5)) hH]

end Board
end Gauge
end Critical.Shield.Method.Vary
