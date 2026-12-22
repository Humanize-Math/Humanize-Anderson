import Critical.AnnulusEvenSlope

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusEvenUpdateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot
open scoped ContinuousMap


open VaryMatrix
namespace Room
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "n₀" => (⌊A⌋₊:ℝ)



private theorem rearrange {t δ : ℝ} (ht : 0 < t) (hd : 0 < δ) (M a b : ℝ) :
    8*a*(1+M*(t/δ))+(128*a/t+b)*(t/δ) =
      (8*(a*(δ/t + M)) + 128*(a*(1/t)) + b)*(t/δ) := by
  field_simp
  ring

theorem price_velocity (hj : j < s.grid.k) {v : Input} {D : Op} {η : ℝ}
    (hv : ‖v‖ * s.reserve ≤ η) (hd : ‖D‖ ≤ η) :
    formPrice τ (δ₀) (q.setup.potential/s.startTime) v D ≤ 137*η*(τ/(δ₀)) := by
  have ht := s.grid.pos (j+1)
  have hc : 0 < (δ₀) := mul_pos (by norm_num) q.setup.pos
  have he : ‖kinetic v.2.1‖ ≤ ‖v‖ := (norm_snd_le v.2.1.2).trans
    ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))
  have hu : 1/τ ≤ 1/s.startTime := one_div_le_one_div_of_le s.startTime_pos (s.grid.first _ hj)
  have h₁ : (δ₀)/τ + q.setup.potential/s.startTime ≤ s.reserve := by
    refine (add_le_add ((div_le_div_of_nonneg_right
      (show (δ₀) ≤ 1 by linarith only [q.setup.small]) ht.le).trans hu) le_rfl).trans_eq ?_
    unfold reserve
    ring
  have h₂ : ‖kinetic v.2.1‖ * ((δ₀)/τ + q.setup.potential/s.startTime) ≤ η :=
    (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right he s.reserve_pos.le).trans hv)
  have h₃ : ‖kinetic v.2.1‖ * (1/τ) ≤ η :=
    (mul_le_mul_of_nonneg_left (hu.trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left q.setup.bound) s.startTime_pos.le)) (norm_nonneg _)).trans
        ((mul_le_mul_of_nonneg_right he s.reserve_pos.le).trans hv)
  have e : formPrice τ (δ₀) (q.setup.potential/s.startTime) v D =
      (8*(‖kinetic v.2.1‖*((δ₀)/τ + q.setup.potential/s.startTime)) +
        128*(‖kinetic v.2.1‖*(1/τ)) + ‖D‖)*(τ/(δ₀)) := by
    exact rearrange ht hc _ _ _
  rw [e]
  rw [show 137*η = 8*η+128*η+η by ring]
  exact mul_le_mul_of_nonneg_right (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left h₂ (by norm_num)) (mul_le_mul_of_nonneg_left h₃ (by norm_num))) hd)
      (div_nonneg ht.le hc.le)

def allGain (m : Method q.setup) (K : ℝ) :=
  q.setup.M * (responseGain m * (2*(K^2/(10*q.setup.δ)+1)*137)) / (10*q.setup.δ)

theorem allGain_nn (m : Method q.setup) (K : ℝ) : 0 ≤ allGain m K := by
  have hp := q.setup.pos
  have hh := responseGain_nonneg m
  have hn := q.setup.nonneg
  unfold allGain
  positivity

theorem global_update (hj : j < s.grid.k) (z : ℕ → Ω) {v : Input} {D : Op} {η : ℝ}
    (hp : RateProbes s K) (hv : ‖v‖ * s.reserve ≤ η) (hd : ‖D‖ ≤ η) :
    ‖s.update j (h.maskRate j z v D)‖ ≤ allGain m K * η := by
  have ht := s.grid.pos (j+1)
  have hc : 0 < (δ₀) := mul_pos (by norm_num) q.setup.pos
  have he := (norm_nonneg _).trans hd
  have hu := responseGain_nonneg m
  let L := 2*(K^2/(δ₀)+1)*(137*η*(τ/(δ₀)))
  have hl : 0 ≤ L := by unfold L; positivity
  refine (update_norm s j _ (mul_nonneg hu hl) ?_).trans_eq ?_
  · intro x
    apply h.local_sensor z v D hl
    intro y _
    rw [pi_norm_le_iff_of_nonneg hl]
    intro i
    rw [Real.norm_eq_abs]
    exact (h.global_slope hj z v D _ _ (hp j hj y i)).trans
      (mul_le_mul_of_nonneg_left (price_velocity hj hv hd) (by positivity))
  unfold priceAt L allGain
  field_simp
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
