import Critical.AnnulusBallMiddle

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusBallKineticInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




theorem kinetic_velocity (hj : j < s.grid.k) {v : Input} {D : Op} {η : ℝ}
    (hv : ‖kinetic v.2.1‖ * s.reserve ≤ η) (hd : ‖D‖ ≤ η) :
    formPrice τ (δ₀) (q.setup.potential/s.startTime) v D ≤ 137*η*(τ/(δ₀)) := by
  let v' : Input := (0,(0,0,v.2.1.2.2),0)
  have he : ‖v'‖ = ‖kinetic v.2.1‖ := by
    change ‖v'‖ = ‖v.2.1.2.2‖
    simp [v',Prod.norm_def]
  exact price_velocity (v:=v') hj (by rw [he];exact hv) hd


theorem kinetic_sensor (hj : j < s.grid.k) (z : ℕ → Ω) {v : Input} {D : Op} {η : ℝ}
    (hp : RateProbes s K) (hv : ‖kinetic v.2.1‖ * s.reserve ≤ η) (hd : ‖D‖ ≤ η)
    (x : UnitTorus) :
    ‖h.vectorRate j z v D x‖ ≤ Board.sensorCost q K * τ * η := by
  have ht := s.grid.pos (j+1)
  have hc : 0 < (δ₀) := mul_pos (by norm_num) q.setup.pos
  have he := (norm_nonneg _).trans hd
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg
    (Board.sensorCost_nn _ _) ht.le) he)]
  intro i
  rw [Real.norm_eq_abs]
  exact ((h.global_slope hj z v D _ _ (hp j hj x i)).trans
    (mul_le_mul_of_nonneg_left (kinetic_velocity hj hv hd) (by positivity))).trans_eq
      (by unfold Board.sensorCost;ring)

theorem kinetic_update (hj : j < s.grid.k) (z : ℕ → Ω) {v : Input} {D : Op} {η : ℝ}
    (hp : RateProbes s K) (hv : ‖kinetic v.2.1‖ * s.reserve ≤ η) (hd : ‖D‖ ≤ η) :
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
      (mul_le_mul_of_nonneg_left (kinetic_velocity hj hv hd) (by positivity))
  unfold priceAt L allGain
  field_simp
  ring

theorem kinetic_jet (hj : j ≤ s.grid.k) (z : ℕ → Ω) (v : Input) (hp : RateProbes s K) :
    ‖h.jet v s.surface j z‖ ≤ (1+allGain m K)^j *
      (‖kinetic v.2.1‖ * s.reserve + ‖h.initialJet v s.surface z‖) := by
  induction j with
  | zero =>
    rw [pow_zero,one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) s.reserve_pos.le)
  | succ j ih =>
    let U := ‖kinetic v.2.1‖ * s.reserve + ‖h.initialJet v s.surface z‖
    have hh := allGain_nn m K
    have hu : ‖kinetic v.2.1‖ * s.reserve ≤ U := le_add_of_nonneg_right (norm_nonneg _)
    have h₀ : 0 ≤ U := (mul_nonneg (norm_nonneg _) s.reserve_pos.le).trans hu
    have hv : ‖kinetic v.2.1‖ * s.reserve ≤ (1+allGain m K)^j*U :=
      hu.trans (le_mul_of_one_le_left h₀ (one_le_pow₀ (le_add_of_nonneg_right hh)))
    have hd := ih (Nat.le_of_succ_le hj)
    change ‖h.jet v s.surface j z + s.update j (h.maskRate j z v (h.jet v s.surface j z))‖ ≤ _
    refine ((norm_add_le _ _).trans (add_le_add hd (h.kinetic_update hj z hp hv hd))).trans_eq ?_
    unfold U
    ring

end Room
end Gauge
end Critical.Shield.Method.Vary

