import Critical.TransitFrozenUse
import Critical.TransitFrozenSensor
import Critical.AnnulusBallShort

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFrozenShortInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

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


namespace Room
open Shot VaryMatrix
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "Op" => UnitTorusOperator

/-- A deterministic bound on a frozen trajectory up to an arbitrary index.
There is no contribution from differentiating the mask's decision symbol. -/
theorem frozen_kinetic_jet (hj : j ≤ s.grid.k) (z : ℕ → Ω) (v : Input) (hp : RateProbes s K)
    (V : ℕ → Op) (hc : h.FrozenFollows z v V 0 j) :
    ‖V j‖ ≤ (1+allGain m K)^j *
      (‖kinetic v.2.1‖ * s.reserve + ‖V 0‖) := by
  induction j with
  | zero =>
    rw [pow_zero,one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) s.reserve_pos.le)
  | succ j ih =>
    let U := ‖kinetic v.2.1‖ * s.reserve + ‖V 0‖
    have hh := allGain_nn m K
    have hu : ‖kinetic v.2.1‖ * s.reserve ≤ U := le_add_of_nonneg_right (norm_nonneg _)
    have h₀ : 0 ≤ U := (mul_nonneg (norm_nonneg _) s.reserve_pos.le).trans hu
    have hv : ‖kinetic v.2.1‖ * s.reserve ≤ (1+allGain m K)^j*U :=
      hu.trans (le_mul_of_one_le_left h₀ (one_le_pow₀ (le_add_of_nonneg_right hh)))
    have hd := ih (Nat.le_of_succ_le hj) (fun l hl =>
      hc l (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hl).1,
        (Finset.mem_Ico.mp hl).2.trans (Nat.lt_succ_self j)⟩))
    rw [hc j (Finset.mem_Ico.mpr ⟨Nat.zero_le _,Nat.lt_succ_self _⟩)]
    refine ((norm_add_le _ _).trans (add_le_add hd (h.frozen_kinetic_update hj z hp hv hd))).trans_eq ?_
    unfold U
    ring

theorem frozen_short_sensor (hj : j < s.grid.k) (hp : RateProbes s K)
    (hg : ‖w.2.1.2.1‖ ≤ 1) (z : ℕ → Ω) (v : Input) (V : ℕ → Op)
    (he : V 0 = h.initialJet v s.surface z) (hc : h.FrozenFollows z v V 0 j)
    (U : Op) {c : ℝ} (hC : 0 ≤ c) (x : UnitTorus) :
    c * ‖h.frozenVectorRate j z v (V j + U) x‖ ≤ Board.sensorCost q K*τ*
      ((1+allGain m K)^j*(c*shortSize s v)*h.width z + ‖c • U‖) := by
  let Y := (1+allGain m K)^j*(shortSize s v*h.width z)
  have hs := h.initial_short hg v z
  have hm := allGain_nn m K
  have hw := h.width_nn z
  have hv := shortSize_nn s v
  have hy : shortSize s v*h.width z ≤ Y := le_mul_of_one_le_left
    (mul_nonneg hv hw) (one_le_pow₀ (le_add_of_nonneg_right hm))
  have h₁ : ‖kinetic v.2.1‖ * s.reserve ≤ Y + ‖U‖ :=
    (le_add_of_nonneg_right (norm_nonneg _)).trans (hs.trans (hy.trans
      (le_add_of_nonneg_right (norm_nonneg _))))
  have hjet := h.frozen_kinetic_jet hj.le z v hp V hc
  rw [he] at hjet
  have h₂ : ‖V j + U‖ ≤ Y + ‖U‖ := (norm_add_le _ _).trans (add_le_add
    (hjet.trans (mul_le_mul_of_nonneg_left hs (by positivity))) le_rfl)
  refine (mul_le_mul_of_nonneg_left (h.frozen_kinetic_sensor hj z hp h₁ h₂ x) hC).trans_eq ?_
  rw [_root_.norm_smul c U,Real.norm_of_nonneg hC]
  unfold Y
  ring

/-- Cost of the part of the Gaussian motion added after a pause. -/
theorem frozen_recent (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input)
    (U V : Op) (x : UnitTorus) :
    ‖h.frozenVectorRate j z v U x‖ ≤ ‖h.frozenVectorRate j z v V x‖ +
      ‖h.frozenVectorRate j z 0 (U-V) x‖ := by
  have he : h.frozenVectorRate j z v U x = h.frozenVectorRate j z v V x +
      h.frozenVectorRate j z 0 (U-V) x := by
    conv => lhs; rw [show U = V + (U-V) by abel]
    exact funext fun _ => h.frozen_slope_add hj z v V (U-V) _ _
  rw [he]
  exact norm_add_le _ _

end Room

end Gauge
end Critical.Shield.Method.Vary
