import Critical.AnnulusRateWindow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusEvenSlopeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small

variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "n₀" => (⌊A⌋₊:ℝ)


theorem global_slope (hj : j < s.grid.k) (z : ℕ → Ω) (v : Input) (D : Op)
    (S : Set UnitTorus) (p : H) (hp : ‖p‖ ≤ K) :
    |h.slope j z v D S p| ≤
      2*(K^2/(δ₀)+1)*formPrice τ (δ₀) (q.setup.potential/s.startTime) v D := by
  have ht := s.grid.pos (j+1)
  have hc : 0 < (δ₀) := mul_pos (by norm_num) q.setup.pos
  have hg := h.decision_gap hj z
  let f := (Local.maximizing S p ht hc hg).choose
  have hf : Local.Maximizing (decisionMatrix) (h.layer j z) τ S p f :=
    (Local.maximizing S p ht hc hg).choose_spec
  have hm := div_nonneg q.setup.bound s.startTime_pos.le
  let R := formPrice τ (δ₀) (q.setup.potential/s.startTime) v D
  have hR : 0 ≤ R := formPrice_nonneg ht hc hm _ _
  let Q (n : ℕ) := -(Screen.form (kineticJet v.2.1) (f n) + Local.quad D (f n:H))
  have hr := (h.sensor_relative hj z v D).cauchy ht hc hg hR hf
  rw [sensor_split] at hr
  have h₁ : Tendsto Q atTop (𝓝 (limUnder atTop Q)) := hr.tendsto_limUnder
  let V := Local.value (decisionMatrix) (h.layer j z) τ S p
  have h₂ : V ≤ K^2/(δ₀)*τ := by
    refine (div_le_iff₀ ht).mp ((Local.range S p ht hc hg).2.trans ?_)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hp 2) hc.le
  have h₃ : |limUnder atTop Q| ≤ R*(2*(V+τ)) := by
    refine le_of_tendsto h₁.abs ?_
    filter_upwards [hf.2.eventually (lt_mem_nhds (sub_lt_self V ht))] with n hn
    have hu : Local.close (decisionMatrix) (h.layer j z) τ S p (f n) τ :=
      ⟨hf.1 n,by exact (sub_le_comm.mp (le_of_lt hn))⟩
    have he := h.sensor_relative hj z v D (f n)
    rw [sensor_split] at he
    unfold Q
    rw [abs_neg]
    exact he.trans (mul_le_mul_of_nonneg_left (hu.bounded ht hc hg) hR)
  rw [slope,Local.derivative,dif_pos (And.intro ht (And.intro hc hg)),sensor_split,abs_div,abs_of_pos ht]
  refine (div_le_iff₀ ht).mpr (h₃.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add h₂ le_rfl) (by norm_num)) hR).trans_eq ?_))
  unfold R
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
