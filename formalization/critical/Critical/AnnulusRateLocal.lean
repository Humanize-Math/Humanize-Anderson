import Critical.TransitCloudRun
import Critical.AnnulusConstantUse
import Critical.LocalUpperDistance
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusRateLocalInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem stationary_local (hj : j < s.grid.k) (z : ℕ → Ω) (D : Op) (S : Set UnitTorus)
    (p : H) {L : ℝ} (hl : 0 ≤ L) (hp : ‖p‖ ≤ K)
    (hd : ∀ f : UnitTorusDomain, Screen.Supported f S → ‖D (f:H)‖ ≤ L*‖(f:H)‖) :
    |h.slope j z 0 D S p| ≤ (K/(δ₀))^2*(τ)*L := by
  have ht := s.grid.pos (j+1)
  have hc : 0 < (δ₀) := mul_pos (by norm_num) q.setup.pos
  have hg := h.decision_gap hj z
  let f := (Local.maximizing S p ht hc hg).choose
  have hf : Local.Maximizing (decisionMatrix) (h.layer j z) τ S p f :=
    (Local.maximizing S p ht hc hg).choose_spec
  obtain ⟨g,hg',_⟩ := Local.optimizer S p ht hc hg
  have hm := div_nonneg q.setup.bound s.startTime_pos.le
  have hr := (h.sensor_relative hj z 0 D).cauchy ht hc hg (formPrice_nonneg ht hc hm _ _) hf
  rw [sensor_split] at hr
  let Q (n : ℕ) := -(Screen.form (kineticJet 0) (f n) + Local.quad D (f n:H))
  have h₁ : Tendsto Q atTop (𝓝 (limUnder atTop Q)) := hr.tendsto_limUnder
  have h₂ : |limUnder atTop Q| ≤ L * ‖g‖^2 := by
    refine le_of_tendsto_of_tendsto h₁.abs
      (((hg'.limit ht hc hg hf).norm.pow 2).const_mul L) (.of_forall fun n => ?_)
    simp only [Q,sensor_zero,zero_add,abs_neg,Local.quad]
    rw [sq,← mul_assoc]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hd _ (hf.1 n)) (norm_nonneg _)))
  have h₃ := (hg'.norm_le ht hc hg).trans
    (mul_le_mul_of_nonneg_left hp (div_nonneg ht.le hc.le))
  rw [slope,Local.derivative,dif_pos (And.intro ht (And.intro hc hg)),sensor_split,abs_div,abs_of_pos ht]
  refine (div_le_div_of_nonneg_right (h₂.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) h₃ 2) hl)) ht.le).trans_eq ?_
  field_simp
  ring

def cellGain (m : Method q.setup) (K : ℝ) :=
  responseGain m * (K/(10*q.setup.δ))^2

theorem cellGain_nonneg (m : Method q.setup) (K : ℝ) : 0 ≤ cellGain m K :=
  mul_nonneg (responseGain_nonneg m) (sq_nonneg _)

theorem stationary_mask (hj : j < s.grid.k) (z : ℕ → Ω) (D : Op) (x : UnitTorus)
    {L : ℝ} (hl : 0 ≤ L)
    (hp : ∀ y i, ‖(m.probes (Real.sqrt τ)).p i y‖ ≤ K)
    (hd : ∀ y, dist y x ≤ Real.sqrt τ → ∀ f : UnitTorusDomain,
      Screen.Supported f (testing (m.C*(n₀)*Real.sqrt τ) y) → ‖D (f:H)‖ ≤ L*‖(f:H)‖) :
    |h.maskRate j z 0 D x|/τ ≤ cellGain m K * L := by
  have ht := s.grid.pos (j+1)
  have h₁ : 0 ≤ (K/(δ₀))^2*τ*L := by positivity
  rw [div_le_iff₀ ht,cellGain,show responseGain m*(K/(δ₀))^2*L*τ =
    responseGain m*((K/(δ₀))^2*τ*L) by ring]
  apply h.local_sensor z 0 D h₁
  intro y hy
  rw [pi_norm_le_iff_of_nonneg h₁]
  intro i
  rw [Real.norm_eq_abs]
  exact h.stationary_local hj z D _ _ hl (hp y i) (hd y hy)

end Room
end Gauge
end Critical.Shield.Method.Vary
