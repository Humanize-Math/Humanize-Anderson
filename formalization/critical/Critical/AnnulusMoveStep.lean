import Critical.AnnulusReadStep

/-! A scale-free factor for the mask variation after one insertion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularMoveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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

namespace Room

variable (h : s.Room w)
local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.Leg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
namespace Leg


theorem compare (h : s.Room w) (j : ℕ) (u z : ℕ → Ω) :
    ‖h.mask j u - fixed h j u z‖ ≤ jitterRate*‖auxiliary s j u - auxiliary s j z‖ := by
  let L := switch_exists.choose
  have hl : 0 ≤ L := switch_exists.choose_spec.1.le
  have hs : Switch L := switch_exists.choose_spec.2
  have hk := jitter_control.choose_spec.1
  have hm := jitter_nonneg
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  let b := m.d.spread (Real.sqrt_pos.mpr (s.grid.pos (j+1))) (h.output j u)
  rw [h.mask_eq,ContinuousMap.sub_apply,Real.norm_eq_abs]
  change |ψ (b x + j₀ (auxiliary s j u x)) - ψ (b x + j₀ (auxiliary s j z x))| ≤ _
  rw [ψ,ψ]
  refine (hs _ _).trans ?_
  rw [sub_sub_sub_cancel_right,← mul_sub,add_sub_add_left_eq_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : |auxiliary s j u x - auxiliary s j z x| ≤ ‖auxiliary s j u - auxiliary s j z‖ :=
    (Real.norm_eq_abs _).ge.trans ((auxiliary s j u - auxiliary s j z).norm_coe_le_norm _)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((jitter_control.choose_spec.2 _ _).trans
      (mul_le_mul_of_nonneg_left he hk)) (by norm_num : (0:ℝ) ≤ 2)) hl).trans_eq ?_
  unfold L jitterRate
  ring

include l hj in
theorem mask_deriv (hs : h.Clean j z)
    (hu : Tendsto (fun n => (θ n)⁻¹ • (auxiliary s j (a n) - auxiliary s j z)) atTop (𝓝 0)) :
    Tendsto (fun n => (θ n)⁻¹ • (h.mask j (a n)-h.mask j z)) atTop (𝓝 (h.maskRate j z 0 D)) := by
  have he : Tendsto (fun n => (θ n)⁻¹ • (h.mask j (a n)-fixed h j (a n) z)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have ht := hu.norm.const_mul jitterRate
    rw [norm_zero,mul_zero] at ht
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht
    filter_upwards with n
    rw [norm_smul ((θ n)⁻¹) (h.mask j (a n)-fixed h j (a n) z),
      norm_smul ((θ n)⁻¹) (auxiliary s j (a n)-auxiliary s j z),mul_left_comm jitterRate]
    exact mul_le_mul_of_nonneg_left (compare h j (a n) z) (norm_nonneg _)
  have hc := he.add (l.fixed_chord hj hs).vel
  rw [zero_add] at hc
  refine hc.congr fun n => ?_
  rw [← smul_add,sub_add_sub_cancel,h.mask_eq j z]
  rfl

include l hj in
theorem next {V : Operator} (r : h.Leg (j+1) z θ a V) (hs : h.Clean j z)
    (hu : Tendsto (fun n => (θ n)⁻¹ • (auxiliary s j (a n) - auxiliary s j z)) atTop (𝓝 0)) :
    V = D + s.update j (h.maskRate j z 0 D) := by
  have hh := ((s.update j).continuous.tendsto _).comp (l.mask_deriv hj hs hu)
  apply r.slope.unique
  intro x y
  have hc : Continuous (fun A : Operator => ⟪A x,y⟫_ℂ) :=
    (continuous_id.clm_apply continuous_const).inner continuous_const
  have hv := (l.slope x y).add ((hc.tendsto _).comp hh)
  rw [ContinuousLinearMap.add_apply,inner_add_left]
  refine hv.congr fun n => ?_
  dsimp only
  rw [h.evolve j (a n),h.evolve j z,add_sub_add_comm,smul_add,
    ContinuousLinearMap.add_apply,inner_add_left]
  simp only [Function.comp_apply,map_smul,map_sub,Nat.add_sub_cancel]

end Leg
end Room
end Gauge
end Critical.Shield.Method.Vary
