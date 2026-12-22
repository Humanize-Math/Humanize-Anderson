import Critical.TransitFineSampling

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFineSameInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot

namespace Slice
variable {Y : Type} [MeasurableSpace Y] {δ τ σ : ℝ} (a b : Contact Y δ) (z : Y)

private theorem operator_test {T : UnitTorusOperator} {D : ℝ} (hd : 0 ≤ D)
    (ht : ∀ f g : UnitTorusL2, ‖f‖ = 1 → ‖g‖ = 1 → ‖⟪f,T g⟫_ℂ‖ ≤ D) :
    ‖T‖ ≤ D := by
  rw [← show ‖T.restrictScalars ℝ‖ = ‖T‖ from T.norm_restrictScalars]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hd
  intro g hg
  change ‖T g‖ ≤ D
  by_cases hh : T g = 0
  · simpa only [hh,norm_zero] using hd
  have he := norm_pos_iff.mpr hh
  let c := (‖T g‖:ℂ)⁻¹
  have hc : ‖c‖ = ‖T g‖⁻¹ := by unfold c; rw [norm_inv,Complex.norm_real,
    Real.norm_of_nonneg he.le]
  have hv := ht (c • T g) g (by rw [norm_smul,hc,inv_mul_cancel₀ he.ne']) hg
  rw [inner_smul_left,norm_mul,RCLike.norm_conj,hc,inner_self_eq_norm_sq_to_K,
    norm_pow,RCLike.norm_ofReal,abs_of_nonneg he.le,
    pow_two,inv_mul_cancel_left₀ he.ne'] at hv
  exact hv

private theorem restart_size (hs : a.S ≤ 2*b.S) :
    prepSize a b 0 1 ≤ 1 + 6/δ := by
  have h₁ := a.positive
  have h₂ := b.positive
  have hd := a.pos
  unfold prepSize columnSize
  rw [zero_add,mul_one]
  refine add_le_add le_rfl ?_
  rw [show (2/a.S+2/b.S)*(a.S/δ) = ((2*b.S+2*a.S)/b.S)/δ by field_simp;ring]
  exact div_le_div_of_nonneg_right ((div_le_iff₀ h₂).mpr (by linarith only [hs])) hd.le

theorem same_stage {ht : 0 < τ} {hu : 0 < σ} (he : a.b = b.b)
    (hs : b.S ≤ a.S) (hs' : a.S ≤ 2*b.S) (hf : τ ≤ b.S/16) (ho : τ ≤ σ)
    (v : State) (V : UnitTorusOperator) :
    ‖smoothCell hu (sandwich a z v V)‖ ≤
      Real.sqrt (Shot.energy ht (sandwich b z v V)) * (1+6/δ)^2 := by
  let H := torusFourierHeat (L:=1) σ hu.le
  have hg (f : UnitTorusL2) (hh : ‖f‖ = 1) :
      Prefilter ht (1+6/δ) 0 (returned a b z (H f)) := by
    have hr : Warms ht 0 (0*0) (a.b.V z - b.b.V z) := by
      intro g F _
      refine ⟨0,by simp,?_⟩
      simp only [he,sub_self,ContinuousLinearMap.zero_apply,map_zero,norm_zero,zero_mul,le_refl]
    have hm := heat_prefilter ht hu ho f
    rw [hh] at hm
    exact (filtered_input a b z (hf.trans (by linarith only [hs])) hf hr
      zero_le_one le_rfl hm).mono (restart_size a b hs') (zero_mul _).le
  apply operator_test (by positivity)
  intro f g h₁ h₂
  change ‖⟪f,H (sandwich a z v V (H g))⟫_ℂ‖ ≤ _
  rw [show ⟪f,H (sandwich a z v V (H g))⟫_ℂ =
      ⟪H f,sandwich a z v V (H g)⟫_ℂ from (torusFourierHeat_inner_symmetric _ _ _).symm]
  have h₃ := congrArg norm (restart a b z (congrArg (fun u => u.ref.D) he) v V V (H f) (H g))
  rw [sub_self,ContinuousLinearMap.zero_apply,inner_zero_right,sub_zero,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)] at h₃
  have hc : b.base ≤ a.base := by
    rw [a.base_eq,b.base_eq]
    exact sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hs)) 1
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos a.base_pos)
  rw [h₃]
  refine mul_le_mul (pow_le_pow_left₀ b.base_pos.le hc 2) ?_ (norm_nonneg _) (sq_nonneg _)
  simpa only [zero_mul,mul_zero,add_zero] using (hg f h₁).bound (hg g h₂) (sandwich b z v V)

end Slice

end Gauge
end Critical.Shield.Method.Vary
