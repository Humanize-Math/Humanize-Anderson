import Critical.TransitHeatAction

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatPairInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge.Shot
namespace Backheat
open Finset

variable {τ R M E : ℝ} {c : UnitTorus} {f g : UnitTorusL2}

theorem Tight.bound {hτ : 0 < τ} (hu : Tight hτ c R M E f) (hv : Tight hτ c R M E g)
    (hR : 0 < R) (T : UnitTorusOperator) :
    ‖⟪f,T g⟫_ℂ‖ ≤ (Real.sqrt (localEnergy hτ T c R) * M^2 + ‖T‖ * (E*(2*M+E))) := by
  let H := torusFourierHeat (L := 1) τ hτ.le
  obtain ⟨u,hcu,hu,hu'⟩ := hu
  obtain ⟨v,hcv,hv,hv'⟩ := hv
  have hm := (norm_nonneg _).trans hu
  have he := (norm_nonneg _).trans hu'
  have hz (x : UnitTorusL2) (hx : ‖x‖ ≤ M) : ‖H x‖ ≤ M :=
    (H.le_opNorm x).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (torusFourierHeat_norm_le _ _)).trans hx)
  have hg : ‖g‖ ≤ E+M := by
    simpa only [sub_add_cancel] using
      (norm_add_le (g - H v) (H v)).trans (add_le_add hv' (hz v hv))
  have hs : ‖⟪H u, T (H v)⟫_ℂ‖ ≤ Real.sqrt (localEnergy hτ T c R) * M^2 := by
    have h₂ : R < 2*R := by linarith
    have hu₀ := hcu.annihilate (hR.trans h₂) h₂
    have hv₀ := hcv.annihilate (hR.trans h₂) h₂
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,sub_eq_zero] at hu₀ hv₀
    have hh : ‖LocalAverage.restrict c (2*R) (H (T (H v)))‖ ≤ Real.sqrt (localEnergy hτ T c R) * ‖v‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      have hd : 0 ≤ localEnergy hτ T c R := local_nonneg _ _ _ _
      rw [mul_pow,Real.sq_sqrt hd]
      have hs' := local_action hτ T c R v
      rw [← hv₀] at hs'
      exact hs'
    unfold H
    rw [torusFourierHeat_inner_symmetric,
      show ⟪u,_⟫_ℂ = ⟪u,LocalAverage.restrict c (2*R) (H (T (H v)))⟫_ℂ from
        ((restriction_pair _ _ _ _).trans (by rw [← hu₀])).symm]
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_mul hu (hh.trans (mul_le_mul_of_nonneg_left hv (by positivity)))
        (norm_nonneg _) hm).trans_eq (by ring))
  have h₁ := (norm_inner_le_norm (𝕜 := ℂ) (f - H u) (T g)).trans
    (mul_le_mul hu' ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hg
      (norm_nonneg _))) (norm_nonneg _) he)
  have h₂ := (norm_inner_le_norm (𝕜 := ℂ) (H u) (T (g - H v))).trans
    (mul_le_mul (hz _ hu) ((T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv'
      (norm_nonneg _))) (norm_nonneg _) hm)
  rw [show ⟪f,T g⟫_ℂ = ⟪H u,T (H v)⟫_ℂ + (⟪f-H u,T g⟫_ℂ + ⟪H u,T (g - H v)⟫_ℂ) by
    rw [inner_sub_left,map_sub,inner_sub_right]; abel]
  exact ((norm_add_le _ _).trans (add_le_add hs
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)))).trans_eq (by ring)

end Backheat
end Gauge.Shot
end Critical.Shield.Method.Vary
