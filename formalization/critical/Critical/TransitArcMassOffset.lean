import Critical.AlarmBridgeRayRead
import Critical.TransitArcSwitchMoment

noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

variable {u : Space Ω → UnitTorusL2}


open Trajectory.FirstContact LinearFlow
variable {b : Course (Space Ω) m} {n' t η : ℝ} {y z : Contact (Space Ω) β}
local notation "H" => UnitTorusL2


structure MassOffset (a b : Course (Space Ω) m) (d : ℝ) : Prop where
  symbol : a.a = b.a
  time : a.τ ≤ 9*b.τ
  start : ∀ u w, Energy b u 0 w - Energy a u 0 w = d*‖u w‖^2

private theorem start_inner (B s ε c : ℝ) (F : FieldSample) (f : H) :
    (⟪f,(-initialEffectivePotential B s ε (c-1) F) f⟫_ℂ).re =
      (c-1)*‖f‖^2 - (⟪f,torusMultiplication (clampedPotential B s ε F) f⟫_ℂ).re := by
  have he (f g : FieldSample) :
      torusMultiplication (f-g) = torusMultiplication f - torusMultiplication g :=
    map_sub torusMultiplicationCLM f g
  rw [initialEffectivePotential,he,torusMultiplication_const,neg_sub,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
    inner_sub_right,inner_smul_right,Complex.sub_re,Complex.re_ofReal_mul,
    inner_self_eq_norm_sq_to_K]
  simp
  exact .inl (by rw [← Complex.ofReal_pow,Complex.ofReal_re])

theorem mass_offset (s : Gauge W φ m B M) (hx : Trajectory.Body.Safe β J M x)
    {c d : ℝ} (hc : |c| ≤ 2*Real.exp (2*M)) (hd : |d| ≤ 2*Real.exp (2*M)) :
    MassOffset (s.sample (c,x.2)) (s.sample (d,x.2)) (d-c) := by
  have hτ := (Real.exp_pos _).le.trans (actual_schedule s (c,x.2)).bottom
  rw [s.on_ray hx hc] at hτ
  rw [s.on_ray hx hc,s.on_ray hx hd]
  refine ⟨rfl,le_mul_of_one_le_left hτ (by norm_num),?_⟩
  intro u w
  let i := (s.massRay hx).p.i
  let F := Resampling.field φ (Seed.copy W 0) i w
  have he (v : ℝ) : Energy ((s.massRay hx).courseAt v) u 0 w =
      (v-1)*‖u w‖^2 - (⟪u w,torusMultiplication
        (clampedPotential B i.strength i.ε F) (u w)⟫_ℂ).re := start_inner _ _ _ _ F (u w)
  rw [he,he,sub_sub_sub_cancel_right]
  ring

end Critical.Shield.Reset
