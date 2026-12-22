import Critical.TransitFineLegs

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFineEnergyInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


variable {τ M E F : ℝ} {f g : UnitTorusL2}

def smoothCell (ht : 0 < τ) (T : UnitTorusOperator) : UnitTorusOperator :=
  let H := torusFourierHeat (L := 1) τ ht.le
  H * (T * H)

theorem Prefilter.heated {hτ : 0 < τ} (hu : Prefilter hτ M E f) (hv : Prefilter hτ M E g)
    (T : UnitTorusOperator) :
    ‖⟪f,T g⟫_ℂ‖ ≤ (‖smoothCell hτ T‖ * M^2 + ‖T‖ * (E*(2*M+E))) := by
  let H := torusFourierHeat (L := 1) τ hτ.le
  obtain ⟨u,hu,hu'⟩ := hu
  obtain ⟨v,hv,hv'⟩ := hv
  have hm := (norm_nonneg _).trans hu
  have he := (norm_nonneg _).trans hu'
  have hz (x : UnitTorusL2) (hx : ‖x‖ ≤ M) : ‖H x‖ ≤ M :=
    (H.le_opNorm x).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (torusFourierHeat_norm_le _ _)).trans hx)
  have hg : ‖g‖ ≤ E+M := by
    simpa only [sub_add_cancel] using
      (norm_add_le (g - H v) (H v)).trans (add_le_add hv' (hz v hv))
  have hs : ‖⟪H u, T (H v)⟫_ℂ‖ ≤ ‖smoothCell hτ T‖ * M^2 := by
    have hh : ‖H (T (H v))‖ ≤ ‖smoothCell hτ T‖ * ‖v‖ := by
      exact (smoothCell hτ T).le_opNorm v
    unfold H
    rw [torusFourierHeat_inner_symmetric]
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


theorem warm_form (he : a.b.ref.D = b.b.ref.D) (hb : b.S ≤ a.S)
    {hτ : 0 < τ} (h : Prefilter hτ M (E*M) (returned a b z f))
    (hM : 0 ≤ M) (hE : 0 ≤ E) (he₁ : E ≤ 1) (v : State) (V : UnitTorusOperator) :
    let T := sandwich b z v V
    |a.base^2*(⟪sandwich a z v V f,f⟫_ℂ).re/a.S| ≤
      M^2 * (b.S * (‖smoothCell hτ T‖ + 3*E*‖T‖)) := by
  intro T
  have ha := a.positive
  have hs := b.positive
  have hr := congrArg norm (restart a b z he v V V f f)
  rw [sub_self,ContinuousLinearMap.zero_apply,inner_zero_right,sub_zero,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hr
  have hu : b.base^2 ≤ a.S*b.S := by
    have hh : b.base ≤ b.S := by
      rw [b.base_eq]
      linarith only [Real.add_one_le_exp (-b.S)]
    rw [sq]
    exact mul_le_mul (hh.trans hb) hh b.base_pos.le ha.le
  have hd : E*M*(2*M+E*M) ≤ 3*E*M^2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_of_le_one_left hM he₁)) (mul_nonneg hE hM)) ?_
    exact le_of_eq (by ring)
  rw [abs_div,abs_of_pos ha,abs_mul,abs_of_nonneg (sq_nonneg _),div_le_iff₀ ha]
  refine (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (sq_nonneg _)).trans ?_
  rw [norm_inner_symm,hr]
  refine (mul_le_mul hu ((h.heated h T).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hd (norm_nonneg _)))) (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

end Gauge.Shot
end Critical.Shield.Method.Vary
