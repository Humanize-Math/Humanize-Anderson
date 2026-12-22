import Critical.TransitPointReplay

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitPointWarmInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def Prefilter (hτ : 0 < τ) (M E : ℝ) (f : UnitTorusL2) : Prop :=
  ∃ u : UnitTorusL2, ‖u‖ ≤ M ∧ ‖f - torusFourierHeat τ hτ.le u‖ ≤ E

theorem Prefilter.bound {hτ : 0 < τ} (hu : Prefilter hτ M E f) (hv : Prefilter hτ M E g)
    (T : UnitTorusOperator) :
    ‖⟪f,T g⟫_ℂ‖ ≤ (Real.sqrt (energy hτ T) * M^2 + ‖T‖ * (E*(2*M+E))) := by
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
  have hs : ‖⟪H u, T (H v)⟫_ℂ‖ ≤ Real.sqrt (energy hτ T) * M^2 := by
    have hh : ‖H (T (H v))‖ ≤ Real.sqrt (energy hτ T) * ‖v‖ := by
      apply le_of_sq_le_sq _ (by positivity)
      have hd : 0 ≤ energy hτ T := integral_nonneg (fun _ => sq_nonneg _)
      rw [mul_pow,Real.sq_sqrt hd]
      exact action hτ T v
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

def leg (hτ : 0 < τ) (M E F : ℝ) (x : UnitTorus) : Prop :=
  let f := physicalHeatVector (L := 1) (warm_pos a.positive) x
  Prefilter hτ M E (returned a b z f) ∧ ‖a.G z f‖ ≤ F

theorem kernel_restart (he : a.b.ref.D = b.b.ref.D)
    {hτ : 0 < τ} (h : ∀ x, leg a b z hτ M E F x)
    (v : State) (V U : UnitTorusOperator) (x : UnitTorus × UnitTorus) :
    let T := sandwich b z v U
    a.base^2 * ‖physicalHeatSmoothedKernel (warm_pos a.positive) (sandwich a z v V) x‖ ≤
      b.base^2 * (Real.sqrt (energy hτ T) * M^2 + ‖T‖ * (E*(2*M+E))) + ‖V-U‖ * F^2 := by
  intro T
  have hh := h x.1
  have hk := h x.2
  let H := physicalHeatVector (L := 1) (warm_pos a.positive)
  have hr := congrArg norm (restart a b z he v V U (H x.1) (H x.2))
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hr
  refine hr.le.trans ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hh.1.bound hk.1 T) (sq_nonneg _)
  · refine (norm_inner_le_norm _ _).trans ?_
    have hp := ((V-U).le_opNorm _).trans (mul_le_mul_of_nonneg_left hk.2 (norm_nonneg _))
    exact (mul_le_mul hh.2 hp (norm_nonneg _) ((norm_nonneg _).trans hh.2)).trans_eq (by ring)

end Gauge.Shot
end Critical.Shield.Method.Vary
