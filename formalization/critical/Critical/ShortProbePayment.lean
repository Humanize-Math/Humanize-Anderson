import Critical.ShortProbeGain

/-! Payment of two localized Gaussian rows by an iterated integral
against the ordinary smoothed kernel. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

namespace Probe
open Shield.Alarm.Mass
open Shield.Alarm.OffBall

local notation "μ₀" => (volume : Measure UnitTorus)
variable {w : ℝ} (hw : 0 < w) (z : Record.Box)

open OffBall.Source
variable {A C D c γ : ℝ} {x y : UnitTorus} {f g : UnitTorusL2} {V : UnitTorusOperator}

include hw
private theorem edge_product (hc : 0 < c) (hg : 3*c ≤ γ) (x y u v : UnitTorus) :
    Real.exp (-c*(dist u v/w)+c*(dist y v/w))*edge γ w x u*edge γ w y v ≤
      edge c w x y*edge c w x u*edge c w y v := by
  have ht : dist x y/w ≤ dist x u/w + dist u v/w + dist y v/w := by
    rw [← add_div,← add_div]
    refine div_le_div_of_nonneg_right ?_ hw.le
    linarith only [dist_triangle x v y,dist_triangle x u v,dist_comm y v]
  unfold Source.edge
  simp only [← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left ht hc.le,
    mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ dist x u/w),
    mul_le_mul_of_nonneg_right hg (by positivity : 0 ≤ dist y v/w),
    (by positivity : 0 ≤ c*(dist x u/w))]

private theorem integrand (hA : 0 ≤ A) (hC : 0 ≤ C) (hc : 0 < c) (hg : 3*c ≤ γ)
    (hV : Bound hw A c y V)
    (hf : Local w C γ x f) (hg' : Local w C γ y g) :
    ∀ᵐ u ∂μ₀, ∀ᵐ v ∂μ₀,
      ‖physicalHeatSmoothedKernel (smoothing_pos hw) V (u,v)*g v*conj (f u)‖ ≤
        (A/w^6*(C/w^4)^2 * edge c w x y) * edge c w x u * edge c w y v := by
  filter_upwards [hf] with u hu
  filter_upwards [hg'] with v hv
  let r := Real.exp (-c*(dist u v/w)+c*(dist y v/w))
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hk : ‖physicalHeatSmoothedKernel (smoothing_pos hw) V (u,v)‖ ≤ A*r/w^6 :=
    (le_div_iff₀' (by positivity)).mpr (hV u v)
  rw [norm_mul,norm_mul,Complex.norm_conj,mul_right_comm]
  have h := mul_le_mul (mul_le_mul hk hu (norm_nonneg _) (by positivity)) hv
    (norm_nonneg _) (by unfold Source.edge; positivity)
  have he := mul_le_mul_of_nonneg_left (edge_product hw hc hg x y u v)
    (by positivity : 0 ≤ A/w^6*(C/w^4)^2)
  exact h.trans ((le_of_eq (by unfold r; ring)).trans (he.trans_eq (by ring)))

private theorem twice (h : edgeBound c D) (hA : 0 ≤ A) (hD : 0 ≤ D)
    {F : UnitTorus → UnitTorus → ℂ}
    (hf : ∀ᵐ u ∂μ₀, ∀ᵐ v ∂μ₀, ‖F u v‖ ≤ A * edge c w x u * edge c w y v) :
    ‖∫ u, ∫ v, F u v‖ ≤ A * (D*w^4)^2 := by
  have hi (z) : Integrable (edge c w z) μ₀ :=
    (show Continuous (edge c w z) by unfold Source.edge; fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hb : ∀ᵐ u ∂μ₀, ‖∫ v, F u v‖ ≤ A * edge c w x u * (D*w^4) := by
    filter_upwards [hf] with u hu
    refine (norm_integral_le_of_norm_le ((hi y).const_mul _) hu).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h hw y) (by unfold Source.edge; positivity)
  refine (norm_integral_le_of_norm_le (((hi x).const_mul _).mul_const _) hb).trans ?_
  rw [integral_mul_const,integral_const_mul,sq (D*w^4),← mul_assoc A (D*w^4)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h hw x) hA) (by positivity)

theorem estimate (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hc : 0 < c) (hg : 3*c ≤ γ) (h : edgeBound c D)
    (hV : Bound hw A c y V)
    (hf : Local w C γ x f) (hg' : Local w C γ y g) :
    w^6*‖⟪heatStep hw f,V (heatStep hw g)⟫_ℂ‖ ≤
      A*(C*D)^2*edge c w x y := by
  have he : ⟪heatStep hw f,V (heatStep hw g)⟫_ℂ =
      ∫ u, ∫ v, physicalHeatSmoothedKernel (smoothing_pos hw) V (u,v)*g v*conj (f u) := by
    rw [heatStep,torusFourierHeat_inner_symmetric,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [physicalHeatSmoothedKernel_is_integral_kernel (smoothing_pos hw) V g]
      with u hu
    rw [RCLike.inner_apply,← hu,integral_mul_const]
  rw [he]
  have hh := twice hw h (by unfold Source.edge; positivity : 0 ≤ A/w^6*(C/w^4)^2 * Source.edge c w x y) hD (integrand hw hA hC hc hg hV hf hg')
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ w^6)).trans_eq ?_
  field_simp
  ring

end Probe
end Critical.ShortTest.ShortAt
