import Critical.TransitSparseBlur
import Critical.TransitSparseToll
import Critical.TransitSparsePure

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitUnblurInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Sparse
open Screen.CutHeat
local notation "ν" => (volume : Measure UnitTorus)

private theorem product_norm (u v : UnitTorusL2) :
    (∫ x, ‖u x‖ * ‖v x‖ ∂ν) ≤ ‖u‖*‖v‖ := by
  have hp : ENNReal.ofReal (2:ℝ) = 2 := by norm_num
  have hh := integral_mul_norm_le_Lp_mul_Lq (μ := ν)
    Real.HolderConjugate.two_two (f := u) (g := v)
    (hp.symm ▸ Lp.memLp u) (hp.symm ▸ Lp.memLp v)
  simpa only [Real.rpow_two,← Real.sqrt_eq_rpow,complexL2_integral_norm_sq,
    Real.sqrt_sq (norm_nonneg _)] using hh

private theorem heat_error {K : UnitTorus × UnitTorus → ℂ}
    {C σ D : ℝ} (hσ : 0 < σ) (hD : 0 ≤ D) (hm : Measurable K)
    (hc : 0 ≤ C) (hK : ∀ z, ‖K z‖ ≤ C) (hd : ∀ z, ‖K z‖ ≤ D*Screen.CutHeat.H σ z)
    (u : UnitTorusL2) :
    ∀ᵐ x ∂ν, ‖boundedIntegralKernelOperator hm hc hK u x‖ ≤
      D*‖physicalHeatVector hσ x‖*‖u‖ := by
  filter_upwards [boundedIntegralKernelOperator_coe hm hc hK u] with x hx
  let g := physicalHeatVector hσ x
  rw [hx,boundedIntegralKernelFn,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (product_norm g u) hD)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le
    (((Lp.memLp g).norm.integrable_mul (Lp.memLp u).norm).const_mul D) ?_
  filter_upwards [eventuallyEq_physicalHeatVector hσ x] with y hy
  rw [norm_mul,← mul_assoc D,show g y = _ from hy,Screen.CutHeat.heat_norm]
  exact mul_le_mul_of_nonneg_right (hd _) (norm_nonneg _)

/-- The cutoff can be removed pointwise on any L² input. -/
theorem remove_cut {n t : ℝ} (ht : 0 < t) (hn : 0 < n) (u : UnitTorusL2) :
    let hs := div_pos ht (sq_pos_of_pos hn)
    let hd := mul_pos (by norm_num : (0:ℝ) < 2) hs
    ∀ᵐ x ∂ν, ‖Sync.heat ht hn u x‖ ≤ ‖⟪physicalHeatVector hs x,u⟫_ℂ‖ +
      4*Real.exp (-(n^2)/3200)*‖physicalHeatVector hd x‖*‖u‖ := by
  intro hs hd
  let σ := t/n^2
  have he : ∀ᵐ x ∂ν,
      ‖(torusFourierHeat (L:=1) σ hs.le - Sync.heat ht hn) u x‖ ≤
        4*Real.exp (-(n^2)/3200)*‖physicalHeatVector hd x‖*‖u‖ := by
    rw [← torusHeatIntegralOperator_eq_fourier (L:=1) σ hs,Sync.heat,
      torusHeatIntegralOperator,operator,boundedIntegralKernelOperator_sub]
    refine heat_error hd (by positivity) _ _ _ (fun z => ?_) _
    rw [tail_eq σ (χ_range t)]
    have hz : -(n^2)/3200 = -((Real.sqrt t/20)^2)/(8*σ) := by
      unfold σ
      rw [div_pow,Real.sq_sqrt ht.le]
      field_simp
      ring
    rw [hz]
    exact gaussian_tail hs (by positivity) (χ_range _) (χ_inner ht) z
  filter_upwards [he,physicalHeat_apply_eventuallyEq_inner hs u,
    Lp.coeFn_sub (torusFourierHeat (L:=1) σ hs.le u) (Sync.heat ht hn u)] with x he hh hf
  rw [ContinuousLinearMap.sub_apply,hf,Pi.sub_apply,hh] at he
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl he)

end Sparse

end Gauge.Shot
end Critical.Shield.Method.Vary
