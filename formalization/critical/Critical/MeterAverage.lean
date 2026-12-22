import Critical.MeterResponse

/-! The inverse estimate gives local Lipschitz continuity of the
fixed-reference mean as a function of all three physical parameters
and the cutoff length. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

namespace Gauge
variable (s : Gauge W φ m B A)
local notation "μ" => (Seed.product P : Measure (ℕ → Ω))

private theorem scalar_average {Z : Type} [MeasurableSpace Z] {ν : Measure Z}
    [IsProbabilityMeasure ν] (f : UnitTorusL2) {F G : Z → UnitTorusOperator}
    (hF : Measurable F) (hG : Measurable G) {T : ℝ} (h₁ : ∀ z, ‖F z‖ ≤ T)
    (h₂ : ∀ z, ‖G z‖ ≤ T)
    {D : Z → ℝ} (hi : Integrable D ν) (hd : ∀ z, ‖F z-G z‖ ≤ D z) :
    |(∫ z, (⟪f,F z f⟫_ℂ).re ∂ν) - (∫ z, (⟪f,G z f⟫_ℂ).re ∂ν)| ≤
      ‖f‖^2 * (∫ z, D z ∂ν) := by
  have hb (R : UnitTorusOperator) {K : ℝ} (hr : ‖R‖ ≤ K) :
      ‖(⟪f,R f⟫_ℂ).re‖ ≤ ‖f‖^2 * K := by
    rw [Real.norm_eq_abs]
    refine ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((R.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hr (norm_nonneg _))) (norm_nonneg _)))).trans_eq ?_
    ring
  have hu {R : Z → UnitTorusOperator} (hm : Measurable R) (hr : ∀ z, ‖R z‖ ≤ T) :
      Integrable (fun z => (⟪f,R z f⟫_ℂ).re) ν := by
    refine (integrable_const (‖f‖^2 * T)).mono' ?_ (.of_forall fun z => hb _ (hr z))
    exact (Complex.continuous_re.measurable.comp
      ((innerSL ℂ f).measurable.comp (hm.apply_continuousLinearMap f))).aestronglyMeasurable
  rw [← integral_sub (hu hF h₁) (hu hG h₂),← Real.norm_eq_abs,← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall fun z => ?_)
  rw [← Complex.sub_re,← inner_sub_right,← ContinuousLinearMap.sub_apply]
  exact hb _ (hd z)

theorem view_change (hj : s.grid.firstFace y ≤ s.grid.k)
    (hy : y ∈ s.grid.arc (s.grid.firstFace y)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w u : Input}, s.Room w → s.Room u →
      dist (s.view y w) (s.view y u) ≤ C*dist w u := by
  obtain ⟨K,hK,hs⟩ := s.response_change hj hy
  let f := torusOperatorMode 1 (0:Grid 4)
  let a := cutoffGreenSymbol (RealAxis.HeatSymbol.time (-y)) 1
  have ha : 0 < a := cutoffGreenSymbol_pos (RealAxis.HeatSymbol.time_pos _) zero_lt_one
  refine ⟨‖f‖^2*K/a^2+1,by positivity,?_⟩
  intro w u h g
  obtain ⟨D,hi,hd,hv⟩ := hs h g
  let b := h.contact hj hy
  let c := g.contact hj hy
  let T := RealAxis.HeatSymbol.time (-y)/(β/2)
  have hh := scalar_average (ν := μ) f (T := T)
    (b.fixed_measurable h.near q.short) (c.fixed_measurable g.near q.short)
    (fun z => (b.fixed_spec h.near q.short z).2)
    (fun z => (c.fixed_spec g.near q.short z).2) hi hv
  rw [h.view_eq hy hj,g.view_eq hy hj,Real.dist_eq]
  change |((∫ z, (⟪f,b.fixedG z f⟫_ℂ).re ∂μ) - a)/a^2 -
      ((∫ z, (⟪f,c.fixedG z f⟫_ℂ).re ∂μ) - a)/a^2| ≤ _
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos (sq_pos_of_pos ha)]
  refine (div_le_div_of_nonneg_right (hh.trans
    (mul_le_mul_of_nonneg_left hd (sq_nonneg _))) (sq_nonneg _)).trans ?_
  rw [add_mul,one_mul,div_mul_eq_mul_div,mul_assoc]
  exact le_add_of_nonneg_right dist_nonneg

end Gauge
end Critical.Shield.Method.Vary
