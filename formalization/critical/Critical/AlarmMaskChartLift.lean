import Critical.AlarmMaskTests
import FixedMass.RareRayleighDilationBall

/-! Exact intertwining for a compact cutoff in the translated
fundamental cell, and commutation for the unadjusted tests. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Lens
variable (c : Lens)

theorem symmetric (f g : EuclideanRealL2) :
    ⟪c.act f,g⟫_ℝ = ⟪f,c.act g⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [c.action f,c.action g] with x hf hg
  rw [hf,hg,RCLike.inner_apply',RCLike.inner_apply',RCLike.conj_to_real,RCLike.conj_to_real]
  ring

theorem chart_mul (z : UnitTorus) (L : ℝ) [Fact (0 < L)]
    (hw : L⁻¹*(c.width+1) < 1/2) (u : UnitTorusL2) :
    chart z L (Screen.multiplication (c.onTorus L⁻¹ z) u) = c.act (chart z L u) := by
  let m := c.onTorus L⁻¹ z
  let H := Screen.multiplication m
  let T := torusTranslationIsometry (-z)
  have he : ∀ᵐ y ∂(volume : Measure UnitTorus),
      T (H u) y = (m (y-(-z)):ℂ) * T u y := by
    have hp : MeasurePreserving (fun y : UnitTorus => y-(-z)) volume volume := by
      simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
        (measurePreserving_add_right (volume : Measure UnitTorus) (-(-z)))
    filter_upwards [torusTranslationIsometry_coe (-z) (H u),torusTranslationIsometry_coe (-z) u,
      hp.quasiMeasurePreserving.ae (HalfMask.point m u)] with y h h' hx
    exact h.trans (hx.trans (congrArg ((m (y-(-z)):ℂ) * ·) h'.symm))
  have he' := (rareTorusDilation_measurePreserving L).quasiMeasurePreserving.ae
    (Measure.ae_smul_measure he (ENNReal.ofReal (L^4)))
  have hh := (torusProjection4_centered_measurePreserving L).quasiMeasurePreserving.ae he'
  have hL : 0 < L := Fact.out
  have ha (x : Coordinates 4) (hx : x ∈ centeredFundamentalCell4 L) :
      m (torusProjection4 1 (L⁻¹ • x) - -z) = c.cut x := by
    unfold m onTorus
    rw [dif_pos ⟨inv_pos.mpr hL,hw⟩]
    change c.cut (L⁻¹⁻¹ • rareCenteredRepresentative 1
      (torusProjection4 1 (L⁻¹ • x) - -z - z)) = _
    rw [sub_neg_eq_add,add_sub_cancel_right,← rareTorusDilation_projection,
      rareCenteredRepresentative_dilation,rareCenteredRepresentative_projection L hx,
      inv_inv,smul_inv_smul₀ hL.ne']
  apply Lp.ext
  filter_upwards [rareCenteredUnitRealification_coe L (T (H u)),
    rareCenteredUnitRealification_coe L (T u),c.action (chart z L u),
    (ae_restrict_iff' (centeredFundamentalCell4_measurable L)).mp hh] with x hx hy hz ht
  change chart z L (H u) x = c.act (chart z L u) x
  rw [hz]
  change rareCenteredUnitRealification L (T (H u)) x =
    c.cut x * rareCenteredUnitRealification L (T u) x
  rw [hx,hy]
  by_cases hu : x ∈ centeredFundamentalCell4 L
  · have hh' := ht hu
    change T (H u) (rareTorusDilation L (torusProjection4 L x)) =
      (m (rareTorusDilation L (torusProjection4 L x)- -z):ℂ) *
        T u (rareTorusDilation L (torusProjection4 L x)) at hh'
    rw [rareTorusDilation_projection,ha _ hu] at hh'
    rw [Set.indicator_of_mem hu,Set.indicator_of_mem hu,hh',Complex.re_ofReal_mul,
      Complex.re_ofReal_mul,Complex.re_ofReal_mul,mul_left_comm]
  · rw [Set.indicator_of_not_mem hu,Set.indicator_of_not_mem hu,mul_zero]

end Lens

theorem Visit.lift_cut (b : Visit (law P : Measure (Space Ω)) scope) (ω : Space Ω)
    (c : Lens) (hw : b.radius*(c.width+1) < 1/2) (f : EuclideanRealL2) :
    (b.site.window ω).view.adjoint (c.act f) =
      b.localizer c ((b.site.window ω).view.adjoint f) := by
  let y := b.site.window ω
  letI : Fact (0 < y.L) := ⟨y.lpos⟩
  have h : y.L⁻¹ = b.radius := inv_inv _
  apply ext_inner_right ℝ
  intro u
  rw [b.localizer_symmetric,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_left,c.symmetric]
  have hu := c.chart_mul b.site.z y.L (by rwa [h]) u
  rw [h] at hu
  exact congrArg (fun x => ⟪f,x⟫_ℝ) hu.symm

end Critical.Shield.Alarm
