import Critical.AlarmMaskReal
import FixedMass.RareMarkedCutoffChart
import FixedMass.RareMarkedContinuousCutoff

/-! Compact smooth tests can be lifted without any boundary errors
once the observation window contains their support. -/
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


namespace Window
variable (b : Window)

def testC (k : RareWeakPDETest) : C(UnitTorus,ℝ) := by
  classical
  letI : Fact (0 < b.L) := ⟨b.lpos⟩
  exact if h : tsupport k.value ⊆ rareCenteredOpenCell b.L then
    b.t⁻¹ • (rareCenteredContinuousPeriodization b.L k.smooth.continuous k.compact h).comp
      ⟨fun y => rareTorusExpansion b.L (y-b.z),
        (continuous_rareTorusExpansion b.L).comp (continuous_id.sub continuous_const)⟩
  else 0

def point (y : UnitTorus) : Coordinates 4 :=
  letI : Fact (0 < b.L) := ⟨b.lpos⟩
  rareCenteredRepresentative b.L (rareTorusExpansion b.L (y-b.z))

theorem testC_eq (k : RareWeakPDETest) (h : tsupport k.value ⊆ rareCenteredOpenCell b.L)
    (y : UnitTorus) : b.testC k y = b.t⁻¹*k.value (b.point y) := by
  rw [testC,dif_pos h]
  rfl

theorem test_lift (k : RareWeakPDETest) (h : tsupport k.value ⊆ rareCenteredOpenCell b.L) :
    ∀ᵐ y ∂(volume : Measure UnitTorus), b.view.adjoint k.asLp y = (b.testC k y:ℂ) := by
  letI : Fact (0 < b.L) := ⟨b.lpos⟩
  let g : C(UnitTorus,ℂ) := ⟨fun y => (b.testC k y:ℂ),
    Complex.continuous_ofReal.comp (b.testC k).continuous⟩
  let u := ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℂ g
  have hu : ∀ᵐ y ∂(volume : Measure UnitTorus), u y = (b.testC k y:ℂ) :=
    ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus) g
  have hr : unitTorusL2Conjugation u = u := by
    apply Lp.ext
    filter_upwards [unitTorusL2Conjugation_coe u,hu] with y hy hx
    rw [hy,hx,Complex.conj_ofReal]
  let T := torusTranslationIsometry (-b.z)
  have he : ∀ᵐ y ∂(volume : Measure UnitTorus), T u y = (b.testC k (y-(-b.z)):ℂ) := by
    have hp : MeasurePreserving (fun y : UnitTorus => y-(-b.z)) volume volume := by
      simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
        (measurePreserving_add_right (volume : Measure UnitTorus) (-(-b.z)))
    filter_upwards [torusTranslationIsometry_coe (-b.z) u,hp.quasiMeasurePreserving.ae hu]
      with y h h'
    exact h.trans h'
  have he' := (rareTorusDilation_measurePreserving b.L).quasiMeasurePreserving.ae
    (Measure.ae_smul_measure he (ENNReal.ofReal (b.L^4)))
  have hh := (torusProjection4_centered_measurePreserving b.L).quasiMeasurePreserving.ae he'
  have hx : b.view u = k.asLp := by
    apply Lp.ext
    filter_upwards [rareCenteredUnitRealification_coe b.L (T u),
      (MemLp.coeFn_toLp _ : ⇑k.asLp =ᵐ[volume] k.value),
      (ae_restrict_iff' (centeredFundamentalCell4_measurable b.L)).mp hh] with x hx hy ht
    change rareCenteredUnitRealification b.L (T u) x = k.asLp x
    change k.asLp x = k.value x at hy
    rw [hx,hy]
    by_cases hw : x ∈ centeredFundamentalCell4 b.L
    · have hh' := ht hw
      change T u (rareTorusDilation b.L (torusProjection4 b.L x)) =
        (b.testC k (rareTorusDilation b.L (torusProjection4 b.L x)- -b.z):ℂ) at hh'
      rw [Set.indicator_of_mem hw,← rareTorusDilation_projection,hh',b.testC_eq k h,
        point,sub_neg_eq_add,add_sub_cancel_right,rareTorusExpansion_dilation,
        rareCenteredRepresentative_projection b.L hw,Complex.re_ofReal_mul,Complex.ofReal_re,
        inv_pow,b.inv_sq,mul_inv_cancel_left₀ b.pos.ne']
    · rw [Set.indicator_of_not_mem hw]
      exact Eq.symm (Classical.byContradiction fun hz =>
        hw (rareCenteredOpenCell_subset b.L (h (subset_tsupport k.value hz))))
  have hl : b.view.adjoint k.asLp = u := by
    rw [← hx]
    exact chart_exact b.z b.L hr
  rw [hl]
  exact hu

theorem testC_L2 (k : RareWeakPDETest) (h : tsupport k.value ⊆ rareCenteredOpenCell b.L) :
    ContinuousMap.toLp 2 (volume : Measure UnitTorus) ℝ (b.testC k) =
      Complex.reCLM.compLpL 2 (volume : Measure UnitTorus) (b.view.adjoint k.asLp) := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (volume : Measure UnitTorus)
    (b.testC k),Complex.reCLM.coeFn_compLpL (b.view.adjoint k.asLp),b.test_lift k h] with y h₁ h₂ h₃
  exact h₁.trans ((congrArg Complex.re h₃).symm.trans h₂.symm)

end Window
end Critical.Shield.Alarm
