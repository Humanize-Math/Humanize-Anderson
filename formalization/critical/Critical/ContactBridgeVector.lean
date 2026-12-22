import Critical.ContactBridgeSymbol

/-! The continuous convolution rows represent the bridge vectors at
every point. This permits pointwise estimates even for a fixed center. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Decay.MatrixLine
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {G : KineticMatrix} (hG : matrixCube G (1/8)) {t : ℝ} (ht : 0 < t)

def corrRows : C(UnitTorus × UnitTorus, ℂ) :=
  ⟨fun p => conj (convolution G t p),Complex.continuous_conj.comp (continuous_convolution hG ht)⟩

def corrVector (x : UnitTorus) := torusInitialDataL2 ((corrRows hG ht).curry x)

theorem corrVector_continuous : Continuous (corrVector hG ht) :=
  (ContinuousMap.toLp (E := ℂ) 2 (volume : Measure UnitTorus) ℂ).continuous.comp
    (corrRows hG ht).curry.continuous

theorem corrVector_ae (x : UnitTorus) : ⇑(corrVector hG ht x) =ᵐ[(volume : Measure UnitTorus)]
    fun z => conj (convolution G t (x,z)) :=
  ContinuousMap.coeFn_toLp (𝕜 := ℂ) _ ((corrRows hG ht).curry x)

theorem corrVector_inner (f : UnitTorusL2) :
    (fun x => ⟪corrVector hG ht x,f⟫_ℂ) =ᵐ[(volume : Measure UnitTorus)]
      ⇑(Screen.corr (matrixHeat G hG) t f) := by
  rw [operator_eq hG ht]
  apply Filter.EventuallyEq.trans _ (boundedIntegralKernelOperator_coe _ _ _ _).symm
  refine .of_forall fun x => ?_
  dsimp only [boundedIntegralKernelFn]
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [corrVector_ae hG ht x] with z hz
  rw [hz,RCLike.inner_apply]
  change f z * conj (conj (convolution G t (x,z))) = _
  rw [starRingEnd_self_apply,mul_comm]

variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (ha : y.a = matrixHeat G hG)

def bridgeVector (x : UnitTorus) :=
  y.reserved (by norm_num : (0:ℝ) ≤ 1/4) (physicalHeatVector y.strip_pos x)

theorem reserved_symmetric {c : ℝ} (hc : c ≤ 1/4) (u v : UnitTorusL2) :
    ⟪y.reserved hc u,v⟫_ℂ = ⟪u,y.reserved hc v⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map (y.reserved hc u) v,← e.inner_map_map u (y.reserved hc v),
    lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e (y.reserved hc u) k,e v k⟫_ℂ = ⟪e u k,e (y.reserved hc v) k⟫_ℂ
  simp only [e,reserved,torusFourierMultiplier_repr,← smul_eq_mul,inner_smul_right,
    inner_smul_left,Complex.conj_ofReal]

theorem bridge_inner (f : UnitTorusL2) :
    (fun x => ⟪y.bridgeVector x,f⟫_ℂ) =ᵐ[(volume : Measure UnitTorus)]
      ⇑(y.a.F y.s f) := by
  simp only [bridgeVector,y.reserved_symmetric]
  rw [← y.full_smoothing.1,ContinuousLinearMap.mul_apply]
  exact (physicalHeat_apply_eventuallyEq_inner _ _).symm

theorem raw_sandwich (ω : Ω) (x z : UnitTorus) :
    y.rawKernel (by norm_num : (0:ℝ) ≤ 1/4) ω (x,z) =
      (y.S:ℂ) * ⟪y.bridgeVector x,(y.G ω - y.a.shortGreen y.s) (y.bridgeVector z)⟫_ℂ := by
  simp only [rawKernel,physicalHeatSmoothedKernel,ContinuousLinearMap.mul_apply,
    ← y.reserved_symmetric,bridgeVector,Stay.potential,unsmoothed,neg_smul,smul_neg,neg_neg,
    ContinuousLinearMap.smul_apply,inner_smul_right]

include ha

theorem bridge_operator :
    y.a.F y.s = Screen.corr (matrixHeat G hG) (y.S/2) - Screen.corr (matrixHeat G hG) y.S := by
  ext f : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [ContinuousLinearMap.sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,
    Screen.corr_repr _ (half_pos y.positive),Screen.corr_repr _ y.positive,F,
    torusFourierMultiplier_repr,bridge,half_correction (time_pos y.s) (y.a.pos k),Complex.ofReal_sub,
    sub_mul,ha]
  rfl

theorem bridge_as_rows (x : UnitTorus) :
    y.bridgeVector x = corrVector hG (half_pos y.positive) x - corrVector hG y.positive x := by
  let u := corrVector hG (half_pos y.positive)
  let v := corrVector hG y.positive
  have hc : Continuous y.bridgeVector := (y.reserved _).continuous.comp (continuous_physicalHeatVector _)
  have hd : Continuous (fun x => u x - v x) :=
    (corrVector_continuous _ _).sub (corrVector_continuous _ _)
  apply ext_inner_right ℂ
  intro f
  have hh := y.bridge_inner f
  rw [y.bridge_operator hG ha,ContinuousLinearMap.sub_apply] at hh
  have he : (fun x => ⟪y.bridgeVector x,f⟫_ℂ) =ᵐ[(volume : Measure UnitTorus)]
      fun x => ⟪u x - v x,f⟫_ℂ := by
    refine hh.trans ?_
    filter_upwards [Lp.coeFn_sub (Screen.corr (matrixHeat G hG) (y.S/2) f)
        (Screen.corr (matrixHeat G hG) y.S f),corrVector_inner hG (half_pos y.positive) f,
        corrVector_inner hG y.positive f] with x hx h₁ h₂
    rw [hx,Pi.sub_apply,inner_sub_left,← h₁,← h₂]
  exact congrFun (Measure.eq_of_ae_eq he (hc.inner continuous_const)
    (hd.inner continuous_const)) x

theorem bridge_ae (x : UnitTorus) : ⇑(y.bridgeVector x) =ᵐ[(volume : Measure UnitTorus)]
    fun z => conj (bridgeKernel G y.S (x,z)) := by
  rw [y.bridge_as_rows hG ha]
  filter_upwards [Lp.coeFn_sub (corrVector hG (half_pos y.positive) x) (corrVector hG y.positive x),
    corrVector_ae hG (half_pos y.positive) x,corrVector_ae hG y.positive x] with z hz h₁ h₂
  rw [hz,Pi.sub_apply,h₁,h₂,bridgeKernel,map_sub]

end Critical.Trajectory.FirstContact.Contact
