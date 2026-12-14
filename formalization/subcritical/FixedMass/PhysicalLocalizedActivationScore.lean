import FixedMass.PhysicalInverseLocalGaussianDirection
import FixedMass.PhysicalScreeningHistoryGaussian
import FixedMass.ActivationRayleighScore
import FixedMass.ScreeningLocality
import FixedMass.MicroscopicNoiseLocality

/-! Scale-dependent activation score for a fixed decision under the
physical local Gaussian translation. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalLocalizedActivationScore_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def localizedGaussianScreeningInitial {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm : ℝ) (noise profile : C(UnitTorus, ℂ)) : ScreeningPotentialSection ℝ :=
  clampedScreeningInitial hB strength ε counterterm (fun t ↦ noise+(t : ℂ) • profile)
    ((continuous_const.add (Complex.continuous_ofReal.smul continuous_const)).measurable)

private theorem scalarClamp_localAffine_lipschitz (B g c d : ℝ) :
    LipschitzWith (⟨|g|,abs_nonneg _⟩*⟨|d|,abs_nonneg _⟩ : ℝ≥0)
      (fun t : ℝ ↦ max (-B) (min B (g*(c+t*d)))) := by
  have h : LipschitzWith (⟨|g|,abs_nonneg _⟩*⟨|d|,abs_nonneg _⟩ : ℝ≥0)
      (fun t : ℝ ↦ g*(c+t*d)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |g*(c+x*d)-g*(c+y*d)| ≤ |g| * |d| * dist x y
    rw [← mul_sub,add_sub_add_left_eq_sub,← sub_mul,abs_mul,abs_mul,Real.dist_eq]
    exact le_of_eq (by ring)
  exact (h.const_min B).const_max (-B)

theorem localizedGaussianScreeningInitial_operator_lipschitzWith {B b : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm : ℝ) (noise profile : C(UnitTorus, ℂ))
    (hb : 0 ≤ b) (hbProf : ‖profile‖ ≤ b) :
    LipschitzWith ⟨|coupling strength ε| * b,mul_nonneg (abs_nonneg _) hb⟩
      (localizedGaussianScreeningInitial hB strength ε counterterm noise profile).operator := by
  let F (t : ℝ) := clampedPotential B strength ε (noise+(t : ℂ) • profile)
  let g := coupling strength ε
  have hLip : LipschitzWith ⟨|g| * b,mul_nonneg (abs_nonneg _) hb⟩ F := by
    apply LipschitzWith.of_dist_le_mul
    intro t s
    rw [dist_eq_norm]
    apply (ContinuousMap.norm_le _ (mul_nonneg (mul_nonneg (abs_nonneg _) hb) (dist_nonneg : 0 ≤ dist t s))).mpr
    intro x
    have hF (t : ℝ) : F t x =
        (max (-(B / ε^2)) (min (B / ε^2) (g*((noise x).re+t*(profile x).re))) : ℝ) := by
      simp [F,clampedPotential,ContinuousMap.smul_apply,Complex.mul_re,show -B/ε^2 = -(B/ε^2) by ring,g]
    rw [ContinuousMap.sub_apply,hF,hF,← Complex.ofReal_sub,Complex.norm_real]
    have h := (scalarClamp_localAffine_lipschitz (B / ε^2) g (noise x).re (profile x).re).dist_le_mul t s
    change |max (-(B / ε^2)) (min (B / ε^2) (g*((noise x).re+t*(profile x).re))) -
      max (-(B / ε^2)) (min (B / ε^2) (g*((noise x).re+s*(profile x).re)))| ≤
      |g| * |(profile x).re| * dist t s at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    exact mul_le_mul_of_nonneg_left
      (((Complex.abs_re_le_norm (profile x)).trans (ContinuousMap.norm_coe_le_norm profile x)).trans hbProf)
      (abs_nonneg _)
  have hOp (t : ℝ) :
      (localizedGaussianScreeningInitial hB strength ε counterterm noise profile).operator t =
        torusMultiplication (F t) - torusMultiplication (ContinuousMap.const UnitTorus (counterterm : ℂ)) := by
    unfold localizedGaussianScreeningInitial
    rw [clampedScreeningInitial_operator_eq,initialEffectivePotential]
    change torusMultiplication (F t - ContinuousMap.const UnitTorus (counterterm : ℂ)) = _
    rw [← torusMultiplicationCLM_apply,map_sub,torusMultiplicationCLM_apply,torusMultiplicationCLM_apply]
  apply LipschitzWith.of_dist_le_mul
  intro t s
  rw [hOp,hOp,dist_sub_right,dist_eq_norm]
  change ‖torusMultiplicationCLM (F t)-torusMultiplicationCLM (F s)‖ ≤ _
  rw [← map_sub,torusMultiplicationCLM_apply]
  exact (torusMultiplication_norm_le _).trans (by simpa only [dist_eq_norm] using hLip.dist_le_mul t s)

theorem norm_coordinateProfile_localCube_le (φ : UnitTorusMollifier)
    {ε : ℝ} (hε : 0 < ε) (r : ℝ) (B : Set UnitTorus) (hB : MeasurableSet B)
    (κ : C(UnitTorus, ℝ)) (hκ : ∀ x, κ x = torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) x)
    (hκ₀ : ∀ x, 0 ≤ κ x) (hMass : (∫ x, κ x) = 1) :
    ‖φ.coordinateProfile hε (localCubeGaussianDirection r B hB)‖ ≤ r⁻¹^2 := by
  apply (ContinuousMap.norm_le _ (sq_nonneg _)).mpr
  intro x
  have hI := unitTorusMollifiedIndicator_nonneg_le_one κ hκ₀ hMass B hB x
  rw [φ.coordinateProfile_localCube_eq hε r B hB κ hκ x,Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hI.1)]
  exact mul_le_of_le_one_right (sq_nonneg _) hI.2

theorem physicalLocalizedScreeningHistory_operator_lipschitzWith {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm : ℝ) (noise : C(UnitTorus, ℂ))
    (φ : UnitTorusMollifier) (hε : 0 < ε) (r : ℝ) (S : Set UnitTorus) (hS : MeasurableSet S)
    (κ : C(UnitTorus, ℝ)) (hκ : ∀ x, κ x = torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) x)
    (hκ₀ : ∀ x, 0 ≤ κ x) (hMass : (∫ x, κ x) = 1)
    (m : ℝ) (hm : 0 < m) (ss : List ScreeningLocationStage) (history : ScreeningLocationHistory ss) :
    let d := φ.coordinateProfile hε (localCubeGaussianDirection r S hS)
    LipschitzWith ⟨|coupling strength ε| * r⁻¹^2,mul_nonneg (abs_nonneg _) (sq_nonneg _)⟩
      (physicalScreeningPath m hm (localizedGaussianScreeningInitial hB strength ε counterterm noise d)
        (screeningLocationHistorySteps ss history)).operator := by
  intro d
  let U := localizedGaussianScreeningInitial hB strength ε counterterm noise d
  let K : ℝ≥0 := ⟨|coupling strength ε| * r⁻¹^2,mul_nonneg (abs_nonneg _) (sq_nonneg _)⟩
  have hU : LipschitzWith K U.operator := localizedGaussianScreeningInitial_operator_lipschitzWith
    hB strength ε counterterm noise d (sq_nonneg _) (norm_coordinateProfile_localCube_le φ hε r S hS κ hκ hκ₀ hMass)
  let C := screeningLocationHistoryCorrection m hm ss history
  have hEq (t : ℝ) :
      (physicalScreeningPath m hm U (screeningLocationHistorySteps ss history)).operator t = U.operator t+C :=
    screeningLocationHistorySteps_operator_eq_add m hm ss history U t
  apply LipschitzWith.of_dist_le_mul
  intro t u
  change dist ((physicalScreeningPath m hm U (screeningLocationHistorySteps ss history)).operator t)
    ((physicalScreeningPath m hm U (screeningLocationHistorySteps ss history)).operator u) ≤
      (K : ℝ)*dist t u
  simpa only [hEq,dist_add_right] using hU.dist_le_mul t u

def physicalActivationScoreRayleigh
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection ℝ)
    (y : UnitTorus) (t : ℝ) : ℝ :=
  (screeningEnergy m hm q U t y-4*q.delta)/q.delta

def physicalActivationScoreEvent
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection ℝ)
    (y : UnitTorus) : Set ℝ :=
  {t | screeningEnergy m hm q U t y < 5*q.delta}

def physicalActivationScoreConstant (q : ScreeningRadius) (K : ℝ≥0) : ℝ≥0 :=
  (⟨q.radius^2,sq_nonneg _⟩ * K)/q.delta.toNNReal

def physicalActivationDecision (A L m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (U : ScreeningPotentialSection ℝ) (K : ℝ≥0) (y : UnitTorus) :
    ActivationDecision :=
  ActivationDecision.ofRayleigh A L (physicalActivationScoreConstant q K)
    (physicalActivationScoreRayleigh m hm q U y) (physicalActivationScoreEvent m hm q U y)

theorem physicalActivationDecision_probability (A L m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (U : ScreeningPotentialSection ℝ) (K : ℝ≥0) (y : UnitTorus) (t : ℝ) :
    (physicalActivationDecision A L m hm q U K y).probability t =
      activationProbability q.delta (screeningEnergy m hm q U t y) := rfl

theorem lipschitzWith_physicalActivationScoreRayleigh (m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (U : ScreeningPotentialSection ℝ) {K : ℝ≥0}
    (hδ : 0 < q.delta) (hU : LipschitzWith K U.operator) (y : UnitTorus) :
    LipschitzWith (physicalActivationScoreConstant q K) (physicalActivationScoreRayleigh m hm q U y) := by
  let s : ScreeningLocationStage := ⟨q,1,fun _ ↦ y⟩
  have hE := s.screeningEnergy_lipschitzWith m hm U hU 0
  apply LipschitzWith.of_dist_le_mul
  intro t u
  let e (v : ℝ) := screeningEnergy m hm q U v y
  have h := hE.dist_le_mul t u
  change dist (e t) (e u) ≤ (q.radius^2*(K : ℝ))*dist t u at h
  have hEq : (e t-4*q.delta)/q.delta-(e u-4*q.delta)/q.delta = (e t-e u)/q.delta := by
    ring
  rw [Real.dist_eq,physicalActivationScoreConstant,NNReal.coe_div,NNReal.coe_mul,
    Real.coe_toNNReal _ hδ.le,NNReal.coe_mk]
  change |(e t-4*q.delta)/q.delta-(e u-4*q.delta)/q.delta| ≤
    (q.radius^2*(K : ℝ))/q.delta*dist t u
  rw [hEq,abs_div,abs_of_pos hδ,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by simpa only [Real.dist_eq] using h) hδ.le

private theorem mem_physicalActivationScoreEvent_of_rayleigh_lt_one
    (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection ℝ)
    (y : UnitTorus) (hδ : 0 < q.delta) (t : ℝ)
    (ht : physicalActivationScoreRayleigh m hm q U y t < 1) :
    t ∈ physicalActivationScoreEvent m hm q U y := by
  change (screeningEnergy m hm q U t y-4*q.delta)/q.delta < 1 at ht
  have h := (div_lt_iff₀ hδ).mp ht
  change screeningEnergy m hm q U t y < 5*q.delta
  linarith only [h]

theorem ae_hasDerivAt_physicalActivationDecision
    (A L m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection ℝ)
    {K : ℝ≥0} (hδ : 0 < q.delta) (hU : LipschitzWith K U.operator) (y : UnitTorus) :
    ∀ᵐ t : ℝ, HasDerivAt
      (fun v ↦ activationProbability q.delta (screeningEnergy m hm q U v y))
      ((physicalActivationDecision A L m hm q U K y).probabilityDeriv t) t :=
  ActivationDecision.ae_hasDerivAt_ofRayleigh A L (physicalActivationScoreConstant q K)
    (physicalActivationScoreRayleigh m hm q U y) (physicalActivationScoreEvent m hm q U y)
    (lipschitzWith_physicalActivationScoreRayleigh m hm q U hδ hU y)

theorem abs_physicalActivationDecision_deriv_le {A L : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hAL : 1 ≤ A*L) (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection ℝ)
    {K : ℝ≥0} (hδ : 0 < q.delta) (hU : LipschitzWith K U.operator) (y : UnitTorus) (t : ℝ) :
    let d := physicalActivationDecision A L m hm q U K y
    |d.probabilityDeriv t| ≤ d.relativeScore t*(d.probability t*(1-d.probability t)) +
      (physicalActivationScoreEvent m hm q U y).indicator
        (fun _ ↦ (physicalActivationScoreConstant q K : ℝ)*(32*Real.exp 2*Real.exp (-(A*L)))) t := by
  exact ActivationDecision.abs_ofRayleigh_probabilityDeriv_le hA hL hAL
    (physicalActivationScoreConstant q K) (physicalActivationScoreRayleigh m hm q U y)
    (physicalActivationScoreEvent m hm q U y) (lipschitzWith_physicalActivationScoreRayleigh m hm q U hδ hU y)
    t (fun ht ↦ mem_physicalActivationScoreEvent_of_rayleigh_lt_one m hm q U y hδ t ht.2)

theorem physicalActivationDecision_probability_le_rare
    (A L m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection ℝ)
    (K : ℝ≥0) (hδ : 0 < q.delta) (y : UnitTorus) (t : ℝ) :
    (physicalActivationDecision A L m hm q U K y).probability t ≤
      (physicalActivationScoreEvent m hm q U y).indicator (fun _ ↦ (1 : ℝ)) t :=
  ActivationDecision.ofRayleigh_probability_le_indicator A L (physicalActivationScoreConstant q K)
    (physicalActivationScoreRayleigh m hm q U y) (physicalActivationScoreEvent m hm q U y) t
    (mem_physicalActivationScoreEvent_of_rayleigh_lt_one m hm q U y hδ t)

theorem localizedGaussianScreeningHistory_value_eq_of_profile_zero {B : ℝ} (hB : 0 ≤ B)
    (strength ε counterterm : ℝ) (noise profile : C(UnitTorus, ℂ))
    (m : ℝ) (hm : 0 < m) (ss : List ScreeningLocationStage)
    (history : ScreeningLocationHistory ss) (t u : ℝ) (x : UnitTorus) (hx : profile x = 0) :
    let U := localizedGaussianScreeningInitial hB strength ε counterterm noise profile
    (physicalScreeningPath m hm U (screeningLocationHistorySteps ss history)).value (t,x) =
      (physicalScreeningPath m hm U (screeningLocationHistorySteps ss history)).value (u,x) := by
  intro U
  have hCorr := screeningLocationHistorySteps_value_sub_initial_eq m hm ss history U U t u x
  have hValue : U.value (t,x) = U.value (u,x) := by
    change (clampedPotential B strength ε (noise+(t : ℂ) • profile) x).re-counterterm =
      (clampedPotential B strength ε (noise+(u : ℂ) • profile) x).re-counterterm
    simp [clampedPotential,hx,ContinuousMap.smul_apply]
  linarith only [hCorr,hValue]

/-- Reject the score contribution from centres whose whole test cube
lies where the real shift is identically zero. -/
def physicalSpatialActivationDecision
    (A L m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection ℝ)
    (K : ℝ≥0) (z y : UnitTorus) (M : ℝ) : ActivationDecision :=
  if M+q.width/2 < dist y z then
    ⟨fun t ↦ activationProbability q.delta (screeningEnergy m hm q U t y),fun _ ↦ 0,fun _ ↦ 0⟩
  else physicalActivationDecision A L m hm q U K y

theorem physicalSpatialActivationDecision_probability (A L m : ℝ) (hm : 0 < m)
    (q : ScreeningRadius) (U : ScreeningPotentialSection ℝ) (K : ℝ≥0) (z y : UnitTorus) (M t : ℝ) :
    (physicalSpatialActivationDecision A L m hm q U K z y M).probability t =
      activationProbability q.delta (screeningEnergy m hm q U t y) := by
  unfold physicalSpatialActivationDecision
  split <;> rfl

theorem ae_hasDerivAt_physicalSpatialActivationDecision
    (A L m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection ℝ)
    {K : ℝ≥0} (hδ : 0 < q.delta) (hU : LipschitzWith K U.operator) (z y : UnitTorus) (M : ℝ)
    (hLocal : ∀ t u : ℝ, ∀ x : UnitTorus, M < dist x z → U.value (t,x) = U.value (u,x)) :
    ∀ᵐ t : ℝ, HasDerivAt (physicalSpatialActivationDecision A L m hm q U K z y M).probability
      ((physicalSpatialActivationDecision A L m hm q U K z y M).probabilityDeriv t) t := by
  by_cases hFar : M+q.width/2 < dist y z
  · have hEnergy (t : ℝ) : screeningEnergy m hm q U t y = screeningEnergy m hm q U 0 y := by
      apply screeningEnergy_eq_of_agree
      intro x hx
      apply hLocal
      have h := dist_triangle y x z
      rw [dist_comm y x] at h
      linarith only [h,Metric.mem_closedBall.mp hx,hFar]
    apply ae_of_all
    intro t
    simp only [physicalSpatialActivationDecision,if_pos hFar,hEnergy]
    exact hasDerivAt_const t _
  · simpa only [physicalSpatialActivationDecision,if_neg hFar,physicalActivationDecision_probability] using
      ae_hasDerivAt_physicalActivationDecision A L m hm q U hδ hU y

theorem abs_physicalSpatialActivationDecision_deriv_le {A L : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hAL : 1 ≤ A*L) (m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection ℝ)
    {K : ℝ≥0} (hδ : 0 < q.delta) (hU : LipschitzWith K U.operator) (z y : UnitTorus) (M t : ℝ) :
    let d := physicalSpatialActivationDecision A L m hm q U K z y M
    |d.probabilityDeriv t| ≤ d.relativeScore t*(d.probability t*(1-d.probability t)) +
      (physicalActivationScoreConstant q K : ℝ)*(32*Real.exp 2*Real.exp (-(A*L))) := by
  intro d
  by_cases hFar : M+q.width/2 < dist y z
  · simp only [d,physicalSpatialActivationDecision,if_pos hFar,abs_zero,zero_mul,zero_add]
    positivity
  · have h := abs_physicalActivationDecision_deriv_le hA hL hAL m hm q U hδ hU y t
    change |(physicalActivationDecision A L m hm q U K y).probabilityDeriv t| ≤ _ at h
    simp only [d,physicalSpatialActivationDecision,if_neg hFar]
    apply h.trans
    apply add_le_add_left
    by_cases hD : t ∈ physicalActivationScoreEvent m hm q U y
    · rw [indicator_of_mem hD]
    · rw [indicator_of_not_mem hD]
      positivity

theorem physicalSpatialActivationDecision_relativeScore
    (A L m : ℝ) (hm : 0 < m) (q : ScreeningRadius) (U : ScreeningPotentialSection ℝ)
    (K : ℝ≥0) (z y : UnitTorus) (M t : ℝ) :
    (physicalSpatialActivationDecision A L m hm q U K z y M).relativeScore t =
      if M+q.width/2 < dist y z then 0 else
        (physicalActivationScoreEvent m hm q U y).indicator
          (fun _ ↦ (physicalActivationScoreConstant q K : ℝ)*(8*(A*L)^2)) t := by
  unfold physicalSpatialActivationDecision
  split <;> rfl

theorem coordinateProfile_localCube_eq_zero_outside
    (φ : UnitTorusMollifier) {ε : ℝ} (hε : 0 < ε) (r : ℝ)
    (B : Set UnitTorus) (hB : MeasurableSet B) (κ : C(UnitTorus, ℝ))
    (hκ : ∀ x, κ x = torusRealMollifier 1 (realMollifierDilation4 ε φ.φ) x)
    (z : UnitTorus) (R S : ℝ)
    (hRadius : ∀ y ∈ B, dist y z ≤ R)
    (hSupport : ∀ y : UnitTorus, S < dist y 0 → κ y = 0)
    (x : UnitTorus) (hx : R+S < dist x z) :
    φ.coordinateProfile hε (localCubeGaussianDirection r B hB) x = 0 := by
  rw [φ.coordinateProfile_localCube_eq hε r B hB κ hκ x]
  have hZero : unitTorusMollifiedIndicator κ B hB x = 0 := by
    apply unitTorusMollifiedIndicator_zero
    intro y hy
    apply hSupport
    rw [dist_zero_right,← dist_eq_norm]
    have h := dist_triangle x y z
    linarith only [h,hx,hRadius y hy]
  rw [hZero,mul_zero,Complex.ofReal_zero]

theorem coordinateProfile_localCube_eq_zero_of_physical_support
    (φ : UnitTorusMollifier) {ε : ℝ} (hε : 0 < ε) (r : ℝ)
    (B : Set UnitTorus) (hB : MeasurableSet B) (z : UnitTorus) (R : ℝ)
    (hRadius : ∀ y ∈ B, dist y z ≤ R) (x : UnitTorus)
    (hx : R+ε*φ.radius < dist x z) :
    φ.coordinateProfile hε (localCubeGaussianDirection r B hB) x = 0 := by
  have hSupp := φ.test_zero_outside_enlargedBall hε x 0 (Metric.mem_closedBall_self le_rfl)
  have hInner : ⟪localCubeGaussianDirection r B hB,φ.test hε x⟫_ℝ = 0 := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hSupp,localCubeGaussianDirection_coe r B hB] with y hy hC
    by_cases h : y ∈ B
    · have hDist : y ∉ Metric.closedBall x (0+ε*φ.radius) := by
        have hTriangle := dist_triangle x y z
        rw [dist_comm x y] at hTriangle
        intro hBall
        have hxy := Metric.mem_closedBall.mp hBall
        linarith only [hTriangle,hxy,hRadius y h,hx]
      rw [hy hDist,inner_zero_right]
      rfl
    · rw [hC,indicator_of_not_mem h,inner_zero_left]
      rfl
  change (⟪localCubeGaussianDirection r B hB,φ.test hε x⟫_ℝ : ℂ) = _
  rw [hInner,Complex.ofReal_zero]

end FixedMass
