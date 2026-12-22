import Critical.ContactQuarterMultiplier

/-! Resolve the quarter-time vectors into two ordinary screening
rows with a bounded intervening operator. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Decay.MatrixLine
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {G : KineticMatrix} (hG : matrixCube G (1/8)) {t : ℝ} (ht : 0 < t)

def diffRow (x : UnitTorus) := corrVector hG (half_pos ht) x - corrVector hG ht x

theorem diffRow_ae (x : UnitTorus) : ⇑(diffRow hG ht x) =ᵐ[(volume : Measure UnitTorus)]
    fun z => conj (bridgeKernel G t (x,z)) := by
  filter_upwards [Lp.coeFn_sub (corrVector hG (half_pos ht) x) (corrVector hG ht x),
    corrVector_ae hG (half_pos ht) x,corrVector_ae hG ht x] with z hz h₁ h₂
  rw [diffRow,hz,Pi.sub_apply,h₁,h₂,bridgeKernel,map_sub]

theorem diffRow_inner (f : UnitTorusL2) :
    (fun x => ⟪diffRow hG ht x,f⟫_ℂ) =ᵐ[(volume : Measure UnitTorus)]
      ⇑(diff (matrixHeat G hG) t f) := by
  rw [diff,ContinuousLinearMap.sub_apply]
  filter_upwards [Lp.coeFn_sub (Screen.corr (matrixHeat G hG) (t/2) f)
    (Screen.corr (matrixHeat G hG) t f),corrVector_inner hG (half_pos ht) f,
    corrVector_inner hG ht f] with x hx h₁ h₂
  rw [hx,Pi.sub_apply,diffRow,inner_sub_left,h₁,h₂]

variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (ha : y.a = matrixHeat G hG)

def quarterVector (x : UnitTorus) :=
  y.reserved (le_refl (1/4:ℝ)) (physicalHeatVector y.strip_pos x)

theorem quarter_inner (f : UnitTorusL2) :
    (fun x => ⟪y.quarterVector x,f⟫_ℂ) =ᵐ[(volume : Measure UnitTorus)]
      ⇑(y.quarterOperator f) := by
  simp only [quarterVector,y.reserved_symmetric]
  exact (physicalHeat_apply_eventuallyEq_inner _ _).symm

theorem quarter_sandwich (ω : Ω) (x z : UnitTorus) :
    y.rawKernel (le_refl (1/4:ℝ)) ω (x,z) =
      (y.S:ℂ) * ⟪y.quarterVector x,(y.G ω - y.a.shortGreen y.s) (y.quarterVector z)⟫_ℂ := by
  simp only [rawKernel,physicalHeatSmoothedKernel,ContinuousLinearMap.mul_apply,
    ← y.reserved_symmetric,quarterVector,Stay.potential,unsmoothed,neg_smul,smul_neg,neg_neg,
    ContinuousLinearMap.smul_apply,inner_smul_right]

theorem quarter_row (x : UnitTorus) (ha : y.a = matrixHeat G hG) :
    y.quarterVector x = adjust y.a y.S (diffRow hG (half_pos y.positive) x) := by
  have hc : Continuous y.quarterVector := (y.reserved _).continuous.comp (continuous_physicalHeatVector _)
  have hd : Continuous (diffRow hG (half_pos y.positive)) :=
    (corrVector_continuous _ _).sub (corrVector_continuous _ _)
  apply ext_inner_right ℂ
  intro f
  rw [adjust_sym _ y.positive]
  have he := y.quarter_inner f
  rw [y.quarter_factor,ContinuousLinearMap.mul_apply,
    show diff y.a (y.S/2) = diff (matrixHeat G hG) (y.S/2) by rw [ha]] at he
  exact congrFun (Measure.eq_of_ae_eq (he.trans (diffRow_inner hG (half_pos y.positive) _).symm)
    (hc.inner continuous_const) (hd.inner continuous_const)) x

end Critical.Trajectory.FirstContact.Contact
