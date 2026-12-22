import Critical.ShortSpatialSensor

/-! The inverse-weighted test vector uses the continuous representative
of the quarter heat. Its squared L² norm is exactly a second moment
against the spatial probability, with no exceptional samples. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 410000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (y' : ShortAt b (N^(1/50:ℝ)*w))

variable (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

local notation "d₀" => y.random hw h₁ z
local notation "τ" => (volume : Measure UnitTorus)
local notation "μ₀" => (normalProduct P : Measure (Ω × ℝ))
local notation "ν₀" => (spatialLaw hw : Measure UnitTorus)

def inputValue (ω : Ω × ℝ) (x : UnitTorus) :=
  ⟪sensor hw z x,(d₀).V ω (d₀).ψ⟫_ℂ

theorem input_meas : Measurable (Function.uncurry (y.inputValue hw h₁ z)) := by
  have hh : Continuous (fun p : UnitTorusL2 × UnitTorusL2 => ⟪p.1,p.2⟫_ℂ) :=
    continuous_fst.inner continuous_snd
  exact hh.measurable.comp (((sensor_cont hw z).measurable.comp measurable_snd).prodMk
    (((d₀).measurableV _).comp measurable_fst))

theorem input_ae (ω : Ω × ℝ) :
    ∀ᵐ x ∂τ, quarter w z ((d₀).V ω (d₀).ψ) x = y.inputValue hw h₁ z ω x :=
  sensor_ae hw z _

def liftedInput (ω : Ω × ℝ) (x : UnitTorus) :=
  y.inputValue hw h₁ z ω x / (weight₁₀ w x : ℂ)

theorem lifted_mem (ω : Ω × ℝ) : MemLp (y.liftedInput hw h₁ z ω) 2 τ := by
  have hh : Continuous (y.inputValue hw h₁ z ω) :=
    (sensor_cont hw z).inner continuous_const
  have hc : Continuous (y.liftedInput hw h₁ z ω) :=
    hh.div (Complex.continuous_ofReal.comp (weight_cont hw)) fun x =>
      Complex.ofReal_ne_zero.mpr (weight_pos hw x).ne'
  exact hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def spatialVector (ω : Ω × ℝ) : UnitTorusL2 :=
  (y.lifted_mem hw h₁ z ω).toLp _

theorem spatial_split (ω : Ω × ℝ) :
    ∀ᵐ x ∂τ, quarter w z ((d₀).V ω (d₀).ψ) x =
      (weight₁₀ w x : ℂ) * y.spatialVector hw h₁ z ω x := by
  filter_upwards [y.input_ae hw h₁ z ω,(y.lifted_mem hw h₁ z ω).coeFn_toLp] with x hx hy
  rw [hx,spatialVector,hy,liftedInput,mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr
    (weight_pos hw x).ne')]

def scalarSample (p : (Ω × ℝ) × UnitTorus) :=
  Real.sqrt (squareMass w) * ‖y.liftedInput hw h₁ z p.1 p.2‖ / (weight₁₀ w p.2 * b.p.g)

theorem scalar_meas : Measurable (y.scalarSample hw h₁ z) := by
  have hh : Measurable (fun p : (Ω × ℝ) × UnitTorus => weight₁₀ w p.2) :=
    (weight_cont hw).measurable.comp measurable_snd
  have hg := (y.input_meas hw h₁ z).div (Complex.continuous_ofReal.measurable.comp hh)
  exact (measurable_const.mul hg.norm).div (hh.mul measurable_const)

private theorem normalize {m g t : ℝ} (hm : 0 < m) (hg : 0 < g) (ht : 0 < t) (v : ℝ) :
    g^2 * (t^2 / m * (Real.sqrt m * v / (t*g))^2) = v^2 := by
  rw [div_pow,mul_pow,Real.sq_sqrt hm.le]
  field_simp
  ring

theorem spatial_size (ω : Ω × ℝ) :
    ‖y.spatialVector hw h₁ z ω‖^2 = b.p.g^2*(∫ x, y.scalarSample hw h₁ z (ω,x)^2 ∂ν₀) := by
  rw [← spatial_sq,spatial_average,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(y.lifted_mem hw h₁ z ω).coeFn_toLp] with x hx
  rw [spatialVector,hx]
  exact (normalize (mass_pos hw) b.p.g_positive (weight_pos hw x) _).symm

end Critical.ShortTest.ShortAt
