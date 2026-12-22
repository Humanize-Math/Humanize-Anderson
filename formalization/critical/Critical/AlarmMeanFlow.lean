import Critical.AlarmMeanWindow

/-! Exact smooth mean equation. The constant mass of the
covariance is split off before replacing the connector trace. -/
noncomputable section
namespace Critical.Shield.Alarm
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {κ c H J : ℝ} {p : Course (Space Ω) m} {j : ℕ}

namespace Mass

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V : Z → UnitTorusOperator}

def damping (a : RealAxis.HeatSymbol) (x : ℝ) :=
  freeHeatSymbol (radiusTime x) (a.ω 0)

def fluctuation (μ : Measure Z) (V : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x : ℝ) :=
  ∫ z, centeredEnergy a x (∫ y, Kernel.constant V y ∂μ) (V z) ∂μ

def offset (μ : Measure Z) (V : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x b : ℝ) :=
  radiusTime x * fluctuation μ V a x - 2*normalized a (radiusTime x)*b

theorem damping_bounds (a : RealAxis.HeatSymbol) (x : ℝ) :
    0 < damping a x ∧ damping a x ≤ 1 ∧ |damping a x-1| ≤ radiusTime x := by
  have hh : a.ω 0 ≤ 1 := by
    simpa [frequency,squareSum,periodicFrequency,gridPoint] using a.upper 0
  have hd : damping a x ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Mass.pos x).le) (a.pos _).le)
  refine ⟨Real.exp_pos _,hd,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr hd)]
  unfold damping freeHeatSymbol
  linarith only [Real.add_one_le_exp (-radiusTime x * a.ω 0),
    mul_le_mul_of_nonneg_left hh (Mass.pos x).le]

theorem fluctuation_eq (μ : Measure Z) [IsProbabilityMeasure μ]
    (V : Z → UnitTorusOperator) (a : RealAxis.HeatSymbol) (x : ℝ)
    (hs : ∀ z u v, ⟪V z u,v⟫_ℂ = ⟪u,V z v⟫_ℂ)
    (hi : Integrable (Kernel.constant V) μ)
    (hj : Integrable (Kernel.constant (fun z => V z * connector a x * V z)) μ) :
    fluctuation μ V a x =
      (∫ z, Kernel.constant (fun w => V w * connector a x * V w) z ∂μ) -
        Mass.factor a x*(∫ z, Kernel.constant V z ∂μ)^2 := by
  let m := ∫ z, Kernel.constant V z ∂μ
  let f := Kernel.constant (fun z => V z * connector a x * V z)
  have he (z) : centeredEnergy a x m (V z) =
      f z - 2*Mass.factor a x*m*Kernel.constant V z + Mass.factor a x*m^2 :=
    centeredEnergy_eq a x m (V z) (hs z)
  change (∫ z, centeredEnergy a x m (V z) ∂μ) = _
  simp_rw [he]
  have h₀ : Integrable (fun z => f z - 2*Mass.factor a x*m*Kernel.constant V z) μ :=
    hj.sub (hi.const_mul _)
  unfold f at h₀ ⊢
  rw [integral_add h₀ (integrable_const _),
    integral_sub hj (hi.const_mul _),integral_const_mul,integral_const,
    measureReal_univ_eq_one,one_smul]
  unfold m
  ring

end Mass

namespace Visit.Retained
variable (r : v.Retained) (h : v.p.Origin W φ L B)

include h in
theorem level_regular (j : ℕ) (hj : j ≤ r.k) :
    ContinuousOn (r.level j) (Icc (r.logRadius j) (r.logRadius (j+1))) ∧
    ∀ x ∈ Ioo (r.logRadius j) (r.logRadius (j+1)),
    HasDerivAt (r.level j)
      (2*r.level j x + 2*damping v.p.a x*(r.level j x)^2 +
        2*normalized v.p.a (radiusTime x) * r.profile j x +
        offset (law P : Measure (Space Ω)) (r.field j x) v.p.a x (r.profile j x)) x ∧
    HasDerivAt (r.profile j)
      (2*triple (law P : Measure (Space Ω)) (r.field j x) v.p.a x +
        8*damping v.p.a x*r.level j x*r.profile j x) x := by
  obtain ⟨G,hG,hk,ha⟩ := h.reference j
  have hd : (v.p.pre j).ref.D = v.p.a.D := by
    rw [ha,hk,matrixKinetic_eq_heat]
  have hu := h.bounded j ((hj.trans r.prior).trans v.inside.le)
  have hc := div_nonneg q.setup.bound (micro_pos h.start.hl h.start.hb v.p.i).le
  let p := r.xMoment h.regular hj hd hc hu
  let b := r.yMoment h.regular hj hd hc hu
  let μ := (law P : Measure (Space Ω))
  have ht : Continuous radiusTime := by unfold radiusTime; fun_prop
  refine ⟨ht.continuousOn.mul (p.mean_cont (μ := μ)),?_⟩
  intro x hx
  have hx' := Ioo_subset_Icc_self hx
  have hs := r.field_symm h hj hx'
  constructor
  · have he := fluctuation_eq μ (r.field j x) v.p.a x hs (p.int hx') (b.int hx')
    change fluctuation μ _ _ _ = (∫ z, r.Y j x z ∂μ) -
        Mass.factor v.p.a x*(∫ z, r.X j x z ∂μ)^2 at he
    have hh := p.mean_deriv b (μ := μ) (fun _ hx => r.mode_deriv h.regular hj hd hx) hx
    convert (radius_deriv x).mul hh using 1
    unfold Mass.offset level
    unfold μ at he
    rw [he]
    change 2* (radiusTime x * ∫ z, r.X j x z ∂μ) +
      2*damping v.p.a x*(radiusTime x * ∫ z, r.X j x z ∂μ)^2 +
      2*normalized v.p.a (radiusTime x) * r.profile j x +
      (radiusTime x * ((∫ z, r.Y j x z ∂μ) -
        Mass.factor v.p.a x*(∫ z, r.X j x z ∂μ)^2) -
        2*normalized v.p.a (radiusTime x)*r.profile j x) = _
    unfold damping Mass.factor
    ring
  · have hh := p.variance_deriv b (μ := μ) (fun _ hx => r.mode_deriv h.regular hj hd hx) hx
    rw [p.split b hx' (Mass.factor v.p.a x)] at hh
    rw [triple_eq _ _ _ _ hs]
    change HasDerivAt (r.profile j) (2*connected μ (r.X j x) (r.Y j x)
      (Mass.factor v.p.a x) + 8*damping v.p.a x*r.level j x*r.profile j x) x
    convert hh using 1
    unfold damping level profile X Mass.factor μ
    ring

end Visit.Retained
end Critical.Shield.Alarm
