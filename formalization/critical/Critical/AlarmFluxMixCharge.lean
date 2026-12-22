import Critical.AlarmFluxMixHeat

/-! A charge includes the unheated scalar mode and any later
heated entry. Both are measured in units of the outer radius. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Method Set Mass
open scoped ComplexConjugate ENNReal FixedMass Topology InnerProductSpace NNReal
local instance AlarmFluxMixChargeInstFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance AlarmFluxMixChargeInstTopo : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance AlarmFluxMixChargeInstIsPr : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ] {V U : Z → UnitTorusOperator}


open Trajectory.FirstContact.Contact
open Collar Scan
variable {H b w A t x : ℝ}

def Charge (ν : Measure Z) (V : Z → UnitTorusOperator) (x A : ℝ) : Prop :=
  |∫ z, (⟪unitVector,V z unitVector⟫_ℂ).re ∂ν| ≤ A ∧
  ∀ y, x ≤ y → Real.exp y ≤ 1/2 → ∀ p l, (∫ z, |heatPoint y p l (V z)| ∂ν) ≤ A

omit [IsProbabilityMeasure μ] in
theorem Charge.mono {B : ℝ} (h : Charge μ V x A) (he : A ≤ B) :
    Charge μ V x B :=
  ⟨h.1.trans he,fun y hy hs p l => (h.2 y hy hs p l).trans he⟩

def toll (C A : ℝ) := C*(A+Real.sqrt A)

theorem heat_charge (hb : 0 < b) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {V : Z → UnitTorusOperator} {x A : ℝ}, 0 ≤ A → HeatBudget.Controlled V →
      let K := fun z => (radiusTime x)⁻¹ • raw (Force.eighth x) (V z)
      (∀ z p l, |K z (p,l)| ≤ H*(Real.exp x)⁻¹^6*edge b (Real.exp x) p l) →
      (∀ p l, (∫ z, |envelopeAt K id (Real.exp x) p l z| ∂μ) ≤ A) →
      Charge μ V x (toll C A) := by
  obtain ⟨C,hC,hc⟩ := resmooth hb hH
  obtain ⟨D,hD,hd⟩ := first_error
  refine ⟨max C D,by positivity,?_⟩
  intro Z _ μ _ V x A ha hv K hk ht
  exact ⟨(hd (Real.exp_pos _) ha (Force.eighth x) V hv ht).trans (mul_le_mul
      (le_max_right _ _) (le_add_of_nonneg_right (Real.sqrt_nonneg _)) ha (by positivity)),
    fun y hy hs p l => (hc hy hs ha hv.meas hk ht p l).trans (mul_le_mul
      (le_max_left _ _) (le_add_of_nonneg_left ha) (Real.sqrt_nonneg _) (by positivity))⟩

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ}

theorem heat_moments (r : Scan.Track v) (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (y : ℝ) (p l : UnitTorus) :
    let a := r.logRadius j
    let b := r.logRadius (j+1)
    let e := heatPoint y p l
    Nonempty (Moment a b (fun t z => e (J r j t z))) ∧
    Nonempty (Moment a b (fun t z => e (velocity r j t z))) ∧
    ∀ x ∈ Ioo a b, ∀ z, HasDerivAt (fun t => e (J r j t z))
      (e (velocity r j x z)) x := by
  intro a b e
  obtain ⟨C,hC,hb⟩ := bounded r h hj
  have hf (z) : ContinuousOn (fun s => r.field j s z) (Icc (r.logRadius j) (r.logRadius (j+1))) :=
    fun s hs => (r.flow h hj hs z).continuousWithinAt
  have hm (z) : ContinuousOn (fun s => J r j s z) (Icc (r.logRadius j) (r.logRadius (j+1))) :=
    Flux.continuous h (hj.trans r.prior) z true
  have hv (z) : ContinuousOn (fun s => velocity r j s z) (Icc (r.logRadius j) (r.logRadius (j+1))) :=
    (((hm z).mul (continuous_connector _).continuousOn).mul (hf z)).add
      (((hf z).mul (continuous_connector _).continuousOn).mul (hm z))
  refine ⟨⟨⟨‖e‖*C,by positivity,?_,?_,?_⟩⟩,
    ⟨⟨‖e‖*C,by positivity,?_,?_,?_⟩⟩,?_⟩
  · intro x hx z
    rw [← Real.norm_eq_abs]
    exact (e.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hb _ hx z).1) (norm_nonneg _))
  · intro x hx
    exact (Complex.continuous_re.measurable.comp ((innerSL ℂ (Force.H y p)).measurable.comp (J_meas r h hj hx (Force.H y l)))).const_mul ((Real.exp y)^4)
  · exact fun z => e.continuous.comp_continuousOn (hm z)
  · intro x hx z
    rw [← Real.norm_eq_abs]
    exact (e.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hb _ hx z).2) (norm_nonneg _))
  · intro x hx
    exact (Complex.continuous_re.measurable.comp ((innerSL ℂ (Force.H y p)).measurable.comp (velocity_meas r h hj hx (Force.H y l)))).const_mul ((Real.exp y)^4)
  · exact fun z => e.continuous.comp_continuousOn (hv z)
  · intro x hx z
    have hh := Ioo_subset_Icc_self hx
    rw [← velocity_eq r h hj hh z]
    exact e.hasFDerivAt.comp_hasDerivAt x (Flux.derivative h (hj.trans r.prior) hh z true)



end Critical.Shield.Alarm.OffBall.Source.Mark

