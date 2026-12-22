import Critical.ClockFrozenSymbol

/-! Averaging the real first variation and retaining an independent summable half-heat leg. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Frozen
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}

open Character Quadrature Return.Difference
variable {G J : KineticMatrix} {η : ℝ}

variable {d B : ℝ}

theorem connector_sum (r : Rule G (radiusTime x) d) (hJ : ∀ i j, |J i j| ≤ η) :
    Summable (fun k => |connector G J x k|) :=
  .of_norm_bounded _ (r.ordinary.summable.mul_left (8*η*radiusTime x)) (fun k => by
    simpa only [Real.norm_eq_abs,abs_abs] using connector_bound r.wide hJ x k)

theorem weighted (r : Rule G (radiusTime x) d) (hg : 1/2 ≤ Real.sqrt G.det)
    (hJ : ∀ i j, |J i j| ≤ η) {Y : Grid 4 → ℝ} {w : ℝ}
    (hs : HasSum (fun k => connector G J x k * Y k) w)
    (hy : ∀ k, gauss G (radiusTime x) (1/2) k * |Y k| ≤ B) :
    |w| ≤ 1088*η*B/radiusTime x := by
  have ht := r.time
  have he := (abs_nonneg _).trans (hJ 0 0)
  have hn := (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)).trans (hy 0)
  have hh := Triple.even_sum r
  have hc : radiusTime x ^ 2 * (∑' l, gauss G (radiusTime x) (1/2) l) ≤ 136 := by
    have hp : 0 ≤ ∑' l, gauss G (radiusTime x) (1/2) l := tsum_nonneg fun _ => (Real.exp_pos _).le
    have hu := hh.2
    unfold wt at hu
    linarith only [hu,mul_le_mul_of_nonneg_right hg (mul_nonneg (sq_nonneg (radiusTime x)) hp)]
  rw [← hs.tsum_eq,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hs.summable.norm).trans
    ((hs.summable.norm.tsum_le_tsum ?_ (hh.1.mul_left (8*η*radiusTime x*B))).trans ?_)
  · intro k
    rw [Real.norm_eq_abs,abs_mul]
    refine (mul_le_mul_of_nonneg_right (connector_bound r.wide hJ x k) (abs_nonneg _)).trans ?_
    rw [FourPoint.half_gauss]
    have h := mul_le_mul_of_nonneg_left (hy k)
      (mul_nonneg (show 0 ≤ 8*η*radiusTime x by positivity)
        (show 0 < gauss G (radiusTime x) (1/2) k from Real.exp_pos _).le)
    linarith only [h]
  rw [tsum_mul_left,le_div_iff₀ ht]
  linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ 8*η*B by positivity)]

def sumPart (G J : KineticMatrix) (x : ℝ) (V : UnitTorusOperator) (m : Grid 4) :=
  ∑' l, connector G J x l * ‖torusOperatorKernelCoeff V l m‖^2

theorem series (r : Rule G (radiusTime x) d) (hJ : ∀ i j, |J i j| ≤ η)
    (U : UnitTorusOperator) (m : Grid 4) :
    HasSum (fun k => connector G J x k * ‖torusOperatorKernelCoeff U k m‖^2)
      (sumPart G J x U m) := by
  refine Summable.hasSum (.of_norm_bounded _ ((connector_sum r hJ).mul_right (‖U‖^2)) ?_)
  intro k
  rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_norm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (FourPoint.sample_norm (V:=fun _ : Unit => U) (k,m) ()) 2) (abs_nonneg _)

theorem average_series (hi : Inputs V D a x) (r : Rule G (radiusTime x) d)
    (hJ : ∀ i j, |J i j| ≤ η) (μ : Measure Z) [IsProbabilityMeasure μ] (m : Grid 4)
    {F : Z → ℝ} (hf : Measurable F) (hb : ∀ z, |F z| ≤ B) :
    HasSum (fun k => connector G J x k * (∫ z, F z * ‖sample V (k,m) z‖^2 ∂μ))
      (∫ z, F z * sumPart G J x (V z) m ∂μ) := by
  obtain ⟨A,hA⟩ := hi.field.bound
  let f (k : Grid 4) (z : Z) := connector G J x k * (F z * ‖sample V (k,m) z‖^2)
  have hm (k) : Measurable (f k) :=
    measurable_const.mul (hf.mul ((sample_bound hi (k,m)).choose_spec.meas.norm.pow_const _))
  have hs : HasSum (fun k => ∫ z, f k z ∂μ) (∫ z, F z * sumPart G J x (V z) m ∂μ) := by
    refine hasSum_integral_of_dominated_convergence (F := f)
      (fun k _ => |connector G J x k| * (B * A^2)) (fun k => (hm k).aestronglyMeasurable)
      ?_ (.of_forall fun _ => (connector_sum r hJ).mul_right _)
      (integrable_const _) (.of_forall fun z => ?_)
    · intro k
      filter_upwards with z
      simp only [f,Real.norm_eq_abs,abs_mul,abs_pow,abs_norm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hb z)
        (pow_le_pow_left₀ (norm_nonneg _) ((FourPoint.sample_norm (k,m) z).trans (hA z)) _)
        (sq_nonneg _) ((abs_nonneg _).trans (hb z))) (abs_nonneg _)
    · exact ((series r hJ (V z) m).mul_left (F z)).congr_fun fun k => by
        unfold f Character.sample
        ring
  simpa only [f,integral_const_mul] using hs

theorem integrable_series (hi : Inputs V D a x) (r : Rule G (radiusTime x) d)
    (hJ : ∀ i j, |J i j| ≤ η) (μ : Measure Z) [IsProbabilityMeasure μ] (m : Grid 4) :
    Integrable (fun z => sumPart G J x (V z) m) μ := by
  obtain ⟨A,hA⟩ := hi.field.bound
  refine (integrable_const ((∑' k, |connector G J x k|)*A^2)).mono' ?_ (.of_forall fun z => ?_)
  · refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset (Grid 4)))
      (f := fun t z => ∑ k ∈ t, connector G J x k * ‖Character.sample V (k,m) z‖^2)
      (fun t => ?_) (.of_forall fun z => series r hJ (V z) m)
    exact (Finset.measurable_sum _ fun k _ => measurable_const.mul
      ((sample_bound hi (k,m)).choose_spec.meas.norm.pow_const _)).aestronglyMeasurable
  · have hs := series r hJ (V z) m
    rw [← hs.tsum_eq,← tsum_mul_right]
    refine (norm_tsum_le_tsum_norm hs.summable.norm).trans
      (hs.summable.norm.tsum_le_tsum ?_ ((connector_sum r hJ).mul_right _))
    intro k
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_norm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      ((FourPoint.sample_norm (V:=V) (k,m) z).trans (hA z)) _) (abs_nonneg _)

end Critical.TwoLoop.Physical.Frozen
