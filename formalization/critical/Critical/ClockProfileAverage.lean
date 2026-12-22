import Critical.ClockProfileCos
import FixedMass.PhysicalNonlinearFlowTimeMeasurable

/-! Fubini identity for the heat-smoothed effective field. -/
noncomputable section
namespace Critical.TwoLoop.Physical
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 550000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    {β : ℝ} {s : Setup β} {m : Method s} {valid : Course Z m → Prop}
    {v : Visit μ valid} (r : v.Retained) (j : ℕ)




variable {r j} {G : KineticMatrix} {i C D N K δ l u ω a d : ℝ}



open Shield.Alarm.Mass.Force
namespace Projection
variable {x : ℝ} (k : Grid 4)
local notation "w" => Real.exp x
local notation "Edge" => UnitTorus × UnitTorus


local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
variable {V D' : Z → UnitTorusOperator} {H : RealAxis.HeatSymbol} [IsProbabilityMeasure μ]
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))


theorem scale (x : ℝ) :
    (conj (torusHeatSymbol 1 (radiusTime x/16) k) *
      torusHeatSymbol 1 (radiusTime x/16) k)⁻¹ = (Real.exp (rate k*radiusTime x):ℂ) := by
  have he : torusHeatSymbol 1 (radiusTime x/16) k =
      (Real.exp (-(radiusTime x/16) * squareSum (periodicFrequency 1 k)) : ℂ) := by
    rw [torusHeatSymbol, Complex.ofReal_exp]
    push_cast
    rw [neg_mul]
  rw [he,Complex.conj_ofReal,← Complex.ofReal_mul,← Real.exp_add,← Complex.ofReal_inv,
    ← Real.exp_neg,rate]
  congr 2
  ring

theorem representation (x : ℝ) (U : UnitTorusOperator) :
    torusOperatorKernelCoeff U k k =
      ∫ p, read x k p * physicalHeatSmoothedKernel (peeling x) U p ∂ρ := by
  rw [torusOperatorKernelCoeff_eq_inverse_heatIntegral (peeling x),scale,← integral_const_mul]
  simp only [read,wave,mul_assoc]

theorem mixed (h : Inputs V D' H x) :
    ∃ B, Mixed (fun z => physicalHeatSmoothedKernel (peeling x) (V z)) B := by
  obtain ⟨b,hb,hb'⟩ := compact_bound (continuous_physicalHeatVector (L := 1) (peeling x))
  obtain ⟨c,hc⟩ := h.field.bound
  refine ⟨b*(|c| * b),?_,by positivity,?_⟩
  · exact measurable_physicalHeatSmoothedKernel_parameter
      (fun _ : Z × (Edge) => radiusTime x/16) (fun p => p.2.1) (fun p => p.2.2)
      measurable_const (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
      (fun _ => peeling x) (fun p => V p.1) (fun f => (h.measurable f).comp measurable_fst)
  · intro z p
    have hu := (V z).le_opNorm (physicalHeatVector (peeling x) p.2)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (hb' _) (hu.trans
      (mul_le_mul ((hc z).trans (le_abs_self _)) (hb' _) (norm_nonneg _) (abs_nonneg _)))
      (norm_nonneg _) hb)

def mean (μ : Measure Z) (V : Z → UnitTorusOperator) (x : ℝ) (p : Edge) : ℂ :=
  ∫ z, physicalHeatSmoothedKernel (peeling x) (V z) p ∂μ

def mode (μ : Measure Z) (V : Z → UnitTorusOperator) (k : Grid 4) :=
  ∫ z, obs k (V z) ∂μ

theorem check_mean (h : Inputs V D' H x) {f : Edge → ℂ} (hf : Continuous f) :
    Integrable (fun p => f p*mean μ V x p) ρ := by
  obtain ⟨a,ha⟩ := mixed h
  obtain ⟨b,hb,hb'⟩ := compact_bound hf
  have hh : CBound f b := ⟨hf.measurable,hb,hb'⟩
  exact (hh.product (ha.average μ)).integrable

theorem observed (h : Inputs V D' H x) :
    mode μ V k = (∫ p, read x k p*mean μ V x p ∂ρ).re := by
  obtain ⟨a,ha⟩ := mixed h
  obtain ⟨b,hb,hb'⟩ := compact_bound (read_cont k x)
  have hh : CBound (read x k) b := ⟨(read_cont k x).measurable,hb,hb'⟩
  have he := ha.unweighted (μ := μ) (ν := ρ) hh
  unfold mean
  rw [← he]
  refine Eq.trans ?_ (integral_re (μ := μ) (ha.contracted hh ρ).integrable)
  apply integral_congr_ae
  filter_upwards with z
  rw [Mixed.against,← representation]
  rfl

end Projection

end Critical.TwoLoop.Physical
