import Critical.ContactMean

/-! The random kernel before subtraction of the mean. Compute the
expectation after evaluation on heat vectors, avoiding operator-valued
Bochner integration. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Filter
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)
  {c : ℝ} (hc : c ≤ 1/4)

def rawKernel (ω : Ω) (p : UnitTorus × UnitTorus) :=
  physicalHeatSmoothedKernel y.strip_pos
    (y.reserved hc * potential y.unsmoothed y.S ω * y.reserved hc) p

def kernelAverage (p : UnitTorus × UnitTorus) :=
  ∫ ω, y.rawKernel hc ω p ∂(Q : Measure Ω)

theorem kernelAverage_eq (p : UnitTorus × UnitTorus) :
    y.kernelAverage Q hc p = physicalHeatSmoothedKernel y.strip_pos
      (y.reserved hc * (y.rawSource Q b).M * y.reserved hc) p := by
  let v := physicalHeatVector (L := 1) y.strip_pos
  let B := y.reserved hc
  have hi := (y.rawSource Q b).integrable_apply (B (v p.2))
  change (∫ ω, ⟪v p.1,B (potential y.unsmoothed y.S ω (B (v p.2)))⟫_ℂ ∂(Q : Measure Ω)) =
    ⟪v p.1,B ((y.rawSource Q b).M (B (v p.2)))⟫_ℂ
  rw [(y.rawSource Q b).M_apply,← B.integral_comp_comm hi,← integral_inner (B.integrable_comp hi)]

theorem expected_is_average :
    y.expected Q b = y.kernelAverage Q (by norm_num : (0:ℝ) ≤ 1/4) := by
  funext p
  rw [y.kernelAverage_eq Q b]
  rfl

theorem density_eq (ω : Ω) (p : UnitTorus × UnitTorus) :
    y.density Q b hc ω p = y.rawKernel hc ω p - y.kernelAverage Q hc p := by
  rw [y.kernelAverage_eq Q b,density,core,Source.W,mul_sub,sub_mul]
  unfold rawKernel physicalHeatSmoothedKernel
  rw [ContinuousLinearMap.sub_apply,inner_sub_right]

theorem raw_measurable (p : UnitTorus × UnitTorus) :
    Measurable (fun ω => y.rawKernel hc ω p) := by
  let B := y.reserved hc
  let v := physicalHeatVector (L := 1) y.strip_pos
  have hv : Continuous (fun x : UnitTorusL2 => ⟪v p.1, B x⟫_ℂ) :=
    continuous_const.inner B.continuous
  exact hv.measurable.comp (potential_meas y.unsmoothed y.S (B (v p.2)))

end Critical.Trajectory.FirstContact.Contact
