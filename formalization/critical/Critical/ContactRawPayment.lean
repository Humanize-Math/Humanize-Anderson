import Critical.ContactDeviationPrice
import Critical.ContactCenteredTail
import Critical.ContactRawKernel

/-! The row test follows from a single deviation estimate for the
uncentered, fully smoothed field. Its constants must be uniform in
the stopping point. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout Stay Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
set_option maxRecDepth 2200

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}

theorem raw_payment {a C U : ℝ} (ha : 0 < a) (hu : 0 ≤ U) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ {K δ : ℝ} (y : Contact Ω δ) (b : Source Q y.d y.S),
      1 ≤ K →
      Source.Deviations Q (y.rawKernel (by norm_num : (0:ℝ) ≤ 1/4)) (Real.sqrt y.S) g U a C →
      Nonempty (Source.Envelope Q (y.density Q b (by norm_num : (0:ℝ) ≤ 1/4)) g K) := by
  filter_upwards [Source.deviation_price (C := C) ha,
    Source.tail_envelope (Q := Q) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hu),
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)] with g hd hh hg ht
  intro K δ y b hK hv
  let hc : (0:ℝ) ≤ 1/4 := by norm_num
  have hw := Real.sqrt_pos.mpr y.positive
  apply hh hw hK (y.measured_density Q b hc)
  have he : y.density Q b hc = fun ω p => y.rawKernel hc ω p -
      ∫ z, y.rawKernel hc z p ∂(Q : Measure Ω) :=
    funext fun ω => funext (y.density_eq Q b hc ω)
  rw [he]
  exact (hv.tail hd).center hw hu hg ht (Source.loss_ge_one hg ht) (y.raw_measurable hc)

end Critical.Trajectory.FirstContact.Contact
