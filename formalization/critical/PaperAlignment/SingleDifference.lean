import PaperAlignment.ReadoutRecovery

/-! The two masses use precisely the given observation plan. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000

namespace Trajectory.Chart
open FirstContact
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u ρ : ℝ} {q : Chart} {ν : ℝ → Law}

theorem FixedObservations.single_difference (h : q.FixedObservations φ W u ρ)
    (hν : WindowLimit φ W u ν) : ∀ m₁ m₂, Tendsto (fun i =>
       (∫ x, paperJ h.d.s.n h.d.s.b h.d.s.β h.d.s.ι (scale i) x ∂(ν m₂ : Measure Fourier)) -
       (∫ x, paperJ h.d.s.n h.d.s.b h.d.s.β h.d.s.ι (scale i) x ∂(ν m₁ : Measure Fourier)))
      atTop (𝓝 (m₂-m₁)) := by
  letI := levyProkhorov_complete Fourier
  obtain ⟨s,m,t,e⟩ := h.alarms
  obtain ⟨obs,ho⟩ := (q.approx_identified φ W u h.d s m h.comparison.single
    (q.genuine φ W u h.continuation) t e (h.ranges.available s m t.basis)).paper_observable
  let V := Seed.copy W 0
  let S := scheme (q.model φ V) φ V u
  have hc := h.continuation.path.control
  have ht := h.short.localTests.heat.short.physical.screened.recorded.experiments.trials
  let data : LocalEstimates φ V lawHomeo S u MatrixProbe.law := {
    cutoff := rfl
    width := rfl
    law := fun _ _ => lawHomeo.apply_symm_apply _
    metric := ScaledLP.BL
    approximation := hc.approximation
    compare := S.comparison_of_lifts h.comparison.pairs.aligned.lifts
    probes := h.screen.some.stays.stays.control hc
    rate := q.rate/2
    positive := half_pos hc.rate
    error := ⟨1,zero_le_one,Eventually.of_forall fun _ => le_of_eq (one_mul _).symm⟩
    modified := trials_to_modified lawHomeo S ht
    observable := obs }
  intro m₁ m₂
  have hm := mass_difference (Paper.BL.localEstimates φ V S data) (hν.change_noise V) m₁ m₂
  refine hm.congr' ?_
  filter_upwards [ho] with i hi
  change (∫ x, obs.J i x ∂(ν m₂ : Measure Fourier)) -
    (∫ x, obs.J i x ∂(ν m₁ : Measure Fourier)) = _
  rw [hi]
  rfl

end Trajectory.Chart
end Critical
