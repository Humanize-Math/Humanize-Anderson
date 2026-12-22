import PaperAlignment.BoundedLocal
import PaperAlignment.ReadoutMeasured
import Critical.PathFixedResult
import Critical.ReadMass

/-! Keep the observable tied to the same chart as the comparison estimates.
All masses and both measures in the difference use the same constants. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000

/-- Formula (readout) with both the dyadic bound and the limit in §14.
Only the difference of the expectations is asserted to converge. -/
def PaperMassRecovery (ν : ℝ → Law) : Prop :=
  ∃ (c b β ι : ℝ) (n : ℕ), 0 < c ∧ 0 < ι ∧ ι < β ∧ β < b ∧
    40*ι < (β/10)/4 ∧ 8*β < ((n:ℝ)-1)*ι ∧
    16*b + 4*β + 4*ι < c/2 ∧
    (∀ᶠ i in atTop, let N := scale i
      2*Real.exp (-b*N)^2 ≤ Real.exp (-β*N)^2 ∧
      Continuous (paperJ n b β ι N) ∧
      (∀ x, |paperJ n b β ι N x| ≤ Real.exp (c*N/2)) ∧
      (∀ x y, |paperJ n b β ι N x - paperJ n b β ι N y| ≤
        Real.exp (c*N/2)*dist x y)) ∧
    ∀ m₁ m₂, Tendsto (fun i =>
      (∫ x, paperJ n b β ι (scale i) x ∂(ν m₂ : Measure Fourier)) -
      (∫ x, paperJ n b β ι (scale i) x ∂(ν m₁ : Measure Fourier)))
      atTop (𝓝 (m₂-m₁))

namespace Trajectory.Chart
open FirstContact
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u ρ : ℝ} {q : Chart} {ν : ℝ → Law}

theorem FixedObservations.paper_recovery (h : q.FixedObservations φ W u ρ)
    (hν : WindowLimit φ W u ν) : PaperMassRecovery ν := by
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
  let d := h.d.linked s
  refine ⟨q.rate/2,d.s.b,d.s.β,d.s.ι,d.s.n,half_pos hc.rate,
    d.s.positive,d.s.damping,d.s.intermediate,d.damping,d.order,d.s.margin,?_,?_⟩
  · filter_upwards [ho,separated d.s.intermediate] with i hi hi'
    dsimp only
    rw [← hi]
    exact ⟨hi',obs.continuous i,obs.bound i,obs.lip i⟩
  · intro m₁ m₂
    have hm := mass_difference (Paper.BL.localEstimates φ V S data) (hν.change_noise V) m₁ m₂
    refine hm.congr' ?_
    filter_upwards [ho] with i hi
    change (∫ x, obs.J i x ∂(ν m₂ : Measure Fourier)) -
      (∫ x, obs.J i x ∂(ν m₁ : Measure Fourier)) = _
    rw [hi]

end Trajectory.Chart
end Critical
