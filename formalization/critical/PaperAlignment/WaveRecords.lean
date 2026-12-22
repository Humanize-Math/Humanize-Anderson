import PaperAlignment.SingleMass
import PaperAlignment.WaveLossGrowth

/-! Every limiting law has actual dyadic records within the exponential
comparison budget. Their mass displacement is determined by the chart. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000

namespace Trajectory.Chart
open FirstContact
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u ρ : ℝ} {q : Chart} {ν : ℝ → Law}

open Single Shield


theorem FixedObservations.exponential_records (h : q.FixedObservations φ W u ρ)
    (hν : WindowLimit φ W u ν) (hr : 0 < ρ) (z : ℝ) :
    ∃ (i : ℕ → Cutoff) (a : ℕ → ℝ) (x : ℝ),
      Tendsto i atTop (Cutoff.approach u) ∧ Tendsto a atTop (𝓝 x) ∧
      ∀ᶠ k in atTop, ∀ᶠ n in atTop, Paper.BL.ld (ν z)
        ((q.Mark (i n) (a n) k).law φ (Seed.copy W 0)) ≤ Real.exp (-(ρ/4)*scale k) := by
  letI := levyProkhorov_complete Fourier
  obtain ⟨s,m,t,e⟩ := h.alarms
  obtain ⟨obs,_⟩ := (q.approx_identified φ W u h.d s m h.comparison.single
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
  obtain ⟨p,⟨i,a,x,hi,hx,hl⟩,hp⟩ := window_representation data (hν.change_noise V) z
  have ha := (physical_estimates φ V lawHomeo S data).finite.approximation
  refine ⟨i,a,x,hi,hx,?_⟩
  filter_upwards [hp] with k hk
  let X := lawHomeo.symm (ν z)
  have he : S.error k < Real.exp (-(ρ/4)*scale k) := by
    change Real.exp (-(q.rate/2)*scale k) < _
    exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right (by linarith [h.speed]) (scale_pos k))
  have hw := (ha.coarse_cont k).continuousAt.tendsto.comp (tendsto_pi_nhds.mp hl k)
  filter_upwards [(tendsto_const_nhds (x := X) |>.dist hw).eventually
    (gt_mem_nhds (hk.trans_lt he))] with n hn
  change Paper.BL.ld (ν z) ((q.point k (q.testPoint (i n) (a n) k)).law φ V) ≤ _
  rw [q.testPoint_law φ V u]
  apply (Paper.BL.le_iff _ _).mpr
  intro f hf
  have h₀ := data.metric X (S.coarse k (S.data (i n) (a n) k)) f hf.cont hf.1 hf.2
  rw [show lawHomeo X = ν z from lawHomeo.apply_symm_apply _] at h₀
  exact h₀.trans (le_of_lt hn)

end Trajectory.Chart
end Critical
