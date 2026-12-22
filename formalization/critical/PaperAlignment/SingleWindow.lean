import PaperAlignment.SingleFinite
import PaperAlignment.SingleKernel

/-! Part II, §19. Transfer the terminal variance bound through the joint
absolute comparison and the bounded Lipschitz limit, for every mass. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1350000

namespace Trajectory.Chart
open FirstContact
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u ρ : ℝ} {q : Chart} {ν : ℝ → Law}

open Single Shield

def FixedObservations.Controlled (h : q.FixedObservations φ W u ρ) : Prop :=
  ∃ (s : Seed.Plan h.d.s.β) (m : Method s.setup),
    q.Alarms φ W u h.B s m ∧ q.TerminalVariance φ W u h.d s m h.B ∧
    Nonempty (Alarm.Family m) ∧ h.d.s.β ≤ 10*s.δ ∧ s.δ ≤ h.d.s.β ∧ 103 < m.H ∧ q.L = 2 ∧
    ∃ J A : ℝ, (∃ (r : Contact.Rates) (e : Method.TailRange) (H : ℝ),
      Method.Tilt.Data W φ m q.L h.B J A r e H) ∧ ∀ U, 0 < U → q.Sampled φ W u s m h.B U (Method.Half.Domain W φ m q.L h.B J A)

theorem FixedObservations.single_concentration (h : q.FixedObservations φ W u ρ)
    (hv : h.Controlled) (hν : WindowLimit φ W u ν) (z : ℝ) :
    ∃ C : ℝ, ∀ᶠ j in atTop, deviation (ν z)
      (paperJ h.d.s.n h.d.s.b h.d.s.β h.d.s.ι (scale j)) ≤ C * scale j ^ (-(1/4:ℝ)) := by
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
  refine window_deviation (Paper.BL.localEstimates φ V S data) (hν.change_noise V)
    _ ho ?_ z
  intro i a x hi hx
  obtain ⟨s',m',t',hv',_⟩ := hv
  obtain ⟨D,hD⟩ := q.finite_concentration φ W u h.d s' m' h.comparison.single
    (q.genuine φ W u h.continuation) t' hv' (h.ranges.available s' m' t'.basis) i a x hi hx
  refine ⟨D,?_⟩
  filter_upwards [hD] with j hj
  filter_upwards [hj] with n hn
  change deviation (lawHomeo (S.coarse j (S.data (i n) (a n) j))) _ ≤ _
  rw [← q.testPoint_law φ V u (i n) (a n) j]
  exact hn

theorem FixedObservations.mass_rate (h : q.FixedObservations φ W u ρ)
    (hv : h.Controlled) (hν : WindowLimit φ W u ν) {l : ℕ} (hb : h.d.s.b = Single.b l)
    (hβ : h.d.s.β = Single.beta l) (hi : h.d.s.ι = iota l) (hn : h.d.s.n = 25001) (z : ℝ) :
    MassRate (ν z) l := by
  have he := h.single_concentration hv hν z
  rw [hb,hβ,hi,hn] at he
  exact he

end Trajectory.Chart
end Critical
