import Critical.PathFixedRange

/-! A chart may now depend on the clipping threshold and all costs
chosen after that threshold. No chart is used at two clipping levels. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory Filter Topology Readout
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 260000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u : ℝ)

namespace Trajectory.Chart
open FirstContact

structure FixedObservations (q : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u ρ : ℝ) where
  d : LocalPlan (q.rate/2)
  power : 63 ≤ d.power
  continuation : q.Continuation φ (Seed.copy W 0) u
  contact : q.RawContacts φ (Seed.copy W 0) u
    (fun f R g K δ => Nonempty (KernelEvidence φ (Seed.copy W 0) f R g K δ)) (Outer.threshold φ)
  speed : ρ ≤ q.rate
  B : ℝ
  ranges : FixedRange φ W d q.L B
  alarms : ∃ s : Seed.Plan d.s.β, ∃ m : Shield.Method s.setup,
    q.Alarms φ W u B s m ∧ q.ApproxIdentifies φ W u d B s m
  comparison : q.TwoPaths φ (Seed.copy W 0) u
  short : q.ExpansionTests φ (Seed.copy W 0) u

def FixedObservationFamily : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ᶠ β in 𝓝[>] (0:ℝ),
    ∃ (q : Chart) (h : q.FixedObservations φ W u ρ), h.d.s.β = β

variable {φ W u} {q : Chart} {ρ : ℝ}

theorem FixedObservations.screen (h : q.FixedObservations φ W u ρ) :
    Nonempty (q.PrefixScreen φ (Seed.copy W 0) u ρ h.d.s.β) := by
  obtain ⟨s,m,t,_⟩ := h.alarms
  have hc := (t.trials h.comparison.single h.continuation (h.ranges.averages m t.basis)).cells
  exact hc.screen h.ranges.seeds h.comparison.single h.continuation h.contact h.speed

theorem FixedObservations.observable (h : q.FixedObservations φ W u ρ) :
    Nonempty (MassObservable lawHomeo
      (scheme (q.model φ (Seed.copy W 0)) φ (Seed.copy W 0) u) (q.rate/2)) := by
  obtain ⟨s,m,t,e⟩ := h.alarms
  exact (q.approx_identified φ W u h.d s m h.comparison.single
    (q.genuine φ W u h.continuation) t e (h.ranges.available s m t.basis)).observable

theorem FixedObservations.estimates (h : q.FixedObservations φ W u ρ) :
    Nonempty (LocalEstimates φ (Seed.copy W 0) lawHomeo
      (scheme (q.model φ (Seed.copy W 0)) φ (Seed.copy W 0) u) u MatrixProbe.law) := by
  let V := Seed.copy W 0
  let S := scheme (q.model φ V) φ V u
  have hc := h.continuation.path.control
  have hs := h.screen.some.stays
  have ht := h.short.localTests.heat.short.physical.screened.recorded.experiments.trials
  obtain ⟨obs⟩ := h.observable
  exact ⟨{
    cutoff := rfl
    width := rfl
    law := fun _ _ => lawHomeo.apply_symm_apply _
    metric := ScaledLP.BL
    approximation := hc.approximation
    compare := S.comparison_of_lifts h.comparison.pairs.aligned.lifts
    probes := hs.stays.control hc
    rate := q.rate/2
    positive := half_pos hc.rate
    error := ⟨1,zero_le_one,Eventually.of_forall fun _ => le_of_eq (one_mul _).symm⟩
    modified := trials_to_modified lawHomeo S ht
    observable := obs }⟩

theorem FixedObservationFamily.uniform (h : FixedObservationFamily φ W u) :
    Uniform φ (Seed.copy W 0) u Record.Box := by
  obtain ⟨ρ,hρ,hh⟩ := h
  refine ⟨ρ,hρ,hh.mono ?_⟩
  rintro β ⟨p,hp,rfl⟩
  exact ⟨hp.screen.some.regime⟩

private theorem fixed_product_result {q : Chart} {ρ : ℝ} (h : q.FixedObservations φ W u ρ)
    (hu : Uniform φ (Seed.copy W 0) u Record.Box) : Theorem11 φ (Seed.copy W 0) u := by
  letI := levyProkhorov_complete Fourier
  let V := Seed.copy W 0
  let S := scheme (q.model φ V) φ V u
  obtain ⟨l⟩ := h.estimates
  have he := physical_estimates φ V lawHomeo S l
  obtain ⟨ν,hν⟩ := critical_window_16 φ V lawHomeo S he
  refine ⟨ν,hν,fun t ht => ?_⟩
  rcases lt_or_ge t 16 with h₁ | h₁
  · obtain ⟨f⟩ := hu.orders t ht h₁
    exact improve_order φ V lawHomeo hν h₁
      (((f.bands hν).estimates ht ScaledLP.BL).fourierTails ht h₁)
  · exact lower_order φ V hν h₁

theorem FixedObservationFamily.result (h : FixedObservationFamily φ W u) :
    Theorem11 φ W u := by
  have hu := h.uniform
  obtain ⟨ρ,_,hh⟩ := h
  obtain ⟨β,p,hp,_⟩ := hh.exists
  exact (fixed_product_result hp hu).change_noise W

end Trajectory.Chart
end Critical
