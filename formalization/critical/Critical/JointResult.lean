import Critical.NodeResult
import Critical.JointIdentification
import Critical.JointGap

/-! The terminal inverse can be computed in a different admissible
measurement scheme. Its normalized expectation is compared to the
unchanged scalar coordinate, with the error paid in the mass observable. -/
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

structure ApproxObservations (q : Chart) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (u ρ : ℝ) where
  d : LocalPlan (q.rate/2)
  power : 63 ≤ d.power
  continuation : q.Continuation φ (Seed.copy W 0) u
  contact : q.RawContacts φ (Seed.copy W 0) u
    (fun f R g K δ => Nonempty (KernelEvidence φ (Seed.copy W 0) f R g K δ)) (Outer.threshold φ)
  speed : ρ ≤ q.rate
  alarms : ∃ᶠ B in atTop, ∃ s : Seed.Plan d.s.β, ∃ m : Shield.Method s.setup,
    q.Alarms φ W u B s m ∧ q.ApproxIdentifies φ W u d B s m
  comparison : q.TwoPaths φ (Seed.copy W 0) u
  short : q.ExpansionTests φ (Seed.copy W 0) u

def ApproxObservationFamily : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∃ᶠ β in 𝓝[>] (0:ℝ),
    ∃ (q : Chart) (h : q.ApproxObservations φ W u ρ), h.d.s.β = β

variable {φ W u} {q : Chart} {ρ : ℝ}

def Observations.approx (h : q.Observations φ W u ρ) : q.ApproxObservations φ W u ρ where
  d := h.d
  power := h.power
  continuation := h.continuation
  contact := h.contact
  speed := h.speed
  alarms := h.alarms.mono (by
    rintro B ⟨s,m,t,e⟩
    exact ⟨s,m,t,e.approx⟩)
  comparison := h.comparison
  short := h.short

theorem ObservationFamily.approx (h : ObservationFamily φ W u) :
    ApproxObservationFamily φ W u := by
  obtain ⟨ρ,hρ,hh⟩ := h
  refine ⟨ρ,hρ,hh.mono ?_⟩
  rintro β ⟨p,hp,rfl⟩
  exact ⟨p,hp.approx,rfl⟩

theorem ApproxObservations.screens (h : q.ApproxObservations φ W u ρ) :
    q.CellScreen φ (Seed.copy W 0) u ρ h.d.s.β := by
  refine ⟨h.continuation,h.contact,h.speed,?_⟩
  refine (h.alarms.and_eventually (Shield.Method.averages W φ)).mono ?_
  rintro B ⟨⟨s,m,t,_⟩,hb⟩
  exact ⟨s,(t.trials h.comparison.single h.continuation
    (hb m (add_nonneg q.hL zero_le_one) t.basis)).cells⟩

theorem ApproxObservations.observable (h : q.ApproxObservations φ W u ρ) :
    Nonempty (MassObservable lawHomeo
      (scheme (q.model φ (Seed.copy W 0)) φ (Seed.copy W 0) u) (q.rate/2)) := by
  obtain ⟨B,⟨s,m,t,e⟩,hb⟩ := (h.alarms.and_eventually
    (Shield.Method.available W φ h.d q.hL h.power)).exists
  exact (q.approx_identified φ W u h.d s m h.comparison.single
    (q.genuine φ W u h.continuation) t e (hb s m t.basis)).observable

theorem ApproxObservations.estimates (h : q.ApproxObservations φ W u ρ) :
    Nonempty (LocalEstimates φ (Seed.copy W 0) lawHomeo
      (scheme (q.model φ (Seed.copy W 0)) φ (Seed.copy W 0) u) u MatrixProbe.law) := by
  let V := Seed.copy W 0
  let S := scheme (q.model φ V) φ V u
  have hc := h.continuation.path.control
  have hs := (h.screens.prefix h.comparison.single).some.stays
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

theorem ApproxObservationFamily.uniform (h : ApproxObservationFamily φ W u) :
    Uniform φ (Seed.copy W 0) u Record.Box := by
  obtain ⟨ρ,hρ,hh⟩ := h
  refine ⟨ρ,hρ,hh.mono ?_⟩
  rintro β ⟨p,hp,rfl⟩
  exact ⟨(hp.screens.prefix hp.comparison.single).some.regime⟩

private theorem product_result {q : Chart} {ρ : ℝ} (h : q.ApproxObservations φ W u ρ)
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

theorem ApproxObservationFamily.result (h : ApproxObservationFamily φ W u) :
    Theorem11 φ W u := by
  have hu := h.uniform
  obtain ⟨ρ,_,hh⟩ := h
  obtain ⟨β,p,hp,_⟩ := hh.exists
  exact (product_result hp hu).change_noise W

end Trajectory.Chart
variable {φ W u}

theorem theorem_1_1_approx_observations (h : Trajectory.Chart.ApproxObservationFamily φ W u) :
    Theorem11 φ W u := h.result

theorem critical_window_approx_observations (h : Trajectory.Chart.ApproxObservationFamily φ W u) :
    ∃! ν : ℝ → Law, KernelFamily φ W u ν := h.result.family

end Critical
