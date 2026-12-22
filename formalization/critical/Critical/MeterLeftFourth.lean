import Critical.MeterLeftApproach
import Critical.MeterFourthLimit
import Critical.MeterFourthOnStrip

/-! Continuity on the selected countable set can be used simultaneously
at almost every sample. At the endpoint the original schedule remains in use. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance meterLeftObservationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact

variable {b : Course (Space Ω) m} {n' t : ℝ} {y z : Contact (Space Ω) β}


open Topology Alarm.Mass.Force
namespace LeftApproach
variable {R A : ℝ} {s : Gauge W φ m B A} (d : LeftApproach W φ m B J R A M s x t)

theorem fields (hi : i ≤ s.grid.k) {u : ℝ} (ht : u ∈ s.grid.arc i) :
    ∀ᵐ z ∂supply P, ContinuousOn
      (fun l => courseField (s.rolling l (d.f l)) i u z) d.D := by
  let p := s.path id d.f d.cont d.lower d.safe
  have he : Continuous (fun l : ℝ => (l,u)) := continuous_id.prodMk continuous_const
  have hx : MapsTo (fun l => (l,u)) d.D (d.D ×ˢ Set.univ) := fun _ h => ⟨h,mem_univ _⟩
  have hc := (p.inverse (I:=Set.univ)).comp he.continuousOn hx
  simp only [Function.comp_def] at hc
  filter_upwards [s.rolling_phases id d.f continuousOn_id d.cont d.lower d.upper d.safe
    d.countable hi] with z hz
  apply VaryMass.continuous_inverse hz.neg hc
  intro l hl
  obtain ⟨y,ha,hb,hs⟩ := s.rolling_contact (d.safe _ hl) (d.lower _ hl) (d.upper _ hl) hi ht
  have hh := (Alarm.Mass.frozen y.frozen_free (y.inverse z) (y.screened_add z)).1
  rw [← y.green_eq,ha,hb,hs] at hh
  exact hh

set_option maxHeartbeats 75000

private theorem tested_continuous {Z : Type} {D : Set ℝ}
    {f : ℝ → Z → UnitTorusOperator} (z : Z)
    (h : ContinuousOn (fun l => f l z) D) :
    ContinuousOn (fun l => Alarm.Kernel.constant (f l) z) D := by
  let e := torusOperatorMode 1 (0:Grid 4)
  let l := (innerSL ℂ e).comp (ContinuousLinearMap.apply ℂ UnitTorusL2 e)
  exact Complex.continuous_re.comp_continuousOn (l.continuous.comp_continuousOn h)

private theorem scalar_meas (s : Gauge W φ m B A)
    (hx : Trajectory.Body.Safe β J M x) (hl : A ≤ M) (hu : M ≤ (⌊A⌋₊:ℝ)+1)
    (hi : i ≤ s.grid.k) (ht : t ∈ s.grid.arc i) :
    Measurable (Alarm.Kernel.constant (courseField (s.rolling M x) i t)) := by
  obtain ⟨y,ha,hb,hs⟩ := s.rolling_contact hx hl hu hi ht
  have hh := y.arc_meas
  rw [ha,hb,hs] at hh
  exact Complex.continuous_re.measurable.comp hh

private def limitCost (K β : ℝ) :=
  let e := torusOperatorMode 1 (0:Grid 4)
  ‖e‖*((K+K*(1/β)*K)*‖e‖)

private theorem scalar_bound (s : Gauge W φ m B A)
    (hx : Trajectory.Body.Safe β J M x) (hl : A ≤ M) (hu : M ≤ (⌊A⌋₊:ℝ)+1)
    (hi : i ≤ s.grid.k) (ht : t ∈ s.grid.arc i) (z : Space Ω) :
    |Alarm.Kernel.constant (courseField (s.rolling M x) i t) z| ≤
      limitCost (q.setup.potential/s.startTime) β := by
  obtain ⟨y,hy⟩ := rolling_solution s hx hl hu hi ht
  have hh := y.arc_bound (div_nonneg q.setup.bound s.startTime_pos.le) hy.short z
    (by rw [hy.phase]; exact s.rolling_bound hx hl hu hi z)
  rw [hy.symbol,hy.phase,hy.time] at hh
  exact (Complex.abs_re_le_norm (arcEntry (s.rolling M x).a ((s.rolling M x).pre i) t z)).trans hh

theorem fourth {u : ℝ} (hi : i ≤ s.grid.k) (ht : u ∈ s.grid.arc i)
    (h : ∀ n, FourthBound (supply P)
      (Alarm.Kernel.constant (courseField (s.rolling (d.r n) (d.f (d.r n))) i u)) C) :
    FourthBound (supply P) (Alarm.Kernel.constant (courseField (s.rolling M x) i u)) C := by
  let G l := courseField (s.rolling l (d.f l)) i u
  let F l := Alarm.Kernel.constant (G l)
  have h₀ : FourthBound (supply P) (F M) C := by
    refine FourthBound.limit (f:=F) (μ:=supply P) (B:=C) (H:=limitCost (q.setup.potential/s.startTime) β)
      d.last d.tend (Eventually.of_forall h) ?_ ?_ ?_
    · exact fun _ hl => scalar_meas s (d.safe _ hl) (d.lower _ hl) (d.upper _ hl) hi ht
    · exact fun _ hl => scalar_bound s (d.safe _ hl) (d.lower _ hl) (d.upper _ hl) hi ht
    filter_upwards [d.fields hi ht] with z hz
    exact tested_continuous (f:=G) z hz
  unfold F G at h₀
  rwa [d.atEnd] at h₀

end LeftApproach
end Critical.Shield.Reset
