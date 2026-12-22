import Critical.ResetFixedContinuous
import Critical.ResetCompare
import Critical.ResetPhysical
import Critical.ResetSelection
import Critical.ResetLimit

/-! The limiting responses can be charged against every sufficiently
large observation ball, even if the radius selected by the spatial
estimate has no positive lower bound along the approximating sequence. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact Topology
variable {A t : ℝ} {D : Set ℝ} {s : Gauge W φ m B N}
  {y : Contact (Space Ω) β}

namespace SequenceAt

variable (d : SequenceAt W φ m B J A N M s x i t)

private theorem test (hi : i ≤ s.grid.k) (ht : t ∈ s.grid.arc i)
    (F : Contact (Space Ω) β → Space Ω → UnitTorusL2)
    (U : ℝ → Space Ω → UnitTorusL2)
    (he : ∀ l ∈ d.D, ∀ y, Solution (s.rolling l (d.f l)) i t y → U l = F y)
    (hu : ∀ᵐ z ∂supply P, ContinuousOn (fun l => U l z) d.D)
    (hf : ∀ y, F y = y.response ∨ F y = y.fixedResponse)
    (hy : Solution (s.rolling M x) i t y) (hc : ∀ z, ‖F y z‖ ≤ C) :
    Chargeable (supply P) (F y) (s.rolling M x).τ C β M := by
  have hh : U M = F y := he M d.last y (by rw [d.atEnd]; exact hy)
  refine .inr ⟨hc,fun v hv hτ h₁ => ?_⟩
  rw [← hh]
  refine GoodRMS.limit (v := U ∘ d.r) (d.tend.mono_right nhdsWithin_le_nhds) ?_ ?_
  · filter_upwards [hu] with z hz
    exact (hz _ d.last).tendsto.comp d.tend
  intro n
  let l := d.r n
  have hh := d.inside n
  obtain ⟨w,hw⟩ := rolling_solution s (d.safe _ hh) (d.lower _ hh) (d.upper _ hh) hi ht
  have h := d.estimates n w hw
  change GoodRMS (supply P) (U l) v β l
  rw [he l hh w hw]
  rcases hf w with h'|h'
  · rw [h']
    exact enlarge_estimate h.1 hv hτ h₁
  rw [h']
  exact enlarge_estimate h.2 hv hτ h₁

include d in
theorem managed (hi : Face (s.rolling M x) t i) :
    Managed (s.rolling M x) P M i t := by
  obtain ⟨U,he,hu⟩ := continuous_response s continuousOn_id d.cont d.lower d.upper d.safe
    d.countable hi.bound hi.inside
  intro y hy
  exact d.test hi.bound hi.inside Contact.response U he hu (fun _ => .inl rfl) hy hy.response

include d in
theorem fixed (hi : Face (s.rolling M x) t i) (hy : Solution (s.rolling M x) i t y)
    (hn : Screen.Near y.a β) :
    Chargeable (supply P) y.fixedResponse (s.rolling M x).τ (4/β) β M := by
  obtain ⟨U,he,hu⟩ := continuous_fixedResponse s continuousOn_id d.cont d.lower d.upper d.safe
    d.small d.countable hi.bound hi.inside
  exact d.test hi.bound hi.inside Contact.fixedResponse U he hu (fun _ => .inr rfl)
    hy (hy.fixed_bound hn)

end SequenceAt
end Critical.Shield.Reset
