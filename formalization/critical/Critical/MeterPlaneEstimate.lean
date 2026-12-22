import Critical.MeterPlaneTop
import Critical.MeterAvailable

/-! Uniform microscopic ball estimates for one Fourier input.
The scale threshold is allowed to depend on the input. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance meterPlaneEstimateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact

variable {b : Course (Space Ω) m} {n' t : ℝ} {y z : Contact (Space Ω) β}


variable {A : ℝ} (k : Grid 4)

def PlaneEstimate (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J A M : ℝ) (k : Grid 4) :=
  ∀ (s : Gauge W φ m B M) {x : Trajectory.Body} {j : ℕ} {t : ℝ},
    Trajectory.Body.Safe β J M x → Face (s.sample x) t j →
    StrictPrefix (s.sample x) P j t A →
    ∀ y, Solution (s.sample x) j t y →
      Shield.Spatial.Estimate (supply P) (y.plane k) (s.sample x).τ β M

theorem plane_estimate (h : Shield.Spatial.ScarceAt W φ m 2 B J A)
    (hv : ∀ᶠ M in atTop, Available W φ m B J A M) :
    ∀ᶠ M in atTop, PlaneEstimate W φ m B J A M k := by
  obtain ⟨κ,E,C,H,hκ,hE,ht⟩ := h.scarce.reads (fun y => y.plane k)
    (Shield.Spatial.top_plane k q.beta (by unfold Method.heatCost; positivity))
  filter_upwards [ht,Shield.Spatial.eventual_estimate q.beta hκ hE H C,hv] with M hm he ha
  intro s x j t hx hf hp y hy
  have hn := hp.near hf
  have hs := (ha.reliable s hx).2 j hf.bound hn.1
  exact he _ _ _ (hm s hx hf hs hn y hy)

theorem PlaneEstimate.interior (h : PlaneEstimate W φ m B J A M k)
    (s : Gauge W φ m B N) (v : Gauge W φ m B M)
    (hx : Trajectory.Body.Safe β J M x)
    (hl : N ≤ M) (he : ⌊M⌋₊ = ⌊N⌋₊) (ht : t < -β*M)
    (hf : Face (s.rolling M x) t i)
    (hc : StrictPrefix (s.rolling M x) P i t A)
    (hy : Solution (s.rolling M x) i t y) :
    Shield.Spatial.Estimate (supply P) (y.plane k) (s.rolling M x).τ β M := by
  obtain ⟨hf',hu⟩ := rolling_face s v x hl he ht hf
  have hh := s.rolling_sync v x hl he
  rw [hh.start]
  exact h v hx hf' (hc.transfer hh hf hf' hu) y (transfer_solution hh hu hy)

end Critical.Shield.Reset
