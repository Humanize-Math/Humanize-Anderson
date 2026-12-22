import Critical.MeterLeftApproach
import Critical.MeterPlaneEstimate
import Critical.MeterPlaneContinuity

/-! Transfer the Fourier response estimate to a left-hand endpoint.
Radii of the small balls can be different along the sequence. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance meterPlaneLeftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact

variable {b : Course (Space Ω) m} {n' t : ℝ} {y z : Contact (Space Ω) β}


open Topology
variable {R A U l : ℝ} {s : Gauge W φ m B A} {k : Grid 4}

theorem LeftApproach.plane (d : LeftApproach W φ m B J R A M s x l)
    (h : ∀ a ≥ A, PlaneEstimate W φ m B J U a k)
    (hv : ∀ a ≥ A, Nonempty (Gauge W φ m B a))
    (hR : 0 < R) (hu : 12*R ≤ U)
    (hl : t ≤ l) (ht : t ≤ -β*M)
    (hi : Face (s.rolling M x) t i)
    (hy : Solution (s.rolling M x) i t y) :
    Chargeable (supply P) (y.plane k) (s.rolling M x).τ (1/β) β M := by
  obtain ⟨V,he,hc⟩ := continuous_plane k s continuousOn_id d.cont d.lower d.upper d.safe
    d.countable hi.bound hi.inside
  have hh : V M = y.plane k := he M d.last y (by rw [d.atEnd]; exact hy)
  refine .inr ⟨y.plane_bound k,fun v hp hτ hw => ?_⟩
  rw [← hh]
  refine GoodRMS.limit (v:=V ∘ d.r) (d.tend.mono_right nhdsWithin_le_nhds) ?_ ?_
  · filter_upwards [hc] with z hz
    exact (hz _ d.last).tendsto.comp d.tend
  intro n
  have hm := d.inside n
  have h₁ := d.lower _ hm
  obtain ⟨g⟩ := hv _ h₁
  obtain ⟨z,hz⟩ := rolling_solution s (d.safe _ hm) h₁ (d.upper _ hm) hi.bound hi.inside
  have hf : Face (s.rolling (d.r n) (d.f (d.r n))) t i := ⟨hi.bound,hi.inside⟩
  have hs : StrictPrefix (s.rolling (d.r n) (d.f (d.r n))) P i t U := by
    intro j hj u ha ht'
    exact (d.cap n j (hj.trans hi.bound) u ha (ht'.trans hl)).trans_lt
      (mul_lt_mul_of_pos_right (by linarith only [hu,hR])
        (s.rolling (d.r n) (d.f (d.r n))).i.variance_pos)
  have he' := ht.trans_lt (mul_lt_mul_of_neg_left (d.before n) (neg_neg_of_pos q.beta))
  have hg := PlaneEstimate.interior k (h _ h₁) s g (d.safe _ hm) h₁ (d.strip n) he' hf hs hz
  change GoodRMS (supply P) (V (d.r n)) v β (d.r n)
  rw [he _ hm z hz]
  exact enlarge_estimate hg hp hτ hw

end Critical.Shield.Reset
