import Critical.MeterLeftApproach
import Critical.TransitArcProbeEstimate
import Critical.TransitArcFixedContinuity
import Critical.TransitArcProbeBound

noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance arcProbeLeftFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Method.Vary.Gauge
variable {η : ℝ}

theorem LeftApproach.fixed_column (d : LeftApproach W φ m B J R A M s x l)
    (h : ∀ a ≥ A, ProbeEstimate W φ m B J U a k)
    (hv : ∀ a ≥ A, Available W φ m B J U a) (hk : lowProbe k) (hη : β ≤ η)
    (hR : 0 < R) (hu : 12*R ≤ U)
    (hl : t ≤ l) (ht : t ≤ -β*M)
    (hi : Face (s.rolling M x) t i)
    (hy : Solution (s.rolling M x) i t y) :
    Chargeable (supply P) (Shield.Spatial.fixedPlane k y) (s.rolling M x).τ (400/β) η M := by
  obtain ⟨V,he,hc⟩ := continuous_fixedPlane k s continuousOn_id d.cont d.lower d.upper d.safe
    (fun r hr => (hv r (d.lower r hr)).small) d.countable hi.bound hi.inside
  have hh : V M = Shield.Spatial.fixedPlane k y := he M d.last y (by rw [d.atEnd]; exact hy)
  have hm := s.pos.trans_le (d.lower M d.last)
  refine charge_at_earlier hη hm.le (hy.fixedPlane_bound hk) ?_
  intro v hp hτ hw
  rw [← hh]
  refine GoodRMS.limit (v:=V ∘ d.r) (d.tend.mono_right nhdsWithin_le_nhds) ?_ ?_
  · filter_upwards [hc] with z hz
    exact (hz _ d.last).tendsto.comp d.tend
  intro n
  have hm := d.inside n
  have h₁ := d.lower _ hm
  obtain ⟨g⟩ := (hv _ h₁).actual
  obtain ⟨z,hz⟩ := rolling_solution s (d.safe _ hm) h₁ (d.upper _ hm) hi.bound hi.inside
  have hf : Face (s.rolling (d.r n) (d.f (d.r n))) t i := ⟨hi.bound,hi.inside⟩
  have hs : StrictPrefix (s.rolling (d.r n) (d.f (d.r n))) P i t U := by
    intro j hj u ha ht'
    exact (d.cap n j (hj.trans hi.bound) u ha (ht'.trans hl)).trans_lt
      (mul_lt_mul_of_pos_right (by linarith only [hu,hR])
        (s.rolling (d.r n) (d.f (d.r n))).i.variance_pos)
  have he' := ht.trans_lt (mul_lt_mul_of_neg_left (d.before n) (neg_neg_of_pos q.beta))
  have hg := ProbeEstimate.interior k (h _ h₁) s g (d.safe _ hm) h₁ (d.strip n) he' hf hs hz
  change GoodRMS (supply P) (V (d.r n)) v β (d.r n)
  rw [he _ hm z hz]
  exact enlarge_estimate hg hp hτ hw


theorem probe_column (h : ProbeEstimate W φ m B J U M k)
    (v : Gauge W φ m B M) (hx : Trajectory.Body.Safe β J M x)
    (hk : lowProbe k) (hη : β ≤ η)
    (hi : Face (v.sample x) t i) (hs : StrictPrefix (v.sample x) P i t U)
    (hy : Solution (v.sample x) i t y) :
    Chargeable (supply P) (Shield.Spatial.fixedPlane k y) (v.sample x).τ (400/β) η M := by
  refine charge_at_earlier hη v.pos.le (hy.fixedPlane_bound hk) ?_
  exact fun _ ht hτ hu => enlarge_estimate (h v hx hi hs y hy) ht hτ hu

end Critical.Shield.Reset
