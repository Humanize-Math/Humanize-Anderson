import Critical.ContactSurveyPeel
import Critical.ContactSurveyLower
import Critical.AlarmScaleTransfer
import Critical.JointScanRecord

/-! The retained variance calculation uses only initial higher
orders and the covariance remainder in addition to the scan bounds. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

theorem PeelControl.anchors (h : PeelControl W φ q m L B J rates e)
    (hu : e.z ≤ 1) {e' : TailRange} (h' : PrefixControl W φ q m L B J rates e')
    (hm : m.Profiles) (hmv : MovingProbes m)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j)
    (step : ∀ n, (v n).Retained) {H : ℝ} (hH : 0 ≤ H)
    (hs : ∀ᶠ n in atTop, (step n).SeedHeight 3 H ∧ (step n).SeedHeight 4 H)
    (hr : ∀ᶠ n in atTop, (step n).Remainder) :
    Anchors W φ (L+1) B step := by
  obtain ⟨K,hK,hb⟩ := Visit.Retained.Peel.bare W φ m (L+1) B hm e.strength e.top hu e.rate hH
  obtain ⟨r⟩ := AdmissibleRecord.reference hl (fun n => (ha n).1)
  refine BareSources.anchors ?_ hm hmv hl r
  refine ⟨|J| *(2*Real.pi)^2,?_⟩
  filter_upwards [OffBall.Source.Boot.size_record hl (fun n => (ha n).1),
    hl.eventually hb,h.retained hl ha K hK,h'.lower hl ha,hs,hr] with n hc hb hp hh hi he
  obtain ⟨c,hc,_,hu⟩ := hc
  exact ⟨⟨c,hc,hu⟩,hb (step n) hc.origin rfl (hp _) hi.1 hi.2 (hh _) he⟩

end Critical.Shield.Method
