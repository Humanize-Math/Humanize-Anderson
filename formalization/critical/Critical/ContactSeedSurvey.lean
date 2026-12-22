import Critical.ContactSeedHeight
import Critical.AlarmPairSlot
import Critical.JointPeelControl
import Critical.AlarmPriorMode

/-! The retained hierarchy, including its initial charges, follows
from the same two low-order tests and one pointwise tail bound. -/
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

theorem PeelControl.retained_anchors (h : PeelControl W φ q m L B J rates e)
    (hb : 0 < B) (d : Family m)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j)
    (step : ∀ n, (v n).Retained) : Anchors W φ (L+1) B step := by
  obtain ⟨e',h'⟩ := h.prefix
  have hz : 0 < min e.z 1 := lt_min e.top zero_lt_one
  obtain ⟨K,hK,hh⟩ := Visit.Retained.Peel.hierarchy W φ m (L+1) B d.profiles d.moving
    e.strength hz (min_le_right _ _) e.rate zero_le_one
  have he (n) := (ha n).1
  obtain ⟨r⟩ := AdmissibleRecord.reference hl he
  refine BareSources.anchors ?_ d.profiles d.moving hl r
  refine ⟨|J| *(2*Real.pi)^2,?_⟩
  filter_upwards [OffBall.Source.Boot.size_record hl he,hl.eventually hh,h.retained hl ha K hK,
    h'.lower hl ha,seed_height (le_refl 3) hb hl he,seed_height (show 3 ≤ 4 by decide) hb hl he]
      with n hc hh hp hh' h₃ h₄
  obtain ⟨c,hc,_,hu⟩ := hc
  refine ⟨⟨c,hc,hu⟩,hh (step n) hc.origin rfl ?_ (h₃ _) (h₄ _) (hh' _)⟩
  intro j hj x hx z hz
  exact hp _ j hj x hx z ⟨hz.1,hz.2.trans (min_le_left _ _)⟩

theorem PeelControl.survey (h : PeelControl W φ q m L B J rates e)
    (hl : 0 ≤ L+1) (hb : 0 < B) (d : Family m) (hh : 103 < m.H)
    (hk : 1 ≤ K) (hk' : 8*(10*q.setup.δ)*K < 1/100)
    (hmean : PrefixMode W φ q m L B J K rates) :
    ∃ (t : Survey W φ q m L B) (e' : TailRange), t.PrefixEstimates rates e' J := by
  obtain ⟨e',h'⟩ := h.prefix
  have p := h'.priorMode hl hb d hmean (fun _ => h.retained_anchors hb d)
  let t : Survey W φ q m L B := ⟨ObservedRecord W φ q m L B J rates,K,
    ⟨p.family,p.uniform⟩,hh,hk,hk'⟩
  exact ⟨t,e',h'.estimates t (fun _ _ hp => hp)⟩

end Critical.Shield.Method
