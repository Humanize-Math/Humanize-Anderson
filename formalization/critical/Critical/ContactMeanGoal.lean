import Critical.ContactSurveyPeel

/-! Separate the first-moment input to the covariance evolution
from the desired second-order conclusion. -/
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


open Alarm.Mass OffBall.Source

open Alarm.Mass.Force

structure MeanBound {β : ℝ} {s : Setup β} {m : Method s} (a : Course (Space Ω) m)
    (P : ProbabilityMeasure Ω) (j : ℕ) (t g : ℝ) : Prop where
  first : radiusTime t *
    (∫ z, ‖tensor (I := Fin 1) (supply P) (courseField a j t) t z‖) ≤ g^(63/32:ℝ)

def MeanControl (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates) (e : TailRange) :
    Prop :=
  ∀ K > 0, ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    let g := coupling a.i.strength a.i.ε
    let A := rates.height φ β J * g^2
    ∀ j ≤ a.r.k, ∀ t ∈ a.r.arc j, nearCap a P A g j t → priorSafe a P j →
      MeanBound a P j t g ∧ PeelPoints a P j t e.f e.z K e.c

variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

theorem PeelControl.mean (h : PeelControl W φ q m L B J rates e) :
    MeanControl W φ q m L B J rates e := by
  intro K hK
  filter_upwards [h K hK] with N hn
  intro a ha he g A j hj x hx hcap hprior
  obtain ⟨hl,hp⟩ := hn a ha he j hj x hx hcap hprior
  exact ⟨⟨hl.first⟩,hp⟩

end Critical.Shield.Method
