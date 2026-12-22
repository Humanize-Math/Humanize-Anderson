import Critical.ContactSurveyRetained
import Critical.AlarmScalePeel

/-! The shorter of the two test heat times is used to pay for
higher cumulants on retained intervals. -/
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

def PeelPoints {β : ℝ} {s : Setup β} {m : Method s} (a : Course (Space Ω) m)
    (P : ProbabilityMeasure Ω) (j : ℕ) (t f z₁ K c : ℝ) :=
  SmallPoints (supply P) (courseField a j t) (Force.peeling t)
    (Real.exp t) a.i.length (roughThreshold f a.i.length 4) z₁ K c

def PeelControl (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates) (e : TailRange) :
    Prop :=
  ∀ K > 0, ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    let g := coupling a.i.strength a.i.ε
    let A := rates.height φ β J * g^2
    ∀ j ≤ a.r.k, ∀ t ∈ a.r.arc j, nearCap a P A g j t → priorSafe a P j →
      LowOrders a P j t g rates ∧ PeelPoints a P j t e.f e.z K e.c

variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

theorem PeelControl.retained (h : PeelControl W φ q m L B J rates e)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) :
    ∀ K > 0, ∀ᶠ n in atTop, ∀ r : (v n).Retained, r.Peel e.f e.z K e.c := by
  intro K hK
  filter_upwards [hl.eventually (h K hK)] with n hn
  intro r j hj x hx
  obtain ⟨he,hp,hb⟩ := ha n
  have hh := hj.trans r.prior
  have ht := scan_arc hh (retained_arc r hj hx)
  have hc := (hn (v n).p rfl he j (hh.trans (v n).inside.le) x ht
    ⟨fun i hi => hb i (by omega),fun y hy _ => hb j (by omega) y hy,
      (hb j (by omega) x ht).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩
    (fun i hi => hp i (hi.trans_le hh))).2
  rw [PeelPoints,retained_field he.origin r hj hx] at hc
  exact hc

end Critical.Shield.Method
