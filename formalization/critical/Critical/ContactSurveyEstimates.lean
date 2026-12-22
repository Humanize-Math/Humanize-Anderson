import Critical.ContactSurveyDomain

/-! The sequential estimates for the alarm and the pointwise estimates
at a first hit have a common range of physical prefixes. -/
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


def ObservedRecord (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates)
    (a : Course (Space Ω) m) (j : ℕ) : Prop :=
  AdmissibleRecord W φ q m L B J a ∧ priorSafe a P j ∧
    withinCap a P (rates.height φ β J * (coupling a.i.strength a.i.ε)^2) (j+1)

def PrefixControl (m : Method q.setup) (L B J : ℝ) (rates : Contact.Rates) (e : TailRange) :
    Prop :=
  ∀ K > 0, ∀ᶠ N in atTop, ∀ (a : Course (Space Ω) m), a.i.length = N →
    AdmissibleRecord W φ q m L B J a →
    let g := coupling a.i.strength a.i.ε
    let A := rates.height φ β J * g^2
    ∀ j ≤ a.r.k, ∀ t ∈ a.r.arc j, nearCap a P A g j t → priorSafe a P j →
      LowOrders a P j t g rates ∧ NearPoints a P j t e.f e.z K e.c

variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

namespace PrefixControl

theorem estimates (h : PrefixControl W φ q m L B J rates e)
    (d : Survey W φ q m L B) (ha : ∀ a j, ObservedRecord W φ q m L B J rates a j → d.active a j) :
    d.PrefixEstimates rates e J := by
  intro K hK
  filter_upwards [h K hK] with N hn
  intro p hc hx hG r h ht hp hd x a A
  have he : AdmissibleRecord W φ q m L B J a := ⟨N,p,r,h,ht,hp,hd,hc,hx,hG,rfl⟩
  exact ⟨fun j _ hb hi => ha a j ⟨he,hi,hb⟩,hn a p.size.length he⟩

theorem survey (h : PrefixControl W φ q m L B J rates e)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) :
    ∀ K > 0, ∀ᶠ n in atTop, ∀ j ≤ (v n).j, ∀ t ∈ (v n).p.r.arc j,
      LowOrders (v n).p P j t (coupling (v n).p.i.strength (v n).p.i.ε) rates ∧
      NearPoints (v n).p P j t e.f e.z K e.c := by
  intro K hK
  filter_upwards [hl.eventually (h K hK)] with n hn
  intro j hj t ht
  obtain ⟨he,hp,hb⟩ := ha n
  exact hn (v n).p rfl he j (hj.trans (v n).inside.le) t ht
    ⟨fun i hi => hb i (by omega),fun y hy _ => hb j (by omega) y hy,
      (hb j (by omega) t ht).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩
    (fun i hi => hp i (hi.trans_le hj))

theorem points (h : PrefixControl W φ q m L B J rates e)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ n, ObservedRecord W φ q m L B J rates (v n).p (v n).j) :
    OffBall.Source.Scan.PointEstimates v e.f e.z e.c := by
  apply OffBall.Source.Scan.point_estimates (fun n => (ha n).1.origin)
  intro K hK
  filter_upwards [h.survey hl ha K hK] with n hn
  exact fun j hj t ht => (hn j hj t ht).2

end PrefixControl
end Critical.Shield.Method
