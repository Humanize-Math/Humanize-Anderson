import Critical.ContactOriginBounds
import Critical.ContactClusterPrice
import Critical.ContactRawShift
import Critical.ContactArcScan
import Critical.StayChart

/-! A scan with fixed constants, depending only on the chosen
method and the microscopic cutoff parameter. The translation law
and all charges are supplied by the actual physical path. -/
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

open Alarm

namespace Survey
variable {W φ q m} (d : Survey W φ q m L B)

def LocalHistory (rates : Contact.Rates) (X : Prop) (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
    (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
    (hd : β ≤ 10*q.δ) (A : ℝ) : Prop :=
  let x := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
    h.good.2.1.1 r
  let past := fun j => ∀ i < j, a.trusted (law P : Measure (Space Ω)) i
  let F := m.track W φ q p r h
  (r.Below F A (r.k+1) → past r.k → X) ∧
  (∀ j < r.k, r.Below F A (j+1) → past j → d.active a j) ∧
  (∀ j (hj : j ≤ r.k) t (he : t ∈ r.arc j), r.Below F A j →
    (∀ y ∈ r.arc j, y < t → |F j y| < A) → |F j t| ≤ A + p.g^2 → past j →
      (m.physicalContact W φ q p r h (r.onArc hj he) ht hp hd).OriginBounds (Seed.product P)
        rates p.g)

def LocalScan (rates : Contact.Rates) (J : ℝ) (p : Record.Point N L) (X : Prop) : Prop :=
  ∃ (r : Mesh q.setup N (micro (L+1) B p.i)),
    ∀ (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ), d.LocalHistory rates X p r h ht hp hd (rates.height φ β J * p.g^2)

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem local_scan (rates : Contact.Rates) (J : ℝ) :
    ∀ᶠ N in atTop, ∀ (p : Record.Point N L) {X : Prop},
      d.LocalScan rates J p X → d.Scan rates.K J p X := by
  obtain ⟨U,hU,hc⟩ := m.physical_cutoff W φ (L := L) (B := B) q 129
  filter_upwards [hc,d.quarter_price,Trajectory.Chart.small_coupling
    (Contact.origin_moments (Q := Seed.product P) hU rates (rates.height φ β J))] with N hU' hQ hn
  rintro p X ⟨r,hi⟩
  refine ⟨r,rates.height φ β J * p.g^2,rates.start φ β J p.g_positive,?_⟩
  intro h ht hp hd
  obtain ⟨hx,ha,hv⟩ := hi h ht hp hd
  refine ⟨hx,ha,?_⟩
  intro j hj t he h₁ h₂ h₃ h₄
  have hc := hv j hj t he h₁ h₂ h₃ h₄
  rw [m.track_value W φ q p r h ht hp hd hj he] at h₃
  exact hn p.i p.size _ (m.atSection W φ q p r h (r.onArc hj he) ht hp hd) rfl
    (m.raw_covariant W φ q p r h (r.onArc hj he) ht hp hd d.moving)
    (rates.reserve φ β J p.g) h₃ (hU' p r h ht hp hd (r.onArc hj he)) hc
    (hQ p r h ht hp hd (r.onArc hj he) hc.reduced)

end Survey
end Critical.Shield.Method
