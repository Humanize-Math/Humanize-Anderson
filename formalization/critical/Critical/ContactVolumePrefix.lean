import Critical.ContactVolumeCap
import Critical.ContactVolumeBounds

/-! One prefix estimate for all admissible points. The return
argument is needed only if every scalar test stays below the cap. -/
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


def PrefixEstimates (rates : Contact.Rates) (e : TailRange) (J : ℝ) : Prop :=
  ∀ K > 0, ∀ᶠ N in atTop, ∀ (p : Record.Point N L),
    |p.c-1| < J*p.g^2/p.i.ε^2 → |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 2*β/1000 → matrixCube p.G (1/Real.sqrt p.i.length) →
    ∀ (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i),
    Fits q.setup N ⌊p.i.length⌋₊ m.width.B → Principal p.kinetic → β ≤ 10*q.δ →
    let x := p.i.y*Real.sqrt p.G.det/p.i.length - 1
    let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
      h.good.2.1.1 r
    let A := rates.height φ β J * p.g^2
    (∀ j < r.k, withinCap a P A (j+1) → priorSafe a P j → d.active a j) ∧
    (∀ j ≤ r.k, ∀ t ∈ r.arc j, nearCap a P A p.g j t → priorSafe a P j →
      LowOrders a P j t p.g rates ∧ NearPoints a P j t e.f e.z K e.c)

def NoExit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (m : Method q.setup)
    (rates : Contact.Rates) (B J : ℝ) (p : Record.Point N L) (X : Prop) : Prop :=
  ∃ (r : Mesh q.setup N (micro (L+1) B p.i)),
    ∀ (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i),
    Fits q.setup N ⌊p.i.length⌋₊ m.width.B → Principal p.kinetic → β ≤ 10*q.δ →
    let x := p.i.y*Real.sqrt p.G.det/p.i.length - 1
    let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
      h.good.2.1.1 r
    withinCap a P (rates.height φ β J*p.g^2) (r.k+1) → priorSafe a P r.k → X

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {d} {rates : Contact.Rates} {J : ℝ} {e : TailRange}

theorem PrefixEstimates.scan (h : d.PrefixEstimates rates e J) :
    ∀ᶠ N in atTop, ∀ (p : Record.Point N L) {X : Prop},
      |p.c-1| < J*p.g^2/p.i.ε^2 → |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 2*β/1000 → matrixCube p.G (1/Real.sqrt p.i.length) →
      NoExit W φ q m rates B J p X → d.LocalScan rates J p X := by
  obtain ⟨K,hK,hs⟩ := d.physical_bounds rates e
  filter_upwards [h K hK,hs] with N hn hi
  rintro p X hmass hx hG ⟨r,hr⟩
  refine ⟨r,?_⟩
  intro h ht hp hd
  let x := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  let A := rates.height φ β J*p.g^2
  obtain ⟨ha,hb⟩ := hn p hmass hx hG r h ht hp hd
  refine ⟨fun h₀ => hr h ht hp hd (m.below_supply W φ q p r h ht hp hd x A le_rfl h₀),
    fun j hj h₀ => ha j hj (m.below_supply W φ q p r h ht hp hd x A
      (Nat.succ_le_succ hj.le) h₀),?_⟩
  intro j hj t he h₁ h₂ h₃ h₄
  obtain ⟨hl,htail⟩ := hb j hj t he (m.near_supply W φ q p r h ht hp hd x A hj he h₁ h₂ h₃) h₄
  apply hi p r h ht hp hd (r.onArc hj he) x
  · rw [show -(r.onArc hj he).s = t from neg_neg _]
    exact hl
  · rw [show -(r.onArc hj he).s = t from neg_neg _]
    exact htail

end Survey
end Critical.Shield.Method
