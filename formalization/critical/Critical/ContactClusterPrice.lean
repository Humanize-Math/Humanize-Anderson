import Critical.ContactClusterPhysical
import Critical.AlarmIdentified
import Critical.ContactBridgePath
import Critical.ContactRawShift
import Critical.ContactArcScan
import Critical.StayChart

/-! The fourth connected integral on the physical scan follows
from a single-point moment of the reduced kernel. -/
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

open Stay.Source.EndpointKernel

variable [StandardBorelSpace Ω] [Nonempty Ω]

include d in
theorem quarter_price :
    ∀ᶠ N in atTop, ∀ (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
      (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ) (u : SectionAt r),
      let y := m.physicalContact W φ q p r h u ht hp hd
      y.ReducedPoint (Seed.product P) (le_refl (1/4:ℝ)) p.g →
      connectedPrice (Seed.product P) (y.originDensity (Seed.product P) (le_refl (1/4:ℝ))) ≤
        p.g^(63/16:ℝ)*y.S^6 := by
  obtain ⟨f⟩ := d.tests.family
  obtain ⟨b,M,hb,hM,he⟩ := m.quarter_clusters W φ q (L := L) (B := B) f.profiles
  filter_upwards [he,Trajectory.Chart.small_coupling
    (Contact.reduced_four (Q := Seed.product P) hb hM)] with N hN hn
  intro p r h ht hp hd u y hh
  exact hn p.i p.size y (m.atSection W φ q p r h u ht hp hd) (le_refl (1/4:ℝ))
    (m.raw_covariant W φ q p r h u ht hp hd d.moving) hh (hN p r h ht hp hd u)

end Survey
end Critical.Shield.Method
