import Critical.RadialUpdate

/-! The screened potentials on the original sample space depend
continuously on the mass at every stage of a fixed mesh. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance radialPhysicalFacts : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology



namespace Vary
open Alarm.Mass VaryMass

variable (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
  (hd : β ≤ 10*q.δ) {D : Set ℝ} (hm : ∀ c ∈ D, |c| ≤ L*Real.exp (2*N))
  {j : ℕ}


def course (c : ℝ) :=
  Alarm.physical W φ m (L+1) B N p.i c (p.i.y*Real.sqrt p.G.det/p.i.length - 1)
    (matrixCube_of_upper p.symm p.cube) h.good.2.1.1 r

def atMass (c : ℝ) (hc : |c| ≤ L*Real.exp (2*N)) : Record.Point N L :=
  {p with c := c, mass := hc}

def before (j : ℕ) (c : ℝ) :=
  (m.restored W φ p.i r B c p.kinetic (Readout.reference p) h.good.2.1.1 j).start

include ht hp hm in
theorem potentials (hj : j ≤ r.k) (z : ℕ → Ω) :
    ContinuousOn (fun c => (before W φ q m p r h j c).V z) D := by
  let d (c : ℝ) := Seed.sample φ (Seed.copy W 0) B p.i c p.kinetic
  have hc := initial_cont W φ B p.i p.kinetic (restore W z)
  refine phases W m r h.good.2.1.1 (Readout.reference p) d (restore W z)
    (fun _ _ _ _ => rfl) hc.continuousOn ?_ hj
  intro c hu k hk
  exact m.gap W r (matrixCube_of_upper p.symm p.cube) h.good.2.1.1 (d c) ht h.good rfl hp
    (seed_commutes φ (Seed.copy W 0) B p.i c _) (restore W z)
    (h.clipped (point_mass p.size.length (hm c hu)) _ _) k hk.le _
    (r.step k hk).1 (r.drift k hk).2

include ht hp hm in
theorem bounded (hj : j ≤ r.k) (c : ℝ) (hc : c ∈ D) (z : ℕ → Ω) :
    ‖(before W φ q m p r h j c).V z‖ ≤ q.setup.potential/micro (L+1) B p.i :=
  Alarm.physical_bound W φ m (matrixCube_of_upper p.symm p.cube) h.good.2.1.1 r ht h hp
    (point_mass p.size.length (hm c hc)) 0 (restore W z) j hj

include ht hp hd in
theorem height (hj : j ≤ r.k) (c : ℝ) (hc : |c| ≤ L*Real.exp (2*N))
    {x : ℝ} (hx : x ∈ r.arc j) :
    heightAt (course W φ q m p r h c) P j x =
      arcMean (Readout.reference p) (before W φ q m p r h j c) (Seed.product P) x :=
  (m.track_supply W φ q (atMass p c hc) r h ht hp hd
    (p.i.y*Real.sqrt p.G.det/p.i.length - 1) hj hx).symm

end Vary
end Critical.Shield.Method
