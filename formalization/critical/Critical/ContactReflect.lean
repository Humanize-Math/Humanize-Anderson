import Critical.ContactPrefix
import Critical.ContactSmooth

/-! Conjugation of the exact stopped path on the restored noise space. -/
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

open Alarm RealAxis.HeatSymbol

variable (u : SectionAt r)
    (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic) (hd : β ≤ 10*q.δ)

theorem stopped_real (ω : ℕ → Ω) :
    Reflects ((m.physicalContact W φ q p r h u ht hp hd).T ω) := by
  let G := matrixCube_of_upper p.symm p.cube
  let a := Alarm.physical W φ m (L+1) B N p.i p.c 0 G h.good.2.1.1 r
  have ho : a.Origin W φ (L+1) B := by
    refine ⟨N,p.i,p.c,0,p.G,G,h.good.2.1.1,r,ht,h,hp,point_mass p.size.length p.mass,?_,rfl⟩
    rw [abs_zero]
    have := q.beta
    positivity
  have hm := ho.reflects u.k (restore W ω) (time_pos u.s)
  change Reflects (Local.op (Readout.reference p)
      ((m.reached W φ q p r h u.k).start.A ω) (time u.s)) at hm
  have he : Screen.corr (Readout.reference p) (time u.s) = (Readout.reference p).L u.s := by
    rw [time,Screen.corr_radius _ (Real.exp_pos _),Real.log_exp,neg_neg]
  unfold Local.op at hm
  rw [he] at hm
  exact hm

theorem stopped_interior
    (hs : (m.physicalContact W φ q p r h u ht hp hd).Integrals (Seed.product P)
      (m.atSection W φ q p r h u ht hp hd) p.g K) :
    Nonempty (InteriorKernels (m.atSection W φ q p r h u ht hp hd) p.g K) :=
  hs.interior p.g_positive rfl (m.stopped_real W φ q p r h u ht hp hd)

end Critical.Shield.Method
