import Critical.ContactVolumePrefix
import Critical.ContactEighthVisit

/-! Physical records in the shrinking matrix window. The same record
provides the initial mass, the matrix limit and the reference clock. -/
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


def AdmissibleRecord (m : Method q.setup) (L B J : ℝ) (a : Course (Space Ω) m) : Prop :=
  ∃ (N : ℝ) (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i),
    Fits q.setup N ⌊p.i.length⌋₊ m.width.B ∧ Principal p.kinetic ∧ β ≤ 10*q.δ ∧
    |p.c-1| < J*p.g^2/p.i.ε^2 ∧ |p.i.y*Real.sqrt p.G.det/p.i.length - 1| ≤ 2*β/1000 ∧
    matrixCube p.G (1/Real.sqrt p.i.length) ∧
    a = Alarm.physical W φ m (L+1) B N p.i p.c (p.i.y*Real.sqrt p.G.det/p.i.length - 1)
      (matrixCube_of_upper p.symm p.cube) h.good.2.1.1 r

variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}

namespace AdmissibleRecord

theorem born (e : AdmissibleRecord W φ q m L B J a) :
    ∃ c, a.Born W φ (L+1) B c ∧
      |c-1| < J*(coupling a.i.strength a.i.ε)^2/a.i.ε^2 := by
  obtain ⟨N,p,r,h,ht,hp,_,hc,hx,_,rfl⟩ := e
  exact ⟨p.c,⟨N,p.i,p.i.y*Real.sqrt p.G.det/p.i.length - 1,p.G,matrixCube_of_upper p.symm p.cube,
    h.good.2.1.1,r,ht,h,hp,point_mass p.size.length p.mass,hx,rfl⟩,hc⟩

theorem origin (e : AdmissibleRecord W φ q m L B J a) : a.Origin W φ (L+1) B :=
  e.born.choose_spec.1.origin

theorem matrix (e : AdmissibleRecord W φ q m L B J a) :
    ∃ (G : KineticMatrix) (hG : matrixCube G (1/8)), matrixCube G (1/Real.sqrt a.i.length) ∧
      a.a = matrixHeat G hG ∧ a.x = a.i.y*Real.sqrt G.det/a.i.length - 1 := by
  obtain ⟨N,p,r,h,_,_,_,_,_,hc,rfl⟩ := e
  exact ⟨p.G,matrixCube_of_upper p.symm p.cube,hc,rfl,rfl⟩

theorem reference (hl : Tendsto (length v) atTop atTop)
    (e : ∀ n, AdmissibleRecord W φ q m L B J (v n).p) : Nonempty (Reference v) := by
  choose G hG h using fun n => (e n).matrix
  refine ⟨⟨G,hG,?_,fun n => (h n).2.1,fun n => (h n).2.2⟩⟩
  have ht : Tendsto (fun n => 1/Real.sqrt (length v n)) atTop (𝓝 0) := by
    simpa only [Pi.inv_apply,Real.sqrt_inv,Real.sqrt_zero,one_div] using hl.inv_tendsto_atTop.sqrt
  change Tendsto (fun n i j => G n i j) atTop (𝓝 fun i j => (1:KineticMatrix) i j)
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => by
    rw [Real.norm_eq_abs]
    exact (h n).1 i j) ht

end AdmissibleRecord

end Critical.Shield.Method
