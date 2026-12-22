import Critical.ContactPrior
import Critical.ContactReflect

/-! A physical first hit. The bounds on the stopped kernel are only
needed if all relaxations strictly before that hit succeeded. -/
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

structure Study (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (m : Method q.setup) (L B : ℝ) where
  active : Course (Space Ω) m → ℕ → Prop
  J : ℝ
  tests : PriorLimits W φ m (L+1) B (fun p => p.Origin W φ (L+1) B) active J
  high : 103 < m.H
  lower : 1 ≤ J
  small : 8*(10*q.setup.δ)*J < 1/100

namespace Study
variable {W φ q m} (d : Study W φ q m L B)

def FirstHit (K : ℝ) (p : Record.Point N L) : Prop :=
  let x := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  |x| ≤ 2*β/1000 ∧
  ∃ (r : Mesh q.setup N (micro (L+1) B p.i)) (u : SectionAt r),
    ∀ (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ),
    let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
      h.good.2.1.1 r
    let past := fun j => ∀ i < j, a.trusted (law P : Measure (Space Ω)) i
    (∀ j < u.k, past j → d.active a j) ∧
    (past u.k → (m.physicalContact W φ q p r h u ht hp hd).Integrals (Seed.product P)
      (m.atSection W φ q p r h u ht hp hd) p.g K)

theorem encounters (hT : TalentiSharpSobolev4) :
    ∀ᶠ N in atTop, ∀ (p : Record.Point N L) (K : ℝ),
      d.FirstHit K p → m.Encounter W φ q B K p := by
  obtain ⟨T,ht⟩ := d.tests.uniform hT d.high d.lower d.small
  filter_upwards [eventually_ge_atTop T] with N hN
  rintro p K ⟨hx,r,u,he⟩
  let x := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  refine ⟨r,u,x,hx,fun h fit hp hd => ?_⟩
  let a := Alarm.physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
    h.good.2.1.1 r
  have ha : a.Origin W φ (L+1) B :=
    ⟨N,p.i,p.c,x,p.G,matrixCube_of_upper p.symm p.cube,h.good.2.1.1,r,fit,h,hp,point_mass p.size.length p.mass,hx,rfl⟩
  obtain ⟨hr,hs⟩ := he h fit hp hd
  have hw := ht a ha (hN.trans_eq p.size.length.symm) u.k u.stop hr
  exact ⟨fun j hj => (hw j hj).safe,m.stopped_interior W φ q p r h u fit hp hd (hs hw)⟩

include d in
theorem moving : MovingProbes m := (Classical.choice d.tests.family).moving

end Study
end Critical.Shield.Method
