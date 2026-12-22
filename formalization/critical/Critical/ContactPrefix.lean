import Critical.ContactUniform
import Critical.AlarmPrefix

/-! A physical contact condition. The probability test is the same
one used by the activation induction, restricted to visited times. -/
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

def Encounter (B K : ℝ) (p : Record.Point N L) : Prop :=
  ∃ (r : Mesh q.setup N (micro (L+1) B p.i)) (u : SectionAt r) (x : ℝ),
    |x| ≤ 2*β/1000 ∧
    ∀ (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ),
    (∀ k < u.k, (physical W φ m (L+1) B N p.i p.c x (matrixCube_of_upper p.symm p.cube)
      h.good.2.1.1 r).safe (law P : Measure (Space Ω)) k) ∧
    Nonempty (InteriorKernels (m.atSection W φ q p r h u ht hp hd) p.g K)

theorem encounter_hit (he : m.Encounter W φ q B K p) : m.Hit W φ q B K p := by
  obtain ⟨r,u,x,hx,he⟩ := he
  refine ⟨r,u,x,fun h ht hp hd => ?_⟩
  obtain ⟨hw,hs⟩ := he h ht hp hd
  refine ⟨⟨hx,fun k hk t => ?_⟩,hs⟩
  let b := Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic
  exact (measureReal_mono (m.alarms W r (Readout.reference p) h.good.2.1.1 b k t)).trans
    (hw k hk t)

theorem encounter_mono (he : m.Encounter W φ q B K p) {J : ℝ} (hj : K ≤ J) :
    m.Encounter W φ q B J p := by
  obtain ⟨r,u,x,hx,he⟩ := he
  refine ⟨r,u,x,hx,fun h ht hp hd => ?_⟩
  obtain ⟨hw,⟨hs⟩⟩ := he h ht hp hd
  refine ⟨hw,⟨⟨hs.c,hs.L,hs.D,hs.positive,hs.nonneg,hs.large,hs.dominates,hs.allowance.trans hj,
    hs.contact,?_,hs.joint,hs.kernel,{hs.rows with cost := hs.rows.cost.trans ?_}⟩⟩⟩
  · obtain ⟨ν,ρ,h₁,h₂,h₃,h₄,h₅⟩ := hs.smooth.kernel
    exact ⟨ν,ρ,h₁,h₂,h₃.trans (mul_le_mul_of_nonneg_right (by linarith only [hj])
      (Real.rpow_nonneg p.g_positive.le _)),h₄,h₅⟩
  · linarith only [hj]

end Critical.Shield.Method
