import Critical.ContactShift

/-! Sufficient estimates at an interior exit. Only one scalar mass,
the stopped moment estimates and the activations of earlier insertions
are used. All changes of law and scalar mask comparisons are internal. -/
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

def atSection (u : SectionAt r) (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B)
    (hp : Principal p.kinetic) (hd : β ≤ 10*q.δ) :=
  (m.physicalContact W φ q p r h u ht hp hd).source (Seed.product P) p.G
    (matrixCube_of_upper p.symm p.cube) rfl

def Hit (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (m : Method q.setup) (B K : ℝ)
    (p : Record.Point N L) : Prop :=
  ∃ (r : Mesh q.setup N (micro (L+1) B p.i)) (u : SectionAt r) (x : ℝ),
    ∀ (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
      (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
      (hd : β ≤ 10*q.δ),
    m.PrefixSafe W φ q p r h u x ∧
    Nonempty (InteriorKernels (m.atSection W φ q p r h u ht hp hd) p.g K)

variable [StandardBorelSpace Ω] [Nonempty Ω]

include h in
theorem hit_evidence {f : UnitTorusL2} (hf : Trajectory.RealProbe f)
    (basis : m.ReadyBasis φ (L+1) B) (hm : MovingProbes m)
    (a : m.ContactRange W φ q f K (L+1) B N p.i)
    (hp : Principal p.kinetic) (hd : β ≤ 10*q.δ)
    (hK : q.setup.loss.K ≤ K)
    (cost : 2*Real.exp (1/2)+1+auxCost f (contactBound β) ≤ K)
    (hh : m.Hit W φ q B K p) {R : (ℕ → Ω) → UnitTorusOperator}
    (he : R =ᵐ[(Seed.product P : Measure (ℕ → Ω))] RecordContour.original p φ (Seed.copy W 0)) :
    Nonempty (KernelEvidence φ (Seed.copy W 0) f R p.g K β) := by
  obtain ⟨r,u,x,hh⟩ := hh
  obtain ⟨ha,⟨hs⟩⟩ := hh h a.grid.fits hp hd
  refine ⟨⟨N,L,p,rfl,he,m.physicalContact W φ q p r h u a.grid.fits hp hd,
    m.stopAt W φ q p r h u f basis a hp hd hf hK ha,?_,u.short,cost,p.G,
    matrixCube_of_upper p.symm p.cube,rfl,hs⟩⟩
  exact m.stop_shifts W φ q p r h u f basis a hp hd hf hK hm ha

end Critical.Shield.Method
