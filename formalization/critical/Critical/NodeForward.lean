import Critical.NodeGate
import Critical.NodeSymmetry
import Critical.NodeInput

/-! The original constant test is real and the adjoint solution
is exactly the reflected forward solution. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open LocalAverage
variable {Z : Type} [MeasurableSpace Z] (b : Sample Z) (ω : Z)
  {c : ℝ} (s : Schedule c) (i j k : ℕ)

theorem real_addend (g : UnitTorusL2) :
    (addend s i j).adjoint (unitTorusL2Conjugation g) =
      unitTorusL2Conjugation (addend s i j g) := by
  refine ext_inner_left ℂ fun f => ?_
  have hp (u v : UnitTorusL2) : ⟪u,(s.data i).P v⟫_ℂ = ⟪(s.data i).P u,v⟫_ℂ :=
    Phalf_inner (s.hr i) u v
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [addend,ContinuousLinearMap.mul_apply]
  rw [← hp,left_real,symmetric,← left_real,hp]

theorem forward (hk : 0 < k) :
    Forward (base b ω (damping s i k)) (addend s i (j+1))
      (nodes (s.data i) (s.scalar i) b.A (j+1) k ω) (s.data i).e (s.d i) := by
  refine ⟨(actual_inverse b ω s i j k hk).1,real_addend s i (j+1),?_,s.hd i⟩
  change unitTorusL2Conjugation zeroMode = zeroMode
  rw [zeroMode,unitTorusL2Conjugation_mode,neg_zero]

end Critical.Collar.Node
