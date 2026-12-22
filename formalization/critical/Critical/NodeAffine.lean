import Critical.NodeGate
import Critical.NodeEvaluate
import Critical.CollarLine

/-! Identification of each displaced member of the scalar pencil
with the grid resolvent of the physical sample. -/
noncomputable section
namespace Critical.Collar.Node
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 530000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open LocalAverage
variable {φ : UnitTorusMollifier} {ε r w : ℝ} {z : UnitTorus}
  {hε : 0 < ε} (d : Response φ hε z r w) {Z Y : Type}
  [MeasurableSpace Z] [MeasurableSpace Y]
  (b : Sample Z) (ω : Z) (c : Sample Y) (v : Y) (g x : ℝ)
  {a : ℝ} (s : Schedule a) (i j k : ℕ)

include d

theorem displaced (σ : ℝ) (h : Response.Line φ hε z r w b ω c v g x) :
    pencil b ω d.P (g/w^2) σ x = base c v σ := by
  refine LinearMap.ext fun u => ?_
  rw [d.equation,base,base,LinearMap.sub_apply,LinearMap.sub_apply,
    b.apply,c.apply,h.1,h.2,ContinuousLinearMap.sub_apply]
  abel

theorem shifted (hk : 0 < k) (h : Response.Line φ hε z r w b ω c v g x) :
    Shifted b ω d.P g (w^2) (damping s i k) x (addend s i (j+1))
      (nodes (s.data i) (s.scalar i) c.A (j+1) k v) := by
  rw [Shifted,displaced d b ω c v g x _ h]
  exact actual_inverse c v s i j k hk

end Critical.Collar.Node
