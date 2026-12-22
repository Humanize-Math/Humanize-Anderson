import Critical.CollarPrepared

/-! Evaluate the two forced samples at the source tape while keeping
the reference sample, including its chosen eigenbasis, unchanged. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
variable {Z : Type} [MeasurableSpace Z] (l : Sample Z) (v ω : Z)
  {w D δ : ℝ} {G : KineticMatrix} {hG : matrixCube G (1/8)}

def hold : Sample Z where
  ref := l.ref
  V _ := l.V v
  meas _ := measurable_const
  symm _ := l.symm v

theorem hold_A : (hold l v).A ω = l.A v := rfl

theorem held (h : Ready hG l v w D δ) : Ready hG (hold l v) ω w D δ :=
  ⟨h.kinetic,h.bounded,h.gap⟩

theorem same_outside {p : ℕ} (a : CutLayer Z p) (x y : Cells.Mask p)
    {z : UnitTorus} {R : ℝ}
    (h : ∀ f : UnitTorusL2,
      (∀ᵐ u ∂(volume : Measure UnitTorus), dist u z ≤ R → f u = 0) →
      (a.sample y).V v f = (a.sample x).V ω f) :
    Exterior ((hold (a.sample y) v).A ω) ((a.sample x).A ω) z R := by
  intro u hu
  rw [hold_A,Sample.apply,Sample.apply,h u hu]
  rfl

end Critical.Collar
