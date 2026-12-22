import Critical.MaskedNuclear
import Critical.MaskedCount
import Critical.TraceChain

/-! The screened insertions are specified on the common Fourier domain.
Matching at the start and across levels is equality of operators on
that domain. In particular no choices of eigenvectors have to match. -/
noncomputable section
namespace Critical.Modes
open PAM4D FixedMass Readout MeasureTheory ShortTest
open scoped ENNReal FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 950000

variable {Ω : Type*} [MeasurableSpace Ω]

/-- At fixed cutoff all sample masks at a given level have the same
principal part. The crude nuclear envelope is only used for integrability. -/
structure Layer (μ : Measure Ω) (n : ℕ) where
  S : Cells.Mask n → Sample Ω
  same : ∀ x y, (S x).ref.D = (S y).ref.D
  envelope : Ω → ℝ
  integrable : Integrable envelope μ
  difference : ∀ x y ω, NuclearTail ((S x).V ω - (S y).V ω) (envelope ω) 0

namespace Layer
variable {μ : Measure Ω} {n : ℕ} (b : Layer μ n)

def level : UnitLevel μ n :=
  Sample.unitLevel μ b.S
    (fun x y ω => ((b.S x).damped_nuclear (b.S y) (b.same x y) ω
      (b.difference x y ω).nuclear).1)
    (fun x y => (b.S x).damped_cost_integrable (b.S y) (b.same x y)
      (fun ω => (b.difference x y ω).nuclear) b.integrable
      (fun ω => (b.difference x y ω).nuc_le))

theorem overlap (N : ℝ) (x : Cells.Mask n) (ω : Ω)
    {A : Hamiltonian} {v : LowProject.Basis} {e : ℕ → ℝ}
    (mem : ∀ j, v j ∈ UnitTorusDomain)
    (eig : ∀ j, A ⟨v j,mem j⟩ = (e j:ℂ) • v j)
    (ha : (b.S x).A ω = A) :
    TraceOverlap.trace N v e = b.level.Y N x ω := by
  have hi := (b.S x).damped_spec ω
  rw [ha] at hi
  have hd := TraceDifference.diagonal mem eig (R := (b.S x).damped ω) hi.inverse_apply
  rw [TraceDifference.spectral N hd,UnitLevel.Y,
    TraceDifference.spectral N (b.level.diag x ω)]
  rfl

end Layer

end Critical.Modes
