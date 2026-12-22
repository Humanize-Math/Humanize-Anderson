import Critical.ScalarAdjust
import Critical.DampedRun

/-! The two resolvents are evaluated at the same mask and sample.
No spectral null set has to be chosen uniformly in the damping. -/
noncomputable section
namespace Critical.Modes.Insertions
open PAM4D FixedMass Readout MeasureTheory
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 440000

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A : Ω → Hamiltonian} {N C β : ℝ} (p : Insertions μ A N C β)
    {σ : ℝ}

theorem scalarCost (i : ℕ) (hσ : 0 < σ) (hu : σ ≤ 1) (j : Fin (p.cells i))
    (x : Cells.Mask (p.cells i)) :
    0 ≤ siteMean μ (p.inverse σ i) j x ∧
    siteMean μ (p.inverse σ i) j x ≤ σ⁻¹^2*siteMean μ ((p.layer i).layer μ).level.R j x := by
  let a := Function.update x j true
  let b := Function.update x j false
  let l := (p.layer i).layer μ
  have hn := p.single hσ i a b
  refine ⟨integral_nonneg (fun ω => (hn.1 ω).nonneg),?_⟩
  unfold siteMean nuclearMean
  rw [← integral_const_mul]
  refine integral_mono hn.2 ((l.level.cost a b).const_mul _) fun ω => ?_
  exact (l.S a).change_damping (l.S b) ω hσ hu (l.same a b) (l.level.nuclear a b ω)

end Critical.Modes.Insertions
