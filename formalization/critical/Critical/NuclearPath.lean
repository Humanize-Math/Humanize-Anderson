import Critical.TraceMotion
import Critical.Nuclear

/-! §6. The observable at a partially inserted stage is the nuclear
norm of its difference from the initial resolvent. Neither resolvent
separately has to be trace class. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : Ω → UnitTorusOperator)

structure NuclearPath {T : Ω → ℝ} {N cap : ℝ} (chain : TraceChain μ T N cap)
    (bound : ℝ) where
  large : 1 ≤ N
  m : ℕ
  stop : m ≤ chain.k
  R : ∀ i, Cells.Mask (chain.cells i) → Ω → UnitTorusOperator
  initial : R 0 (fun _ => false) = A
  finish : R m (fun _ => false) = B
  join : ∀ i < m, R i (fun _ => true) = R (i+1) (fun _ => false)
  nuclear : ∀ i ≤ m, ∀ x ω, Nuclear (A ω - R i x ω)
  integrable : ∀ i ≤ m, ∀ x, Integrable (fun ω => nuc (A ω - R i x ω)) μ
  single : ∀ i < m, ∀ x y, Integrable (fun ω => nuc (R i x ω - R i y ω)) μ
  a : ℕ → ℝ
  r : ℕ → ℝ
  pos : ∀ i < m, 0 ≤ a i
  sites : ∀ i < m, ∀ t ∈ Set.Icc (0:ℝ) 1,
    Nonempty (SiteEstimate (traceMean μ (chain.Y i)) (siteMean μ (R i)) t (a i) (r i))
  total : (∑ i ∈ Finset.range m, a i) * cap + ∑ i ∈ Finset.range m, r i ≤ bound

namespace NuclearPath
variable {μ A B} {T : Ω → ℝ} {N cap : ℝ} {chain : TraceChain μ T N cap}
    {bound : ℝ} (p : NuclearPath μ A B chain bound)

theorem change (i : ℕ) (hi : i < p.m) (x y : Cells.Mask (chain.cells i)) :
    |nuclearMean μ A (p.R i x) - nuclearMean μ A (p.R i y)| ≤
      nuclearMean μ (p.R i x) (p.R i y) := by
  let U := p.R i x
  let V := p.R i y
  have huv (ω) : Nuclear (U ω - V ω) := by
    simpa [U,V] using (p.nuclear i hi.le y ω).sub (p.nuclear i hi.le x ω)
  have he (ω) : |nuc (A ω - U ω) - nuc (A ω - V ω)| ≤ nuc (U ω - V ω) := by
    have hu := nuc_triangle (p.nuclear i hi.le x ω) (huv ω)
    have hv : Nuclear (V ω - U ω) := by simpa using (huv ω).neg
    have hw := nuc_triangle (p.nuclear i hi.le y ω) hv
    rw [nuc_sub_comm (V ω) (U ω)] at hw
    unfold U V at *
    rw [abs_le]
    constructor <;> linarith only [hu,hw]
  unfold nuclearMean
  rw [← integral_sub (p.integrable i hi.le x) (p.integrable i hi.le y)]
  refine (abs_integral_le_integral_abs).trans ?_
  exact integral_mono ((p.integrable i hi.le x).sub (p.integrable i hi.le y)).abs
    (p.single i hi x y) he

include p
theorem nuclear_end (ω : Ω) : Nuclear (A ω - B ω) := by
  rw [← p.finish]
  exact p.nuclear p.m le_rfl _ ω

theorem integral_end : Integrable (fun ω => nuc (A ω - B ω)) μ := by
  rw [← p.finish]
  exact p.integrable p.m le_rfl _

theorem tracecomp [IsProbabilityMeasure μ] : (∫ ω, nuc (A ω - B ω) ∂μ) ≤ bound := by
  have hm := chain.movement p.large p.m p.stop
    (fun i x => nuclearMean μ A (p.R i x)) (fun i hi => congrArg (nuclearMean μ A) (p.join i hi))
    (fun i => siteMean μ (p.R i)) (fun i hi j x => p.change i hi _ _)
    p.a p.r p.pos p.sites
  dsimp only at hm
  rw [p.initial,p.finish,show nuclearMean μ A A = 0 by simp [nuclearMean],sub_zero] at hm
  exact hm.trans p.total

theorem norm_bound [IsProbabilityMeasure μ]
    (hi : Integrable (fun ω => ‖A ω - B ω‖) μ) :
    (∫ ω, ‖A ω - B ω‖ ∂μ) ≤ bound :=
  (integral_mono hi p.integral_end (fun ω => (p.nuclear_end ω).norm_le)).trans p.tracecomp

end NuclearPath
end Critical
