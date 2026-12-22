import PaperAlignment.TracePrefix

/-! The exact weighted trace estimate before any summation of probabilities
or replacement of the damping. -/
noncomputable section
namespace Critical.Modes.Insertions
open PAM4D FixedMass Readout MeasureTheory Filter Seed
open scoped ENNReal FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : Ω → Hamiltonian} {N C β : ℝ} {p : Insertions μ A N C β}
  {F σ : ℝ} {m : ℕ}

namespace LocalCosts
variable (d : p.LocalCosts F)

theorem weighted (v : Ω → LowProject.Basis) (e : Ω → ℕ → ℝ)
    (mem : ∀ ω j, v ω j ∈ UnitTorusDomain)
    (eig : ∀ ω j, A ω ⟨v ω j,mem ω j⟩ = (e ω j:ℂ) • v ω j)
    (hσ : 0 < σ) (hu : σ ≤ 1) (hm : m ≤ p.k) :
    (∫ ω, nuc (p.start σ 0 ω - p.start σ m ω) ∂μ) ≤
      C * F * σ⁻¹^2 * Real.exp (4*β*N) * (∑ i ∈ Finset.range m, d.weight i) +
        σ⁻¹^2 * (∑ i ∈ Finset.range m, d.fee i) := by
  have hj (i : ℕ) (hi : i < m) := d.join i (hi.trans_le hm) hσ
  have hd (i : ℕ) (hi : i ≤ m) (x : Cells.Mask (p.cells i)) :=
    prefix_cost (p.inverse σ) m hj
      (fun j _ y => ((p.layer j).sample y).atDamping_measurable σ)
      (fun j _ => p.single hσ j) i hi x
  simp only [p.inverse_empty] at hd
  refine NuclearPath.tracecomp (chain := p.chain v e mem eig) {
    large := by linarith only [p.ready.2.1]
    m := m
    stop := hm
    R := p.inverse σ
    initial := p.inverse_empty _ _
    finish := p.inverse_empty _ _
    join := hj
    nuclear := fun i hi x => (hd i hi x).1
    integrable := fun i hi x => (hd i hi x).2
    single := fun i _ x y => (p.single hσ i x y).2
    a := fun i => σ⁻¹^2 * F * d.weight i
    r := fun i => σ⁻¹^2 * d.fee i
    pos := ?_
    sites := fun i hi t ht => d.sites hσ hu i (hi.trans_le hm) t ht
    total := ?_ }
  · intro i _
    exact mul_nonneg (mul_nonneg (sq_nonneg _) d.positive)
      (mul_nonneg (inv_nonneg.mpr (p.layer i).time.le) (peak_nonneg μ (d.b i)))
  · rw [← Finset.mul_sum,← Finset.mul_sum]
    exact le_of_eq (by ring)

end LocalCosts
end Critical.Modes.Insertions
