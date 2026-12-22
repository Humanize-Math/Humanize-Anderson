import PaperAlignment.TraceWeighted

/-! Proposition trtransfer. The accuracy requested of the one-cell
approximation pays for both resolvents, the cells and the levels. -/
noncomputable section
namespace Critical.Modes.Insertions
open PAM4D FixedMass Readout MeasureTheory Filter Seed
open scoped ENNReal FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A : Ω → Hamiltonian} {N C β : ℝ} {p : Insertions μ A N C β}
  {F σ n K : ℝ} {m : ℕ}

namespace LocalCosts
variable (d : p.LocalCosts F)

theorem fees (hn : N ≤ n) (hσ : Real.exp (-n) ≤ σ) (hm : m ≤ p.k)
    (hc : ∀ i < p.k, (p.cells i : ℝ)*(p.layer i).t^2 ≤ 1)
    (he : ∀ i < p.k, d.err i ≤ (p.layer i).t^2 * Real.exp (-(K+3)*n)) :
    σ⁻¹^2 * (∑ i ∈ Finset.range m, d.fee i) ≤ Real.exp (-K*n) := by
  have hs : σ⁻¹ ≤ Real.exp n := by
    simpa only [one_div,Real.exp_neg,inv_inv] using one_div_le_one_div_of_le (Real.exp_pos _) hσ
  have hs' := pow_le_pow_left₀ (inv_nonneg.mpr ((Real.exp_pos _).le.trans hσ)) hs 2
  have hm' := p.ready.total ((Nat.cast_le.mpr hm).trans p.count)
  rw [Finset.mul_sum]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hm'.2 (Real.exp_pos (-K*n)).le).trans_eq
    (mul_one _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := (Finset.mem_range.mp hi).trans_le hm
  have hfee : d.fee i ≤ Real.exp (-(K+3)*n) := by
    unfold fee
    refine (mul_le_mul_of_nonneg_left (he i hi') (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (hc i hi')
  refine (mul_le_mul hs' hfee (mul_nonneg (Nat.cast_nonneg _) (d.signs i hi').2)
    (sq_nonneg _)).trans ?_
  rw [sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith only [hn])

theorem trtransfer (v : Ω → LowProject.Basis) (e : Ω → ℕ → ℝ)
    (mem : ∀ ω j, v ω j ∈ UnitTorusDomain)
    (eig : ∀ ω j, A ω ⟨v ω j,mem ω j⟩ = (e ω j:ℂ) • v ω j)
    (hi : Integrable (fun ω => TraceOverlap.trace N (v ω) (e ω)) μ)
    (hn : N ≤ n)
    (hc : ∀ i < p.k, (p.cells i : ℝ)*(p.layer i).t^2 ≤ 1)
    (he : ∀ i < p.k, d.err i ≤ (p.layer i).t^2 * Real.exp (-(K+3)*n)) :
    (1 + ∫ ω, TraceOverlap.trace N (v ω) (e ω) ∂μ) ≤ (C+1)*Real.exp (4*β*N) ∧
    (∀ i < p.k, ∀ t ∈ Set.Icc (0:ℝ) 1, Cells.mean
      (traceMean μ (((p.layer i).layer μ).level.Y N)) t ≤ C*Real.exp (4*β*N)) ∧
    ∀ σ ∈ Set.Icc (Real.exp (-n)) 1, ∀ m ≤ p.k,
      (∫ ω, nuc (p.start σ 0 ω - p.start σ m ω) ∂μ) ≤
        C * F * σ⁻¹^2 * Real.exp (4*β*N) * (∑ i ∈ Finset.range m, d.weight i) +
        Real.exp (-K*n) := by
  let c := p.chain v e mem eig
  have hN : 1 ≤ N := by linarith only [p.ready.2.1]
  refine ⟨?_, c.uniform hN, ?_⟩
  · have hb := p.ready.1
    have hn' := zero_lt_one.trans_le hN
    have h₀ : 1 ≤ Real.exp (4*β*N) := Real.one_le_exp_iff.mpr (by positivity)
    have hr (ω : Ω) : TraceOverlap.trace N (v ω) (e ω) ≤ LowProject.rank N := by
      have hh (j : ℕ) := (LowProject.weight_range N (v ω) j).1
      have hb (j : ℕ) : LowProject.weight N (v ω) j * (1+(e ω j)^2)⁻¹ ≤
          LowProject.weight N (v ω) j :=
        mul_le_of_le_one_right (hh j)
          (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _)))
      have ht := (LowProject.summable_weight N (v ω)).of_nonneg_of_le
        (fun j => mul_nonneg (hh j) (by positivity)) hb
      exact le_of_tendsto ht.hasSum (Eventually.of_forall fun s =>
        (Finset.sum_le_sum fun j _ => hb j).trans (LowProject.weight_sum N (v ω) s))
    have h₁ := (c.interpolation hN hi hr).bound
    rw [add_mul,one_mul,add_comm]
    exact add_le_add h₁ h₀
  · intro σ hσ m hm
    exact (d.weighted v e mem eig ((Real.exp_pos _).trans_le hσ.1) hσ.2 hm).trans
      (add_le_add le_rfl (d.fees hn hσ.1 hm hc he))

end LocalCosts
end Critical.Modes.Insertions
