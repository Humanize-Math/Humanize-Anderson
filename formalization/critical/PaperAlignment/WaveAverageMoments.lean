import PaperAlignment.WaveAverageClip
import Mathlib.Probability.Variance

/-! The fifteen terms of the fourth joint cumulant with slots X,X,Y,Y.
Group the four 1+3 partitions, the three 2+2 partitions, and the six
2+1+1 partitions. No independence of the variables is assumed. -/
noncomputable section
namespace Critical.Waves
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
set_option maxHeartbeats 420000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} {S Z : WaveIndex n → Ω → ℝ}
    {b A E D F : ℝ}

def fourthPair (μ : Measure Ω) (X Y : Ω → ℝ) : ℝ :=
  let ex := ∫ ω, X ω ∂μ
  let ey := ∫ ω, Y ω ∂μ
  let xx := ∫ ω, X ω ^ 2 ∂μ
  let yy := ∫ ω, Y ω ^ 2 ∂μ
  let xy := ∫ ω, X ω * Y ω ∂μ
  (∫ ω, X ω ^ 2 * Y ω ^ 2 ∂μ)
    - 2*ex*(∫ ω, X ω * Y ω ^ 2 ∂μ) - 2*ey*(∫ ω, X ω ^ 2 * Y ω ∂μ)
    - (xx * yy + 2 * xy^2) + 2*(xx*ey^2 + yy*ex^2 + 4*xy*ex*ey)
    - 6*ex^2*ey^2

theorem fourthPair_centered {X Y : Ω → ℝ} (hx : (∫ ω, X ω ∂μ) = 0)
    (hy : (∫ ω, Y ω ∂μ) = 0) :
    (∫ ω, X ω ^ 2 * Y ω ^ 2 ∂μ) -
      (∫ ω, X ω ^ 2 ∂μ) * (∫ ω, Y ω ^ 2 ∂μ) =
      2 * (∫ ω, X ω * Y ω ∂μ) ^ 2 + fourthPair μ X Y := by
  simp only [fourthPair,hx,hy]
  ring

theorem square_L2 {X : Ω → ℝ} (h : MemLp X 4 μ) : MemLp (fun ω => X ω ^ 2) 2 μ := by
  apply (memLp_two_iff_integrable_sq (h.aestronglyMeasurable.pow 2)).mpr
  have hh := h.norm_rpow (by norm_num) (by norm_num)
  have he (ω : Ω) : ‖X ω‖ ^ (4:ℝ) = (X ω ^ 2)^2 := by
    rw [show (4:ℝ) = ((2*2:ℕ):ℝ) by norm_num,Real.rpow_natCast,pow_mul,Real.norm_eq_abs,sq_abs]
  apply (memLp_one_iff_integrable.mp hh).congr
  filter_upwards with ω
  rw [show (4:ENNReal).toReal = (4:ℝ) by norm_num]
  exact he ω

theorem squareMean_L2 (h : ∀ k, MemLp (Z k) 4 μ) :
    MemLp (fun ω => squareMean (fun k => Z k ω)) 2 μ := by
  have h₀ := memLp_finset_sum Finset.univ (fun k _ => square_L2 (h k))
  simp only [squareMean,div_eq_mul_inv]
  simp_rw [mul_comm _ (((n:ℝ)^4)⁻¹)]
  exact h₀.const_mul _

variable [IsProbabilityMeasure μ]

theorem squareMean_expect (h : ∀ k, MemLp (Z k) 4 μ) :
    (∫ ω, squareMean (fun k => Z k ω) ∂μ) =
      (∑ k, ∫ ω, Z k ω ^ 2 ∂μ) / (n:ℝ)^4 := by
  unfold squareMean
  rw [integral_div,integral_finset_sum _ (fun k _ =>
    (square_L2 (h k)).integrable one_le_two)]

omit [IsProbabilityMeasure μ] in
theorem squareMean_square (h : ∀ k, MemLp (Z k) 4 μ) :
    (∫ ω, squareMean (fun k => Z k ω) ^ 2 ∂μ) =
      (∑ k, ∑ l, ∫ ω, Z k ω ^ 2 * Z l ω ^ 2 ∂μ) / ((n:ℝ)^4)^2 := by
  have hi (k l) : Integrable (fun ω => Z k ω ^ 2 * Z l ω ^ 2) μ :=
    memLp_one_iff_integrable.mp ((square_L2 (h l)).mul' (square_L2 (h k)))
  simp only [squareMean,div_pow,sq (∑ _, _)]
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [integral_div,integral_finset_sum _ (fun k _ =>
    integrable_finset_sum _ fun l _ => hi k l)]
  simp_rw [integral_finset_sum _ (fun l _ => hi _ l)]

end Critical.Waves
end
