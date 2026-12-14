import FixedMass.RareRoughKernelWeightLimit
import FixedMass.PhysicalHeatKernelSpatialDecay

/-! The selected Euclidean smoothed kernel inherits the deterministic
exponential off-diagonal bound of the physical kernels. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance rareRoughProfileKernelDecayUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_rareRoughProfile_exponential_bound_of_scaled_limit
    {m δ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {η : ℝ} (hη : 0 < η) (r ρ : ℕ → ℝ)
      (hr : ∀ n, 0 < r n) (hρ : ∀ n, 0 < ρ n)
      (hr₀ : Tendsto r atTop (𝓝 0)) (hRel : Tendsto (fun n ↦ ρ n/r n) atTop (𝓝 η))
      (U : ℕ → ScreeningPotentialSection Ω) (ω : ℕ → Ω)
      (hGap : ∀ᶠ n in atTop, physicalScreeningGapAt m hm (hρ n) δ ((U n).operator (ω n)))
      (z : ℕ → UnitTorus) (T : Coordinates 4 → Coordinates 4 → ℂ),
      let ht (n : ℕ) := mul_pos hα (sq_pos_of_pos (hρ n))
      let X (n : ℕ) (x : Coordinates 4) := rareRoughCellProjection (r n) (z n) x
      let V (n : ℕ) := effectivePotential (cutoffGreen m ((ρ n)^2) hm (pow_pos (hρ n) 2)) ((U n).operator (ω n))
      (∀ x y, Tendsto (fun n ↦ (r n)^6 • physicalHeatSmoothedKernel (ht n) (V n) (X n x,X n y))
        atTop (𝓝 (T x y))) →
      ∀ x y, ‖T x y‖ ≤ C*η⁻¹^6*Real.exp (-(γ*(dist x y/η))) := by
  obtain ⟨C,γ,hC,hγ,hDecay⟩ := exists_physicalHeatSmoothedKernel_exponential_decay hm hδ hα
  refine ⟨C,γ,hC,hγ,?_⟩
  intro Ω _ η hη r ρ hr hρ hr₀ hRel U ω hGap z T ht X V hT x y
  have hρ₀ : Tendsto ρ atTop (𝓝 0) := by
    have hh := hr₀.mul hRel
    rw [zero_mul] at hh
    refine hh.congr fun n ↦ ?_
    change r n*(ρ n/r n) = ρ n
    field_simp [(hr n).ne']
  have hTiny : ∀ᶠ n in atTop, r n*dist x y < 1/2 := by
    have h := hr₀.mul_const (dist x y)
    rw [zero_mul] at h
    exact h.eventually (Iio_mem_nhds (by norm_num))
  have hπ := hρ₀.const_mul (2*Real.pi)
  rw [mul_zero] at hπ
  have hTime := ((hρ₀.pow 2).const_mul α).const_mul 4
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hTime
  have hExp := Real.continuous_exp.continuousAt.tendsto.comp
    ((((tendsto_const_nhds (x := dist x y)).div hRel hη.ne').const_mul γ).neg)
  have hR := ((hRel.inv₀ hη.ne').pow 6).const_mul C
  have htLim := hR.mul hExp
  refine le_of_tendsto_of_tendsto (hT x y).norm htLim ?_
  filter_upwards [hGap,hTiny,hρ₀.eventually_le_const zero_lt_one,hπ.eventually_le_const zero_lt_one,
    hTime.eventually_le_const zero_lt_one] with n hG hTiny hr₁ hπ hTime
  have hD : dist (X n x) (X n y) = r n*dist x y :=
    dist_rareRoughCellProjection_eq (hr n).le (z n) x y hTiny
  have hB : ‖physicalHeatSmoothedKernel (ht n) (V n) (X n x,X n y)‖ ≤
      C*(ρ n)⁻¹^6*Real.exp (-(γ*(dist (X n x) (X n y)/ρ n))) := by
    simpa only [V,ht,neg_mul] using hDecay (hρ n) hr₁ hπ hTime (U n) (ω n) hG (X n x) (X n y)
  rw [hD] at hB
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg (hr n).le _)]
  refine (mul_le_mul_of_nonneg_left hB (pow_nonneg (hr n).le _)).trans_eq ?_
  change (r n)^6*(C*(ρ n)⁻¹^6*Real.exp (-(γ*(r n*dist x y/ρ n)))) =
    (C*((ρ n/r n)⁻¹)^6)*Real.exp (-(γ*(dist x y/(ρ n/r n))))
  have hDist : r n*dist x y/ρ n = dist x y/(ρ n/r n) := by field_simp [(hr n).ne',(hρ n).ne']; ring
  rw [hDist,inv_div,div_pow]
  field_simp [(hρ n).ne']
  <;> ring

end FixedMass
