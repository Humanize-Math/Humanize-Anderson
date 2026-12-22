import Critical.AnnulusFreeProfile

/-! Quadrature with an arbitrary common offset.  In four dimensions
the squared counting norm has density n^4, exactly cancelled by the
square of the cell area factor. -/
noncomputable section
namespace Critical.Tangent.FreeSum.Weight
open PAM4D FixedMass MeasureTheory
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance annularMeshReadingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 480000

variable {n : ℕ} [NeZero n] {r : ℝ}

def sampler (hr : 0 < r) (y : UnitTorus) :=
  physicalHeatVector (show 0 < r^2/128 by positivity) y

def row (hr : 0 < r) (x : UnitTorus) (u : UnitTorusL2) (i : Cell n) :=
  ⟪sampler hr (tile x i),u⟫_ℂ

theorem gram_sum : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r), r ≤ 1 → 1/(n:ℝ) ≤ r →
      ∀ x y : UnitTorus, (∑ i : Cell n, ‖⟪sampler hr y,sampler hr (tile x i)⟫_ℂ‖)
        ≤ K * (n:ℝ)^4 := by
  obtain ⟨C,hC,hc⟩ := gram_kernel
  obtain ⟨B,hB,hb⟩ := exists_integral_coarsePolynomialWeight_unit_le
  refine ⟨C*3^6*B,by positivity,?_⟩
  intro n _ r hr ht hn x y
  haveI : Fact (0 < (1:ℝ)/r) := ⟨by positivity⟩
  have pn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have he := (grid_weight hr hn (y-x)).trans
    (mul_le_mul_of_nonneg_left (hb hr) (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < (1/(n:ℝ))^4 by positivity)
  have ha (i : Cell n) :
      ‖⟪sampler hr y,sampler hr (tile x i)⟫_ℂ‖ ≤
        C/r^4 * coarsePolynomialWeight r (y-x-unitScreeningGridCentre n i) := by
    rw [sub_sub,← show tile x i = x+unitScreeningGridCentre n i from rfl]
    exact hc hr ht y _
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ha i)
    (by positivity)).trans ?_
  rw [← Finset.mul_sum,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by field_simp; ring)

theorem sample_bound : ∃ K : ℝ, 0 ≤ K ∧
    ∀ {n : ℕ} [NeZero n] {r : ℝ} (hr : 0 < r), r ≤ 1 → 1/(n:ℝ) ≤ r →
      ∀ (x : UnitTorus) (u : UnitTorusL2) {D : ℝ}, 0 ≤ D → ‖u‖ ≤ D*r^2 →
        Data ((1/(n:ℝ))^2/r^2) (row (n:=n) hr x u) (K*D) := by
  obtain ⟨B,hB,hb⟩ := gram_sum
  obtain ⟨C,hC,hc⟩ := exists_physicalHeatVector_norm_le_inverse
  let K := max (128*C) (Real.sqrt B)
  have hk : 0 ≤ K := le_trans (Real.sqrt_nonneg _) (le_max_right _ _)
  have hs : B ≤ K^2 := by rw [← Real.sqrt_le_left hk]; exact le_max_right _ _
  refine ⟨K,hk,?_⟩
  intro n _ r hr ht hn x u D hd hu
  have pn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  constructor
  · intro i
    refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
    have ht' : 0 < r^2/128 := by positivity
    refine (mul_le_mul (hc ht' (by nlinarith) (tile x i)) hu (norm_nonneg _)
      (by positivity)).trans ?_
    exact le_trans (le_of_eq (show C*(r^2/128)⁻¹*(D*r^2) = 128*C*D by field_simp; ring))
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)
  · have hh := analysis (fun i : Cell n => sampler hr (tile x i))
      (fun i => hb hr ht hn x (tile x i)) (by positivity) u
    have hg := mul_le_mul (mul_le_mul_of_nonneg_right hs (show 0 ≤ (n:ℝ)^4 by positivity))
      (pow_le_pow_left₀ (norm_nonneg _) hu 2) (sq_nonneg _) (by positivity)
    simp only [row,mul_pow,← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hh.trans hg) (sq_nonneg _)).trans_eq
      (by field_simp; ring)

end Critical.Tangent.FreeSum.Weight
