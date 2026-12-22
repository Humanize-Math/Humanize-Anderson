import Critical.LoopKineticWeight
import Critical.Membership

/-! The infrared mass and the moving heat endpoint give finite costs,
uniform down to arbitrarily small heat times. -/
noncomputable section
namespace Critical.TwoLoop.Return.Kinetic
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology
set_option maxHeartbeats 285000
local notation "I" => Grid 4
variable {a b d R τ η ε L ℓ C : ℝ} {Q G H : KineticMatrix}

local notation "A" => massiveFrequency 1
variable (m : UnitTorusMollifier)

def infrared (k : I) := 4 * (A k)⁻¹^3
def endpoint (τ : ℝ) (k : I) := 8*τ^2*freeHeatSymbol τ (A k)

theorem infrared_nonneg (k : I) : 0 ≤ infrared k := by
  have hh := massiveFrequency_pos zero_lt_one k
  unfold infrared
  positivity

theorem infrared_summable : Summable infrared := by
  refine ((weighted_grid (t := 1) zero_lt_one).mul_left 4).congr fun k => ?_
  have hh : 0 < 1+frequency k := massiveFrequency_pos zero_lt_one k
  rw [show -(1:ℝ)-2 = -(3:ℝ) by norm_num,Real.rpow_neg hh.le]
  norm_num [infrared,← inv_pow]
  rw [inv_pow,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  rfl

theorem infrared_price (ht : 0 < τ) (ε : ℝ) (k : I) :
    radialWeight m ε τ k / A k ≤ infrared k := by
  have ha := massiveFrequency_pos zero_lt_one k
  have hg := cutoffGreenSymbol_pos ht ha
  have hc : covariance m ε k ∈ Icc (0:ℝ) 1 := spectrum_range _ _
  have hx : 2*(covariance m ε k^2 + covariance m ε k) ≤ 4 := by
    nlinarith only [hc.1,hc.2]
  have hi : cutoffGreenSymbol τ (A k) ≤ (A k)⁻¹ :=
    by rw [← one_div,le_div_iff₀ ha];exact green_mass ha _
  rw [div_eq_mul_inv]
  refine (mul_le_mul_of_nonneg_right (radial_major m ε τ k) (inv_nonneg.mpr ha.le)).trans ?_
  simp only [lattice,matrixSymbol_one,infrared]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hx (pow_le_pow_left₀ hg.le hi 2)
    (sq_nonneg _) (by norm_num)) (inv_nonneg.mpr ha.le)).trans_eq (by ring)

theorem endpoint_bound :
    ∃ B ≥ (0:ℝ), ∀ τ : ℝ, 0 < τ → τ ≤ 1 →
      Summable (endpoint τ) ∧ (∑' k, endpoint τ k) ≤ B := by
  obtain ⟨B,hB,h⟩ := trace_bound
  refine ⟨8*B,by positivity,?_⟩
  intro τ ht hu
  have hb (s : Finset I) : ∑ k ∈ s, endpoint τ k ≤ 8*B := by
    unfold endpoint
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (h s τ ht hu) (by positivity : 0 ≤ 8*τ^2)).trans_eq
      (by field_simp;ring)
  have he : Summable (endpoint τ) :=
    summable_of_sum_le (fun _ => mul_nonneg (by positivity) (Real.exp_pos _).le) hb
  exact ⟨he,le_of_tendsto' he.hasSum hb⟩

theorem endpoint_price (ht : 0 < τ) (ε : ℝ) (k : I) :
    let c := covariance m ε k
    4*(c^2+c)*cutoffGreenSymbol τ (A k)*(τ*freeHeatSymbol τ (A k)) ≤ endpoint τ k := by
  have ha := massiveFrequency_pos zero_lt_one k
  have hg := cutoffGreenSymbol_pos ht ha
  have hc : covariance m ε k ∈ Icc (0:ℝ) 1 := spectrum_range _ _
  have hx : 4*(covariance m ε k^2 + covariance m ε k) ≤ 8 := by
    nlinarith only [hc.1,hc.2]
  have hf : 0 < freeHeatSymbol τ (A k) := Real.exp_pos _
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul hx (cutoffGreenSymbol_le_time ha) hg.le (by norm_num))
      (mul_nonneg ht.le hf.le)).trans_eq (by unfold endpoint;ring)

end Critical.TwoLoop.Return.Kinetic
