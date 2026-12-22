import Critical.AnnulusFreeGradientWeight
import Critical.GapTruncation


noncomputable section
namespace Critical.Shield.Spatial.Fourth
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
open Method.Vary.Gauge.Room
local instance annFreeGradAverageFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local notation "V" => UnitTorusL2
local notation "ν" => (volume : Measure UnitTorus)
variable {u v : V} {x y : UnitTorus} {κ r B : ℝ}

set_option maxHeartbeats 560000

private theorem gradient_tangent {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    8*a^7*b ≤ b^8 + 7*a^8 := by
  rw [← sub_nonneg]
  convert mul_nonneg (sq_nonneg (b-a)) (show (0:ℝ) ≤
    b^6 + 2*a*b^5 + 3*a^2*b^4 + 4*a^3*b^3 + 5*a^4*b^2 + 6*a^5*b + 7*a^6 by positivity) using 1
  ring

/-- Jensen on a row of a kernel, allowing the integrand to be dominated
only almost everywhere and to decrease on a discarded part of the row. -/
theorem gradient_average {μ : UnitTorus → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (ht : (∫ x, μ x ∂ν) = 1) {f : UnitTorus → ℂ} {g : UnitTorus → ℝ}
    (hi : Integrable f ν)
    (hg : Integrable (fun x => μ x * g x ^ 8) ν)
    (he : ∀ᵐ x ∂ν, 0 ≤ g x ∧ ‖f x‖ ≤ μ x * g x) :
    ‖∫ x, f x ∂ν‖^8 ≤ ∫ x, μ x * g x ^ 8 ∂ν := by
  let a := ∫ x, ‖f x‖ ∂ν
  have ha : 0 ≤ a := integral_nonneg (fun _ => norm_nonneg _)
  have hc : Integrable μ ν := by
    by_contra hn
    exact zero_ne_one ((integral_undef hn).symm.trans ht)
  have hu : ∀ᵐ x ∂ν, (8*a^7)*‖f x‖ ≤ μ x * g x^8 + (7*a^8)*μ x := by
    filter_upwards [he] with x hx
    refine (mul_le_mul_of_nonneg_left hx.2 (by positivity : 0 ≤ 8*a^7)).trans ?_
    have h := mul_le_mul_of_nonneg_left (gradient_tangent ha hx.1) (hμ x)
    linarith only [h]
  have hb := integral_mono_ae (hi.norm.const_mul (8*a^7)) (hg.add (hc.const_mul (7*a^8))) hu
  simp only [Pi.add_apply] at hb
  rw [integral_const_mul,integral_add hg (hc.const_mul _),integral_const_mul,ht] at hb
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm _) 8).trans ?_
  change a^8 ≤ _
  change 8*a^7*a ≤ _ + 7*a^8*1 at hb
  linarith only [hb]

end Critical.Shield.Spatial.Fourth
