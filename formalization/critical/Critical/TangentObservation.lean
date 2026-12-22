import Critical.TangentVelocity
import Critical.TangentGeometry

/-! Scale loss in the endpoint test. Two inverse factors cost η⁻².
The spatial bound costs r⁻⁶ after the unitary change of volume. -/
noncomputable section
namespace Critical.Tangent

set_option maxHeartbeats 690000

theorem damping {n a b h c η r s : ℝ} (hn : 0 ≤ n)
    (hs : 0 < s) (hs' : s ≤ Real.exp (-a*n)) (hr : Real.exp (-b*n) ≤ r)
    (hη : Real.exp (-h*n) ≤ η) (hc : 2*h + 6*b + c ≤ (a-b)/4) :
    η⁻¹^2 * r⁻¹^6 * (s/r)^(1/4:ℝ) ≤ Real.exp (-c*n) := by
  have hp := (Real.exp_pos _).trans_le hr
  have he := (Real.exp_pos _).trans_le hη
  have hs₁ := pow_le_pow_left₀ (inv_nonneg.mpr he.le) (inv_anti₀ (Real.exp_pos _) hη) 2
  have hs₂ := pow_le_pow_left₀ (inv_nonneg.mpr hp.le) (inv_anti₀ (Real.exp_pos _) hr) 6
  have hs₃ := Real.rpow_le_rpow (div_nonneg hs.le hp.le)
    ((div_le_div_of_nonneg_right hs' hp.le).trans (div_le_div_of_nonneg_left
      (Real.exp_pos _).le (Real.exp_pos _) hr)) (by norm_num : (0:ℝ) ≤ 1/4)
  refine (mul_le_mul (mul_le_mul hs₁ hs₂ (by positivity) (by positivity)) hs₃
    (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_neg,← Real.exp_neg,← Real.exp_nat_mul,← Real.exp_nat_mul,
    ← Real.exp_sub,← Real.exp_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  norm_num
  linarith only [mul_le_mul_of_nonneg_right hc hn]

namespace Geometry

variable {C n B : ℝ} (p : Geometry C n B) (h : Ready C n B)

def size := p.g*n^(-1/50:ℝ)

theorem direction (t : Trial (p.budget h) p.size) {flat d : ℝ}
    (hf : |flat + d*(p.g^2)^2| ≤ C*(p.g^2)^2*n^(-1/50:ℝ))
    {a b k c η : ℝ} (hs : p.s 0 ≤ Real.exp (-a*n)) (hr : Real.exp (-b*n) ≤ p.s p.J)
    (hη : Real.exp (-k*n) ≤ η) (hc : 2*k + 6*b + c ≤ (a-b)/4) :
    ∃ x : Triple, Terminal (p.budget h) (t.series 1 x) ∧
      |flat + p.g*x.2.1 + d*(p.g^2)^2| ≤ cost C*(p.g^2)^2*n^(-1/200:ℝ) ∧
      |x.2.2| ≤ 184*(1+C)*p.g^2*n^(-1/200:ℝ) ∧
      η⁻¹^2 * (p.s p.J)⁻¹^6 * (t.series 1 x).D p.J ≤ 4*(1+C)*Real.exp (-c*n) := by
  obtain ⟨x,hx,ht,hu,hd⟩ := Trial.direction (p := p.budget h) (n := n) t
    h.large p.small hf
  refine ⟨x,hx,ht,hu,?_⟩
  have hn := zero_le_one.trans h.large
  have hh := damping hn (p.radius 0 (Nat.zero_le _)) hs hr hη hc
  have ht' := p.weak.trans (Real.rpow_le_one_of_one_le_of_nonpos h.large (by norm_num))
  have hg := (mul_le_of_le_one_right p.coupling.le
    (Real.rpow_le_one_of_one_le_of_nonpos h.large (by norm_num : (-1/50:ℝ) ≤ 0))).trans ht'
  have hp : 0 ≤ 4*(1+C) := by linarith only [h.constant]
  have hw := (p.positive p.J le_rfl).le
  have he : (t.series 1 x).D p.J ≤ 4*(1+C)*p.W p.J :=
    hd.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hp hg) hw)
  refine (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ η⁻¹^2 * (p.s p.J)⁻¹^6)).trans ?_
  exact le_trans (le_of_eq (by unfold W; ring)) (mul_le_mul_of_nonneg_left hh hp)

end Geometry
end Critical.Tangent
