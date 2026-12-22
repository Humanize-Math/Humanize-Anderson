import Critical.TransitArcGreenLayout
import Critical.CollarAnnulus

noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcGreenSmallCoverFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000


namespace Profile
variable {A b r T u : ℝ}


theorem scale_cover (hA : 16 ≤ A) (hb : 0 < b) (ht : 0 < T) (ht' : b^2 ≤ 2*T)
    (hr : r ≤ b/A^12) :
    r < b/A^10 ∧
    (∀ v : ℝ, v ≤ Real.sqrt T → r + A^2/2*v ≤ A^2*Real.sqrt T) ∧
    ∀ v : ℝ, v ≤ b/A^12 → r + A^2/2*v + v/10 ≤ b/A^10 := by
  have ha : 1 ≤ A := by linarith only [hA]
  have hp := zero_lt_one.trans_le ha
  have hx : 16 ≤ A^2 := hA.trans (le_self_pow₀ ha (by decide))
  have he : b ≤ 2*Real.sqrt T := by
    nlinarith only [ht',ht,Real.sq_sqrt ht.le,hb,Real.sqrt_nonneg T]
  have hy : A^2*(b/A^12) = b/A^10 := by
    rw [show A^12 = A^10*A^2 by ring]
    field_simp; ring
  have hz : 0 < b/A^12 := by positivity
  have h₁ := mul_le_mul_of_nonneg_right hx hz.le
  refine ⟨by linarith only [h₁,hz,hy,hr],?_,?_⟩
  · intro v hv
    have hu := hr.trans (div_le_self hb.le (one_le_pow₀ ha))
    linarith only [hu,he,mul_le_mul_of_nonneg_left hv (sq_nonneg A),
      mul_le_mul_of_nonneg_right hx (Real.sqrt_nonneg T),Real.sqrt_nonneg T]
  · intro v hv
    linarith only [h₁,hz,hy,hr,hv,mul_le_mul_of_nonneg_left hv (sq_nonneg A)]

end Profile
end Critical.Collar
