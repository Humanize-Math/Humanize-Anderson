import Critical.ContactCrudeProduct
import Critical.ContactCrudeScale

/-! A scale-free cluster estimate and a bound on a one-slot moment
suffice for the fourth cumulant in the first-contact test. -/
noncomputable section
namespace Critical.Stay.Source.EndpointKernel
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 370000
set_option maxRecDepth 2200

variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {F : Ω → Edge → ℂ} {g w b B : ℝ}

def Clusters (Q : ProbabilityMeasure Ω) (F : Ω → Edge → ℂ) (w b B : ℝ) : Prop :=
  ∀ x p r, w^16 * ‖truncated Q F (((0,x),p),r)‖ ≤
    B * weight7 (radialProfile b w) x p r ^ 254

theorem connected_small (hb : 0 < b) (hB : 0 ≤ B) :
    ∀ᶠ g : ℝ in 𝓝[>] 0, ∀ {w : ℝ}, 0 < w → ∀ {F : Ω → Edge → ℂ},
      FourthAt Q F (factor g*g/w^4) → Clusters Q F w b B →
      connectedPrice Q F ≤ g^(63/16:ℝ)*(w^2)^6 := by
  obtain ⟨C,hC,hc⟩ := exists_integral_unitTorus_radial_exp_le hb
  filter_upwards [paid_four 4 B C,self_mem_nhdsWithin] with g he hg
  change 0 < g at hg
  intro w hw F hi ho
  have ha (x p r) : w^16 * ‖truncated Q F (((0,x),p),r)‖ ≤ 4*(factor g*g)^4 := by
    refine (mul_le_mul_of_nonneg_left (hi.truncated_bound _) (pow_nonneg hw.le 16)).trans_eq ?_
    field_simp
    ring
  have hl (x p r) := interpolate_four hg (radial_nonneg b w x p r) (by norm_num)
    hB (ha x p r) (ho x p r)
  refine (radial_cost (b := b) hw (by positivity) (hc hw) hl).trans ?_
  rw [mul_right_comm _ (g^(63/16:ℝ)) (C^7)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) he) (by positivity)

end Critical.Stay.Source.EndpointKernel
