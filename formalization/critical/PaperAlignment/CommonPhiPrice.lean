import PaperAlignment.CommonPhiLoss
import Critical.SeedMesh

/-! The numerical condition for the anisotropic mesh is automatic
for all sufficiently large n, uniformly in the matrix and the layer. -/
noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {hG : matrixCube G (1/8)} {σ t n : ℝ}

variable {β : ℝ}

def Price (s : Setup β) (n : ℝ) := 16*(1/n^2+loss n)^2 ≤ 10*s.δ

theorem sufficient (s : Setup β) : ∀ᶠ n in atTop, Price s n := by
  have hh : Tendsto (fun n : ℝ => n^2) atTop atTop := tendsto_pow_atTop (by decide)
  have he : Tendsto (fun n : ℝ => -(n^2)/12800) atTop atBot := by
    simp_rw [neg_div]
    exact tendsto_neg_atTop_atBot.comp (hh.atTop_div_const (by norm_num : (0:ℝ) < 12800))
  have hl : Tendsto loss atTop (𝓝 0) := by
    simpa only [mul_zero] using (Real.tendsto_exp_atBot.comp he).const_mul 8
  have hr : Tendsto (fun n : ℝ => 1/n^2) atTop (𝓝 0) := by
    simpa only [one_div] using hh.inv_tendsto_atTop
  have h := ((hr.add hl).pow 2).const_mul 16
  filter_upwards [h.eventually (gt_mem_nhds
    (show (16:ℝ)*(0+0)^2 < 10*s.δ by linarith only [s.pos]))] with n hn
  exact le_of_lt hn

#print axioms sufficient
end Critical.Shield.Prescribed.Phi
