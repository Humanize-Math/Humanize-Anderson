import Critical.AnnulusFreeGlobal
import Critical.AnnulusFreeDisjoint

/-! Compare local derivatives with the actual physical response one cell
at a time. Full cells reconstruct the zeroth mode exactly. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory PAM4D FixedMass Finset Metric
open scoped ENNReal FixedMass InnerProductSpace
local instance whirlCellsPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 450000
local notation "K" => UnitTorusOperator
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

variable {E Ω : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω}
    {n : ℕ} [NeZero n] {x : UnitTorus} {N θ ε : ℝ} {v : View n N θ}

def View.constantEntry (T : K) := (⟪e₀,T (e₀)⟫_ℂ).re

theorem Rectangle.derivative {b : Response μ n E}
    {D : Ω → E →L[ℝ] K} {U : Ω → E →L[ℝ] ℝ}
    (hu : ∀ z V, U z V = View.constantEntry (D z V))
    {P : Cell n → Ω → E} {Q : Ω → E} (hq : ∀ z, Q z = scale n • ∑ i, P i z)
    (h : Rectangle μ x (fun i j z =>
      b.D j z (P i z) - v.raw x (D z (P i z)) j) ε) :
    |∫ z, (b.derivative z - U z) (Q z) ∂μ| ≤ ε := by
  refine le_trans (le_of_eq ?_) h.total_bound
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  have he (i) : U z (P i z) = scale n * ∑ j, v.raw x (D z (P i z)) j :=
    (hu z _).trans (v.raw_sum x _).symm
  rw [hq,map_smul,map_sum,smul_eq_mul]
  simp only [ContinuousLinearMap.sub_apply,b.derivative_apply,he,sum_sub_distrib,
    ← mul_sum,← mul_sub,sq,mul_assoc]

theorem DisjointPatches.coefficient [IsProbabilityMeasure μ]
    {F G : Ω → K} {Y : Cell n → Ω → ℝ} {X P : Ω → ℝ}
    (hf : ∀ z, X z = View.constantEntry (F z))
    (hg : ∀ z, P z = View.constantEntry (G z))
    (h : DisjointPatches μ x (fun i z => Y i z - v.raw x (F z) i)
      (fun j z => v.raw x (G z) j) ε) :
    |∫ z, (total Y z - X z)*P z ∂μ| ≤ ε := by
  refine le_trans (le_of_eq ?_) h.bound
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [hf,hg]
  simp only [total,sum_sub_distrib,mul_sub,v.raw_sum,View.constantEntry]

end Critical.Tangent.FreeSum
