import PaperAlignment.CommonPhiBoxes
import Critical.DecayKernel

noncomputable section
namespace Critical.Shield.Prescribed.Phi
open PAM4D FixedMass MeasureTheory Modes Seed Filter Set Topology
open ProbabilityTheory
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate
local instance commonPhiConePairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

local notation "X" => Coordinates 4
variable {G : KineticMatrix} {σ t n : ℝ}

open private reflected from Critical.MaskHeatMoment
private abbrev μ : Measure UnitTorus := volume

variable {ψ : C(UnitTorus,ℝ)} {k w : ℝ}

theorem cone_pair (hs : Decay.Gauge ψ k) (hw : 4*k*w ≤ 1) (hG : matrixCube G (1/8)) (hσ : 0 < σ)
    {K J : UnitTorus × UnitTorus → ℂ} (hk : Measurable K) (hj : Measurable J)
    {B : ℝ} (hb : 0 ≤ B) (hK : ∀ z, ‖K z‖ ≤ B) (hJ : ∀ z, ‖J z‖ ≤ B)
    (hu : ∀ z, ‖K z‖ ≤ profile G σ (z.1-z.2))
    (hv : ∀ z, ‖J z‖ ≤ profile G σ (z.2-z.1))
    (su : ∀ z, w/2 ≤ dist z.1 z.2 → K z = 0)
    (sv : ∀ z, w/2 ≤ dist z.1 z.2 → J z = 0) :
    Decay.Cost (boundedIntegralKernelOperator hk hb hK *
      boundedIntegralKernelOperator hj hb hJ) ψ (8*k^2*(Real.exp 1*(64*σ))) := by
  let p : C(UnitTorus × UnitTorus, ℝ) :=
    ⟨fun z => pair G σ z.1 z.2,pair_continuous hG hσ⟩
  have hc := profile_continuous hG hσ
  have he (z : UnitTorus × UnitTorus) :
      ‖boundedKernelCompose μ K J z‖ ≤ pair G σ z.1 z.2 := by
    have hh : Continuous (fun x : UnitTorus => profile G σ (z.1-x) * profile G σ (z.2-x)) :=
      (hc.comp (continuous_const.sub continuous_id)).mul
        (hc.comp (continuous_const.sub continuous_id))
    have hi := hh.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (.of_forall fun x => norm_nonneg _) hi (.of_forall fun x => ?_))
    change ‖K (z.1,x) * J (x,z.2)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hu _) (hv _) (norm_nonneg _) (norm_nonneg _)
  have hh (z) : ‖boundedKernelCompose μ K J z‖ ≤ ‖p‖ :=
    (he z).trans ((le_abs_self (p z)).trans (p.norm_coe_le_norm z))
  rw [boundedIntegralKernelOperator_mul hk hj hb hb (norm_nonneg p) hK hJ hh]
  let P (z : UnitTorus × UnitTorus) := Real.exp 1 * (p z * dist z.1 z.2 ^ 2)
  have hc' : Continuous P :=
    continuous_const.mul (p.continuous.mul ((continuous_fst.dist continuous_snd).pow 2))
  refine Decay.kernel hs _ _ _ P hc' ?_ ?_ ?_
  · intro x y
    have hex : ‖boundedKernelCompose μ K J (x,y)‖ * Real.exp (4*k*dist x y) ≤
        p (x,y) * Real.exp 1 := by
      by_cases hl : dist x y ≤ w
      · exact mul_le_mul (he (x,y)) (Real.exp_le_exp.mpr
          ((mul_le_mul_of_nonneg_left hl (mul_nonneg (by norm_num) hs.nonneg)).trans hw))
          (Real.exp_pos _).le ((norm_nonneg _).trans (he (x,y)))
      have hz : boundedKernelCompose μ K J (x,y) = 0 := by
        unfold boundedKernelCompose
        refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
        change K (x,z)*J (z,y) = 0
        rcases le_or_gt (w/2) (dist x z) with hh|hh
        · rw [su (x,z) hh,zero_mul]
        have hv : w/2 ≤ dist z y := by linarith only [hh,hl,dist_triangle x z y]
        rw [sv (z,y) hv,mul_zero]
      rw [hz,norm_zero,zero_mul]
      exact mul_nonneg ((norm_nonneg _).trans (he (x,y))) (Real.exp_pos _).le
    unfold P
    rw [mul_right_comm,mul_comm (Real.exp 1),mul_right_comm (p _) _ (Real.exp 1)]
    exact mul_le_mul_of_nonneg_right hex (sq_nonneg _)
  · intro x
    unfold P
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (pair_moment hG hσ x) (Real.exp_pos _).le
  · intro y
    change (∫ x, Real.exp 1 * (pair G σ x y * dist x y ^ 2) ∂μ) ≤ _
    simp_rw [pair_swap y _,dist_comm _ y]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (pair_moment hG hσ y) (Real.exp_pos _).le

end Critical.Shield.Prescribed.Phi
