import PaperAlignment.EarlierFocusedEval

/-! A small comparison radius lies inside the polynomially wider control
ball. The difference there pays the near cost and a separate exponential
price on the intermediate annulus. -/
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body Shot
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance earlierFocusedAnnulusUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1400000

local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator

variable {t r γ δ R C D E L K : ℝ} {a x : UnitTorus} {g g' : UV} {T T' : Op}



variable {S : ℝ}

theorem EarlierOn.focus_twin (h : EarlierOn x R (T'-T) E)
    (h₁ : EarlierOn x S T D) (h₂ : EarlierOn x S T' K)
    (hr : 0 < r) (hR : 0 ≤ R) (hS : R ≤ S)
    (hx : dist x a ≤ R/240) (hδ : 0 ≤ δ) (hD : 0 ≤ D) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hf : CompactInput g a r C δ) :
    ‖(T'-T) g‖ ≤ C*(‖T'-T‖*Real.exp (-(δ*(S/r/10))) +
      2*(D+K)*Real.exp (-(δ*(R/r/10)))+2*E) := by
  have hc := (norm_nonneg _).trans hf.1
  have hS' := hR.trans hS
  have hx' : dist x a ≤ S/240 := by linarith only [hx,hS]
  obtain ⟨u,hu,hu'⟩ := hf.2 (R/r/10) (by positivity)
  obtain ⟨v,hv,hv'⟩ := hf.2 (S/r/10) (by positivity)
  have he := Room.testing_shift hr hR hx hu
  have he' := Room.testing_shift hr hS' hx' hv
  have hdist : Screen.Supported (v-u) (testing (S/5) x) := by
    unfold Screen.Supported
    rw [Submodule.coe_sub]
    filter_upwards [he,he',Lp.coeFn_sub (v:UV) (u:UV)] with y hy hy' hh
    intro hn
    rw [hh,Pi.sub_apply,hy' hn,hy (fun hv => hn
      (Metric.closedBall_subset_closedBall (by linarith only [hS] : R/5 ≤ S/5) hv)),sub_zero]
  have hu₀ : ‖(u:UV)‖ ≤ 2*C := by
    have hu₂ := hu'.trans (mul_le_of_le_one_right hc (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
    have hh := norm_sub_norm_le (u:UV) g
    rw [norm_sub_rev] at hh
    linarith only [hh,hu₂,hf.1]
  have hv₀ := hv'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hS hr.le) (by norm_num)) hδ))) hc)
  have hu₁ : ‖((v-u:UnitTorusDomain):UV)‖ ≤ 2*C*Real.exp (-(δ*(R/r/10))) := by
    rw [Submodule.coe_sub,show (v:UV)-(u:UV) = (g-(u:UV))-(g-(v:UV)) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add hu' hv₀).trans_eq (by ring))
  have hs : ‖(T'-T) ((v-u:UnitTorusDomain):UV)‖ ≤
      (D+K)*(2*C*Real.exp (-(δ*(R/r/10)))) := by
    rw [ContinuousLinearMap.sub_apply,add_comm D K,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add
      ((h₂ _ hdist).trans (mul_le_mul_of_nonneg_left hu₁ hK))
      ((h₁ _ hdist).trans (mul_le_mul_of_nonneg_left hu₁ hD)))
  rw [show (T'-T) g = ((T'-T) (g-(v:UV)) + (T'-T) ((v-u:UnitTorusDomain):UV)) +
    (T'-T) (u:UV) by rw [Submodule.coe_sub,map_sub,map_sub];abel]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add (((T'-T).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hv' (norm_nonneg _))) hs))
    ((h u he).trans (mul_le_mul_of_nonneg_left hu₀ hE))).trans_eq ?_)
  ring

end Critical.Shield.Method.Vary.Gauge.Board