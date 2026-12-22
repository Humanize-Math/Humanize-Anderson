import Critical.CollarPositive
import Critical.AverageReference

/-! The form used on the transition is the full unshifted
Hamiltonian with a uniform lower bound, including all smaller layers. -/
noncomputable section
namespace Critical.Collar
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {A B : Readout.Hamiltonian} {P R S : UnitTorusOperator}
  {t C L : ℝ} {f k : UnitTorusL2}
open LocalAverage

def boost (A : Readout.Hamiltonian) (t : ℝ) :=
  (t:ℂ) • A + (3:ℂ) • UnitTorusDomain.subtype

theorem boost_diag (A : Readout.Hamiltonian) (t : ℝ) (u : UnitTorusDomain) :
    diag (boost A t) u = energy A t u := by
  rw [diag,boost,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    Submodule.subtype_apply,inner_add_left,inner_smul_left,inner_smul_left,Complex.add_re,
    Complex.conj_ofReal,Complex.re_ofReal_mul,inner_self_eq_norm_sq_to_K]
  simp [energy,← Complex.ofReal_pow]

theorem boost_pos {Ω : Type*} [MeasurableSpace Ω] (b : Sample Ω) (ω : Ω)
    (a : RealAxis.HeatSymbol) (ht : 0 < t) (hd : 0 ≤ C)
    (hg : Screen.Lower a (Screen.form (b.A ω)) t C) :
    Positive (boost (b.A ω) t) := by
  constructor
  · intro u v
    simp only [boost,LinearMap.add_apply,LinearMap.smul_apply,Submodule.subtype_apply,
      inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,map_ofNat,b.symmetric ω]
  · intro u
    have hh (s : ℝ) : ‖a.L s‖ ≤ (RealAxis.HeatSymbol.time s)⁻¹ := by
      unfold RealAxis.HeatSymbol.L
      exact torusFourierMultiplier_norm_le _ _ _
    have hb : ‖Screen.corr a t‖ ≤ t⁻¹ := by
      simpa only [Screen.corr,RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (Real.sqrt_pos.mpr ht),
        Real.sq_sqrt ht.le] using hh (-Real.log (Real.sqrt t))
    have hc : (⟪Screen.corr a t u,(u:UnitTorusL2)⟫_ℂ).re ≤ t⁻¹*‖(u:UnitTorusL2)‖^2 :=
      (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_of_opNorm_le _ hb _)
          (norm_nonneg _)).trans_eq (by ring)))
    have he := (show 0 ≤ C/t*‖(u:UnitTorusL2)‖^2 by positivity).trans (hg u)
    change 0 ≤ (⟪b.A ω u,(u:UnitTorusL2)⟫_ℂ).re + (⟪Screen.corr a t u,(u:UnitTorusL2)⟫_ℂ).re at he
    rw [boost_diag,energy]
    have hi := mul_le_mul_of_nonneg_left hc ht.le
    rw [mul_inv_cancel_left₀ ht.ne'] at hi
    linarith only [mul_nonneg ht.le he,hi,sq_nonneg ‖(u:UnitTorusL2)‖]

end Critical.Collar
