import PaperAlignment.OperatorDamping

noncomputable section
namespace Critical.LocalAverage
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1400000

variable {Ω : Type*} [MeasurableSpace Ω] (b : Sample Ω) (ω : Ω)
  (P : UnitTorusOperator) (x : ℝ) {a σ τ : ℝ} {W : UnitTorusOperator}

private theorem first (ha : 0 < a) (hs : 0 < σ) (hW : Dissipative W σ)
    (f : UnitTorusL2) :
    let u := general b ω P a W x (P.adjoint f)
    σ * ‖u‖^2 ≤ ‖f‖ * ‖P u‖ := by
  let R := general b ω P a W x
  have hi := (general_spec b ω P x ha hs hW).1
  let u := R (P.adjoint f)
  have he := damped_im b ω P (a:=a) x hW ⟨u,hi.inDomain _⟩
  rw [hi.apply_inverse,ContinuousLinearMap.adjoint_inner_left] at he
  exact he.trans ((le_abs_self _).trans ((Complex.abs_im_le_norm _).trans (norm_inner_le_norm _ _)))

private theorem second (ha : 0 < a) (ht : 0 < τ) (y : UnitTorusL2) :
    let S := inverse b ω P a τ x
    τ * ‖S.adjoint (P.adjoint y)‖^2 ≤ ‖Q b ω P a τ x‖ * ‖y‖^2 := by
  let S := inverse b ω P a τ x
  let v := S.adjoint (P.adjoint y)
  have hi := Collar.mirror b ω P x ha ht
  have he := pencil_form b ω P a (-τ) x ⟨v,hi.inDomain _⟩
  rw [hi.apply_inverse,Complex.ofReal_im,zero_mul,zero_mul,add_zero] at he
  have id : ⟪P.adjoint y,v⟫_ℂ = ⟪Q b ω P a τ x y,y⟫_ℂ := by
    change ⟪P.adjoint y,S.adjoint (P.adjoint y)⟫_ℂ =
      ⟪P (S (P.adjoint y)),y⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.adjoint_inner_right]
  change τ * ‖v‖^2 ≤ _
  change (⟪P.adjoint y,v⟫_ℂ).im = -τ * ‖v‖^2 at he
  rw [id,neg_mul] at he
  calc
    _ = |(⟪Q b ω P a τ x y,y⟫_ℂ).im| := by rw [he,abs_neg,abs_of_nonneg (by positivity)]
    _ ≤ _ := (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_right ((Q b ω P a τ x).le_opNorm _) (norm_nonneg _)).trans_eq
        (by ring)))

private theorem pair_bound (ha : 0 < a) (hs : 0 < σ) (hW : Dissipative W σ)
    (ht : 0 < τ) (hw : ‖W‖ ≤ τ) (f : UnitTorusL2) :
    let S := inverse b ω P a τ x
    let u := general b ω P a W x (P.adjoint f)
    let y := P u
    ‖y‖^2 ≤ ‖y‖ * (‖Q b ω P a τ x‖ * ‖f‖) + 2*τ*‖u‖*‖S.adjoint (P.adjoint y)‖ := by
  let S := inverse b ω P a τ x
  let u := general b ω P a W x (P.adjoint f)
  let y := P u
  let v := S.adjoint (P.adjoint y)
  have hi := (general_spec b ω P x ha hs hW).1
  have hj := (spec b ω P ha ht (Complex.ofReal_im x).ge).1
  let z : UnitTorusDomain := ⟨u,hi.inDomain _⟩
  have e : u = S (P.adjoint f) - S (change W τ u) := by
    change (z : UnitTorusL2) = S (P.adjoint f) - S (change W τ z)
    rw [← map_sub,show P.adjoint f - change W τ z = pencil b ω P a τ x z by
      rw [← eq_sub_iff_add_eq.mpr ((damped_eq b ω P a W x τ z).symm.trans (hi.apply_inverse _))]]
    exact (hj.inverse_apply z).symm
  have h : ⟪y,y⟫_ℂ = ⟪y,Q b ω P a τ x f⟫_ℂ - ⟪v,change W τ u⟫_ℂ := by
    calc
      _ = ⟪y,P (S (P.adjoint f) - S (change W τ u))⟫_ℂ := congrArg (fun z => ⟪y,P z⟫_ℂ) e
      _ = _ := by
        rw [map_sub,inner_sub_right]
        unfold v
        rw [ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left]
        rfl
  change ‖y‖^2 ≤ ‖y‖ * (‖Q b ω P a τ x‖ * ‖f‖) + 2*τ*‖u‖*‖v‖
  calc
    _ = ‖⟪y,y⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
    _ ≤ _ := by
      rw [h]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          ((Q b ω P a τ x).le_opNorm f) (norm_nonneg _))
      · rw [mul_comm _ ‖v‖]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (((change W τ).le_opNorm u).trans (mul_le_mul_of_nonneg_right
            (change_bound W hw) (norm_nonneg _))) (norm_nonneg _))

theorem compressed_comparison (ha : 0 < a) (hs : 0 < σ) (hW : Dissipative W σ)
    (hst : σ ≤ τ) (hw : ‖W‖ ≤ τ) :
    ‖P * general b ω P a W x * P.adjoint‖ ≤ 16*(τ/σ)*‖Q b ω P a τ x‖ := by
  have ht := hs.trans_le hst
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  exact two_energy_bounds (norm_nonneg f) (norm_nonneg _) (norm_nonneg _) hs hst
    (first b ω P x ha hs hW f) (second b ω P x ha ht _) (pair_bound b ω P x ha hs hW ht hw f)

end Critical.LocalAverage
