import Critical.AlarmFluxShift
import FixedMass.PhysicalTerminalMeanFourier

/-! Quadratic translation loss for domain tests.  The real part of
the Fourier correlation only sees the cosine, giving a second moment
bound even for a complex domain vector. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400

open scoped ComplexConjugate
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

local notation "ν" => (volume : Measure UnitTorus)
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))

theorem phase_sq (k : Grid 4) :
    (torusOperatorModeLipschitzConstant k : ℝ)^2 ≤ 4 * massiveFrequency 1 k := by
  let a := fun i => |periodicFrequency 1 k i|
  have ha (i : Fin 4) : a i = 2*Real.pi*|(k i:ℝ)| := by
    simp [a,periodicFrequency,gridPoint,abs_mul,Real.pi_pos.le]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin 4 => (1:ℝ)) a
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,mul_one] at hc
  change (∑ i : Fin 4, 2*Real.pi*|(k i:ℝ)|)^2 ≤ 4*(1+frequency k)
  simp_rw [← ha]
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  simp only [a,sq_abs]
  exact le_add_of_nonneg_left zero_le_one

theorem correlation_bound (f : UnitTorusDomain) (x : UnitTorus) :
    |(⟪torusTranslationIsometry x f,(f:UnitTorusL2)⟫_ℂ).re - ‖(f:UnitTorusL2)‖^2| ≤
      2 * ‖x‖^2 * (‖(f:UnitTorusL2)‖*‖bareDomainOperator 1 f‖) := by
  let T := torusTranslationIsometry x
  let u := (f:UnitTorusL2)
  let E := torusOperatorFourierBasis 1
  let a (k : Grid 4) := ‖E.repr u k‖^2
  have hn : HasSum a (‖u‖^2) := by
    have hh := Complex.reCLM.hasSum (E.hasSum_inner_mul_inner u u)
    rw [Complex.reCLM_apply,inner_self_eq_norm_sq_to_K] at hh
    change HasSum _ (((‖u‖:ℝ):ℂ)^2).re at hh
    rw [← Complex.ofReal_pow,Complex.ofReal_re] at hh
    refine hh.congr_fun fun k => ?_
    change a k = (⟪u,E k⟫_ℂ * ⟪E k,u⟫_ℂ).re
    unfold a
    rw [HilbertBasis.repr_apply_apply,← inner_conj_symm u,mul_comm,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  have he : HasSum (fun k => massiveFrequency 1 k * a k)
      (⟪u,bareDomainOperator 1 f⟫_ℂ).re := by
    refine (Complex.reCLM.hasSum (E.hasSum_inner_mul_inner u (bareDomainOperator 1 f))).congr_fun
      fun k => ?_
    change _ = (⟪u,E k⟫_ℂ * ⟪E k,bareDomainOperator 1 f⟫_ℂ).re
    rw [← inner_conj_symm u,← E.repr_apply_apply,← E.repr_apply_apply]
    have hb : E.repr (bareDomainOperator 1 f) k =
        (massiveFrequency 1 k:ℂ) * E.repr u k := bareDomainOperator_repr _ _ _
    rw [hb,mul_comm _ (E.repr u k),← mul_assoc,mul_comm _ (E.repr u k),
      Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul,Complex.ofReal_re,mul_comm]
  have ht : HasSum (fun k => (torusOperatorModeFn 1 k x).re * a k)
      (⟪T u,u⟫_ℂ).re := by
    refine (Complex.reCLM.hasSum (E.hasSum_inner_mul_inner (T u) u)).congr_fun fun k => ?_
    change _ = (⟪T u,E k⟫_ℂ * ⟪E k,u⟫_ℂ).re
    rw [← inner_conj_symm (T u),← E.repr_apply_apply,← E.repr_apply_apply]
    have hb : E.repr (T u) k = E.repr u k * conj (torusOperatorModeFn 1 k x) :=
      Stay.repr_shift _ _ _
    rw [hb,map_mul,starRingEnd_self_apply,mul_comm _ (E.repr u k),← mul_assoc,
      Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.re_ofReal_mul,mul_comm]
  have hp := (ht.sub hn).summable.norm
  change |(⟪T u,u⟫_ℂ).re - ‖u‖^2| ≤ _
  rw [← Real.norm_eq_abs,← (ht.sub hn).tsum_eq]
  refine (norm_tsum_le_tsum_norm hp).trans ((hp.tsum_le_tsum
    (g := fun k => 2 * ‖x‖^2 * (massiveFrequency 1 k * a k)) ?_
      (he.mul_left (2 * ‖x‖^2)).summable).trans ?_)
  · intro k
    simp only [Pi.sub_apply,Real.norm_eq_abs,← sub_one_mul,abs_mul,
      abs_of_nonneg (show 0 ≤ a k from sq_nonneg _)]
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((abs_torusOperatorModeFn_re_sub_one_le_sq k x).trans ?_)
      (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_right (phase_sq k) (sq_nonneg ‖x‖)]
  · rw [(he.mul_left (2 * ‖x‖^2)).tsum_eq]
    exact mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
      (by positivity)

end Critical.Shield.Alarm.OffBall.Source.Mark
