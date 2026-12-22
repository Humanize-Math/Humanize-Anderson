import Critical.AlarmWindowProbe
import FixedMass.RareRayleighMarkedForm

/-! Graph estimates for the finite tests. The free graph norm handles
both the anisotropy error and the loss of the testing heat factor. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

section Fourier
variable {α τ ε : ℝ} {G : KineticMatrix}

private theorem graph_bound {q : UnitTorusDomain} {f : UnitTorusL2}
    (c : Grid 4 → ℝ) (he : 0 ≤ ε)
    (hb : ∀ k, |c k| ≤ ε*frequency k)
    (hf : ∀ k, (torusOperatorFourierBasis 1).repr f k =
      (c k : ℂ) * (torusOperatorFourierBasis 1).repr (q:UnitTorusL2) k) :
    ‖f‖ ≤ ε*‖bareDomainOperator 1 q‖ := by
  let a (k) : ℂ := ↑(c k / massiveFrequency 1 k)
  have ha (k) : ‖a k‖ ≤ ε := by
    have hu := massiveFrequency_pos zero_lt_one k
    unfold a
    rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hu,
      div_le_iff₀ hu]
    refine (hb k).trans (mul_le_mul_of_nonneg_left ?_ he)
    exact le_add_of_nonneg_left zero_le_one
  let T := torusFourierMultiplier (L := 1) a he ha
  have hh : f = T (bareDomainOperator 1 q) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    unfold T
    rw [hf,torusFourierMultiplier_repr,bareDomainOperator_repr,← mul_assoc]
    simp only [a,← Complex.ofReal_mul,div_mul_cancel₀ _ (massiveFrequency_pos zero_lt_one k).ne']
  rw [hh]
  exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (torusFourierMultiplier_norm_le _ _ _) (norm_nonneg _))

theorem anisotropy (hG : matrixCube G (1/8)) (hc : matrixCube G ε) (he : 0 ≤ ε)
    (q : UnitTorusDomain) :
    ‖(matrixHeat G hG).D q - bareDomainOperator 1 q‖ ≤ 4*ε*‖bareDomainOperator 1 q‖ := by
  apply graph_bound (fun k => matrixSymbol G k - massiveFrequency 1 k)
    (by positivity) (hc.bound he)
  intro k
  rw [map_sub,lp.coeFn_sub,Pi.sub_apply,RealAxis.HeatSymbol.D_repr,bareDomainOperator_repr,
    Complex.ofReal_sub,sub_mul]
  rfl

theorem smooth_loss (ha : 0 ≤ α) (ht : 0 < τ) (q : UnitTorusDomain) :
    ‖terminalSmoothing α τ ha ht q - (q:UnitTorusL2)‖ ≤ α*τ*‖bareDomainOperator 1 q‖ := by
  apply graph_bound (fun k => Real.exp (-(α*τ*frequency k))-1) (by positivity)
  · intro k
    have h : 0 ≤ α*τ*frequency k := mul_nonneg (mul_nonneg ha ht.le)
      (squareSum_nonneg _)
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h)))]
    linarith only [Real.add_one_le_exp (-(α*τ*frequency k))]
  · intro k
    rw [map_sub,lp.coeFn_sub,Pi.sub_apply,terminalSmoothing_repr,Complex.ofReal_sub,
      Complex.ofReal_one,sub_mul,one_mul]
    rfl

theorem smooth_move (ha : 0 ≤ α) (ht : 0 < τ) (a : RealAxis.HeatSymbol)
    (q u : UnitTorusDomain) :
    ⟪terminalSmoothing α τ ha ht q,a.D u⟫_ℂ =
      ⟪terminalSmoothing α τ ha ht (a.D q),(u:UnitTorusL2)⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map _ (a.D u),← e.inner_map_map _ (u:UnitTorusL2),
    lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e (terminalSmoothing α τ ha ht q) k,e (a.D u) k⟫_ℂ =
    ⟪e (terminalSmoothing α τ ha ht (a.D q)) k,e (u:UnitTorusL2) k⟫_ℂ
  unfold e
  rw [terminalSmoothing_repr,terminalSmoothing_repr,a.D_repr,a.D_repr,
    mul_left_comm _ (a.ω k : ℂ),← smul_eq_mul (a.ω k : ℂ),inner_smul_right]
  symm
  rw [← smul_eq_mul (a.ω k : ℂ),inner_smul_left,Complex.conj_ofReal]

end Fourier

end Critical.Shield.Alarm

