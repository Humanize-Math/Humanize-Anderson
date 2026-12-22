import Critical.RadialCompareFixed

/-! Factor the reference perturbation through identical heat filters,
with the constant Fourier mode omitted. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {δ ε t x u g L : ℝ} {G₀ : KineticMatrix}
  (y : Contact Ω δ)


def filterSymbol (k : Grid 4) :=
  if k = 0 then (0 : ℝ) else Real.exp (-(5/16)*y.S*y.a.ω k)

theorem filter_bound (k : Grid 4) : ‖(y.filterSymbol k : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,filterSymbol]
  split
  · simp
  rw [abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
  have ht := y.positive
  have ha := y.a.pos k
  rw [neg_mul,neg_mul]
  exact neg_nonpos.mpr (by positivity)

def filterOp : UnitTorusOperator :=
  torusFourierMultiplier _ zero_le_one y.filter_bound

theorem filter_norm : ‖y.filterOp‖ ≤ 1 :=
  torusFourierMultiplier_norm_le _ zero_le_one y.filter_bound

theorem filter_symmetric (u v : UnitTorusL2) :
    ⟪y.filterOp u,v⟫_ℂ = ⟪u,y.filterOp v⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map (y.filterOp u) v,← e.inner_map_map u (y.filterOp v),
    lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e (y.filterOp u) k,e v k⟫_ℂ = ⟪e u k,e (y.filterOp v) k⟫_ℂ
  simp only [e,filterOp,torusFourierMultiplier_repr,← smul_eq_mul,inner_smul_right,
    inner_smul_left,Complex.conj_ofReal]

theorem filter_zero : y.filterOp (torusOperatorMode 1 0) = 0 := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [filterOp,torusFourierMultiplier_repr,map_zero,lp.coeFn_zero,Pi.zero_apply]
  by_cases hk : k = 0
  · simp [hk,filterSymbol]
  rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
    (torusOperatorMode_orthonormal 1).inner_eq_zero hk,mul_zero]

theorem filter_short (u : UnitTorusL2) :
    y.filterOp (y.a.shortGreen y.s u) = y.a.shortGreen y.s (y.filterOp u) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  simp only [filterOp,shortGreen,torusFourierMultiplier_repr,mul_left_comm]

def filterProbe (z : Ω) :=
  (y.S:ℂ) • y.filterOp (y.field z (torusOperatorMode 1 0))

theorem filter_measurable : Measurable y.filterProbe :=
  measurable_const.smul (y.filterOp.measurable.comp (y.field_meas _))

variable {hG : matrixCube G₀ (1/8)} (ha : y.a = matrixHeat G₀ hG)

include ha in
theorem zero_frequency : y.a.ω 0 = 1 := by
  rw [ha]
  change matrixSymbol G₀ 0 = 1
  simp [matrixSymbol,matrixForm,periodicFrequency,gridPoint]

def difference (k : Grid 4) :=
  correctionSymbol y.S (massiveFrequency 1 k) - correctionSymbol y.S (y.a.ω k)

include ha in
theorem split_bound (he : 0 ≤ ε) (hu : ε ≤ 1/32) (h : matrixCube G₀ ε)
    (k : Grid 4) :
    ‖((y.difference k / y.filterSymbol k^2 : ℝ):ℂ)‖ ≤ 512*ε/y.S := by
  have ht := y.positive
  by_cases hk : k = 0
  · simpa [filterSymbol,hk] using (show 0 ≤ 512*ε/y.S by positivity)
  have heq : y.filterSymbol k^2 = Real.exp (-(5/8)*y.S*matrixSymbol G₀ k) := by
    rw [filterSymbol,if_neg hk,ha,sq,← Real.exp_add]
    change Real.exp (_ * matrixSymbol G₀ k + _ * matrixSymbol G₀ k) = _
    congr 1
    ring
  rw [Complex.norm_real,Real.norm_eq_abs,heq,abs_div,abs_of_pos (Real.exp_pos _),
    div_le_iff₀ (Real.exp_pos _),difference,ha]
  exact correction_abs ht he hu h k

include ha in
theorem split_operator (he : 0 ≤ ε) (hu : ε ≤ 1/32) (h : matrixCube G₀ ε) :
    ∃ B : UnitTorusOperator, ‖B‖ ≤ 512*ε/y.S ∧
      Screen.iso.L y.s - y.a.L y.s = y.filterOp * B * y.filterOp := by
  have ht := y.positive
  have hb : 0 ≤ 512*ε/y.S := by positivity
  refine ⟨torusFourierMultiplier _ hb (y.split_bound ha he hu h),
    torusFourierMultiplier_norm_le _ hb (y.split_bound ha he hu h),?_⟩
  ext u : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  have hs : y.difference k = y.filterSymbol k *
      (y.difference k / y.filterSymbol k^2) * y.filterSymbol k := by
    by_cases hk : k = 0
    · have h₀ : massiveFrequency 1 0 = 1 := by simp [massiveFrequency,frequency,squareSum,periodicFrequency,gridPoint]
      simp only [hk,difference,y.zero_frequency ha,h₀,sub_self,zero_div,mul_zero,zero_mul]
    have hn : y.filterSymbol k ≠ 0 := by rw [filterSymbol,if_neg hk]; exact (Real.exp_pos _).ne'
    field_simp
    ring
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,map_sub,lp.coeFn_sub,
    Pi.sub_apply,filterOp,HeatSymbol.L,torusFourierMultiplier_repr]
  rw [← sub_mul,← Complex.ofReal_sub]
  change (y.difference k:ℂ) * _ = _
  conv_lhs => rw [hs,Complex.ofReal_mul,Complex.ofReal_mul]
  simp only [mul_assoc]


end Critical.Trajectory.FirstContact.Contact
