import PaperAlignment.VaryPositiveForm

/-! Elliptic references require only a fixed factorization through the free
Green operator. The ratio bounds can depend on the matrix. -/
noncomputable section
namespace Critical.VaryPositive
open PAM4D FixedMass Readout Modes
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance positiveSymbolFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

structure Principal where
  D : Hamiltonian
  G : Operator
  inv : IsDomainInverse D G
  compact : IsCompactOperator G
  lower : ∀ u : UnitTorusDomain, ‖(u:UnitTorusL2)‖^2 ≤
    2*(⟪D u,(u:UnitTorusL2)⟫_ℂ).re
  factor : ∃ B : Operator, G = bareGreen 1 zero_lt_one * B
  symm : ∀ x y : UnitTorusDomain, ⟪D x,(y:UnitTorusL2)⟫_ℂ = ⟪(x:UnitTorusL2),D y⟫_ℂ

variable (ω : Grid 4 → ℝ) (h : Bounds ω)
namespace Symbol

include h in
theorem ratio_pos (k : Grid 4) : 0 < ω k / massiveFrequency 1 k :=
  h.ha.trans_le (h.ratio k).1

include h in
private theorem ratio_bound (k : Grid 4) :
    ‖((ω k / massiveFrequency 1 k:ℝ):ℂ)‖ ≤ h.b := by
  rw [Complex.norm_real,Real.norm_of_nonneg (ratio_pos ω h k).le]
  exact (h.ratio k).2

include h in
private theorem inverse_bound (k : Grid 4) :
    ‖((ω k / massiveFrequency 1 k:ℝ):ℂ)⁻¹‖ ≤ h.a⁻¹ := by
  rw [norm_inv,Complex.norm_real,Real.norm_of_nonneg (ratio_pos ω h k).le]
  exact inv_anti₀ h.ha (h.ratio k).1

private def ratio : Operator :=
  torusFourierMultiplier _ (zero_le_one.trans h.hb) (ratio_bound ω h)

private def reciprocal : Operator :=
  torusFourierMultiplier _ (inv_nonneg.mpr h.ha.le) (inverse_bound ω h)

private theorem ratio_repr (u : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (ratio ω h u) k =
      ((ω k / massiveFrequency 1 k:ℝ):ℂ) * (torusOperatorFourierBasis 1).repr u k := by
  rw [ratio,torusFourierMultiplier_repr]

private theorem right (u : UnitTorusL2) : ratio ω h (reciprocal ω h u) = u := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [ratio_repr,reciprocal,torusFourierMultiplier_repr,
    mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (ratio_pos ω h k).ne')]

private theorem left (u : UnitTorusL2) : reciprocal ω h (ratio ω h u) = u := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [reciprocal,torusFourierMultiplier_repr,ratio_repr,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (ratio_pos ω h k).ne')]

def D : Hamiltonian := (ratio ω h).toLinearMap.comp (bareDomainOperator 1)
def G : Operator := bareGreen 1 zero_lt_one * reciprocal ω h

theorem inverse : IsDomainInverse (D ω h) (G ω h) := by
  have hg := bareGreen_isDomainInverse 1 zero_lt_one
  refine ⟨fun u => hg.inDomain (reciprocal ω h u),?_,?_⟩
  · intro u
    exact (congrArg (ratio ω h) (hg.apply_inverse (reciprocal ω h u))).trans (right ω h u)
  · intro u
    exact (congrArg (bareGreen 1 zero_lt_one) (left ω h (bareDomainOperator 1 u))).trans
      (hg.inverse_apply u)

theorem compact : IsCompactOperator (G ω h) :=
  (isCompactOperator_bareGreen 1 zero_lt_one).comp_clm (reciprocal ω h)

theorem repr (u : UnitTorusDomain) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (D ω h u) k =
      (ω k:ℂ) * (torusOperatorFourierBasis 1).repr (u : UnitTorusL2) k := by
  rw [D,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,ratio_repr,bareDomainOperator_repr,
    ← mul_assoc,← Complex.ofReal_mul,div_mul_cancel₀ _ (massiveFrequency_pos zero_lt_one k).ne']

theorem symm (u v : UnitTorusDomain) :
    ⟪D ω h u,(v : UnitTorusL2)⟫_ℂ = ⟪(u : UnitTorusL2),D ω h v⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map (D ω h u),← e.inner_map_map (u : UnitTorusL2),
    lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e (D ω h u) k,e (v : UnitTorusL2) k⟫_ℂ =
    ⟪e (u : UnitTorusL2) k,e (D ω h v) k⟫_ℂ
  simp only [e,repr,← smul_eq_mul,inner_smul_right,inner_smul_left,Complex.conj_ofReal]

theorem coercive (u : UnitTorusDomain) :
    ‖(u : UnitTorusL2)‖^2 ≤ 2*(⟪D ω h u,(u : UnitTorusL2)⟫_ℂ).re := by
  let e := (torusOperatorFourierBasis 1).repr
  let x := e (u : UnitTorusL2)
  let y := e (D ω h u)
  have he : ‖(u : UnitTorusL2)‖^2 = (⟪x,x⟫_ℂ).re :=
    (congrArg (fun r : ℝ => r^2) (e.norm_map (u : UnitTorusL2)).symm).trans
      (norm_sq_eq_re_inner (𝕜 := ℂ) x)
  rw [he,← e.inner_map_map (D ω h u)]
  have hs : HasSum (fun k : Grid 4 => ⟪x k,x k⟫_ℂ) ⟪x,x⟫_ℂ := lp.hasSum_inner _ _
  have ht : HasSum (fun k : Grid 4 => ⟪y k,x k⟫_ℂ) ⟪y,x⟫_ℂ := lp.hasSum_inner _ _
  refine hasSum_le (fun k => ?_) (hs.mapL Complex.reCLM) ((ht.mapL Complex.reCLM).mul_left 2)
  change (⟪x k,x k⟫_ℂ).re ≤ 2*(⟪y k,x k⟫_ℂ).re
  rw [show y k = (ω k:ℂ) • x k from repr ω h u k,inner_smul_left,
    Complex.conj_ofReal,Complex.re_ofReal_mul,← mul_assoc]
  rw [show (⟪x k,x k⟫_ℂ).re = ‖x k‖^2 from
    (norm_sq_eq_re_inner (𝕜 := ℂ) (x k)).symm]
  exact le_mul_of_one_le_left (sq_nonneg _) (by linarith only [h.low k])

end Symbol

def principal : Principal where
  D := Symbol.D ω h
  G := Symbol.G ω h
  inv := Symbol.inverse ω h
  compact := Symbol.compact ω h
  lower := Symbol.coercive ω h
  factor := ⟨Symbol.reciprocal ω h,rfl⟩
  symm := Symbol.symm ω h

def elliptic (G : KineticMatrix) (hG : Positive G) :=
  principal (matrixSymbol G) (symbol_bounds hG).some

theorem elliptic_repr {G : KineticMatrix} (hG : Positive G)
    (u : UnitTorusDomain) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr ((elliptic G hG).D u) k =
      (matrixSymbol G k:ℂ) * (torusOperatorFourierBasis 1).repr (u : UnitTorusL2) k :=
  Symbol.repr _ _ u k

end Critical.VaryPositive
