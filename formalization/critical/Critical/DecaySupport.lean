import Critical.MaskPartition
import Critical.MaskKineticForm

/-! Strict locality of the anisotropic differential part. A square
partition separates the two sets. The product rule implies that χu=0
forces χ²∂u=0, without a derivative assumption on the separating function. -/
noncomputable section
namespace Critical.Decay
open FixedMass PAM4D MeasureTheory Modes Shield
open scoped FixedMass ComplexConjugate InnerProductSpace ContDiff ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 600000

variable {q : UnitTorus → ℝ} {a b w : ℝ} {u v : UnitTorusDomain}

structure Separate (q : UnitTorus → ℝ) (w a b : ℝ) (u v : UnitTorusDomain) : Prop where
  positive : 0 < w
  lipschitz : ∀ x y, |q x-q y| ≤ (1/w)*dist x y
  gap : a+1 ≤ b
  left : ∀ᵐ x ∂(volume : Measure UnitTorus), a < q x → (u:UnitTorusL2) x = 0
  right : ∀ᵐ x ∂(volume : Measure UnitTorus), q x < b → (v:UnitTorusL2) x = 0

namespace Separate
variable (h : Separate q w a b u v)

include h in
theorem near {x y : UnitTorus} (hd : dist x y ≤ w/4) : q x ≤ q y + 1/4 := by
  have hw := h.positive
  have he := (le_abs_self _).trans ((h.lipschitz x y).trans
    (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 1/w)))
  rw [show 1/w*(w/4) = 1/4 by field_simp] at he
  linarith only [he]

private theorem vanish (χ : C(UnitTorus,ℂ)) (f : UnitTorusL2)
    (hv : ∀ᵐ x ∂(volume : Measure UnitTorus), χ x ≠ 0 → f x = 0) :
    torusMultiplication χ f = 0 := by
  apply Lp.ext
  filter_upwards [hv,torusMultiplication_coe χ f,Lp.coeFn_zero ℂ 2 (volume : Measure UnitTorus)]
    with x hx hχ hz
  rw [hχ,hz,Pi.zero_apply]
  by_cases he : χ x = 0
  · rw [he,zero_mul]
  · rw [hx he,mul_zero]

include h in
private theorem separate_cutoffs {s C : ℝ} (p : Partition s C) (hs : s ≤ w) (j : Fin p.n) :
    torusMultiplication (p.χ j) (u:UnitTorusL2) = 0 ∨
    torusMultiplication (p.χ j) (v:UnitTorusL2) = 0 := by
  have hd (x) (hx : p.χ j x ≠ 0) : dist x (p.center j) ≤ w/4 :=
    (Metric.mem_closedBall.mp (p.supp j (subset_closure (show x ∈
      Function.support (p.χ j : UnitTorus → ℂ) from hx)))).trans
      (by linarith only [h.positive,hs])
  rcases le_or_gt (q (p.center j)) (a+1/2) with hc|hc
  · right
    refine vanish _ _ ?_
    filter_upwards [h.right] with x hx
    exact fun hh => hx (by linarith only [h.gap,hc,h.near (hd x hh)])
  · left
    refine vanish _ _ ?_
    filter_upwards [h.left] with x hx
    exact fun hh => hx (by linarith only [hc,h.near ((dist_comm _ _).trans_le (hd x hh))])

private theorem derivative_zero (χ : C(UnitTorus,ℂ))
    (hs : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)))
    (f : UnitTorusDomain) (hf : torusMultiplication χ (f:UnitTorusL2) = 0) (i : Fin 4) :
    torusMultiplication χ (torusMultiplication χ (unitDomainDerivative i f)) = 0 := by
  let M := torusMultiplication χ
  let J := unitCutoffJetMultiplier χ hs i 1
  have hc : M (J f) = J (M f) := by
    apply Lp.ext
    filter_upwards [torusMultiplication_coe χ (J f),unitCutoffJetMultiplier_coe χ hs i 1 (M f),
      torusMultiplication_coe χ f,unitCutoffJetMultiplier_coe χ hs i 1 f] with x h₁ h₂ h₃ h₄
    change torusMultiplication χ (J f) x = unitCutoffJetMultiplier χ hs i 1 (M f) x
    rw [h₁,h₂,show M (f:UnitTorusL2) x = _ from h₃,
       show J (f:UnitTorusL2) x = _ from h₄,mul_left_comm]
  have hz : unitDomainCutoff χ hs f = 0 := Subtype.ext hf
  have hh : M (unitDomainDerivative i (unitDomainCutoff χ hs f)) =
      M (M (unitDomainDerivative i f) + J f) :=
    congrArg M (unitDomainDerivative_unitDomainCutoff χ hs i f)
  have h₀ : unitDomainDerivative i 0 = 0 := by rw [unitDomainDerivative,map_zero,map_zero]
  rw [hz,h₀,map_zero,map_add,hc,show M (f:UnitTorusL2) = 0 from hf,map_zero,add_zero] at hh
  exact hh.symm

private theorem restore {s C : ℝ} (p : Partition s C) (f : UnitTorusL2) :
    ∑ j, torusMultiplication (p.χ j) (torusMultiplication (p.χ j) f) = f := by
  have he : ∑ j, p.χ j * p.χ j = (1 : C(UnitTorus, ℂ)) := by
    ext x
    simpa only [ContinuousMap.sum_apply,ContinuousMap.mul_apply,ContinuousMap.one_apply,
      pow_two] using p.part x
  have hh := DFunLike.congr_fun
    (congrArg (torusMultiplicationCLM : C(UnitTorus, ℂ) →L[ℂ] UnitTorusOperator) he) f
  simp only [map_sum,torusMultiplicationCLM_apply,ContinuousLinearMap.sum_apply,
    ← torusMultiplication_mul_eq,ContinuousLinearMap.mul_apply] at hh
  refine hh.trans ?_
  apply Lp.ext
  filter_upwards [torusMultiplication_coe (1 : C(UnitTorus, ℂ)) f] with x hx
  simpa only [ContinuousMap.one_apply,one_mul] using hx

include h in
theorem gradients (i l : Fin 4) :
    ⟪unitDomainDerivative i u,unitDomainDerivative l v⟫_ℂ = 0 := by
  obtain ⟨C,_,hp⟩ := partition
  obtain ⟨p⟩ := hp (lt_min h.positive zero_lt_one) (min_le_right _ _)
  rw [← restore p (unitDomainDerivative l v),inner_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rcases h.separate_cutoffs p (min_le_left _ _) j with hu|hv
  · rw [torusMultiplication_symmetric _ (p.real j),
      torusMultiplication_symmetric _ (p.real j),derivative_zero _ (p.smooth j) u hu,
      inner_zero_left]
  · rw [derivative_zero _ (p.smooth j) v hv,inner_zero_right]

include h in
theorem disjoint : ⟪(u:UnitTorusL2),(v:UnitTorusL2)⟫_ℂ = 0 := by
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [h.left,h.right] with x hx hy
  rw [Pi.zero_apply]
  rcases lt_or_ge a (q x) with he|he
  · rw [hx he,inner_zero_left]
  · rw [hy (by linarith only [he,h.gap]),inner_zero_right]

end Separate

private theorem complex_entry (x y : ℂ) (r s : ℝ) :
    ⟪(Complex.I * (r:ℂ)) * x,(Complex.I * (s:ℂ)) * y⟫_ℂ =
      (r:ℂ)*s*⟪x,y⟫_ℂ := by
  change ⟪(Complex.I * (r:ℂ)) • x,(Complex.I * (s:ℂ)) • y⟫_ℂ = _
  rw [inner_smul_left,inner_smul_right,← mul_assoc,map_mul,Complex.conj_I,
    Complex.conj_ofReal,show -Complex.I*(r:ℂ)*(Complex.I*(s:ℂ)) = (r:ℂ)*(s:ℂ) by
      rw [show -Complex.I*(r:ℂ)*(Complex.I*(s:ℂ)) = -Complex.I^2*(r:ℂ)*(s:ℂ) by ring,
        Complex.I_sq,neg_neg,one_mul]]

private theorem complex_pair (u v : UnitTorusL2) :
    HasSum (fun k : Grid 4 => ⟪(torusOperatorFourierBasis 1).repr u k,
      (torusOperatorFourierBasis 1).repr v k⟫_ℂ) ⟪u,v⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map u v]
  exact lp.hasSum_inner _ _

theorem Separate.kinetic (h : Separate q w a b u v) {G : KineticMatrix}
    (hG : matrixCube G (1/8)) : ⟪(matrixKinetic G hG).D u,(v:UnitTorusL2)⟫_ℂ = 0 := by
  let e := (torusOperatorFourierBasis 1).repr
  have hg : HasSum (fun k : Grid 4 => ∑ i, ∑ j, (G i j:ℂ) *
      ⟪e (unitDomainDerivative i u) k,e (unitDomainDerivative j v) k⟫_ℂ)
      (∑ i, ∑ j, (G i j:ℂ) * ⟪unitDomainDerivative i u,unitDomainDerivative j v⟫_ℂ) :=
    hasSum_sum (fun i _ => hasSum_sum (fun j _ => (complex_pair _ _).mul_left (G i j:ℂ)))
  have ht := (complex_pair u v).add hg
  simp only [h.gradients,h.disjoint,mul_zero,Finset.sum_const_zero,add_zero] at ht
  apply (complex_pair ((matrixKinetic G hG).D u) v).unique
  apply ht.congr_fun
  intro k
  dsimp only [e]
  simp only [matrixKinetic_repr hG,unitDomainDerivative_repr,complex_entry]
  let x := (torusOperatorFourierBasis 1).repr (u:UnitTorusL2) k
  let y := (torusOperatorFourierBasis 1).repr (v:UnitTorusL2) k
  change ⟪(matrixSymbol G k:ℂ) • x,y⟫_ℂ = _
  rw [inner_smul_left,Complex.conj_ofReal,matrixSymbol,matrixForm]
  simp only [Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_one,Complex.ofReal_mul,
    add_mul,one_mul,Finset.sum_mul,mul_assoc]
  rfl

end Critical.Decay

