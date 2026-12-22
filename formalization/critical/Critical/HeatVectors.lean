import Critical.HeatProbe
import Critical.Effective

/-!
# The free equation of the local expansion in Section 13

The unitary change of length is included in the multipliers. Thus the
free generator is w²D and the short Green operator is divided by w².
The vector ψ is obtained from the full free inverse, which also supplies
membership in the common Fourier domain.
-/
noncomputable section
namespace Critical.ShortTest.HeatVectors
open PAM4D FixedMass Modes RealAxis RealAxis.HeatSymbol
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

def a (z : Record.Box) := matrixHeat z.matrix z.cube

def K (w : ℝ) (z : Record.Box) : UnitTorusOperator :=
  (((w^2)⁻¹:ℝ):ℂ) • (a z).shortGreen (-Real.log w)

def P (w : ℝ) (z : Record.Box) : UnitTorusOperator :=
  (a z).halfHeat (-Real.log w) ^ 2

private theorem adjoint_of_real {T : UnitTorusOperator} (b : Grid 4 → ℝ)
    (h : ∀ u k, (torusOperatorFourierBasis 1).repr (T u) k =
      (b k : ℂ) * (torusOperatorFourierBasis 1).repr u k) : T.adjoint = T := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℂ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left]
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map u,← e.inner_map_map (T u),lp.inner_eq_tsum,lp.inner_eq_tsum]
  refine tsum_congr fun k => ?_
  change ⟪e u k,e (T v) k⟫_ℂ = ⟪e (T u) k,e v k⟫_ℂ
  simp only [e,h,← smul_eq_mul,inner_smul_right,inner_smul_left,Complex.conj_ofReal]

private theorem K_mul (w : ℝ) (z : Record.Box) (u : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (K w z u) k =
      (((w^2)⁻¹ * cutoffGreenSymbol (time (-Real.log w)) ((a z).ω k) : ℝ):ℂ) *
        (torusOperatorFourierBasis 1).repr u k := by
  rw [K,ContinuousLinearMap.smul_apply,map_smul,lp.coeFn_smul,Pi.smul_apply,
    smul_eq_mul,shortGreen,torusFourierMultiplier_repr,Complex.ofReal_mul,mul_assoc]

private theorem P_mul (w : ℝ) (z : Record.Box) (u : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (P w z u) k =
      (freeHeatSymbol (time (-Real.log w)) ((a z).ω k) : ℂ) *
        (torusOperatorFourierBasis 1).repr u k := by
  rw [P,sq,ContinuousLinearMap.mul_apply,halfHeat,torusFourierMultiplier_repr,
    torusFourierMultiplier_repr,← mul_assoc,← Complex.ofReal_mul]
  unfold freeHeatSymbol
  rw [← Real.exp_add]
  congr 3
  ring

theorem K_adjoint (w : ℝ) (z : Record.Box) : (K w z).adjoint = K w z :=
  adjoint_of_real (fun k => (w^2)⁻¹ * cutoffGreenSymbol (time (-Real.log w)) ((a z).ω k))
    (K_mul w z)

theorem P_adjoint (w : ℝ) (z : Record.Box) : (P w z).adjoint = P w z :=
  adjoint_of_real (fun k => freeHeatSymbol (time (-Real.log w)) ((a z).ω k)) (P_mul w z)

variable {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

include hw in
theorem time_eq : time (-Real.log w) = w^2 := by rw [time,neg_neg,Real.exp_log hw]

include hw in
theorem K_repr (u : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (K w z u) k =
      (((w^2)⁻¹ * cutoffGreenSymbol (w^2) (matrixSymbol z.matrix k) : ℝ):ℂ) *
        (torusOperatorFourierBasis 1).repr u k := by
  rw [K_mul,time_eq hw]
  rfl

include hw in
theorem P_repr (u : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (P w z u) k =
      (freeHeatSymbol (w^2) (matrixSymbol z.matrix k) : ℂ) *
        (torusOperatorFourierBasis 1).repr u k := by
  rw [P_mul,time_eq hw]
  rfl

def ψ : UnitTorusL2 :=
  (matrixKinetic z.matrix z.cube).G ((((w^2)⁻¹:ℝ):ℂ) • heatVector hw h₁ z)

theorem ψ_domain : ψ hw h₁ z ∈ UnitTorusDomain :=
  (matrixKinetic z.matrix z.cube).inv.inDomain _

theorem Dψ :
    (a z).D ⟨ψ hw h₁ z,ψ_domain hw h₁ z⟩ = (((w^2)⁻¹:ℝ):ℂ) • heatVector hw h₁ z := by
  rw [a,← matrixKinetic_eq_heat]
  exact (matrixKinetic z.matrix z.cube).inv.apply_inverse _

theorem ψ_solve :
    ((w^2:ℝ):ℂ) • (a z).D ⟨ψ hw h₁ z,ψ_domain hw h₁ z⟩ = heatVector hw h₁ z := by
  rw [Dψ,smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ (sq_pos_of_pos hw).ne',
    Complex.ofReal_one,one_smul]

theorem ψ_repr (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (ψ hw h₁ z) k =
      ((w^2 * Real.exp (-(w^2*(matrixSymbol z.matrix k-1))) : ℝ):ℂ) := by
  have hp : matrixSymbol z.matrix k ≠ 0 := ((a z).pos k).ne'
  rw [ψ,matrixKinetic,symbolGreen_repr,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,
    heatVector_repr,heatProbe,← Complex.ofReal_inv,← Complex.ofReal_mul,← Complex.ofReal_mul]
  congr 1
  field_simp
  ring

/-- The unit-time free heat identity required by the local expansion. -/
theorem K_heatVector :
    K w z (heatVector hw h₁ z) = ψ hw h₁ z - P w z (ψ hw h₁ z) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  have he : (torusOperatorFourierBasis 1).repr (heatVector hw h₁ z) k =
      ((w^2 * matrixSymbol z.matrix k : ℝ) : ℂ) *
        (torusOperatorFourierBasis 1).repr (ψ hw h₁ z) k := by
    rw [← ψ_solve hw h₁ z,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,D_repr,
      Complex.ofReal_mul,mul_assoc]
    rfl
  have hp : 0 < matrixSymbol z.matrix k := (a z).pos k
  rw [K_repr hw,he,map_sub,lp.coeFn_sub,Pi.sub_apply,P_repr hw,← mul_assoc,
    ← Complex.ofReal_mul,mul_mul_mul_comm,inv_mul_cancel₀ (sq_pos_of_pos hw).ne']
  rw [one_mul,cutoffGreenSymbol_mul_mass hp,Complex.ofReal_sub,Complex.ofReal_one,
    sub_mul,one_mul]

theorem L_green (s : ℝ) (u : UnitTorusL2) :
    (a z).L s ((a z).shortGreen s u) = ((a z).halfHeat s ^ 2) u := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [sq,ContinuousLinearMap.mul_apply,L,shortGreen,halfHeat,
    torusFourierMultiplier_repr,torusFourierMultiplier_repr,
    torusFourierMultiplier_repr,torusFourierMultiplier_repr,
    ← mul_assoc,← mul_assoc,← Complex.ofReal_mul,← Complex.ofReal_mul,
    mul_comm (correctionSymbol _ _),cutoffGreenSymbol_mul_correctionSymbol (time_pos _) ((a z).pos _)]
  unfold freeHeatSymbol
  rw [← Real.exp_add]
  congr 3
  ring

theorem K_green (s : ℝ) (v : UnitTorusL2) (hv : v ∈ UnitTorusDomain) :
    (a z).shortGreen s ((a z).screened s (a z).D ⟨v,hv⟩) = v := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [shortGreen,torusFourierMultiplier_repr,regularized_repr,← mul_assoc,
    ← Complex.ofReal_mul,cutoffGreenSymbol_mul_regularized (time_pos s) ((a z).pos k),
    Complex.ofReal_one,one_mul]

/-- The high-frequency part of the free inverse belongs to the domain
because it is the full inverse applied to u minus its heat evolution. -/
theorem green_domain (s : ℝ) (u : UnitTorusL2) :
    (a z).shortGreen s u ∈ UnitTorusDomain := by
  let e := (a z).L s ((a z).shortGreen s u)
  let v := (matrixKinetic z.matrix z.cube).G (u - e)
  have hv : v ∈ UnitTorusDomain := (matrixKinetic z.matrix z.cube).inv.inDomain _
  have hd : (a z).D ⟨v,hv⟩ = u - e := by
    rw [a,← matrixKinetic_eq_heat]
    exact (matrixKinetic z.matrix z.cube).inv.apply_inverse _
  suffices (a z).shortGreen s u = v from this.symm ▸ hv
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  have he := D_repr (a z) ⟨v,hv⟩ k
  rw [hd,map_sub,lp.coeFn_sub,Pi.sub_apply] at he
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr ((a z).pos k).ne')
  refine Eq.trans ?_ he
  unfold e
  rw [L,torusFourierMultiplier_repr,eq_sub_iff_add_eq,← add_mul,
    shortGreen,torusFourierMultiplier_repr,← mul_assoc,← Complex.ofReal_add,
    ← Complex.ofReal_mul,mul_comm _ (cutoffGreenSymbol _ _),
    cutoffGreenSymbol_mul_regularized (time_pos s) ((a z).pos k),Complex.ofReal_one,one_mul]

theorem green_inverse (s : ℝ) :
    IsDomainInverse ((a z).screened s (a z).D) ((a z).shortGreen s) := by
  refine ⟨green_domain z s,?_,fun u => K_green z s u u.property⟩
  intro u
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [regularized_repr]
  change _ * (torusOperatorFourierBasis 1).repr ((a z).shortGreen s u) k = _
  rw [shortGreen,torusFourierMultiplier_repr,← mul_assoc,← Complex.ofReal_mul,
    mul_comm _ (cutoffGreenSymbol _ _),cutoffGreenSymbol_mul_regularized (time_pos s) ((a z).pos k),
    Complex.ofReal_one,one_mul]

end Critical.ShortTest.HeatVectors
