import Critical.ContactSlice

/-! Pair the literal heat-smoothed field with the positive exterior
Fourier weights. All four entries will use this same field. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Filter
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)

open Stay.Source.EndpointKernel

private theorem eig {T : Op} {a : Grid 4 → ℝ}
    (ht : ∀ u k, (torusOperatorFourierBasis 1).repr (T u) k =
      (a k : ℂ) * (torusOperatorFourierBasis 1).repr u k)
    (k : Grid 4) :
    T (torusOperatorMode 1 k) = (a k : ℂ) • torusOperatorMode 1 k := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext l
  rw [ht,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hl : l = k
  · rw [hl]
  · rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
      (torusOperatorMode_orthonormal 1).inner_eq_zero hl,mul_zero,mul_zero]


private theorem pairing {T : Op} {a : Grid 4 → ℝ}
    (ht : ∀ u k, (torusOperatorFourierBasis 1).repr (T u) k =
      (a k : ℂ) * (torusOperatorFourierBasis 1).repr u k)
    (A : UnitTorusOperator) (p q : Grid 4) :
    torusOperatorKernelCoeff (T*A*T) p q =
      (a p : ℂ) * ((a q:ℂ) * torusOperatorKernelCoeff A p q) := by
  have he (f : UnitTorusL2) :
      ⟪torusOperatorMode 1 p,T f⟫_ℂ = (a p:ℂ) * ⟪torusOperatorMode 1 p,f⟫_ℂ := by
    simpa only [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply] using ht f p
  change ⟪torusOperatorMode 1 p,T (A (T (torusOperatorMode 1 q)))⟫_ℂ = _
  rw [he,eig ht,map_smul,inner_smul_right]
  rfl

variable {c : ℝ} (hc : c ≤ 1/4) (ha : y.a = matrixHeat b.G b.cube)

abbrev endpointVolume : Measure Edge := (volume : Measure UnitTorus).prod volume

include ha in
theorem coefficient (p q : Grid 4) (ω : Ω) :
    b.coeff p q ω =
      ∫ z, Stay.Source.EndpointKernel.leg b c p q z * y.density Q b hc ω z ∂endpointVolume := by
  let A := (y.rawSource Q b).W ω
  let w := pairWeight c y.S b.G
  have hw (k : Grid 4) :
      (w k:ℂ) * torusHeatSymbol 1 y.strip k * (y.remainder c k : ℂ) =
        (y.a.bridge y.s k:ℂ) := by
    have hu : w k = Real.exp (-c*y.S*y.a.ω k) := by rw [ha]; rfl
    rw [hu,y.symbol_split]
  have h₁ := pairing (T := y.a.F y.s) (a := y.a.bridge y.s)
    (by intros; rw [F,torusFourierMultiplier_repr]) A p q
  have h₂ := pairing (T := y.reserved hc) (a := y.remainder c)
    (by intros; rw [reserved,torusFourierMultiplier_repr]) A p q
  change torusOperatorKernelCoeff (b.W ω) p q =
    ∫ z, (((w p*w q:ℝ):ℂ) * (conj (torusOperatorModeFn 1 p z.1) *
      torusOperatorModeFn 1 q z.2)) * physicalHeatSmoothedKernel y.strip_pos
        (y.reserved hc * A * y.reserved hc) z ∂endpointVolume
  simp only [mul_assoc ((↑(w p*w q)):ℂ),endpointVolume,integral_const_mul,
    integral_physicalHeatSmoothedKernel_modePairing]
  rw [y.fluctuation_factor Q b,h₁,h₂,← hw,← hw,Complex.ofReal_mul,
    y.strip_symbol,Complex.conj_ofReal]
  ring

end Critical.Trajectory.FirstContact.Contact
