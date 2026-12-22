import PaperAlignment.VaryEndpointLimit
import Critical.SpectralBands

/-! The free factor of a general elliptic inverse need not be scalar.
The adjoint of the reference comparison furnishes the right free factor,
allowing the usual weighted lattice sum at every positive order. -/
noncomputable section
namespace Critical.VaryEndpoint
open PAM4D FixedMass Readout MeasureTheory Filter Topology Modes Bands
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {u t m : ℝ} {ν : Law} {x : ℕ → Frame} {c : ℕ → ℝ}
local instance varyLayerKernelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

private theorem right_factor (a : Modes.Kinetic) :
    ∃ B : Operator, ∀ f, a.G f = B (bareGreen 1 zero_lt_one f) := by
  let L : UnitTorusL2 →ₗ[ℂ] UnitTorusDomain :=
    a.G.toLinearMap.codRestrict UnitTorusDomain a.inv.inDomain
  let J := (bareDomainOperator 1).comp L
  have ha (u : UnitTorusL2) : a.D (L u) = u := a.inv.apply_inverse u
  have hb (u : UnitTorusL2) : ‖J u‖ ≤ 2*‖u‖ := by
    have hh := a.near (L u)
    have he := norm_sub_norm_le (torusFreeGenerator 1 (L u)) (a.D (L u))
    rw [norm_sub_rev,ha] at he
    rw [ha] at hh
    have hf : bareDomainOperator 1 = torusFreeGenerator 1 := by simp [bareDomainOperator]
    rw [show J u = bareDomainOperator 1 (L u) from rfl,hf]
    linarith only [hh,he]
  let B := J.mkContinuous 2 hb
  have he (f) : bareGreen 1 zero_lt_one (B f) = a.G f :=
    (bareGreen_isDomainInverse 1 zero_lt_one).inverse_apply (L f)
  have hI : matrixCube 1 (1/8) := by intro i j; rw [sub_self,abs_zero]; norm_num
  have hId : (matrixKinetic 1 hI).D = bareDomainOperator 1 := by
    ext u : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [matrixKinetic_repr,bareDomainOperator_repr,matrixSymbol_one]
  have hs := (matrixKinetic 1 hI).symm
  rw [hId] at hs
  refine ⟨B.adjoint,fun f => ?_⟩
  apply ext_inner_right ℂ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_left, domainInverse_inner_symmetric a.inv a.symm,
    domainInverse_inner_symmetric (bareGreen_isDomainInverse 1 zero_lt_one) hs, he]

theorem point_factor {N L : ℝ} (p : Record.Point N L) {f : FieldSample}
    {R : Operator} (hR : IsDomainInverse (p.operator f) R) :
    ∃ B : Operator, ∀ u, R u = B (bareGreen 1 zero_lt_one u) := by
  obtain ⟨B,hB⟩ := right_factor p.kinetic
  let V := fixedMassPerturbation p.i.strength p.i.ε (p.c-1) f
  refine ⟨((1:Operator) - R.comp V).comp B,fun u => ?_⟩
  let v : UnitTorusDomain := ⟨p.kinetic.G u,p.kinetic.inv.inDomain u⟩
  have he : p.operator f v = u + V (p.kinetic.G u) := by
    change p.kinetic.D v + V (p.kinetic.G u) = _
    rw [show p.kinetic.D v = u from p.kinetic.inv.apply_inverse u]
  have hh := hR.inverse_apply v
  rw [he,map_add] at hh
  rw [ContinuousLinearMap.comp_apply,← hB]
  exact eq_sub_of_add_eq hh

theorem Frame.has_order (p : Frame) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (c : ℝ) (ht : 0 < t) :
    ∀ᵐ y ∂(p.law φ W c : Measure Fourier), HasOrder t y := by
  rw [Frame.law,← (p.point c).original_law φ W]
  apply (ae_map_iff ((p.point c).original_measurable φ W).aemeasurable (measurable_order t)).mpr
  filter_upwards [p.inverse_valid φ W c] with ω hω
  obtain ⟨B,hB⟩ := point_factor (p.point c) hω
  have hr (k : Mode) : raw (kernel16 (p.value φ W c ω)) k =
      torusOperatorKernelCoeff (p.value φ W c ω) k.1 k.2 := by
    rw [raw,kernel16_apply,mul_div_cancel_left₀ _
      (Complex.ofReal_ne_zero.mpr (factor_pos _ _).ne')]
  change HasOrder t (kernel16 (p.value φ W c ω))
  unfold HasOrder
  simp_rw [hr]
  exact weighted_kernel_summable ht hB

end Critical.VaryEndpoint
