import FixedMass.ScreeningCorrectionWeighted
import FixedMass.PhysicalInverseLocalReference
import FixedMass.PhysicalInverseLocalPartition
import FixedMass.MarkedKernelForm
import FixedMass.ScreeningPhysicalScaleGap

/-! Resolvent comparison with a cutoff on the region of potential agreement. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ComplexConjugate ContDiff ContinuousMap ENNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 850000

theorem ScreeningPotentialSection.operator_commutes_cutoff {Ω : Type*} [MeasurableSpace Ω]
    (U : ScreeningPotentialSection Ω) (sample : Ω) (χ : C(UnitTorus, ℂ)) (f : UnitTorusL2) :
    U.operator sample (torusMultiplication χ f) = torusMultiplication χ (U.operator sample f) := by
  apply Lp.ext
  filter_upwards [U.operator_coe sample (torusMultiplication χ f), U.operator_coe sample f,
    torusMultiplication_coe χ f, torusMultiplication_coe χ (U.operator sample f)] with x h₁ h₂ h₃ h₄
  rw [h₁,h₄,h₂,h₃]
  ring

theorem torusMultiplication_eq_self_of_support (χ : C(UnitTorus, ℂ)) (f : UnitTorusL2)
    (hf : ∀ᵐ x ∂(volume : Measure UnitTorus), χ x ≠ 1 → f x = 0) :
    torusMultiplication χ f = f := by
  apply Lp.ext
  filter_upwards [torusMultiplication_coe χ f,hf] with x hx h'
  rw [hx]
  by_cases h : χ x = 1
  · rw [h,one_mul]
  · rw [h' h,mul_zero]

theorem screening_inner_difference_eq_cutoff_commutators
    {Ω : Type*} [MeasurableSpace Ω] {m r δ : ℝ} (hm : 0 < m) (hr : 0 < r) (hδ : 0 < δ)
    (U V : ScreeningPotentialSection Ω) (sample sample' : Ω)
    (hU : physicalScreeningGapAt m hm hr δ (U.operator sample))
    (hV : physicalScreeningGapAt m hm hr δ (V.operator sample'))
    (χ : C(UnitTorus, ℂ)) (hχ : ContDiff ℝ ∞ (fun x => χ (torusProjection4 1 x)))
    (hReal : ∀ x, conj (χ x) = χ x)
    (hAgree : ∀ f, V.operator sample' (torusMultiplication χ f) = U.operator sample (torusMultiplication χ f))
    (f g : UnitTorusL2) (hf : torusMultiplication χ f = f) (hg : torusMultiplication χ g = g) :
    let L := freeCorrection m (r ^ 2) hm (pow_pos hr 2)
    let S := torusMultiplication χ
    let R := screenedInverse m (r ^ 2) hm (pow_pos hr 2) (U.operator sample)
    let T := screenedInverse m (r ^ 2) hm (pow_pos hr 2) (V.operator sample')
    ∃ u v : UnitTorusDomain, (u : UnitTorusL2) = R f ∧ (v : UnitTorusL2) = T g ∧
      screenedOperator m (r ^ 2) hm (pow_pos hr 2) (U.operator sample) u = f ∧
      screenedOperator m (r ^ 2) hm (pow_pos hr 2) (V.operator sample') v = g ∧
      ⟪g,R f - T f⟫_ℂ = ⟪(v : UnitTorusL2),cutoffCommutator m χ hχ u⟫_ℂ +
        ⟪(v : UnitTorusL2),L (S (u : UnitTorusL2)) - S (L (u : UnitTorusL2))⟫_ℂ := by
  intro L S R T
  let A := screenedOperator m (r ^ 2) hm (pow_pos hr 2) (U.operator sample)
  let B := screenedOperator m (r ^ 2) hm (pow_pos hr 2) (V.operator sample')
  let c := δ / r ^ 2
  have hc : 0 < c := div_pos hδ (sq_pos_of_pos hr)
  have hR : IsDomainInverse A R := (screenedInverse_of_positive_gap hm (pow_pos hr 2) hc
    (U.operator sample) (U.operator_inner_symmetric sample) hU).1
  have hT : IsDomainInverse B T := (screenedInverse_of_positive_gap hm (pow_pos hr 2) hc
    (V.operator sample') (V.operator_inner_symmetric sample') hV).1
  let u := (⟨R f,hR.inDomain f⟩ : UnitTorusDomain)
  let v := (⟨T g,hT.inDomain g⟩ : UnitTorusDomain)
  let e := unitDomainCutoff χ hχ
  have he (w : UnitTorusDomain) : (e w : UnitTorusL2) = S (w : UnitTorusL2) := unitDomainCutoff_coe χ hχ w
  have hA (w : UnitTorusDomain) : A w = bareDomainOperator m w + L (w : UnitTorusL2) - U.operator sample (w : UnitTorusL2) := rfl
  have hB (w : UnitTorusDomain) : B w = bareDomainOperator m w + L (w : UnitTorusL2) - V.operator sample' (w : UnitTorusL2) := rfl
  have hEq : B (e u) - S (A u) =
      cutoffCommutator m χ hχ u + (L (S (u : UnitTorusL2)) - S (L (u : UnitTorusL2))) := by
    simp only [hA,hB,he,e,S,hAgree,map_sub,map_add,U.operator_commutes_cutoff,cutoffCommutator]
    abel
  have hSym : ∀ a b : UnitTorusDomain, ⟪B a,(b : UnitTorusL2)⟫_ℂ = ⟪(a : UnitTorusL2),B b⟫_ℂ :=
    screenedOperator_inner_symmetric hm (pow_pos hr 2) (V.operator sample') (V.operator_inner_symmetric sample')
  have hSolveA : A u = f := hR.apply_inverse f
  have hSolveB : B v = g := hT.apply_inverse g
  have hIdentity : ⟪g,R f - T f⟫_ℂ = ⟪(v : UnitTorusL2),B (e u) - S (A u)⟫_ℂ := by
    rw [inner_sub_right,inner_sub_right, ← hSym, hSolveA, hSolveB, he,
      torusMultiplication_symmetric χ hReal, hg, hf]
    rw [domainInverse_inner_symmetric hT hSym g f]
  refine ⟨u,v,rfl,rfl,hSolveA,hSolveB,?_⟩
  rw [hIdentity,hEq,inner_add_right]

end FixedMass
