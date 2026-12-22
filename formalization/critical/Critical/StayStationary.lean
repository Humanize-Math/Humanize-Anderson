import Critical.StayPhysical
import Critical.StayPrefix
import Critical.TranslateFrame

/-! At the stopping radius the averaged potential is diagonal. We work
on a coupling for each translation and integrate only vector actions.
No norm measurability of an operator-valued mean is needed. -/
noncomputable section
namespace Critical.Stay
open PAM4D FixedMass MeasureTheory Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {Q : ProbabilityMeasure Ω}
  {d : Modes.Sample Ω} {S : ℝ}

def Covariant (Q : ProbabilityMeasure Ω) (d : Modes.Sample Ω) : Prop :=
  ∀ z : UnitTorus, ∃ π : Measure (Ω × Ω),
    π.map Prod.fst = (Q : Measure Ω) ∧ π.map Prod.snd = (Q : Measure Ω) ∧
    ∀ᵐ x ∂π, ∀ u, d.V x.2 (torusTranslationIsometry z u) =
      torusTranslationIsometry z (d.V x.1 u)

theorem repr_shift (z : UnitTorus) (f : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (torusTranslationIsometry z f) k =
      (torusOperatorFourierBasis 1).repr f k * conj (torusOperatorModeFn 1 k z) := by
  rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
    ← inner_conj_symm,ShortTest.translate_mode,map_mul,starRingEnd_self_apply]

theorem Source.mean_shift (b : Source Q d S) (h : Covariant Q d)
    (z : UnitTorus) (u : UnitTorusL2) :
    b.M (torusTranslationIsometry z u) = torusTranslationIsometry z (b.M u) := by
  obtain ⟨π,hl,hr,ht⟩ := h z
  let T := (torusTranslationIsometry z).toContinuousLinearEquiv.toContinuousLinearMap
  have h₁ (v : UnitTorusL2) :
      b.M v = ∫ x, potential d S x.2 v ∂π := by
    rw [b.M_apply,← hr]
    exact integral_map measurable_snd.aemeasurable (potential_meas d S v).aestronglyMeasurable
  have h₂ : T (b.M u) = ∫ x, T (potential d S x.1 u) ∂π := by
    rw [b.M_apply,← T.integral_comp_comm (b.integrable_apply u),← hl]
    exact integral_map measurable_fst.aemeasurable
      (T.continuous.measurable.comp (potential_meas d S u)).aestronglyMeasurable
  change _ = T (b.M u)
  rw [h₁,h₂]
  apply integral_congr_ae
  filter_upwards [ht] with x hx
  change potential d S x.2 (torusTranslationIsometry z u) =
    torusTranslationIsometry z (potential d S x.1 u)
  rw [potential,potential,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,hx,map_smul]

private theorem phase (z : UnitTorus) (k : Grid 4) :
    torusTranslationIsometry z (torusOperatorMode 1 k) =
      conj (torusOperatorModeFn 1 k z) • torusOperatorMode 1 k := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext l
  rw [repr_shift,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_comm]
  by_cases hl : l = k
  · rw [hl]
  · rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,
      (torusOperatorMode_orthonormal 1).inner_eq_zero hl,mul_zero,mul_zero]

theorem Source.diagonal (b : Source Q d S) (h : Covariant Q d) (k : Grid 4) :
    Source.Diagonal Q d S k := by
  intro l hl
  have hn : ∃ z : UnitTorus, torusOperatorModeFn 1 l z ≠ torusOperatorModeFn 1 k z := by
    by_contra! hh
    apply hl
    apply (torusOperatorMode_orthonormal 1).linearIndependent.injective
    apply Lp.ext
    filter_upwards [torusOperatorMode_coe (L := 1) k,torusOperatorMode_coe (L := 1) l]
      with z hk hl'
    rw [hk,hl',hh]
  obtain ⟨z,hz⟩ := hn
  have he := congrArg (fun v => (torusOperatorFourierBasis 1).repr v l)
    (b.mean_shift h z (torusOperatorMode 1 k))
  dsimp only at he
  rw [repr_shift,phase,map_smul,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,mul_comm] at he
  have h₀ := (mul_eq_mul_left_iff.mp he).resolve_left (fun h =>
    hz (by simpa only [starRingEnd_self_apply] using congrArg conj h.symm))
  rw [HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,b.M_apply,
    ← integral_inner (b.integrable_apply _)] at h₀
  exact h₀

end Critical.Stay
