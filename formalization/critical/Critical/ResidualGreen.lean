import Critical.GapStart
import Critical.NodeMeasurable
import Critical.Resampling
import FixedMass.PhysicalInverseCompact
import FixedMass.PhysicalInverseSpectrum

/-!
# A compact positive Green operator for the residual noise

The offset is chosen separately at each residual sample. It costs one
extra unit beyond the operator norm of the noise in the bounded part.
Consequently there is no exceptional set for this auxiliary inverse.
-/

noncomputable section
namespace Critical.Modes
open PAM4D FixedMass Readout MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 650000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (i : Cutoff)

def offset (ω : Ω) : ℝ :=
  2 + ‖torusScaledNoiseOperator (coupling i.strength i.ε : ℂ) (residual φ W i ω)‖

theorem offset_pos (ω : Ω) : 0 < offset φ W i ω := by unfold offset; positivity

theorem offset_measurable : Measurable (offset φ W i) :=
  measurable_const.add ((continuous_torusScaledNoiseOperator _).norm.measurable.comp
    (residual_measurable φ W i))

def green (ω : Ω) : Operator :=
  fixedMassInverseVersion 1 zero_lt_one i.strength i.ε (offset φ W i ω - 1) (residual φ W i ω)

private def principal : RandomPrincipal (fun ω =>
    fixedMassOperator 1 i.strength i.ε (offset φ W i ω - 1) (residual φ W i ω)) where
  c := 1
  pos := zero_lt_one
  V ω := fixedMassPerturbation i.strength i.ε (offset φ W i ω-1) (residual φ W i ω)
  measurable_apply u := by
    let V (f : FieldSample) := torusScaledNoiseOperator (coupling i.strength i.ε : ℂ) f
    have hv : Continuous V := continuous_torusScaledNoiseOperator _
    have hm : Continuous (fun f => fixedMassPerturbation i.strength i.ε (2+‖V f‖-1) f) := by
      exact ((Complex.continuous_ofReal.comp
        ((continuous_const.add hv.norm).sub continuous_const)).smul continuous_const).sub hv
    exact (hm.measurable.comp (residual_measurable φ W i)).apply_continuousLinearMap u
  lowerOrder ω u := by rw [fixedMassOperator_eq_bare_add_bounded,Complex.ofReal_one,one_smul]

private theorem lower (ω : Ω) (u : UnitTorusDomain) :
    ‖(u:UnitTorusL2)‖^2 ≤
      (⟪fixedMassOperator 1 i.strength i.ε (offset φ W i ω-1) (residual φ W i ω) u,
        (u:UnitTorusL2)⟫_ℂ).re := by
  let V := torusScaledNoiseOperator (coupling i.strength i.ε : ℂ) (residual φ W i ω)
  have he : (⟪V u,(u:UnitTorusL2)⟫_ℂ).re ≤ ‖V‖*‖(u:UnitTorusL2)‖^2 := by
    refine (re_inner_le_norm (𝕜 := ℂ) (V u) (u:UnitTorusL2)).trans ?_
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (V.le_opNorm _) (norm_nonneg _)
  rw [fixedMassOperator_eq_bare_add_bounded,fixedMassPerturbation,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,
    inner_add_left,inner_sub_left,inner_smul_left,Complex.conj_ofReal,Complex.add_re,Complex.sub_re,
    Complex.re_ofReal_mul,
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u:UnitTorusL2)).trans (Complex.ofReal_pow _ _).symm,
    Complex.ofReal_re,show algebraMap ℝ ℝ ‖(u:UnitTorusL2)‖ = ‖(u:UnitTorusL2)‖ by rfl,offset]
  unfold V at he
  linarith only [he, Screen.bare_nonneg u]

private theorem solved (ω : Ω) :
    IsDomainInverse (fixedMassOperator 1 i.strength i.ε (offset φ W i ω-1)
      (residual φ W i ω)) (green φ W i ω) ∧ ‖green φ W i ω‖ ≤ 1 := by
  obtain ⟨R,hR,hr⟩ := ((principal φ W i).principal ω).solve zero_lt_one
    (fun u => by rw [one_mul]; exact lower φ W i ω u)
  have hunit := fixedMassFactor_isUnit_of_domainInverse 1 zero_lt_one i.strength i.ε
    (offset φ W i ω-1) (residual φ W i ω) hR
  have hg := fixedMassInverseVersion_isDomainInverse 1 zero_lt_one i.strength i.ε
    (offset φ W i ω-1) (residual φ W i ω) hunit
  exact ⟨hg,(congrArg norm (hg.unique hR)).trans_le hr⟩

theorem green_spec (ω : Ω) :
    IsDomainInverse (fixedMassOperator 1 i.strength i.ε (offset φ W i ω-1)
      (residual φ W i ω)) (green φ W i ω) :=
  (solved φ W i ω).1

theorem green_norm_le (ω : Ω) : ‖green φ W i ω‖ ≤ 1 := (solved φ W i ω).2

theorem green_measurable : Measurable (green φ W i) :=
  (principal φ W i).inverse_measurable (green_spec φ W i)

theorem green_injective (ω : Ω) : Function.Injective (green φ W i ω) := by
  have hi := green_spec φ W i ω
  intro f g h
  have hh : (⟨green φ W i ω f,hi.inDomain f⟩ : UnitTorusDomain) =
      ⟨green φ W i ω g,hi.inDomain g⟩ := Subtype.ext h
  rw [← hi.apply_inverse f,← hi.apply_inverse g,hh]

theorem green_positive (ω : Ω) : (green φ W i ω).IsPositive := by
  have hi := green_spec φ W i ω
  have hr (x : UnitTorus) : conj (residual φ W i ω x) = residual φ W i ω x := by
    apply Complex.conj_eq_iff_im.mpr
    simp [residual,φ.sample_real W i.ε ω x]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ?_,?_⟩
  · intro f g
    have he := fixedMassOperator_inner_symmetric 1 i.strength i.ε
      (offset φ W i ω-1) (residual φ W i ω) hr
      ⟨green φ W i ω f,hi.inDomain f⟩ ⟨green φ W i ω g,hi.inDomain g⟩
    rw [hi.apply_inverse,hi.apply_inverse] at he
    exact he.symm
  · intro f
    have hb := lower φ W i ω ⟨green φ W i ω f,hi.inDomain f⟩
    rw [hi.apply_inverse] at hb
    change 0 ≤ (⟪green φ W i ω f,f⟫_ℂ).re
    rw [← inner_conj_symm,Complex.conj_re]
    exact (sq_nonneg _).trans hb

theorem green_compact (ω : Ω) : IsCompactOperator (green φ W i ω) :=
  (isCompactOperator_bareGreen 1 zero_lt_one).comp_clm
    (Ring.inverse (fixedMassFactor 1 zero_lt_one i.strength i.ε (offset φ W i ω-1)
      (residual φ W i ω)))

end Critical.Modes
