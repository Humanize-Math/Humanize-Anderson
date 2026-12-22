import FixedMass.PhysicalInverseLocalReference
import PaperAlignment.CollarFrame
import PaperAlignment.CollarDualShift

noncomputable section
namespace Critical.Collar.General
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology LocalAverage
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000

variable {A M H : Hamiltonian} {P E W : UnitTorusOperator} {t C L K a : ℝ}
  {χ : Cut} {f : UnitTorusL2} {d : Zone A P t C} {r : Zone M P t C}

theorem Frame.residual (h : Frame d r H χ a K E)
    (ht : 0 < t) (hc : 0 ≤ C) (hp : ‖P‖ ≤ 1) (ha : 0 ≤ a) (hu : t*a ≤ 1)
    (hk : 0 ≤ K) (u : UnitTorusDomain) (he : add M W u = f) :
    Source d ‖W‖ (f-add A W (χ u)) (Frame.cost C K * amplitude E W t u f) := by
  let L := amplitude E W t u f
  obtain ⟨h₁,h₂,h₃⟩ := amplitude_bounds ht E W u f
  have hn : 0 ≤ L := (norm_nonneg _).trans h₁
  have hp' : ‖P u‖ ≤ L := (h.inside u).trans h₁
  have hm : t*‖E (M u)‖ ≤ 2*L := by
    have eq : M u = f-W u := eq_sub_iff_add_eq.mpr he
    rw [eq,map_sub]
    refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht.le).trans ?_
    unfold L
    linarith only [h₂,h₃]
  have hb : ‖W ((u:UnitTorusL2)-(χ u:UnitTorusL2))‖ ≤ ‖W‖*(Frame.cost C K * L) := by
    refine (W.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((h.agree.inside u).trans (hp'.trans ?_)) (norm_nonneg _))
    apply le_mul_of_one_le_left hn
    unfold Frame.cost
    exact le_add_of_nonneg_of_le (by positivity) (by norm_num)
  have he' : f - add A W (χ u) = (M u - A (χ u)) + W ((u:UnitTorusL2)-(χ u:UnitTorusL2)) := by
    change f - (A (χ u) + W (χ u)) = _
    rw [← he,map_sub]
    change M u+W u-(A (χ u)+W (χ u)) = _
    abel
  rw [he']
  exact source_add d ht hp (h.local_source ht hc hp ha hu hk u hp' hm) hb

def RealShift (W : UnitTorusOperator) : Prop :=
  ∀ u, W.adjoint (unitTorusL2Conjugation u) = unitTorusL2Conjugation (W u)

theorem shift_of_real_parts {J Λ : UnitTorusOperator}
    (hj : J.adjoint = J) (hl : Λ.adjoint = Λ)
    (hJ : ∀ u, J (unitTorusL2Conjugation u) = unitTorusL2Conjugation (J u))
    (hΛ : ∀ u, Λ (unitTorusL2Conjugation u) = unitTorusL2Conjugation (Λ u)) :
    RealShift (J-Complex.I • Λ) := by
  intro u
  rw [map_sub,map_smulₛₗ,hj,hl,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,
    hJ,hΛ,map_sub,unitTorusL2Conjugation_smul]

theorem real_solution (hM : ∀ u, M (unitTorusDomainConjugation u) = unitTorusL2Conjugation (M u))
    (hW : RealShift W) (hf : unitTorusL2Conjugation f = f)
    (u : UnitTorusDomain) (he : add M W u = f) :
    add M W.adjoint (unitTorusDomainConjugation u) = f := by
  change M (unitTorusDomainConjugation u) + W.adjoint (unitTorusL2Conjugation u) = f
  rw [hM,hW,← map_add]
  exact (congrArg unitTorusL2Conjugation he).trans hf

theorem real_amplitude (hE : ∀ u, E (unitTorusL2Conjugation u) = unitTorusL2Conjugation (E u))
    (hW : RealShift W) (u : UnitTorusL2) :
    amplitude E W.adjoint t (unitTorusL2Conjugation u) f = amplitude E W t u f := by
  have hs (v : UnitTorusL2) : ‖unitTorusL2Conjugation v‖^2 = ‖v‖^2 := by
    have e := congrArg (fun z : ℂ => ‖z‖) (unitTorusL2Conjugation_inner v v)
    simpa only [Complex.norm_conj,inner_self_eq_norm_sq_to_K,norm_pow,
      RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)] using e
  rw [amplitude,amplitude,hW,hE,hE,hs,hs]

end Critical.Collar.General
