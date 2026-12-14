import FixedMass.PhysicalMarkedConnectorNorm
import FixedMass.PhysicalMeanUpwardTransport
import FixedMass.PhysicalCumulantAnchoredNorm
import FixedMass.CumulantNormAlgebra

/-! The mixed upward source has the correct marked weight in the
physical relative coordinates. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem orderedAnchoredProfile_eq_of_equiv {I : Type*} {n : ℕ}
    (F : (I → UnitTorus) → ℂ) (e : I ≃ Fin (n+1)) (z : Fin n → UnitTorus) :
    orderedAnchoredProfile F (e.symm 0) (physicalOtherEndpointOrder e) z = F (Fin.cons 0 z ∘ e) := by
  unfold orderedAnchoredProfile
  congr 1
  funext j
  rw [← e.symm_apply_apply j]
  generalize e j = l
  refine Fin.cases ?_ (fun u => ?_) l
  · simp only [fillEndpoint_self,Function.comp_apply,Equiv.apply_symm_apply,Fin.cons_zero]
  · simp only [Function.comp_apply,Equiv.apply_symm_apply,Fin.cons_succ]
    have h := (physicalOtherEndpointOrder e).symm_apply_apply u
    let w : OtherEndpoint (e.symm 0) := ⟨e.symm u.succ,fun hx => Fin.succ_ne_zero u (e.symm.injective hx)⟩
    change (physicalOtherEndpointOrder e).symm w = u at h
    exact (fillEndpoint_other (e.symm 0) 0 (fun j => z ((physicalOtherEndpointOrder e).symm j)) w).trans
      (congrArg z h)

theorem endpointMarkedNorm_eq_scaledCumulantNorm {I : Type*} [Fintype I] {n : ℕ}
    {r : ℝ} (hr : 0 < r) (k : ℕ) (F : (I → UnitTorus) → ℂ) (e : I ≃ Fin (n+1))
    (hF : Continuous F) (hS : ∀ a z, F (fun j => a+z j) = F z) :
    markedAritySpatialScale r k*endpointAnchoredNorm r 8 F =
      ENNReal.ofReal (scaledCumulantNorm (2-2*(k:ℤ)) r (fun z => F (Fin.cons 0 z ∘ e))) := by
  rw [endpointAnchoredNorm_eq_uvWeightedL1_of_continuous hr 8 F hF.measurable hF hS (e.symm 0) (physicalOtherEndpointOrder e),
    markedAritySpatialScale_eq hr,← ENNReal.ofReal_mul (zpow_nonneg hr.le _)]
  simp only [scaledCumulantNorm,uvWeightedL1,orderedAnchoredProfile_eq_of_equiv]

set_option maxHeartbeats 2600000 in
theorem exists_meanUpwardRelativeSource_marked_norm_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m r : ℝ}, 0 ≤ m → ∀ (hr : 0 < r), r ≤ 1 →
      ∀ (F : (Fin 3 → UnitTorus) → ℂ), Continuous F →
      scaledCumulantNorm 0 r (meanUpwardRelativeSource F (physicalResidualConnector m α (r^2))) ≤
        C*scaledCumulantNorm (-2) r F := by
  obtain ⟨C,hC,h⟩ := exists_physicalResidualConnector_marked_upward hα.le hα' 8
  refine ⟨C,hC,?_⟩
  intro m r hm hr hr₁ F hF
  let e := taggedMeanUpwardOrder4
  let K := physicalResidualConnector m α (r^2)
  let G (x : Option (Option (Fin 1 × Bool)) → UnitTorus) := F (fun i => x (e i.succ)-x (e 0))
  let U := endpointUpwardSource G K
  have hGS (a : UnitTorus) (z : Option (Option (Fin 1 × Bool)) → UnitTorus) : G (fun j => a+z j) = G z := by
    unfold G
    congr 1
    funext j
    exact add_sub_add_left_eq_sub (z (e j.succ)) (z (e 0)) a
  have hGc : Continuous G := hF.comp (continuous_pi fun j => (continuous_apply _).sub (continuous_apply _))
  have hK : Continuous K := continuous_const.mul (Complex.continuous_ofReal.comp
    (uvCompactTorusHeat4_continuous (smoothingResidualTime_pos (by linarith only [hα']) (sq_pos_of_pos hr))))
  have hUc : Continuous U := endpointUpwardSource_continuous4 G K hGc hK
  have h1 : (fun z : Fin 3 → UnitTorus => G (Fin.cons 0 z ∘ e.symm)) = F := by
    funext z
    unfold G
    simp only [Function.comp_apply,Equiv.symm_apply_apply,Fin.cons_succ,Fin.cons_zero,sub_zero]
  have h2 : (fun z : Fin 1 → UnitTorus => U (Fin.cons 0 z ∘ physicalMeanEndpointOrder)) = meanUpwardRelativeSource F K := by
    funext z
    unfold U endpointUpwardSource meanUpwardRelativeSource
    refine integral_congr_ae (.of_forall fun p => ?_)
    apply congrArg (K (p.1-p.2)*·)
    unfold G
    congr 1
    funext i
    fin_cases i <;> simp [e,taggedMeanUpwardOrder4,insertUpwardEndpoints,unoptionEndpoints,physicalMeanEndpointOrder]
  have hB := h (0,false) 1 hm hr hr₁ G hGc.measurable hGS
  rw [endpointMarkedNorm_eq_scaledCumulantNorm hr 1 U physicalMeanEndpointOrder hUc (endpointUpwardSource_stationary G K hGS),
    endpointMarkedNorm_eq_scaledCumulantNorm hr 2 G e.symm hGc hGS,h1,h2] at hB
  norm_num only [show (2-2*(1:ℤ)) = 0 by decide,show (2-2*(2:ℤ)) = -2 by decide] at hB
  rw [← ENNReal.ofReal_mul hC] at hB
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (scaledCumulantNorm_nonneg hr (-2) F))).mp hB

end FixedMass
