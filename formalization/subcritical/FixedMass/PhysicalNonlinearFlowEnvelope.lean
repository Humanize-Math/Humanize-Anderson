import FixedMass.PhysicalNonlinearFlowKernel

/-! The ordinary nonlinear flow insertion with its deterministic
dimensional and spatial factors removed. -/

open Function MeasureTheory PAM4D
open scoped FixedMass InnerProductSpace

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalNonlinearFlowEnvelope {t : ℝ} (ht : 0 < t) (m r α : ℝ) (V : UnitTorusOperator)
    (x y : UnitTorus) : ℝ :=
  r^6*(1+dist x y/r)^16*physicalNonlinearFlowKernel ht m r α V x y

set_option maxHeartbeats 850000 in
theorem measurable_physicalNonlinearFlowEnvelope {Ω : Type*} [MeasurableSpace Ω] {t : ℝ}
    (ht : 0 < t) (m r α : ℝ) (V : Ω → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (x y : UnitTorus) :
    Measurable (fun ω ↦ physicalNonlinearFlowEnvelope ht m r α (V ω) x y) := by
  let F (p : (UnitTorus × UnitTorus) × Ω) :=
    physicalNonlinearFlowKernel ht m r α (V p.2) p.1.1 p.1.2
  have hF : Measurable F := measurable_physicalNonlinearFlowKernel ht m r α V hV
  let G (ω : Ω) : (UnitTorus × UnitTorus) × Ω := ((x,y),ω)
  have hG : Measurable G := measurable_const.prodMk measurable_id
  let a := r^6*(1+dist x y/r)^16
  change Measurable (fun ω : Ω ↦ a*(F ∘ G) ω)
  exact (hF.comp hG).const_mul a

set_option maxHeartbeats 850000 in
theorem measurable_physicalNonlinearFlowEnvelope_joint {Ω : Type*} [MeasurableSpace Ω] {t : ℝ}
    (ht : 0 < t) (m r α : ℝ) (V : Ω → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f)) :
    Measurable (fun p : (UnitTorus × UnitTorus) × Ω ↦
      physicalNonlinearFlowEnvelope ht m r α (V p.2) p.1.1 p.1.2) := by
  let F (p : (UnitTorus × UnitTorus) × Ω) :=
    physicalNonlinearFlowKernel ht m r α (V p.2) p.1.1 p.1.2
  have hF : Measurable F := measurable_physicalNonlinearFlowKernel ht m r α V hV
  let a (p : UnitTorus × UnitTorus) := r^6*(1+dist p.1 p.2/r)^16
  have ha : Continuous a :=
    continuous_const.mul ((continuous_const.add (continuous_dist.div_const _)).pow _)
  change Measurable (fun p : (UnitTorus × UnitTorus) × Ω ↦ (a ∘ Prod.fst) p*F p)
  exact (ha.measurable.comp measurable_fst).mul hF

theorem exists_abs_physicalNonlinearFlowEnvelope_le_rough {m α : ℝ} (hm : 0 < m)
    (hα₀ : 0 ≤ α) (hα : 2*α < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {t r : ℝ} [Fact (0 < (1 : ℝ)/r)] (ht : 0 < t) (hr : 0 < r), r ≤ 1/2 →
      ∀ (V : UnitTorusOperator), (∀ f g, ⟪V f,g⟫_ℂ = ⟪f,V g⟫_ℂ) →
      ∀ x y, |physicalNonlinearFlowEnvelope ht m r α V x y| ≤
        B*(physicalRoughKernelSupremum ht r V x*physicalRoughKernelSupremum ht r V y) := by
  obtain ⟨B,hB,hFlow⟩ := exists_physicalNonlinearFlowKernel_le hm hα₀ hα
  refine ⟨B,hB,?_⟩
  intro t r _ ht hr hr₁ V hSym x y
  let d := dist x y/r
  have hd : 0 ≤ d := div_nonneg dist_nonneg hr.le
  have hPow : 0 < (1+d)^16 := by positivity
  have h := hFlow ht hr hr₁ V hSym x y
  change |physicalNonlinearFlowKernel ht m r α V x y| ≤ B*r⁻¹^6*((1+d)^16)⁻¹*
    (physicalRoughKernelSupremum ht r V x*physicalRoughKernelSupremum ht r V y) at h
  change |(r^6*(1+d)^16)*physicalNonlinearFlowKernel ht m r α V x y| ≤ _
  rw [abs_mul,abs_of_nonneg (mul_nonneg (pow_nonneg hr.le _) hPow.le)]
  refine (mul_le_mul_of_nonneg_left h (mul_nonneg (pow_nonneg hr.le _) hPow.le)).trans_eq ?_
  field_simp [hr.ne',hPow.ne']

end FixedMass
