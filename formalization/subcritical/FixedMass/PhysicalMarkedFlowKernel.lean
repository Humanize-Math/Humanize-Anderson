import FixedMass.PhysicalNonlinearFlowKernel
import FixedMass.PhysicalHeatKernelSpatialDecay
import FixedMass.PhysicalEffectiveKernelReal

/-! The real mixed contraction in the continuous physical marked flow. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal InnerProductSpace FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalMixedMarkedFlowTerm {t : ℝ} (ht : 0 < t) (m r α : ℝ) (A B : UnitTorusOperator)
    (x y : UnitTorus) : ℝ :=
  ∫ p, (physicalHeatSmoothedKernel ht A (x,p.1)).re *
    physicalNonlinearInnerHeatKernel m r α p.1 p.2 * (physicalHeatSmoothedKernel ht B (p.2,y)).re
      ∂(volume : Measure UnitTorus).prod volume

def physicalMarkedFlowKernel {t : ℝ} (ht : 0 < t) (m r α : ℝ) (V J : UnitTorusOperator)
    (x y : UnitTorus) : ℝ :=
  physicalMixedMarkedFlowTerm ht m r α J V x y+physicalMixedMarkedFlowTerm ht m r α V J x y

theorem measurable_physicalMixedMarkedFlowTerm {Ω : Type*} [MeasurableSpace Ω] {t : ℝ}
    (ht : 0 < t) (m r α : ℝ) (A B : Ω → UnitTorusOperator)
    (hA : ∀ f, Measurable (fun ω ↦ A ω f)) (hB : ∀ f, Measurable (fun ω ↦ B ω f)) :
    Measurable (fun p : (UnitTorus × UnitTorus) × Ω ↦
      physicalMixedMarkedFlowTerm ht m r α (A p.2) (B p.2) p.1.1 p.1.2) := by
  let F (p : (UnitTorus × UnitTorus) × Ω) := (physicalHeatSmoothedKernel ht (A p.2) p.1).re
  let G (p : (UnitTorus × UnitTorus) × Ω) := (physicalHeatSmoothedKernel ht (B p.2) p.1).re
  let H : UnitTorus × UnitTorus → ℝ := uncurry (physicalNonlinearInnerHeatKernel m r α)
  have hF : Measurable F := Complex.continuous_re.measurable.comp (measurable_physicalHeatKernelField ht A hA)
  have hG : Measurable G := Complex.continuous_re.measurable.comp (measurable_physicalHeatKernelField ht B hB)
  have hSub : Measurable (fun p : UnitTorus × UnitTorus ↦ p.1-p.2) := measurable_fst.sub measurable_snd
  have hH : Measurable H := (Complex.continuous_re.measurable.comp
    (measurable_physicalResidualConnector m α (r^2))).comp hSub
  have hLeft : Measurable (fun p : ((UnitTorus × UnitTorus) × Ω) × (UnitTorus × UnitTorus) ↦
      ((p.1.1.1,p.2.1),p.1.2)) :=
    ((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_fst)
  have hRight : Measurable (fun p : ((UnitTorus × UnitTorus) × Ω) × (UnitTorus × UnitTorus) ↦
      ((p.2.2,p.1.1.2),p.1.2)) :=
    ((measurable_snd.comp measurable_snd).prodMk (measurable_snd.comp (measurable_fst.comp measurable_fst))).prodMk
      (measurable_snd.comp measurable_fst)
  have h := ((hF.comp hLeft).mul (hH.comp measurable_snd)).mul (hG.comp hRight)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure UnitTorus).prod volume)).measurable

theorem measurable_physicalMarkedFlowKernel {Ω : Type*} [MeasurableSpace Ω] {t : ℝ}
    (ht : 0 < t) (m r α : ℝ) (V J : Ω → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (hJ : ∀ f, Measurable (fun ω ↦ J ω f)) :
    Measurable (fun p : (UnitTorus × UnitTorus) × Ω ↦
      physicalMarkedFlowKernel ht m r α (V p.2) (J p.2) p.1.1 p.1.2) :=
  (measurable_physicalMixedMarkedFlowTerm ht m r α J V hJ hV).add
    (measurable_physicalMixedMarkedFlowTerm ht m r α V J hV hJ)

private theorem physicalMarkedFlow_heat_time_congr {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : s = t) (V : UnitTorusOperator) (p : UnitTorus × UnitTorus) :
    physicalHeatSmoothedKernel hs V p = physicalHeatSmoothedKernel ht V p := by
  subst t
  rfl

set_option maxHeartbeats 1300000 in
theorem physicalMixedMarkedFlowTerm_eq_operator {m r r₀ α : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀)
    (hα : 0 < α) (hα' : α < 1/2) (s : ℝ) (hτ : cutoffTime r₀ s = r^2) (A B : UnitTorusOperator)
    (hA : ∀ x y, ((physicalHeatSmoothedKernel (mul_pos hα (sq_pos_of_pos hr)) A (x,y)).re : ℂ) =
      physicalHeatSmoothedKernel (mul_pos hα (sq_pos_of_pos hr)) A (x,y))
    (hB : ∀ x y, ((physicalHeatSmoothedKernel (mul_pos hα (sq_pos_of_pos hr)) B (x,y)).re : ℂ) =
      physicalHeatSmoothedKernel (mul_pos hα (sq_pos_of_pos hr)) B (x,y)) (x y : UnitTorus) :
    physicalMixedMarkedFlowTerm (mul_pos hα (sq_pos_of_pos hr)) m r α A B x y =
      (physicalHeatSmoothedKernel (mul_pos hα (sq_pos_of_pos hr)) (A*cutoffHeatLog m hr₀ s*B) (x,y)).re := by
  let ht := mul_pos hα (sq_pos_of_pos hr)
  let ν : Measure (UnitTorus × UnitTorus) := (volume : Measure UnitTorus).prod volume
  let F (p : UnitTorus × UnitTorus) := physicalHeatSmoothedKernel ht A (x,p.1)*
    physicalResidualConnector m α (r^2) (p.1-p.2)*physicalHeatSmoothedKernel ht B (p.2,y)
  have hK (z : UnitTorus) : ((physicalResidualConnector m α (r^2) z).re : ℂ) = physicalResidualConnector m α (r^2) z := by
    simp only [physicalResidualConnector,← Complex.ofReal_mul,Complex.ofReal_re]
  have hKC : Continuous fun p : UnitTorus × UnitTorus ↦ physicalResidualConnector m α (r^2) (p.1-p.2) := by
    unfold physicalResidualConnector
    exact continuous_const.mul (Complex.continuous_ofReal.comp
      ((uvCompactTorusHeat4_continuous (smoothingResidualTime_pos hα' (sq_pos_of_pos hr))).comp
        (continuous_fst.sub continuous_snd)))
  have hXC : Continuous (fun p : UnitTorus × UnitTorus ↦ (x,p.1)) := continuous_const.prodMk continuous_fst
  have hYC : Continuous (fun p : UnitTorus × UnitTorus ↦ (p.2,y)) := continuous_snd.prodMk continuous_const
  have hFC : Continuous F := (((continuous_physicalHeatSmoothedKernel ht A).comp hXC).mul hKC).mul
      ((continuous_physicalHeatSmoothedKernel ht B).comp hYC)
  have hFI : Integrable F ν := hFC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hE := physicalHeatSmoothedKernel_cutoffHeatLog_contract (m := m) hr₀ hα hα' s A B x y
  dsimp only at hE
  have hCut := physicalMarkedFlow_heat_time_congr (mul_pos hα (cutoffTime_pos hr₀ s)) ht
    (congrArg (fun u : ℝ ↦ α*u) hτ)
  simp_rw [hCut] at hE
  rw [hτ] at hE
  change physicalMixedMarkedFlowTerm ht m r α A B x y = _
  rw [hE,← integral_prod F hFI]
  have hRe := integral_re (𝕜 := ℂ) hFI
  change (∫ p, (F p).re ∂ν) = (∫ p, F p ∂ν).re at hRe
  rw [← hRe]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only [F]
  rw [← hA x p.1,← hB p.2 y,← hK (p.1-p.2)]
  simp only [← Complex.ofReal_mul,Complex.ofReal_re,physicalNonlinearInnerHeatKernel]

theorem physicalMarkedFlowKernel_eq_operator {m r r₀ α : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀)
    (hα : 0 < α) (hα' : α < 1/2) (s : ℝ) (hτ : cutoffTime r₀ s = r^2) (V J : UnitTorusOperator)
    (hV : ∀ x y, ((physicalHeatSmoothedKernel (mul_pos hα (sq_pos_of_pos hr)) V (x,y)).re : ℂ) =
      physicalHeatSmoothedKernel (mul_pos hα (sq_pos_of_pos hr)) V (x,y))
    (hJ : ∀ x y, ((physicalHeatSmoothedKernel (mul_pos hα (sq_pos_of_pos hr)) J (x,y)).re : ℂ) =
      physicalHeatSmoothedKernel (mul_pos hα (sq_pos_of_pos hr)) J (x,y)) (x y : UnitTorus) :
    physicalMarkedFlowKernel (mul_pos hα (sq_pos_of_pos hr)) m r α V J x y =
      (physicalHeatSmoothedKernel (mul_pos hα (sq_pos_of_pos hr))
        (J*cutoffHeatLog m hr₀ s*V+V*cutoffHeatLog m hr₀ s*J) (x,y)).re := by
  rw [physicalMarkedFlowKernel,physicalMixedMarkedFlowTerm_eq_operator hr hr₀ hα hα' s hτ J V hJ hV,
    physicalMixedMarkedFlowTerm_eq_operator hr hr₀ hα hα' s hτ V J hV hJ]
  simp only [physicalHeatSmoothedKernel,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]

end FixedMass
