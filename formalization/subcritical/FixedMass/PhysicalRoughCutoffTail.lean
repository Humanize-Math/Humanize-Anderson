import FixedMass.PhysicalRoughCutoffMoments
import FixedMass.PhysicalRoughAllMoments

/-! The weak roughness tail on a constant-potential interval, derived
from the initial endpoint window of that interval. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_physicalRoughTail_le_of_cutoff_change {m δ α c A z₁ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα₁ : α ≤ 1/10) (hc : 0 < c)
    (hA : 1 ≤ A) (hz₁ : 0 < z₁) :
    ∃ B C d : ℝ, 0 ≤ B ∧ 0 < C ∧ 0 < d ∧ ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] {L r R z₀ : ℝ}, 0 < L → 0 ≤ z₀ → z₀ ≤ z₁ →
      ∀ (hr : 0 < r) (hRr : r < R), R ≤ 2*r → R ≤ 1 → 2*Real.pi*R ≤ 1 → 4*(α*R^2) ≤ 1 →
      ∀ (U : ScreeningPotentialSection Ω),
      (∀ᵐ ω ∂P, physicalScreeningGapAt m hm hr δ (U.operator ω) ∧
        physicalScreeningGapAt m hm (hr.trans hRr) δ (U.operator ω)) →
      let ta := mul_pos hα (pow_pos hr 2)
      let tb := mul_pos hα (pow_pos (hr.trans hRr) 2)
      let V (ω : Ω) := effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator ω)
      let W (ω : Ω) := effectivePotential (cutoffGreen m (R^2) hm (pow_pos (hr.trans hRr) 2)) (U.operator ω)
      (∀ (x : UnitTorus) (z : ℝ), z ∈ Icc z₀ z₁ →
        P (physicalRoughKernelGood ta r z V x)ᶜ ≤ ENNReal.ofReal (A*Real.exp (-(c*L*z^2)))) →
      ∀ (x : UnitTorus) (z : ℝ), B*z₀ ≤ z → C/Real.sqrt L ≤ z →
      P (physicalRoughKernelGood tb R z W x)ᶜ ≤ ENNReal.ofReal (Real.exp (-(d*L*z^2))) := by
  obtain ⟨D,hD,hProp⟩ := exists_eLpNorm_physicalRoughKernelSupremum_le_of_cutoff_change hm hδ hα hα₁
  obtain ⟨J,hJ,hMom⟩ := exists_screenedRoughKernelSupremum_all_moments hm hδ hα hc hA hz₁
  let M := 1+D*J
  have hM : 0 < M := by dsimp only [M]; positivity
  let d := Real.log 2/(32*M^2)
  have hd : 0 < d := div_pos (Real.log_pos (by norm_num)) (by positivity)
  refine ⟨4*D,4*M,d,by positivity,by positivity,hd,?_⟩
  intro Ω _ P _ L r R z₀ hL hz₀ hz₀₁ hr hRr hR₂ hR₁ hπ hTime U hGap ta tb V W hTail x z hZ hZ'
  have hR : 0 < R := hr.trans hRr
  have hr₁ : r ≤ 1 := hRr.le.trans hR₁
  have hπr : 2*Real.pi*r ≤ 1 :=
    (mul_le_mul_of_nonneg_left hRr.le (by positivity)).trans hπ
  have hTimer : 4*(α*r^2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.le hRr.le 2) hα.le) (by positivity)).trans hTime
  have hV (f : UnitTorusL2) : Measurable (fun ω ↦ V ω f) :=
    measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      m (r^2) hm (pow_pos hr 2) f
  have hW (f : UnitTorusL2) : Measurable (fun ω ↦ W ω f) :=
    measurable_effectivePotential_total_apply U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable
      m (R^2) hm (pow_pos hR 2) f
  have hV' : Measurable (fun q : Ω × (UnitTorus × UnitTorus) ↦ physicalHeatSmoothedKernel ta (V q.1) q.2) := by
    change Measurable ((fun q : (UnitTorus × UnitTorus) × Ω ↦ physicalHeatSmoothedKernel ta (V q.2) q.1) ∘ Prod.swap)
    exact (measurable_physicalHeatKernelField ta V hV).comp measurable_swap
  let X (ω : Ω) := physicalRoughKernelSupremum tb R (W ω) x
  have hX : Measurable X := measurable_physicalRoughKernelSupremum tb hR W hW x
  have hX₀ (ω : Ω) : 0 ≤ X ω := physicalRoughKernelSupremum_nonneg tb hR (W ω) x
  have hXmom (p : ℕ) (hp : 0 < p) :
      eLpNorm X p P ≤ ENNReal.ofReal (D*z₀+(M/Real.sqrt L)*Real.sqrt p) := by
    let b := z₀+J*Real.sqrt p/Real.sqrt L
    have hb : 0 ≤ b := by dsimp only [b]; positivity
    have hV0 (u : UnitTorus) : eLpNorm (fun ω ↦ physicalRoughKernelSupremum ta r (V ω) u) p P ≤ ENNReal.ofReal b :=
      hMom P hL hz₀ hz₀₁ hr hr₁ hπr hTimer U (hGap.mono fun _ hh ↦ hh.1) hTail u p hp
    refine (hProp P hr hRr hR₂ hR₁ hπ hTime U hGap hp hb hV' hV0 x).trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      D*b = D*z₀+(D*J/Real.sqrt L)*Real.sqrt p := by dsimp only [b]; ring
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)) _
  have hTail' := gaussian_tail_of_uniform_moments P hX hX₀ (div_pos hM (Real.sqrt_pos.mpr hL))
    hXmom (by simpa only [mul_assoc] using hZ) (by simpa only [mul_div_assoc] using hZ')
  have hEq : {ω | z < X ω} = (physicalRoughKernelGood tb R z W x)ᶜ := by
    ext ω
    change z < X ω ↔ ¬ ω ∈ physicalRoughKernelGood tb R z W x
    exact not_le.symm.trans (not_congr (physicalRoughKernelSupremum_le_iff tb hR (W ω) x))
  rw [← hEq]
  refine hTail'.trans_eq ?_
  congr 2
  dsimp only [d]
  have hS := Real.sqrt_pos.mpr hL
  field_simp [hM.ne',hS.ne']
  rw [mul_pow,Real.sq_sqrt hL.le]
  ring

end FixedMass
