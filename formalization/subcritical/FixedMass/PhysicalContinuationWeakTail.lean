import FixedMass.PhysicalRoughCutoffTail

/-! The weak bound on a full ordinary interval, including its initial
endpoint, from the strong estimate at the origin on the same prefix law. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem exists_physicalContinuation_weakTail_of_left_origin
    {m δ α c A z₁ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα₁ : α ≤ 1/10)
    (hc : 0 < c) (hA : 1 ≤ A) (hz₁ : 0 < z₁) :
    ∃ B C d : ℝ, 0 < B ∧ 0 < C ∧ 0 < d ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {B₀ ε : ℝ} (hB₀ : 0 ≤ B₀), 0 < ε → ∀ (strength counterterm : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
      {L r R z₀ : ℝ}, 0 < L → 0 ≤ z₀ → z₀ ≤ z₁ → ∀ (hr : 0 < r) (hRr : r ≤ R),
      R ≤ 2*r → R ≤ 1 → 2*Real.pi*R ≤ 1 → 4*(α*R^2) ≤ 1 →
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hB₀ strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
      let hR := hr.trans_le hRr
      (∀ᵐ ω ∂μ, physicalScreeningGapAt m hm hr δ (U.operator ω) ∧ physicalScreeningGapAt m hm hR δ (U.operator ω)) →
      let ta := mul_pos hα (pow_pos hr 2)
      let tb := mul_pos hα (pow_pos hR 2)
      let V (ω : Ω × (Fin n → UnitTorusCandidate)) := effectivePotential (cutoffGreen m (r^2) hm (pow_pos hr 2)) (U.operator ω)
      let F (ω : Ω × (Fin n → UnitTorusCandidate)) := effectivePotential (cutoffGreen m (R^2) hm (pow_pos hR 2)) (U.operator ω)
      (∀ z ∈ Icc z₀ z₁, μ (physicalRoughKernelGood ta r z V 0)ᶜ ≤ ENNReal.ofReal (A*Real.exp (-(c*L*z^2)))) →
      ∀ (x : UnitTorus) (z : ℝ), B*z₀ ≤ z → C/Real.sqrt L ≤ z →
      μ (physicalRoughKernelGood tb R z F x)ᶜ ≤ ENNReal.ofReal (Real.exp (-(d*L*z^2))) := by
  obtain ⟨B,C,d,hB,hC,hd,hChange⟩ := exists_physicalRoughTail_le_of_cutoff_change hm hδ hα hα₁ hc hA hz₁
  obtain ⟨J,hJ,hMom⟩ := exists_screenedRoughKernelSupremum_all_moments hm hδ hα hc hA hz₁
  let e := Real.log 2/(32*J^2)
  have he : 0 < e := div_pos (Real.log_pos (by norm_num)) (by positivity)
  let f := min d e
  refine ⟨max B 4,max C (4*J),f,(by norm_num : (0:ℝ) < 4).trans_le (le_max_right _ _),
    (mul_pos (by norm_num : (0:ℝ) < 4) hJ).trans_le (le_max_right _ _),lt_min hd he,?_⟩
  intro Ω _ P _ φ W B₀ ε hB₀ hε strength counterterm n q L r R z₀ hL hz₀ hzUpper hr hRr hComp hR₁ hπ hTime
    μ U hR hGap ta tb V F hTail x z hLower hLower'
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  have hTail' (x : UnitTorus) (u : ℝ) (hu : u ∈ Icc z₀ z₁) :
      μ (physicalRoughKernelGood ta r u V x)ᶜ ≤ ENNReal.ofReal (A*Real.exp (-(c*L*u^2))) :=
    (measure_physicalRoughKernelGood_eq_origin P φ W m (r^2) hm (pow_pos hr 2) hB₀ hε ta hr strength counterterm L q x).trans_le
      (hTail u hu)
  have hRate {a : ℝ} (ha : f ≤ a) : ENNReal.ofReal (Real.exp (-(a*L*z^2))) ≤ ENNReal.ofReal (Real.exp (-(f*L*z^2))) :=
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hL.le) (sq_nonneg _))))
  rcases lt_or_eq_of_le hRr with hlt | hEq
  · refine (hChange μ hL hz₀ hzUpper hr hlt hComp hR₁ hπ hTime U hGap hTail' x z ?_ ?_).trans (hRate (min_le_left _ _))
    · exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hz₀).trans hLower
    · exact (div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)).trans hLower'
  · obtain rfl := hEq
    let X (ω : Ω × (Fin n → UnitTorusCandidate)) := physicalRoughKernelSupremum ta r (V ω) x
    have hV (g : UnitTorusL2) : Measurable (fun ω ↦ V ω g) :=
      (U.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) g).fst
    have hX : Measurable X := measurable_physicalRoughKernelSupremum ta hr V hV x
    have hX₀ (ω : Ω × (Fin n → UnitTorusCandidate)) : 0 ≤ X ω :=
      physicalRoughKernelSupremum_nonneg ta hr (V ω) x
    have hMp (p : ℕ) (hp : 0 < p) : eLpNorm X p μ ≤ ENNReal.ofReal (z₀+(J/Real.sqrt L)*Real.sqrt p) := by
      have h := hMom μ hL hz₀ hzUpper hr hR₁ hπ hTime U (hGap.mono (fun _ hw ↦ hw.1)) hTail' x p hp
      simpa only [X,mul_div_assoc,mul_comm (Real.sqrt (p:ℝ)) J,div_mul_eq_mul_div] using h
    have hA₀ : 4*z₀ ≤ z := (mul_le_mul_of_nonneg_right (le_max_right _ _) hz₀).trans hLower
    have hD₀ : 4*(J/Real.sqrt L) ≤ z := by
      rw [← mul_div_assoc]
      exact (div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)).trans hLower'
    have hTail₀ := gaussian_tail_of_uniform_moments μ hX hX₀ (div_pos hJ (Real.sqrt_pos.mpr hL)) hMp hA₀ hD₀
    have hEq : {ω | z < X ω} = (physicalRoughKernelGood tb r z F x)ᶜ := by
      ext ω
      change z < X ω ↔ ¬ ω ∈ physicalRoughKernelGood ta r z V x
      exact not_le.symm.trans (not_congr (physicalRoughKernelSupremum_le_iff ta hr (V ω) x))
    rw [← hEq]
    refine hTail₀.trans ?_
    refine le_trans (le_of_eq ?_) (hRate (min_le_right _ _))
    congr 2
    dsimp only [e]
    have hs := Real.sqrt_pos.mpr hL
    field_simp [hJ.ne',hs.ne']
    rw [mul_pow,Real.sq_sqrt hL.le]
    ring

end FixedMass
