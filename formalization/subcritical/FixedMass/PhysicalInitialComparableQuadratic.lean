import FixedMass.PhysicalInitialQuadraticTail
import FixedMass.PhysicalInitialSlotExpansion
import FixedMass.PhysicalNonlinearPointResmoothing
import FixedMass.NonlinearDirectMomentTail
import FixedMass.CoreStripCellAssembly

/-! The true initial quadratic correction at a comparable observation
radius has a centered point tail of order (z^2). -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem UnitTorusMollifier.exists_initialComparableQuadraticPoint_mean_and_tail_le
    (φ : UnitTorusMollifier) {m δ α c J strength S : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hc : 0 < c) (hJ : 0 < J)
    (hstrength : 0 < strength) (hS : 0 ≤ S) :
    ∃ B C : ℝ, 0 < B ∧ 0 ≤ C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {A ε counterterm R θ z : ℝ}
      (hA : 0 ≤ A) (hε : 0 < ε) (hε₁ : ε < 1),
      ε*(2*(φ.radius+3)) < 1 → A*c^2 ≤ 1/8 → |counterterm| * (c*ε)^2 ≤ 1/8 →
      c*ε ≤ 1 → 2*Real.pi*(c*ε) ≤ 1 → 2*(α*(c*ε)^2) ≤ 1 →
      |counterterm| * (c*ε)^2 ≤ S*coupling strength ε^2 →
      coupling strength ε ≤ 1 → 0 < R → R ≤ 2*(c*ε) →
      ∀ (hθ : α*(c*ε)^2 ≤ θ), 0 < z → 1 ≤ logCutoff ε*z^2 →
      ∀ x y : UnitTorus,
        let r := c*ε
        let hr := mul_pos hc hε
        let U := clampedScreeningInitial hA strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
        let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
        let ht : 0 < θ := (mul_pos hα (sq_pos_of_pos hr)).trans_le hθ
        let Q (ω : Ω) := R^6*(physicalHeatSmoothedKernel ht
          (effectivePotential K (U.operator ω)-U.operator ω) (x,y)).re
        Integrable Q P ∧ (∫ ω, |Q ω| ∂P) ≤ C/logCutoff ε ∧
        P.real {ω | B*z^2 < |centeredKernelStatistic P Q ω|} ≤ Real.exp (-(J*logCutoff ε*z^2)) := by
  obtain ⟨C,γ,hC,hγ,hQuad⟩ := φ.exists_initialEffectiveQuadraticKernel_eLpNorm hm hδ hδsmall hα hc
  let D := 2^6*C*(1+S)^2*strength^2
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨Real.exp 1*(1+D*(J+1))+D,D,by positivity,hD,?_⟩
  intro Ω _ P _ W A ε counterterm R θ z hA hε hε₁ hClear hSize hTerm hr₁ hπ hTime hTerm' hg₁ hR hR' hθ hz hzL
    x y r hr U K ht Q
  letI : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
  let b := α*r^2
  let hb : 0 < b := mul_pos hα (sq_pos_of_pos hr)
  let L := logCutoff ε
  let g := coupling strength ε
  have hL : 0 < L := logCutoff_pos hε hε₁
  have hg : 0 < g := div_pos hstrength (Real.sqrt_pos.mpr hL)
  have hG' : g^2 = strength^2/L := by
    change (strength/Real.sqrt L)^2 = _
    rw [div_pow,Real.sq_sqrt hL.le]
  have hRate : g+r^2*|counterterm| ≤ (1+S)*g := by
    have h := mul_le_mul_of_nonneg_left hg₁ hg.le
    rw [mul_one,← pow_two] at h
    calc
      _ ≤ g+S*g^2 := add_le_add_left (by simpa only [r,mul_comm (r^2)] using hTerm') _
      _ ≤ g+S*g := add_le_add_left (mul_le_mul_of_nonneg_left h hS) _
      _ = _ := by ring
  let V (ω : Ω) := effectivePotential K (U.operator ω)-U.operator ω
  have hV (f : UnitTorusL2) : Measurable (fun ω ↦ V ω f) :=
    ((U.measurable_effectiveAction m (r^2) hm (pow_pos hr 2) f).fst).sub (U.operator_measurable f)
  have hMom (p : ℕ) (hp : 0 < p) (x y : UnitTorus) :
      Integrable (fun ω ↦ |R^6*(physicalHeatSmoothedKernel hb (V ω) (x,y)).re|^p) P ∧
      (∫ ω, |R^6*(physicalHeatSmoothedKernel hb (V ω) (x,y)).re|^p ∂P) ≤ (D*(p:ℝ)/L)^p := by
    let X (ω : Ω) := |R^6*(physicalHeatSmoothedKernel hb (V ω) (x,y)).re|
    let Y (ω : Ω) := physicalHeatSmoothedKernel hb (V ω) (x,y)
    have hY : Measurable Y :=
      (innerSL ℂ (physicalHeatVector hb x)).measurable.comp (hV (physicalHeatVector hb y))
    have hX : Measurable X := ((Complex.continuous_re.measurable.comp hY).const_mul _).abs
    have hDom (ω : Ω) : ‖X ω‖ ≤ R^6*‖Y ω‖ := by
      change ‖|R^6*(Y ω).re|‖ ≤ _
      rw [Real.norm_of_nonneg (abs_nonneg _),abs_mul,abs_of_nonneg (by positivity : 0 ≤ R^6)]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
    have h := hQuad W hA hε hstrength hε₁ hClear hSize hTerm hr₁ hπ hTime x y p hp
    have hSub : ∀ ω, Y ω = physicalHeatSmoothedKernel hb (effectivePotential K (U.operator ω)) (x,y) -
        physicalHeatSmoothedKernel hb (U.operator ω) (x,y) :=
      fun ω ↦ physicalHeatSmoothedKernel_sub_operator hb _ _ x y
    have hLp : eLpNorm Y p P ≤ ENNReal.ofReal
        (C*r⁻¹^6*(g+r^2*|counterterm|)^2*(p:ℝ)*Real.exp (-γ*(dist x y/r))) := by
      rw [show Y = _ from funext hSub]
      simpa only [g,neg_mul] using h
    have hLp' : eLpNorm X p P ≤ ENNReal.ofReal (D*(p:ℝ)/L) := by
      have hB := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (p := (p:ℝ≥0∞)) (ae_of_all P hDom)
      refine hB.trans ((mul_le_mul_left' hLp _).trans ?_)
      rw [← ENNReal.ofReal_mul (show 0 ≤ R^6 by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hE : Real.exp (-γ*(dist x y/r)) ≤ 1 :=
        Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ.le) (by positivity))
      have hRad : R^6*(C*r⁻¹^6) ≤ (2:ℝ)^6*C := by
        have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hR' 6)
          (show 0 ≤ C*r⁻¹^6 by positivity)
        refine h.trans_eq (show ((2:ℝ)*r)^6*(C*r⁻¹^6) = _ by
          field_simp [hr.ne']
          <;> ring)
      have hSq : (g+r^2*|counterterm|)^2 ≤ (1+S)^2*(strength^2/L) := by
        calc
          _ ≤ ((1+S)*g)^2 := pow_le_pow_left₀ (by positivity : 0 ≤ g+r^2*|counterterm|) hRate 2
          _ = _ := by rw [mul_pow,hG']
      calc
        _ = ((R^6*(C*r⁻¹^6))*(g+r^2*|counterterm|)^2*(p:ℝ))*Real.exp (-γ*(dist x y/r)) := by ring
        _ ≤ (R^6*(C*r⁻¹^6))*(g+r^2*|counterterm|)^2*(p:ℝ) :=
          mul_le_of_le_one_right (by positivity) hE
        _ ≤ (2^6*C)*((1+S)^2*(strength^2/L))*(p:ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hRad hSq (by positivity) (by positivity)) (Nat.cast_nonneg _)
        _ = _ := by dsimp only [D]; ring
    have hXMem : MemLp X p P :=
      ⟨hX.aestronglyMeasurable,hLp'.trans_lt ENNReal.ofReal_lt_top⟩
    have hXP := hXMem.integrable_norm_pow hp.ne'
    have hX₀ (ω : Ω) : 0 ≤ X ω := abs_nonneg _
    have hXP' : Integrable (fun ω ↦ X ω^p) P := by simpa only [Real.norm_of_nonneg (hX₀ _)] using hXP
    exact ⟨hXP',(eLpNorm_nonneg_nat_le_iff P (fun _ ↦ abs_nonneg _) (by positivity) hp hXP').mp hLp'⟩
  have hS' : 0 ≤ θ-b := sub_nonneg.mpr hθ
  have hT (ω : Ω) : physicalHeatSmoothedKernel (add_pos_of_nonneg_of_pos hS' hb) (V ω) (x,y) =
      physicalHeatSmoothedKernel ht (V ω) (x,y) :=
    physicalHeatSmoothedKernel_congr_time _ _ (by ring) (V ω) x y
  have hMom' (p : ℕ) (hp : 0 < p) :
      Integrable (fun ω ↦ |Q ω|^p) P ∧ (∫ ω, |Q ω|^p ∂P) ≤ (D*(p:ℝ)/L)^p := by
    have h := integral_abs_physicalHeatSmoothedKernel_re_resmooth_pow_le hS' hb V hV (R^6) x y
      (B := D*(p:ℝ)/L) (by positivity) hp (hMom p hp)
    simpa only [hT,Q,V] using h
  have hOne := hMom' 1 Nat.one_pos
  simp only [pow_one,Nat.cast_one,mul_one] at hOne
  have h := measure_centered_abs_gt_le_of_linear_pow_moments (μ := P) Q hL hz hJ hzL
    (S₀ := 0) (S := 0) le_rfl hD le_rfl (by simp) (fun p hp ↦ by simpa only [zero_add] using hMom' p hp)
  have hMQ : Measurable Q := (Complex.continuous_re.measurable.comp
    ((innerSL ℂ (physicalHeatVector ht x)).measurable.comp (hV (physicalHeatVector ht y)))).const_mul _
  refine ⟨hOne.1.mono' hMQ.aestronglyMeasurable (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).le),hOne.2,?_⟩
  simpa only [add_zero] using h

theorem UnitTorusMollifier.exists_measure_initialComparableQuadraticPoint_le
    (φ : UnitTorusMollifier) {m δ α c J strength S : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hδsmall : δ ≤ 1/4) (hα : 0 < α) (hc : 0 < c) (hJ : 0 < J)
    (hstrength : 0 < strength) (hS : 0 ≤ S) :
    ∃ B > 0, ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) {A ε counterterm R θ z : ℝ}
      (hA : 0 ≤ A) (hε : 0 < ε) (hε₁ : ε < 1),
      ε*(2*(φ.radius+3)) < 1 → A*c^2 ≤ 1/8 → |counterterm| * (c*ε)^2 ≤ 1/8 →
      c*ε ≤ 1 → 2*Real.pi*(c*ε) ≤ 1 → 2*(α*(c*ε)^2) ≤ 1 →
      |counterterm| * (c*ε)^2 ≤ S*coupling strength ε^2 →
      coupling strength ε ≤ 1 → 0 < R → R ≤ 2*(c*ε) →
      ∀ (hθ : α*(c*ε)^2 ≤ θ), 0 < z → 1 ≤ logCutoff ε*z^2 →
      ∀ x y : UnitTorus,
        let r := c*ε
        let hr := mul_pos hc hε
        let U := clampedScreeningInitial hA strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
        let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
        let ht : 0 < θ := (mul_pos hα (sq_pos_of_pos hr)).trans_le hθ
        let Q (ω : Ω) := R^6*(physicalHeatSmoothedKernel ht
          (effectivePotential K (U.operator ω)-U.operator ω) (x,y)).re
        P.real {ω | B*z^2 < |centeredKernelStatistic P Q ω|} ≤ Real.exp (-(J*logCutoff ε*z^2)) := by
  obtain ⟨B,C,hB,hC,h⟩ := φ.exists_initialComparableQuadraticPoint_mean_and_tail_le hm hδ hδsmall hα hc hJ hstrength hS
  refine ⟨B,hB,?_⟩
  intro Ω _ P _ W A ε counterterm R θ z hA hε hε₁ hClear hSize hTerm hr₁ hπ hTime hTerm' hg hR hR' hθ hz hzL
    x y r hr U K ht Q
  exact (h W hA hε hε₁ hClear hSize hTerm hr₁ hπ hTime hTerm' hg hR hR' hθ hz hzL x y).2.2

end FixedMass
