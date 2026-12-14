import FixedMass.RareBesselLp
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.Holder

/-! The order-two fractional integral on Lᵖ representatives defines the
positive bounded Bessel maps used in the two-space argument. -/

open ContinuousLinearMap Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators Convolution ContDiff ENNReal Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 650000
set_option maxRecDepth 3000

abbrev RareRealLp (p : ℝ≥0∞) := Lp ℝ p (volume : Measure (Coordinates 4))

theorem exists_rareBesselOperator_Lp_of_gain {s q : ℝ≥0∞}
    [Fact (1 ≤ s)] [Fact (1 ≤ q)] {C : ℝ} (hC : 0 ≤ C)
    (hMap : ∀ v : Coordinates 4 → ℝ, MemLp v s volume →
      (∀ᵐ x ∂(volume : Measure (Coordinates 4)), Integrable (fun y => rareBesselKernel (x-y)*v y)) ∧
      MemLp (rareBesselConvolution v) q volume ∧
      eLpNorm (rareBesselConvolution v) q volume ≤ ENNReal.ofReal C*eLpNorm v s volume) :
    ∃ (J : RareRealLp s →L[ℝ] RareRealLp q), ‖J‖ ≤ C ∧ Monotone J ∧
      ∀ v : RareRealLp s,
        (∀ᵐ x ∂(volume : Measure (Coordinates 4)), Integrable (fun y => rareBesselKernel (x-y)*v y)) ∧
        ⇑(J v) =ᵐ[(volume : Measure (Coordinates 4))] rareBesselConvolution v := by
  let M (v : RareRealLp s) := (hMap v (Lp.memLp v)).2.1.toLp (rareBesselConvolution v)
  have hM (v : RareRealLp s) :
      ⇑(M v) =ᵐ[(volume : Measure (Coordinates 4))] rareBesselConvolution v :=
    (hMap v (Lp.memLp v)).2.1.coeFn_toLp
  let A : RareRealLp s →ₗ[ℝ] RareRealLp q :=
    { toFun := M
      map_add' v w := by
        apply Lp.ext
        have hSum := rareBesselConvolution_congr (Lp.coeFn_add v w)
        filter_upwards [hM (v+w),hM v,hM w,Lp.coeFn_add (M v) (M w),
          (hMap v (Lp.memLp v)).1,(hMap w (Lp.memLp w)).1] with x h₀ h₁ h₂ h₃ hv hw
        change M (v+w) x = (M v+M w) x
        rw [h₀,h₃,Pi.add_apply,h₁,h₂,hSum]
        exact rareBesselConvolution_add_row x hv hw
      map_smul' a v := by
        apply Lp.ext
        have hScale := rareBesselConvolution_congr (Lp.coeFn_smul a v)
        filter_upwards [hM (a • v),hM v,Lp.coeFn_smul a (M v)] with x h₀ h₁ h₂
        change M (a • v) x = (a • M v) x
        rw [h₀,h₂,Pi.smul_apply,smul_eq_mul,h₁,hScale]
        simp only [rareBesselConvolution,Pi.smul_apply,smul_eq_mul]
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun y => by ring) }
  have hNorm (v : RareRealLp s) : ‖A v‖ ≤ C*‖v‖ := by
    change ‖M v‖ ≤ C*‖v‖
    rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (hM v)]
    have hTop : ENNReal.ofReal C*eLpNorm (⇑v) s volume ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp v).eLpNorm_lt_top.ne
    exact (ENNReal.toReal_mono hTop (hMap v (Lp.memLp v)).2.2).trans_eq
      (by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC])
  let J := A.mkContinuous C hNorm
  refine ⟨J,A.mkContinuous_norm_le hC hNorm,?_,fun v => ⟨(hMap v (Lp.memLp v)).1,hM v⟩⟩
  intro v w hVW
  apply (Lp.coeFn_le (J v) (J w)).1
  have hVW' := (Lp.coeFn_le v w).2 hVW
  filter_upwards [hM v,hM w,(hMap v (Lp.memLp v)).1,(hMap w (Lp.memLp w)).1] with x hv hw hVi hWi
  change M v x ≤ M w x
  rw [hv,hw]
  exact integral_mono_ae hVi hWi (hVW'.mono fun y hy => mul_le_mul_of_nonneg_left hy (rareBesselKernel_nonneg _))

theorem rareBesselLp_convolution_add_same
    {p q : ℝ≥0∞} (u : RareRealLp p) (v : RareRealLp q)
    (h : ⇑u =ᵐ[(volume : Measure (Coordinates 4))] ⇑v)
    (h₁ : Coordinates 4 → ℝ) :
    rareBesselConvolution (fun y => h₁ y*u y) =
      rareBesselConvolution (fun y => h₁ y*v y) :=
  rareBesselConvolution_congr (h.mono fun y hy => congrArg (h₁ y * ·) hy)

end FixedMass
