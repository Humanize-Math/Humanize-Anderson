import Critical.Escape
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
Appendix T, one ball per summand. The exceptional set is attached to
one local summand and may differ between summands.
-/
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal
namespace Critical

variable {Ω : Type*} [m₀ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {E : Set Ω} {Y q : Ω → ℝ} {p δ ε : ℝ}

/-- Cauchy–Schwarz on the exceptional inputs of a single ball. -/
private theorem exceptional_integral {A : Set Ω}
    (hy : ∀ᵐ x ∂P, 0 ≤ Y x) (hi : Integrable (fun x => Y x ^ p) P)
    (hj : Integrable (fun x => Y x ^ (2*p)) P) (hr : P.real A ≤ ε) :
    (∫ x in A, Y x ^ p ∂P) ≤
      ε ^ (1 / (2:ℝ)) * (∫ x, Y x ^ (2*p) ∂P) ^ (1 / (2:ℝ)) := by
  have h0 : 0 ≤ᵐ[P.restrict A] (fun x => Y x ^ p) :=
    ae_restrict_of_ae (hy.mono fun _ h => Real.rpow_nonneg h _)
  have he : (fun x => (Y x ^ p) ^ (2 : ℝ)) =ᵐ[P.restrict A] (fun x => Y x ^ (2*p)) := by
    filter_upwards [ae_restrict_of_ae hy] with x hx
    rw [← Real.rpow_mul hx, mul_comm p]
  have hh : MemLp (fun x => Y x ^ p) (ENNReal.ofReal 2) (P.restrict A) := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    apply (memLp_two_iff_integrable_sq hi.aestronglyMeasurable.restrict).mpr
    simp only [Real.rpow_two] at he
    exact hj.integrableOn.congr he.symm
  have hs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (show 0 ≤ᵐ[P.restrict A] (fun _ => (1:ℝ)) from .of_forall fun _ => zero_le_one)
    h0 (memLp_const _) hh
  simp only [one_mul, Real.one_rpow, integral_const, measureReal_restrict_apply_univ, smul_eq_mul,
    mul_one] at hs
  rw [integral_congr_ae he] at hs
  have hnn : 0 ≤ᵐ[P] (fun x => Y x ^ (2*p)) :=
    hy.mono fun _ h => Real.rpow_nonneg h _
  have hnl := integral_nonneg_of_ae (ae_restrict_of_ae (s := A) hnn)
  exact hs.trans (mul_le_mul (Real.rpow_le_rpow measureReal_nonneg hr (by norm_num))
    (Real.rpow_le_rpow hnl (setIntegral_le_integral hj hnn) (by norm_num))
    (Real.rpow_nonneg hnl _) (Real.rpow_nonneg (measureReal_nonneg.trans hr) _))

/-- The conditional probability q is used only through its weighted
integral identity and the exceptional-probability bound. -/
theorem rare_ball (hp : 2 ≤ p) (hδ : 0 ≤ δ)
    (hy : ∀ᵐ x ∂P, 0 ≤ Y x) (hi : Integrable (fun x => Y x ^ p) P)
    (hj : Integrable (fun x => Y x ^ (2*p)) P) (hq : Measurable q)
    (hb : ∀ᵐ x ∂P, q x ∈ Icc (0:ℝ) 1)
    (he : (∫ x, (E.indicator Y x)^p ∂P) = ∫ x, q x * Y x^p ∂P)
    (hr : P.real {x | δ < q x} ≤ ε) :
    (∫ x, (E.indicator Y x)^p ∂P)^(1/p) ≤ δ^(1/p)*(∫ x, Y x^p ∂P)^(1/p) +
      ε^(1/(2*p))*(∫ x, Y x^(2*p) ∂P)^(1/(2*p)) := by
  let A := {x | δ < q x}
  have hm : MeasurableSet A := measurableSet_lt measurable_const hq
  have h0 : 0 ≤ᵐ[P] (fun x => Y x^p) := hy.mono fun _ h => Real.rpow_nonneg h _
  have h1 : 0 ≤ᵐ[P] (fun x => Y x^(2*p)) := hy.mono fun _ h => Real.rpow_nonneg h _
  have hx : Integrable (fun x => q x * Y x^p) P := by
    refine hi.mono (hq.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    filter_upwards [hb] with x h
    rw [norm_mul, Real.norm_of_nonneg h.1]
    exact mul_le_of_le_one_left (norm_nonneg _) h.2
  have hu : (∫ x, q x * Y x^p ∂P) ≤
      ∫ x, δ * Y x^p + A.indicator (fun z => Y z^p) x ∂P := by
    apply integral_mono_ae hx ((hi.const_mul δ).add (hi.indicator hm))
    filter_upwards [hb,h0] with x h hx
    change 0 ≤ Y x ^ p at hx
    by_cases ha : x ∈ A
    · rw [Pi.add_apply, indicator_of_mem ha]
      exact (mul_le_of_le_one_left hx h.2).trans (le_add_of_nonneg_left (mul_nonneg hδ hx))
    · rw [Pi.add_apply, indicator_of_not_mem ha, add_zero]
      exact mul_le_mul_of_nonneg_right (le_of_not_gt ha) hx
  rw [integral_add (hi.const_mul δ) (hi.indicator hm), integral_const_mul, integral_indicator hm] at hu
  have hl := hu.trans (add_le_add le_rfl (exceptional_integral hy hi hj hr))
  have hn : 0 ≤ ∫ x, q x * Y x^p ∂P :=
    integral_nonneg_of_ae ((hb.and h0).mono fun _ h => mul_nonneg h.1.1 h.2)
  have hn0 := integral_nonneg_of_ae h0
  have hn1 := integral_nonneg_of_ae h1
  have hε := measureReal_nonneg.trans hr
  have hp0 : 0 < p := by linarith
  have hpow : 0 ≤ 1 / p := by positivity
  rw [he]
  refine (Real.rpow_le_rpow hn hl hpow).trans ?_
  refine (Real.rpow_add_le_add_rpow (mul_nonneg hδ hn0)
    (mul_nonneg (Real.rpow_nonneg hε _) (Real.rpow_nonneg hn1 _)) hpow
      ((div_le_iff₀ hp0).mpr (by linarith))).trans_eq ?_
  rw [Real.mul_rpow hδ hn0, Real.mul_rpow (Real.rpow_nonneg hε _) (Real.rpow_nonneg hn1 _),
    ← Real.rpow_mul hε, ← Real.rpow_mul hn1, show 1/(2:ℝ)*(1/p) = 1/(2*p) by ring]

/-- Specialization to the actual conditional probability on the local
sigma-algebra. No integral identity is needed as an assumption here. -/
theorem rare_ball_condExp {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    (hE : MeasurableSet[m₀] E) (hp : 2 ≤ p) (hδ : 0 ≤ δ)
    (hy : ∀ᵐ x ∂P, 0 ≤ Y x) (hY : Measurable[m] Y)
    (hi : Integrable (fun x => Y x ^ p) P) (hj : Integrable (fun x => Y x ^ (2*p)) P)
    (hr : P.real {x | δ < (P[E.indicator (fun _ => (1:ℝ)) | m]) x} ≤ ε) :
    (∫ x, (E.indicator Y x)^p ∂P)^(1/p) ≤ δ^(1/p)*(∫ x, Y x^p ∂P)^(1/p) +
      ε^(1/(2*p))*(∫ x, Y x^(2*p) ∂P)^(1/(2*p)) := by
  letI : MeasurableSpace Ω := m₀
  let f := E.indicator (fun _ => (1:ℝ))
  let g := fun x => Y x^p
  have hf : Integrable f P := (integrable_const _).indicator hE
  have h0 : 0 ≤ᵐ[P] f := .of_forall fun x => by
    by_cases h : x ∈ E <;> simp [f,h]
  have h1 : f ≤ᵐ[P] (fun _ => (1:ℝ)) := .of_forall fun x => by
    by_cases h : x ∈ E <;> simp [f,h]
  have hfg : Integrable (f*g) P := by
    have he : f*g = E.indicator g := by
      funext x
      by_cases h : x ∈ E <;> simp [f,h]
    rw [he]
    exact hi.indicator hE
  have hme : Measurable[m₀] (P[f|m]) :=
    (stronglyMeasurable_condExp.mono hm).measurable
  refine rare_ball hp hδ hy hi hj hme ?_ ?_ hr
  · have hu := condExp_mono (m := m) hf (integrable_const _) h1
    rw [condExp_const hm] at hu
    exact ((condExp_nonneg (m := m) h0).and hu).mono fun _ h => h
  · have he : (fun x => (E.indicator Y x)^p) = f*g := by
      have hn : p ≠ 0 := by linarith
      funext x
      by_cases h : x ∈ E <;> simp [f,g,h,Real.zero_rpow hn]
    have hg : StronglyMeasurable[m] g := (hY.pow_const p).stronglyMeasurable
    rw [he, ← integral_condExp (μ := P) (f := f*g) hm]
    exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_right hg hfg hf)

end Critical
