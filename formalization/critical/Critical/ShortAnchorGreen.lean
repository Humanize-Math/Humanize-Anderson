import Critical.ShortFeatureTests
import Critical.ShortVector

/-! Evaluation of separable real tests on the positive Green measure.
In particular its total mass is at most one, and it is invariant under
simultaneous translation of its two coordinates. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

local notation "d₀" => y.random hw h₁ z
local notation "e₀" => y.heated hw h₁ z
local notation "μ₀" => (normalProduct P : Measure (Ω × ℝ))
local notation "ν₀" => (volume : Measure UnitTorus)
local notation "r₀" => y.rawDensity hw h₁ z (μ₀)
local notation "f₀" => preProfile hw h₁ z

namespace Green
variable {f g : UnitTorus → ℝ} {F G : Ends → ℝ}

def factor (F : Ends → ℝ) :=
  ∃ (f g : UnitTorus → ℝ), Continuous f ∧ Continuous g ∧
    ∀ x : Ends, F x = f x.1*g x.2

theorem factor.prod (h₁ : factor F) (h₂ : factor G) :
    factor (fun x => F x * G x) := by
  obtain ⟨f,g,hf,hg,h⟩ := h₁
  obtain ⟨f',g',hf',hg',h'⟩ := h₂
  exact ⟨_,_,hf.mul hf',hg.mul hg',fun p => by simp only [h,h',Pi.mul_apply]; ring⟩

theorem factor.cont (h : factor F) : Continuous F := by
  obtain ⟨f,g,hf,hg,h⟩ := h
  exact (hf.comp continuous_fst |>.mul (hg.comp continuous_snd)).congr (fun p => (h p).symm)

theorem action (hf : Continuous f) (hg : Continuous g) (u v : UnitTorusL2)
    (hu : ∀ᵐ x ∂ν₀, u x = (f x:ℂ)) (hv : ∀ᵐ x ∂ν₀, v x = (g x:ℂ)) :
    (⟪u,K w z v⟫_ℂ).re = ∫ p, f p.1*g p.2 ∂green hw z := by
  letI := finite_green hw z
  let f' : C(UnitTorus,ℂ) := ⟨fun x => f x,Complex.continuous_ofReal.comp hf⟩
  let g' : C(UnitTorus,ℂ) := ⟨fun x => g x,Complex.continuous_ofReal.comp hg⟩
  have hi : Continuous (fun p : Ends => conj (f' p.1)*g' p.2) := 
    (Complex.continuous_conj.comp (f'.continuous.comp continuous_fst)).mul (g'.continuous.comp continuous_snd)
  rw [(green_measure hw z).choose_spec.2 f' g' u v hu hv]
  refine (integral_re (hi.integrable_of_hasCompactSupport (μ := green hw z)
      (HasCompactSupport.of_compactSpace _))).symm.trans ?_
  exact integral_congr_ae (.of_forall fun p => by
    change (conj (f p.1:ℂ)*(g p.2:ℂ)).re = _
    rw [Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re])

theorem mass : (green hw z).real Set.univ ≤ 1 := by
  let f : C(UnitTorus,ℂ) := 1
  let u := ContinuousMap.toLp 2 ν₀ ℂ f
  have hu : ∀ᵐ x ∂ν₀, u x = ((1:ℝ):ℂ) := by
    simpa only [Complex.ofReal_one] using
      (ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) ν₀ f)
  have he : ‖u‖ ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [← spatial_sq]
    refine le_trans (le_of_eq (integral_congr_ae (g := fun _ => (1:ℝ)) ?_)) (by simp)
    filter_upwards [hu] with x hx
    simp [hx]
  have hi := action hw z (f := fun _ => 1) (g := fun _ => 1)
    continuous_const continuous_const u u hu hu
  simp only [one_mul,integral_const,smul_eq_mul,mul_one] at hi
  rw [← hi]
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  exact mul_le_one₀ he (norm_nonneg _) (((K w z).le_opNorm _).trans
    (mul_le_one₀ (green_norm hw z) (norm_nonneg _) he))

include hw in
private theorem shift_K (a : UnitTorus) (u : UnitTorusL2) :
    K w z (torusTranslationIsometry a u) = torusTranslationIsometry a (K w z u) := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [Stay.repr_shift,K_repr hw,K_repr hw,Stay.repr_shift,mul_assoc]

private theorem translated (a : UnitTorus) {u : UnitTorusL2}
    (hu : ∀ᵐ x ∂ν₀, u x = (f x:ℂ)) :
    ∀ᵐ x ∂ν₀, torusTranslationIsometry a u x = (f (x-a):ℂ) := by
  have hp : MeasurePreserving (fun x : UnitTorus => x-a) ν₀ ν₀ := by
    simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
      measurePreserving_add_right ν₀ (-a)
  filter_upwards [hp.quasiMeasurePreserving.ae hu,torusTranslationIsometry_coe a u] with x hx ht
  exact ht.trans hx

theorem shift (h : factor F) (a : UnitTorus) :
    (∫ p, F (p.1-a,p.2-a) ∂green hw z) = ∫ p, F p ∂green hw z := by
  obtain ⟨f,g,hf,hg,h⟩ := h
  let f' : C(UnitTorus,ℂ) := ⟨fun x => f x,Complex.continuous_ofReal.comp hf⟩
  let g' : C(UnitTorus,ℂ) := ⟨fun x => g x,Complex.continuous_ofReal.comp hg⟩
  let u := ContinuousMap.toLp 2 ν₀ ℂ f'
  let v := ContinuousMap.toLp 2 ν₀ ℂ g'
  have hu : ∀ᵐ x ∂ν₀, u x = (f x:ℂ) := ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) ν₀ f'
  have hv : ∀ᵐ x ∂ν₀, v x = (g x:ℂ) := ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) ν₀ g'
  simp only [h]
  have hh := action hw z (f := fun x => f (x-a)) (g := fun x => g (x-a))
    (hf.comp (continuous_id.sub continuous_const)) (hg.comp (continuous_id.sub continuous_const))
    _ _ (translated a hu) (translated a hv)
  rw [shift_K hw,(torusTranslationIsometry a).inner_map_map] at hh
  exact hh.symm.trans (action hw z hf hg _ _ hu hv)

end Green
end Critical.ShortTest.ShortAt
