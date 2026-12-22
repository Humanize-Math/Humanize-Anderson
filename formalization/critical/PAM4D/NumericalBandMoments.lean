import PAM4D.NumericalBandCoefficient

/-! Centering, finite product moments and reference-coupling rescaling for physical band tests. -/

open Filter Function MeasureTheory Finset
open scoped BigOperators Classical ContinuousMap

noncomputable section
namespace PAM4D

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {L : ℝ} [Fact (0 < L)]
local notation "T" => PAMTorus L

theorem numericalActualBandCoefficient_integral_eq_zero (A : Ω → C(T,ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P) (N j : ℕ) (hj : 0 < j) (hjN : j ≤ N)
    (g : ℝ) {u m : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (hmu : 0 < (m*u).re)
    {S : Finset (Grid 4)} (w : ↥S × ↥S → ℂ) :
    (∫ ω, numericalActualBandCoefficient A hAM hMom N j g m w ω ∂P) = 0 := by
  let C (x : ↥S × ↥S) (ω : Ω) := numericalActualBandMode A hAM hMom N j g m x.1.1 x.2.1 ω
  have hI (x : ↥S × ↥S) : Integrable (C x) P := momentEnveloped_integrable hMom
    (numericalActualBandMode_envelope A hAM hMom N j hj hjN g hu huRe hmu x.1.1 x.2.1)
  have hW (x : ↥S × ↥S) : Integrable (fun ω => w x*(C x ω-∫ η, C x η ∂P)) P :=
    ((hI x).sub (integrable_const _)).const_mul _
  change (∫ ω, ((L⁻¹^4:ℝ):ℂ)*∑ x, w x*(C x ω-∫ η, C x η ∂P) ∂P) = 0
  rw [integral_const_mul,integral_finset_sum _ (fun x _ => hW x)]
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro x _
  rw [integral_const_mul]
  have hSub := integral_sub (hI x) (integrable_const (∫ η, C x η ∂P))
  simp only [Pi.sub_apply] at hSub
  rw [hSub,integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul,sub_self,mul_zero]

theorem numericalActualBandCoefficient_cumulant_rescale {V : Type*} [Fintype V] (A : Ω → C(T,ℂ))
    (hAM : StronglyMeasurable A) (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P) (N : ℕ)
    (n : V → ℕ) (g v : ℝ) (m : V → ℂ) {S : Finset (Grid 4)} (w : V → (↥S × ↥S) → ℂ) :
    uvOrderedCumulant P (fun i => numericalActualBandCoefficient A hAM hMom N (n i) (v*g) (m i) (w i)) =
      (v:ℂ)^(∑ i, n i)*uvOrderedCumulant P (fun i => numericalActualBandCoefficient A hAM hMom N (n i) g (m i) (w i)) := by
  have hEq : (fun i => numericalActualBandCoefficient A hAM hMom N (n i) (v*g) (m i) (w i)) =
      fun i ω => (v:ℂ)^(n i)*numericalActualBandCoefficient A hAM hMom N (n i) g (m i) (w i) ω :=
    funext fun i => funext (numericalActualBandCoefficient_rescale A hAM hMom N (n i) g v (m i) (w i))
  rw [hEq,uvOrderedCumulant_mul_slots,Finset.prod_pow_eq_pow_sum]

theorem uvOrderedCumulant_congr_all_ae {V : Type*} [Fintype V] (F G : V → Ω → ℂ)
    (hFG : ∀ i, F i =ᵐ[P] G i) : uvOrderedCumulant P F = uvOrderedCumulant P G := by
  have h : ∀ᵐ ω ∂P, ∀ i, F i ω = G i ω := ae_all_iff.mpr hFG
  unfold uvOrderedCumulant
  apply sum_congr rfl
  intro p _
  congr 1
  apply prod_congr rfl
  intro b _
  exact integral_congr_ae (h.mono fun ω hω => prod_congr rfl fun v _ => hω v.1)

theorem numericalActualBandCoefficient_re_pow_integrable (A : Ω → C(T,ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P) (N j : ℕ) (hj : 0 < j) (hjN : j ≤ N)
    (g : ℝ) {u m : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (hmu : 0 < (m*u).re)
    {S : Finset (Grid 4)} (w : ↥S × ↥S → ℂ) (d : ℕ) :
    Integrable (fun ω => (numericalActualBandCoefficient A hAM hMom N j g m w ω).re^d) P := by
  obtain ⟨hMeas,C,hC,r,hBound⟩ := numericalActualBandCoefficient_envelope A hAM hMom N j hj hjN g hu huRe hmu w
  refine ((hMom (r*d)).const_mul (C^d)).mono' ((Complex.continuous_re.measurable.comp hMeas).pow_const d).aestronglyMeasurable
    (.of_forall fun ω => ?_)
  rw [norm_pow,Real.norm_eq_abs,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans (hBound ω)) d

theorem numericalActualBandCoefficient_re_integral_eq_zero (A : Ω → C(T,ℂ)) (hAM : StronglyMeasurable A)
    (hMom : ∀ d : ℕ, Integrable (fun ω => (1+‖A ω‖)^d) P) (N j : ℕ) (hj : 0 < j) (hjN : j ≤ N)
    (g : ℝ) {u m : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (hmu : 0 < (m*u).re)
    {S : Finset (Grid 4)} (w : ↥S × ↥S → ℂ) :
    (∫ ω, (numericalActualBandCoefficient A hAM hMom N j g m w ω).re ∂P) = 0 := by
  have hI := momentEnveloped_integrable hMom (numericalActualBandCoefficient_envelope A hAM hMom N j hj hjN g hu huRe hmu w)
  change (∫ ω, Complex.reCLM (numericalActualBandCoefficient A hAM hMom N j g m w ω) ∂P) = 0
  rw [Complex.reCLM.integral_comp_comm hI,numericalActualBandCoefficient_integral_eq_zero A hAM hMom N j hj hjN g hu huRe hmu w,
    map_zero]

end PAM4D
