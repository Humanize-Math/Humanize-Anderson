import FixedMass.PhysicalRareScreenedTestSum
import FixedMass.PhysicalRareScreenedTensorMGF

/-! Read all rational combinations on the original full screened
configuration, retaining cross terms between different heat times. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

set_option maxHeartbeats 2300000 in
theorem physicalRareScreened_rational_profile_inputs
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (L ρ : ℕ → ℝ) (hρ : ∀ n, 0 < ρ n) {m δ v₀ : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (U : ∀ n, ScreeningPotentialSection (Ω n))
    (hGap : ∀ n, ∀ᵐ ω ∂(μ n), physicalScreeningGapAt m hm (hρ n) δ ((U n).operator ω))
    (a : ℕ → ℕ → ℝ) (F K : ℕ → ℕ → C(UnitTorus, ℝ))
    (s t : ℕ → ℕ → ℝ) (hs : ∀ i n, 0 ≤ s i n) (ht : ∀ i n, 0 ≤ t i n)
    (D : ℕ → EuclideanRealL2) :
    let V (n : ℕ) := effectivePotential (cutoffGreen m ((ρ n)^2) hm (pow_pos (hρ n) 2)) ∘ (U n).operator
    let X (n : ℕ) (ω : Ω n) (i : ℕ) := a i n*centeredKernelStatistic (μ n)
      (physicalRareScreenedTensorPair (s i n) (t i n) (hs i n) (ht i n) (F i n) (K i n) ∘ V n) ω
    (∀ (A : Finset ℕ) (c : A → ℚ) (θ η : ℝ), 0 < η → ∀ᶠ n in atTop,
      let Z := physicalMixedHeatTensorFunctional (fun i : A ↦ (c i : ℝ)*a i n)
        (fun i ↦ F i n) (fun i ↦ K i n) (fun i ↦ s i n) (fun i ↦ t i n)
        (fun i ↦ hs i n) (fun i ↦ ht i n)
      mgf (centeredKernelStatistic (μ n) (Z ∘ V n)) (μ n) (θ*L n) ≤
        Real.exp ((θ^2*(v₀*‖∑ j : A,(c j : ℝ) • D j‖^2)/2+η)*L n)) →
    (∀ (A : Finset ℕ) (c : A → ℚ) n θ,
      Integrable (fun ω ↦ Real.exp ((θ*L n)*∑ j : A,(c j : ℝ)*X n ω j)) (μ n)) ∧
    (∀ (A : Finset ℕ) (c : A → ℚ) (θ η : ℝ), 0 < η → ∀ᶠ n in atTop,
      mgf (fun ω ↦ ∑ j : A,(c j : ℝ)*X n ω j) (μ n) (θ*L n) ≤
        Real.exp ((θ^2*(v₀*‖∑ j : A,(c j : ℝ) • D j‖^2)/2+η)*L n)) := by
  intro V X hFinite
  have hI (n i : ℕ) : Integrable
      (physicalRareScreenedTensorPair (s i n) (t i n) (hs i n) (ht i n) (F i n) (K i n) ∘ V n) (μ n) := by
    have h := integrable_physicalMixedHeatTensorFunctional_effectivePotential_of_gap hm (hρ n) hδ (U n)
      (hGap n) (fun _ : Unit ↦ 1) (fun _ ↦ F i n) (fun _ ↦ K i n) (fun _ ↦ s i n) (fun _ ↦ t i n)
      (fun _ ↦ hs i n) (fun _ ↦ ht i n)
    simpa only [physicalMixedHeatTensorFunctional_apply,Fintype.sum_unique,one_mul,
      physicalRareScreenedTensorPair,V,Function.comp_def] using h
  let Z (A : Finset ℕ) (c : A → ℚ) (n : ℕ) :=
    physicalMixedHeatTensorFunctional (fun i : A ↦ (c i : ℝ)*a i n)
      (fun i ↦ F i n) (fun i ↦ K i n) (fun i ↦ s i n) (fun i ↦ t i n)
      (fun i ↦ hs i n) (fun i ↦ ht i n)
  have hSum (A : Finset ℕ) (c : A → ℚ) (n : ℕ) (ω : Ω n) :
      (∑ j : A,(c j : ℝ)*X n ω j) = centeredKernelStatistic (μ n) (Z A c n ∘ V n) ω := by
    rw [show Z A c n = physicalMixedHeatTensorFunctional (fun i : A ↦ (c i : ℝ)*a i n)
      (fun i ↦ F i n) (fun i ↦ K i n) (fun i ↦ s i n) (fun i ↦ t i n)
      (fun i ↦ hs i n) (fun i ↦ ht i n) from rfl,
      centered_physicalRareScreenedTensorPair_sum (I := A) (V n) _ _ _ _ _ _ _ (fun j ↦ hI n j) ω]
    simp only [X,mul_assoc]
  constructor
  · intro A c n θ
    have h := integrable_exp_centered_physicalMixedTensor_of_gap hm (hρ n) hδ (U n) (hGap n)
      (fun i : A ↦ (c i : ℝ)*a i n) (fun i ↦ F i n) (fun i ↦ K i n) (fun i ↦ s i n) (fun i ↦ t i n)
      (fun i ↦ hs i n) (fun i ↦ ht i n) (θ*L n)
    refine h.congr (.of_forall fun ω ↦ ?_)
    exact congrArg (fun z : ℝ ↦ Real.exp ((θ*L n)*z)) (hSum A c n ω).symm
  · intro A c θ η hη
    filter_upwards [hFinite A c θ η hη] with n hn
    rw [funext (hSum A c n)]
    exact hn

end FixedMass
