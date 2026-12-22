import Critical.TransitPairing
import Critical.TransitPacking

noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Collar
open scoped FixedMass ComplexConjugate InnerProductSpace Topology ContinuousMap
local instance transitEndBillInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000
local notation "ν₀" => (volume : Measure UnitTorus)


variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {F : Z → ℝ} {a b d : ℝ} {m : ℕ}

def EndBill (μ : Measure Z) (F : Z → ℝ) (d : ℝ) : Prop :=
  ∃ h : Z → ℝ, Integrable h μ ∧ (∀ᵐ z ∂μ, |F z| ≤ h z) ∧ (∫ z, h z ∂μ) ≤ d

namespace EndBill

omit [IsProbabilityMeasure μ] in
theorem mono (h : EndBill μ F a) (ha : a ≤ b) : EndBill μ F b := by
  obtain ⟨f,hf,hs,hh⟩ := h
  exact ⟨f,hf,hs,hh.trans ha⟩

theorem split {E : Set Z} (hd : μ.real E ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ z ∉ E, |F z| ≤ a) (hg : ∀ z, |F z| ≤ b) : EndBill μ F (a+d*b) := by
  let G := toMeasurable μ E
  let f := G.indicator (fun _ => b)
  have he : MeasurableSet G := measurableSet_toMeasurable μ E
  have hf : Integrable f μ := (integrable_const b).indicator he
  refine ⟨_,(integrable_const a).add hf,.of_forall ?_,?_⟩
  · intro z
    change |F z| ≤ a + G.indicator (fun _ => b) z
    by_cases hz : z ∈ G
    · rw [indicator_of_mem hz]
      exact (hg z).trans (le_add_of_nonneg_left ha)
    rw [indicator_of_not_mem hz,add_zero]
    exact h z (fun he' => hz (subset_toMeasurable μ E he'))
  · rw [integral_add' (integrable_const _) hf,integral_const,measureReal_univ_eq_one,one_smul]
    unfold f
    rw [integral_indicator_const _ he,smul_eq_mul]
    have hm : μ.real G = μ.real E := by unfold G Measure.real; rw [measure_toMeasurable]
    rw [hm]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hd hb)

omit [IsProbabilityMeasure μ] in
theorem sum {g : ℕ → Z → ℝ} {s : Finset ℕ}
    (he : ∀ z, F z = ∑ k ∈ s, g k z)
    (h : ∀ k ∈ s, EndBill μ (g k) d) :
    |∫ z, F z ∂μ| ≤ (s.card:ℝ)*d := by
  classical
  choose! f hf ha hb using h
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_finset_sum s hf) ?_).trans ?_
  · filter_upwards [ae_all_iff.mpr (fun k => ae_all_iff.mpr (ha k))] with z hz
    rw [Real.norm_eq_abs,he]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => hz k hk)
  rw [integral_finset_sum _ hf]
  exact (Finset.sum_le_sum hb).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])

end EndBill

end Critical.Shield.Method
