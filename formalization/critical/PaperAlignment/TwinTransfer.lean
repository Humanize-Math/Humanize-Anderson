import PaperAlignment.TwinSix
import PaperAlignment.WaveLossGrowth

/-! Transfer bounded tests of the diagonal, one copy at a time. -/
noncomputable section
namespace Critical.Twin
open PAM4D FixedMass MeasureTheory Readout Waves Filter Topology
open scoped FixedMass
attribute [local instance] Critical.fourier_separable
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 550000

theorem transfer (μ ρ : Law) {f : Fourier → ℝ} {M : ℝ} (hM : 0 < M) (h : Priced f M) :
    |(∫ x, f x ∂(μ : Measure Fourier)) - ∫ x, f x ∂(ρ : Measure Fourier)| ≤
        M * Paper.BL.ld μ ρ := by
  have ht : Paper.BL.Test (fun x => f x / M) := by
    constructor
    · intro x
      rw [abs_div,abs_of_pos hM,div_le_iff₀ hM,one_mul]
      exact h.bound x
    · intro x y
      rw [←sub_div,abs_div,abs_of_pos hM,div_le_iff₀ hM,mul_comm]
      exact h.lip x y
  have hh := Paper.BL.test_le μ ρ ht
  rw [integral_div,integral_div,←sub_div,abs_div,abs_of_pos hM,div_le_iff₀ hM,mul_comm] at hh
  exact hh

theorem diag_transfer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : Ω → Fourier} {U : Ω → ℝ}
    {j k : ℕ} {p : Grid 4} {μ ρ : Law} {M ε : ℝ}
    (hM : 1 ≤ M) (hp : diagPrice j k p ≤ M) (hf : M*Paper.BL.ld μ ρ ≤ ε)
    (hK : Measurable K) (hρ : P.map K = (ρ : Measure Fourier)) (hU : Integrable U P)
    (hread : (∫ x, |diag j k p (K x)-U x| ∂P) ≤ ε) :
    |(∫ x, diag j k p x ∂(μ : Measure Fourier)) - ∫ x, U x ∂P| ≤ 2*ε ∧
    |two (μ : Measure Fourier) (diag j k p)-two P U| ≤ 4*ε := by
  have hM' := zero_lt_one.trans_le hM
  have ht : Priced (diag j k p) M :=
    ⟨fun x => ((diag_priced j k p).bound x).trans hp,
      fun x y => ((diag_priced j k p).lip x y).trans
        (mul_le_mul_of_nonneg_right hp dist_nonneg)⟩
  have hm := (diag_continuous j k p).measurable
  have hd : Integrable (fun x => diag j k p (K x)) P := by
    refine (integrable_const M).mono' (hm.comp hK).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact ht.bound _
  constructor
  · have hh := (transfer μ ρ hM' ht).trans hf
    rw [← hρ,integral_map hK.aemeasurable hm.aestronglyMeasurable] at hh
    rw [two_mul]
    refine (abs_sub_le _ _ _).trans (add_le_add hh ?_)
    rw [←integral_sub hd hU]
    exact abs_integral_le_integral_abs.trans hread
  apply two_comparison hm.aemeasurable hU.aemeasurable
  intro f h
  have ht' : Priced (fun x => f (diag j k p x)) (2*M) := by
    constructor
    · exact fun x => (h.1 _).trans (by linarith)
    · intro x y
      rw [mul_assoc]
      exact (h.2 _ _).trans (mul_le_mul_of_nonneg_left (ht.lip x y) (by norm_num))
  have hh := transfer μ ρ (by positivity) ht'
  have hc : Continuous (fun x => f (diag j k p x)) := h.cont.comp (diag_continuous j k p)
  rw [←hρ,integral_map hK.aemeasurable hc.measurable.aestronglyMeasurable] at hh
  have ha := price_integral (h.integrable (hm.comp hK).aemeasurable)
    (h.integrable hU.aemeasurable) ((hd.sub hU).abs.const_mul 2)
    (fun x => h.2 (diag j k p (K x)) (U x))
  rw [integral_const_mul] at ha
  exact ((abs_sub_le _ _ _).trans (add_le_add hh ha)).trans (by
    simp only [Pi.sub_apply,Function.comp_apply]
    linarith only [hf,hread])

end Critical.Twin
end
