import PaperAlignment.WaveCompare

/-! Scale by scale transfer of finite measurements to a limiting law.
At fixed k the reciprocal and matrix entries can depend on the terminal
index. No convergence of those entries is required. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000

attribute [local instance] Critical.fourier_separable

structure Bounds where
  B : ℝ
  V : ℝ
  R : ℝ
  δ : ℝ
  η : ℝ
  hB : 1 ≤ B
  hR : 0 ≤ R
  hδ : 0 < δ
  hη : 0 < η

namespace Bounds

variable (s : Bounds) (j k : ℕ) (t : ℝ)

def slow := (scale k) ^ (-s.δ) + (scale k) ^ (-s.η)
def price := 2*(2*Real.pi^2)*s.B*s.R + 8*(2*Real.pi^2)*s.B^2*|s.V| + s.R

structure Test (μ : Law) : Prop where
  witness : ∃ (ρ : Law) (b q C : ℝ),
    0 < b ∧ 1 ≤ (s.B*scale k)*b ∧ 1 ≤ 2*Real.pi^2*q/b ∧
    (∫ x, |density j k x-q| ∂(ρ : Measure Fourier)) ≤ s.R/(scale k)^2 ∧
    (∫ x, |variance j k x-b| ∂(ρ : Measure Fourier)) ≤ s.V/(scale k)^3 ∧
    |clock (2*Real.pi^2*q/b)-2*Single.beta j*scale k-t| ≤ s.R*s.slow k ∧
    1 ≤ C ∧ (∀ x y, |loss j k t x-loss j k t y| ≤ C * dist x y) ∧
    C * Paper.BL.ld μ ρ ≤ s.R/scale k

theorem finite {μ : Law} (h : s.Test j k t μ) :
    Single.clipped μ (theta j k) t ≤
      (s.price+s.R)*((scale k)⁻¹ + s.slow k) := by
  obtain ⟨ρ,b,q,C,hb,hb',hy,hq,hv,he,hC,hl,hld⟩ := h.witness
  have hn : 1 ≤ scale k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
  have hn' := zero_lt_one.trans_le hn
  have hB := zero_lt_one.trans_le s.hB
  have hr := s.hR
  have hs : 0 ≤ s.slow k := by unfold slow; positivity
  have hx := expectation ρ j k t (one_le_mul_of_one_le_of_one_le s.hB hn) hb hb' hy
  have hv' := hv.trans (div_le_div_of_nonneg_right (le_abs_self s.V) (by positivity))
  refine (comparison μ ρ hC hl).trans ((add_le_add (hx.trans
    (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hq (by positivity))
      (mul_le_mul_of_nonneg_left hv' (by positivity))) he)) hld).trans ?_)
  calc
    _ = s.price * (scale k)⁻¹ + s.R * s.slow k := by
      unfold price
      field_simp
      ring
    _ ≤ _ := by
      have hp : 0 ≤ s.price := by unfold price; positivity
      rw [mul_add]
      gcongr <;> linarith

theorem rate {μ : Law} (h : ∀ᶠ k in atTop, ∃ seq : ℕ → Law,
    Tendsto seq atTop (𝓝 μ) ∧ ∀ᶠ n in atTop, s.Test j k t (seq n)) :
    Single.ThetaRate μ (theta j) t := by
  refine ⟨s.price+s.R,s.δ,s.η,s.hδ,s.hη,?_⟩
  filter_upwards [h] with k hk
  obtain ⟨seq,hseq,hf⟩ := hk
  rw [add_assoc]
  exact le_of_tendsto (loss_weak hseq j k t) (hf.mono fun _ h' => s.finite j k t h')

end Bounds
end Critical.Waves
