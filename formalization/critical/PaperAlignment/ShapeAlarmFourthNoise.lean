import PaperAlignment.ShapeAlarmFourthModes
import Critical.TangentFourthLeadingNoise

noncomputable section
namespace Critical.TwoLoop.Return.Difference
open PAM4D FixedMass MeasureTheory Modes Filter Topology Set FinitePart
set_option maxHeartbeats 500000
local notation "I" => Grid 4
variable (φ ψ : UnitTorusMollifier) {t : ℝ} {Q : KineticMatrix}
    {ε τ : ℝ}

theorem blend_shifted (ht : t ∈ Icc (0:ℝ) 1)
    (hφ : ModesAt φ ε τ Q 0 1) (hψ : ModesAt ψ ε τ Q 0 1)
    (hρ : ModesAt (blendHalf φ ψ) ε τ Q 0 1) :
    shifted (segment φ ψ t ht) ε τ Q =
      ((1-t)*(1-2*t)) • shifted φ ε τ Q + (t*(2*t-1)) • shifted ψ ε τ Q +
        (4*t*(1-t)) • shifted (blendHalf φ ψ) ε τ Q := by
  funext k
  refine HasSum.tsum_eq ?_
  refine ((((hφ.value k).mul_left ((1-t)*(1-2*t))).add
    ((hψ.value k).mul_left (t*(2*t-1)))).add
      ((hρ.value k).mul_left (4*t*(1-t)))).congr_fun ?_
  intro j
  rw [blend_covariance]
  ring

namespace Fourth

theorem segment_leading_noise :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℝ in atTop, ∀ {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    {M τ : ℝ} {Q : KineticMatrix},
    N ≤ M → 0 < τ → (Real.exp (-M))^2 ≤ τ → matrixCube Q (1/8) →
      matrixCube Q (2/Real.sqrt N) →
      Estimate (shifted (segment φ ψ t ht) (Real.exp (-M)) τ Q) (B*τ) := by
  obtain ⟨A,hA,hφ⟩ := leading_noise φ
  obtain ⟨B,hB,hψ⟩ := leading_noise ψ
  obtain ⟨C,hC,hρ⟩ := leading_noise (blendHalf φ ψ)
  refine ⟨A+B+4*C,by positivity,?_⟩
  filter_upwards [eventual_modes φ,eventual_modes ψ,eventual_modes (blendHalf φ ψ),
    eventually_ge_atTop (0:ℝ)] with N hm hn hr hN t ht M τ Q hl hp hh hQ hQ'
  have he := Real.exp_pos (-M)
  have he' : Real.exp (-M) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hN.trans hl))
  have hu := hφ he he' hp hh hQ (hm hl hp hQ')
  have hv := hψ he he' hp hh hQ (hn hl hp hQ')
  have hw := hρ he he' hp hh hQ (hr hl hp hQ')
  rw [blend_shifted φ ψ ht (hm hl hp hQ') (hn hl hp hQ') (hr hl hp hQ')]
  refine (((hu.scale ((1-t)*(1-2*t))).add (hv.scale (t*(2*t-1)))).add
    (hw.scale (4*t*(1-t)))).weaken ?_
  have h₀ : |1-t| ≤ 1 := abs_le.mpr (by constructor <;> linarith only [ht.1,ht.2])
  have h₁ : |1-2*t| ≤ 1 := abs_le.mpr (by constructor <;> linarith only [ht.1,ht.2])
  have h₂ : |t| ≤ 1 := (abs_of_nonneg ht.1).trans_le ht.2
  have h₃ : |2*t-1| ≤ 1 := (abs_sub_comm _ _).trans_le h₁
  rw [add_mul,add_mul,mul_assoc (4:ℝ) C τ]
  refine add_le_add (add_le_add (mul_le_of_le_one_left (by positivity) ?_)
    (mul_le_of_le_one_left (by positivity) ?_)) (mul_le_mul_of_nonneg_right ?_ (by positivity))
  · rw [abs_mul]
    exact mul_le_one₀ h₀ (abs_nonneg _) h₁
  · rw [abs_mul]
    exact mul_le_one₀ h₂ (abs_nonneg _) h₃
  · rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    exact (mul_le_of_le_one_right (by positivity) h₀).trans (mul_le_of_le_one_right (by norm_num) h₂)

end Fourth
end Critical.TwoLoop.Return.Difference
end
