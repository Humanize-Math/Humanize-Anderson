import Critical.TransitArcMeanRule
import Critical.TransitArcLegTiltWindow
import Critical.TransitArcMeanRate
import Critical.TransitArcMeanKernel

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass
set_option maxHeartbeats 230000

variable {ξ δ β B N M A : ℝ}


variable {K α : ℝ}

def MeanLoss (K ξ δ N : ℝ) :=
  ∀ {t σ d : ℝ}, 0 < t → 0 ≤ σ → 0 ≤ d → d ≤ (N^4)⁻¹ →
    2097152*d/t*(N^ξ*(t*σ*N)) + 1048612/t*(N^ξ*(t*σ*K/N)) ≤ N^(-(2*δ))*σ/4

theorem mean_losses (hk : 0 ≤ K) (hu : ξ ≤ 1/4) (hd : δ < 1/200) :
    ∀ᶠ N in atTop, MeanLoss K ξ δ N := by
  have _ := hk
  have he : 0 < 1-ξ-2*δ := by linarith only [hu,hd]
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop (4*(2097152+1048612*K)))]
    with N hn hb t σ d ht hs _ hh
  have hp := zero_lt_one.trans_le hn
  have hm : d*N^2 ≤ 1 := by
    have hu := hh.trans (inv_anti₀ (pow_pos hp 2) (pow_le_pow_right₀ hn (by decide : 2 ≤ 4)))
    exact (le_div_iff₀ (by positivity : 0 < N^2)).mp (by rwa [one_div])
  have hg : N^(-(2*δ)) = N^ξ/N*N^(1-ξ-2*δ) := by
    rw [show N^ξ/N = N^(ξ-1) by rw [Real.rpow_sub hp,Real.rpow_one],
      ← Real.rpow_add hp]
    congr 1
    ring
  rw [hg]
  have h₀ : 4*(2097152*(d*N^2)+1048612*K) ≤ N^(1-ξ-2*δ) := by
    linarith only [hm,hb]
  have h₁ := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ N^ξ/N*σ by positivity)
  exact le_trans (le_of_eq (by field_simp; ring)) ((div_le_div_of_nonneg_right h₁
    (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))

def SignalWindow (β B α ξ δ N : ℝ) : Prop :=
  ∃ D ρ γ K, OuterBase β B D ρ ∧ MeanRule D ρ γ K ∧ 4 ≤ N ∧
    0 < α ∧ 128*α ≤ γ ∧ Real.exp (4*(64*α)) ≤ legLimit ξ N ∧
    FlatWindow (64*α) ξ N ∧ MeanLoss K ξ δ N

theorem signal_windows (hb : 0 < β) (hB : 0 ≤ B)
    (hx : 0 < ξ) (hu : ξ ≤ 1/4) (hd : δ < 1/200) :
    ∃ α₀ > (0:ℝ), ∀ α, 0 < α → α ≤ α₀ →
      ∀ᶠ N in atTop, SignalWindow β B α ξ δ N := by
  obtain ⟨D,ρ,h⟩ := outer_base hb hB
  obtain ⟨γ,K,g⟩ := mean_rule h.pos h.decay
  refine ⟨γ/128,div_pos g.positive (by norm_num),?_⟩
  intro α ha hα
  have ht : Tendsto (legLimit ξ) atTop atTop :=
    tendsto_rpow_atTop (show 0 < ξ/16 by positivity)
  filter_upwards [eventually_ge_atTop (4:ℝ),ht.eventually (eventually_ge_atTop (Real.exp (4*(64*α)))),
    flat_window (by positivity : 0 < 64*α) hx,mean_losses g.pos hu hd] with N hn he hf hg
  exact ⟨D,ρ,γ,K,h,g,hn,ha,by linarith only [hα],he,hf,hg⟩

end Critical.LinearFlow.Meter
