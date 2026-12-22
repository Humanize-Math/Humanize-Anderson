import Critical.PivotJump

/-! One choice of small powers that leaves room for a logarithmic
loss. No threshold depends on the fractional part of the length. -/
noncomputable section
namespace Critical.Tangent.Radii
open Filter Topology
set_option maxHeartbeats 320000

variable {N A B θ C L t x y g : ℝ} {j k : ℕ}


structure Regime (C N θ : ℝ) : Prop where
  size : 64 ≤ N^(1/2:ℝ)
  power : 0 < θ
  short : θ ≤ 1/5000
  ready : Ready C N (N^θ)
  low : 32 ≤ N^θ
  constant : 4*C ≤ N^θ
  upper : 2*Real.exp 1 ≤ N^θ

theorem regime (hc : 0 ≤ C) (hθ : 0 < θ) (hsmall : θ ≤ 1/5000) :
    ∀ᶠ N in atTop, Regime C N θ := by
  have ht := tendsto_rpow_atTop hθ
  have h₀ : Tendsto (fun N : ℝ => (N^θ)^(-3/8:ℝ)) atTop (𝓝 0) := by
    simpa only [neg_div,Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/8)).comp ht
  filter_upwards [Ready.eventually hc,ht.eventually (eventually_ge_atTop (32:ℝ)),
    ht.eventually (eventually_ge_atTop (4*C)),ht.eventually (eventually_ge_atTop (2*Real.exp 1)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).eventually (eventually_ge_atTop 64),
    h₀.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with N hf hl hk hu hn hs
  obtain ⟨B,hB⟩ := hf.exists
  exact ⟨hn,hθ,hsmall,⟨hB.large,by linarith only [hl],hc,hs,hB.absorb,hB.terms⟩,hl,hk,hu⟩

namespace Regime
variable (h : Regime C N θ)
include h

theorem weak (hg : 0 < g) (hq : g^2*N ≤ 64) : g ≤ N^(-1/4:ℝ) := by
  have hn := zero_lt_one.trans_le h.ready.large
  apply (sq_le_sq₀ hg.le (by positivity)).mp
  apply le_of_mul_le_mul_right _ hn
  refine hq.trans (h.size.trans_eq ?_)
  rw [← Real.rpow_mul_natCast hn.le,← Real.rpow_add_one hn.ne']
  norm_num

theorem bounds (p : Fit N A θ) (hi : j < count N A θ) :
    16 ≤ radius N A θ (j+1)/radius N A θ j ∧
    2*C ≤ radius N A θ (j+1)/radius N A θ j ∧
    radius N A θ (j+1)/radius N A θ j ≤ (N^θ)^2 := by
  obtain ⟨hl,hu⟩ := p.ratio hi
  refine ⟨(by linarith only [h.low] : 16 ≤ N^θ/2).trans hl,
    (by linarith only [h.constant] : 2*C ≤ N^θ/2).trans hl,hu.trans ?_⟩
  rw [sq]
  exact mul_le_mul_of_nonneg_right h.upper (zero_le_one.trans h.ready.ratio)

theorem inflate {x : ℝ} (hx : 0 ≤ x) (hb : x ≤ (N^θ)^2) :
    N^(1/5000:ℝ)*x^(1/4:ℝ) ≤ N^(1/2000:ℝ) := by
  have hn := zero_lt_one.trans_le h.ready.large
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hb
    (by norm_num : (0:ℝ) ≤ 1/4)) (by positivity : 0 ≤ N^(1/5000:ℝ))).trans ?_
  rw [← Real.rpow_mul_natCast hn.le,← Real.rpow_mul hn.le,← Real.rpow_add hn]
  exact Real.rpow_le_rpow_of_exponent_le h.ready.large
    (by norm_num;linarith only [h.short])

end Regime
end Critical.Tangent.Radii
