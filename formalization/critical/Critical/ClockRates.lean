import Critical.ClockBulk
import Critical.ClockStart
import Critical.ClockMicro
import Critical.ClockPowers

/-!
§9. A common threshold for the integration and lower endpoint
estimates. The observed constants K and the larger coefficient D
used to pay for the physical variance can be chosen independently.
-/
noncomputable section
namespace Critical.TwoLoop
open Filter Topology
set_option maxHeartbeats 450000

structure RangeOK (K D N δ : ℝ) : Prop where
  large : 1 ≤ N
  root : D ≤ Real.sqrt N
  small : D * N^(-δ) ≤ 1/8
  square : 3*(K*(K/N))^2 ≤ K*N^(-δ)/N/2
  power : K*(K/N)^(5/4:ℝ) ≤ K*N^(-δ)/N/2
  bounds : ∀ p : Endpoint, p.Micro D N δ →
    p.q*(1+p.U^2) ≤ D*N^(-δ) ∧ 1/2 ≤ 1+p.q*p.U

namespace RangeOK
variable {K D N δ : ℝ}

theorem eventually (hK : 1 ≤ K) (hD : K ≤ D) (hδ : 0 < δ) (hu : δ < 1/4) :
    ∀ᶠ N in atTop, RangeOK K D N δ := by
  have ht := (tendsto_rpow_neg_atTop hδ).const_mul D
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (D^2),
    ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8)),
    Run.eventual_powers hK hu,
    Endpoint.Micro.bounds (hK.trans hD) hδ (by linarith only [hu])]
    with N hn hs h₁ h₂ hb
  exact ⟨hn,Real.le_sqrt_of_sq_le hs,h₁,h₂.1,h₂.2,hb⟩

theorem replace (h : RangeOK K D N δ) (hK : 1 ≤ K) (hD : K ≤ D)
    {p : Endpoint} (hl : p.L ≤ 4*N) (hq : p.q ≤ D/N) (hd : p.D ≤ D) (hi : 1/p.D ≤ D)
    (ht : p.run.time 0 + p.L ≤ K*Real.log N) (ha : |p.A| ≤ K)
    (he : |p.e| ≤ K*N^(-δ))
    (hm : |p.run.value 0 - (1/(p.D*p.b₀)+1/8)| ≤ K*N^(-δ))
    (ho : p.run.Observations K N δ) :
    ∃ z : Endpoint, z.run = p.run ∧ z.D = p.D ∧ z.A = p.A ∧ z.L = p.L ∧ z.q = p.q ∧
      z.penalty ≤ Endpoint.charge D*N^(-δ) := by
  have hn := zero_lt_one.trans_le h.large
  have hn' := Real.rpow_nonneg hn.le (-δ)
  have hc := mul_le_mul_of_nonneg_right hD hn'
  have hu : p.Micro D N δ := ⟨hq,ht.trans
    (mul_le_mul_of_nonneg_right hD (Real.log_nonneg h.large)),ha.trans hD,hd,he.trans hc,hi⟩
  obtain ⟨hv,hs⟩ := h.bounds p hu
  have hstart : p.Start D (N^(-δ)) := ⟨hd,hi,hv,hs,hu.error,hm.trans hc⟩
  have hr : p.run.time p.run.n - p.run.time 0 ≤ 4*N := by
    linarith only [hl,p.microscopic,p.macroscopic]
  exact hstart.price h.small ((ho.estimate hK hn hr h.square h.power).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by norm_num)) hn'))

end RangeOK
end Critical.TwoLoop
