import Critical.SpatialRestartTiltSpeedAt
import PaperAlignment.CommonSafeHeat

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 550000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℕ → ℝ → Channels Ω}
variable {K N σ d e r s u : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)
open LinearFlow.Meter (metricSymbol)
open Warm (leg shade shade_pos)
local notation "I" => Grid 4
local notation "H" => Origin.root N
variable {k i j l : I}

namespace Tilt
open Ordered (tiers)
variable {m w : I}

theorem safe_edge_move (hn : Wide N) (hs : 0 ≤ σ) (hl : ‖L‖ ≤ 1)
    (ha : NearHeat a (4/(H)^50)) (ht : u-t ≤ H) (hr : r ≤ t)
    (h : MeanSlice μ V N σ r u t L) (hg : Smooth μ V (radiusTime t) N σ) (k : I) :
    ‖edge μ V a t σ L k - edge μ V a t σ L 0‖ ≤
      120*((H)^15*σ)*(radiusTime t*frequency k) := by
  let s := radiusTime t
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have he := pow_le_pow_right₀ hh (by decide : 14 ≤ 15)
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hp : 0 < s := pos _
  have hx := (lag_le hn hr).trans (mul_le_mul_of_nonneg_left he (by norm_num))
  have h₀ := lag_price hn hs ht h 0
  simp only [symbol_nil,Complex.ofReal_zero,mul_zero,add_zero,shade_nil,one_pow,one_mul] at h₀
  by_cases hk : s*frequency k ≤ 1
  · have hb := hg.mean k hk
    have hu := mul_le_mul_of_nonneg_right (coeff_change a t k) (norm_nonneg (Feed.B μ V 0))
    have hw := mul_le_mul_of_nonneg_right (heat_linear a t k)
      (norm_nonneg (Feed.B μ V k - Feed.B μ V 0))
    have hy := mul_le_mul_of_nonneg_right (h₀.trans
      (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2*σ)))
      (mul_nonneg hp.le hf)
    let T := coeff a t k*(Feed.B μ V k-Feed.B μ V 0)
    let Z := (coeff a t k-coeff a t 0)*Feed.B μ V 0
    rw [show edge μ V a t σ L k - edge μ V a t σ L 0 = 2*(T+Z)+blade s σ L k by
      unfold edge bee T Z s;rw [blade_nil];ring]
    refine (norm_add_le _ _).trans (le_trans (add_le_add le_rfl (blade_small hs hp hl k)) ?_)
    rw [norm_mul,Complex.norm_ofNat]
    refine (add_le_add (mul_le_mul_of_nonneg_left (norm_add_le T Z) zero_le_two) le_rfl).trans ?_
    unfold T Z s
    rw [norm_mul,norm_mul]
    unfold s at hy
    linarith only [hu,hw,hy,hb,mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=15) hh)
      (mul_nonneg hs (mul_nonneg (pos t).le hf))]
  have hb (j : I) := (safe_beam_price hn hs hl ha ht h j).2
  refine (norm_sub_le _ _).trans ((add_le_add (hb _) (hb _)).trans ?_)
  refine le_trans ?_ (le_mul_of_one_le_right
    (by have := zero_le_one.trans hh;positivity) (le_of_not_ge hk))
  linarith only [mul_le_mul_of_nonneg_left hx hs,
    mul_nonneg (pow_nonneg (zero_le_one.trans hh) 15) hs]

theorem safe_vertical (hn : Wide N) (hs : 0 ≤ σ) (hl : ‖L‖ ≤ 1) (ha : NearHeat a (4/(H)^50))
    (h : MeanSlice μ V N σ r u t L) (hg : Smooth μ V (radiusTime t) N σ)
    (ht : u-t ≤ H) (hr : r ≤ t) (hu : t ≤ u)
    {x y z : ℂ}
    (hx : shade (radiusTime t) k * ‖x‖ ≤ 1/(H)^99)
    (hy : shade (radiusTime t) k * ‖y‖ ≤ 1/(H)^99)
    (hz : 1*‖z‖ ≤ 1/(H)^99)
    (hd : shade (radiusTime t) k * ‖x+y-2*z‖ ≤ 146*(radiusTime t*frequency k)*(1/(H)^99)) :
    let E := edge μ V a t σ L
    shade (radiusTime u) k * ‖(x+y)*E k-2*z*E 0‖ ≤
      (180000*σ)*cash N r u 120 66 := by
  intro E
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have hp := zero_lt_one.trans_le hh
  have he (v : I) := (safe_beam_price hn hs hl ha ht h v).2
  have h₀ : 0 ≤ cash N r u 120 66 := by unfold cash;positivity
  rcases le_total (u-18*Real.log (H)) t with hf|hf
  · have hb (p : ℝ) (v : I) (b : ℂ) (hb : p*‖b‖ ≤ 1/(H)^99) :
        p*‖b*E v‖ ≤ 18*σ*cash N r u 120 66 := by
      rw [norm_mul,← mul_assoc]
      exact (mul_le_mul hb (he v) (norm_nonneg _) (by positivity)).trans
        ((mul_left_comm _ _ _).le.trans
          (mul_le_mul_of_nonneg_left (fresh_lag hn hf) (by positivity)))
    rw [add_mul,mul_assoc (2:ℂ)]
    have he' := three_cost (shade_pos _ _).le (shade_pos _ _).le (shade_mono k hu)
      (Warm.shade_le (pos u).le _) (hb _ k _ hx) (hb _ k _ hy) (hb _ 0 _ hz)
    exact he'.trans (by linarith only [mul_nonneg hs h₀])
  have hw := (he k).trans (mul_le_mul_of_nonneg_left (lag_le hn hr) (by positivity : 0 ≤ 18*σ))
  have hd' := safe_edge_move hn hs hl ha ht hr h hg k
  let p := shade (radiusTime t) k
  let c := radiusTime t*frequency k
  have hc : 0 ≤ c := mul_nonneg (pos _).le (squareSum_nonneg _)
  have he' : p*‖(x+y)*E k-2*z*E 0‖ ≤ (5600*σ)*(1/(H)^84)*c := by
    have hg₁ : p*‖(x+y-2*z)*E k‖ ≤ 5256*σ*(1/(H)^84)*c := by
      rw [norm_mul,← mul_assoc]
      refine (mul_le_mul hd hw (norm_nonneg _) (by change 0 ≤ 146*c*_;positivity)).trans ?_
      refine le_trans (b:=146*c*(1/(H)^99)*(18*σ*(2*(H)^15))) ?_ (le_of_eq ?_)
      · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hh (by decide : 14 ≤ 15)) zero_le_two) (by positivity)) (by positivity)
      unfold c
      field_simp
      ring
    have hg₂ : p*‖2*z*(E k-E 0)‖ ≤ 240*σ*(1/(H)^84)*c := by
      refine (mul_le_of_le_one_left (norm_nonneg _) (Warm.shade_le (pos t).le k)).trans ?_
      rw [norm_mul,norm_mul,Complex.norm_ofNat]
      rw [one_mul] at hz
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hz zero_le_two) hd' (norm_nonneg _)
        (by positivity)).trans_eq (by unfold c;field_simp;ring)
    rw [show (x+y)*E k-2*z*E 0=(x+y-2*z)*E k+2*z*(E k-E 0) by ring]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (shade_pos _ _).le).trans ?_
    rw [mul_add]
    linarith only [hg₁,hg₂,show 0 ≤ σ*(1/(H)^84)*c by positivity]
  exact (older (r:=r) (n:=66) hn hf (by positivity : 0 ≤ 5600*σ)
    (by decide : 120 ≤ 84+36) he').trans
      (by linarith only [mul_nonneg hs h₀])

theorem PathRate.safe_speed_at [IsProbabilityMeasure μ]
    {W : ℝ → Channels Ω} (p : PathRate μ W a t)
    (h : Layout k i j l m) (hn : Wide N) (hs : 0 ≤ σ) (hl : ‖L‖ ≤ 1)
    (ha : NearHeat a (4/(H)^50)) (ht : u-t ≤ H) (hr : r ≤ t) (hu : t ≤ u)
    (hv : MeanSlice μ (W t) N σ r u t L)
    (hg : Smooth μ (W t) (radiusTime t) N σ)
    (hq : tiers μ (W t) (H) (1/Real.sqrt N) (duoScale N σ) r t) :
    ∃ b d : ℂ,
    HasDerivAt (fun r => plainError μ (W r) i j l m) b t ∧
    HasDerivAt (fun r => markedError μ (W r) (radiusTime r) σ L k i j l m) d t ∧
    shade (radiusTime u) k * ‖b‖ ≤ 300000*cash N r u 179 88 ∧
    shade (radiusTime u) k * ‖d‖ ≤ (300000*σ)*cash N r u 120 66 := by
  obtain ⟨f,g,b,hf,hg',hb,h₁,h₂⟩ := p.slopes_at h σ L
  refine ⟨_,_,h₁,h₂,?_⟩
  have hh : 0 < H := by linarith only [hn.2.1]
  have hx := port_rate hn hq h.toShape
  have hy := port_rate hn hq h.reverse.toShape
  have hz := port_rate hn hq (Shape.row 0)
  rw [shade_nil] at hz
  have he := residual_control hn hs hu hq hg h.toShape hf hg' hb
  have hp (v : I) := (safe_beam_price hn hs hl ha ht hv v).1
  have hf₁ := (lateral_estimate hu hx.1 hy.1 hz.1 (hp k) (hp 0)).trans
    (low_product (r:=r) (u:=u) hn)
  have hf₂ := (lateral_estimate hu hx.2 hy.2 hz.2 (hp k) (hp 0)).trans
    (high_product (r:=r) (u:=u) hn hs)
  have hf₃ := safe_vertical hn hs hl ha hv hg ht hr hu hx.1 hy.1 hz.1 (by
    have hc := (hg.second k i j l m h.toShape).1
    simp only [bend,two_smul,Prod.fst_sub,Prod.fst_add] at hc
    simpa only [← two_mul] using hc)
  have hf₄ := mix_term hn hs hr hu hx.1 hy.1
    (residual hn hs hq h.toShape hf).1 (residual hn hs hq h.reverse.toShape hg').1
    (hp k) (skew_bound hs hl (pos t) k)
  have hp' := (shade_pos (radiusTime u) k).le
  simp only [slopes]
  constructor
  · refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hp').trans ?_
    rw [mul_add]
    linarith only [he.1,hf₁,show 0 ≤ cash N r u 179 88 by unfold cash;positivity]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)) hp').trans ?_
  rw [mul_add,mul_add,mul_add]
  unfold lateral at hf₂ ⊢
  dsimp only at hf₃
  linarith only [he.2,hf₂,hf₃,hf₄,show 0 ≤ σ*cash N r u 120 66 by unfold cash;positivity]
end Tilt
end Critical.Tangent.Cubic.Feed.Scalar
