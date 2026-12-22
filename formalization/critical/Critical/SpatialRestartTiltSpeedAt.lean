import Critical.SpatialRestartTiltSteps
import Critical.SpatialRestartTiltMotion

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

theorem fresh_lag (hn : Wide N) (hf : u-18*Real.log (H) ≤ t) :
    (1/(H)^99)*lag N r t ≤ cash N r u 120 66 := by
  have hh : 0 < H := by linarith only [hn.2.1]
  refine le_trans (b:=cash N r t 126 85) (le_of_eq ?_)
    (fresh hn hf (by decide) (by decide))
  unfold lag cash
  field_simp
  ring

theorem vertical (hn : Wide N) (hs : 0 ≤ σ) (hl : ‖L‖ ≤ 1) (ha : NearHeat a (4*(H)/N))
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
  have he (v : I) := (beam_price hn hs hl ha ht h v).2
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
  have hd' := edge_move hn hs hl ha ht hr h hg k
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

end Tilt

namespace Tilt

private theorem multiple {p : ℝ} {a b : ℂ} (hd : 0 ≤ d)
    (hu : p*‖a‖ ≤ d) (hv : ‖b‖ ≤ e) : p*‖a*b‖ ≤ d*e := by
  rw [norm_mul,← mul_assoc]
  exact mul_le_mul hu hv (norm_nonneg _) hd

theorem lateral_estimate {x y z p q : ℂ} (hu : t ≤ u)
    (hx : shade (radiusTime t) k * ‖x‖ ≤ d)
    (hy : shade (radiusTime t) k * ‖y‖ ≤ d)
    (hz : 1*‖z‖ ≤ d)
    (hp : ‖p‖ ≤ e) (hq : ‖q‖ ≤ e) :
    shade (radiusTime u) k * ‖lateral x y z p q‖ ≤ 4*(d*e) := by
  have hd := (mul_nonneg zero_le_one (norm_nonneg _)).trans hz
  rw [lateral,add_mul,mul_assoc (2:ℂ)]
  exact three_cost (shade_pos _ _).le (shade_pos _ _).le (shade_mono k hu)
    (Warm.shade_le (pos u).le _) (multiple hd hx hp) (multiple hd hy hp) (multiple hd hz hq)

theorem low_product (hn : Wide N) :
    4*((1/(H)^99)*(8*(1/(H)^91))) ≤ 32*cash N r u 179 88 := by
  have hh : 0 < H := by linarith only [hn.2.1]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (paid hn
    (by decide : 179 ≤ 190)) (by norm_num))
  field_simp
  ring

theorem high_product (hn : Wide N) (hs : 0 ≤ σ) :
    4*((σ*(1/(H)^39))*(8*(1/(H)^91))) ≤ (32*σ)*cash N r u 120 66 := by
  have hh : 0 < H := by linarith only [hn.2.1]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (paid hn
    (by decide : 120 ≤ 130)) (by positivity))
  field_simp
  ring

theorem mix_term {f g x y p w : ℂ}
    (hn : Wide N) (hs : 0 ≤ σ) (hr : r ≤ t) (hu : t ≤ u)
    (hx : shade (radiusTime t) k * ‖x‖ ≤ 1/(H)^99)
    (hy : shade (radiusTime t) k * ‖y‖ ≤ 1/(H)^99)
    (hf : shade (radiusTime t) k * ‖f‖ ≤ (H)*(4*cash N r t 197 149))
    (hg : shade (radiusTime t) k * ‖g‖ ≤ (H)*(4*cash N r t 197 149))
    (hp : ‖p‖ ≤ 8*(1/(H)^91)) (hw : ‖w‖ ≤ 8*σ) :
    shade (radiusTime u) k * ‖w*(f+g+(x+y)*p)‖ ≤ (256*σ)*cash N r u 120 66 := by
  have hh : 0 < H := by linarith only [hn.2.1]
  let q := shade (radiusTime t) k
  have hq : 0 ≤ q := (shade_pos _ _).le
  have h₁ := paid (n:=66) (t:=u) (r:=r) hn (by decide : 120 ≤ 148)
  have h₂ := paid (n:=66) (t:=u) (r:=r) hn (by decide : 120 ≤ 190)
  have h₃ : (1/(H)^99)*(8*(1/(H)^91)) = 8*(1/(H)^190) := by field_simp;ring
  have h₄ : q*‖f+g+(x+y)*p‖ ≤ 32*cash N r u 120 66 := by
    rw [add_mul]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add (norm_add_le f g) (norm_add_le _ _))) hq).trans ?_
    simp only [mul_add]
    unfold q
    linarith only [hf,hg,switched hn hr,h₁,h₂,h₃,
      multiple (by positivity) hx hp,multiple (by positivity) hy hp]
  refine (mul_le_mul_of_nonneg_right (shade_mono k hu) (norm_nonneg _)).trans ?_
  rw [norm_mul,mul_left_comm]
  exact (mul_le_mul hw h₄ (mul_nonneg hq (norm_nonneg _)) (by positivity)).trans_eq (by ring)
end Tilt

namespace Tilt
open Ordered (tiers)
variable {m : I}

theorem PathRate.speed_at [IsProbabilityMeasure μ]
    {W : ℝ → Channels Ω} (p : PathRate μ W a t)
    (h : Layout k i j l m) (hn : Wide N) (hs : 0 ≤ σ) (hl : ‖L‖ ≤ 1)
    (ha : NearHeat a (4*(H)/N)) (ht : u-t ≤ H) (hr : r ≤ t) (hu : t ≤ u)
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
  have hp (v : I) := (beam_price hn hs hl ha ht hv v).1
  have hf₁ := (lateral_estimate hu hx.1 hy.1 hz.1 (hp k) (hp 0)).trans
    (low_product (r:=r) (u:=u) hn)
  have hf₂ := (lateral_estimate hu hx.2 hy.2 hz.2 (hp k) (hp 0)).trans
    (high_product (r:=r) (u:=u) hn hs)
  have hf₃ := vertical hn hs hl ha hv hg ht hr hu hx.1 hy.1 hz.1 (by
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

