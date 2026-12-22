import Critical.SpatialRestartTiltRecord
import Critical.SpatialRestartTiltForce
import Critical.SpatialRestartTiltStart
import Critical.SpatialRestartTiltBudget
import Critical.TransitArcScalarImprove
import Critical.TransitArcScalarTiny
import Critical.TransitArcScalarLocalForce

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

theorem three_cost {p q : ℝ} {a b c : ℂ}
    (hp : 0 ≤ p) (_hq : 0 ≤ q) (hl : p ≤ q) (hu : p ≤ 1)
    (ha : q*‖a‖ ≤ d) (hb : q*‖b‖ ≤ d) (hc : 1*‖c‖ ≤ d) :
    p*‖a+b-2*c‖ ≤ 4*d := by
  have he := (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans ha
  have hf := (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans hb
  have hg := (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans hc
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (norm_add_le a b) le_rfl)) hp).trans ?_
  rw [norm_mul,Complex.norm_ofNat]
  linarith only [he,hf,hg]

theorem cash_scale (hn : Wide N) (r t : ℝ) (i j : ℕ) :
    (H)*cash N r t (i+1) (j+1) = cash N r t i j := by
  have hh : 0 < H := by linarith only [hn.2.1]
  rw [cash,cash,pow_succ,pow_succ]
  field_simp
  ring

theorem residual_control [IsProbabilityMeasure μ] {x y z : Column} (hn : Wide N) (hs : 0 ≤ σ)
    (hu : t ≤ u)
    (ht : tiers μ V (H) (1/Real.sqrt N) (duoScale N σ) r t)
    (hg : Smooth μ V (radiusTime t) N σ)
    (h : Shape k i j l m)
    (hx : HasSum (fun w => coeff a t w • force μ V i j l m w) x)
    (hy : HasSum (fun w => coeff a t w • force μ V (-i) (-j) (-l) (-m) w) y)
    (hz : HasSum (fun w => coeff a t w • force μ V 0 0 0 0 w) z) :
    let s := radiusTime u
    shade s k * ‖(bend x y z).1‖ ≤ 5000*cash N r u 179 88 ∧
    shade s k * ‖(bend x y z).2‖ ≤ (5000*σ)*cash N r u 120 66 := by
  intro s
  have hh : 0 < H := by linarith only [hn.2.1]
  rcases le_total (u-18*Real.log (H)) t with he|he
  · have hx' := residual hn hs ht h hx
    have hy' := residual hn hs ht h.neg hy
    have hz' := residual hn hs ht (Shape.row 0) hz
    rw [shade_nil] at hz'
    have hm := shade_mono k hu
    have hv := Warm.shade_le (pos u).le k
    have hp := (shade_pos (radiusTime u) k).le
    have hq := (shade_pos (radiusTime t) k).le
    simp only [bend,two_smul,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,← two_mul]
    have hb : (H)*cash N r t 197 149 ≤ cash N r u 179 88 :=
      (cash_scale hn r t 196 148).le.trans (fresh hn he (by decide) (by decide))
    have hc : (H)*cash N r t 137 89 ≤ cash N r u 120 66 :=
      (cash_scale hn r t 136 88).le.trans (fresh hn he (by decide) (by decide))
    have h₀ : 0 ≤ cash N r u 179 88 := by unfold cash;positivity
    have h₁ : 0 ≤ cash N r u 120 66 := by unfold cash;positivity
    constructor
    · exact (three_cost hp hq hm hv hx'.1 hy'.1 hz'.1).trans
        (by linarith only [hb,h₀])
    exact (three_cost hp hq hm hv hx'.2 hy'.2 hz'.2).trans
      (by linarith only [mul_le_mul_of_nonneg_left hc hs,mul_nonneg hs h₁])
  obtain ⟨hl,hr⟩ := residual_move hn hs hg h hx hy hz
  constructor
  · refine (older (t:=t) (d:=5000/32) (b:=148) hn he (by norm_num) (by decide : 179 ≤ 148 + 36)
      ?_ (r:=r) (n:=88)).trans_eq ?_
    · refine hl.trans ?_
      have hv : 0 ≤ frequency k := squareSum_nonneg _
      have ht' := pos t
      refine le_trans (b:=146*(1/(H)^148)*(radiusTime t*frequency k)) (le_of_eq ?_)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by norm_num) (by positivity)) (mul_nonneg ht'.le hv))
      field_simp
      ring
    ring
  refine (older (t:=t) (d:=5000*σ/32) (b:=88) hn he (by positivity)
    (by decide : 120 ≤ 88 + 36) ?_ (r:=r) (n:=66)).trans_eq (by ring)
  refine hr.trans ?_
  have hv : 0 ≤ frequency k := squareSum_nonneg _
  have ht' := pos t
  refine le_trans (b:=146*σ*(1/(H)^88)*(radiusTime t*frequency k)) (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith only [hs]) (by positivity)) (mul_nonneg ht'.le hv))
  field_simp
  ring

end Tilt

namespace Tilt
variable {m : I}

def lateral (x y z p q : ℂ) := (x+y)*p - 2*z*q

def slopes (x y z f g h : Column) (p q e d ω : ℂ) : Column :=
  ((bend f g h).1+lateral x.1 y.1 z.1 p q,
    (bend f g h).2+lateral x.2 y.2 z.2 p q+lateral x.1 y.1 z.1 e d +
      ω*(f.1+g.1+(x.1+y.1)*p))

theorem slopes_plain (x y z f g h : Column) (p q e d ω : ℂ) :
    (slopes x y z f g h p q e d ω).1 =
      (f.1+x.1*p)+(g.1+y.1*p)-2*(h.1+z.1*q) := by
  simp only [slopes,lateral,bend,two_smul,Prod.fst_sub,Prod.fst_add]
  ring

theorem slopes_marked (x y z f g h : Column) (p q e d ω v : ℂ) :
    (slopes x y z f g h p q (e+v) d ω).2 =
      (f.2+(x.2*p+x.1*e))+(g.2+(y.2*p+y.1*e))-2*(h.2+(z.2*q+z.1*d))
      + (v*(x.1+y.1)+ω*((f.1+x.1*p)+(g.1+y.1*p))) := by
  simp only [slopes,lateral,bend,two_smul,Prod.snd_sub,Prod.snd_add]
  ring

theorem PathRate.slopes_at {W : ℝ → Channels Ω} (p : PathRate μ W a t)
    (h : Layout k i j l m) (σ : ℝ) (L : Coordinates.Kinetic) :
    ∃ f g h : Column,
    HasSum (fun w => coeff a t w • force μ (W t) i j l m w) f ∧
    HasSum (fun w => coeff a t w • force μ (W t) (-i) (-j) (-l) (-m) w) g ∧
    HasSum (fun w => coeff a t w • force μ (W t) 0 0 0 0 w) h ∧
    let x := port μ (W t) i j l m
    let y := port μ (W t) (-i) (-j) (-l) (-m)
    let z := port μ (W t) 0 0 0 0
    let P := zed μ (W t) a t
    let E := edge μ (W t) a t σ L
    let v := slopes x y z f g h (P k) (P 0) (E k) (E 0) (skew (radiusTime t) σ L k)
    HasDerivAt (fun r => plainError μ (W r) i j l m) v.1 t ∧
    HasDerivAt (fun r => markedError μ (W r) (radiusTime r) σ L k i j l m) v.2 t := by
  obtain ⟨f,hf,hx,hx'⟩ := p.raw h
  obtain ⟨g,hg,hy,hy'⟩ := p.raw h.reverse
  obtain ⟨b,hb,hz,hz'⟩ := p.raw (Layout.row 0)
  refine ⟨f,g,b,hf,hg,hb,?_⟩
  dsimp only
  constructor
  · rw [slopes_plain]
    exact (hx.add hy).sub (hz.const_mul 2)
  rw [edge,edge,blade_nil,add_zero,slopes_marked]
  exact ((hx'.add hy').sub (hz'.const_mul 2)).add ((skew_deriv t σ L k).mul (hx.add hy))

end Tilt

namespace Tilt
open Ordered (tiers)
variable {m : I}

def Initial (μ : Measure Ω) (V : Channels Ω) (N σ s : ℝ) :=
  ∀ k i j l m : I, Shape k i j l m →
    shade s k * ‖(port μ V i j l m).2‖ ≤ σ*(1/(Origin.root N)^92)

theorem skew_pair {x y w : ℂ} {p : ℝ}
    (hx : p * ‖x‖ ≤ d) (hy : p * ‖y‖ ≤ d)
    (hp : 0 ≤ p) (hw : ‖w‖ ≤ e) : p * ‖w*(x+y)‖ ≤ e*(2*d) := by
  rw [norm_mul,mul_left_comm]
  refine mul_le_mul hw ?_ (mul_nonneg hp (norm_nonneg _)) ((norm_nonneg _).trans hw)
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hp).trans ?_
  rw [mul_add,two_mul]
  exact add_le_add hx hy

theorem starting (hn : Wide N) (hs : 0 ≤ σ) (hl : ‖L‖ ≤ 1)
    (ht : t = start N r u) (hu : t ≤ u) (h : Shape k i j l m)
    (hg : Smooth μ V (radiusTime t) N σ)
    (hq : tiers μ V (H) (1/Real.sqrt N) (duoScale N σ) r t)
    (hc : t=r → Initial μ V N σ (radiusTime t)) :
    shade (radiusTime u) k * ‖plainError μ V i j l m‖ ≤ 6400*cash N r u 178 87 ∧
    shade (radiusTime u) k * ‖markedError μ V (radiusTime t) σ L k i j l m‖ ≤
      (6400*σ)*cash N r u 119 65 := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have hx := port_rate hn hq h
  have hy := port_rate hn hq h.neg
  have hz := port_rate hn hq (Shape.row 0)
  rw [shade_nil] at hz
  have hp := (shade_pos (radiusTime t) k).le
  have hd := hg.second k i j l m h
  simp only [bend,two_smul,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add] at hd
  simp only [← two_mul] at hd
  have hf : 0 ≤ radiusTime t*frequency k := mul_nonneg (pos _).le (squareSum_nonneg _)
  have he := Warm.shade_le (pos t).le k
  constructor
  · refine (start_fee (n:=10) (c:=99) (b:=99) (d:=200) (a₀:=178) (a₁:=87) hn
      (by norm_num) ht hu (by decide) (by decide) (by decide) (by decide) (fun _ => ?_) ?_).trans_eq
      (by ring)
    · exact (three_cost hp hp le_rfl he hx.1 hy.1 hz.1).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    exact hd.1.trans (by linarith only [show 0 ≤ radiusTime t*frequency k*(1/(H)^99) by positivity])
  refine (start_fee (n:=26) (c:=92) (b:=39) (d:=200*σ) (a₀:=119) (a₁:=65) hn
    (by positivity) ht hu (by decide) (by decide) (by decide) (by decide) (fun htr => ?_) ?_).trans_eq
    (by ring)
  · have hb := hc htr
    have hz' := hb 0 0 0 0 0 (Shape.row 0)
    rw [shade_nil] at hz'
    have h₀ := three_cost hp hp le_rfl he (hb _ _ _ _ _ h) (hb _ _ _ _ _ h.neg) hz'
    have h₁ := skew_pair hx.1 hy.1 hp (skew_bound hs hl (pos t) k)
    unfold markedError
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hp).trans ?_
    rw [mul_add]
    linarith only [h₀,h₁,mul_le_mul_of_nonneg_left (cheaper hn (show 92 ≤ 99 by decide)) hs,
      show 0 ≤ σ*(1/(H)^92) by positivity]
  have h₁ := skew_pair hx.1 hy.1 hp (skew_small hs hl (pos t) k)
  unfold markedError
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hp).trans ?_
  rw [mul_add]
  linarith only [hd.2,h₁,mul_le_mul_of_nonneg_left (cheaper hn (show 39 ≤ 99 by decide))
    (mul_nonneg hs hf),show 0 ≤ σ*(radiusTime t*frequency k)*(1/(H)^39) by positivity]
end Tilt

namespace Tilt
open Ordered (Jumps basic marked raw_two linear_two width tube)
variable {m : I} {tick : ℕ → ℝ} {a₀ a₁ n : ℕ} {f : ℝ}

def Turns (μ : Measure Ω) (Y : ℕ → ℝ → Channels Ω) (tick : ℕ → ℝ)
    (a₀ a₁ : ℕ) (f N σ : ℝ) :=
  ∀ p q : Fin 2 → I,
    Jumps p q tick (basic μ Y p q) a₀ a₁ (fun _ => Real.exp (-f*N/64)) ∧
    Jumps p q tick (Ordered.marked μ Y p q) a₀ a₁ (fun _ => Real.exp (-f*N/64)*σ)

theorem Turns.fee (h : Turns μ Y tick a₀ a₁ f N σ) (hn : n ∈ Finset.Ico a₀ a₁)
    (hv : Shape k i j l m) (ht : t=tick (n+1)) :
    let x := port μ (Y (n+1) t) i j l m - port μ (Y n t) i j l m
    shade (radiusTime t) k * ‖x.1‖ ≤ Real.exp (-f*N/64) ∧
    shade (radiusTime t) k * ‖x.2‖ ≤ Real.exp (-f*N/64)*σ := by
  subst t
  have he := h ![i,l] ![j,m]
  have hw : width (radiusTime (tick (n+1))) 2 = 1 := by
    unfold width
    exact div_self (pow_ne_zero _ (pos _).ne')
  rw [← hv.legs]
  have hp := he.1 n hn
  have hq := he.2 n hn
  simp only [basic,Ordered.marked,tube,Fin.prod_univ_two,raw_two,linear_two,Fintype.card_fin,hw,
    one_mul] at hp hq
  exact ⟨hp,hq⟩

private theorem turn_norm {b₁ b₂ c₁ c₂ d₁ d₂ : ℂ} {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hl : p ≤ q) (hu : p ≤ 1)
    (hb : q*‖b₁-b₂‖ ≤ d) (hc : q*‖c₁-c₂‖ ≤ d) (hd : 1*‖d₁-d₂‖ ≤ d) :
    p*‖(b₁+c₁-2*d₁) - (b₂+c₂-2*d₂)‖ ≤ 4*d := by
  rw [show (b₁+c₁-2*d₁) - (b₂+c₂-2*d₂) = (b₁-b₂)+(c₁-c₂)-2*(d₁-d₂) by ring]
  exact three_cost hp hq hl hu hb hc hd

private theorem paired_turn {x y x' y' ω : ℂ} {p q : ℝ}
    (hp : 0 ≤ p) (hl : p ≤ q) (hw : ‖ω‖ ≤ 8*σ) (hx : q*‖x-x'‖ ≤ d) (hy : q*‖y-y'‖ ≤ d) :
    p*‖ω*(x+y) - ω*(x'+y')‖ ≤ 16*(d*σ) := by
  rw [show ω*(x+y) - ω*(x'+y') = ω*((x-x')+(y-y')) by ring]
  exact (mul_le_mul_of_nonneg_right hl (norm_nonneg _)).trans
    ((skew_pair hx hy (hp.trans hl) hw).trans_eq (by ring))

theorem Turns.term (h : Turns μ Y tick a₀ a₁ f N σ) (hn : n ∈ Finset.Ico a₀ a₁)
    (hv : Shape k i j l m) (ht : t=tick (n+1)) (hu : t ≤ u)
    (hs : 0 ≤ σ) (hl : ‖L‖ ≤ 1) :
    let F := fun l₀ => plainError μ (Y l₀ t) i j l m
    let G := fun l₀ => markedError μ (Y l₀ t) (radiusTime t) σ L k i j l m
    shade (radiusTime u) k * ‖F (n+1) - F n‖ ≤ 4*Real.exp (-f*N/64) ∧
    shade (radiusTime u) k * ‖G (n+1) - G n‖ ≤ 20*(Real.exp (-f*N/64)*σ) := by
  intro F G
  have hx := h.fee hn hv ht
  have hy := h.fee hn hv.neg ht
  have hz := h.fee hn (Shape.row 0) ht
  rw [shade_nil] at hz
  have hp := (shade_pos (radiusTime u) k).le
  have hq := (shade_pos (radiusTime t) k).le
  have he := Warm.shade_le (pos u).le k
  have hm := shade_mono k hu
  refine ⟨turn_norm hp hq hm he hx.1 hy.1 hz.1,?_⟩
  have h₀ := turn_norm hp hq hm he hx.2 hy.2 hz.2
  have h₁ := paired_turn hp hm (skew_bound hs hl (pos t) k) hx.1 hy.1
  unfold G markedError
  rw [add_sub_add_comm]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hp).trans ?_
  rw [mul_add]
  exact (add_le_add h₀ h₁).trans_eq (by ring)
end Tilt

namespace Tilt
open Ordered (Tiny)
variable {m : I} {tick : ℕ → ℝ} {a₀ a₁ n : ℕ} {f : ℝ}

theorem Turns.sum (h : Turns μ Y tick a₀ a₁ f N σ) (hm : Monotone tick)
    (hu : tick a₁ ≤ u) (hi : a₀ ≤ n) (hv : Shape k i j l m)
    (hs : 0 ≤ σ) (hl : ‖L‖ ≤ 1) (hn : Wide N) (htiny : Tiny f N)
    (hc : ((Finset.Ico a₀ a₁).card:ℝ) ≤ N^2/8) :
    let F := fun l₀ t => plainError μ (Y l₀ t) i j l m
    let G := fun l₀ t => markedError μ (Y l₀ t) (radiusTime t) σ L k i j l m
    shade (radiusTime u) k * jumps tick F n a₁ ≤ 4*cash N r u 178 87 ∧
    shade (radiusTime u) k * jumps tick G n a₁ ≤ (20*σ)*cash N r u 119 65 := by
  intro F G
  have hp := zero_lt_one.trans_le hn.1
  have hc' : ((Finset.Ico n a₁).card:ℝ) ≤ N^2 := by
    refine le_trans ?_ (hc.trans (by linarith only [sq_nonneg N] : N^2/8 ≤ N^2))
    exact_mod_cast Finset.card_le_card (Finset.Ico_subset_Ico hi le_rfl)
  have he : ((Finset.Ico n a₁).card:ℝ)*Real.exp (-f*N/64) ≤ 1/(H)^300 := by
    refine (mul_le_mul_of_nonneg_right hc' (Real.exp_pos _).le).trans (htiny.trans_eq ?_)
    unfold Origin.root
    rw [Real.sqrt_eq_rpow,div_pow,one_pow,← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_mul_natCast hp.le]
    norm_num
  have h₀ (l₀) (h₁ : l₀ ∈ Finset.Ico n a₁) :=
    h.term (Finset.Ico_subset_Ico hi le_rfl h₁) hv rfl
      ((hm (Finset.mem_Ico.mp h₁).2).trans hu) hs hl
  constructor
  · rw [jumps,Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum (s:=Finset.Ico n a₁) (g:=fun _ => 4*Real.exp (-f*N/64))
      fun l₀ h₁ => (h₀ l₀ h₁).1) ?_
    rw [Finset.sum_const,nsmul_eq_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (he.trans (paid hn (by decide))) (by norm_num)
  rw [jumps,Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum (s:=Finset.Ico n a₁) (g:=fun _ => 20*(Real.exp (-f*N/64)*σ))
    fun l₀ h₁ => (h₀ l₀ h₁).2) ?_
  exact le_trans (le_of_eq (by rw [Finset.sum_const,nsmul_eq_mul];ring))
    (mul_le_mul_of_nonneg_left (he.trans (paid hn (by decide))) (by positivity))
end Tilt
end Critical.Tangent.Cubic.Feed.Scalar

