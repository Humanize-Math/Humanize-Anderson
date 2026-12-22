import Critical.TransitArcScalarShiftBounds

noncomputable section
namespace Critical.Tangent.Cubic.Feed.Scalar
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 440000
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω} {Y : ℝ → Channels Ω}
variable {K N σ d e r : ℝ} {x L : Coordinates.Kinetic}
open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos continuum)
open LinearFlow.Meter.Trace
local notation "I" => Grid 4

open Origin
local notation "H" => Origin.root N
variable {b v s : ℝ}

open LinearFlow.Meter (metricSymbol)
open Shield.Alarm.Mass (radius_deriv)
variable {B V₀ : ℝ → ℝ} {β ν : ℝ}

variable {A B' D E W R p q : ℝ} {w z u u' v₁ v₁' : ℂ}

theorem CloseEntry.safe_product {b' : ℝ} (h : CloseEntry p A D u u') (g : CloseEntry q B' E v₁ v₁')
    (hm : ‖v₁'‖ ≤ b') (hw : 0 ≤ W) (hz : 0 ≤ R) (hc : ‖w‖ ≤ 2*W*(p*q)) (hd : ‖w-z‖ ≤ W*R) :
    ‖w*(u*v₁) - z*(u'*v₁')‖ ≤ W*(2*(D*B'+A*E)+R*(A*b')) := by
  have ha := (norm_nonneg _).trans h.model
  have hb := (norm_nonneg _).trans g.model
  have hp := h.nonneg
  have hq := g.nonneg
  have he : p*q*‖u*v₁-u'*v₁'‖ ≤ D*B'+A*E := by
    rw [show u*v₁-u'*v₁' = (u-u')*v₁+u'*(v₁-v₁') by ring]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ p*q)).trans ?_
    rw [norm_mul,norm_mul,mul_add]
    refine (add_le_add (le_trans (le_of_eq ?_) (mul_le_mul h.error g.actual
      (by positivity) ((mul_nonneg hp (norm_nonneg _)).trans h.error))) (le_trans
        (le_of_eq ?_) (mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) h.upper).trans h.model)
          g.error (by positivity) ha)))
    · ring
    ring
  rw [show w*(u*v₁) - z*(u'*v₁') = w*(u*v₁-u'*v₁') + (w-z)*(u'*v₁') by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,norm_mul u']
  refine (add_le_add (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
    (mul_le_mul hd (mul_le_mul h.model hm (norm_nonneg _) ha) (by positivity)
      (by positivity))).trans ?_
  linarith only [mul_le_mul_of_nonneg_left he hw]

theorem safe_plain_factor (hn : Wide N) (r t : ℝ) :
    2*(cornerCost N r t 77*(1/(H)^99)+1/(H)^99*cornerCost N r t 77)
      + 1/(H)^49*(1/(H)^99*(1/(H)^99)) ≤ 5*cornerCost N r t 125 := by
  have h₀ := corner_times (r:=r) (t:=t) hn (by decide : 125 ≤ 99+77)
  have h₁ := corner_unit hn (by decide : 125+100 ≤ 49+(99+99)) r t
  rw [pow_add,pow_add,← one_div_mul_one_div,← one_div_mul_one_div] at h₁
  linarith only [h₀,h₁]

theorem safe_marked_factor (hn : Wide N) (hs : 0 ≤ σ) (r t : ℝ) :
    2*(cornerCost N r t 77*(σ*(1/(H)^38))+1/(H)^99*(σ*cornerCost N r t 18))
      + 1/(H)^49*(1/(H)^99*(σ*(1/(H)^74))) ≤ σ*(5*cornerCost N r t 115) := by
  have h₀ := corner_times (r:=r) (t:=t) hn (by decide : 115 ≤ 38+77)
  have h₁ := corner_times (r:=r) (t:=t) hn (by decide : 115 ≤ 99+18)
  have h₂ := corner_unit hn (by decide : 115+100 ≤ 49+(99+74)) r t
  rw [pow_add,pow_add,← one_div_mul_one_div,← one_div_mul_one_div] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₀ hs,mul_le_mul_of_nonneg_left h₁ hs,
    mul_le_mul_of_nonneg_left h₂ hs]

theorem ClosePair.safe_cross_bound {p q W : ℝ} {w z : ℂ} {X X' Y Y' : Column}
    (hn : Wide N) (hs : 0 ≤ σ) (hw : 0 ≤ W)
    (h : ClosePair p N σ r t X X') (g : ClosePair q N σ r t Y Y')
    (hx : ‖X'.2‖ ≤ σ*(1/(H)^74)) (hy : ‖Y'.2‖ ≤ σ*(1/(H)^74))
    (hc : ‖w‖ ≤ 2*W*(p*q)) (hd : ‖w-z‖ ≤ W*(1/(H)^49)) :
    DoubleBound W N σ r t (w • cross X Y) (z • cross X' Y') := by
  have hh : 0 < H := by linarith only [hn.2.1]
  have hr : 0 ≤ 1/(H)^49 := by positivity
  have ht := mul_le_mul_of_nonneg_left (safe_marked_factor hn hs r t) hw
  constructor
  · exact (h.plain.safe_product g.plain g.plain.model hw hr hc hd).trans
      (mul_le_mul_of_nonneg_left (safe_plain_factor hn r t) hw)
  have h₁ := (h.plain.safe_product g.marked hy hw hr hc hd).trans ht
  have h₂ := (g.plain.safe_product h.marked hx hw hr (by rw [mul_comm q p];exact hc) hd).trans ht
  simp only [Prod.smul_snd,smul_eq_mul,cross]
  rw [mul_add,mul_add,add_sub_add_comm,mul_comm X.2 Y.1,mul_comm X'.2 Y'.1]
  exact (norm_add_le _ _).trans ((add_le_add h₂ h₁).trans_eq (by ring))

theorem safe_shifted (hn : Wide N) (hs : 0 < σ) (hu : 0 < s) (hl : ‖L‖ ≤ 1)
    (hb : |b| ≤ 1/(H)^99) (hv : |v| ≤ 1/(H)^75) (k : I) :
    ‖(shifted s b v σ L k).2‖ ≤ σ*(1/(H)^74) := by
  simp only [shifted,central,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
  apply mul_le_mul_of_nonneg_left _ hs.le
  refine (abs_sub _ _).trans ?_
  have hi : |tiltAt s L k| ≤ 4 := insertion_le hu hl k
  rw [abs_mul,abs_mul,abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  have hr := hb.trans (cheaper hn (by decide : 75 ≤ 99))
  refine (add_le_add hv (mul_le_mul (mul_le_mul_of_nonneg_left hi zero_le_two)
    hr (abs_nonneg _) (by norm_num))).trans ?_
  have hh : 0 < H := by linarith only [hn.2.1]
  refine le_trans (b:=(H)*(1/(H)^75)) ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_right (show 9 ≤ H by linarith only [hn.2.1])
      (show 0 ≤ 1/(H)^75 by positivity)]
  exact le_of_eq (by field_simp;ring)

end Critical.Tangent.Cubic.Feed.Scalar
