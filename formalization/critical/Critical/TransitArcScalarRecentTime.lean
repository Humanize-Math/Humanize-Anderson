import Critical.TransitArcScalarTiny
import Critical.TransitArcScalarRecentIntegral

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


variable {u : ℝ}

def recent (N r t : ℝ) := max r (t-24*Real.log (Origin.root N))

theorem recent_le (hn : Wide N) (hr : r ≤ t) : recent N r t ≤ t := by
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  exact max_le hr (sub_le_self _ (mul_nonneg (by norm_num) (Real.log_nonneg hh)))

theorem recent_time (hn : Wide N) (hu : u = recent N r t) :
    t-u ≤ 24*(H) ∧ radiusTime t ≤ N*radiusTime u ∧
    radiusTime u / radiusTime t ≤ 1/(H)^48 + Real.exp (r-t)^2 := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have hv := zero_lt_one.trans_le hh
  have hm : Real.exp (24*Real.log (H)) = (H)^24 := by
    rw [show (24:ℝ) = ((24:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hv]
  have hw (z y : ℝ) : radiusTime z / radiusTime y = Real.exp (z-y)^2 := by
    rw [radiusTime,radiusTime,Real.exp_sub,div_pow]
  have hl : t-24*Real.log (H) ≤ u := by rw [hu,recent]; exact le_max_right _ _
  have hx : Real.exp (t-u) ≤ (H)^24 :=
    (Real.exp_le_exp.mpr (by linarith only [hl] : t-u ≤ 24*Real.log (H))).trans_eq hm
  refine ⟨by linarith only [hl,Real.log_le_sub_one_of_pos hv],?_,?_⟩
  · rw [← div_le_iff₀ (pos u),hw]
    refine (pow_le_pow_left₀ (Real.exp_pos _).le hx 2).trans ?_
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hh (by decide : 24*2 ≤ 100)).trans_eq (hundred hp)
  rw [hw]
  rcases max_choice r (t-24*Real.log (H)) with h|h
  · rw [hu,recent,h]
    exact le_add_of_nonneg_left (by positivity)
  rw [hu,recent,h,sub_right_comm,sub_self,zero_sub,Real.exp_neg,hm,inv_pow,
    ← pow_mul,one_div]
  exact le_add_of_nonneg_right (by positivity)

theorem recent_fee (hn : Wide N) (hs : 0 ≤ σ) {f A : ℝ} (hf : Ordered.Tiny f N)
    (hc : A ≤ N^2/8) :
    A*(2*N*(Real.exp (-f*N/64)*σ)) + 64*(σ/N) ≤ 66*(σ/N) := by
  have hp := zero_lt_one.trans_le hn.1
  have he : N^2*Real.exp (-f*N/64) ≤ 1/N^3 := by
    unfold Ordered.Tiny at hf
    rw [div_pow,one_pow,show Real.sqrt N^6 = N^3 by
      rw [show (6:ℕ)=2*3 by decide,pow_mul,Real.sq_sqrt hp.le]] at hf
    exact hf
  have hu : N^2 * Real.exp (-f*N/64) ≤ 1/N^2 :=
    he.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hn.1 (by decide)))
  have ht := hc.trans (div_le_self (sq_nonneg N) (by norm_num))
  have hz : A*Real.exp (-f*N/64) ≤ 1/N^2 := (mul_le_mul_of_nonneg_right ht
    (Real.exp_pos _).le).trans hu
  rw [show (66:ℝ)=2+64 by norm_num,add_mul]
  exact add_le_add (le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_right hz (show 0 ≤ 2*N*σ by positivity)).trans_eq
      (by field_simp;ring))) le_rfl

end Critical.Tangent.Cubic.Feed.Scalar
