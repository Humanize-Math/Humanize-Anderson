import PaperAlignment.CommonSafeMotion
import Critical.TransitArcScalarMassBulk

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


open Set
variable {tick : ℕ → ℝ} {a₀ m : ℕ} {y f : ℝ} {U : ℕ → ℝ → Channels Ω}
variable {Q : ℕ → ℝ → Coordinates.Kinetic}

structure SafeFollowing (μ : Measure Ω) (U : ℕ → ℝ → Channels Ω) (a : RealAxis.HeatSymbol)
    (tick : ℕ → ℝ) (i j : ℕ) (N σ r y : ℝ) : Prop where
  directions : Directions (actualAxis μ U σ) tick i j N r y
  readings : Each tick i j r y (fun n z =>
    Midpoint μ (U n z) N σ r z (actualAxis μ U σ n z))
  small : radiusTime y ≤ 1/N
  tiers : Each tick i j r y (fun n z =>
    Ordered.tiers μ (U n z) (Origin.root N) (1/Real.sqrt N) (duoScale N σ) r z)
  loops : Each tick i j r y (fun n z => Loops μ a z (U n))
  heat : NearHeat a (4/(Origin.root N)^50)
  even : ∀ t k, coeff a t (-k) = coeff a t k

theorem SafeFollowing.tracking [IsProbabilityMeasure μ]
    (h : SafeFollowing μ U a tick a₀ m N σ r y)
    (hc : Comparison μ U tick a₀ m N σ r y f)
    (hv : Each tick a₀ m r y (fun n t => |mark μ (U n t) σ| ≤ 1/(H)^75))
    (hf : Each tick a₀ m r y (fun n z => ∀ k, SplitSpeed μ a (U n) N σ r z k)) :
    Each tick a₀ m r y (fun n z =>
      Tracked μ (U n z) N σ r z (actualAxis μ U σ n z)) :=
  hc.safe_motion h.directions h.heat hv h.even h.small h.tiers h.loops hf h.readings

def SafeMassRates (μ : Measure Ω) (U : ℕ → ℝ → Channels Ω) (tick : ℕ → ℝ)
    (i j : ℕ) (N σ r y : ℝ) :=
  Each tick i j r y (fun n t => ∃ a b,
    HasDerivAt (massPlain μ U n) a t ∧ HasDerivAt (massLinear μ U σ n) b t ∧
    |radiusTime t*a - 2*expectedMass μ U n t| ≤ cornerCost N r t 46 ∧
    |radiusTime t*b - 2*expectedTilt μ U σ n t| ≤ cornerCost N r t 15)
theorem SafeFollowing.correctable [IsProbabilityMeasure μ] (h : SafeFollowing μ U a tick a₀ m N σ r y)
    (hc : Comparison μ U tick a₀ m N σ r y f)
    (hr : SafeMassRates μ U tick a₀ m N σ r y) :
    Correctable (massPlain μ U) (expectedMass μ U) tick a₀ m N r y 45 ∧
    Correctable (massLinear μ U σ) (expectedTilt μ U σ) tick a₀ m N r y 14 := by
  have he (n) (hn : n ∈ Icc a₀ m) (t) (ht : t ∈ Icc (tick n) (tick (n+1)))
      (hu : t ∈ Icc r y) :
      (∃ u v, HasDerivAt (massPlain μ U n) u t ∧ HasDerivAt (expectedMass μ U n) v t ∧
        |radiusTime t*u-2*expectedMass μ U n t| + |v| ≤ cornerCost N r t 45) ∧
      (∃ u v, HasDerivAt (massLinear μ U σ n) u t ∧ HasDerivAt (expectedTilt μ U σ n) v t ∧
        |radiusTime t*u-2*expectedTilt μ U σ n t| + |v| ≤ cornerCost N r t 14) := by
    obtain ⟨p,q,hp,hq,h₀,h₁⟩ := hr n hn t ht hu
    have hh := h.loops n hn t ht hu
    have hm := h.readings n hn t ht hu
    have hs := hc.size n hn t ht hu
    have hl := h.directions.small n hn t ht hu
    obtain ⟨D,hD,hd⟩ := h.directions.rate n hn t ht hu
    have hb := base_deriv hh
    have hv := mark_deriv hh σ
    have ht₀ := third_cap hc.wide hc.positive.le hu.1 (h.tiers n hn t ht hu)
    obtain ⟨hg,hv₀⟩ := hm.center.rates hc.wide hc.positive hs ht₀ hm.pairs.1 a
    refine ⟨⟨p,_,hp,hb.const_mul continuum,?_⟩,
      ⟨q,_,hq,mass_tilt_deriv hb hv hD,?_⟩⟩
    · have hβ := (mass_model_price _).trans hg
      exact (add_le_add h₀ hβ).trans (by rw [add_comm]; exact corner_combine hc.wide (by decide) r t)
    exact (add_le_add h₁ (model_deriv_price hc.wide hl hd hs.1 hg hv₀)).trans
      (corner_combine hc.wide (by decide) r t)
  exact ⟨fun n hn t ht hu => (he n hn t ht hu).1,fun n hn t ht hu => (he n hn t ht hu).2⟩
def SafeBackwardMass (μ : Measure Ω) (V : Channels Ω) (N σ r y t : ℝ)
    (L : Coordinates.Kinetic) : Prop :=
  |radiusTime t*(Z μ V 0).re + massModel (base μ V)| ≤
    Real.exp (2*(t-y))*(2*(1/Origin.root N^99)) + 3*cornerCost N r t 45 ∧
  |radiusTime t*((Feed.B μ V 0).re/σ) + massTilt (base μ V) (mark μ V σ) L| ≤
    Real.exp (2*(t-y))*(8*(1/Origin.root N^30)) + 3*cornerCost N r t 14

theorem SafeFollowing.backward [IsProbabilityMeasure μ]
    (h : SafeFollowing μ U a tick a₀ m N σ r y)
    (hc : Comparison μ U tick a₀ m N σ r y f)
    (hr : SafeMassRates μ U tick a₀ m N σ r y)
    (hf : fees tick (massPlain μ U) a₀ m ≤ 1/(H)^200 ∧
      fees tick (massLinear μ U σ) a₀ m ≤ 1/(H)^200)
    (he : radiusTime y*‖Feed.B μ (U m y) 0‖ ≤ σ*(5*(1/(H)^30))) :
    Each tick a₀ m r y (fun n t =>
      SafeBackwardMass μ (U n t) N σ r y t (actualAxis μ U σ n t)) := by
  obtain ⟨hp,hq⟩ := h.correctable hc hr
  obtain ⟨hf₀,hf₁⟩ := hc.model_changes h.directions
  have ha := hp.reverse hc.wide hc.mono hc.last (hf.1.trans (cheaper hc.wide (by decide))) (hf₀.trans (cheaper hc.wide (by decide)))
  have hb := hq.reverse hc.wide hc.mono hc.last (hf.2.trans (cheaper hc.wide (by decide))) hf₁
  have hm : m ∈ Icc a₀ m := ⟨hc.index,le_rfl⟩
  have hy : y ∈ Icc r y := ⟨hc.order,le_rfl⟩
  have ht := (h.readings m hm y hc.last hy).terminal hc.wide hc.positive
    (h.directions.small m hm y hc.last hy) (h.tiers m hm y hc.last hy) he
  intro n hn t hu hv
  have hu₀ := (Real.exp_pos (2*(t-y))).le
  exact ⟨(ha n hn t hu hv).trans (add_le_add (mul_le_mul_of_nonneg_left ht.1 hu₀) le_rfl),
    (hb n hn t hu hv).trans (add_le_add (mul_le_mul_of_nonneg_left ht.2 hu₀) le_rfl)⟩

theorem SafeBackwardMass.interior (h : SafeBackwardMass μ V N σ r y t L)
    (hn : Wide N) (ht : t ≤ y-Real.log N) :
    |radiusTime t*(Z μ V 0).re + massModel (base μ V)| ≤ 4*cornerCost N r t 45 ∧
    |radiusTime t*((Feed.B μ V 0).re/σ) + massTilt (base μ V) (mark μ V σ) L| ≤
      4*cornerCost N r t 14 := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have hk := zero_lt_one.trans_le hh
  have he : Real.exp (2*(t-y)) ≤ 1/(H)^200 := by
    rw [show (H)^200 = N*N by rw [show (200:ℕ) = 100+100 by decide,pow_add,hundred hp],
      one_div,show N*N = Real.exp (Real.log N+Real.log N) by rw [Real.exp_add,Real.exp_log hp],
      ← Real.exp_neg,Real.exp_le_exp]
    linarith only [ht]
  have hh₀ : 2*(1/(H)^99) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one (by positivity),mul_one]
    exact (by linarith only [hn.2.1] : 2 ≤ H).trans (le_self_pow₀ hh (by decide))
  have hh₁ : 8*(1/(H)^30) ≤ 1 := by
    rw [← mul_div_assoc,div_le_one (by positivity),mul_one]
    exact (by linarith only [hn.2.1] : 8 ≤ H).trans (le_self_pow₀ hh (by decide))
  constructor
  · refine h.1.trans ?_
    have he₀ := (mul_le_of_le_one_right (Real.exp_pos (2*(t-y))).le hh₀).trans
      (he.trans (corner_unit hn (by decide : 45+100 ≤ 200) r t))
    linarith only [he₀]
  refine h.2.trans ?_
  have he₁ := (mul_le_of_le_one_right (Real.exp_pos (2*(t-y))).le hh₁).trans
    (he.trans (corner_unit hn (by decide : 14+100 ≤ 200) r t))
  linarith only [he₁]

variable {T A C z : ℝ}

theorem SafeBackwardMass.bulk (h : SafeBackwardMass μ V N σ z y t L)
    (hn : Wide N) (hs : 0 < σ) (hl : ‖L‖ ≤ 1) (hk : 0 ≤ K) (hr : z ≤ r)
    (hy : T-(3/5)*Real.log N ≤ y) (ht : t ≤ y)
    (hm : RealMean μ V)
    (hb : ‖plain μ V 0 0‖ ≤ K/N) (hc : Tracked μ V N σ z t L) :
    Bulk μ V N σ z r T t (12+2*K) := by
  refine ⟨⟨L,hl,hc⟩,?_⟩
  let v := mark μ V σ
  let D := tailWeight N r T t v
  have hp := zero_lt_one.trans_le hn.1
  have hw : 0 < D := tail_positive hp _ _ _ _
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have h₀ : Real.exp (2*(t-y))*(1/(H)^30) ≤ D := by
    refine le_trans ?_ (tail_transient hp r T t v)
    refine (mul_le_mul_of_nonneg_left (terminal_window hn hy)
      (Real.exp_pos (2*(t-y))).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [ht]
  have h₁ : cornerCost N z t 14 ≤ D := by
    have hu : 1/(H)^14 ≤ 1 :=
      (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hh)).trans (by norm_num)
    refine (mul_le_of_le_one_left (by positivity : 0 ≤ 1/N+Real.exp (z-t)) hu).trans ?_
    unfold D tailWeight
    linarith only [Real.exp_le_exp.mpr (sub_le_sub_right hr t),
      Real.exp_pos ((t-T)/2),abs_nonneg v]
  have h₂ : |v| ≤ D :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ 1/N)).trans (tail_persistent hp r T t _)
  have h₃ : |base μ V| ≤ K*D := by
    have hb' : |base μ V| ≤ K/N := (Complex.abs_re_le_norm _).trans hb
    rw [div_eq_mul_one_div] at hb'
    exact hb'.trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right
      (abs_nonneg v)).trans (tail_persistent hp r T t _)) hk)
  let m := radiusTime t*((Feed.B μ V 0).re/σ)
  have hm₀ := mass_tilt_price hl (base μ V) v
  have hm₁ : |m| ≤ (12+2*K)*D := by
    have ha := h.2
    change |m + massTilt (base μ V) v L| ≤ _ at ha
    have he := abs_sub (m+massTilt (base μ V) v L) (massTilt (base μ V) v L)
    rw [add_sub_cancel_right] at he
    linarith only [ha,he,hm₀,h₀,h₁,h₂,h₃]
  have hu : |(Feed.B μ V 0).re| = ‖Feed.B μ V 0‖ := by
    rw [hm 0,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs]
  unfold m at hm₁
  rw [abs_mul,abs_of_pos (pos t),abs_div,abs_of_pos hs,hu,← mul_div_assoc,div_le_iff₀ hs] at hm₁
  exact hm₁.trans_eq (mul_comm _ _)

structure SafeIntegrated (μ : Measure Ω) (U : ℕ → ℝ → Channels Ω) (a : RealAxis.HeatSymbol)
    (tick : ℕ → ℝ) (i j : ℕ) (N σ r y : ℝ) : Prop
    extends SafeFollowing μ U a tick i j N σ r y where
  tracked : Each tick i j r y (fun n z =>
    Tracked μ (U n z) N σ r z (actualAxis μ U σ n z))
  mass : Each tick i j r y (fun n z =>
    SafeBackwardMass μ (U n z) N σ r y z (actualAxis μ U σ n z))
  velocity : Each tick i j r y (fun n t => |mark μ (U n t) σ| ≤ 1/Origin.root N^75)

end Critical.Tangent.Cubic.Feed.Scalar
