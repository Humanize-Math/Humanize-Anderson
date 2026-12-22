import PaperAlignment.CommonSafeFollowing
import Critical.TangentDuoDrift
import Critical.TransitArcScalarCenter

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


variable {T A C U z : ℝ}


theorem start_error (hn : Wide N) (r T t v : ℝ) :
    4*cornerCost N r t 111 ≤ 1/N*tailWeight N r T t v := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H := by linarith only [hn.2.1]
  have hw : 1/(H)^100 = 1/N := by rw [hundred hp]
  have h₀ : 4*(1/(H)^111) ≤ 1/N := by
    refine le_trans (b:=(H)*(1/(H)^111))
      (mul_le_mul_of_nonneg_right (by linarith only [hn.2.1]) (by positivity)) ?_
    exact le_trans (le_of_eq (by field_simp;ring)) ((cheaper hn (by decide : 100 ≤ 110)).trans_eq hw)
  have hv : 1/N + Real.exp (r-t) ≤ tailWeight N r T t v := by
    unfold tailWeight
    linarith only [Real.exp_pos ((t-T)/2),abs_nonneg v]
  unfold cornerCost
  rw [← mul_assoc]
  exact mul_le_mul h₀ hv (by positivity) (by positivity)

theorem Tracked.start_rotation (hn : Wide N) (hs : 0 < σ) (hk : 0 ≤ K)
    (hb : |base μ V| ≤ K/N) (hl : ‖L‖ ≤ 1)
    (h : Tracked μ V N σ r t L) (a : RealAxis.HeatSymbol) (T : ℝ) :
    ‖Feed.rotation a t (variation μ V) 0 0‖ ≤
      σ*(tailFactor K/N*tailWeight N r T t (mark μ V σ)) := by
  have hp := zero_lt_one.trans_le hn.1
  let D := tailWeight N r T t (mark μ V σ)
  have hd : 0 < D := tail_positive hp _ _ _ _
  let M := (12*K+64*K^2+1)/N*D
  have hm : 0 < M := by unfold M;positivity
  refine le_trans (rotation_price (F:=variation μ V) (mul_nonneg hs.le hm.le) ?_ a) ?_
  · intro k
    let B := (σ:ℂ)*templateMark (base μ V) (mark μ V σ) (radiusTime t) L k
    have ho := norm_add_le (variation μ V 0 0 k - B) B
    rw [sub_add_cancel] at ho
    refine ho.trans ?_
    have hv := (h k).2
    have hu := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (start_error hn r T t (mark μ V σ)) (weight_pos (pos t) k).le) hs.le
    have he := template_tail hp hk hb (pos t) hl r T t (mark μ V σ) k
    have h₀ : ‖B‖ ≤ σ*(((12*K+64*K^2)/N*D)*weight (radiusTime t) k) := by
      unfold B
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,
        Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left he hs.le
    refine (add_le_add (hv.trans hu) h₀).trans_eq ?_
    unfold M D
    ring
  unfold M D tailFactor
  exact le_of_eq (by ring)

end Critical.Tangent.Cubic.Feed.Scalar
end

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

variable {T A C z : ℝ}

theorem Comparison.fees_bound (c : Comparison μ U tick a₀ m N σ r y f)
    {j : ℕ} (hj : j ≤ m) :
    jumps tick (fun n t => mark μ (U n t) σ) a₀ j ≤ 1/N := by
  have hn := zero_lt_one.trans_le c.wide.1
  refine le_trans (b:=jumps tick (fun n t => mark μ (U n t) σ) a₀ m)
    (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)) ?_
  · intro n hn'
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hn'
    exact Finset.mem_Ico.mpr ⟨hl,hu.trans_le hj⟩
  have hc := small_fees c.wide c.tiny c.count
  refine le_trans (Finset.sum_le_sum ?_) (hc.trans ((cheaper c.wide
    (by decide : 100 ≤ 200)).trans_eq (by rw [hundred hn])))
  intro n hn'
  rw [Real.norm_eq_abs]
  have hv := (c.change n (Finset.mem_Ico.mp hn')).2
  exact hv.trans ((div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 256)
    (by positivity)).trans (le_add_of_nonneg_left (Real.exp_pos _).le))

structure SafeStart (μ : Measure Ω) (U : ℕ → ℝ → Channels Ω) (tick : ℕ → ℝ)
    (i j : ℕ) (N σ r y T K C : ℝ) : Prop where
  cut : y = T-(3/5)*Real.log N
  length : y-r ≤ 3*N
  first : |mark μ (U i r) σ| ≤ 2000000/N
  raw : Each tick i j r y (fun n t => RealMean μ (U n t) ∧
    ‖plain μ (U n t) 0 0‖ ≤ K/N ∧ radiusTime t*‖Z μ (U n t) 0‖ ≤ C/N)

theorem SafeIntegrated.gain (h : SafeIntegrated μ U a tick a₀ m N σ r y)
    (c : Comparison μ U tick a₀ m N σ r y f)
    (hstart : SafeStart μ U tick a₀ m N σ r y T K C) (hk : 0 ≤ K) (hA : 0 ≤ A)
    (hq : tailFactor K + 8*C + 8*K*(12+2*K) ≤ A) :
    Each tick a₀ m r y (fun n t => |mark μ (U n t) σ| ≤ endPrice A 2000000*(1/N)) := by
  have hn := zero_lt_one.trans_le c.wide.1
  have hs := c.positive
  have hcut : y ≤ T := hstart.cut.le.trans (sub_le_self _
    (mul_nonneg (by norm_num) (Real.log_nonneg c.wide.1)))
  intro j hj z hz hu
  rw [← Real.norm_eq_abs]
  refine end_estimate (Y:=fun n u => mark μ (U n u) σ)
    (F:=fun n u => response μ a u (U n u) σ)
    c.mono hA hn (by positivity) (by norm_num) c.first hz hj.1 hu.1
    (hu.2.trans hcut) ((sub_le_sub_right hu.2 r).trans hstart.length) ?_ ?_ (c.fees_bound hj.2)
  · rw [Real.norm_eq_abs,mul_one_div]
    exact hstart.first
  intro n hn' t ht ht'
  have hn₀ : n ∈ Icc a₀ m := ⟨hn'.1,hn'.2.trans hj.2⟩
  have ht₀ : t ∈ Icc r y := ⟨ht'.1,ht'.2.trans hu.2⟩
  obtain ⟨hreal,hb,hz₀⟩ := hstart.raw n hn₀ t ht ht₀
  have hv := center_magnitude hs (h.readings n hn₀ t ht ht₀).pairs.1
  have hl := h.directions.small n hn₀ t ht ht₀
  have hd := h.tracked n hn₀ t ht ht₀
  have hm := (h.mass n hn₀ t ht ht₀).bulk c.wide hs hl hk le_rfl hstart.cut.ge ht₀.2 hreal hb hd
  refine ⟨mark_deriv (h.loops n hn₀ t ht ht₀) σ,?_⟩
  rw [Real.norm_eq_abs,Real.norm_eq_abs]
  exact tail_slope hn hs hk hb hv.le hz₀ hm.2
    (hd.start_rotation c.wide hs hk ((Complex.abs_re_le_norm _).trans hb) hl a T) hq

end Critical.Tangent.Cubic.Feed.Scalar
end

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

variable {T A C z : ℝ}

theorem SafeStart.increase {η : ℝ}
    (h : SafeStart μ U tick a₀ m N σ r y T K C) (hs : 0 < σ) (he : σ ≤ η) :
    SafeStart μ U tick a₀ m N η r y T K C := by
  refine ⟨h.cut,h.length,?_,h.raw⟩
  refine le_trans ?_ h.first
  rw [mark,mark,abs_div,abs_div,abs_of_pos hs,abs_of_pos (hs.trans_le he)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hs he

def NormalizedAt (μ : Measure Ω) (U : ℕ → ℝ → Channels Ω) (tick : ℕ → ℝ)
    (i j : ℕ) (N σ r y : ℝ) (p : ℕ) : Prop :=
  Each tick i j r y (fun n t => |mark μ (U n t) σ| ≤ 1/Origin.root N^p)

theorem NormalizedAt.up {p l : ℕ} (h : NormalizedAt μ U tick a₀ m N σ r y p)
    (hn : Wide N) :
    NormalizedAt μ U tick a₀ m N ((H)^l*σ) r y (p+l) := by
  intro n hn' t ht hu
  have hh : 0 < H := by linarith only [hn.2.1]
  have hdiv (x u v : ℝ) : x/(u*v) = x/u/v := by simp only [div_eq_mul_inv,mul_inv,mul_assoc]
  rw [mark,mul_comm _ σ,hdiv,abs_div,abs_of_pos (by positivity : 0 < (H)^l)]
  rw [pow_add,hdiv]
  exact div_le_div_of_nonneg_right (h n hn' t ht hu) (by positivity)

theorem NormalizedAt.down {p l d : ℕ}
    (h : NormalizedAt μ U tick a₀ m N ((H)^l*σ) r y p)
    (hn : Wide N) (hd : d+l ≤ p) :
    NormalizedAt μ U tick a₀ m N σ r y d := by
  intro n hn' t ht hu
  have hh : 0 < H := by linarith only [hn.2.1]
  have h₀ := (h n hn' t ht hu).trans (cheaper hn hd)
  have hdiv (x u v : ℝ) : x/(u*v) = x/u/v := by simp only [div_eq_mul_inv,mul_inv,mul_assoc]
  rw [mark,mul_comm _ σ,hdiv,abs_div,abs_of_pos (by positivity : 0 < (H)^l),
    pow_add,hdiv] at h₀
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < (H)^l)).mp h₀

theorem safe_bootstrap (hstart : SafeStart μ U tick a₀ m N σ r y T K C)
    (hk : 0 ≤ K) (hA : 0 ≤ A) (hq : tailFactor K + 8*C + 8*K*(12+2*K) ≤ A)
    (hprice : endPrice A 2000000 ≤ H)
    (hh : ∀ η ≥ σ, Comparison μ U tick a₀ m N η r y f ∧
       (NormalizedAt μ U tick a₀ m N η r y 75 → SafeIntegrated μ U a tick a₀ m N η r y)) :
    SafeIntegrated μ U a tick a₀ m N σ r y := by
  obtain ⟨c,hc⟩ := hh σ le_rfl
  have h₀ := c.wide
  have h₁ : 1 ≤ H := by linarith only [h₀.2.1]
  have h₂ : NormalizedAt μ U tick a₀ m N σ r y 25 :=
    fun n hn t ht hu => (c.size n hn t ht hu).2
  have hstep {d p l : ℕ} (h : NormalizedAt μ U tick a₀ m N σ r y d)
      (hd : d+l = 75) (hp : p+l ≤ 99) : NormalizedAt μ U tick a₀ m N σ r y p := by
    have hu := h.up (l:=l) h₀
    rw [hd] at hu
    have hl := le_mul_of_one_le_left c.positive.le (one_le_pow₀ (n:=l) h₁)
    obtain ⟨cc,hcc⟩ := hh _ hl
    have hg := (hcc hu).gain cc (hstart.increase c.positive hl) hk hA hq
    refine NormalizedAt.down ?_ h₀ hp
    intro n hn t ht he
    refine (hg n hn t ht he).trans ?_
    rw [mul_one_div]
    exact small_origin h₀ hprice
  have h₃ := hstep h₂ (l:=50) (p:=45) (by decide) (by decide)
  have h₄ := hstep h₃ (l:=30) (p:=65) (by decide) (by decide)
  exact hc (hstep h₄ (l:=10) (by decide) (by decide))

#print axioms safe_bootstrap
end Critical.Tangent.Cubic.Feed.Scalar
end
