import Critical.TransitArcScalarJoinCompare
import Critical.GapComparison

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



def NearHeat (a : RealAxis.HeatSymbol) (D : ℝ) :=
  ∀ k, |a.ω k - massiveFrequency 1 k| ≤ D*frequency k

variable {D : ℝ}

theorem heat_change (u v : ℝ) :
    |Real.exp u-Real.exp v| ≤ |u-v| * (Real.exp u+Real.exp v) := by
  have he (u v : ℝ) : Real.exp u - Real.exp v ≤ (u-v)*Real.exp u := by
    have hh := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (v-u)) (Real.exp_pos u).le
    rw [← Real.exp_add,sub_add_cancel] at hh
    linarith only [hh]
  refine abs_le.mpr ⟨neg_le.mp ?_,?_⟩
  · rw [neg_sub]
    exact (he v u).trans (mul_le_mul ((le_abs_self _).trans_eq (abs_sub_comm v u))
      (le_add_of_nonneg_left (Real.exp_pos _).le) (Real.exp_pos v).le (abs_nonneg _))
  exact (he u v).trans (mul_le_mul (le_abs_self _)
    (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos u).le (abs_nonneg _))

theorem NearHeat.single (h : NearHeat a D) (hd : 0 ≤ D) (t : ℝ) (k : I) :
    let s := radiusTime t
    ‖coeff a t k - main s k‖*s ≤ D*
      (‖coeff a t k‖*weight s k + ‖coeff Screen.iso t k‖*weight s k) := by
  intro s
  have hs : 0 < s := pos t
  let u := a.ω k
  let v := massiveFrequency 1 k
  have hf : 0 ≤ frequency k := squareSum_nonneg _
  have hx : |-s*u - -s*v| ≤ D*(s*frequency k) := by
    rw [← mul_sub,abs_mul,abs_neg,abs_of_pos hs]
    exact (mul_le_mul_of_nonneg_left (h k) hs.le).trans_eq (by ring)
  have he : s*frequency k*s ≤ weight s k :=
    le_trans (by linarith only [hs] : s*frequency k*s ≤ s*(1+s*frequency k)) (warm_le hs.le k)
  rw [coeff,coeff,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (multiplier_pos _ _ _),abs_of_pos (multiplier_pos _ _ _)]
  change |2*s*Real.exp (-s*u) - 2*s*Real.exp (-s*v)| * s ≤
    D*(2*s*Real.exp (-s*u)*weight s k + 2*s*Real.exp (-s*v)*weight s k)
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2*s)]
  have hw := (heat_change (-s*u) (-s*v)).trans
    (mul_le_mul_of_nonneg_right hx (by positivity))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
    (by positivity : 0 ≤ 2*s)) hs.le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ D*(2*s)*(Real.exp (-s*u)+Real.exp (-s*v)))]

theorem NearHeat.total (h : NearHeat a D) (hd : 0 ≤ D) (t : ℝ) (T : Finset I) :
    ∑ k ∈ T, ‖coeff a t k - main (radiusTime t) k‖*radiusTime t ≤ D*(256*Stay.traceMass) := by
  have hf (w : RealAxis.HeatSymbol) :
      ∑ i ∈ T, ‖coeff w t i‖ * weight (radiusTime t) i ≤ 128*Stay.traceMass :=
    ((connector_trace w t).1.sum_le_tsum T
      (fun i _ => mul_nonneg (norm_nonneg _) (weight_pos (pos _) i).le)).trans (connector_trace w t).2
  refine (Finset.sum_le_sum (fun k _ => h.single hd t k)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left ((add_le_add (hf a) (hf Screen.iso)).trans_eq (by ring)) hd

end Critical.Tangent.Cubic.Feed.Scalar
