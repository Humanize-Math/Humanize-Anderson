import Critical.TransitArcScalarReadings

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

/-- Weight in the last interval, including the two boundary terms. -/
def tailWeight (N r T t v : ℝ) :=
  1/N + Real.exp (r-t) + Real.exp ((t-T)/2) + |v|

theorem tail_positive (hn : 0 < N) (r T t v : ℝ) : 0 < tailWeight N r T t v := by
  unfold tailWeight
  positivity

theorem tail_transient (hn : 0 < N) (r T t v : ℝ) :
    Real.exp ((t-T)/2) ≤ tailWeight N r T t v := by
  unfold tailWeight
  exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (abs_nonneg _))

theorem tail_persistent (_hn : 0 < N) (r T t v : ℝ) :
    1/N+|v| ≤ tailWeight N r T t v :=
  add_le_add ((le_add_of_nonneg_right (Real.exp_pos _).le).trans
    (le_add_of_nonneg_right (Real.exp_pos _).le)) le_rfl

theorem tail_slope {Q : ℝ} (hn : 0 < N) (hs : 0 < σ)
    (hk : 0 ≤ K)
    (hb : ‖plain μ V 0 0‖ ≤ K/N)
    (hv : ‖marked μ V 0 0‖ ≤ σ*|mark μ V σ|)
    (hz : radiusTime t*‖Z μ V 0‖ ≤ C/N)
    (hm : radiusTime t*‖Feed.B μ V 0‖ ≤ σ*(U*tailWeight N r T t (mark μ V σ)))
    (hd : ‖rotation a t (variation μ V) 0 0‖ ≤ σ*(A/N*tailWeight N r T t (mark μ V σ)))
    (hq : A + 8*C + 8*K*U ≤ Q) :
    |response μ a t V σ| ≤ Q*(1/N)*(1/N + Real.exp (r-t) + Real.exp ((t-T)/2)) +
      Q/N*|mark μ V σ| := by
  let D := tailWeight N r T t (mark μ V σ)
  have he : 0 < D := tail_positive hn _ _ _ _
  have hw : |mark μ V σ| ≤ D :=
    (le_add_of_nonneg_left (by positivity : 0 ≤ 1/N)).trans (tail_persistent hn r T t _)
  have hb₀ : radiusTime t * ‖vertex μ V 0 0 0‖ ≤ σ*D*(C/N)+(K/N)*(σ*(U*D)) := by
    unfold vertex
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (pos t).le).trans ?_
    rw [norm_mul,norm_mul,mul_add,mul_left_comm,mul_left_comm (radiusTime t) ‖plain μ V 0 0‖]
    exact add_le_add (mul_le_mul (hv.trans (mul_le_mul_of_nonneg_left hw hs.le)) hz
      (mul_nonneg (pos t).le (norm_nonneg _)) (by positivity))
      (mul_le_mul hb hm (mul_nonneg (pos t).le (norm_nonneg _)) (by positivity))
  have hl : ‖4*coeff a t 0*vertex μ V 0 0 0‖ ≤ 8*(σ*D*(C/N)+(K/N)*(σ*(U*D))) := by
    rw [norm_mul,norm_mul,Complex.norm_ofNat]
    have hm' := mul_le_mul_of_nonneg_right (heat_linear a t 0) (norm_nonneg (vertex μ V 0 0 0))
    linarith only [hm',hb₀]
  rw [response,abs_div,abs_of_pos hs,div_le_iff₀ hs]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans
    ((add_le_add hd hl).trans ?_))
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hq
    (show 0 ≤ σ*D/N by positivity)).trans_eq ?_)
  · exact le_of_eq (by unfold D;ring)
  unfold D tailWeight
  ring

end Critical.Tangent.Cubic.Feed.Scalar
