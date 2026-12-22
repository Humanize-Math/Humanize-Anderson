import Critical.TransitArcScalarSplits
import Critical.TransitArcScalarTrack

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


def main (s : ℝ) (k : I) := 2*s*freeHeatSymbol s (massiveFrequency 1 k)

theorem single_join {x z : ℂ} {c y p v : ℝ}
    (hs : 0 < σ) (he : ‖z-(σ:ℂ)*y‖ ≤ σ*p) (hy : |y| ≤ v) :
    |(x*(z+z)).re/σ - 2*c*y| ≤ 2*‖x‖*p + 2*‖x-(c:ℂ)‖*v := by
  let h := z-(σ:ℂ)*y
  have ha : x*(z+z) - ((σ*(2*c*y):ℝ):ℂ) =
      2*x*h + 2*(x-(c:ℂ))*((σ:ℂ)*y) := by
    unfold h
    push_cast
    ring
  have hp := (norm_nonneg _).trans he
  have hb : 0 ≤ p := nonneg_of_mul_nonneg_right hp hs
  rw [show (x*(z+z)).re/σ - 2*c*y = ((x*(z+z)).re - σ*(2*c*y))/σ by field_simp,abs_div,abs_of_pos hs,div_le_iff₀ hs]
  have hc : (x*(z+z)).re - σ*(2*c*y) = (x*(z+z) - ((σ*(2*c*y):ℝ):ℂ)).re := by simp
  rw [hc,ha]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,
    Complex.norm_ofNat]
  refine le_trans (b:=2*‖x‖*(σ*p)+2*‖x-(c:ℂ)‖*(σ*v)) ?_ (le_of_eq (by ring))
  exact add_le_add (mul_le_mul_of_nonneg_left he (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy hs.le) (by positivity))

theorem join_compare {F : I → I → I → ℂ} {G : I → ℝ} {p v E : ℝ}
    (hs : 0 < σ)
    (he : ∀ k, ‖F 0 0 k - (σ:ℂ)*G k‖ ≤ σ*(p*weight (radiusTime t) k))
    (hg : ∀ k, |G k| ≤ v*radiusTime t)
    (hp : 0 ≤ p) (hv : 0 ≤ v) (T : Finset I)
    (hd : ∑ k ∈ T, ‖coeff a t k - main (radiusTime t) k‖*radiusTime t ≤ E) :
    ∑ k ∈ T, |join a t F k / σ - 2*main (radiusTime t) k*G k| ≤
      2*(128*Stay.traceMass)*p + 2*E*v := by
  have hf : ∑ i ∈ T, ‖coeff a t i‖ * weight (radiusTime t) i ≤ 128*Stay.traceMass :=
    ((connector_trace a t).1.sum_le_tsum T
      (fun i _ => mul_nonneg (norm_nonneg _) (weight_pos (pos _) i).le)).trans (connector_trace a t).2
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hf zero_le_two) hp)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd zero_le_two) hv))
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  exact (single_join (x:=coeff a t k) (c:=main (radiusTime t) k) hs
    (he k) (hg k)).trans_eq (by ring)

end Critical.Tangent.Cubic.Feed.Scalar
