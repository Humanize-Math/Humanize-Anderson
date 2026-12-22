import Critical.TransitArcScalarFields
import Critical.TransitArcScalarHeatSquare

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


theorem mean_symbol_zero (L : Coordinates.Kinetic) : metricSymbol L 0 = 0 := by
  have he := LinearFlow.Meter.symbol_cost L 0
  simpa [frequency,squareSum,periodicFrequency,gridPoint] using he

theorem NearHeat.inserted (hn : Wide N) (hs : 0 ≤ σ) (hl : ‖L‖ ≤ 1)
    (ha : NearHeat a (4*(H)/N)) (t : ℝ) (k : I) :
    ‖(main (radiusTime t) k - coeff a t k) * (σ:ℂ)*metricSymbol L k‖ ≤ σ*(1/(H)^98) := by
  rw [norm_mul,norm_mul,norm_sub_rev,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs,
    Complex.norm_real,Real.norm_eq_abs]
  exact le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left ((ha.delta hn t k).2 L hl) hs)

theorem MeanSlice.fields (hn : Wide N) (hs : 0 ≤ σ) (hl : ‖L‖ ≤ 1)
    (ha : NearHeat a (4*(H)/N)) (h : MeanSlice μ V N σ r t t L) (k : I) :
    ‖ordinaryField μ V a t k‖ ≤ 12*(1/(H)^91) ∧
    ‖linearField μ V a t σ L k‖ ≤ σ*(14*(1/(H)^28)+12*((H)^14*Real.exp (r-t))) := by
  constructor
  · have h₀ := apply_shade_square (h 0).1 a
    have h₁ := apply_shade_square (h k).1 a
    unfold ordinaryField
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul (2:ℂ),Complex.norm_ofNat,Complex.norm_ofNat]
    linarith only [h₀,h₁]
  let q := coeff a t k * (Feed.B μ V k + (σ:ℂ)*metricSymbol L k)
  let d := ((main (radiusTime t) k:ℂ) - coeff a t k) * (σ:ℂ)*metricSymbol L k
  have h₀ := apply_shade_square (h 0).2 a
  have h₁ := apply_shade_square (h k).2 a
  simp only [mean_symbol_zero,Complex.ofReal_zero,mul_zero,add_zero,sub_self] at h₀
  simp only [sub_self,add_zero] at h₁
  have h₂ := (ha.inserted hn hs hl t k).trans (mul_le_mul_of_nonneg_left
    (cheaper hn (by decide : 28 ≤ 98)) hs)
  rw [show linearField μ V a t σ L k =
    4*(coeff a t 0 * Feed.B μ V 0)+2*q+2*d by unfold linearField kineticField q d;ring]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul (4:ℂ),norm_mul (2:ℂ),norm_mul (2:ℂ),Complex.norm_ofNat,Complex.norm_ofNat]
  unfold q d
  linarith only [h₀,h₁,h₂]

end Critical.Tangent.Cubic.Feed.Scalar
