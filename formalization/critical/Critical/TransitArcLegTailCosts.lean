import Critical.TransitArcLegTailWindow

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology
set_option maxHeartbeats 210000

variable {N ξ C α κ M A d : ℝ}



open Tangent.Even

theorem tail_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ}
    (h : TailWindow C α ξ κ N) (hm : 0 ≤ M) (hd : 0 ≤ d) (ha : 0 ≤ A)
    (hu : Bound μ 4 f (A*N^(ξ/64)))
    (hf : Bound μ 4 f (A*(N^C*Real.exp (-α*d)+Real.exp (-M))))
    (hc : Bound μ 4 f (A*(Real.exp (C*M)*Real.exp (-α*d)))) :
    Bound μ 4 f (A*(2*N^(ξ/32)*Real.exp (-(2*κ)*d))) := by
  have pair {x y : ℝ} (h₁ : Bound μ 4 f (A*x)) (h₂ : Bound μ 4 f (A*y)) :
      Bound μ 4 f (A*min x y) := by
    rcases le_total x y with he | he
    · rwa [min_eq_left he]
    rwa [min_eq_right he]
  exact (pair hu (pair hf hc)).mono (mul_le_mul_of_nonneg_left
    (h.rates.absorb h.large hm hd (min_le_left _ _)
      ((min_le_right _ _).trans (min_le_left _ _))
      ((min_le_right _ _).trans (min_le_right _ _))) ha)

theorem TailWindow.center (h : TailWindow C α ξ κ N) {d₀ : ℝ} (hd : d₀ ≤ d+2) :
    2*N^(ξ/32)*Real.exp (-(2*κ)*d) ≤ legLimit ξ N*Real.exp (-(2*κ)*d₀) := by
  have hp := zero_lt_one.trans_le h.large
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.price (Real.exp_pos _).le)
  rw [mul_assoc (2*_ : ℝ) (Real.exp _),← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hd h.rates.positive.le]

end Critical.LinearFlow.Meter
