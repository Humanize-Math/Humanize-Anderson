import Critical.TangentThirdDuhamel


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowTraceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

/-! Coordinatewise logarithmic heat differentiation. The inserted
connector is retained as a convergent Fourier series. Subsequent product
rules apply before summing, so only finitely many cumulant expansions are
needed and the measured seminorm is never differentiated. -/

def coeff (a : RealAxis.HeatSymbol) (t : ℝ) (k : I) : ℂ := multiplier a t k

structure Trace (a : RealAxis.HeatSymbol) (t : ℝ) (f : ℝ → ℂ) (F : I → ℂ) : Prop where
  diff : DifferentiableAt ℝ f t
  series : HasSum (fun k => coeff a t k * F k) (deriv f t)

namespace Trace
variable {f g : ℝ → ℂ} {F G : I → ℂ} (h : Trace a t f F) (u : Trace a t g G)
include h

theorem derivative : HasDerivAt f (∑' k, coeff a t k * F k) t := by
  rw [h.series.tsum_eq]
  exact h.diff.hasDerivAt

theorem congr (he : ∀ k, F k = G k) : Trace a t f G := funext he ▸ h

include u in
theorem add : Trace a t (fun s => f s+g s) (fun k => F k+G k) := by
  refine ⟨h.diff.add u.diff,?_⟩
  rw [deriv_add h.diff u.diff]
  exact (h.series.add u.series).congr_fun (fun k => by simp [mul_add])

include u in
theorem sub : Trace a t (fun s => f s-g s) (fun k => F k-G k) := by
  refine ⟨h.diff.sub u.diff,?_⟩
  rw [deriv_sub h.diff u.diff]
  exact (h.series.sub u.series).congr_fun (fun k => by simp [mul_sub])

include u in
theorem mul : Trace a t (fun s => f s*g s) (fun k => F k*g t+f t*G k) := by
  refine ⟨h.diff.mul u.diff,?_⟩
  rw [deriv_mul h.diff u.diff]
  exact ((h.series.mul_right (g t)).add (u.series.mul_left (f t))).congr_fun
    (fun k => by ring)

theorem scale (c : ℂ) : Trace a t (fun s => c*f s) (fun k => c*F k) := by
  refine ⟨h.diff.const_mul c,?_⟩
  rw [deriv_const_mul _ h.diff]
  exact (h.series.mul_left c).congr_fun (fun k => by ring)
end Trace

end Critical.Tangent.Cubic
