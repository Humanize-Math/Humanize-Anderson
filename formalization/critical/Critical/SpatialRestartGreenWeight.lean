import Critical.SpatialWeights
import Critical.AnnulusDriftDefect
import Critical.TangentThermalPreleg
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board.Green
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal ENNReal InnerProductSpace ContinuousMap
local instance greenWeightFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 90000
local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "Fn" => C(UnitTorus, ℝ)
local notation "PT" => UnitTorus × UnitTorus
open Shot.Thermal Tangent Decay
variable {Y : Type} [MeasurableSpace Y] {β τ r κ C D L : ℝ} {a b : Contact Y β}

theorem weight_reverse (ψ : Fn) (u : UV) : Decay.weight ψ (Decay.weight (-ψ) u) = u := by
  simpa only [neg_neg] using weight_cancel (-ψ) u

/-- Duality reverses the weight in the free Green estimate. -/
theorem inverse_growth {T : Op} {ψ : Fn} (hc : 0 ≤ C)
    (hs : ∀ u v : UV, ⟪T u,v⟫_ℂ = ⟪u,T v⟫_ℂ)
    (ht : ∀ u, ‖Decay.weight ψ (T u)‖ ≤ C*‖Decay.weight ψ u‖) (f : UV) :
    ‖Decay.weight (-ψ) (T f)‖ ≤ C*‖Decay.weight (-ψ) f‖ := by
  let g := Decay.weight (-ψ) (T f)
  by_cases hg : g = 0
  · change ‖g‖ ≤ _
    rw [hg,norm_zero]
    positivity
  have he : ⟪Decay.weight (-ψ) f,Decay.weight ψ (T (Decay.weight (-ψ) g))⟫_ℂ = ⟪g,g⟫_ℂ := by
    rw [weight_sym,weight_reverse,← hs,weight_sym]
  have hi := ht (Decay.weight (-ψ) g)
  rw [weight_reverse] at hi
  refine le_of_mul_le_mul_right ?_ (norm_pos_iff.mpr hg)
  change ‖g‖ * ‖g‖ ≤ _
  rw [← sq,norm_sq_eq_re_inner (𝕜 := ℂ),← he]
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans_eq (by ring)))

theorem short_growth {G : KineticMatrix} (hG : matrixCube G (1/8))
    (hb : b.a = matrixHeat G hG) (hr : b.S ≤ r^2) (hs : Spatial.Smooth r κ C)
    (x : UnitTorus) (f : UV) :
    ‖Decay.weight (screeningDistanceWeight x r κ) (b.a.shortGreen b.s f)‖ ≤
      2*b.S * ‖Decay.weight (screeningDistanceWeight x r κ) f‖ := by
  have he : Mass.green (matrixHeat G hG) b.S = b.a.shortGreen b.s := by
    rw [← hb,Mass.green,Contact.S,RealAxis.HeatSymbol.time,Real.sqrt_sq (Real.exp_pos _).le,
      Real.log_exp,neg_neg]
  have hh (u : UV) := hs.free hG b.positive hr x u
  simp only [he,Spatial.W] at hh
  have hv := inverse_growth (ψ:=Decay.radial x r κ)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) b.positive.le) (b.a.sym_short b.s) hh f
  simp only [Decay.radial,neg_neg] at hv
  exact hv

theorem vapor (ht : 0 < τ) (F : Op) (f : UV) (ψ : Fn) :
    ‖Reading.warmed ht F f‖ ≤ Real.sqrt (Shot.Thermal.energy ht F 0 ψ) * ‖Decay.weight (-ψ) f‖ := by
  have hu := apply_weighted ht F 0 ψ (Decay.weight (-ψ) f)
  dsimp only at hu
  rw [weight_reverse] at hu
  have he (v : UV) : Decay.weight 0 v = v := by
    apply Lp.ext
    filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight 0) v] with y hy
    rw [hy]
    change ((Real.exp 0):ℂ) * v y = v y
    rw [Real.exp_zero,Complex.ofReal_one,one_mul]
  rw [he] at hu
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,Real.sq_sqrt (energy_nn ht F 0 ψ)]
  exact hu

end Critical.Shield.Method.Vary.Gauge.Board.Green
