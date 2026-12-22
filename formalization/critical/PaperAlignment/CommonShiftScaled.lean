import PaperAlignment.CommonShiftTape

/-! Spatial localization for a pair of smoothed entries at any fixed width. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonShiftScaledFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open RealAxis RealAxis.HeatSymbol MatrixSmoothing
namespace Comparison
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus
variable {σ r γ A : ℝ} (hσ : 0 < σ) (hu : σ ≤ 1)

open Decay Decay.MatrixLine Trajectory.FirstContact.Contact
open Alarm.OffBall.Collar
variable {Ξ : Type} [MeasurableSpace Ξ]

open Stay.Source.EndpointKernel Cluster


variable {D d c θ w : ℝ} {F H : Tape j → Pair → ℂ}

theorem powers_bound {X Y Z : ℝ} (h : 0 ≤ X) (hθ : 0 ≤ θ) (ht : θ ≤ 1) (ha : X ≤ Y)
    (hb : X ≤ Z) : X ≤ Y^θ*Z^(1-θ) := by
  refine le_trans (le_of_eq ?_) (mul_le_mul (Real.rpow_le_rpow h ha hθ)
    (Real.rpow_le_rpow h hb (sub_nonneg.mpr ht))
    (Real.rpow_nonneg h _) (Real.rpow_nonneg (h.trans ha) _))
  rw [←Real.rpow_add' h (by linarith),add_sub_cancel,Real.rpow_one]

theorem scaled_cost {X u : ℝ} (h : 0 ≤ X) (hθ : 0 ≤ θ) (ht : θ ≤ 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (ha : X ≤ D*d) (hb : X ≤ C*Real.exp (-(c*u))) :
    X ≤ D^θ*C^(1-θ)*d^θ * Real.exp (-(c*(1-θ)*u)) := by
  refine (powers_bound h hθ ht ha hb).trans_eq ?_
  rw [Real.mul_rpow hD hd,Real.mul_rpow hC (Real.exp_pos _).le,← Real.exp_mul,
    show -(c*u)*(1-θ)=-(c*(1-θ)*u) by ring]
  ring

theorem ScaledKernel.delta (h : ScaledKernel F w A C c) (h' : ScaledKernel H w A C c)
    (hθ : 0 ≤ θ) (ht : θ ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D) (hd : 0 ≤ d)
    (he : ∀ z u, ‖F z u - H z u‖ ≤ D*d) :
    ScaledKernel (fun z u => F z u-H z u) w A
      ((2*D)^θ*(2*C)^(1-θ)*d^θ) (c*(1-θ)) := by
  refine ⟨fun p => (h.meas p).sub (h'.meas p),?_,?_⟩
  · intro z x v
    refine scaled_cost (norm_nonneg _) hθ ht (by positivity) (by positivity) hd
      ((he z (x,v)).trans (mul_le_mul_of_nonneg_right (by linarith only [hD]) hd)) ?_
    exact (norm_sub_le _ _).trans ((add_le_add (h.size z x v) (h'.size z x v)).trans_eq (by ring))
  intro R hr z t x hx v
  refine scaled_cost (norm_nonneg _) hθ ht (by positivity) (by positivity) hd ?_ ?_
  · exact (norm_sub_le _ _).trans ((add_le_add (he z (x,v)) (he t (x,v))).trans_eq (by ring))
  rw [sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans ((add_le_add (h.localize hr hx v)
    (h'.localize hr hx v)).trans_eq (by ring))

end Comparison
end Critical.Shield.Reset
