import Critical.AnnulusFreeGradientSeed
import Critical.AnnulusFreeGradientTilt
import Critical.SpatialFourthNoisePath

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradBeamSupportFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
variable {z z' : ℕ → Ω}
set_option Elab.async false
variable {k J : ℕ} {C F q₀ ρ I T : ℝ}
open Spatial.Gate

open Spatial.Fourth Tangent.FreeSum
variable {κ r a : ℝ} {i : ℕ}
local notation "τ" => s.grid.t (j+1)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₁" => Real.sqrt (τ)

open Tangent.Cylindrical.Channel Tangent.Cylindrical.Local Metric
variable {n : ℕ}

theorem jitter_support (hj : j+1 < n) (x y : UnitTorus) (d : Directions n) (R : ℝ)
    (hy : h.jitterSheet (coord n) j z (beams n x R d) y ≠ 0) :
    dist y x ≤ (r₁)*m.d.φ.radius + R := by
  by_contra! hdist
  have hc : Supported (coord n (j+1) (beams n x R d)) (closedBall x R) := by
    let f := shutter n x R
    let i : Fin n := ⟨j+1,hj⟩
    have hh := f.mem.mp (f.space.orthogonalProjection d).property i
    rw [show coord n (j+1) = coord n i.val from rfl,coord_apply]
    exact hh
  have he : h.bareSpot (coord n) (j+1) (beams n x R d) y = 0 := by
    have ht := m.d.φ.test_zero_outside_enlargedBall (Real.sqrt_pos.mpr (s.grid.pos (j+1))) y 0
      (mem_closedBall_self (x:=y) le_rfl)
    rw [zero_add] at ht
    unfold bareSpot channels
    rw [if_neg (show (Fin.last (j+1)).val ≠ 0 by simp)]
    change ⟪coord n (j+1) (beams n x R d),
      m.d.φ.test (Real.sqrt_pos.mpr (s.grid.pos (j+1))) y⟫_ℝ = 0
    apply separate hc ht
    exact disjoint_left.mpr fun u hu hv => by
      have hh := mem_closedBall.mp hv
      rw [dist_comm] at hh
      linarith only [hdist,hh,mem_closedBall.mp hu,dist_triangle y u x]
  have hu := h.jitter_direction (π:=coord n) (j:=j) (z:=z) (d:=beams n x R d) y
  rw [he,abs_zero,mul_zero] at hu
  exact hy (abs_nonpos_iff.mp hu)

theorem tilt_support {R : ℝ} (ha : 0 ≤ a) (hr : 0 < r)
    (x : UnitTorus) (Q : C(UnitTorus,ℝ)) (hq : ∀ y, Q y ≠ 0 → dist y x ≤ R) :
    ‖tilt (-a) r x Q‖ ≤ Real.exp (a*(R/r))*‖Q‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun y => ?_
  change ‖Real.exp (-(-a)*(dist y x/r))*Q y‖ ≤ _
  rw [neg_neg,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le]
  by_cases hy : Q y = 0
  · rw [hy,norm_zero,mul_zero]
    positivity
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (hq y hy) hr.le) ha)) (Q.norm_coe_le_norm y) (norm_nonneg _)
      (Real.exp_pos _).le

end Room
end Gauge
end Critical.Shield.Method.Vary
