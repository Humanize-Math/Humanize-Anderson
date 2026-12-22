import Critical.AnnulusFreeShutter
import Critical.AnnulusBallFootprint
import Critical.AnnulusFreeGradientHeated

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance gradientSeedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i k : ℕ} (h : s.Room w)
  {z : ℕ → Ω} {r b C : ℝ}
local notation "ν" => (volume : Measure UnitTorus)
local notation "r₀" => Real.sqrt (s.grid.t (i+1))

open Spatial.Fourth Tangent.FreeSum
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

open Tangent.Cylindrical Tangent.Cylindrical.Channel Tangent.Cylindrical.Local Metric
variable {n : ℕ} [NeZero n] {R L : ℝ}

theorem centre_support (x y : UnitTorus) (d : Directions n) (R : ℝ)
    (hy : h.seedSheet (coord n) (beams n x R d) y ≠ 0) :
    dist y x ≤ h.data.i.ε * φ.radius + R := by
  by_contra! hdist
  apply hy
  rw [seedSheet,ContinuousMap.smul_apply]
  have hc : Supported (coord n 0 (beams n x R d)) (closedBall x R) := by
    let f := shutter n x R
    let i : Fin n := ⟨0,NeZero.pos _⟩
    have hh := f.mem.mp (f.space.orthogonalProjection d).property i
    rw [show coord n 0 = coord n i.val from rfl,coord_apply]
    exact hh
  have ht := φ.test_zero_outside_enlargedBall h.data.i.positive y 0
    (mem_closedBall_self (x:=y) le_rfl)
  rw [zero_add] at ht
  change (-w.2.1.2.1) • ⟪coord n 0 (beams n x R d),φ.test h.data.i.positive y⟫_ℝ = _
  rw [separate hc ht,smul_zero]
  refine disjoint_left.mpr fun z hz hy => ?_
  have h₁ := mem_closedBall.mp hy
  rw [dist_comm] at h₁
  linarith only [hdist,h₁,mem_closedBall.mp hz,dist_triangle y z x]

theorem projected_seed (L : ℝ) (hk : 0 < κ) (hr : 0 < r)
    (hε : h.data.i.ε * φ.radius ≤ r) (x y : UnitTorus)
    (hd : L < dist x y) (d : Directions n) :
    weightedEnergy (-(4*κ)) r x (h.seedSheet (coord n) (beams n x (L/2) d)) ≤
      Real.exp (4*κ)*|w.2.1.2.1| * (‖d‖*Real.exp (2*κ*(dist x y/r))) := by
  have hd' : ‖coord n 0 (beams n x (L/2) d)‖ ≤ ‖d‖ := by
    refine ((coord n 0).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (coord_le _ _)).trans ?_)
    exact ((beams n x (L/2)).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (beam_norm _ _ _))
  have hc : Real.exp (4*κ*((h.data.i.ε * φ.radius + L/2)/r)) ≤
      Real.exp (4*κ)*Real.exp (2*κ*(dist x y/r)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    rw [add_div,show L/2/r = L/r/2 by ring]
    have h₀ := (div_le_one hr).mpr hε
    have h₁ := div_le_div_of_nonneg_right hd.le hr.le
    nlinarith only [mul_le_mul_of_nonneg_left h₀ hk.le,mul_le_mul_of_nonneg_left h₁ hk.le]
  refine (bill_supported (by positivity : 0 ≤ 4*κ) hr x _
    (fun z hz => h.centre_support x z d (L/2) hz)).trans ?_
  refine (mul_le_mul hc ((h.seedSheet_energy (coord n) _).trans
    (mul_le_mul_of_nonneg_left hd' (abs_nonneg _))) (Spatial.Gate.energy_nn _) (by positivity)).trans_eq ?_
  ring

end Gauge.Room
end Critical.Shield.Method.Vary
