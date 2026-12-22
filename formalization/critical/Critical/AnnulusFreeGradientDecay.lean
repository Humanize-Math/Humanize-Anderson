import Critical.AnnulusFreeGradientColumn

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance gradientDecayFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance gradientDecaySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance gradientDecayBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}

variable (π : ℕ → H →L[ℝ] RealTorusL2)

open Spatial.Fourth
local notation "V" => UnitTorusL2
local notation "fee" => fun i => q.setup.M / (s.grid.t (i+1))

private theorem distance_decay {r κ : ℝ} (hk : 0 ≤ κ) (hr : 0 < r)
    {c x y e : UnitTorus} (hd : 2 ≤ dist c e/r) (hx : dist x e ≤ r/2) :
    Real.exp (-(4*κ)*(dist y c/r)) * Real.exp (2*κ*(dist c e/r)) *
      Real.exp (-(8*κ)*(dist x y/r)) ≤
      Real.exp (-κ*(dist c e/r)) * Real.exp (-κ*(dist x y/r)) := by
  have hh : dist c e/r ≤ dist y c/r + dist x y/r + 1/2 := by
    have hu := dist_triangle c y e
    have hv := dist_triangle y x e
    rw [dist_comm c y] at hu
    rw [dist_comm y x] at hv
    rw [←add_div]
    exact (div_le_div_of_nonneg_right
      (show dist c e ≤ dist y c + dist x y + r/2 by linarith only [hu,hv,hx]) hr.le).trans_eq
      (by rw [add_div,div_right_comm r,div_self hr.ne'])
  have he : 3*(dist c e/r) ≤ 4*(dist y c/r)+7*(dist x y/r) :=
    by linarith only [hh,hd,div_nonneg (dist_nonneg (x:=x) (y:=y)) hr.le]
  rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left he hk]

theorem fee_direct_decay {k : ℕ} (d : H) (C : ℝ) (F : ℕ → ℝ)
    {r κ c D : ℝ} (hk : 0 ≤ κ) (hr : 0 < r) (hc : 0 ≤ c) (hd : 0 ≤ D)
    (x y : UnitTorus)
    (hfee : c * (|w.2.1.2.1| *‖π 0 d‖*Real.sqrt C +
      ∑ i ∈ Finset.range k, (fee) i * Spatial.Gate.energy (h.incidence π i z d) *
      Real.sqrt (F i)) ≤ D) :
    c * h.weighted_fee π k z d (4*κ) r y C F * Real.exp (-(8*κ)*(dist x y/r)) ≤
      D * Real.exp (-(2*κ)*(dist x y/r)) := by
  have hu := mul_le_mul_of_nonneg_left (h.fee_direct π (k:=k) (z:=z)
    d C F (by positivity : 0 ≤ 4*κ) hr y) hc
  refine mul_le_mul (hu.trans hfee) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hd
  exact mul_le_mul_of_nonneg_right (by linarith only [hk])
    (div_nonneg dist_nonneg hr.le)

theorem fee_remote_decay {k : ℕ} (d : H) (C : ℝ) (F : ℕ → ℝ)
    {r κ c D : ℝ} (hk : 0 ≤ κ) (hr : 0 < r) (hc : 0 ≤ c) (hd : 0 ≤ D)
    {b x y e : UnitTorus} (hb : 2 ≤ dist b e/r) (hx : dist x e ≤ r/2)
    (hfee : c * h.weighted_fee π k z d (-(4*κ)) r b C F ≤
      D * Real.exp (2*κ*(dist b e/r))) :
    c * h.weighted_fee π k z d (4*κ) r y C F * Real.exp (-(8*κ)*(dist x y/r)) ≤
      D * Real.exp (-κ*(dist b e/r)) * Real.exp (-κ*(dist x y/r)) := by
  have hu := mul_le_mul_of_nonneg_left (h.fee_far π (k:=k) (z:=z)
    d C F (by positivity : 0 ≤ 4*κ) hr y b) hc
  rw [mul_left_comm c] at hu
  refine (mul_le_mul_of_nonneg_right (hu.trans
    (mul_le_mul_of_nonneg_left hfee (Real.exp_pos _).le)) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm _ D,mul_assoc D,mul_assoc D]
  exact mul_le_mul_of_nonneg_left (distance_decay hk hr hb hx) hd

end Room
end Gauge
end Critical.Shield.Method.Vary
