import Critical.TangentThirdFixedApply

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovModePaidInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovModePaidTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f g : H}


namespace Room
open Outer.Modulation Shot RollingNoise.Six
variable (h : s.Room w)




local notation "I" => Grid 4
local notation "e" => torusOperatorMode 1

theorem slot_state (l : I) (p : Fit N A θ) (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (ht : (h.contact hj hy).S = Tangent.Radii.radius N A θ 0 ^ 2)
    (z : ℕ → Ω) :
    ‖state (h.contact hj hy) z (e l)‖ ≤ fixedPrice q B*A := by
  let a := h.contact hj hy
  have he : ‖(e l)‖ = 1 := (torusOperatorMode_orthonormal 1).norm_eq_one _
  have hh : a.S*‖a.b.V z‖ ≤ q.setup.potential*(startFactor B*A) := by
    refine (mul_le_mul_of_nonneg_left (h.bounded hj (restore W z)) a.positive.le).trans ?_
    rw [show a.S*(q.setup.potential/s.startTime) = q.setup.potential*(a.S/s.startTime) by ring]
    exact mul_le_mul_of_nonneg_left (by rw [show a.S = _ from ht];exact radius_ratio s p)
      q.setup.bound
  refine (norm_sub_le _ _).trans ((add_le_add le_rfl ((a.G z).le_of_opNorm_le
    (a.solve z).choose_spec.2 _)).trans ?_)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((a.b.V z).le_opNorm _)
    (div_nonneg a.positive.le q.beta.le))).trans ?_
  rw [he,mul_one,div_mul_eq_mul_div]
  refine (add_le_add (p.positive.le.trans p.low)
    (div_le_div_of_nonneg_right hh q.beta.le)).trans_eq ?_
  unfold fixedPrice
  ring

theorem pay_slot_excess (i k : I) (hw : ∀ᶠ u in 𝓝 w, s.Room u) (p : Fit N A θ)
    (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (ht : (h.contact hj hy).S = Tangent.Radii.radius N A θ 0 ^ 2)
    (hu : β ≤ 1) (hx : 2 ≤ allowance β A)
    (hh : fixedPrice q B*A ≤ allowance β A)
    (hj' : (1+amplification m)^j ≤ allowance β A)
    (he : E ⊆ h.safe j)
    (hp : Paid (Seed.product P) (Eᶜ.indicator
      (fun z => ((h.safe j).indicator (h.weightAt v) z)^2)) (2*Real.exp (-800*A))) :
    let a := h.contact hj hy
    let V := fun z => variation a (h.earlierJet j v z) z (e i) (e k)
    Paid (Seed.product P) (fun z => ‖(h.safe j).indicator V z - E.indicator V z‖^2)
      (Real.exp (-100*A)^2) := by
  intro a V
  let X := allowance β A
  have hX : 0 < X := Real.exp_pos _
  have h₀ : (X^4)^2 * (2*Real.exp (-800*A)) ≤ Real.exp (-100*A)^2 := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (sq_nonneg _))
      (Real.exp_pos _).le).trans ?_
    unfold X allowance
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,
      ← Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith only [s.pos,mul_le_mul_of_nonneg_right hu s.pos.le]
  refine ((hp.mul (sq_nonneg (X^4))).raise h₀).mono ?_
  filter_upwards [h.speed_bound hw v hj] with z hz
  rw [abs_of_nonneg (sq_nonneg _)]
  by_cases hs : z ∈ h.safe j
  · rw [indicator_of_mem hs]
    by_cases h₁ : z ∈ E
    · rw [indicator_of_mem h₁,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      exact abs_nonneg _
    rw [indicator_of_not_mem h₁,sub_zero,indicator_of_mem (show z ∈ Eᶜ from h₁),
      indicator_of_mem hs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),← mul_pow]
    have hs' := (h.slot_state i p hj hy ht z).trans hh
    have hs'' := (h.slot_state k p hj hy ht z).trans hh
    have hg : 0 ≤ h.weightAt v z := (norm_nonneg _).trans (le_max_right _ _)
    have h₁' : ‖h.earlierJet j v z‖ ≤ X*X*h.weightAt v z :=
      (hz (h.safe_good hs)).trans (mul_le_mul_of_nonneg_right (mul_le_mul hx hj'
        (by have := amplification_nonneg m;positivity) hX.le) hg)
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
      ((mul_le_mul hs' (((h.earlierJet j v z).le_opNorm _).trans
        (mul_le_mul h₁' hs'' (norm_nonneg _) (by positivity))) (norm_nonneg _) hX.le).trans_eq
        (by ring))) 2
  rw [indicator_of_not_mem hs,indicator_of_not_mem (mt (@he z) hs),sub_zero,
    norm_zero,zero_pow (by decide : 2 ≠ 0)]
  exact abs_nonneg _

end Room
end Gauge
end Critical.Shield.Method.Vary

