import Critical.AnnulusFreeGradientCharges
import Critical.AnnulusFreeGradientJump
import Critical.AnnulusFreeAperturePrice
import Critical.AnnulusEvenCap

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance crudeJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance crudeJumpSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance crudeJumpBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel Local FreeSum Even Metric Shot
local notation "Atom" => UnitTorus × UnitTorus
variable {n k : ℕ} {a : Contact (ℕ → Ω) β} {κ r Y G : ℝ} {z : ℕ → Ω}

/-- Spatial estimate at a single observation radius, uniform in the direction.
The index of the last noise coordinate may come from either grid. -/
def LocalJump (n k : ℕ) (z : ℕ → Ω) (a : Contact (ℕ → Ω) β) (κ r G : ℝ) : Prop :=
  ∀ (p : Atom) (x : UnitTorus) (u : Directions n),
    (∀ i, Supported (u i) (closedBall x (2*r))) →
      ‖Reading.jump a z (h.jointRate (coord n) k z u) p‖ ≤
        G * (Real.exp (-κ*(dist x p.1/r)) * ‖u‖)

private theorem local_price {d : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (hd : d ≤ 4*r) :
    1 ≤ Real.exp (4*κ) * Real.exp (-κ*(d/r)) := by
  rw [←Real.exp_add,Real.one_le_exp_iff]
  have hw := mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mpr hd) hκ
  linarith only [hw]

/-- At the center use the unrestricted derivative. For remote inputs
the projection fixes every direction supported on its own ball. -/
theorem local_jump (n : ℕ) (hk : k ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe k →
      ∀ (a : Contact (ℕ → Ω) β) {κ r Y : ℝ}, 0 < κ → 0 < r → a.S = r^2 → 0 ≤ Y →
        h.GradientCharges (coord n) k z a (show 0 < a.S/16 by linarith only [a.positive])
          κ r (Y/r^6) (fun x u => beams n x (2*r) u) (4*r) →
        h.LocalJump n k z a κ r (Real.exp (4*κ)*Y) := by
  filter_upwards [h.gradient_charges (coord n) hk] with z hz
  intro hs a κ r Y hκ hr ha hY hc p x u hu
  obtain ⟨hall,hfar⟩ := hz hs a (show 0 < a.S/16 by linarith only [a.positive])
    hκ.le hr (show 0 ≤ Y/r^6 by positivity) (show 2*r ≤ 4*r by linarith) hc
  have he : a.S^3*(Y/r^6) = Y := by rw [ha,←pow_mul]; norm_num; field_simp
  rw [pulse_jump_eq]
  have hp := a.positive
  by_cases hx : 4*r < dist x p.1
  · have hs' := hfar x p.1 hx u p (by rw [dist_self]; positivity)
    dsimp only at hs'
    rw [beams_fix hu] at hs'
    have hw : Real.exp (-κ*(dist p.1 p.2/r)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hκ.le) (div_nonneg dist_nonneg hr.le))
    refine (mul_le_mul_of_nonneg_left (hs'.trans (mul_le_of_le_one_right
      (by positivity) hw)) (by positivity : 0 ≤ a.S^3)).trans ?_
    rw [←mul_assoc,←mul_assoc,he]
    calc
      _ = 1*Y * (Real.exp (-κ*(dist x p.1/r))*‖u‖) := by ring
      _ ≤ _ := by gcongr; exact Real.one_le_exp_iff.mpr (by positivity)
  have hw : Real.exp (-(2*κ)*(dist p.1 p.2/r)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (div_nonneg dist_nonneg hr.le))
  refine (mul_le_mul_of_nonneg_left ((hall u p).trans (mul_le_of_le_one_right
    (by positivity) hw)) (by positivity : 0 ≤ a.S^3)).trans ?_
  rw [←mul_assoc,he]
  refine (le_mul_of_one_le_left (mul_nonneg hY (norm_nonneg u))
    (local_price hκ.le hr (le_of_not_gt hx))).trans_eq ?_
  ring

variable {h}

theorem LocalJump.parts (hh : h.LocalJump n k z a κ r G) (p : Atom)
    {ι : Type*} (I : Finset ι) (x : ι → UnitTorus) (U : ι → Directions n)
    (u : Directions n) (hu : ∑ j ∈ I, U j = u)
    (hs : ∀ j ∈ I, ∀ i, Supported (U j i) (closedBall (x j) (2*r))) :
    ‖Reading.jump a z (h.jointRate (coord n) k z u) p‖ ≤
      G * ∑ j ∈ I, Real.exp (-κ*(dist (x j) p.1/r)) * ‖U j‖ := by
  have he : Reading.jump a z (h.jointRate (coord n) k z u) p =
      ∑ j ∈ I, Reading.jump a z (h.jointRate (coord n) k z (U j)) p := by
    rw [←hu]
    simp only [Reading.jump,map_sum,ContinuousLinearMap.sum_apply,inner_sum,Finset.mul_sum]
  rw [he,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => hh p (x j) (U j) (hs j hj))

end Room
end Gauge
end Critical.Shield.Method.Vary
