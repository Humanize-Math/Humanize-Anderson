import PaperAlignment.EarlierNearSum

/-! For local comparison, split cells at half the radius and retain half the spatial exponential in both cases. -/

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance iEarlierNearPairMeasurable : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance iEarlierNearPairBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel Local FreeSum Even Metric Shot
local notation "Atom" => UnitTorus × UnitTorus
variable {n k : ℕ} {a : Contact (ℕ → Ω) β} {κ r Y G : ℝ} {z : ℕ → Ω}

variable {h} {ι : Type*} {μ : Measure (ℕ → Ω)} {d : ℕ}



variable {α : Type*} [MeasurableSpace α] {ρ : Measure α}


variable {D m₀ : ℝ} {p : Atom} {v u : Directions n} {z' : ℕ → Ω}

theorem motion_gradient_change (hG : 0 ≤ G)
    (hr : 0 < r) (hk : 0 ≤ κ) (hd : D ≤ κ*(m₀/2))
    (hl : h.LocalJump n k z a κ r G) (hl' : h.LocalJump n k z' a κ r G)
    (hc : ∀ t : Directions n, ‖Reading.jump a z (h.jointRate (coord n) k z t) p -
      Reading.jump a z' (h.jointRate (coord n) k z' t) p‖ ≤ G * ‖t‖ * Real.exp (-D))
    (x : UnitTorus) (hu : ∀ i, Supported (u i) (closedBall x (2*r)))
    (hv : ∀ i, Supported (v i) (closedBall x (2*r)))
    (he : dist x p.1 ≤ m₀*r/2 → u = v) :
    ‖Reading.jump a z (h.jointRate (coord n) k z u) p -
      Reading.jump a z' (h.jointRate (coord n) k z' v) p‖ ≤
      (G*Real.exp (-(D/2))) * (Real.exp (-(κ/2)*(dist x p.1/r)) * (‖u‖+‖v‖)) := by
  let L := G*(‖u‖+‖v‖)
  have hL : 0 ≤ L := by unfold L; positivity
  let f := ‖Reading.jump a z (h.jointRate (coord n) k z u) p -
    Reading.jump a z' (h.jointRate (coord n) k z' v) p‖
  have hh : f ≤ L*Real.exp (-(κ*(dist x p.1/r))) := by
    refine (norm_sub_le _ _).trans ((add_le_add (hl p x u hu) (hl' p x v hv)).trans_eq ?_)
    unfold L
    rw [neg_mul]
    ring
  have hh' : f ≤ L*Real.exp (-D) := by
    rcases le_or_gt (dist x p.1) (m₀*r/2) with hx|hx
    · unfold f
      rw [← he hx]
      exact (hc u).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg v)) hG)
        (Real.exp_pos _).le)
    have h₁ : m₀/2 ≤ dist x p.1/r := (le_div_iff₀ hr).mpr (by linarith only [hx])
    exact hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (hd.trans (mul_le_mul_of_nonneg_left h₁ hk)))) hL)
  refine (motion_min_decay hL hh' hh).trans_eq ?_
  unfold L
  rw [show -(κ*(dist x p.1/r)/2) = -(κ/2)*(dist x p.1/r) by ring]
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary