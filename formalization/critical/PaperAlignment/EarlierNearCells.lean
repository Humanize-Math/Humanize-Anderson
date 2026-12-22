import Critical.AnnulusFreeCrudeApply
import PaperAlignment.PowerGradient

/-! Simultaneous summability of the spatial and separation weights of a motion. -/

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
local instance iEarlierNearCellsMeasurable : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance iEarlierNearCellsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel Local FreeSum Even Metric Shot
local notation "Atom" => UnitTorus × UnitTorus
variable {n k : ℕ} {a : Contact (ℕ → Ω) β} {κ r Y G : ℝ} {z : ℕ → Ω}

variable {h} {ι : Type*} {μ : Measure (ℕ → Ω)} {d : ℕ}



variable {α : Type*} [MeasurableSpace α] {ρ : Measure α}

theorem motion_cells_cost {S : α → ℂ} {b : Seed.Cover r} (hd : d ≠ 0) (hG : 0 ≤ G)
    (hr : 0 < r) (hr' : r ≤ 1) (hk : 0 < κ) (p : UnitTorus)
    (U : Fin b.n → α → Directions n)
    (hb : ∀ i, Capped ρ d (U i) Y)
    (hS : ∀ᵐ z ∂ρ, ‖S z‖ ≤ G *
      ∑ i, Real.exp (-κ*(dist (b.center i) p/r)) * ‖U i z‖) :
    Capped ρ d S (G*(packing κ * Y)) := by
  classical
  let c (j : Fin b.n) := Real.exp (-κ*(dist (b.center j) p/r))
  have hc (j) : 0 ≤ c j := (Real.exp_pos _).le
  have he : ∀ j, ∃ f : α → ℝ, Bound ρ d f Y ∧ ∀ᵐ z ∂ρ, ‖U j z‖ ≤ f z := hb
  choose f hf hmaj using he
  have hf' (j) : Bound ρ d (fun z => c j * f j z) (c j * Y) := by
    simpa only [Real.norm_of_nonneg (hc j)] using (hf j).scale (c j)
  have hc' := (Bound.sum (C:=fun j => c j * Y) (T:=fun j z => c j * f j z)
    hd Finset.univ (fun j _ => hf' j)).scale G
  rw [Real.norm_of_nonneg hG,← Finset.sum_mul] at hc'
  refine ⟨_,hc'.mono (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (crudeCell_weight b hr hr' hk p) (hb (b.label p)).pos) hG),?_⟩
  filter_upwards [hS,ae_all_iff.mpr hmaj] with z hz hm
  exact hz.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hm i) (hc i)) hG)

theorem motion_min_decay {F L d g : ℝ} (hL : 0 ≤ L)
    (h : F ≤ L*Real.exp (-d)) (h' : F ≤ L*Real.exp (-g)) :
    F ≤ L*Real.exp (-(d/2))*Real.exp (-(g/2)) := by
  rw [mul_assoc,←Real.exp_add]
  rcases le_total d g with hz|hz
  · exact h'.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hL)
  exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hL)

theorem motion_gradient_pair (hG : 0 ≤ G)
    (hg : h.GlobalJump n k z a κ r G) (hl : h.LocalJump n k z a κ r G)
    (p : Atom) (x : UnitTorus) (u : Directions n)
    (hu : ∀ i, Supported (u i) (closedBall x (2*r))) :
    ‖Reading.jump a z (h.jointRate (coord n) k z u) p‖ ≤
      (G*Real.exp (-κ*(dist p.1 p.2/r))) * (Real.exp (-(κ/2)*(dist x p.1/r)) * ‖u‖) := by
  have hb := hg p u
  have hc := hl p x u hu
  rw [neg_mul] at hb
  rw [←mul_assoc,mul_right_comm,neg_mul] at hc
  refine (motion_min_decay (mul_nonneg hG (norm_nonneg _)) hb hc).trans_eq ?_
  rw [show -(2*κ*(dist p.1 p.2/r)/2) = -κ*(dist p.1 p.2/r) by ring,
    show -(κ*(dist x p.1/r)/2) = -(κ/2)*(dist x p.1/r) by ring]
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary