import Critical.TransitArcWeightedNorm
import Critical.TransitArcPinPrice

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcWeightedPinFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcWeightedPinTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4
variable (k : I)

open Shield.Alarm Shield.Alarm.Mass Seed Set
variable {w κ : ℝ} {x y : UnitTorus} {b : Seed.Cover w}


variable {W : Fin b.n → ℝ}

open LinearFlow.Meter

theorem CellDecay.pin (h : CellDecay b M κ A W) (ha : 0 ≤ A) (hW : ∀ i, 1 ≤ W i)
    (hw : 0 < w) (hu : w ≤ 1) (hc : 0 < κ)
    (hk : squareSum (periodicFrequency 1 k) ≤ 128) (u : H)
    (hb : weightedNorm b W u ≤ B) :
    Pinned (shift k) M u w (A*shellFactor κ*B) := by
  have hw' : ∀ i, 0 ≤ W i := fun i => zero_le_one.trans (hW i)
  have he := h.next k ha hw' hw hc hk
  have hf := he.next k (by positivity) hw' hw (half_pos hc) hk
  have hh := ((norm_nonneg _).trans (weighted_dominate hW u)).trans hb
  have h₀ := h.norm ha hW hw hu hc u
  have h₁ := he.norm (by positivity) hW hw hu (half_pos hc) u
  have h₂ := hf.norm (by positivity) hW hw hu (half_pos (half_pos hc)) u
  have p := packing_nonneg κ
  have p' := packing_nonneg (κ/2)
  have p'' := packing_nonneg (κ/2/2)
  unfold shellFactor
  constructor
  · exact h₀.trans (mul_le_mul (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))) ha)
      hb ((norm_nonneg _).trans (weighted_dominate hW _)) (by positivity))
  · refine (h₁.trans (mul_le_mul_of_nonneg_left hb (by positivity))).trans ?_
    rw [← mul_assoc w,← mul_assoc w A]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left p).trans (le_add_of_nonneg_right (by positivity))) (by positivity)) hh)
    exact le_of_eq (by ring)
  · refine (h₂.trans (mul_le_mul_of_nonneg_left hb (by positivity))).trans ?_
    rw [← mul_assoc (w^2),← mul_assoc (w^2) A]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) (by positivity)) hh)
    exact le_of_eq (by ring)

end Critical.Trajectory.FirstContact.Outer.Modulation
