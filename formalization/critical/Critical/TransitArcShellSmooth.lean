import Critical.TransitArcShellNorm
import Critical.TransitArcShellRapid
import Critical.TransitArcShellBracket

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcShellSmoothFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcShellSmoothTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

open Shield.Alarm Shield.Alarm.Mass Seed Set
variable {w κ : ℝ} {x y : UnitTorus} {b : Seed.Cover w}

open Residual
def shellFactor (κ : ℝ) :=
  packing κ + 128*(2+2/κ)*packing (κ/2) +
    128^2*(2+2/κ)*(2+2/(κ/2))*packing (κ/2/2)

theorem SpatialPair.smooth (h : SpatialPair M w κ A) (ha : 0 ≤ A)
    (hw : 0 < w) (hu : w ≤ 1) (hc : 0 < κ)
    (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    SmoothAt (shift k) M w (A*shellFactor κ) := by
  have he : SpatialPair (bracket (shift k) M) w (κ/2) (128*w*A*(2+2/κ)) :=
    fun {_ _ _ _} hu hv => h.next k ha hw hc hk hu hv
  have hf : SpatialPair (double (shift k) M) w (κ/2/2)
      (128*w*(128*w*A*(2+2/κ))*(2+2/(κ/2))) :=
    fun {_ _ _ _} hu hv => he.next k (by positivity) hw (half_pos hc) hk hu hv
  have h₀ := h.norm ha hw hu hc
  have h₁ := he.norm (by positivity) hw hu (half_pos hc)
  have h₂ := hf.norm (by positivity) hw hu (half_pos (half_pos hc))
  have p := packing_nonneg κ
  have p' := packing_nonneg (κ/2)
  have p'' := packing_nonneg (κ/2/2)
  unfold shellFactor
  constructor
  · exact h₀.trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))) ha)
  · refine h₁.trans ?_
    rw [← mul_assoc w A]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left p).trans (le_add_of_nonneg_right (by positivity))) (by positivity))
    exact le_of_eq (by ring)
  · refine h₂.trans ?_
    rw [← mul_assoc (w^2) A]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) (by positivity))
    exact le_of_eq (by ring)

theorem rapid_modulation (h : Rapid M w C κ) (ha : 0 ≤ C)
    (hw : 0 < w) (hu : w ≤ 1) (hc : 0 < κ)
    (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    SmoothAt (shift k) M w ((C*Real.exp (8*κ)*shellFactor κ)*w^2) := by
  rw [show (C*Real.exp (8*κ)*shellFactor κ)*w^2 = (w^2*C*Real.exp (8*κ))*shellFactor κ by ring]
  have h' : SpatialPair M w κ (w^2*C*Real.exp (8*κ)) :=
    fun {_ _ _ _} hv hg => shell_rapid h hw hv hg
  exact h'.smooth k (by positivity) hw hu hc hk

end Critical.Trajectory.FirstContact.Outer.Modulation
