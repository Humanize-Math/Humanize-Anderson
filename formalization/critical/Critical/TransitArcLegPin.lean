import Critical.TransitArcLegDifference

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcLegPinSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

variable {μ : Measure Ω} {κ δ : ℝ}
open Trajectory.FirstContact.Outer.Residual


variable {P : Ω → Op} {H N : ℝ} {D : Ω → ℝ}

open Seed Shield.Alarm.Mass
variable {b : Seed.Cover (Real.sqrt t)} {W : Fin b.n → ℝ}

variable [IsProbabilityMeasure μ] {Z : Fin b.n → Ω → ℝ}


variable {V S : Op} {c : ℝ}

theorem Pinned.center (h : Pinned (modShift k) U (mode (-k)) w A) (hu : w ≤ 1) :
    ‖U (mode 0)‖ ≤ 2*A := by
  have ha := (norm_nonneg _).trans h.zero
  have he := h.one
  rw [bracket,ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,shift_apply,add_neg_cancel] at he
  have ht : ‖modShift k (U (mode (-k)))‖ ≤ A := ((modShift k).le_of_opNorm_le (shift_norm k) (U (mode (-k)))).trans
    (by rw [one_mul]; exact h.zero)
  rw [← sub_add_cancel (U (mode 0)) (modShift k (U (mode (-k))))]
  exact (norm_add_le _ _).trans
    ((add_le_add he ht).trans (by linarith only [mul_le_mul_of_nonneg_right hu ha]))

theorem ThreeValues.pin (h : ThreeValues V k t c) (ht : 0 < t) (hu : t ≤ 1)
    (hp : Pinned (modShift k) (U*V) (mode (-k)) (Real.sqrt t) A) :
    Pinned (modShift k) U (mode (-k)) (Real.sqrt t) (10*A) := by
  have hc : 0 ≤ c := by linarith only [h.lower]
  have ha := (norm_nonneg _).trans hp.zero
  have hw := Real.sqrt_le_one.mpr hu
  have he : ‖1-(c:ℂ)‖ ≤ t := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr h.upper)]
    exact h.loss
  have hh {v : E₀} {r : ℝ} (hb : ‖(c:ℂ) • v‖ ≤ 5*r) : ‖v‖ ≤ 10*r := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hc] at hb
    linarith only [hb,mul_le_mul_of_nonneg_right h.lower (norm_nonneg v)]
  have h₀ := hp.center hw
  constructor
  · exact (h.recover h.minus hp.zero).trans (by linarith only [ha])
  · rw [mul_left_comm]
    apply hh
    rw [h.first]
    refine (norm_sub_le _ _).trans ((add_le_add hp.one
      ((norm_smul_le (1-(c:ℂ)) _).trans (mul_le_mul he h₀ (norm_nonneg _) ht.le))).trans ?_)
    have hw' : t ≤ Real.sqrt t := (Real.sq_sqrt ht.le).symm.le.trans
      (by rw [sq];exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hw)
    linarith only [mul_le_mul_of_nonneg_right hw' ha,mul_nonneg ht.le ha]
  · rw [mul_left_comm]
    apply hh
    rw [h.second]
    have hs : ‖modShift k ((U*V) (mode 0))‖ ≤ 2*A :=
      ((modShift k).le_of_opNorm_le (shift_norm k) _).trans (by rw [one_mul];exact h₀)
    have hx : ‖2*(1-(c:ℂ))‖ ≤ 2*t := by
      rw [norm_mul,Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left he zero_le_two
    refine (norm_add_le _ _).trans ((add_le_add hp.two
      ((norm_smul_le (2*(1-(c:ℂ))) _).trans (mul_le_mul hx hs (norm_nonneg _) (by positivity)))).trans ?_)
    rw [Real.sq_sqrt ht.le]
    exact le_of_eq (by ring)

end Critical.LinearFlow.Meter
