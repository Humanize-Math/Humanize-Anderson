import Critical.TransitArcMeanBound
import Critical.TransitArcPinMeasured
import Critical.TransitArcMeanPin

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcMeanCoefficientSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample (ℕ → Ω)}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

local instance arcMeanCoefficientFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩



theorem Switched.ref_gap (h : Switched i j k) (ht : 0 < t)
    (hx : ‖x‖ ≤ 1/8) (ha : ‖a‖ ≤ 1/8) :
    |refSum t a k - refSum t x k| ≤ 1024*‖x-a‖ := by
  have he : |refSymbol a k-refSymbol x k| ≤ 512*‖x-a‖ := by
    rw [abs_sub_comm,symbol_sub]
    exact h.mean_metric _
  rw [refSum,refSum,add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add he
    ((shape_shift_gap ht (refSymbol_pos ha k) (refSymbol_pos hx k)).trans he)).trans_eq (by ring))

private theorem ref_pair (ht : 0 < t) (hp : 0 < p) (hq : 0 < q)
    (hp' : t*p ≤ 256) (hq' : t*q ≤ 256) (he : |p-q| ≤ A) :
    |p^2-q^2| ≤ A*(512/t) := by
  rw [sq_sub_sq,abs_mul,abs_of_pos (add_pos hp hq),mul_comm]
  exact mul_le_mul he ((le_div_iff₀ ht).mpr (by linarith only [hp',hq']))
    (add_pos hp hq).le ((abs_nonneg _).trans he)

theorem MeanLow.difference (h : MeanLow t i j T A) (g : MeanLow t i j (U-T) B)
    (ht : 0 < t) (hu : t ≤ 1) (hx : ‖x‖ ≤ 1/8) (ha : ‖a‖ ≤ 1/8) :
    |Meter.cosine (fun k => differential (mode k) (refSum t a k) U -
      differential (mode k) (refSum t x k) T) i j| ≤
        2097152*‖x-a‖/t*A + 1048612/t*B := by
  have hb : 0 ≤ B := by
    have hh := (abs_nonneg _).trans (g.near _ (Or.inl rfl))
    linarith only [hh]
  let v := fun k : I => (refSum t a 0)^2*entry (mode k) (U-T)
  obtain ⟨hp,hp'⟩ := shape_zero ht hu ha
  have hv : |Meter.cosine v i j| ≤ 36/t*B := by
    have he : Meter.cosine v i j = (refSum t a 0)^2*Meter.cosine (fun l => entry (mode l) (U-T)) i j := by
      unfold v Meter.cosine
      ring
    rw [he,abs_mul,abs_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left g.cosine (sq_nonneg _)).trans ?_
    have h₀ := pow_le_pow_left₀ (mul_pos ht hp).le hp' 2
    rw [div_mul_eq_mul_div,le_div_iff₀ ht]
    linarith only [mul_le_mul_of_nonneg_right h₀ hb]
  have hsub (l : I) : entry (mode l) (U-T) = entry (mode l) U - entry (mode l) T := by
    rw [entry,ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re]
    rfl
  refine (shape_two_sides (A:=2097152*‖x-a‖/t*A+1048576/t*B) ?_ ?_ hv).trans_eq (by ring)
  · have he : refSum t a 0 = refSum t x 0 := by
      simp [refSum,refShift,refSymbol,Modes.matrixSymbol,Modes.matrixForm,periodicFrequency]
    unfold v differential
    rw [he,hsub,mul_sub]
  intro l hl
  have h₁ := ref_pair ht (refSum_pos ht ha l) (refSum_pos ht hx l) (hl.price ht hu ha)
    (hl.price ht hu hx) (hl.ref_gap ht hx ha)
  have h₂ := ref_pair ht (refSum_pos ht ha l) hp (hl.price ht hu ha)
    (hp'.trans (by norm_num)) (hl.shape_change ht ha)
  have he : differential (mode l) (refSum t a l) U - differential (mode l) (refSum t x l) T - v l =
      ((refSum t a l)^2-(refSum t x l)^2)*entry (mode l) T +
      ((refSum t a l)^2-(refSum t a 0)^2)*entry (mode l) (U-T) := by
    unfold v differential
    rw [hsub]
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h₁ (h.near l hl) (abs_nonneg _) (by positivity))
    (mul_le_mul h₂ (g.near l hl) (abs_nonneg _) (by positivity))).trans_eq (by ring)

end Critical.LinearFlow.Meter
