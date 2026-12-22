import Critical.TransitArcMeanRead
import Critical.TransitArcMeanPin

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcMeanBoundSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample (ℕ → Ω)}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

local instance arcMeanBoundFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩


theorem MeanLow.estimate (h : Secure d t a M) (g : Frame d x)
    (hx : ‖x‖ ≤ 1/8) (hu : t ≤ 1) (z : ℕ → Ω)
    (m : MeanLow t i j (switchedColumn d h.positive hx h.small z) A) :
    |Meter.cosine (fun k => residual d t x a k z) i j| ≤ 2101266*A + 524288*‖x-a‖^2 := by
  let V := switchedColumn d h.positive hx h.small z
  let u := fun k : I => refSum t a 0 * entry (mode k) V
  have ha : 0 ≤ A := by
    have hh := (abs_nonneg _).trans (m.near _ (Or.inl rfl))
    linarith only [hh]
  have ht := h.positive
  obtain ⟨hp,hp'⟩ := shape_zero ht hu h.small
  have h₀ : 1/2 ≤ refSum t a 0 := (switchedMass_half ht hx h.small 0).trans_eq
    (switchedMass_zero _ _ _)
  have he : |Meter.cosine u i j| ≤ 18*A := by
    have hc : Meter.cosine u i j = refSum t a 0 * Meter.cosine (fun k => entry (mode k) V) i j := by
      unfold u Meter.cosine
      ring
    rw [hc,abs_mul,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left m.cosine hp.le).trans (by
      linarith only [mul_le_mul_of_nonneg_right hp' ha])
  refine (shape_two_sides (A:=525312*(4*A)+524288*‖x-a‖^2) ?_ ?_ he).trans_eq (by ring)
  · unfold u V
    rw [h.residual_split g hx,symbol_zero,zero_pow (by decide : 2 ≠ 0),zero_div,add_zero,
      sq,mul_div_cancel_right₀ _ hp.ne']
  intro l hl
  have hh := mean_price hp h₀ (refSum_pos ht h.small l) (hl.shape_change ht h.small)
  have hv : |(metricSymbol (x-a) l)^2/switchedMass t x a l| ≤ 524288*‖x-a‖^2 := by
    have hb := switchedMass_half ht hx h.small l
    have hz : 0 < switchedMass t x a l := by linarith only [hb]
    rw [abs_of_nonneg (by positivity : 0 ≤ (metricSymbol (x-a) l)^2/switchedMass t x a l),
      div_le_iff₀ hz]
    have hm := pow_le_pow_left₀ (abs_nonneg _) (hl.mean_metric (x-a)) 2
    rw [sq_abs] at hm
    linarith only [hm,mul_le_mul_of_nonneg_left hb (sq_nonneg ‖x-a‖)]
  rw [h.residual_split g hx,add_sub_right_comm]
  apply (abs_add_le _ _).trans
  refine add_le_add ?_ hv
  unfold u V
  rw [← sub_mul,abs_mul]
  exact mul_le_mul hh (m.near l hl) (abs_nonneg _) (by norm_num)

end Critical.LinearFlow.Meter
