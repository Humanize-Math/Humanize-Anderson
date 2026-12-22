import Critical.AlarmEndBill

/-! Five bounds on anchored tensors suffice to estimate the full list
of projected scalar tests. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest
open scoped FixedMass ComplexConjugate InnerProductSpace Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 590000

variable {Z : Type} [MeasurableSpace Z] {V D : Z → UnitTorusOperator}
  {a : RealAxis.HeatSymbol} {μ : Measure Z} [IsProbabilityMeasure μ]
  {κ x b R M E T F α : ℝ} {i j k l : Node}
  {X Y U S : Z → ℂ} {c d e f : ℂ}

structure EndpointBounds (μ : Measure Z) (V : Z → UnitTorusOperator)
    (x b R M E T F κ : ℝ) : Prop where
  bound : ∃ J A, HeatBound x κ A ∧ SpatialCost κ J ∧
    Bill κ x J A R (tensor (I := Fin 1) μ V x) ∧
    Bill κ x J A (M/2) (tensor (I := Fin 2) μ V x) ∧
    Bill κ x J A (min E (M/2)) (residualPair μ V x b) ∧
    Bill κ x J A T (tensor (I := Fin 3) μ V x) ∧
    Bill κ x J A F (tensor (I := Fin 4) μ V x)

theorem approx_le {z u : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hz : ‖z‖ ≤ M/2*r) (hu : ‖z-u‖ ≤ min E (M/2)*r) : Approx z u M E r := by
  have he := hu.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hr)
  have hp := (norm_nonneg _).trans hz
  refine ⟨hz.trans (by linarith only [hp]),?_,hu.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hr)⟩
  have hh : ‖u‖ ≤ ‖z‖ + ‖z-u‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le z (z-u)
  linarith only [hz,he,hh]

namespace EndpointBounds
variable (s : EndpointBounds μ V x b R M E T F κ) (h : Inputs V D a x)
include s h

theorem first (hx : Rep V x i X 0) {m : ℕ} (p : Pins ![i] α)
    (hn : pins ![i] ≤ 4) (hd : 4*pins ![i] = 2*1+m) :
    ‖∫ z, X z ∂μ‖ ≤ R * tariff κ (Real.exp x) α m := by
  obtain ⟨_,_,hh,hj,r,_⟩ := s.bound
  rw [h.first_ends μ hx]
  exact r.bound hh hj _ p hn hd

theorem second (hx : Rep V x i X c) (hy : Rep V x j Y d) {m : ℕ}
    (p : Pins ![i,j] α) (hn : pins ![i,j] ≤ 4) (hd : 4*pins ![i,j] = 2*2+m) :
    Approx (uvOrderedCumulant μ ![X,Y]) ((b:ℂ)*glued x ![i,j]) M E
      (tariff κ (Real.exp x) α m) := by
  obtain ⟨_,_,hh,hj,_,r,u,_⟩ := s.bound
  apply approx_le (by unfold tariff; positivity)
  · rw [h.second_ends μ hx hy]
    exact r.bound hh hj _ p hn hd
  · rw [h.pair_difference μ hx hy b]
    exact u.bound hh hj _ p hn hd

theorem third (hx : Rep V x i X c) (hy : Rep V x j Y d) (hu : Rep V x k U e)
    {m : ℕ} (p : Pins ![i,j,k] α) (hn : pins ![i,j,k] ≤ 4)
    (hd : 4*pins ![i,j,k] = 2*3+m) :
    ‖uvOrderedCumulant μ ![X,Y,U]‖ ≤ T * tariff κ (Real.exp x) α m := by
  obtain ⟨_,_,hh,hj,_,_,_,r,_⟩ := s.bound
  rw [h.third_ends μ hx hy hu]
  exact r.bound hh hj _ p hn hd

theorem fourth (hx : Rep V x i X c) (hy : Rep V x j Y d)
    (hu : Rep V x k U e) (ht : Rep V x l S f) {m : ℕ}
    (p : Pins ![i,j,k,l] α) (hn : pins ![i,j,k,l] ≤ 4)
    (hd : 4*pins ![i,j,k,l] = 2*4+m) :
    ‖uvOrderedCumulant μ ![X,Y,U,S]‖ ≤ F * tariff κ (Real.exp x) α m := by
  obtain ⟨_,_,hh,hj,_,_,_,_,r⟩ := s.bound
  rw [h.fourth_ends μ hx hy hu ht]
  exact r.bound hh hj _ p hn hd

end EndpointBounds
end Critical.Shield.Alarm.Mass.Force
