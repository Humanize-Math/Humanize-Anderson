import Critical.ClockCharacterCost

/-! A uniform family of weighted Fourier bounds, including the total covariance mass. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 190000


open Quadrature Return.Difference

variable {G : KineticMatrix} {k : Grid 4} {x : ℝ}


variable {n : ℕ} {a K J b H : ℝ} {Y F : Ends (Fin n) → ℂ}
local notation "w" => Real.exp x


def fee (a J : ℝ) := allowance*(1+(4/a)^2)*(1+J)^7

theorem fee_nonneg (hJ : 0 ≤ J) : 0 ≤ fee a J := by
  have ha : 0 ≤ allowance := by linarith only [allowance_lo]
  unfold fee
  positivity

theorem fee_lo (hJ : 0 ≤ J) : (1+J)^7 ≤ fee a J := by
  unfold fee
  exact le_mul_of_one_le_left (by positivity)
    (one_le_mul_of_one_le_of_one_le (by linarith only [allowance_lo]) (le_add_of_nonneg_right (sq_nonneg _)))

structure Bounds (Y : Ends (Fin n) → ℂ) (x H : ℝ) : Prop where
  rate : ∃ a K J : ℝ, 0 < a ∧ 0 ≤ K ∧ 0 ≤ J ∧ Spread a (Real.exp x) K Y ∧
    SpatialCost (a/2/64/16) J ∧ fee a J * K ≤ H

namespace Bounds

variable {U : Ends (Fin 2) → ℂ} {T : Ends (Fin 3) → ℂ}

theorem first (h : Bounds U x H) (hG : matrixCube G (1/8)) (k : Grid 4) :
    Stable.damp G k x/(1+axisValue G k)*‖∫ z, zeroTest x k z*U z‖ ≤ radiusTime x*H := by
  obtain ⟨a,K,J,ha,hK,hJ,hy,hc,hb⟩ := h.rate
  have hk : 0 ≤ axisValue G k := form_nonneg hG _
  have hn : 0 ≤ allowance := by linarith only [allowance_lo]
  have hd : 0 ≤ Stable.damp G k x := (Real.exp_pos _).le
  refine le_trans (price_pair ha hK (by positivity) hn hy ?_ hc)
    (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hb) (Mass.pos _).le)
  · intro z
    refine ⟨(0,false),(1,true),?_⟩
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    refine (damp_test hG k x (left z)).trans ?_
    rw [mul_right_comm allowance]
    exact mul_le_mul_of_nonneg_right
      (by linarith only [allowance_lo,hk,mul_le_mul_of_nonneg_right allowance_lo hk])
      (add_nonneg (Mass.pos _).le (sq_nonneg _))
  · unfold fee
    ring

theorem second (h : Bounds U x H) (hG : matrixCube G (1/8)) (hx : radiusTime x ≤ 1)
    (k : Grid 4) (i j : Fin 4) :
    Stable.damp G k x*‖∫ z, secondTest x k (direction i j) z*U z‖ ≤ radiusTime x*H := by
  obtain ⟨a,K,J,ha,hK,hJ,hy,hc,hb⟩ := h.rate
  have hn : 0 ≤ allowance := by linarith only [allowance_lo]
  have hd : 0 ≤ Stable.damp G k x := (Real.exp_pos _).le
  refine le_trans (price_pair ha hK hd hn hy ?_ hc)
    (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) hb) (Mass.pos _).le)
  · intro z
    refine ⟨(1,false),(0,true),?_⟩
    rw [secondTest,norm_mul,← mul_assoc,read_norm]
    exact (mul_le_of_le_one_left (norm_nonneg _) (read_bound hG k x)).trans
      ((Projection.test_bound _ hx (right z)).trans (mul_le_mul_of_nonneg_right (low i j)
        (add_nonneg (Mass.pos _).le (sq_nonneg _))))
  · unfold fee
    ring

theorem weaken (h : Spread a w K Y) (ha : 0 < a) (hK : 0 ≤ K) :
    Spread (a/2) w K Y := by
  intro z i j
  refine (h z i j).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_))
    (by positivity))
  exact mul_le_mul_of_nonneg_right (by linarith only [ha]) (by positivity)

theorem mass (h : Bounds U x H) : (∫ z, ‖U z‖) ≤ H := by
  obtain ⟨a,K,J,ha,hK,hJ,hy,hc,hb⟩ := h.rate
  have hu := (weaken hy ha hK).integrate (by positivity) hK (by decide) (by decide) hc
  rw [show 2*2=4 by decide,mul_div_cancel_right₀ _ (by positivity),mul_comm] at hu
  exact hu.trans ((mul_le_mul_of_nonneg_right (fee_lo hJ) hK).trans hb)

theorem third (h : Bounds T x H) (hG : matrixCube G (1/8)) (k : Grid 4) :
    gauss G (radiusTime x) (1/2) k*‖∫ z, test x (triple k) z*T z‖ ≤ radiusTime x*H := by
  obtain ⟨a,K,J,ha,hK,hJ,hy,hc,hb⟩ := h.rate
  have hu := price_triple (F := test x (triple k)) (by positivity) hK (show 0 ≤ gauss G (radiusTime x) (1/2) k from (Real.exp_pos _).le)
    (weaken hy ha hK) (triple_bound hG k x) hc
  rw [mul_comm K] at hu
  exact hu.trans (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right (fee_lo hJ) hK).trans hb) (Mass.pos _).le)

end Bounds
end Critical.TwoLoop.Physical.Character
