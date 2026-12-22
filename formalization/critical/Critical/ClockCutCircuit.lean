import Critical.ClockCutSegment

/-! All arcs and all insertion jumps for the corrected four-frequency packet. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}





namespace FourPoint
open Quadrature


variable {G : KineticMatrix}


open Shield.Alarm.Mass.Force.Mean PairPath

open Triple Twist
variable {z : Record.Box} {t : ℝ}









structure Circuit (μ : Measure Z) (V : ℕ → ℝ → Z → UnitTorusOperator)
    (r : ℕ → ℝ) (L : ℕ) (G : KineticMatrix) (A B E : ℝ) : Prop where
  cube : matrixCube G (1/8)
  positive : 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ E
  ordered : ∀ j ≤ L, r j ≤ r (j+1)
  cont : ∀ j ≤ L, Windowed (V j)
  start : ∀ k l, gate G (r 0) k l * |error μ (V 0 (r 0)) G (r 0) k l| ≤ B * radiusTime (r 0)^2
  speed : ∀ j ≤ L, ∀ t ∈ Ioo (r j) (r (j+1)), ∀ k l, ∃ d,
    HasDerivAt (fun u => error μ (V j u) G u k l) d t ∧
    gate G t k l * |d| ≤ envelope A B (r 0) t
  change : ∀ j < L, let t := r (j+1)
    ∀ k l, gate G t k l * |error μ (V (j+1) t) G t k l - error μ (V j t) G t k l| ≤
      E * radiusTime t ^ 2

namespace Circuit
variable {U : ℕ → ℝ → Z → UnitTorusOperator} {r : ℕ → ℝ} {L : ℕ} {A B E : ℝ}
    (h : Circuit μ U r L G A B E) (k l : Grid 4)

include h

theorem travel {j : ℕ} (hj : j ≤ L)
    (hi : gate G (r j) k l * |error μ (U j (r j)) G (r j) k l| ≤
      envelope (A+(j:ℝ)*E) B (r 0) (r j))
    {t : ℝ} (ht : t ∈ Icc (r j) (r (j+1))) :
    gate G t k l * |error μ (U j t) G t k l| ≤ envelope (A+(j:ℝ)*E) B (r 0) t := by
  obtain ⟨ha,hb,he⟩ := h.positive
  refine price_segment (f:=fun u => error μ (U j u) G u k l) h.cube (by positivity) hb ht.1
    (continuous_error μ (h.cont _ hj) G k l).continuousOn hi ?_
  intro u hu
  obtain ⟨d,h₁,h₂⟩ := h.speed j hj u ⟨hu.1,hu.2.trans_le ht.2⟩ k l
  exact ⟨d,h₁,h₂.trans (envelope_mono (le_add_of_nonneg_right (by positivity)) le_rfl _ _)⟩

theorem entry (j : ℕ) (hj : j ≤ L) :
    gate G (r j) k l * |error μ (U j (r j)) G (r j) k l| ≤
      envelope (A+(j:ℝ)*E) B (r 0) (r j) := by
  induction j with
  | zero =>
    simp only [envelope,Nat.cast_zero,zero_mul,add_zero,sub_self,neg_zero,Real.exp_zero,mul_one]
    exact (h.start k l).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left h.positive.1) (sq_nonneg _))
  | succ j ih =>
    have hj' := Nat.le_of_succ_le hj
    have hu := h.travel k l hj' (ih hj') (right_mem_Icc.mpr (h.ordered j hj'))
    have hh := h.change j hj k l
    have hw := (gate_pos G (r (j+1)) k l).le
    have hb (a b : ℝ) : |a| ≤ |a-b|+|b| := by simpa only [sub_add_cancel] using abs_add_le (a-b) b
    refine (mul_le_mul_of_nonneg_left
      (hb _ (error μ (U j (r (j+1))) G (r (j+1)) k l)) hw).trans ?_
    rw [mul_add]
    refine (add_le_add hh hu).trans_eq ?_
    rw [Nat.cast_succ]
    unfold envelope
    ring

theorem bound {j : ℕ} (hj : j ≤ L) {t : ℝ} (ht : t ∈ Icc (r j) (r (j+1))) :
    gate G t k l * |error μ (U j t) G t k l| ≤ envelope (A+(L:ℝ)*E) B (r 0) t :=
  (h.travel k l hj (h.entry k l j hj) ht).trans (envelope_mono
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) h.positive.2.2))
    le_rfl _ _)

end Circuit
end FourPoint
end Critical.TwoLoop.Physical.Character

