import Critical.ShortCubicEvolve

/-! Piecewise transport with one charge for each physical insertion. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.Tree
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 155000

local instance : OpensMeasurableSpace Pair := inferInstanceAs (OpensMeasurableSpace (UnitTorus × UnitTorus))
local instance : SecondCountableTopology Pair :=
  inferInstanceAs (SecondCountableTopology (UnitTorus × UnitTorus))
variable {G : KineticMatrix} {a : RealAxis.HeatSymbol} {x : ℝ}

open PairHeat

variable {x y d u v t : ℝ} {n : ℕ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V D : ℝ → Ω → UnitTorusOperator}



structure Track (μ : Measure Ω) (z : Record.Box) (U W : ℕ → ℝ → Ω → UnitTorusOperator)
    (r : ℕ → ℝ) (k : ℕ) (Q A B E : ℝ) : Prop where
  run : ∀ j ≤ k, Segment (U j) (W j) (r j) (r (j+1))
  increasing : ∀ j ≤ k, r j ≤ r (j+1)
  pos : 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ E
  initial : (∫ p, ‖delta μ (U 0 (r 0)) z (r 0) (r 0) p‖) ≤ Q * scaling 3 (r 0)
  derivative : ∀ j ≤ k, ∀ t ∈ Ioo (r j) (r (j+1)),
    (∫ p, ‖deltaDot μ (U j t) (W j t) z t t p‖) ≤ envelope A B t
  change : ∀ j < k, let t := r (j+1)
    (∫ p, ‖delta μ (U (j+1) t) z t t p - delta μ (U j t) z t t p‖) ≤ E*scaling 3 t

namespace Track

variable {U W : ℕ → ℝ → Ω → UnitTorusOperator} {r : ℕ → ℝ} {k : ℕ} {Q A B E : ℝ}
    {z : Record.Box} (h : Track μ z U W r k Q A B E)
include h

theorem piece {j : ℕ} (hj : j ≤ k) (hx : x ∈ Icc (r j) (r (j+1)))
    (hs : (∫ p, ‖delta μ (U j (r j)) z (r j) (r j) p‖) ≤
      Q * scaling 3 (r 0) + envelope A B (r j) + (j:ℝ)*E*scaling 3 (r j)) :
    (∫ p, ‖delta μ (U j x) z x x p‖) ≤
      Q * scaling 3 (r 0) + envelope A B x + (j:ℝ)*E*scaling 3 x := by
  refine (move (μ := μ) (z := z) (B := B) (h.run j hj) hx h.pos.1
    (fun t ht => h.derivative j hj t ⟨ht.1,ht.2.trans_le hx.2⟩)).trans ?_
  have hE := h.pos.2.2
  linarith only [hs,mul_le_mul_of_nonneg_left (scaling_mono 3 hx.1) (show 0 ≤ (j:ℝ)*E by positivity)]

theorem left (j : ℕ) (hj : j ≤ k) :
    (∫ p, ‖delta μ (U j (r j)) z (r j) (r j) p‖) ≤
      Q * scaling 3 (r 0) + envelope A B (r j) + (j:ℝ)*E*scaling 3 (r j) := by
  induction j with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero]
    have ha := h.pos.1
    have hb := h.pos.2.1
    have hs := scaling_pos 3 (r 0)
    exact h.initial.trans (le_add_of_nonneg_right (by unfold envelope; positivity))
  | succ j ih =>
    have hh := Nat.le_of_succ_le hj
    have hu := h.piece hh (right_mem_Icc.mpr (h.increasing _ hh)) (ih hh)
    refine (load_tri (delta_profile μ z _ ((h.run _ hj).value.limit _ 3))
      (delta_profile μ z _ ((h.run _ hh).value.limit _ 3))).trans
      ((add_le_add (h.change j hj) hu).trans_eq ?_)
    rw [Nat.cast_succ]; ring

theorem right (j : ℕ) (hj : j ≤ k) (hx : x ∈ Icc (r j) (r (j+1))) :
    (∫ p, ‖delta μ (U j x) z x x p‖) ≤
      Q * scaling 3 (r 0) + envelope A B x + (k:ℝ)*E*scaling 3 x :=
  (h.piece hj hx (h.left j hj)).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) h.pos.2.2)
      (scaling_pos 3 x).le))

end Track
end Critical.Shield.Alarm.Mass.Force.Mean.Tree
