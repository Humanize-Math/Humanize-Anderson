import Critical.RadialInitialChanges

/-! A change of coupling on a common noise sample costs only the
clipping threshold divided by the smaller coupling. -/
noncomputable section
namespace Critical.Shield.VaryMatrix

open PAM4D FixedMass MeasureTheory Modes Readout Set Filter Topology Seed
open Alarm.Mass Trajectory.FirstContact
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 450000

open Method
private def cap (A x : ℝ) := max (-A) (min A x)

private theorem clipped_change {a g h A : ℝ} (ha : 0 < a) (hg : a ≤ g) (hh : a ≤ h)
    (hA : 0 ≤ A) (x : ℝ) : |cap A (g*x) - cap A (h*x)| ≤ A/a*|g-h| := by
  by_cases hx : |x| ≤ A/a
  · have hl := (abs_max_sub_max_le_max (-A) (min A (g*x)) (-A) (min A (h*x)))
    refine hl.trans (max_le ?_ ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)))
    · rw [sub_self,abs_zero]; positivity
    · rw [sub_self,abs_zero]; positivity
    rw [← sub_mul,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hc : A < |x| *a := (div_lt_iff₀ ha).mp (lt_of_not_ge hx)
  have hu {b : ℝ} (hb : a ≤ b) : A ≤ b*|x| :=
    hc.le.trans ((mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans_eq (mul_comm _ _))
  have he : cap A (g*x) = cap A (h*x) := by
    have hu₁ := hu hg
    have hu₂ := hu hh
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx] at hu₁ hu₂
      rw [cap,cap,min_eq_left hu₁,min_eq_left hu₂]
    rw [abs_of_nonpos hx,mul_neg] at hu₁ hu₂
    exact (max_eq_left ((min_le_right _ _).trans (le_neg.mpr hu₁))).trans
      (max_eq_left ((min_le_right _ _).trans (le_neg.mpr hu₂))).symm
  rw [he,sub_self,abs_zero]
  positivity

private theorem variable_clip {a g h A B : ℝ} (ha : 0 < a) (hg : a ≤ g) (hh : a ≤ h)
    (hA : 0 ≤ A) (x y : ℝ) :
    |cap A (g*x) - cap B (h*y)| ≤ A/a*|g-h| + (|A-B| + h*|x-y|) := by
  have hp := ha.trans_le hh
  refine (abs_sub_le _ (cap A (h*x)) _).trans (add_le_add (clipped_change ha hg hh hA x) ?_)
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_
    ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)))
  · rw [neg_sub_neg,abs_sub_comm]
    exact le_add_of_nonneg_right (by positivity)
  · exact le_add_of_nonneg_right (by positivity)
  rw [← mul_sub,abs_mul,abs_of_pos hp]
  exact le_add_of_nonneg_left (abs_nonneg _)

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {B a : ℝ} {i j : Cutoff} (d e : Kinetic) (c v : ℝ)

theorem initial_motion (hB : 0 ≤ B) (ha : 0 < a)
    (hi : a ≤ coupling i.strength i.ε) (hj : a ≤ coupling j.strength j.ε)
    (z : ℕ → Ω) {X : ℝ} (hx : 0 ≤ X)
    (hz : ∀ x, |(φ.sample (Seed.copy W 0) i.ε z x).re -
        (φ.sample (Seed.copy W 0) j.ε z x).re| ≤ X) :
    ‖(Seed.sample φ (Seed.copy W 0) B i c d).V (restore W z) -
      (Seed.sample φ (Seed.copy W 0) B j v e).V (restore W z)‖ ≤
      B/i.ε^2/a * |coupling i.strength i.ε - coupling j.strength j.ε| +
        (|B/i.ε^2-B/j.ε^2| + coupling j.strength j.ε * X) + |c-v| := by
  have hp := ha.trans_le hj
  change ‖-initialEffectivePotential B i.strength i.ε (c-1)
      (Resampling.field φ (Seed.copy W 0) i (restore W z)) -
    -initialEffectivePotential B j.strength j.ε (v-1)
      (Resampling.field φ (Seed.copy W 0) j (restore W z))‖ ≤ _
  rw [restore_field,restore_field,neg_sub_neg,norm_sub_rev,initialEffectivePotential,
    initialEffectivePotential]
  change ‖torusMultiplicationCLM (L := 1) _ - torusMultiplicationCLM (L := 1) _‖ ≤ _
  rw [← map_sub,torusMultiplicationCLM_apply,sub_sub_sub_comm]
  apply (torusMultiplication_norm_le _).trans
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  simp only [ContinuousMap.sub_apply,ContinuousMap.const_apply,← Complex.ofReal_sub,
    sub_sub_sub_cancel_right]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · simp only [clampedPotential,ContinuousMap.coe_mk,neg_div,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact (variable_clip ha hi hj (div_nonneg hB (sq_nonneg _)) _ _).trans
      (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hz x) hp.le)))
  · rw [Complex.norm_real,Real.norm_eq_abs]

theorem initial_change (hB : 0 ≤ B) (ha : 0 < a)
    (hi : a ≤ coupling i.strength i.ε) (hj : a ≤ coupling j.strength j.ε)
    (he : i.ε = j.ε) (z : ℕ → Ω) :
    ‖(Seed.sample φ (Seed.copy W 0) B i c d).V (restore W z) -
      (Seed.sample φ (Seed.copy W 0) B j v e).V (restore W z)‖ ≤
      B/i.ε^2/a * |coupling i.strength i.ε - coupling j.strength j.ε| + |c-v| := by
  exact (initial_motion W φ d e c v hB ha hi hj z (le_refl 0)
    (fun x => by rw [he,sub_self,abs_zero])).trans_eq
      (by rw [he,sub_self,abs_zero,mul_zero,add_zero,add_zero])

end Critical.Shield.VaryMatrix
