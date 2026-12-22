import Critical.TangentStartMajor

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartRareFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartRareTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
  {v a b d t p c γ : ℝ}

open Ward Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)


open Set Residual Shield.Alarm
variable {E U : Set Ω} {n : ℕ} {u : Ω → ℝ} {x : UnitTorus}

theorem Major.flag (hn : 0 < n) (hu : MeasurableSet U)
    (hr : 0 ≤ r) (ha : (μ).real U ≤ r^n) :
    Major P E n (U.indicator (fun _ => (1:ℝ))) r := by
  refine ⟨hr,_,aestronglyMeasurable_const.indicator hu,?_,fun z => ?_,.of_forall fun _ => le_rfl⟩
  · rw [eLpNorm_indicator_const hu (by positivity) (by simp),enorm_one,one_mul,
      ENNReal.toReal_natCast,one_div]
    have h : (μ) U ≤ (ENNReal.ofReal r)^n := by
      rw [← ENNReal.ofReal_pow hr]
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top (μ) U) (pow_nonneg hr n)).mpr ha
    refine (ENNReal.rpow_le_rpow h (by positivity)).trans_eq ?_
    rw [← ENNReal.rpow_natCast,← ENNReal.rpow_mul,mul_inv_cancel₀ (by positivity),ENNReal.rpow_one]
  · exact indicator_nonneg (fun _ _ => zero_le_one) z

def eventPrice (U : Set Ω) (C η : ℝ) (z : Ω) :=
  C*U.indicator (fun _ => (1:ℝ)) z + η

theorem event_bound (hn : 0 < n) (hu : MeasurableSet U) (hr : 0 ≤ r)
    (ha : (μ).real U ≤ r^n) (hc : 0 ≤ C) (hB : 0 ≤ B) :
    Major P E n (eventPrice U C B) (C*r+B) :=
  ((Major.flag hn hu hr ha).scale hc).add (Major.fixed hn hB) hn

omit [MeasurableSpace Ω] in
theorem event_nn (U : Set Ω) (hc : 0 ≤ C) (hB : 0 ≤ B) (z : Ω) : 0 ≤ eventPrice U C B z :=
  add_nonneg (mul_nonneg hc (indicator_nonneg (fun _ _ => zero_le_one) z)) hB

omit [MeasurableSpace Ω] in
theorem charge (T : Op) {z : Ω} {s : ℝ} (hs : 0 < s) (hB : 0 ≤ B)
    (hh : s*‖T‖ ≤ D) (hc : ‖f‖ ≤ C) (hb : ‖f-cut x r f‖ ≤ B)
    (he : z ∉ U → ∀ g, Inside g x (r/4) → T g = 0) :
    s*‖T f‖ ≤ D * eventPrice U C B z := by
  have hd := (mul_nonneg hs.le (norm_nonneg _)).trans hh
  have hv (g : H) : s*‖T g‖ ≤ D*‖g‖ := by
    refine (mul_le_mul_of_nonneg_left (T.le_opNorm _) hs.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)
  by_cases hz : z ∈ U
  · rw [eventPrice,indicator_of_mem hz,mul_one]
    exact (hv f).trans (mul_le_mul_of_nonneg_left (hc.trans (le_add_of_nonneg_right hB)) hd)
  · have hg := hv (f-cut x r f)
    rw [map_sub,he hz _ (cut_inside _ _ _),sub_zero] at hg
    rw [eventPrice,indicator_of_not_mem hz,mul_zero,zero_add]
    exact hg.trans (mul_le_mul_of_nonneg_left hb hd)

end Critical.Trajectory.FirstContact.Outer.Start
