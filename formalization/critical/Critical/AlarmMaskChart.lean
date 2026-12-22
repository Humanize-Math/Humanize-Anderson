import Critical.AlarmMaskPhysical

/-! Compact Euclidean tests act by ordinary multiplication on the
physical torus at the observation centre, with Lipschitz constant
proportional to the inverse radius. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Lens
variable (c : Lens) {r : ℝ} (z : UnitTorus)

def coord (r : ℝ) (z y : UnitTorus) := rareCandidateLift r (y-z)

theorem project (hr : 0 < r) (y : UnitTorus) :
    rareRoughCellProjection r z (coord r z y) = y := by
  rw [rareRoughCellProjection,coord,rareCandidateLift,smul_smul,mul_inv_cancel₀ hr.ne',
    one_smul,torusProjection4_rareCenteredRepresentative,add_sub_cancel]

def width := (c.compact.isCompact.isBounded.subset_closedBall (0:Coordinates 4)).choose

theorem extent {x : Coordinates 4} (hx : c.cut x ≠ 0) : ‖x‖ ≤ c.width := by
  rw [← dist_zero_right]
  exact Metric.mem_closedBall.mp ((c.compact.isCompact.isBounded.subset_closedBall
    (0:Coordinates 4)).choose_spec (subset_tsupport c.cut hx))

def slope := (c.lip.choose:ℝ)+1

theorem slope_pos : 0 < c.slope := by unfold slope; positivity

theorem forward (hr : 0 < r) (hw : r*(c.width+1) < 1/2) (u v : UnitTorus) :
    c.cut (coord r z u)-c.cut (coord r z v) ≤ c.slope/r * dist u v := by
  have ha := c.slope_pos
  rw [div_mul_eq_mul_div, mul_div_assoc]
  by_cases hu : c.cut (coord r z u) = 0
  · rw [hu]
    exact (sub_nonpos.mpr (c.range _).1).trans (by positivity)
  have hc : 1 ≤ c.slope := le_add_of_nonneg_left (NNReal.coe_nonneg _)
  rcases le_total (dist u v / r) 1 with hp|hp
  · have hh : r*(‖coord r z u‖+dist u v/r) < 1/2 :=
      (mul_le_mul_of_nonneg_left (add_le_add (c.extent hu) hp) hr.le).trans_lt hw
    have hd : dist (coord r z u) (coord r z v) ≤ dist u v/r :=
      (rareRoughCellProjection_dist_le_iff hr z v _ hh).mp
        (by rw [project z hr,mul_div_cancel₀ _ hr.ne'])
    have hl := c.lip.choose_spec.dist_le_mul (coord r z u) (coord r z v)
    rw [Real.dist_eq] at hl
    exact (le_abs_self _).trans (hl.trans (mul_le_mul (lt_add_one _).le hd
      dist_nonneg ha.le))
  · exact ((sub_le_self _ (c.range _).1).trans (c.range _).2).trans (one_le_mul_of_one_le_of_one_le hc hp)

def onTorus (r : ℝ) (z : UnitTorus) : C(UnitTorus,ℝ) :=
  if h : 0 < r ∧ r*(c.width+1) < 1/2 then
    ⟨fun y => c.cut (coord r z y),by
      have hh : LipschitzWith ⟨c.slope/r,(div_pos c.slope_pos h.1).le⟩
          (fun y => c.cut (coord r z y)) := by
        refine lipschitzWith_iff_dist_le_mul.mpr ?_
        intro u v
        rw [Real.dist_eq]
        exact abs_sub_le_iff.mpr ⟨c.forward z h.1 h.2 u v,
          by rw [dist_comm u v]; exact c.forward z h.1 h.2 v u⟩
      exact hh.continuous⟩
  else 0

theorem torus_range (r : ℝ) (x : UnitTorus) :
    c.onTorus r z x ∈ Set.Icc (0:ℝ) 1 := by
  unfold onTorus
  split
  · exact c.range _
  · exact ⟨le_rfl,zero_le_one⟩

theorem torus_nonzero (r : ℝ) (x : UnitTorus) (h : c.onTorus r z x ≠ 0) :
    c.cut (coord r z x) ≠ 0 := by
  unfold onTorus at h
  split at h
  · exact h
  · exact (h rfl).elim

theorem torus_lip (hr : 0 < r) (x y : UnitTorus) :
    |c.onTorus r z x - c.onTorus r z y| ≤ c.slope/r * dist x y := by
  unfold onTorus
  split
  · rename_i h
    exact abs_sub_le_iff.mpr ⟨c.forward z hr h.2 x y,
      by rw [dist_comm x y]; exact c.forward z hr h.2 y x⟩
  · simp only [ContinuousMap.zero_apply,sub_zero,abs_zero]
    exact mul_nonneg (div_pos c.slope_pos hr).le dist_nonneg

end Lens
end Critical.Shield.Alarm
