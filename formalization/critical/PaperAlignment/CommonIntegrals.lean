import PaperAlignment.CommonInsert
import Critical.MaskBound

/-! Resolvent form of the rescaled kernel difference. The two insertion
histories enter linearly, with opposite signs. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {b : Course (Space Ω) m} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}


variable {f : UnitTorus → UnitTorusL2}

theorem legEntry_integrable (y : Contact (Space Ω) β)
    (f : UnitTorus → UnitTorusL2) (p : UnitTorus × UnitTorus)
    (P : ProbabilityMeasure Ω) :
    Integrable (fun w => legEntry y f w p) (supply P) := by
  simp only [legEntry_eq,ContinuousLinearMap.sub_apply]
  have hm := y.measurable.apply_continuousLinearMap (f p.2)
  have hg : Integrable (fun w => y.G w (f p.2)) (supply P) := by
    refine .mono' (integrable_const (y.S/β*‖f p.2‖)) hm.aestronglyMeasurable
      (.of_forall fun w => ?_)
    exact ((y.G w).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (y.solve w).choose_spec.2 (norm_nonneg _))
  exact ((hg.sub' (integrable_const _)).const_inner (f p.1)).const_mul _

theorem Schedule.leg_insert_eq (s : Schedule W a n M)
    (y z : Contact (Space Ω) β) (f : UnitTorus → UnitTorusL2)
    (w : Space Ω) (p : UnitTorus × UnitTorus) (k : ℕ) :
    s.legInsertion y z f w p k =
      legCost y z f w p ((a.pre (k+1)).V w - (a.pre k).V w) := by
  rw [s.update, add_sub_cancel_left, legCost,Screen.correction,ContinuousLinearMap.smul_apply,
    inner_smul_right,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem Schedule.leg_insert_integrable (s : Schedule W a n M)
    (ht : y.s = z.s) (hf : ∀ x, ‖f x‖ ≤ C/y.S^2)
    (p : UnitTorus × UnitTorus) (k : ℕ) :
    Integrable (fun w => ‖s.legInsertion y z f w p k‖) (supply P) := by
  have hm := y.measurable.apply_continuousLinearMap (f p.1)
  have hn := z.measurable.apply_continuousLinearMap (f p.2)
  have hs (l : ℕ) := measurable_operator_apply_random (a.pre l).V (a.pre l).meas hn
  have he : Measurable (fun w => s.legInsertion y z f w p k) := by
    simp only [s.leg_insert_eq,legCost,ContinuousLinearMap.sub_apply]
    exact measurable_const.mul (continuous_inner.measurable.comp
      (hm.prodMk ((hs (k+1)).sub (hs k))))
  let Φ := Sync.heat (a.r.pos (k+1)) s.pos
  let D := |q.setup.M/a.r.t (k+1)| * ‖Φ‖^2
  refine Integrable.norm (.mono' (integrable_const (y.S*D*(C/β)^2))
    he.aestronglyMeasurable (.of_forall fun w => ?_))
  rw [s.leg_insert_eq]
  refine legCost_initial ht w p hf ?_
  rw [s.update,add_sub_cancel_left]
  exact (Screen.multiplication_mask _ ((sheet W a n k).range w)).correction_norm _ _ _

end Critical.Shield.Reset
