import PaperAlignment.CommonAnchorInsert

/-! Resolvent comparison at an arbitrary common measurement matrix. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAnchorIntegralsUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance commonAnchorIntegralsSpace : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N M K B J C n : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ} {x : Trajectory.Body}

open Trajectory.FirstContact
variable {q' : Plan β} {m' : Method q'.setup}
variable {b : Course (Space Ω) m'} {n' t D η : ℝ} {y z : Contact (Space Ω) β}
  {u v : Space Ω → UnitTorusL2}



open MatrixSmoothing
variable {σ A : ℝ} {hσ : 0 < σ} {hu : σ ≤ 1}

variable {f : UnitTorus → UnitTorusL2} {U : Reference y} {V : Reference z} {γ : ℝ}

theorem anchorForm_integrable {y : Contact (Space Ω) β} (U : Reference y)
    (f : UnitTorus → UnitTorusL2) (p : UnitTorus × UnitTorus)
    (P : ProbabilityMeasure Ω) :
    Integrable (fun w => anchorForm U f w p) (supply P) := by
  simp only [anchorForm,ContinuousLinearMap.sub_apply]
  have hm := U.measurable.apply_continuousLinearMap (f p.2)
  have hg : Integrable (fun w => U.R w (f p.2)) (supply P) := by
    refine .mono' (integrable_const (y.S/(β/2)*‖f p.2‖)) hm.aestronglyMeasurable
      (.of_forall fun w => ?_)
    exact ((U.R w).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (U.bound w) (norm_nonneg _))
  exact ((hg.sub' (integrable_const _)).const_inner (f p.1)).const_mul _

theorem Schedule.anchor_insert_eq (s : Schedule W a n M)
    {y z : Contact (Space Ω) β} (U : Reference y) (V : Reference z) (f : UnitTorus → UnitTorusL2)
    (w : Space Ω) (p : UnitTorus × UnitTorus) (k : ℕ) :
    s.anchorInsertion U V f w p k =
      anchorCost U V f w p ((a.pre (k+1)).V w - (a.pre k).V w) := by
  rw [s.update, add_sub_cancel_left, anchorCost,Screen.correction,ContinuousLinearMap.smul_apply,
    inner_smul_right,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem Schedule.anchor_insert_integrable (s : Schedule W a n M) (U : Reference y) (V : Reference z)
    (ht : y.s = z.s) (hf : ∀ x, ‖f x‖ ≤ C/(2*y.S^2))
    (p : UnitTorus × UnitTorus) (k : ℕ) :
    Integrable (fun w => ‖s.anchorInsertion U V f w p k‖) (supply P) := by
  have hm := U.measurable.apply_continuousLinearMap (f p.1)
  have hn := V.measurable.apply_continuousLinearMap (f p.2)
  have hs (l : ℕ) := measurable_operator_apply_random (a.pre l).V (a.pre l).meas hn
  have he : Measurable (fun w => s.anchorInsertion U V f w p k) := by
    simp only [s.anchor_insert_eq,anchorCost,ContinuousLinearMap.sub_apply]
    exact measurable_const.mul (continuous_inner.measurable.comp
      (hm.prodMk ((hs (k+1)).sub (hs k))))
  let Φ := Sync.heat (a.r.pos (k+1)) s.pos
  let D := |q.setup.M/a.r.t (k+1)| * ‖Φ‖^2
  refine Integrable.norm (.mono' (integrable_const (y.S*D*(C/β)^2))
    he.aestronglyMeasurable (.of_forall fun w => ?_))
  rw [s.anchor_insert_eq]
  refine anchorCost_initial U V ht w p hf ?_
  rw [s.update,add_sub_cancel_left]
  exact (Screen.multiplication_mask _ ((sheet W a n k).range w)).correction_norm _ _ _

end Critical.Shield.Reset
