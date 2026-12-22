import PaperAlignment.CommonLeg

/-! Resolvent form of the rescaled kernel difference. The two insertion
histories enter linearly, with opposite signs. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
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

def Schedule.legInsertion (s : Schedule W a n M) (y z : Contact (Space Ω) β)
    (f : UnitTorus → UnitTorusL2) (w : Space Ω) (p : UnitTorus × UnitTorus) (k : ℕ) :=
  let Φ := Sync.heat (a.r.pos (k+1)) s.pos
  let T := Screen.multiplication ((sheet W a n k).m w)
  ((y.S^3:ℝ):ℂ)*(((q.setup.M/a.r.t (k+1):ℝ):ℂ)*
    ⟪Φ (y.G w (f p.1)),T (Φ (z.G w (f p.2)))⟫_ℂ)

theorem Schedule.leg_cost (s : Schedule W a n M)
    (y z : Contact (Space Ω) β) (f : UnitTorus → UnitTorusL2)
    (w : Space Ω) (p : UnitTorus × UnitTorus) (i : ℕ) :
    legCost y z f w p ((a.pre i).V w) = legCost y z f w p ((a.pre 0).V w) +
      ∑ k ∈ Finset.range i, s.legInsertion y z f w p k := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [s.update, Finset.sum_range_succ,←add_assoc,←ih,legCost,legCost,
      ContinuousLinearMap.add_apply,inner_add_right,mul_add,Screen.correction,
      ContinuousLinearMap.smul_apply,inner_smul_right,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.adjoint_inner_right]
    rfl

theorem Common.kernel_split (h : Common a b D)
    (sa : Schedule W a n M) (sb : Schedule W b n' M)
    (hy : Solution a i t y) (hz : Solution b j t z)
    (w : Space Ω) (p : UnitTorus × UnitTorus) :
    legEntry y f w p - legEntry z f w p =
      legCost y z f w p ((b.pre 0).V w - (a.pre 0).V w) +
      (∑ k ∈ Finset.range j, sb.legInsertion y z f w p k) -
      (∑ k ∈ Finset.range i, sa.legInsertion y z f w p k) := by
  have ha := hy.symbol.trans (h.symbol.trans hz.symbol.symm)
  have ht := neg_injective (hy.time.trans hz.time.symm)
  have sub (T U : UnitTorusOperator) : legCost y z f w p (T-U) =
      legCost y z f w p T - legCost y z f w p U := by
    rw [legCost,ContinuousLinearMap.sub_apply,inner_sub_right,mul_sub]; rfl
  rw [legEntry_diff ha ht,hy.phase,hz.phase,sub,sub,sb.leg_cost,sa.leg_cost]
  abel

theorem Common.kernel_bound (h : Common a b D)
    (sa : Schedule W a n M) (sb : Schedule W b n' M)
    (hy : Solution a i t y) (hz : Solution b j t z)
    (w : Space Ω) (p : UnitTorus × UnitTorus) (hf : ∀ x, ‖f x‖ ≤ C/y.S^2) :
    ‖legEntry y f w p - legEntry z f w p‖ ≤
      y.S*D*(C/β)^2 +
      (∑ k ∈ Finset.range j, ‖sb.legInsertion y z f w p k‖) +
      (∑ k ∈ Finset.range i, ‖sa.legInsertion y z f w p k‖) := by
  rw [h.kernel_split sa sb hy hz]
  have ht := neg_injective (hy.time.trans hz.time.symm)
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    (legCost_initial ht w p hf (h.symm.start w)) (norm_sum_le _ _))) (norm_sum_le _ _))

end Critical.Shield.Reset
