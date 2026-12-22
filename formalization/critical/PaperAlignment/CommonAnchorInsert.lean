import PaperAlignment.CommonAnchorLeg

/-! Resolvent comparison at an arbitrary common measurement matrix. -/
noncomputable section
namespace Critical.Shield.Reset
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance commonAnchorInsertUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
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

def Schedule.anchorInsertion (s : Schedule W a n M) {y z : Contact (Space Ω) β} (U : Reference y) (V : Reference z)
    (f : UnitTorus → UnitTorusL2) (w : Space Ω) (p : UnitTorus × UnitTorus) (k : ℕ) :=
  let Φ := Sync.heat (a.r.pos (k+1)) s.pos
  let T := Screen.multiplication ((sheet W a n k).m w)
  ((y.S^3:ℝ):ℂ)*(((q.setup.M/a.r.t (k+1):ℝ):ℂ)*
    ⟪Φ (U.R w (f p.1)),T (Φ (V.R w (f p.2)))⟫_ℂ)

theorem Schedule.anchor_cost (s : Schedule W a n M)
    {y z : Contact (Space Ω) β} (U : Reference y) (V : Reference z) (f : UnitTorus → UnitTorusL2)
    (w : Space Ω) (p : UnitTorus × UnitTorus) (i : ℕ) :
    anchorCost U V f w p ((a.pre i).V w) = anchorCost U V f w p ((a.pre 0).V w) +
      ∑ k ∈ Finset.range i, s.anchorInsertion U V f w p k := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [s.update, Finset.sum_range_succ,←add_assoc,←ih,anchorCost,anchorCost,
      ContinuousLinearMap.add_apply,inner_add_right,mul_add,Screen.correction,
      ContinuousLinearMap.smul_apply,inner_smul_right,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.adjoint_inner_right]
    rfl

theorem Across.anchor_split (h : Across a b D) (hH : U.heat = V.heat)
    (sa : Schedule W a n M) (sb : Schedule W b n' M)
    (hy : Solution a i t y) (hz : Solution b j t z)
    (w : Space Ω) (p : UnitTorus × UnitTorus) :
    anchorForm U f w p - anchorForm V f w p =
      anchorCost U V f w p ((b.pre 0).V w - (a.pre 0).V w) +
      (∑ k ∈ Finset.range j, sb.anchorInsertion U V f w p k) -
      (∑ k ∈ Finset.range i, sa.anchorInsertion U V f w p k) := by
  have ha := hy.symbol.trans (h.symbol.trans hz.symbol.symm)
  have ht := neg_injective (hy.time.trans hz.time.symm)
  have sub (T T' : UnitTorusOperator) : anchorCost U V f w p (T-T') =
      anchorCost U V f w p T - anchorCost U V f w p T' := by
    rw [anchorCost,ContinuousLinearMap.sub_apply,inner_sub_right,mul_sub]; rfl
  rw [anchorForm_diff hH ha ht,hy.phase,hz.phase,sub,sub,sb.anchor_cost,sa.anchor_cost]
  abel

theorem Across.anchor_bound (h : Across a b D) (hH : U.heat = V.heat)
    (sa : Schedule W a n M) (sb : Schedule W b n' M)
    (hy : Solution a i t y) (hz : Solution b j t z)
    (w : Space Ω) (p : UnitTorus × UnitTorus) (hf : ∀ x, ‖f x‖ ≤ C/(2*y.S^2)) :
    ‖anchorForm U f w p - anchorForm V f w p‖ ≤
      y.S*D*(C/β)^2 +
      (∑ k ∈ Finset.range j, ‖sb.anchorInsertion U V f w p k‖) +
      (∑ k ∈ Finset.range i, ‖sa.anchorInsertion U V f w p k‖) := by
  rw [h.anchor_split hH sa sb hy hz]
  have ht := neg_injective (hy.time.trans hz.time.symm)
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    (anchorCost_initial U V ht w p hf (h.symm.start w)) (norm_sum_le _ _))) (norm_sum_le _ _))

end Critical.Shield.Reset
