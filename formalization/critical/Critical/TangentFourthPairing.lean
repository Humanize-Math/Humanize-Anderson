import Critical.ModulationTranslate
import Critical.TangentFourthProduct

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockPairingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
local notation "ν" => (volume : Measure UnitTorus)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
open TwoLoop.Return.Difference.Fourth (cost cost_nonneg cost_neg tariff tariff_nonneg)
open Shield.Alarm Shield.Alarm.Mass
variable {w κ δ A B R C : ℝ} {M N : Op} {x y : UnitTorus} {u v : H}

open Start (Major)

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {E : Set Ω} {n p : ℕ} {X Y : Ω → Op}
local notation "μ" => (P : Measure Ω)
local notation "e" => torusOperatorMode 1

open TwoLoop.Return.Difference.Fourth (iter iter_add diff)

theorem shift_invert (d : I) (u : H) : shift (-d) (shift d u) = u := by
  apply (torusOperatorFourierBasis 1).repr.injective
  ext j
  have he := shift_repr (-d) (shift d u) (d+j)
  rw [shift_repr d,neg_add_cancel_left] at he
  rw [he]

theorem shift_inner (d : I) (u v : H) :
    ⟪shift d u,shift d v⟫_ℂ = ⟪u,v⟫_ℂ := by rw [← shift_dual,shift_invert]

theorem bracketList_left (d : I) (M : Op) (ds : List I) :
    bracketList ds (shift d*M) = shift d*bracketList ds M := by
  induction ds generalizing M with
  | nil => rfl
  | cons r ds ih =>
    rw [bracketList,bracket_mul,show Modulation.bracket (shift r) (shift d) = 0 from
      shift_commutes r (Modulation.phase d),zero_mul,zero_add,ih,bracketList]

theorem bracketList_right (d : I) (M : Op) (ds : List I) :
    bracketList ds (M*shift d) = bracketList ds M*shift d := by
  induction ds generalizing M with
  | nil => rfl
  | cons r ds ih =>
    rw [bracketList,bracket_mul,show Modulation.bracket (shift r) (shift d) = 0 from
      shift_commutes r (Modulation.phase d),mul_zero,add_zero,ih,bracketList]

theorem Rows.left (h : Rows P E p n w A X) (d : I) :
    Rows P E p n w A (fun z => shift d*X z) := by
  refine ⟨h.pos,?_⟩
  intro ds hd k
  refine (h.bound ds hd k).mono le_rfl (.of_forall fun z => ?_)
  rw [bracketList_left,ContinuousLinearMap.mul_apply]
  exact ((shift d).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (shift_norm d))

theorem Rows.right (h : Rows P E p n w A X) (d : I) :
    Rows P E p n w A (fun z => X z*shift d) := by
  refine ⟨h.pos,?_⟩
  intro ds hd k
  simp only [bracketList_right,ContinuousLinearMap.mul_apply,shift_apply]
  exact h.bound ds hd (d+k)

def entry (M N : Op) (k : I) := (⟪M (e k),N (e k)⟫_ℂ).re

theorem entry_diff (d : I) (M N : Op) :
    diff d (entry M N) = fun k =>
      entry (Modulation.bracket (shift d) M) (N*shift d) k +
      entry (shift d*M) (Modulation.bracket (shift d) N) k := by
  funext k
  simp only [entry,diff,Modulation.bracket,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_right,shift_apply,
    shift_inner,Complex.sub_re,add_comm d k]
  ring

theorem Rows.pair (hp : 0 < p) (hw : 0 ≤ w) (h : Rows P E (2*p) n w A X)
    (g : Rows P E (2*p) n w B Y) (ds : List I) (hd : ds.length = n) (k : I) :
    Major P E p (fun z => |iter ds (entry (X z) (Y z)) k|) (price w (2^n*A*B) ds) := by
  induction ds generalizing n A B X Y with
  | nil =>
    subst n
    simp only [iter,List.length_nil,pow_zero,one_mul,price_empty]
    refine ((h.plain k).product (g.plain k) (fun _ => norm_nonneg _)).mono le_rfl
      (.of_forall fun z => ?_)
    exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  | cons d ds ih =>
    subst n
    rw [List.length_cons] at h g ⊢
    have hl := ih (h.next hw d) ((g.of_le (Nat.le_succ _)).right d) rfl
    have hr := ih ((h.of_le (Nat.le_succ _)).left d) (g.next hw d) rfl
    simp only [iter,entry_diff,iter_add]
    refine (hl.add hr hp).mono (le_of_eq ?_) (.of_forall fun z => abs_add_le _ _)
    rw [price_cons,← price_add,pow_succ]
    congr 1
    ring

end Critical.Trajectory.FirstContact.Outer.Block

