import Critical.TangentStartMajor
import Critical.TangentFourthContact

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockActionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def price (w A : ℝ) (ds : List I) := A * w^ds.length * tariff ds

theorem price_nn (hw : 0 ≤ w) (ha : 0 ≤ A) (ds : List I) : 0 ≤ price w A ds :=
  mul_nonneg (mul_nonneg ha (pow_nonneg hw _)) (tariff_nonneg ds)

theorem price_empty : price w A [] = A := by simp [price,tariff]

theorem price_cons (d : I) (ds : List I) :
    price w A (d::ds) = price w (A*(w*cost d)) ds := by
  simp only [price,List.length_cons,pow_succ,show tariff (d::ds)=cost d*tariff ds from rfl]
  ring

theorem price_add (ds : List I) : price w (A+B) ds = price w A ds + price w B ds := by
  unfold price
  ring

theorem bracketList_add (ds : List I) (M N : Op) :
    bracketList ds (M+N) = bracketList ds M + bracketList ds N := by
  induction ds generalizing M N with
  | nil => rfl
  | cons d ds ih => rw [bracketList,bracket_add,ih,bracketList,bracketList]

theorem bracketList_sub (ds : List I) (M N : Op) :
    bracketList ds (M-N) = bracketList ds M - bracketList ds N := by
  induction ds generalizing M N with
  | nil => rfl
  | cons d ds ih => rw [bracketList,bracket_sub,ih,bracketList,bracketList]

theorem bracketList_zero (ds : List I) : bracketList ds 0 = 0 := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [bracketList,Modulation.bracket,ih]

structure Rows (P : ProbabilityMeasure Ω) (E : Set Ω) (p n : ℕ) (w A : ℝ)
    (X : Ω → Op) : Prop where
  pos : 0 ≤ A
  bound : ∀ ds : List I, ds.length ≤ n → ∀ k : I,
    Major P E p (fun z => ‖bracketList ds (X z) (e k)‖) (price w A ds)

structure Action (P : ProbabilityMeasure Ω) (E : Set Ω) (p n : ℕ) (w A : ℝ)
    (X : Ω → Op) : Prop where
  pos : 0 ≤ A
  bound : ∀ ds : List I, ds.length ≤ n →
    Major P E p (fun z => ‖bracketList ds (X z)‖) (price w A ds)

def act (d : I) (X : Ω → Op) (z : Ω) := Modulation.bracket (shift d) (X z)

theorem Rows.next (h : Rows P E p (n+1) w A X) (hw : 0 ≤ w) (d : I) :
    Rows P E p n w (A*(w*cost d)) (act d X) := by
  refine ⟨mul_nonneg h.pos (mul_nonneg hw (cost_nonneg _)),?_⟩
  intro ds hd k
  rw [← price_cons]
  exact h.bound (d::ds) (Nat.succ_le_succ hd) k

theorem Action.next (h : Action P E p (n+1) w A X) (hw : 0 ≤ w) (d : I) :
    Action P E p n w (A*(w*cost d)) (act d X) := by
  refine ⟨mul_nonneg h.pos (mul_nonneg hw (cost_nonneg _)),?_⟩
  intro ds hd
  rw [← price_cons]
  exact h.bound (d::ds) (Nat.succ_le_succ hd)

theorem Rows.of_le (h : Rows P E p n w A X) {l : ℕ} (hl : l ≤ n) :
    Rows P E p l w A X := ⟨h.pos,fun ds hd => h.bound ds (hd.trans hl)⟩

theorem Action.of_le (h : Action P E p n w A X) {l : ℕ} (hl : l ≤ n) :
    Action P E p l w A X := ⟨h.pos,fun ds hd => h.bound ds (hd.trans hl)⟩

theorem Rows.plain (h : Rows P E p n w A X) (k : I) :
    Major P E p (fun z => ‖X z (e k)‖) A := by
  simpa only [price_empty,bracketList] using h.bound [] (Nat.zero_le n) k

theorem Action.plain (h : Action P E p n w A X) :
    Major P E p (fun z => ‖X z‖) A := by
  simpa only [price_empty,bracketList] using h.bound [] (Nat.zero_le n)

theorem Rows.add (h : Rows P E p n w A X) (g : Rows P E p n w B Y) (hp : 0 < p) :
    Rows P E p n w (A+B) (fun z => X z + Y z) := by
  refine ⟨add_nonneg h.pos g.pos,?_⟩
  intro ds hd k
  rw [price_add]
  refine ((h.bound ds hd k).add (g.bound ds hd k) hp).mono le_rfl (.of_forall fun z => ?_)
  rw [bracketList_add,ContinuousLinearMap.add_apply]
  exact norm_add_le _ _

theorem Rows.sub (h : Rows P E p n w A X) (g : Rows P E p n w B Y) (hp : 0 < p) :
    Rows P E p n w (A+B) (fun z => X z - Y z) := by
  refine ⟨add_nonneg h.pos g.pos,?_⟩
  intro ds hd k
  rw [price_add]
  refine ((h.bound ds hd k).add (g.bound ds hd k) hp).mono le_rfl (.of_forall fun z => ?_)
  rw [bracketList_sub,ContinuousLinearMap.sub_apply]
  exact norm_sub_le _ _

end Critical.Trajectory.FirstContact.Outer.Block

