import Critical.ModulationSum
import Critical.TangentFourthLinear

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockSparseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}

structure Scattered (P : ProbabilityMeasure Ω) (n : ℕ) (w A : ℝ) (X : Ω → Op) : Prop where
  pos : 0 ≤ A
  bound : ∀ ds : List I, ds.length ≤ n →
    Sparse P (fun z => bracketList ds (X z)) (price w A ds)

theorem Scattered.next (h : Scattered P (n+1) w A X) (hw : 0 ≤ w) (d : I) :
    Scattered P n w (A*(w*cost d)) (act d X) := by
  refine ⟨mul_nonneg h.pos (mul_nonneg hw (cost_nonneg _)),?_⟩
  intro ds hd
  rw [← price_cons]
  exact h.bound (d::ds) (Nat.succ_le_succ hd)

theorem Scattered.of_le (h : Scattered P n w A X) {l : ℕ} (hl : l ≤ n) :
    Scattered P l w A X := ⟨h.pos,fun ds hd => h.bound ds (hd.trans hl)⟩

theorem Scattered.plain (h : Scattered P n w A X) : Sparse P X A := by
  simpa only [price_empty,bracketList] using h.bound [] (Nat.zero_le n)

theorem Scattered.commuting (hw : 0 ≤ w)
    (hx : ∀ z d, Modulation.bracket (shift d) (X z) = 0) (h : Sparse P X A) :
    Scattered P n w A X := by
  refine ⟨h.1,?_⟩
  intro ds _
  cases ds with
  | nil => simpa only [price_empty,bracketList] using h
  | cons d ds =>
    simp only [bracketList,hx,bracketList_zero]
    exact sparse_zero P (price_nn hw h.1 _)

theorem Scattered.rows (h : Scattered P n w A X) : Rows P E 2 n w A X :=
  ⟨h.pos,fun ds hd k => of_tested ((h.bound ds hd).mode k)⟩

theorem Scattered.mul (hw : 0 ≤ w) (h : Scattered P n w A X)
    (g : Waves W n w B Y) :
    Rows P E 2 n w (2^n*(2*A)*B) (fun z => X z * Y z) := by
  induction n generalizing A B X Y with
  | zero =>
    simp only [pow_zero,one_mul]
    refine ⟨mul_nonneg (mul_nonneg (by norm_num) h.pos) g.pos,?_⟩
    intro ds hd k
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hd),price_empty]
    exact of_tested (h.plain.wave (g.plain k))
  | succ n ih =>
    have ha := h.pos
    have hb := g.pos
    refine ⟨by positivity,?_⟩
    intro ds hd k
    cases ds with
    | nil =>
      rw [price_empty]
      refine of_tested ((h.plain.wave (g.plain k)).mono ?_)
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (by norm_num))) hb
    | cons d ds =>
      have hl := ih (h.next hw d) (g.of_le (Nat.le_succ n))
      have hr := ih (h.of_le (Nat.le_succ n)) (g.next hw d)
      have hh := (hl.add hr (by decide)).bound ds (Nat.le_of_succ_le_succ hd) k
      simp only [price_cons,bracketList,bracket_mul]
      refine hh.less (le_of_eq ?_)
      rw [pow_succ]
      congr 1
      ring

theorem Scattered.trial (hw : 0 ≤ w) (h : Scattered P 4 w A X)
    (g : Waves W 4 w B Y) :
    Rows P E 2 4 w (A + 16*(2*A)*B) (fun z => X z * (1+Y z)) := by
  simp only [mul_add,mul_one]
  simpa only [show (2:ℝ)^4 = 16 by norm_num] using h.rows.add (E := E) (h.mul hw g) (by decide)

theorem Rows.sum_range {l : ℕ} {Y : ℕ → Ω → Op} (hp : 0 < p)
    (h : ∀ i < l, Rows P E p n w A (Y i)) :
    Rows P E p n w (l*A) (fun z => ∑ i ∈ Finset.range l, Y i z) := by
  induction l with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,Nat.cast_zero,zero_mul]
    refine ⟨le_rfl,?_⟩
    intro ds hd k
    simp only [bracketList_zero,ContinuousLinearMap.zero_apply,norm_zero,price,zero_mul]
    exact Major.fixed hp le_rfl
  | succ l ih =>
    simp only [Finset.sum_range_succ,Nat.cast_succ,add_mul,one_mul]
    exact (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))).add (h l (Nat.lt_succ_self _)) hp

end Critical.Trajectory.FirstContact.Outer.Block

