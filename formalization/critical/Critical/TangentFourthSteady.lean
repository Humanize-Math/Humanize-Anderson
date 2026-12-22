import Critical.TangentFourthProduct

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockSteadyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

structure Steady (P : ProbabilityMeasure Ω) (E : Set Ω) (n : ℕ) (w A : ℝ)
    (X : Ω → Op) : Prop where
  pos : 0 ≤ A
  bound : ∀ ds : List I, ds.length ≤ n →
    ∀ᵐ z ∂(P : Measure Ω).restrict E, ‖bracketList ds (X z)‖ ≤ price w A ds

theorem Steady.of_ae (h : ∀ᵐ z ∂(μ).restrict E, Oscillates w A (X z))
    (ha : 0 ≤ A) : Steady P E 4 w A X :=
  ⟨ha,fun ds hd => h.mono fun _ hz => hz.bound ds hd⟩

theorem Steady.action (h : Steady P E n w A X) (hw : 0 ≤ w) (hp : 0 < p) :
    Action P E p n w A X :=
  ⟨h.pos,fun ds hd => (Major.fixed hp (price_nn hw h.pos ds)).mono le_rfl (h.bound ds hd)⟩

theorem Steady.commuting (hw : 0 ≤ w) (ha : 0 ≤ A)
    (hx : ∀ z d, Modulation.bracket (shift d) (X z) = 0)
    (h : ∀ᵐ z ∂(μ).restrict E, ‖X z‖ ≤ A) : Steady P E n w A X := by
  refine ⟨ha,?_⟩
  intro ds _
  cases ds with
  | nil => simpa only [price_empty,bracketList] using h
  | cons d ds =>
    refine .of_forall fun z => ?_
    simp only [bracketList,hx,bracketList_zero,norm_zero]
    exact price_nn hw ha _

theorem Steady.next (h : Steady P E (n+1) w A X) (hw : 0 ≤ w) (d : I) :
    Steady P E n w (A*(w*cost d)) (act d X) := by
  refine ⟨mul_nonneg h.pos (mul_nonneg hw (cost_nonneg _)),?_⟩
  intro ds hd
  rw [← price_cons]
  exact h.bound (d::ds) (Nat.succ_le_succ hd)

theorem Steady.of_le (h : Steady P E n w A X) {l : ℕ} (hl : l ≤ n) :
    Steady P E l w A X := ⟨h.pos,fun ds hd => h.bound ds (hd.trans hl)⟩

theorem Steady.plain (h : Steady P E n w A X) :
    ∀ᵐ z ∂(μ).restrict E, ‖X z‖ ≤ A := by
  simpa only [price_empty,bracketList] using h.bound [] (Nat.zero_le n)

theorem Steady.mul (hp : 0 < p) (hw : 0 ≤ w) (h : Steady P E n w A X)
    (g : Rows P E p n w B Y) :
    Rows P E p n w (2^n*A*B) (fun z => X z * Y z) := by
  induction n generalizing A B X Y with
  | zero =>
    simp only [pow_zero,one_mul]
    refine ⟨mul_nonneg h.pos g.pos,?_⟩
    intro ds hd k
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hd),price_empty]
    refine ((g.plain k).scale h.pos).mono le_rfl
      (h.plain.mono fun z hz => ?_)
    exact ((X z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  | succ n ih =>
    have ha := h.pos
    have hb := g.pos
    refine ⟨by positivity,?_⟩
    intro ds hd k
    cases ds with
    | nil =>
      rw [price_empty]
      refine ((g.plain k).scale h.pos).mono ?_
        (h.plain.mono fun z hz => ((X z).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hz (norm_nonneg _)))
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left ha (one_le_pow₀ (by norm_num))) hb
    | cons d ds =>
      have hl := ih (h.next hw d) (g.of_le (Nat.le_succ n))
      have hr := ih (h.of_le (Nat.le_succ n)) (g.next hw d)
      have hh := (hl.add hr hp).bound ds (Nat.le_of_succ_le_succ hd) k
      simp only [price_cons,bracketList,bracket_mul]
      refine hh.less (le_of_eq ?_)
      rw [pow_succ]
      congr 1
      ring


end Critical.Trajectory.FirstContact.Outer.Block

