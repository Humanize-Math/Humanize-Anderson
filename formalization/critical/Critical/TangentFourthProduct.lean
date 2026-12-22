import Critical.TangentFourthAction

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Block
open PAM4D FixedMass MeasureTheory Modes Filter Topology Modulation
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBlockProductFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {D : ℝ} {m : ℕ}

theorem Rows.lower (h : Rows P E p n w A X) (hm : m ≤ p) :
    Rows P E m n w A X :=
  ⟨h.pos,fun ds hd k => (h.bound ds hd k).lower hm⟩

theorem Action.lower (h : Action P E p n w A X) (hm : m ≤ p) :
    Action P E m n w A X :=
  ⟨h.pos,fun ds hd => (h.bound ds hd).lower hm⟩

theorem Rows.increase (h : Rows P E p n w A X) (hw : 0 ≤ w) (hc : A ≤ B) :
    Rows P E p n w B X := by
  refine ⟨h.pos.trans hc,?_⟩
  intro ds hd k
  exact (h.bound ds hd k).less (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (pow_nonneg hw _)) (tariff_nonneg _))

theorem Action.rows (h : Action P E p n w A X) : Rows P E p n w A X := by
  refine ⟨h.pos,?_⟩
  intro ds hd k
  refine (h.bound ds hd).mono le_rfl (.of_forall fun z => ?_)
  exact ((bracketList ds (X z)).le_opNorm _).trans_eq
    (by rw [(torusOperatorMode_orthonormal 1).norm_eq_one,mul_one])

theorem Action.of_ae (hp : 0 < p) (h : ∀ᵐ z ∂(μ).restrict E, Oscillates w A (X z))
    (hw : 0 ≤ w) (ha : 0 ≤ A) : Action P E p 4 w A X := by
  refine ⟨ha,?_⟩
  intro ds hd
  refine (Major.fixed hp (price_nn hw ha ds)).mono le_rfl ?_
  exact h.mono fun _ hz => hz.bound ds hd

theorem Action.of_all (hp : 0 < p) (h : ∀ z, Oscillates w A (X z))
    (hw : 0 ≤ w) (ha : 0 ≤ A) : Action P E p 4 w A X :=
  Action.of_ae hp (.of_forall h) hw ha

theorem Rows.commuting (hp : 0 < p) (hw : 0 ≤ w) (ha : 0 ≤ A)
    (hx : ∀ z d, Modulation.bracket (shift d) (X z) = 0)
    (h : ∀ k, Major P E p (fun z => ‖X z (e k)‖) A) :
    Rows P E p n w A X := by
  refine ⟨ha,?_⟩
  intro ds _ k
  cases ds with
  | nil => simpa only [price_empty,bracketList] using h k
  | cons d ds =>
    refine (Major.fixed hp (price_nn hw ha (d::ds))).mono le_rfl (.of_forall fun z => ?_)
    simp only [bracketList,hx,bracketList_zero,ContinuousLinearMap.zero_apply,norm_zero]
    exact price_nn hw ha _

theorem Action.commuting (hp : 0 < p) (hw : 0 ≤ w)
    (hx : ∀ z d, Modulation.bracket (shift d) (X z) = 0)
    (h : Major P E p (fun z => ‖X z‖) A) :
    Action P E p n w A X := by
  refine ⟨h.1,?_⟩
  intro ds _
  cases ds with
  | nil => simpa only [price_empty,bracketList] using h
  | cons d ds =>
    refine (Major.fixed hp (price_nn hw h.1 (d::ds))).mono le_rfl (.of_forall fun z => ?_)
    simp only [bracketList,hx,bracketList_zero,norm_zero]
    exact price_nn hw h.1 _

theorem Action.mul (hp : 0 < p) (hw : 0 ≤ w) (h : Action P E (2*p) n w A X)
    (g : Rows P E (2*p) n w B Y) :
    Rows P E p n w (2^n*A*B) (fun z => X z * Y z) := by
  induction n generalizing A B X Y with
  | zero =>
    simp only [pow_zero,one_mul]
    refine ⟨mul_nonneg h.pos g.pos,?_⟩
    intro ds hd k
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hd),price_empty]
    refine (h.plain.product (g.plain k) (fun _ => norm_nonneg _)).mono le_rfl
      (.of_forall fun z => ?_)
    exact (X z).le_opNorm _
  | succ n ih =>
    have ha := h.pos
    have hb := g.pos
    refine ⟨by positivity,?_⟩
    intro ds hd k
    cases ds with
    | nil =>
      rw [price_empty]
      refine (h.plain.product (g.plain k) (fun _ => norm_nonneg _)).mono ?_
        (.of_forall fun z => (X z).le_opNorm _)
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

