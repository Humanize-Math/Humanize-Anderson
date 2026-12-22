import Critical.SpatialCut
import Critical.SpatialRow

/-! The two possible large costs along a dyadic history. Both use
the actual retained prefix, including masks before the observed face. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 105000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


def quarterTime (T : ℝ) (i : ℕ) := Real.exp (2*T)/4^(i+1)

def stepRadius (T : ℝ) (i : ℕ) := Real.sqrt (3*quarterTime T i)

def exception (a : Course (Space Ω) m)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (j : ℕ) (T b γ d K : ℝ) (z : Space Ω) (x : UnitTorus) (i : ℕ) : Prop :=
  let s := stepRadius T i
  a.τ ≤ quarterTime T i ∧
    ((∃ (y : Contact (Space Ω) β) (u : UnitTorus), Frozen a (lastAt a.r j (s^2)) s y ∧
        dist x u ≤ K*s ∧ ¬ LocalSlot y z s b γ d u) ∨
      ∃ l < j, s^2 ≤ a.r.t (l+1) ∧ a.r.t (l+1) ≤ K*s^2 ∧
        ∃ u, dist x u ≤ K*s ∧ (Reset.sheet W a ⌊a.i.length⌋₊ l).m z u ≠ 0)

open Classical in
def Rare (a : Course (Space Ω) m)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (j : ℕ) (T b γ d K H : ℝ) : Prop :=
  ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*a.i.length) ∧
    ∀ z ∉ E, ∀ (h : ℕ) (x : UnitTorus),
      (((Finset.range h).filter (exception a W j T b γ d K z x)).card:ℝ) ≤ H

theorem quarter_pos (T : ℝ) (i : ℕ) : 0 < quarterTime T i := by
  unfold quarterTime
  positivity

theorem step_pos (T : ℝ) (i : ℕ) : 0 < stepRadius T i :=
  Real.sqrt_pos.2 (by have := quarter_pos T i; positivity)

theorem step_sq (T : ℝ) (i : ℕ) : stepRadius T i ^ 2 = 3*quarterTime T i :=
  Real.sq_sqrt (by have := quarter_pos T i; positivity)

theorem step_half (T : ℝ) (i : ℕ) : stepRadius T (i+1) * 2 = stepRadius T i := by
  have hh := step_pos T i
  have ht := step_pos T (i+1)
  apply (sq_eq_sq₀ (by positivity) hh.le).1
  rw [mul_pow,step_sq,step_sq,quarterTime,quarterTime,pow_succ (4:ℝ) (i+1)]
  ring

end Critical.Shield.Spatial
