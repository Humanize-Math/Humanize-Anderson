import Critical.TransitArcPath
import Critical.TransitArcPaired

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcSectionSideInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}


variable {F : ℝ → State → Fast} {M N H V E ρ : ℝ}

/-- The measured side may use a later zero of the scalar mean.
The two measured coordinates always use the radius of the current dyadic interval. -/
def MeasuredSide (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B J V : ℝ) (F : ℝ → State → Fast) (j : ℕ) (D K N δ E : ℝ) : Prop :=
  ∀ w y : Record.Box, Ends (d.s.β/2) D j w y →
    Recorded W φ m B J V (scale j) (state j w) →
    Recorded W φ m B J V (scale j) (state j y) →
    ∃ a b : Fast, dist a (F (scale j) (state j w)) ≤ E ∧
      dist b (F (scale j) (state j y)) ≤ E ∧
      ∀ ρ, Line a b 0 (firstChange j w y) (secondChange w y) K N δ ρ

structure MeasuredInterval (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B J V : ℝ) (r : Rules) (F : ℝ → State → Fast) (j : ℕ) (D K δ κ : ℝ) : Prop where
  travel : Span W φ m B J V r (scale j) F (allowance κ (scale j))
  lower : MeasuredSide W φ m B J V F j D K (scale j) δ (allowance κ (scale j))
  upper : MeasuredSide W φ m B J V F (j+1) D K (scale j) δ (allowance κ (scale j))
  entry : ∀ i : Cutoff, 1 ≤ i.length → i.last = j → ∀ x y : ℝ,
    Recorded W φ m B J V i.length (Trajectory.Body.entry i x) →
    Recorded W φ m B J V i.length (Trajectory.Body.entry i y) →
    dist (F i.length (Trajectory.Body.entry i x)) (F i.length (Trajectory.Body.entry i y)) ≤
      allowance κ (scale j)

def IntervalTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B J V : ℝ) (r : Rules) (K δ κ : ℝ) : Prop :=
  ∀ D > (0:ℝ), ∀ᶠ j in atTop, ∃ F, MeasuredInterval W φ m B J V r F j D K δ κ

structure RecordedChange (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (B J V : ℝ) (F : ℝ → State → Fast) (j : ℕ) (w : ℕ → Record.Box) (E : ℝ) : Prop where
  lower : Recorded W φ m B J V (scale j) (state j (w j))
  upper : Recorded W φ m B J V (scale (j+1)) (state (j+1) (w (j+1)))
  close : dist (F (scale j) (state j (w j))) (F (scale (j+1)) (state (j+1) (w (j+1)))) ≤ 3*E

theorem RecordedChange.held {w : ℕ → Record.Box} {a b : Fast}
    (h : RecordedChange W φ m B J V F j w (allowance κ (scale j)))
    (hn : 1 ≤ scale j) (hk : 1 ≤ K) (hr : ρ ≤ 24*κ)
    (ha : dist a (F (scale j) (state j (w j))) ≤ allowance κ (scale j))
    (hb : dist b (F (scale (j+1)) (state (j+1) (w (j+1)))) ≤ allowance κ (scale j)) :
    Secant.Held a b K (scale j) ρ := by
  have he : Real.exp (-(8*(24*κ))*scale j) ≤ Real.exp (-(8*ρ)*scale j) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hr]) (scale_pos j).le)
  have hc : ‖a-b‖ ≤ Real.exp (-(8*ρ)*scale j) := by
    rw [← dist_eq_norm]
    have hh := (dist_triangle _ _ _).trans (add_le_add ha h.close)
    refine (dist_triangle_right _ _ _).trans ((add_le_add hh hb).trans ?_)
    unfold allowance
    linarith only [he,Real.exp_pos (-(8*ρ)*scale j)]
  obtain ⟨_,_,_,_,ht⟩ := Trajectory.StripChain.carrier_of_bound hn hk (0:State) 0 hc
  exact ht.held (scale_pos j)

theorem MeasuredInterval.compare (h : MeasuredInterval W φ m B J V r F j D K δ κ)
    (hn : 1 ≤ scale j) (hk : 1 ≤ K) (hr : ρ ≤ 24*κ)
    {w y : ℕ → Record.Box}
    (hw : RecordedChange W φ m B J V F j w (allowance κ (scale j)))
    (hy : RecordedChange W φ m B J V F j y (allowance κ (scale j)))
    (h₁ : Ends (d.s.β/2) D j (w j) (y j))
    (h₂ : Ends (d.s.β/2) D (j+1) (w (j+1)) (y (j+1))) :
    Compared K δ ρ j w y := by
  obtain ⟨a,b,ha,hb,hl⟩ := h.lower _ _ h₁ hw.lower hy.lower
  obtain ⟨a',b',ha',hb',hu⟩ := h.upper _ _ h₂ hw.upper hy.upper
  exact ⟨a,a',b,b',0,hl ρ,hu ρ,hw.held hn hk hr ha ha',hy.held hn hk hr hb hb'⟩

end Batch
end Critical.Shield.Method.Vary
