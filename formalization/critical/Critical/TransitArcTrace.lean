import Critical.TransitArcEarly

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitArcTraceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

def Recorded (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B J V M : ℝ) (x : State) : Prop :=
  ∃ L ∈ Icc M (2*M), GateState W φ m B J V L M x

def Span (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (B J V : ℝ)
    (r : Rules) (N : ℝ) (F : ℝ → State → Fast) (E : ℝ) : Prop :=
  ∀ {L M : ℝ}, N/2 ≤ M → M ≤ L → L ≤ 2*M → L ≤ 4*N →
    ∀ (c : StripChain State (-L) (-M)) (x : State), r.Follows c →
      (∀ h < c.n, ∀ t ∈ c.arc h,
        GateState W φ m B J V L (-t) (c.piece x h t)) →
      ∀ h < c.n, ∀ t ∈ c.arc h, dist (F (-t) (c.piece x h t)) (F L x) ≤ E

def allowance (κ N : ℝ) := Real.exp (-(8*(24*κ))*N)/8

def Reproduces (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup)
    (e : Method q.setup) (B J V R T D N E : ℝ) (j : ℕ) (F : ℝ → State → Fast) : Prop :=
  ∀ (g : Gauge W φ e B (scale j)) (w : Record.Box),
    Ends (d.s.β/2) D j w w → Recorded W φ m B J V (scale j) (state j w) →
    ∀ a, g.grounded R T w (Gauge.project N (g.readings N)) a →
      dist a (F (scale j) (state j w)) ≤ E

structure Trace (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (e : Method q.setup)
    (B J V R T D : ℝ) (r : Rules) (j : ℕ) (κ : ℝ) (F : ℝ → State → Fast) : Prop where
  travel : Span W φ m B J V r (scale j) F (allowance κ (scale j))
  lower : Reproduces W φ m e B J V R T D (scale j) (allowance κ (scale j)) j F
  upper : Reproduces W φ m e.half B J V R T D (scale j) (allowance κ (scale j)) (j+1) F
  launch : ∀ i : Cutoff, 1 ≤ i.length → i.last = j → ∃ Z : Fast, ∀ x,
    Recorded W φ m B J V i.length (Trajectory.Body.entry i x) →
      dist (F i.length (Trajectory.Body.entry i x)) Z ≤ allowance κ (scale j)

def TraceTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method s.setup) (e : Method q.setup)
    (B J V R T : ℝ) (r : Rules) (κ : ℝ) : Prop :=
  ∀ D > (0:ℝ), ∀ᶠ j in atTop, ∃ F, Trace W φ m e B J V R T D r j κ F

variable {E : ℝ}

theorem Span.ends (h : Span W φ m B J V r N F E)
    (hm : N/2 ≤ M) (h₁ : M ≤ L) (h₂ : L ≤ 2*M) (h₃ : L ≤ 4*N)
    {c : StripChain State (-L) (-M)} {x : State}
    (hc : r.Follows c)
    (hs : ∀ i < c.n, ∀ t ∈ c.arc i, GateState W φ m B J V L (-t) (c.piece x i t)) :
    Recorded W φ m B J V L x ∧ Recorded W φ m B J V M (c.node x c.n) ∧
      dist (F M (c.node x c.n)) (F L x) ≤ E := by
  have ha := hs 0 hc.1 _ (left_mem_Icc.mpr (c.le 0))
  rw [c.left,c.initial,c.start,neg_neg] at ha
  have ht := show c.n-1 < c.n by have := hc.1; omega
  have hu := right_mem_Icc.mpr (c.le (c.n-1))
  have hb := hs _ ht _ hu
  have he := h hm h₁ h₂ h₃ c x hc hs _ ht _ hu
  rw [c.right,Nat.sub_add_cancel hc.1,c.stop,neg_neg] at hb he
  exact ⟨⟨L,⟨le_rfl,by linarith only [h₁,h₂]⟩,ha⟩,⟨L,⟨h₁,h₂⟩,hb⟩,he⟩

end Batch
end Critical.Shield.Method.Vary
