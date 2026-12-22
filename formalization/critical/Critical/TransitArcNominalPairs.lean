import Critical.TransitArcMassFrame

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcPairsNominalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {j : ℕ} {A A' : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


open LinearFlow Gauge

variable {R T K δ κ L ξ D U : ℝ}

open Trajectory (StripChain)
variable {γ : ℝ} {q : Plan γ} {e : Method q.setup}
  {F : ℝ → State → Fast} {M N H V : ℝ}

open Trajectory (Slot StripField activeStrip NearLip Ray direction)
local notation "Input" => ℝ × State × State


local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Modes4" => Grid 4 → (ℕ → Ω) → ℝ
variable {n : ℕ} {w : Input} {a b : ℝ} {C E : ℝ}

variable {γ₁ : ℝ} {q₁ : Plan γ₁} {e₁ : Method q₁.setup}
variable {h : StripRange W φ m B J γ N}
local notation "Point" => StripPoint W φ m B J V N


/-- Only one input at the upper face is tested. The mass and all the
other physical parameters remain fixed as the sampling grid changes. -/
def SwitchChange (h : StripRange W φ m B J γ N) (V E : ℝ) : Prop :=
  ∀ x : StripPoint W φ m B J V N, -x.w.1 = (x.n:ℝ)+1 →
    Meter.LowChange ν₀ N (h.modes x) (h.sampleAt x) E

namespace MassFrame
variable (f : MassFrame W φ m B J V γ N R κ)
variable (h : StripRange W φ m B J γ N)
variable (hd : NominalSigned W φ m B J γ N R κ)
variable (hs : SwitchChange h V (modePrice κ N/3))
include f

include hs in
theorem switch (x : Point) :
    Meter.LowChange ν₀ N (h.modes x) (h.sampleAt x) (modePrice κ N/3) := by
  rcases x.slot.2.eq_or_lt with he|hl
  · exact hs x he
  have hw := (f.safe x.window (h.nominal _ x.window)
    (w:=(-(-x.w.1),x.w.2.1,0)) (neg_neg _).symm x.gate.safe).1.self_of_nhds
  rw [h.sample_eq x hl hw]
  exact Meter.LowChange.refl (div_nonneg (Real.exp_pos _).le (by norm_num))

include hd in
theorem at_time {M M' : ℝ} (hm : M ∈ Icc (N/2) (4*N)) (hm' : M' ∈ Icc (N/2) (4*N))
    {x y : State} (hx : GateState W φ m B J V (2*M) M x)
    (hy : GateState W φ m B J V (2*M') M' y) (ht : M = M') (he : x.2 = y.2) :
    Meter.LowChange ν₀ N (h.canonical M hm x) (h.canonical M' hm' y) (modePrice κ N/3) := by
  subst M'
  exact f.compare h hd hm hx hy he

include hd hs in
theorem overlap (x y : Point) (ht : x.w.1 = y.w.1) (he : x.w.2.1.2 = y.w.2.1.2) :
    Meter.LowChange ν₀ N (h.modes x) (h.modes y) (modePrice κ N) := by
  have hxy := f.at_time h hd x.window y.window x.gate y.gate (congrArg Neg.neg ht) he
  have hn := f.positive.le
  exact Meter.LowChange.combine hn (f.switch h hs x)
    (Meter.LowChange.combine hn hxy (f.switch h hs y).symm le_rfl) (by linarith)

include hd hs in
theorem pairs (hr : ∀ x : Point, h.raw x ∈ interior (Meter.box D)) :
    StripPairs h V D (modePrice κ N) :=
  ⟨hr,fun x y _ ht he _ => f.overlap h hd hs x y ht he,
    fun x y _ _ ht he => f.overlap h hd hs x y ht he⟩

end MassFrame
end Batch
end Critical.Shield.Method.Vary
