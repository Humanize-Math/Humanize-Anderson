import Critical.TransitArcMeasuredEntry
import Critical.TransitArcMassComparison
import Critical.TransitArcClockExtension

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance arcLiveMeterInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




variable {x y : State} {i : Cutoff} (clock₀ : Meter.ClockExtension)

theorem Recorded.gate (hx : Recorded W φ m B J V M x) :
    GateState W φ m B J V (2*M) M x := by
  obtain ⟨L,hL,hx⟩ := hx
  refine ⟨hx.safe,?_⟩
  intro g j hj t ht hy
  exact hx.early g j hj t ht
    (hy.trans (mul_le_mul_of_nonpos_left hL.2 (neg_nonpos.mpr s.beta.le)))

open Classical in
def StripRange.live (h : StripRange W φ m B J γ N) (clock₀ : Meter.ClockExtension) (M : ℝ) (x : State) : Fast :=
  if hm : M ∈ Icc (N/2) (4*N) then
    clock₀.value N (Meter.raw ν₀ N 0 (h.canonical M hm x)) else 0

theorem StripRange.live_eq (h : StripRange W φ m B J γ N)
    (hm : M ∈ Icc (N/2) (4*N)) (x : State) :
    h.live clock₀ M x = clock₀.value N (Meter.raw ν₀ N 0 (h.canonical M hm x)) := by
  rw [live,dif_pos hm]

namespace MassComparison

variable (f : MassComparison W φ m B J V γ N U κ)
    (h : StripRange W φ m B J γ N)
include f

theorem live_change (hm : M ∈ Icc (N/2) (4*N))
    (hx : GateState W φ m B J V (2*M) M x) (hy : GateState W φ m B J V (2*M) M y)
    (he : x.2 = y.2) : dist (h.live clock₀ M x) (h.live clock₀ M y) ≤ N*clock₀.C*modePrice κ N := by
  rw [h.live_eq clock₀ hm,h.live_eq clock₀ hm]
  have hh := f.route.at_time h hm hm hx hy rfl he
  refine (clock₀.low hh f.frame.positive).trans ?_
  exact mul_le_mul_of_nonneg_left (div_le_self (Real.exp_pos _).le (by norm_num))
    (mul_nonneg f.frame.positive.le (zero_le_one.trans clock₀.large))

theorem live_switch (x : Point) :
    dist (clock₀.value N (h.raw x)) (h.live clock₀ (-x.w.1) x.w.2.1) ≤ N*clock₀.C*modePrice κ N := by
  rw [h.live_eq clock₀ x.window]
  have hh := f.frame.switch h (f.change h) x
  refine (clock₀.low hh f.frame.positive).trans ?_
  exact mul_le_mul_of_nonneg_left (div_le_self (Real.exp_pos _).le (by norm_num))
    (mul_nonneg f.frame.positive.le (zero_le_one.trans clock₀.large))

end MassComparison

theorem MassComparison.live_initial
    (f : MassComparison W φ m B J V γ (scale j) U κ)
    (h : StripRange W φ m B J γ (scale j)) (hi : 1 ≤ i.length) (hj : i.last = j) (x y : ℝ)
    (hx : Recorded W φ m B J V i.length (Trajectory.Body.entry i x))
    (hy : Recorded W φ m B J V i.length (Trajectory.Body.entry i y)) :
    dist (h.live clock₀ i.length (Trajectory.Body.entry i x)) (h.live clock₀ i.length (Trajectory.Body.entry i y)) ≤
      scale j*clock₀.C*modePrice κ (scale j) := by
  obtain ⟨hl,hu⟩ := i.dyadic hi
  rw [hj] at hl hu
  have hm : i.length ∈ Icc (scale j/2) (4*scale j) :=
    ⟨by linarith only [hl,scale_pos j],by linarith only [hu,scale_pos j]⟩
  exact f.live_change clock₀ h hm hx.gate hy.gate rfl

end Batch
end Critical.Shield.Method.Vary
