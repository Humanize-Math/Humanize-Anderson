import Critical.TransitArcOverlap
import Critical.TransitArcMassInput

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance stripFloorArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem StripPoint.window (x : Point) : -x.w.1 ∈ Icc (N/2) (4*N) := by
  obtain ⟨_,_,_,_,hv⟩ := x.visit
  exact ⟨hv.lengths.1,hv.lengths.2.1⟩

theorem StripPoint.gate (x : Point) :
    GateState W φ m B J V (2*(-x.w.1)) (-x.w.1) x.w.2.1 := by
  obtain ⟨_,L,_,_,hv⟩ := x.visit
  refine ⟨hv.current.safe,?_⟩
  intro g j hj t ht hy
  have hh : L ≤ 2*(-x.w.1) := by linarith only [hv.short,hv.time.2,hv.right]
  exact hv.current.early g j hj t ht
    (hy.trans (mul_le_mul_of_nonpos_left hh (neg_nonpos.mpr s.beta.le)))

theorem StripPoint.slot (x : Point) : (x.n:ℝ) ≤ -x.w.1 ∧ -x.w.1 ≤ (x.n:ℝ)+1 := by
  obtain ⟨_,_,_,_,hv⟩ := x.visit
  exact hv.lengths.2.2

theorem nominal_range (hn : 6 ≤ N) (hm : M ∈ Icc (N/2) (4*N)) :
    N/3 ≤ (⌊M⌋₊:ℝ) ∧ (⌊M⌋₊:ℝ) ≤ 4*N :=
  ⟨by linarith only [Nat.lt_floor_add_one M,hn,hm.1],
    (Nat.floor_le (by linarith only [hn,hm.1] : 0 ≤ M)).trans hm.2⟩

namespace StripRange
variable (h : StripRange W φ m B J γ N)

/-- Use the same strip at an integer time regardless of which side is visited. -/
def nominal (M : ℝ) (hm : M ∈ Icc (N/2) (4*N)) : Station W φ m B γ N ⌊M⌋₊ :=
  h.station ⌊M⌋₊ (nominal_range h.large hm).1 (nominal_range h.large hm).2

def canonical (M : ℝ) (hm : M ∈ Icc (N/2) (4*N)) (x : State) :=
  (h.nominal M hm).modes (-M,x,0)

def sampleAt (x : Point) := h.canonical (-x.w.1) x.window x.w.2.1

theorem sample_eq (x : Point) (hu : -x.w.1 < (x.n:ℝ)+1)
    (hy : (h.nominal (-x.w.1) x.window).gauge.Room (-(-x.w.1),x.w.2.1,0)) :
    h.modes x = h.sampleAt x := by
  have hf : ⌊-x.w.1⌋₊ = x.n := (Nat.floor_eq_iff
    ((Nat.cast_nonneg _).trans x.slot.1)).mpr ⟨x.slot.1,hu⟩
  have ha := (h.around x).self_of_nhds
  have he {n k : ℕ} (hn : n = k) {hn₁ : N/3 ≤ (n:ℝ)} {hn₂ : (n:ℝ) ≤ 4*N}
      {hk₁ : N/3 ≤ (k:ℝ)} {hk₂ : (k:ℝ) ≤ 4*N} {w : Input}
      (h₁ : (h.station n hn₁ hn₂).gauge.Room w)
      (h₂ : (h.station k hk₁ hk₂).gauge.Room (-(-w.1),w.2.1,0)) :
      (h.station n hn₁ hn₂).modes w = (h.station k hk₁ hk₂).modes (-(-w.1),w.2.1,0) := by
    subst k
    rw [neg_neg] at h₂ ⊢
    funext j ω
    unfold Station.modes
    rw [Shot.harmonic_eq _ _ h₁,Shot.harmonic_eq _ _ h₂]
    rfl
  exact he hf.symm ha hy

end StripRange
end Batch
end Critical.Shield.Method.Vary
