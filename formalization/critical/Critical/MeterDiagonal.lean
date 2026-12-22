import Critical.MeterMovingChecks
import Critical.ClockFrozenMeter

/-! In the infinitesimal test subtract the response to moving
the reference matrix. No uniformity of a Taylor remainder over the
whole strip is assumed. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance opticalDiagonalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


open Trajectory (Ray)
open Trajectory.Chart (moveCost)
open Trajectory.Chart.Partition (movingRate)

def CorrectedRay (f : Input → ℝ) (w : Input) (a : State) (b V : ℝ) :=
  ∀ c > V, ∀ᶠ h in 𝓝[>] (0:ℝ),
    |f (w+h • direction a)-f w-h*b| ≤ c*h

theorem CorrectedRay.moving {f : Input → ℝ} {w : Input} {a : State} {b d δ : ℝ}
    (h : CorrectedRay f w a b (fieldCost K N c))
    (hk : 0 ≤ K) (hn : 0 < N) (hd : 0 < d)
    (hb : |b| ≤ sensitivity K N δ d * ‖kinetic a‖)
    (ha : ‖kinetic a‖ ≤ moveCost K N δ) :
    Ray f w (direction a) (movingRate K N δ c d) := by
  intro u hu
  let R := sensitivity K N δ d * moveCost K N δ
  have he : fieldCost K N c < u-R := lt_sub_iff_add_lt.mpr hu
  have hv : |b| ≤ R := hb.trans (mul_le_mul_of_nonneg_left ha (by unfold sensitivity; positivity))
  filter_upwards [h _ he,self_mem_nhdsWithin] with t ht ht'
  have ht₀ := (mem_Ioi.mp ht').le
  have hh : |t*b| ≤ t*R := by
    rw [abs_mul,abs_of_nonneg ht₀]
    exact mul_le_mul_of_nonneg_left hv ht₀
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith only [abs_le.mp ht,abs_le.mp hh]

namespace Gauge

def movingClock (g : Gauge W φ m B A) (N : ℝ) (w : Input) :=
  g.scanClock (-w.1) w.2.1 (-N/100)

def movingEntry (g : Gauge W φ m B A) (N : ℝ) (i j : Fin 4) (w : Input) :=
  g.scanMatrix (-w.1) w.2.1 (-N/100) i j

end Gauge

def DiagonalTest (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules)
    (f : ∀ {A}, Gauge W φ m B A → Input → ℝ)
    (b : ∀ {A}, Gauge W φ m B A → Input → State → ℝ) : Prop :=
  ∀ {n : ℕ} {L A : ℝ} (g : Gauge W φ m B A) {w : Input},
    ⌊A⌋₊ = n → N ≤ A → A ≤ -w.1 → Site W φ m B J R N L n w →
    ContinuousAt (f g) w ∧
    (A < -w.1 → -w.1 < (n:ℝ)+1 → w ∈ r.domain N n ∧ NearLip (f g) w ∧
      ∀ a ∈ (r.tests N n).good w, ‖kinetic a‖ ≤ moveCost r.K N r.δ →
        CorrectedRay (f g) w a (b g w a) (fieldCost r.K N r.c))

structure DiagonalTests (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J R N : ℝ) (r : Rules) : Prop where
  scalar : DiagonalTest W φ m B J R N r (fun {_} g => g.movingClock N)
    (fun {_} g => g.clockShift N)
  entries : ∀ i l : Fin 4, i ≤ l → DiagonalTest W φ m B J R N r (fun {_} g => g.movingEntry N i l)
    (fun {_} g w a => g.matrixShift N w a i l)

end Critical.Shield.Method.Vary
