import Critical.OriginNoiseWave
import Critical.OriginMaskVelocity

/-! Initial noise variation on the untruncated part of the
phase law. The multiplier can be cut off everywhere else without
assuming any differentiability on the exceptional set. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originNoiseStartInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "e" => torusOperatorMode 1
local notation "ν₁" => Seed.product P

def noiseMove (w : Input) : Input :=
  (0,(0,w.2.1.2.1,0),0)

open Classical in
def clippedJet (z : ℕ → Ω) :=
  if h.Dry z then h.roughAt z else (0:Op)

theorem clippedJet_bound (z : ℕ → Ω) : ‖h.clippedJet z‖ ≤ B/h.data.i.ε^2 := by
  rw [clippedJet]
  split
  next hz =>
    rw [roughAt,norm_neg]
    exact (torusMultiplication_norm_le (h.raw z)).trans (le_of_lt hz)
  next =>
    have := (s.start 0).hb
    rw [norm_zero]
    positivity

theorem clip_commute (z : ℕ → Ω) (k : I) :
    Outer.Modulation.bracket (Outer.Modulation.shift k) (h.clippedJet z) = 0 := by
  rw [clippedJet]
  split
  · have hh := shift_commutes k (h.raw z)
    change Outer.Modulation.bracket _ (-(torusMultiplication (h.raw z))) = _
    rw [Outer.Modulation.bracket,neg_mul,mul_neg,neg_sub_neg]
    exact (sub_eq_zero.mpr (sub_eq_zero.mp hh).symm)
  · simp [Outer.Modulation.bracket]

theorem initial_noise (z : ℕ → Ω) (hz : h.Dry z) :
    h.initialJet (noiseMove w) s.surface z = h.clippedJet z := by
  rw [clippedJet,if_pos hz]
  simp [initialJet,rawJet,noiseMove,roughAt,raw]

theorem noise_weight (z : ℕ → Ω) (hz : h.Dry z) :
    h.weightAt (noiseMove w) z ≤ B/h.data.i.ε^2 := by
  rw [weightAt,h.initial_noise z hz]
  refine max_le ?_ (h.clippedJet_bound z)
  change ‖(0:Lifts.MatrixData)‖*s.reserve ≤ _
  rw [norm_zero,zero_mul]
  exact (norm_nonneg _).trans (h.clippedJet_bound z)

theorem noise_test (hj : j < s.grid.k) (hy : y ∈ s.grid.arc j)
    (hr : 0 ≤ R) (ha : h.Activation j R) (hi : h.data.i.ε * φ.radius < 1 / 2)
    (k : I) (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    let a := h.contact hj.le hy
    let C := h.liftCost j R a.S
    Majorized (ν₁) (Shot.deltaC (Shot.sandwiched a h.clippedJet) k)
      (16*a.S*(B/h.data.i.ε^2)*C*(2+C)) := by
  intro a C
  have ht := a.positive
  have hp : 0 ≤ prefactor s a.S := le_trans (by norm_num) (prefactor_le s ht).1
  have hn (l : I) (hl : squareSum (periodicFrequency 1 l) ≤ 128) :
      Shot.ShiftTests (ν₁) (Shot.liftOp a) l (Real.sqrt a.S) C :=
    Shot.lift_tested a (by positivity) (h.bare_tests hj.le hy hr ha hi l hl)
      (h.green_shifts hj hy (-l) (negative_small l hl)) (Real.sqrt_nonneg _)
  have hb := (s.start 0).hb
  have he := Shot.multiplier_tested a (Real.sqrt_nonneg _) (by positivity)
    h.clippedJet_bound (fun z => h.clip_commute z (-k)) (hn k hk) (hn _ (negative_small _ hk))
  rwa [Real.sq_sqrt ht.le] at he

end Room
end Gauge
end Critical.Shield.Method.Vary
