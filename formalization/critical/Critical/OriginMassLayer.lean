import Critical.OriginMassSource
import Critical.ModulationSum

/-! Insertions up to the face of measurement. The probabilities refer
to the original, unrestored sampling distribution. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance originLayerInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def layerDelta (j : ℕ) :=
  m.increase W φ h.data.i s.grid B h.data.c h.data.kinetic h.symbol s.rolling_good.2.1.1 j

def Activation (j : ℕ) (R : ℝ) :=
  ∀ l < j, ∀ i, (supply P).real (m.active W φ h.data.i s.grid B h.data.c h.data.kinetic
    h.symbol s.rolling_good.2.1.1 l i) ≤ R

theorem layer_eq (l : ℕ) (z : ℕ → Ω) :
    h.layerDelta l z = s.potentialAt (l+1) w z - s.potentialAt l w z := by
  rw [h.potential,h.potential]
  rfl

theorem layer_bound (l : ℕ) (hl : l < s.grid.k) (z : ℕ → Ω) :
    ‖h.layerDelta l z‖ ≤ 2*(q.setup.potential/s.startTime) := by
  rw [layer_eq,h.potential,h.potential,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h.bounded hl _) (h.bounded hl.le _))

def layerCharge (s : Gauge W φ m B A) (t R : ℝ) :=
  8000000*Real.sqrt ((t*(2*(q.setup.potential/s.startTime)))^2*81*Real.sqrt R)/t

theorem layer_tests (hj : j ≤ s.grid.k) (hr : 0 ≤ R) (ha : h.Activation j R)
    {t : ℝ} (ht : 0 < t) (hu : s.grid.t j ≤ t)
    (k : I) (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    Shot.ShiftTests (ν₁) (fun z => ∑ l ∈ Finset.range j, h.layerDelta l z) k
      (Real.sqrt t) (j * layerCharge s t R) := by
  refine TestedShifts.range (Z := h.layerDelta) fun l hl => ?_
  have hh := hl.trans_le hj
  have hs := m.increase_modulated W φ h.data.i s.grid B h.data.c h.data.kinetic
    h.symbol s.rolling_good.2.1.1 l hh hr ht ((s.grid.increasing hl hj).trans hu) (-k)
    (negative_small k hk) (ha l hl) (h.layer_bound l hh)
  refine TestedShifts.unscale ht ?_
  exact ⟨hs.zero.mode k,hs.one.mode k,hs.two.mode k⟩

theorem bare_tests (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j)
    (hr : 0 ≤ R) (ha : h.Activation j R) (hi : h.data.i.ε * φ.radius < 1 / 2)
    (k : I) (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    let a := h.contact hj hy
    Shot.ShiftTests (ν₁) a.bare k (Real.sqrt a.S) (h.startCost + j*layerCharge s a.S R) := by
  intro a
  have hv := h.layer_tests hj hr ha a.positive (s.grid.onArc hj hy).before k hk
  have he : a.bare = fun z =>
      -s.potentialAt 0 w z - ∑ l ∈ Finset.range j, h.layerDelta l z := by
    funext z
    simp_rw [h.layer_eq]
    rw [Finset.sum_range_sub (fun l => s.potentialAt l w z),h.potential,h.potential]
    change -(a.b.V z) = _ - (a.b.V z - _)
    abel
  rw [he]
  exact (h.start_shifts k hi _ (Real.sqrt_nonneg _)).sub hv

end Room
end Gauge
end Critical.Shield.Method.Vary
