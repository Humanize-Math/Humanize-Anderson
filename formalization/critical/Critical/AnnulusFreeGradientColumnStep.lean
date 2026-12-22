import Critical.AnnulusFreeGradientEntry

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradColumnStepFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
variable {z z' : ℕ → Ω}
set_option Elab.async false
variable {k J : ℕ} {C F q₀ ρ I T : ℝ}
open Spatial.Gate

open Spatial.Fourth Tangent.FreeSum
variable {κ r a : ℝ} {i : ℕ}
local notation "τ" => s.grid.t (j+1)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₁" => Real.sqrt (τ)

open Shot Shot.Backheat
variable {Z b H₀ : ℝ} {h}

def FullMoments (h : s.Room w) (k : ℕ) (z : ℕ → Ω) (κ Z : ℝ) :=
  ∀ j, ∀ hj : j < s.grid.k, j < k → ∀ x l,
    let t := Real.sqrt (s.grid.t (j+1))
    ScaledEighth (h.selected hj z ((m.probes t).p l x)) x (2*κ) t (Z*t^4)

/-- The input field may be active on the cells of either realization. The
output is evaluated using only the compression and the probes at z. -/
theorem FullMoments.links (p : h.FullMoments k z κ Z)
    (ht : k ≤ s.grid.k) (hh : Real.sqrt (s.grid.t k) ≤ 1/2)
    (hk : 0 < κ) (hp : RateProbes s K)
    (hb : 1 ≤ b) (hc : 0 ≤ C) (hz : 0 ≤ Z)
    (ha : ThinPrefix s.grid (fun i => h.frozenMask i z) k (b+2) C)
    (ha' : ThinPrefix s.grid (fun i => h.frozenMask i z') k (b+2) C)
    (hρ : 1/b ≤ ρ) (hr : ∀ i < k, compressionPrice s i (2*κ) F ≤ ρ)
    (he : ∀ j, ∀ hj : j < k, h.Panel (hj.trans_le ht) z M H₀ F) :
    h.ActiveLinks k z z' κ (gatePrice m hk C Z) ρ := by
  intro j hj i hi Q hQ
  have hu := (Real.sqrt_le_sqrt (s.grid.increasing hj ht)).trans hh
  exact (he j hj).block_sensor hp hi hk hu hb hc hz
    (fun l hl => ha l (hl.trans_le hj)) (z':=z') (fun l hl => ha' l (hl.trans_le hj))
    hρ (hr i (hi.trans hj)) Q hQ (p j (hj.trans_le ht) hj)

end Room
end Gauge
end Critical.Shield.Method.Vary
