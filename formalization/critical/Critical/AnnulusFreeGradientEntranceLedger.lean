import Critical.AnnulusFreeGradientEntranceBeam
import Critical.AnnulusFreeGradientColumnStep
import Critical.AnnulusFreeGradientResolve

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradEntranceLedgerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Shot Shot.Backheat Tangent.Cylindrical.Channel
variable {Z b H₀ G : ℝ} {n : ℕ} [NeZero n] {hk : 0 < κ} {h}

def entryCharge (m : Method q.setup) (hk : 0 < κ) (C Z : ℝ) (J : ℕ) :=
  2 * scaleGain q (linkGain hk (gatePrice m hk C Z)) J

theorem entryCharge_nn (m : Method q.setup) (hk : 0 < κ) (hz : 0 ≤ Z) (C : ℝ) (J : ℕ) :
    0 ≤ entryCharge m hk C Z J := by
  unfold entryCharge scaleGain
  have := scaleBound_pos q
  have := linkGain_nn hk (gatePrice_nonneg m hk C hz)
  positivity

theorem FullMoments.prices (p : h.FullMoments k z κ Z)
    (ht : k ≤ s.grid.k) (hh : Real.sqrt (s.grid.t k) ≤ 1/2)
    (hp : RateProbes s K)
    (hb : 1 ≤ b) (hc : 0 ≤ C) (hz : 0 ≤ Z)
    (hthin : ThinPrefix s.grid (fun i => h.frozenMask i z) k (b+2) C)
    (hρ : 1/b ≤ ρ) (hs : ∀ i < k, compressionPrice s i (2*κ) F ≤ ρ)
    (hu : ∀ i < k, earlyError s κ F * ‖(h.channels 0 0).lift‖ ≤ s.grid.t (i+1))
    (he : ∀ j, ∀ hj : j < k, h.Panel (hj.trans_le ht) z M H₀ F)
    (hs' : Sparse (fun i => h.frozenMask i z) (diameterAt s) k J (rangeFactor s) q₀)
    (hbudget : LinkBudget s k J hk q₀ ρ (gatePrice m hk C Z))
    (hresolve : h.Resolved n k z) (hn : k < n)
    (hg : |w.2.1.2.1| ≤ 8)
    (hr : 0 < r) (ha : 0 ≤ a)
    (ha' : |4*a| * Real.sqrt (s.grid.t k) ≤ κ*r)
    (hε : h.data.i.ε * φ.radius ≤ r) (hr' : Real.sqrt (s.grid.t k) ≤ 2*r)
    (L : ℝ)
    (hG : entryCharge m hk C Z J *
        (entrancePrice m hk Z A w.2.1.2.1 * aperture m a) ≤ G) :
    h.EnergyBound (coord n) k G z ∧ h.beamLedger n k z a r G L := by
  have hL := p.links ht hh hk hp hb hc hz hthin hthin hρ hs he
  have h₁ := entrancePrice_nn m hk hz A w.2.1.2.1
  have h₂ : 1 ≤ aperture m a := Real.one_le_exp_iff.mpr (by positivity)
  have h₃ := entryCharge_nn m hk hz C J
  constructor
  · refine hbudget.energy ht hs' hresolve hL hg h₁
      ((mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h₁ h₂) h₃).trans hG) ?_
    intro d hd i hi
    exact (he i hi).entrance_direct hp hk hz hresolve (hu i hi)
      (p i (hi.trans_le ht) hi) d hd
  refine hbudget.beam ht hs' hresolve hL hr ha'
    (mul_nonneg h₁ (aperture_pos _ _).le) hG ?_
  intro c d hd i hi
  have he' := Real.sqrt_le_sqrt (s.grid.increasing hi ht)
  exact (he i hi).entrance_beam hp hk hz ha hr
    ((mul_le_mul_of_nonneg_left he' (abs_nonneg _)).trans ha')
    hε (he'.trans hr') (Nat.lt_of_le_of_lt hi hn) hresolve (hu i hi)
    (p i (hi.trans_le ht) hi) d hd c L

end Room
end Gauge
end Critical.Shield.Method.Vary
