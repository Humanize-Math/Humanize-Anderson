import Critical.AnnulusFreeGradientStablePairSum
import Critical.AnnulusFreeGradientStablePairRate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradStableCutFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Tangent.Cylindrical.Channel Tangent.Cylindrical.Local
variable {n : ℕ}

variable {h} {hk : 0 < κ}
local notation "active₀" => Spatial.Gate.Sparse (fun i => h.frozenMask i z) (diameterAt s) k J (rangeFactor s) q₀
local notation "G₀" => linkGain hk C
local notation "S₀" => scaleGain q (G₀) J

open Metric
/-- Both terms use the operator direction of the second sample.
Only the values in a ball of twice the target radius are tested. -/
def LocalChange (h : s.Room w) (k : ℕ) (z z' : ℕ → Ω) (d : Directions n) (x : UnitTorus)
    (κ r R N : ℝ) : Prop :=
  ∀ i < k, restricted (closedBall x (2*R))
    (h.crossRate n i z z' d - h.incidence (coord n) i z' d) ≤
    w.2.1.2.1*N^2*‖d‖*Real.exp (-(6*(κ/8))*(R/r))*s.grid.t (i+1)

theorem LinkBudget.local_moved (p : LinkBudget s k J hk q₀ ρ C)
    (ht : k ≤ s.grid.k) (hs : active₀) (hz : h.Resolved n k z)
    (hz' : h.Resolved n k z') (hl : h.ActiveLinks k z z' κ C ρ)
    (hg : 0 ≤ w.2.1.2.1) {G : ℝ} (hG : 0 ≤ G) (hg' : G ≤ w.2.1.2.1*N)
    (h₁ : h.EnergyBound (coord n) k G z)
    (h₂ : h.EnergyBound (coord n) k G z') (hn : 2 ≤ N) (he : 2*(S₀) ≤ N)
    (hr : 0 < r) (hR : 0 ≤ R) (hL : Real.exp (-(κ/8)*(R/r)) ≤ 1/N^12)
    {d : Directions n} {x : UnitTorus} (hu : h.LocalChange k z z' d x κ r R N) :
    h.MovedPrice k z z' d x κ r R N := by
  intro i hi
  have hN : 0 < N := by linarith only [hn]
  have hS : 1 + (S₀) ≤ N := by linarith only [he,hn]
  have ht' := s.grid.pos (i+1)
  have he' : Spatial.Gate.energy (h.movedInput n z z' d i) ≤
      N*(2*(w.2.1.2.1*N)*‖d‖*s.grid.t (i+1)) :=
    (p.paired_energy ht hs hz hz' hl hG h₁ h₂ d hi).trans (mul_le_mul hS
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hg' (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg _)) ht'.le)
      (by positivity) hN.le)
  refine (bill_split (by positivity : 0 ≤ 4*(κ/8)) hr x _ (2*R)).trans ?_
  refine le_trans ?_ (input_tail hn hg (norm_nonneg d) ht'.le
    (by positivity : 0 ≤ κ/8) hr hR hL)
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left he' (Real.exp_pos _).le)
  rw [hz.moved_input hz' ht d i hi]
  exact hu i hi

end Room
end Gauge
end Critical.Shield.Method.Vary
