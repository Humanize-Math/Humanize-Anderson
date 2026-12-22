import Critical.AnnulusFreeGradientStablePairCoeff

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradStablePairSumFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem LinkBudget.pair_sum (p : LinkBudget s k J hk q₀ ρ C)
    (ht : k ≤ s.grid.k) (hs : active₀) (hj : j < k)
    (Q : ℕ → C(UnitTorus,ℝ)) (hI : 0 ≤ I)
    (hl : ∀ i < j, h.LinkEntry z i j (Q i) κ C ρ)
    (hQ : ∀ i < j, Spatial.Gate.energy (Q i) ≤ I*s.grid.t (i+1)) :
    Spatial.Gate.energy (∑ i ∈ Finset.range j, h.fed z i j (Q i)) ≤ (S₀)*(I*τ) := by
  rw [← restricted_all]
  refine (restricted_sum Set.univ _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (p.pair_coeff ht hj)
    (mul_nonneg hI (s.grid.pos _).le))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [restricted_all]
  exact p.pair_entry ht hs hj hi' (hl i hi') (hQ i hi')

private theorem diff_energy (P Q : C(UnitTorus,ℝ)) :
    Spatial.Gate.energy (P-Q) ≤ Spatial.Gate.energy P + Spatial.Gate.energy Q := by
  rw [← restricted_all,← restricted_all P,← restricted_all Q,restricted,map_sub]
  exact norm_sub_le _ _

theorem LinkBudget.paired_energy (p : LinkBudget s k J hk q₀ ρ C)
    (ht : k ≤ s.grid.k) (hs : active₀) (hz : h.Resolved n k z)
    (hz' : h.Resolved n k z') (hl : h.ActiveLinks k z z' κ C ρ)
    {G : ℝ} (hG : 0 ≤ G) (h₁ : h.EnergyBound (coord n) k G z)
    (h₂ : h.EnergyBound (coord n) k G z') (d : Directions n) (hj : j < k) :
    Spatial.Gate.energy (h.movedInput n z z' d j) ≤ (1+S₀)*(2*G*‖d‖*τ) := by
  let Q : ℕ → C(UnitTorus,ℝ) :=
    fun l => h.incidence (coord n) l z d - h.incidence (coord n) l z' d
  have hb (i : ℕ) (hi : i < k) : Spatial.Gate.energy (Q i) ≤ 2*G*‖d‖*s.grid.t (i+1) :=
    (diff_energy _ _).trans ((add_le_add (h.normalized_energy (coord n) ht h₁ d i hi)
      (h.normalized_energy (coord n) ht h₂ d i hi)).trans_eq (by ring))
  have hu := p.pair_sum ht hs hj Q (show 0 ≤ 2*G*‖d‖ by positivity)
    (fun i hi => hl.both j hj i hi d) (fun i hi => hb i (hi.trans hj))
  have he : h.movedInput n z z' d j = Q j - ∑ i ∈ Finset.range j, h.fed z i j (Q i) :=
    (eq_sub_iff_add_eq.mpr (hz.difference hz' ht d j hj).symm)
  rw [he,add_mul 1,one_mul]
  exact (diff_energy _ _).trans (add_le_add (hb j hj) hu)

end Room
end Gauge
end Critical.Shield.Method.Vary
