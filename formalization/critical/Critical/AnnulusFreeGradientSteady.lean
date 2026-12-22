import Critical.AnnulusFreeGradientLayer

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradSteadyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- The thresholds at which the shorter radii and the off-diagonal part
of the pointwise kernel can be absorbed in one common remainder. -/
structure LinkBudget (s : Gauge W φ m B A) (k J : ℕ) {κ : ℝ} (hk : 0 < κ)
    (q₀ ρ C : ℝ) : Prop where
  long : 1 ≤ q₀
  cost : 0 ≤ C
  nonneg : 0 ≤ ρ
  small : ρ ≤ 1
  ratios : 1 ≤ q₀ * ρ^2
  envelope : Real.exp (-κ * rangeFactor s) ≤ ρ^2
  reserve : scaleGain q (linkGain hk C) J*k*(linkGain hk C * ρ) ≤ 1/2

variable {h}
theorem LinkBudget.control {hk : 0 < κ} (p : LinkBudget s k J hk q₀ ρ C)
    (ht : k ≤ s.grid.k) (hr : 0 < r) (ha : |a| * Real.sqrt (s.grid.t k) ≤ κ*r)
    (hs : Sparse (fun i => h.frozenMask i z) (diameterAt s) k J (rangeFactor s) q₀)
    (x : UnitTorus) {Q U : ℕ → C(UnitTorus,ℝ)}
    (hf : ∀ j < k, Q j = U j + ∑ i ∈ Finset.range j, h.fed z i j (Q i))
    (hl : ∀ j < k, ∀ i < j, h.LinkEntry z i j (Q i) κ C ρ)
    (hI : 0 ≤ I) (hu : ∀ j < k, weightedEnergy a r x (U j) ≤ I*s.grid.t (j+1)) :
    ∀ j < k, weightedEnergy a r x (Q j) ≤
      2*scaleGain q (linkGain hk C) J * I * s.grid.t (j+1) := by
  let W₀ := tilt a r x
  have hh := linkGain_nn hk p.cost
  have hd : 0 ≤ linkGain hk C * ρ := mul_nonneg hh p.nonneg
  have hu' (j : ℕ) (hj : j < k) : Spatial.Gate.energy (W₀ (U j)) / diameterAt s j ≤ I :=
    (div_le_iff₀ (s.grid.pos (j+1))).mpr (hu j hj)
  have he (j : ℕ) (hj : j < k) :
      W₀ (Q j) = W₀ (U j) + ∑ i ∈ Finset.range j, W₀ (h.fed z i j (Q i)) := by
    rw [hf j hj,map_add,map_sum]
  have hv := solve_radii (s:=s) (Q:=fun j => W₀ (Q j)) (U:=fun j => W₀ (U j))
    (V:=fun i j => W₀ (h.fed z i j (Q i))) ht p.long hh hd hI (le_refl 0) hs he hu'
    (fun n j hj i hi =>
      (hl j hj i hi).layer (hj.trans_le ht) hi hk p.cost p.nonneg p.small p.ratios p.envelope
        hr ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (s.grid.increasing hj ht))
          (abs_nonneg a)).trans ha) x n) p.reserve
  intro j hj
  simpa only [mul_zero,add_zero] using (div_le_iff₀ (s.grid.pos (j+1))).mp (hv j hj)

end Room
end Gauge
end Critical.Shield.Method.Vary
