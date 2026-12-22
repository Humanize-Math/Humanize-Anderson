import Critical.AnnulusFreeGradientRows
import Critical.AnnulusFreeGradientSchur
import Critical.AnnulusFreeGradientChange

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradOperatorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- A pointwise short-range bound, before integrating over the response point. -/
def LinkEntry (h : s.Room w) (z : ℕ → Ω) (i j : ℕ) (Q : C(UnitTorus,ℝ)) (κ C ρ : ℝ) :=
  ∀ y, h.frozenMask j z y ≠ 0 →
    |h.fed z i j Q y| ≤
      (C*(scaleFraction s i j + ρ)/s.grid.t (i+1))*weightedEnergy (2*κ) (Real.sqrt (s.grid.t (j+1))) y Q

def linkGain (hk : 0 < κ) (C : ℝ) := 3 * C * Real.sqrt (decayVolume hk)
theorem linkGain_nn (hk : 0 < κ) (hC : 0 ≤ C) : 0 ≤ linkGain hk C := by
  unfold linkGain
  positivity

theorem fraction_size (hj : j < s.grid.k) (hi : i < j) : scaleFraction s i j ≤ 1 :=
  (div_le_one (Real.sqrt_pos.mpr (s.grid.pos (j+1)))).mpr
    (Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hi.le) hj))

theorem fraction_small (hρ : 0 ≤ ρ) (hs : 1 ≤ q₀ * ρ^2)
    (ht : q₀*σ₀ < τ) : scaleFraction s i j ≤ ρ := by
  have he := s.grid.pos (i+1)
  have he' := s.grid.pos (j+1)
  unfold scaleFraction diameterAt
  rw [div_le_iff₀ (Real.sqrt_pos.mpr he')]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt he.le,Real.sq_sqrt he'.le]
  have hb := mul_le_mul_of_nonneg_right ht.le (sq_nonneg ρ)
  nlinarith only [hb,mul_le_mul_of_nonneg_right hs he.le]

variable {h} {Q : C(UnitTorus,ℝ)}
theorem LinkEntry.into (hk : 0 < κ) (hc : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hr : 0 < r) (ha : |a| * (r₁) ≤ κ*r)
    (hl : h.LinkEntry z i j Q κ C ρ) (x : UnitTorus) (n : ℕ)
    (F : Set UnitTorus) (hm : MeasurableSet F) {d : ℝ} (hd : 0 ≤ d)
    (hg : ∀ y ∈ h.feasible z q₀ (n+1) j, h.frozenMask j z y ≠ 0 →
      ∀ u, u ∉ F → Real.exp (-κ * (dist u y/(r₁))) ≤ d^2) :
    restricted (h.feasible z q₀ (n+1) j) (tilt a r x (h.fed z i j Q))/τ ≤
      C * Real.sqrt (decayVolume hk) * (scaleFraction s i j + ρ) *
        (restricted F (tilt a r x Q) + d*Spatial.Gate.energy (tilt a r x Q))/σ₀ := by
  let V := {y : UnitTorus | h.frozenMask j z y ≠ 0}
  have hv : MeasurableSet V := ((h.frozenMask j z).continuous.measurable
    (measurableSet_singleton (0:ℝ))).compl
  have he : MeasurableSet (h.feasible z q₀ (n+1) j) := feasible_meas _
  have hx : ∀ y ∉ V, tilt a r x (h.fed z i j Q) y = 0 := by
    intro y hy
    change Real.exp _ * (h.fed z i j Q) y = 0
    rw [fed,h.frozen_inactive _ _ _ _ _ (not_not.mp hy),mul_zero]
  have hp := Real.sqrt_pos.mpr (s.grid.pos (j+1))
  have hσ := s.grid.pos (i+1)
  have hn : 0 ≤ C * (scaleFraction s i j + ρ) / σ₀ := by unfold scaleFraction; positivity
  rw [restricted_active he hv _ hx]
  have hpoint : ∀ y ∈ h.feasible z q₀ (n+1) j ∩ V,
      |tilt a r x (h.fed z i j Q) y| ≤
        C * (scaleFraction s i j + ρ) / σ₀ * weightedEnergy κ (r₁) y (tilt a r x Q) := by
    intro y hy
    change |Real.exp (-a*(dist y x/r)) * (h.fed z i j Q) y| ≤ _
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (hl y hy.2) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (tilt_kernel hp hr ha x y Q) hn
  have ht := s.grid.pos (j+1)
  refine (div_le_div_of_nonneg_right (localized_energy hk hp (he.inter hv) hm
    (fun y hy => hg y hy.1 hy.2) hd hn _ _ hpoint) ht.le).trans_eq ?_
  rw [Real.sq_sqrt ht.le]
  field_simp
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
