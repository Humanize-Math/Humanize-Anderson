import PaperAlignment.PowerObserved
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! Full Cameron–Martin space for the bare and independent auxiliary fields.
The actual rate factors through the first k+1 slots exactly, even on exceptional samples. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance hilbertGradientFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000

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
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}




open Spatial.Quartic

open Board Channel

open Local FreeSum Even Metric
local notation "Atom" => UnitTorus × UnitTorus


local instance : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped ScoreNoise
abbrev FullNoise := lp (fun _ : ℕ => RealTorusL2) 2

def noiseSlot (i : ℕ) : FullNoise →L[ℝ] RealTorusL2 :=
  LinearMap.mkContinuous
    ({toFun := fun u => u i, map_add' := by intros; rfl, map_smul' := by intros; rfl} :
      FullNoise →ₗ[ℝ] RealTorusL2)
    1 (fun u => by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) u i)

def firstSlots (n : ℕ) (u : FullNoise) : Directions n := (WithLp.equiv 2 (Fin n → RealTorusL2)).symm (fun i => u i.val)

theorem firstSlots_norm (n : ℕ) (u : FullNoise) : ‖firstSlots n u‖ ≤ ‖u‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2]
  change ∑ i : Fin n, ‖u i.val‖^2 ≤ ‖u‖^2
  rw [Fin.sum_univ_eq_sum_range (fun i => ‖u i‖^2)]
  have he := lp.sum_rpow_le_norm_rpow (p:=2) (by norm_num) u (Finset.range n)
  norm_num at he
  exact he

theorem noise_rate {n : ℕ} (hj : j ≤ s.grid.k) (hn : j < n) (z : ℕ → Ω) (u : FullNoise) :
    h.jointRate noiseSlot j z u = h.jointRate (coord n) j z (firstSlots n u) := by
  have he : h.combined noiseSlot j u = h.combined (coord n) j (firstSlots n u) := by
    funext i
    have hi : i.val < n := i.isLt.trans_le hn
    simp only [combined,ContinuousLinearMap.pi_apply,ContinuousLinearMap.comp_apply,coord,dif_pos hi]
    rfl
  rw [jointRate,jointRate,dif_pos hj,dif_pos hj,Inputs.rate,Inputs.rate,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,he]
  rfl

theorem noise_rate_congr (hj : j ≤ s.grid.k) (z : ℕ → Ω) {u v : FullNoise}
    (hu : ∀ i ≤ j, u i = v i) : h.jointRate noiseSlot j z u = h.jointRate noiseSlot j z v := by
  rw [h.noise_rate hj (Nat.lt_succ_self j), h.noise_rate hj (Nat.lt_succ_self j) z v]
  have he : firstSlots (j+1) u = firstSlots (j+1) v := by
    ext i : 1
    exact hu i.val (Nat.le_of_lt_succ i.isLt)
  rw [he]

def HilbertJump (h : s.Room w) (k : ℕ) (z : ℕ → Ω) (a : Contact (ℕ → Ω) β)
    (κ r G : ℝ) : Prop :=
  ∀ (p : Atom) (u : FullNoise),
    ‖Reading.jump a z (h.jointRate noiseSlot k z u) p‖ ≤
      G * ‖u‖ * Real.exp (-(2*κ)*(dist p.1 p.2/r)) ∧
    ∀ M : ℝ, (∀ i, Supported (u i) (ball p.1 (M*r))ᶜ) →
      ‖Reading.jump a z (h.jointRate noiseSlot k z u) p‖ ≤
        G * (packing (κ/2) * (Real.exp (κ/2) * Real.exp (-(κ/2)*M) * ‖u‖))

theorem hilbert_jump {n : ℕ} (hj : j ≤ s.grid.k) (hn : j < n) {z : ℕ → Ω}
    {a : Contact (ℕ → Ω) β} {κ r G : ℝ} (hG : 0 ≤ G)
    (hg : h.GlobalJump n j z a κ r G) (he : h.ExteriorJump n j z a κ r G) :
    h.HilbertJump j z a κ r G := by
  intro p u
  rw [h.noise_rate hj hn]
  constructor
  · exact (hg p _).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (firstSlots_norm n u) hG) (Real.exp_pos _).le)
  intro M hM
  exact (he p M (firstSlots n u) (fun i => hM i.val)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (firstSlots_norm n u) (by positivity)) (packing_nonneg _)) hG)

end Room
end Gauge
end Critical.Shield.Method.Vary
