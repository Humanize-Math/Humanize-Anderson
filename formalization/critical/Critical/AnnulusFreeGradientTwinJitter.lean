import Critical.AnnulusFreeGradientTwinDomain
import Critical.SpatialFourthNoisePath
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusTwinJitterInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator



open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
variable {hj : j < s.grid.k} {F ρ : ℝ}


variable {h} {z' : ℕ → Ω} {U E : ℝ}


variable {L Y : ℝ}


variable {G : ℝ}


open Spatial.Fourth Tangent.FreeSum
variable {κ Z c H b D₁ : ℝ} {S : Set UnitTorus}


private theorem restricted_pair (hS : MeasurableSet S) (hc : 0 ≤ c) (hD : 0 ≤ D₁)
    (Q U : C(UnitTorus,ℝ)) (hu : ∀ x ∈ S, c*‖U x‖ ≤ D₁*‖Q x‖) :
    c*restricted S U ≤ D₁*Spatial.Gate.energy Q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (restricted_le S Q) hD)
  apply le_of_sq_le_sq _ (mul_nonneg hD (restricted_nn _ _))
  rw [mul_pow,mul_pow,restricted_sq,restricted_sq,← integral_const_mul,← integral_const_mul]
  have hi (V : C(UnitTorus,ℝ)) : Integrable (fun x => (V x)^2) ((μ).restrict S) :=
    (V.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine integral_mono_ae ((hi U).const_mul _) ((hi Q).const_mul _) ?_
  filter_upwards [ae_restrict_mem hS] with x hx
  simpa only [Real.norm_eq_abs,mul_pow,sq_abs] using
    pow_le_pow_left₀ (mul_nonneg hc (norm_nonneg _)) (hu x hx) 2

variable {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]

theorem fresh_price (h : s.Room w) (π : ℕ → E₀ →L[ℝ] RealTorusL2) (j : ℕ) (d : E₀) :
    Spatial.Gate.energy (FrozenLeg.fresh h π j d) ≤ (⌊A⌋₊:ℝ)⁻¹ * (s.grid.t (j+1)) * ‖π (j+1) d‖ := by
  let V := (h.channels (j+1) (Fin.last (j+1))).lift (π (j+1) d)
  let a := (⌊A⌋₊:ℝ)⁻¹ * (s.grid.t (j+1))
  have ht := s.grid.pos (j+1)
  have he (x : UnitTorus) : FrozenLeg.fresh h π j d x = a*V.val x := by
    change (⌊A⌋₊:ℝ)⁻¹ * (Real.sqrt (s.grid.t (j+1)))^2 * V.val x = _
    rw [Real.sq_sqrt ht.le]
  apply le_of_sq_le_sq _ (by positivity)
  rw [energy_sq,mul_pow _ ‖π (j+1) d‖]
  simp_rw [he,mul_pow a,integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((h.channels (j+1) (Fin.last (j+1))).lift_square
    (π (j+1) d)) (sq_nonneg _)

theorem PairedOn.jitter (p : h.PairedOn hj z z' S K M C F G L c κ Z H)
    (hG : 0 ≤ G) (hL : 0 ≤ L) (hS : MeasurableSet S) (π : ℕ → E₀ →L[ℝ] RealTorusL2)
    (d : E₀) :
    c*restricted S (h.jitterSheet π j z d-h.jitterSheet π j z' d) ≤
      G*L*jitter_control.choose*((⌊A⌋₊:ℝ)⁻¹ * τ * ‖π (j+1) d‖) := by
  have hd : 0 ≤ G*L*jitter_control.choose :=
    mul_nonneg (mul_nonneg hG hL) jitter_control.choose_spec.1
  refine (restricted_pair hS (zero_le_one.trans p.base) hd (FrozenLeg.fresh h π j d)
    _ (fun x hx => (p.sensor x hx).jitter _)).trans ?_
  exact mul_le_mul_of_nonneg_left (h.fresh_price π j d) hd

end Room
end Gauge
end Critical.Shield.Method.Vary
