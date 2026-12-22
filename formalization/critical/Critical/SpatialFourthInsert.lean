import Critical.SpatialFourthOccupancy
import Critical.SpatialFourthRitz
import Critical.AnnulusFrozenClipped
import Critical.AnnulusFrozenLinear

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthInsertInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "H" => UnitTorusL2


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

theorem cut_effect (hj : j < s.grid.k) (hp : RateProbes s K)
    (Q : C(UnitTorus,ℝ)) (z : ℕ → Ω) (x : UnitTorus) :
    h.frozenVectorRate j z 0 (s.update i Q) x =
      h.frozenVectorRate j z 0 (s.update i (Spatial.Gate.cut x (range₀) (r₀) Q)) x := by
  let L := h.frozenLinear hj hp z x
  let U := Spatial.Gate.cut x (range₀) (r₀) Q
  have hm : Muted (s.update i Q - s.update i U) x (range₀) := by
    intro f hf
    have he := update_agrees s i Q U hf
      (fun _ hy => (cut_near Q (Real.sqrt_pos.mpr (s.grid.pos (i+1))) hy).symm)
    rw [ContinuousLinearMap.sub_apply,he,sub_self,inner_zero_left]
  change L (s.update i Q) = L (s.update i U)
  rw [← sub_eq_zero,← map_sub]
  exact h.muted_vector hj z hm

theorem cut_inner (Q : C(UnitTorus,ℝ)) (x : UnitTorus)
    (R : ℝ)
    (hu : ∀ᵐ y ∂μ, ‖Sync.heat (s.grid.pos (i+1)) s.rolling_good.2.1.1 u y‖ ≤ C) :
    ‖⟪s.update i (Spatial.Gate.cut x R (r₀) Q) u,u⟫_ℂ‖ ≤
      priceAt s i * ((C^2 * Real.sqrt ((μ).real (Spatial.Gate.occupied x R (r₀) Q)))*Spatial.Gate.mass x R (r₀) Q) := by
  let B := Spatial.Gate.cut x R (r₀) Q
  let Φ := Sync.heat (s.grid.pos (i+1)) s.rolling_good.2.1.1
  let G := Screen.correction q.setup.M (σ₀) Φ (Screen.multiplication B)
  have he : ‖⟪G u,u⟫_ℂ‖ = ‖⟪u,G u⟫_ℂ‖ := by rw [← inner_conj_symm,Complex.norm_conj]
  have hp := div_nonneg q.setup.nonneg (s.grid.pos (i+1)).le
  change ‖⟪G u,u⟫_ℂ‖ ≤ _
  rw [he]
  unfold G
  rw [Screen.correction_inner,Screen.multiplication_inner,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg hp,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (occupied_energy x R (Real.sqrt_pos.mpr (s.grid.pos _)) Q hu) hp

end Room
end Gauge
end Critical.Shield.Method.Vary
