import Critical.SpatialFourthMeasured
import Critical.SpatialFourthRows

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthOccupationInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

set_option Elab.async false
variable {k : ℕ} {D₁ ρ : ℝ} {F : ℕ → C(UnitTorus,ℝ)}

theorem occupied_prefix (hk : k ≤ s.grid.k) (hz : ThinPrefix s.grid F k (D₁+2) C)
    (hD : 0 < D₁) (hc : 0 ≤ C) (hρ : 0 ≤ ρ)
    (hp : 16*Real.sqrt C*(m.C*(⌊A⌋₊:ℝ)+5)^2 ≤ D₁^2*ρ)
    (hu : D₁*(r₀) ≤ 1/2) (hj : j < k) (hi : i < j)
    (hr : D₁^2*(σ₀) < τ) : Crowded s j i (F i) ρ := by
  intro x
  have hh := hz.local s.grid F hk (le_refl _) (show i+1 < k from Nat.lt_of_le_of_lt hi hj)
  have he := s.grid.pos (i+1)
  have ht := s.grid.pos (j+1)
  have hw := Real.sqrt_pos.mpr he
  have hv := Real.sqrt_pos.mpr ht
  have hm := m.size
  have hsub : Spatial.Gate.occupied x (range₀) (r₀) (F i) ⊆
      {y | dist y x ≤ (range₀)+2*(r₀) ∧ markedCell s.grid F i ((s.grid.tiles i).label y)} :=
    fun y hy => ⟨hy.1,y,rfl,hy.2⟩
  have h₁ := (s.grid.tiles i).occupied _ hw hD hu hc (by positivity) x hh
    (R:=(range₀)+2*(r₀))
  have h₂ : (r₀) ≤ (r₁) :=
    Real.sqrt_le_sqrt (s.grid.increasing (Nat.succ_le_succ hi.le) (hj.trans_le hk))
  have h₃ : D₁*(r₀) ≤ (r₁) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow,Real.sq_sqrt he.le]
    exact hr.le
  have h₄ : D₁*(r₀)+((range₀)+2*(r₀)+2*(r₀)) ≤ (m.C*(⌊A⌋₊:ℝ)+5)*(r₁) := by
    linarith only [h₂,h₃]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,((measureReal_mono hsub).trans h₁).trans ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < D₁^4)]
  have heq : 256*C*((m.C*(⌊A⌋₊:ℝ)+5)*(r₁))^4 =
      (16*Real.sqrt C*(m.C*(⌊A⌋₊:ℝ)+5)^2)^2*τ^2 := by
    rw [mul_pow _ _ 4, show (r₁)^4 = τ^2 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,
      Real.sq_sqrt ht.le],mul_pow _ _ 2,mul_pow (16:ℝ),Real.sq_sqrt hc]
    ring
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₄ 4)
    (by positivity)).trans (heq.trans_le ?_)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hp 2)
    (sq_nonneg _)).trans_eq ?_
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
