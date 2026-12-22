import Critical.SpatialFourthColumn
import Critical.SpatialFourthNorm

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthPanelInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {hj : j < s.grid.k} {F ρ : ℝ}

/-- The entire probe family is controlled on the same realization. -/
structure Panel (h : s.Room w) (hj : j < s.grid.k) (z : ℕ → Ω) (M C F : ℝ) : Prop where
  ticks : (⌊A⌋₊:ℝ) ≤ M
  one : 1 ≤ (⌊A⌋₊:ℝ)
  nonneg : 0 ≤ F
  test : ∀ x l, ∃ ε r, h.ColumnCharge hj z x l M C ε r ∧
    entryBound s j ((m.probes (r₁)).p l x) r ≤ F

def Crowded (s : Gauge W φ m B A) (j i : ℕ) (Q : C(UnitTorus,ℝ)) (ρ : ℝ) : Prop :=
  ∀ x, Real.sqrt ((μ).real (Spatial.Gate.occupied x
    (m.C*(⌊A⌋₊:ℝ)*Real.sqrt (s.grid.t (j+1))) (Real.sqrt (s.grid.t (i+1))) Q)) ≤
      s.grid.t (j+1)*ρ

variable {h}
theorem Panel.gate (p : h.Panel hj z M C F) (hp : RateProbes s K)
    (hi : i < j) (Q : C(UnitTorus,ℝ)) (hρ : 0 ≤ ρ) (hQ : Crowded s j i Q ρ) (x : UnitTorus) :
    ‖h.frozenVectorRate j z 0 (s.update i Q) x‖ ≤
      (priceAt s i*C^2*ρ)*Spatial.Gate.mass x (range₀) (r₀) Q + priceAt s i * ‖Q‖ * F := by
  have ht := s.grid.pos (j+1)
  have he : 0 ≤ priceAt s i := div_nonneg q.setup.nonneg (s.grid.pos _).le
  have hm := mass_nn x (range₀) (r₀) Q
  have hf := p.nonneg
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro l
  obtain ⟨ε,r,c,hf'⟩ := p.test x l
  rw [Real.norm_eq_abs]
  refine (c.insert hp p.ticks p.one hi Q).trans
    (add_le_add ?_ (mul_le_mul_of_nonneg_left hf' (by positivity)))
  have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hQ x) (sq_nonneg C)) hm) he
  exact (div_le_div_of_nonneg_right hb ht.le).trans_eq (by rw [div_eq_iff ht.ne']; ring)

theorem Panel.feedback (p : h.Panel hj z M C F) (hp : RateProbes s K)
    (hi : i < j) (Q : C(UnitTorus,ℝ)) (hρ : 0 ≤ ρ) (hQ : Crowded s j i Q ρ) (x : UnitTorus) :
    |h.frozenRate j z 0 (s.update i Q) x| ≤
      responseGain m*(priceAt s i*C^2*ρ)*Spatial.Gate.mass x ((range₀)+(r₁)) (r₀) Q +
        responseGain m*(priceAt s i * ‖Q‖ * F) := by
  have he : 0 ≤ priceAt s i := div_nonneg q.setup.nonneg (s.grid.pos _).le
  have hm := mass_nn x ((range₀)+(r₁)) (r₀) Q
  have hf := p.nonneg
  rw [mul_assoc (responseGain m),← mul_add]
  refine h.frozen_local_sensor _ _ _ (by positivity) x ?_
  intro y hy
  exact (p.gate hp hi Q hρ hQ y).trans
    (add_le_add (mul_le_mul_of_nonneg_left (mass_close x y Q hy) (by positivity)) le_rfl)

end Room
end Gauge
end Critical.Shield.Method.Vary
