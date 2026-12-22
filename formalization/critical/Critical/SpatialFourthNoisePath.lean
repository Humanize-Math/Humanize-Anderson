import Critical.SpatialFourthNoiseStep

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthNoisePathFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 130000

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
local instance spatialFourthNoisePathSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialFourthNoisePathBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small


variable (h) (π : ℕ → H →L[ℝ] RealTorusL2)

def incidence (h : s.Room w) (π : ℕ → H →L[ℝ] RealTorusL2) (j : ℕ) (z : ℕ → Ω) (d : H) :=
  h.frozenRate j z 0 (h.frozenNoise π j z d) + h.jitterSheet π j z d

theorem incidence_silent (j : ℕ) (z : ℕ → Ω) (d : H) (x : UnitTorus)
    (hx : h.frozenMask j z x = 0) : h.incidence π j z d x = 0 := by
  rw [incidence,ContinuousMap.add_apply,h.frozen_inactive _ _ _ _ _ hx,
    h.jitter_inactive (j:=j) (π:=π) (z:=z) (d:=d) x hx,zero_add]

theorem incidence_step (hj : j < s.grid.k) :
    ∀ᵐ z ∂ν₀, h.FrozenClean j z → ∀ d : H,
      h.frozenNoise π (j+1) z d = h.frozenNoise π j z d + s.update j (h.incidence π j z d) := by
  have hp : ∀ᵐ z ∂ν₀, h.FrozenObserved π hj.le z ∧
      h.FrozenObserved π (show j+1 ≤ s.grid.k from hj) z ∧ h.Accurate (j+1) z :=
    (h.frozen_observed π hj.le).and ((h.frozen_observed π (show j+1 ≤ s.grid.k from hj)).and (h.accurate (j+1)))
  filter_upwards [hp] with z hz
  intro hs d
  obtain ⟨θ,a,ht,ha,ch⟩ := restricted_path (h.shifts_tape (j+1)) (h.measured_tape (j+1)) hp
    (h.tape (j+1) z) (h.combined π (j+1) d)
  have h₁ := h.frozen_leg hj.le hz.1 (fun n => (ha n).1) ht (h.previous ch)
  have h₂ := h.frozen_leg (show j+1 ≤ s.grid.k from hj) hz.2.1 (fun n => (ha n).2.1) ht ch
  have ht := FrozenLeg.auxiliary_shift hz.2.2 (fun n => (ha n).2.2) ch

  exact h₁.evolving hj h₂ hs ht

theorem jitter_energy (z : ℕ → Ω) (d : H) :
    Spatial.Gate.energy (h.jitterSheet π j z d) / τ ≤
      jitterRate * (⌊A⌋₊:ℝ)⁻¹ * ‖π (j+1) d‖ := by
  let Q := h.jitterSheet π j z d
  let b := ((h.channels (j+1) (Fin.last (j+1))).lift (π (j+1) d)).val
  let C := jitterRate * ((⌊A⌋₊:ℝ)⁻¹ * τ)
  have ht := s.grid.pos (j+1)
  have hh := jitter_nonneg
  have he : 0 ≤ C := by unfold C; positivity
  have hi : Integrable (fun x => (Q x)^2) (volume : Measure UnitTorus) :=
    (Q.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hb : Integrable (fun x => (b x)^2) (volume : Measure UnitTorus) :=
    (b.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [div_le_iff₀ ht,show jitterRate * (⌊A⌋₊:ℝ)⁻¹ * ‖π (j+1) d‖ * τ =
    C * ‖π (j+1) d‖ by unfold C; ring]
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  refine (integral_mono hi (hb.const_mul (C^2)) ?_).trans ?_
  · intro x
    change (Q x)^2 ≤ C^2 * (b x)^2
    rw [← sq_abs,← sq_abs (b x),← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.jitter_direction (j:=j) (π:=π) (z:=z) (d:=d) x) 2
  rw [integral_const_mul,mul_pow C ‖π (j+1) d‖]
  exact mul_le_mul_of_nonneg_left ((h.channels (j+1) (Fin.last (j+1))).lift_square (π (j+1) d)) (sq_nonneg C)

end Room
end Gauge
end Critical.Shield.Method.Vary
