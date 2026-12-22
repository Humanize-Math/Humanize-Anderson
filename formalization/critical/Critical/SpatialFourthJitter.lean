import Critical.SpatialFourthFresh

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthJitterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance spatialFourthJitterSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialFourthJitterBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}


variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small


private theorem auxiliary_price {L : ℝ} (hL : 0 ≤ L) (hs : Switch L)
    (η f g : C(UnitTorus,ℝ))
    (x : UnitTorus) : ‖activateRate η f g x‖ ≤ 2*L*‖g x‖ := by
  have hl : LipschitzWith ⟨2*L,by positivity⟩ ψ :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq,Real.dist_eq]
      refine (hs _ _).trans ?_
      rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      change L*(2*|a-b|) ≤ 2*L*|a-b|
      exact le_of_eq (by ring)
  let y := f x + Shield.j₀ (η x)
  have he : ‖fderiv ℝ ψ y‖ ≤ 2*L := norm_fderiv_le_of_lipschitz ℝ hl
  exact ((fderiv ℝ ψ y).le_opNorm (g x)).trans
    (mul_le_mul_of_nonneg_right he (norm_nonneg _))





theorem jitter_price (η f g : C(UnitTorus,ℝ)) (x : UnitTorus) :
    ‖Chord.jitterSlope η f g x‖ ≤ jitterRate * ‖g x‖ := by
  let L := switch_exists.choose
  have hL : 0 ≤ L := switch_exists.choose_spec.1.le
  let C := jitter_control.choose
  have hc : 0 ≤ C := jitter_control.choose_spec.1
  have he : LipschitzWith ⟨C,hc⟩ Shield.j₀ :=
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq,Real.dist_eq]
      exact jitter_control.choose_spec.2 _ _
  have hx : ‖fderiv ℝ Shield.j₀ (η x)‖ ≤ C := norm_fderiv_le_of_lipschitz ℝ he
  let X := Chord.vary Shield.j₀ (j₀_smooth.of_le (by simp)) η g
  have h₁ : ‖X x‖ ≤ C * ‖g x‖ :=
    ((fderiv ℝ Shield.j₀ (η x)).le_opNorm _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  refine (auxiliary_price hL switch_exists.choose_spec.2 η f X x).trans ?_
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2*L)).trans_eq (mul_assoc _ _ _).symm

def jitterImpulse (h : s.Room w) (j : ℕ) (z : ℕ → Ω) (J : C(UnitTorus, ℝ)) :=
  Chord.jitterSlope (auxiliary s j z)
    (m.d.spread (Real.sqrt_pos.mpr (s.grid.pos (j+1))) (h.frozenOutput j z)) J

def jitterSheet (h : s.Room w) (π : ℕ → H →L[ℝ] RealTorusL2) (j : ℕ) (z : ℕ → Ω) (d : H) :=
  h.jitterImpulse j z (FrozenLeg.fresh h π j d)

variable (h) (π : ℕ → H →L[ℝ] RealTorusL2) (j z) (d : H)
theorem jitter_inactive (x : UnitTorus) (hx : h.frozenMask j z x = 0) :
    h.jitterSheet π j z d x = 0 := by
  rw [h.frozenMask_eq] at hx
  exact Chord.inactive_slope _ _ _ _ hx

theorem jitter_direction (x : UnitTorus) :
    |h.jitterSheet π j z d x| ≤
      jitterRate * ((⌊A⌋₊:ℝ)⁻¹ * τ) * |h.bareSpot π (j+1) d x| := by
  rw [← Real.norm_eq_abs]
  refine (jitter_price _ _ _ x).trans_eq ?_
  change jitterRate * ‖((⌊A⌋₊:ℝ)⁻¹ * (Real.sqrt τ)^2) • h.bareSpot π (j+1) d x‖ = _
  have ht := s.grid.pos (j+1)
  rw [norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,Real.sq_sqrt ht.le,abs_of_nonneg
    (by positivity : 0 ≤ (⌊A⌋₊:ℝ)⁻¹ * τ),mul_assoc jitterRate]

end Room
end Gauge
end Critical.Shield.Method.Vary
