import PaperAlignment.PowerMarkedPair
import PaperAlignment.PowerMarkedTape
import PaperAlignment.PowerMarkedPhysical

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedSeedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Spatial.Fourth RealAxis.HeatSymbol

open scoped ScoreNoise
local instance markedSeedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance markedSeedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
variable {k : ℕ} {a : Contact (ℕ → Ω) β} {z z' : ℕ → Ω} {κ r Z c : ℝ}

/-- The contribution of the physical white noise to the direction, before
the feedback through the previous amplitudes. -/
def seedJump (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (u : FullNoise) (p : Atom) :=
  markedJump a z (perturbing (h.seedSheet noiseSlot u)) p

theorem seed_twin (hk : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (ha : a.S = r^2) (hc : 1 ≤ c)
    (hz : ∀ x, ScaledEighth (markedColumn a z x) x κ r Z)
    (hz' : ∀ x, ScaledEighth (markedColumn a z' x) x κ r Z)
    (p : Atom) (hd : c^4*‖markedColumn a z p.1-markedColumn a z' p.1‖ ≤ C)
    (hd' : c^4*‖markedColumn a z p.2-markedColumn a z' p.2‖ ≤ C) (u : FullNoise) :
    c*‖h.seedJump a z u p - h.seedJump a z' u p‖ ≤
      |w.2.1.2.1| * ‖u‖ * (8*twinUnit hk C (Z^4)) := by
  let Q := h.seedSheet noiseSlot u
  have he := pair_insertion hk hr hc (hz p.2) (hz' p.2) (hz p.1) (hz' p.1) hd' hd Q
  have hQ : Spatial.Gate.energy Q ≤ |w.2.1.2.1| * ‖u‖ := (h.seedSheet_energy noiseSlot u).trans
    (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) u 0) (abs_nonneg _))
  have hs : a.S ≤ 1 := ha.le.trans (pow_le_one₀ hr.le hu)
  have hb : a.S ≤ 2*a.base := Tangent.Reading.base_lower a hs
  have hα := a.positive
  have hβ := a.base_pos
  have hh : a.S^3*(a.base^2)⁻¹ ≤ 4*r^2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (sq_pos_of_pos hβ),← ha]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hα.le hb 2) hα.le]
  have ht : 0 ≤ twinUnit hk C (Z^4) := Real.sqrt_nonneg _
  rw [seedJump,seedJump,markedJump,markedJump,← mul_sub,markedDensity,markedDensity,
    ← mul_sub,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  conv_lhs =>
    rhs
    rhs
    rhs
    rw [← Complex.norm_conj,map_sub,inner_conj_symm,inner_conj_symm]
  rw [← mul_assoc (a.S^3),mul_left_comm c]
  refine (mul_le_mul hh he (by have := zero_le_one.trans hc; positivity) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hQ (by positivity : 0 ≤ 2*twinUnit hk C (Z^4))) (sq_nonneg _))
      (show 0 ≤ 4*r^2 by positivity)).trans_eq ?_
  field_simp
  <;> ring

theorem seed_jump_zero :
    ∀ᵐ z ∂ν₀, h.Dry z → ∀ a : Contact (ℕ → Ω) β, ∀ p : Atom, ∀ u : FullNoise,
      markedJump a z (h.jointRate noiseSlot 0 z u) p = h.seedJump a z u p := by
  filter_upwards [h.seedSheet_version noiseSlot] with z hz
  intro hs a p u
  rw [← h.frozenNoise_eq noiseSlot 0 z, hz hs u,seedJump]

end Room
end Gauge
end Critical.Shield.Method.Vary

