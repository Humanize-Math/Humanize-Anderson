import Critical.AnnulusFreeGradientEntrance

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradEntranceDirectFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Shot Shot.Backheat Tangent.Cylindrical.Channel
variable {Z b H₀ G : ℝ} {n : ℕ} {hj : j < s.grid.k} {h}

theorem Panel.entrance_direct (p : h.Panel hj z M H₀ F) (hp : RateProbes s K)
    (hk : 0 < κ) (hz : 0 ≤ Z)
    (hc : h.Resolved n k z)
    (ht : earlyError s κ F * ‖(h.channels 0 0).lift‖ ≤ τ)
    (hv : ∀ x l, ScaledEighth (h.selected hj z ((m.probes (r₁)).p l x)) x
      (2*κ) (r₁) (Z*(r₁)^4))
    (d : Directions n) (hd : ‖d‖ ≤ 1) :
    Spatial.Gate.energy (h.incoming (coord n) z d j) ≤
      entrancePrice m hk Z A w.2.1.2.1 * τ := by
  have ha : |(0:ℝ)| * (r₁) ≤ κ*1 := by rw [abs_zero,zero_mul]; positivity
  have he (l : ℕ) : ‖coord n l d‖ ≤ 1 :=
    ((coord n l).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (coord_le _ _)).trans hd)
  have hp' := p.entrance hp hk hz zero_lt_one ha hc ht hv d 0 zero_le_one
  simp only [← tilt_energy,zero_tilt,mul_one] at hp'
  refine hp' ((h.seedSheet_energy (coord n) d).trans
    (mul_le_of_le_one_right (abs_nonneg _) (he 0)))
    ((h.seedSheet_norm (coord n) d).trans (mul_le_of_le_one_right (by positivity) (he 0))) ?_
  have hi := jitter_nonneg
  exact ((div_le_iff₀ (s.grid.pos (j+1))).mp (h.jitter_energy (j:=j) (coord n) z d)).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) (he (j+1)))
      (s.grid.pos _).le)

def aperture (m : Method q.setup) (a : ℝ) :=
  Real.exp (4*a*(1+2*|m.d.φ.radius|))

theorem aperture_pos (m : Method q.setup) (a : ℝ) :
    0 < aperture m a := Real.exp_pos _

theorem aperture_radius (m : Method q.setup) (ha : 0 ≤ a) (hr : 0 < r)
    {R : ℝ} (hR : R ≤ (1+2*|m.d.φ.radius|)*r) (L : ℝ) :
    Real.exp (4*a*((R+L/2)/r)) ≤ aperture m a * Real.exp (2*a*(L/r)) := by
  unfold aperture
  rw [←Real.exp_add,Real.exp_le_exp,add_div,div_right_comm L]
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hr).mpr hR) ha]

end Room
end Gauge
end Critical.Shield.Method.Vary
