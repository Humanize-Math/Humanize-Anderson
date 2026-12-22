import Critical.AnnulusFreeGradientEntranceDirect

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annFreeGradEntranceBeamFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {Z b H₀ G : ℝ} {n : ℕ} [NeZero n] {hj : j < s.grid.k} {h}

theorem Panel.entrance_beam (p : h.Panel hj z M H₀ F) (hp : RateProbes s K)
    (hk : 0 < κ) (hz : 0 ≤ Z) (ha : 0 ≤ a)
    (hr : 0 < r) (ha' : |4*a| * (r₁) ≤ κ*r)
    (hε : h.data.i.ε * φ.radius ≤ r) (hu : r₁ ≤ 2*r) (hn : j+1 < n)
    (hc : h.Resolved n k z)
    (ht : earlyError s κ F * ‖(h.channels 0 0).lift‖ ≤ τ)
    (hv : ∀ x l, ScaledEighth (h.selected hj z ((m.probes (r₁)).p l x)) x
      (2*κ) (r₁) (Z*(r₁)^4))
    (d : Directions n) (hd : ‖d‖ ≤ 1) (c : UnitTorus) (L : ℝ) :
    weightedEnergy (-(4*a)) r c (h.incoming (coord n) z (beams n c (L/2) d) j) ≤
      (entrancePrice m hk Z A w.2.1.2.1 * aperture m a) * τ * Real.exp (2*a*(L/r)) := by
  let v := beams n c (L/2) d
  let G := aperture m a * Real.exp (2*a*(L/r))
  have hg : 0 ≤ G := mul_nonneg (aperture_pos _ _).le (Real.exp_pos _).le
  have he (l : ℕ) : ‖coord n l v‖ ≤ 1 := by
    refine ((coord n l).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (coord_le _ _)).trans ?_)
    exact ((beams n c (L/2)).le_opNorm _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (beam_norm _ _ _)).trans hd)
  have he' : Real.exp (4*a*((h.data.i.ε * φ.radius+L/2)/r)) ≤ G :=
    aperture_radius m ha hr (hε.trans (le_mul_of_one_le_left hr.le
      (le_add_of_nonneg_right (by positivity)))) L
  have hx : Real.exp (4*a*(((r₁)*m.d.φ.radius+L/2)/r)) ≤ G := by
    apply aperture_radius m ha hr _ L
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) (Real.sqrt_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans ?_)
    linarith only [hr]
  have hs : ∀ y, h.seedSheet (coord n) v y ≠ 0 → dist y c ≤ h.data.i.ε * φ.radius+L/2 :=
    fun y hy => h.centre_support c y d (L/2) hy
  have hu' : |-(4*a)| * (r₁) ≤ κ*r := by rwa [abs_neg]
  refine (p.entrance hp hk hz hr hu' hc ht hv v c hg ?_ ?_ ?_).trans_eq ?_
  · refine (bill_supported (by positivity : 0 ≤ 4*a) hr c _ hs).trans ?_
    rw [mul_comm |w.2.1.2.1|]
    exact mul_le_mul he' ((h.seedSheet_energy (coord n) v).trans
      (mul_le_of_le_one_right (abs_nonneg _) (he 0))) (Spatial.Gate.energy_nn _) hg
  · refine (tilt_support (by positivity : 0 ≤ 4*a) hr c _ hs).trans ?_
    rw [mul_comm |w.2.1.2.1|,mul_assoc G]
    exact mul_le_mul he' ((h.seedSheet_norm (coord n) v).trans
      (mul_le_of_le_one_right (by positivity) (he 0))) (norm_nonneg _) hg
  · have hh := jitter_nonneg
    have hu := (div_le_iff₀ (s.grid.pos (j+1))).mp (h.jitter_energy (j:=j) (coord n) z v)
    refine (bill_supported (by positivity : 0 ≤ 4*a) hr c _
      (fun y hy => h.jitter_support hn c y d (L/2) hy)).trans ?_
    rw [mul_comm _ G]
    exact mul_le_mul hx (hu.trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (he (j+1))) (s.grid.pos _).le))
      (Spatial.Gate.energy_nn _) hg
  unfold G
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
