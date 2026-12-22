import Critical.AnnulusFreeGradientKernel
import Critical.AnnulusFreeGradientCover

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace ContinuousMap
local instance gradientFreeScaledFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 620000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {i k : ℕ} (h : s.Room w)
  {z : ℕ → Ω} {r b C : ℝ}
local notation "ν" => (volume : Measure UnitTorus)


open Spatial.Fourth Tangent.FreeSum
local notation "V" => UnitTorusL2
variable {κ t U T : ℝ} {a : Contact (ℕ → Ω) β} {ht : 0 < t} {z' : ℕ → Ω}

variable {x : UnitTorus} {u : V} {Z : ℝ}

/-- The only spatial moment needed on the unsmoothed solution column. -/
def ScaledEighth (u : V) (x : UnitTorus) (κ r Z : ℝ) : Prop :=
  let f := fun y => ‖weightedColumn (2*κ) r x u y‖^8
  Integrable f ν ∧ (∫ y, f y ∂ν) ≤ (Z/r^3)^4

def baseVolume (hk : 0 < κ) :=
  decayVolume (mul_pos (by norm_num : (0:ℝ) < 24) hk)

def baseMoment (hk : 0 < κ) (r Z : ℝ) :=
  Real.sqrt (baseVolume hk * r^4) * Real.sqrt ((Z/r^3)^4)

def smoothingMoment (κ r Z : ℝ) :=
  Real.exp (3*(2*κ))^8 * (Z/r^3)^4

theorem ScaledEighth.heat (hj : k ≤ s.grid.k) (hr : 0 < r)
    (hs : Real.sqrt (s.grid.t k) ≤ 2*r) (hk : 0 < κ) (hu : ScaledEighth u x κ r Z) :
    HeatedColumn s k u x κ r (baseMoment hk r Z) (smoothingMoment κ r Z) := by
  obtain ⟨hi,hb⟩ := hu
  constructor
  · have hv : activeVolume Set.univ κ r x ≤ baseVolume hk * r^4 := by
      unfold activeVolume baseVolume
      rw [setIntegral_univ]
      simpa only [dist_comm x] using
        decayVolume_bound (mul_pos (by norm_num : (0:ℝ) < 24) hk) hr x
    obtain ⟨v,hv',hv''⟩ := ActiveCost.of_eighth MeasurableSet.univ hi hb hv
    have e : v = u := Lp.ext (hv'.mono fun _ hz => hz trivial)
    subst v
    exact hv''
  intro i hi'
  have he := (Real.sqrt_le_sqrt (s.grid.increasing hi' hj)).trans hs
  exact weighted_heat_eighth (s.grid.pos _) s.rolling_good.2.1.1 (by positivity)
    hr he x u hi hb

def scaledColumnPrice (s : Setup β) (hk : 0 < κ) (C D G : ℝ) :=
  D * Real.sqrt (Real.sqrt (baseVolume hk)) +
    G * (Real.sqrt (Real.sqrt (densityPrice hk C)) *
      Real.exp (3*(2*κ))^2 * radiusPrice s)

theorem scaled_column_fee (S : Setup β) (hk : 0 < κ) (hr : 0 < r) (hZ : 0 ≤ Z)
    (hC : 0 ≤ C) (D G : ℝ) :
    packageCost S hk r C (smoothingMoment κ r Z) (baseMoment hk r Z) D G =
      scaledColumnPrice S hk C D G * Z / r^2 := by
  have h₀ : 0 ≤ baseVolume hk := decayVolume_nn _
  have h₁ := densityPrice_nonneg hk hC
  have h₂ : 0 ≤ Z / r^3 := by positivity
  have hr' : Real.sqrt (baseVolume hk * r^4) = Real.sqrt (baseVolume hk) * r^2 := by
    rw [Real.sqrt_mul h₀,show r^4 = (r^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  have he : Real.sqrt (Real.exp (3*(2*κ))^8) = Real.exp (3*(2*κ))^4 := by
    rw [show Real.exp (3*(2*κ))^8 = (Real.exp (3*(2*κ))^4)^2 by ring,Real.sqrt_sq (by positivity)]
  have hz : Real.sqrt ((Z/r^3)^4) = (Z/r^3)^2 := by
    rw [show (Z/r^3)^4 = ((Z/r^3)^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  unfold packageCost widthPrice scaledColumnPrice smoothingMoment baseMoment
  rw [hr',hz,Real.sqrt_mul (show 0 ≤ Real.exp (3*(2*κ))^8 by positivity),he,hz,
    Real.sqrt_mul (by positivity),Real.sqrt_sq h₂,Real.sqrt_mul (Real.sqrt_nonneg _),
    Real.sqrt_sq hr.le,Real.sqrt_mul (Real.sqrt_nonneg _),Real.sqrt_mul (by positivity),
    Real.sqrt_sq h₂,show Real.exp (3*(2*κ))^4 = (Real.exp (3*(2*κ))^2)^2 by ring,
    Real.sqrt_sq (by positivity)]
  field_simp
  ring

end Gauge.Room
end Critical.Shield.Method.Vary
