import Critical.AnnulusReduced

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPriceInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



namespace Shot
variable (p : g.Shot y) (h : g.Room w)
  {v : Input} {U : (ℕ → Ω) → Operator} {D : ℝ}
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y
local notation "E₀" => h.safe (g.grid.firstFace y)

open Tangent


open Lens.Annular
open LinearFlow.Meter


def transportStart (β : ℝ) := max 4 (max (meanPrice β * 195^2) (16*‖Lens.image‖))

private theorem short_inverse (hy : -A ≤ y) : (radiusTime y)⁻¹ ≤ Real.exp (2*A) := by
  rw [radiusTime,← Real.exp_nat_mul,← Real.exp_neg,Real.exp_le_exp]
  push_cast
  linarith

theorem sample_price (p : g.Shot y) (hA : transportStart β ≤ A) (hy : -A ≤ y) :
    |((refValue y)^2)⁻¹| ≤ Real.exp (12*A) := by
  have ht := Mass.pos y
  have he : Real.exp (-t₀)*(t₀+1) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le).trans_eq
      (by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero])
  have hg : t₀/2 ≤ refValue y := by
    have hh : t₀/2 ≤ 1 - Real.exp (-t₀) := by
      apply le_of_mul_le_mul_right _ (by positivity : 0 < t₀+1)
      nlinarith only [he,mul_le_mul_of_nonneg_left p.shot_unit ht.le]
    change _ ≤ cutoffGreenSymbol (RealAxis.HeatSymbol.time (-y)) 1
    rw [show RealAxis.HeatSymbol.time (-y) = t₀ by
      unfold RealAxis.HeatSymbol.time;rw [neg_neg];rfl]
    simpa [cutoffGreenSymbol,freeHeatSymbol] using hh
  have hc : 4 ≤ A := le_trans (le_max_left _ _) hA
  rw [abs_of_nonneg (by positivity : 0 ≤ ((refValue y)^2)⁻¹)]
  calc
    _ ≤ ((t₀/2)^2)⁻¹ := by gcongr
    _ = 4*((t₀)⁻¹)^2 := by field_simp;ring
    _ ≤ Real.exp A * Real.exp (2*A)^2 := by
      exact mul_le_mul (by linarith [Real.add_one_le_exp A])
        (pow_le_pow_left₀ (by positivity) (short_inverse hy) 2) (sq_nonneg _) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
      push_cast
      linarith

theorem mode_price (hA : transportStart β ≤ A) (hy : -A ≤ y) :
    meanPrice β/t₀*(195/t₀)^2 ≤ Real.exp (12*A) := by
  have ht := Mass.pos y
  have hc : 4 ≤ A := le_trans (le_max_left _ _) hA
  have hd : meanPrice β * 195^2 ≤ A :=
    le_trans (le_max_left _ _) ((le_max_right _ _).trans hA)
  calc
    _ = (meanPrice β * 195^2) * ((t₀)⁻¹)^3 := by rw [div_eq_mul_inv,div_eq_mul_inv];ring
    _ ≤ Real.exp A * Real.exp (2*A)^3 :=
      mul_le_mul (by linarith [Real.add_one_le_exp A])
        (pow_le_pow_left₀ (by positivity) (short_inverse hy) 3) (by positivity) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
      push_cast
      linarith

theorem fixed_price {Z : ℝ} (hA : transportStart β ≤ A) (hy : -A ≤ y) (hZ : Z ≤ A) :
    Lens.Annular.price t₀ (Lens.dampRate Z) ≤ Real.exp (12*A) := by
  have ht := Mass.pos y
  have hc : 4 ≤ A := le_trans (le_max_left _ _) hA
  have hd : 16*‖Lens.image‖ ≤ A :=
    le_trans (le_max_right _ _) ((le_max_right _ _).trans hA)
  have he : (Lens.dampRate Z)⁻¹ ≤ Real.exp A := by
    rw [Lens.dampRate,← Real.exp_neg,Real.exp_le_exp,Critical.Budget.tau,Critical.Budget.a]
    linarith
  calc
    _ = 16*‖Lens.image‖*((Lens.dampRate Z)⁻¹)^2*((t₀)⁻¹)^2 := by
      rw [Lens.Annular.price,div_eq_mul_inv]
      ring
    _ ≤ Real.exp A * Real.exp A^2 * Real.exp (2*A)^2 := by
      have hh := short_inverse hy
      have hv : 16*‖Lens.image‖ ≤ Real.exp A := by linarith [Real.add_one_le_exp A]
      have hp : 0 < Lens.dampRate Z := Real.exp_pos _
      gcongr
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      push_cast
      linarith

end Shot
end Gauge
end Critical.Shield.Method.Vary
