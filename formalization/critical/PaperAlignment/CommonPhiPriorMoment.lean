import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov
import PaperAlignment.CommonPhiPriorStopped

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPriorMomentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000
local notation "State" => Trajectory.Body
open Trajectory.Body

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {B n L s σ : ℝ} {Gₐ : KineticMatrix}
  {a : Gauge W φ m B n} {x v : State}

local notation "Input" => ℝ × State × State
open Method
local notation "P₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Q₀" => (Method.supply P)

open Tangent VaryMatrix
open scoped ContinuousMap
open Alarm Selection
open scoped ComplexConjugate
namespace PhiPlane
variable {hₐ : matrixCube Gₐ (1/8)} {w : Input} {j : ℕ} (h : PhiPlane a hₐ w)
  (hj : j < a.grid.k) (z : Space Ω)
local notation "τ" => a.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "α₀" => matrixHeat Gₐ hₐ

variable {α J D : ℝ} {M k : ℕ} {ha : 0 < α} {l : Direct.List} {E : ℕ → ℕ → ℝ}



open scoped ENNReal

/-- A positive-part moment under the restricted measure. The order can
be chosen after the strip, probe, center and earlier index are fixed. -/
def RestrictedMoment {Z : Type} [MeasurableSpace Z] (μ : Measure Z)
    (S : Set Z) (X : Z → ℝ) (M : ℕ) (b d : ℝ) : Prop :=
  ∃ p : ℕ, 0 < p ∧
    eLpNorm (fun z => max (X z - b) 0 * (M+1:ℝ)) p (μ.restrict S) ≤
      ENNReal.ofReal (Real.exp (d/(p:ℝ)))

theorem moment_tail {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {S : Set Z} {X : Z → ℝ} {M : ℕ} {b d : ℝ}
    (hX : Measurable X) (hm : RestrictedMoment μ S X M b d) :
    μ.real (S ∩ {z | b+1/((M:ℝ)+1) < X z}) ≤ Real.exp d := by
  obtain ⟨p,hp,hn⟩ := hm
  let Y := fun z => max (X z - b) 0 * (M+1:ℝ)
  have hy : Measurable Y := ((hX.sub measurable_const).max measurable_const).mul measurable_const
  have hh := mul_meas_ge_le_pow_eLpNorm' (μ.restrict S)
    (p:=(p:ℝ≥0∞)) (by exact_mod_cast hp.ne') (by simp) hy.aestronglyMeasurable 1
  rw [ENNReal.one_rpow,one_mul] at hh
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hu := hh.trans (ENNReal.rpow_le_rpow hn ENNReal.toReal_nonneg)
  rw [ENNReal.toReal_natCast,ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp'.le,
    ← Real.exp_mul,div_mul_cancel₀ _ hp'.ne'] at hu
  have hs : MeasurableSet {z | b+1/((M:ℝ)+1) < X z} := measurableSet_lt measurable_const hX
  have h₁ : μ (S ∩ {z | b+1/((M:ℝ)+1) < X z}) ≤ ENNReal.ofReal (Real.exp d) := by
    rw [Set.inter_comm,← Measure.restrict_apply hs]
    refine le_trans (measure_mono ?_) hu
    intro z hz
    change b+1/((M:ℝ)+1) < X z at hz
    have hl : 1 ≤ Y z := by
      unfold Y
      rw [← div_le_iff₀ (by positivity : 0 < (M:ℝ)+1)]
      exact le_max_of_le_left (by linarith only [hz])
    change (1:ℝ≥0∞) ≤ ‖Y z‖ₑ
    rw [← ofReal_norm_eq_enorm,Real.norm_of_nonneg (zero_le_one.trans hl)]
    simpa using ENNReal.ofReal_le_ofReal hl
  unfold Measure.real
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h₁

end PhiPlane
end Critical.Shield.Prescribed
