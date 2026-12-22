import Critical.SpatialRestartMacroRates

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroAlarmFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}



variable {h : s.Room w} {D₀ : ℝ}

namespace Room
open Cubic.Warm Even Even.Pieces Board
open Alarm.OffBall
variable {F D₁ c t H : ℝ} {i l : ℕ} {p : Ends}

/-- Only polynomially many cells of the last portion can meet the test ball.
A simultaneous exceptional set suffices for both coordinates of the coupling. -/
theorem terminal_faults (m : Method q.setup) (d : ℕ) :
    ∀ᶠ A : ℝ in atTop, ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
    {l : ℕ} (_ : l < s.grid.k) {t : ℝ} (_ : t ∈ s.grid.arc l)
    (_ : h.Activation l (Real.exp (-β*A))) {i : ℕ} (_ : s.grid.t l ≤ A^(2*d)*s.grid.t i)
    (x : UnitTorus),
    ∃ E : Set (ℕ → Ω), MeasurableSet E ∧ 2*(ν₀).real E ≤ Real.exp (-(β*A/4)) ∧
      ∀ z ∉ E, Rest h i l x (A^3*Real.exp t) z := by
  filter_upwards [terminal_count q.beta q.setup.loss.K (d+1),
    eventually_ge_atTop (4:ℝ),eventually_ge_atTop (4/β)] with A hc ha hb s w h l hl t ht
    hp i hi x
  have hh : (Real.exp t)^2 ≤ 4*s.grid.t l := by
    have hu := (s.grid.onArc hl.le ht).after
    change RealAxis.HeatSymbol.time (-t) ≤ _ at hu
    rw [RealAxis.HeatSymbol.time,neg_neg] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (by linarith only [q.setup.small]) (s.grid.pos _).le)
  have he : Real.exp t ≤ A^(d+1)*Real.sqrt (s.grid.t i) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow,Real.sq_sqrt (s.grid.pos _).le,←pow_mul]
    refine hh.trans ((mul_le_mul_of_nonneg_left hi (by norm_num : (0:ℝ) ≤ 4)).trans ?_)
    rw [←mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (s.grid.pos _).le
    refine (mul_le_mul_of_nonneg_right ha (pow_nonneg s.pos.le _)).trans ?_
    rw [←pow_succ']
    exact pow_le_pow_right₀ (by linarith) (by omega)
  obtain ⟨E,hE,hp',he'⟩ := h.awake_ball hl.le hp (Real.exp_pos _).le (d+1) he x
  have hm := hp'.trans (hc (Nat.cast_nonneg _) ((Nat.cast_le.mpr hl.le).trans s.grid.count))
  refine ⟨E,hE,?_,he'⟩
  have hn : 2 ≤ Real.exp (β*A/4) := by
    linarith only [Real.add_one_le_exp (β*A/4),(div_le_iff₀ q.beta).mp hb]
  exact (mul_le_mul hn hm measureReal_nonneg (Real.exp_pos _).le).trans_eq (by
      rw [←Real.exp_add];congr 1;ring)
end Room
end Gauge
end Critical.Shield.Method.Vary
