import Critical.TransitFlatSurvey

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatCoverageInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 390000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent Tangent.Match
open Lifts (MatrixData)
variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {Γ I : Type} [MeasurableSpace Γ] {h : s.Room w} {U Y : ℝ} {e : State}
local notation "Column" => Tangent.Match.Velocity MatrixData
variable {H T : ℝ}

theorem scale_flat_budget {a D v : ℝ} (h : NaturalBudget A C (L*U) v a D)
    (hu : 0 ≤ U) (hc : 1 ≤ C) (hl : 1 ≤ L) (ha : L ≤ A) :
    NaturalBudget A (3*C) U v a D := by
  have hn := hl.trans ha
  have hL := zero_le_one.trans hl
  have hC := zero_le_one.trans hc
  have hA := zero_lt_one.trans_le hn
  have ht := h.absorb (mul_nonneg hL hu) hn hc
  have he : A^C*L ≤ A^(3*C) := by
    refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ A^C)).trans ?_
    rw [← Real.rpow_add_one hA.ne']
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hc])
  have hd := h.2.1
  refine ⟨h.1,hd,ht.trans ?_⟩
  rw [← mul_assoc (3*C*A^C) L U,mul_assoc (3*C) (A^C) L]
  exact le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity)) hu) (le_add_of_nonneg_right (by positivity))

theorem FlatSurvey.scaled (r : FlatSurvey h C (L*U) e)
    (hu : 0 ≤ U) (hc : 1 ≤ C) (hl : 1 ≤ L) (ha : L ≤ A)
    (hv : |2*e.2.1|+‖e.2.2‖ ≤ 1601*U)
    (hy : Y = -Critical.Budget.a * Seed.View.midway β A ∨ Y = -β*(2*A) ∨ Y = -β*A)
    (p : s.Shot Y) :
    p.NaturalBlock h (3*C) U e := by
  have he := le_mul_of_one_le_left hu hl
  obtain ⟨a,D,Γ',I',mi,d,hn,hs⟩ := r.natural (hu.trans he)
    (hv.trans (mul_le_mul_of_nonneg_left he (by norm_num))) hy p
  exact ⟨a,D,Γ',I',mi,d,scale_flat_budget hn hu hc hl ha,hs⟩

end Gauge
end Critical.Shield.Method.Vary
