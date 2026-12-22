import PaperAlignment.PowerLensGateResult

/-! The complete calibration of the two integer moment levels. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulClosedEdgeulGateIntegerulMildResultiEarlierFaceIntegerUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal
variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces
open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
open Shot
variable {σ : ℝ} (hσ : 0 < σ)
variable {x : UnitTorus} (X : TangentV)
local notation "fz" => s.grid.logPoint (j+1)
local notation "ft" => s.grid.t (j+1)
local notation "fr" => Real.sqrt (ft)


open Alarm.OffBall
open scoped ENNReal ProbabilityTheory
variable [HeatRatio]
variable {H K₀ τ : ℝ} {a v o : ℕ}

def ClosedPost (hi : i ≤ endIndex) (hj : j < s.grid.k) (k a v o : ℕ) (H K₀ τ : ℝ) (z : PT) :=
  d.MildFaceFinePost hσ hi X hj k a H K₀ τ z ∧
    d.GateSuppression (fz) (d.shortRowEntry hσ hi X hj (s.grid.arc_left (j+1)) z)
      (d.mildFullMajor hσ X H k) v o ∧
    Bound ν₀ 127 (d.briefFaceEntry hσ hi X hj z) ((A^v)⁻¹*d.mildFullMajor hσ X H k)

theorem closed_post_step (hreg : Regime C N θ) (hk : k < endIndex)
    (hj : j < s.grid.k) (z : PT)
    (hp : d.ClosedPost hσ X hk hj (k+1) a v o H K₀ τ z) :
    d.ClosedPost hσ X hk hj k a v o H K₀ τ z := by
  obtain ⟨⟨hp,hl,hr⟩,hg,hb⟩ := hp
  have ha := s.pos
  have h₀' : 0 ≤ d.mildFullMajor hσ X H (k+1) :=
    nonneg_of_mul_nonneg_right hp.pos (by positivity)
  have hq : d.mildFullMajor hσ X H (k+1) ≤ d.mildFullMajor hσ X H k := by
    have hu := d.fit.pos (Nat.zero_le (endIndex))
    have ht := d.fit.pos hk
    have hs := d.fit.pos hk.le
    have hm : 0 ≤ d.mildFullHeight hσ X H :=
      nonneg_of_mul_nonneg_right h₀' (by positivity : 0 < ((r₀) / rad (k+1))^(1/4:ℝ))
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left hu.le hs (d.fit.site_le hreg (Nat.le_succ k) hk)) (by norm_num)) hm
  have h₁ := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (A^v)⁻¹)
  refine ⟨⟨hp.mono (mul_le_mul_of_nonneg_left hq (by positivity)),?_,?_⟩,?_,hb.mono h₁⟩
  · intro u hu S
    obtain ⟨hs,ht⟩ := hl u hu
    have h₃ : A^a*(Real.exp (-(τ*(u/2)))*d.mildFullMajor hσ X H (k+1)) +
        Real.exp (-(K₀+2)*A)*H ≤ S :=
      add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le)
        (pow_nonneg ha.le a)) le_rfl
    refine ⟨fun hd => (hs hd).mono h₃,?_⟩
    intro U hU
    refine (ht U ?_).mono (add_le_add h₃ h₃)
    rw [if_pos rfl]
    rw [if_neg (Nat.succ_ne_self k)] at hU
    have hN := d.fit.positive
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by
      unfold motionWindow
      positivity)) (Real.exp_pos _).le).trans hU
  · intro v₀ o₀ ι I S hI he
    exact (hr v₀ o₀ I S hI he).mono (mul_le_mul_of_nonneg_left hq (by positivity))
  intro ι I S hI he
  exact (hg I S hI he).mono h₁

end Board
end Gauge
end Critical.Shield.Method.Vary
end
