import Critical.AnnulusConstantUse
import Critical.OriginVelocitySafe
import Critical.OriginNoiseBill

/-! T:Z on the complete raw Gaussian channels, read in the physical potential. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularConstantOpeningFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 280000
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

namespace Board
variable (b : Board s w N θ C) {k : ℕ}
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r" => Tangent.Radii.radius N A θ
local notation "h₀" => b.room.self_of_nhds
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)


local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "TangentV" => Tangent.Match.Velocity MatrixData
variable {i l : ℕ}


theorem feedback_first (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R : ℝ) :
    ∀ᶠ N in atTop, StrongSafe W φ m B J R N →
    ∀ {A θ C : ℝ} {w : Input} {s : Gauge W φ m B A} (b : Board s w N θ C),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      b.feedbackCost (Nat.zero_le _) ≤ Real.exp (-(β/2)*A) * w.2.1.2.1 := by
  filter_upwards [Room.bill_exp W φ m B q.beta,Shot.small_radii φ] with N hB hS
  intro hv A θ C w s b hp ht
  let h := b.room.self_of_nhds
  let σ := Tangent.Radii.radius N A θ 0
  let t := Real.log σ
  let j := s.grid.firstFace t
  let p : s.Shot t := s.scheduled b.fit b.small (Nat.zero_le _)
  let a := h.contact p.bound p.arc
  have hs : 0 < σ := b.fit.pos (Nat.zero_le _)
  have he : a.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hs]
  have hj : j < s.grid.k := Shot.initial_index b.fit b.small s
  obtain ⟨hl,hm,_⟩ := hS b.fit
  have ha := (hv s b.room hp ht b.fit).1
  have hg := (Real.exp_pos _).le.trans (h.annular_coupling (b.fit.positive.le.trans b.fit.low))
  have hd := hB h b.fit j hj ((s.grid.onArc hj.le p.arc).before.trans_eq he) ha
  exact (p.feedback_le h b.room hj hs hl hm he hg).trans
    (mul_le_mul_of_nonneg_right hd hg)

theorem calibrate_first (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (J R : ℝ)
    (hu : β ≤ 1/100000000) (hr : 0 ≤ R) (hc : OffBall.Clipping W φ (crudePrice m + 2) (B/2)) :
    ∀ᶠ N in atTop, Covered W φ m B J R N → StrongSafe W φ m B J R N →
    ∀ {A θ C : ℝ} {w : Input} {s : Gauge W φ m B A} (b : Board s w N θ C) {n : ℕ},
      ActiveCenter W φ m B J R N n w → ⌊A⌋₊ = n → A = max N (n:ℝ) →
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      w.2.1.2.1^2 * N ≤ 64 →

      b.Calibrated (Nat.zero_le _) := by
  filter_upwards [calibrate W φ m J R hu hr hc,feedback_first W φ m J R,
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((show Tendsto (fun u : ℝ => u) atTop atTop from tendsto_id).const_mul_atTop (half_pos q.beta))).eventually
        (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with N hcal hf hn
  intro hv he A θ C w s b n ha hi hA hp ht hq
  refine hcal hv b ha hi hA hp ht hq (Nat.zero_le _) ((hf he b hp ht).trans ?_)
  have hg := (Real.exp_pos _).le.trans
    (b.room.self_of_nhds.annular_coupling (b.fit.positive.le.trans b.fit.low))
  have hm : Real.exp (-(β/2)*A) ≤ 1/8 := by
    refine le_trans (Real.exp_le_exp.mpr ?_) (show Real.exp (-(β/2*N)) ≤ 1/8 from hn)
    rw [neg_mul]
    exact neg_le_neg (mul_le_mul_of_nonneg_left b.fit.low (half_pos q.beta).le)
  exact (mul_le_mul_of_nonneg_right hm hg).trans_eq (by ring)

end Board
end Gauge
end Critical.Shield.Method.Vary
