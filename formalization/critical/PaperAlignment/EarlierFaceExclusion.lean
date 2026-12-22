import PaperAlignment.EarlierFaceDecay

/-! A small exceptional set at a physical switch. Its complement gives the true two-sided quiet estimate. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierFaceExclusionUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 8500000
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
variable {x : UnitTorus} (X : TangentV)
local notation "fz" => s.grid.logPoint (j+1)
local notation "ft" => s.grid.t (j+1)
local notation "fr" => Real.sqrt (ft)


open Alarm.OffBall.Source
variable {K₀ : ℝ} {D : ℕ}

theorem face_switch_quiet (hj : j < s.grid.k) (ht : (fz) < s.grid.logPoint s.grid.k)
    (hβ : β ≤ 1/100000000) (hK : 2 ≤ K₀) (hA : 10 ≤ A) (hn : q.setup.loss.K ≤ A)
    (hg : greenRate (D+1) A ≤ β)
    (ha : (h₀).Activation s.grid.k (Real.exp (-β*A)))
    (hs : ∀ {y : ℝ}, s.Shot y → (ν₀).real ((h₀).safe (s.grid.firstFace y))ᶜ ≤
      Real.exp (-256*((historyExponent m+K₀+60)*A))) (x : UnitTorus) :
    ∃ S : Set (ℕ → Ω), MeasurableSet S ∧ (ν₀).real S ≤ ((A^D)⁻¹)^128 ∧
      ∀ z ∈ Sᶜ, z ∈ (h₀).safe (j+1) ∧ (h₀).Quiet (j+1) 0 x z := by
  let h := (h₀)
  obtain ⟨S,hS,hp,hq⟩ := h.quiet_ball (j:=j+1) hj
    (fun l hl i => ha l (hl.trans_le hj) i) (Real.exp_pos _).le 0 x
  have hl : j+1 < s.grid.k := lt_of_not_ge fun h => not_le.mpr ht (s.grid.logPoint_mono h)
  have he : (fz) < s.grid.logPoint (j+1+1) := by
    by_cases h : j+1+1 < s.grid.k
    · exact s.grid.log_rise h
    exact ht.trans_le (s.grid.logPoint_mono (not_lt.mp h))
  have hf := face_first (s:=s) hl he le_rfl
  have hb : (ν₀).real (h.safe (j+1))ᶜ ≤ Real.exp (-β*A) := by
    let e : s.Shot (s.grid.logPoint (j+1+1)) := ⟨hf.le.trans hj,by rw [hf];exact s.grid.arc_right _⟩
    have hu := hs e
    rw [hf] at hu
    refine hu.trans (Real.exp_le_exp.mpr ?_)
    linarith only [mul_le_mul_of_nonneg_right hβ s.pos.le,
      mul_le_mul_of_nonneg_right hK s.pos.le,mul_nonneg (historyExponent_nonneg m) s.pos.le,s.pos]
  refine ⟨S ∪ (h.safe (j+1))ᶜ,hS.union (h.safe_meas hj).compl,?_,?_⟩
  · have hh : (↑(j+1:ℕ):ℝ) ≤ A^2 := by
      rw [sq]
      exact (Nat.cast_le.mpr hj).trans (s.grid.count.trans (mul_le_mul_of_nonneg_right hn s.pos.le))
    exact (measureReal_union_le _ _).trans ((add_le_add hp hb).trans (face_event_cost hA hh hg))
  intro z hz
  change ¬ (z ∈ S ∨ z ∉ h.safe (j+1)) at hz
  exact ⟨not_not.mp (not_or.mp hz).2,hq z (not_or.mp hz).1⟩


end Board
end Gauge
end Critical.Shield.Method.Vary
end