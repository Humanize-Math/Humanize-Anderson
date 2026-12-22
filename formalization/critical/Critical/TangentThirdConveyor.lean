import Critical.TangentThirdProjected

noncomputable section
namespace Critical.TwoLoop.Return.Difference.Fourth
open PAM4D FixedMass MeasureTheory
open scoped FixedMass
local notation "I" => Grid 4
variable {f g : I → ℝ} {a b s t : ℝ}

theorem envelope_nonnegative {ι : Type} [Nonempty ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ ⨆ i, f i := by
  by_cases hb : BddAbove (Set.range f)
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact (hf i).trans (le_ciSup hb i)
  rw [Real.iSup_of_not_bddAbove hb]

theorem limit_nonnegative (hs : 0 ≤ s) (f : I → ℝ) : 0 ≤ limit s f :=
  div_nonneg (envelope_nonnegative _ (fun _ => div_nonneg (abs_nonneg _) (sq_nonneg _))) hs

theorem Estimate.transport (h : Estimate f a) (hs : 0 < s) (ht : 0 < t)
    (u : Estimate (g-f) (t*b)) : limit t g ≤ s/t*limit s f + b := by
  have hh := h.sharp.add u
  rw [add_sub_cancel] at hh
  refine (div_le_div_of_nonneg_right hh.upper ht.le).trans_eq ?_
  unfold limit
  field_simp
  ring

end Critical.TwoLoop.Return.Difference.Fourth

namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory
theorem charge_nonnegative {s : ℝ} (hs : 0 < s) (f : Grid 4 → ℂ) : 0 ≤ charge s f :=
  TwoLoop.Return.Difference.Fourth.envelope_nonnegative _
    (fun k => div_nonneg (norm_nonneg _) (weight_pos hs k).le)
end Critical.Tangent.Cubic

namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThirdConveyorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference

theorem reading_nonnegative (X : TangentV) (i : ℕ) (hi : i ≤ endIndex) :
    0 ≤ d.physicalReadings.D i X ∧ 0 ≤ d.physicalReadings.U i X ∧ 0 ≤ d.physicalReadings.F i X := by
  rw [d.reading_cumulant,d.reading_fourth,d.reading_charge i hi]
  exact ⟨d.charge_nn hi X,Cubic.charge_nonnegative (sq_pos_of_pos (d.fit.pos hi)) _,
    Fourth.Thermal.limit_nonnegative _ (sq_nonneg _) _⟩

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem thermal_step (h : Regime C N θ) (hj : j < endIndex) :
    Fourth.Thermal.cut j (rad j ^ 2) ≤ rad (j+1) ^ 2 := by
  have hp := d.fit.pos hj.le
  have hl := (le_div_iff₀ hp).mp (h.bounds d.fit hj).1
  exact (Fourth.Thermal.cut_bounds j (sq_nonneg _)).2.trans
    (pow_le_pow_left₀ hp.le (by linarith only [hp,hl]) 2)

/-- Exact fourth-order rescaling. The increment is paid at the large end
of the annulus. Both projections use physical frequencies and consequently
commute with taking the difference of the two tangent means. -/
theorem reading_forward (h : Regime C N θ) {g H : ℝ} (hg : 0 < g) (hq : g^2*N ≤ 64)
    (hc : 1 ≤ C) (X : TangentV) (hj : j < endIndex)
    (hold : Fourth.Thermal.Estimate (Fourth.Thermal.cut j (rad j ^ 2)) (d.meanField j X) L)
    (h₁ : Fourth.Thermal.Estimate (rad (j+1)^2) (d.meanField (j+1) X - d.meanField j X)
      (rad (j+1) ^ 2*(N^(1/5000:ℝ)*g*H))) :
    let b := (h.geometry d.fit hg hq).budget h.ready
    d.physicalReadings.F (j+1) X ≤ b.C*b.d j*d.physicalReadings.F j X + b.a*b.g*H := by
  intro b
  rw [d.reading_fourth,d.reading_fourth,Fourth.Thermal.cut_succ]
  have hs := sq_pos_of_pos (d.fit.pos hj.le)
  have ht := hold.transport hs (sq_pos_of_pos (d.fit.pos hj)) (d.thermal_step h hj) h₁
  rw [← div_pow,← inv_div,inv_pow] at ht
  exact ht.trans (add_le_add (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (inv_nonneg.mpr (sq_nonneg _)) hc)
    (Fourth.Thermal.limit_nonnegative _ hs.le _)) le_rfl)

end Board
end Gauge
end Critical.Shield.Method.Vary


