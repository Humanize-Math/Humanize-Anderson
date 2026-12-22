import Critical.AnnulusBallStats

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentTrialPastFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 490000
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
open Alarm.OffBall Room

/-- One exceptional set suffices for all levels before the terminal face. -/
theorem sweep_past (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (family : Alarm.Family m)
    {c : ℝ} (hc : 0 ≤ c) (hclip : Clipping W φ (256*(c+100)+10) B)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∀ f : ℕ, ∀ᶠ A in atTop,
    ∀ {N θ M : ℝ} {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*((c+100)*A)) ∧
        ∀ l ≤ s.grid.firstFace (-A/100), ∀ z ∉ E,
          Cloud.CompactPast s.grid (fun r => d.room.self_of_nhds.mask r z) l n f A := by
  have ht := tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)
  filter_upwards [ht.eventually (late_survey W φ m hB family
    (by positivity) hclip hT hh hδ hβ hg)] with R hR
  filter_upwards [hR] with J hJ
  obtain ⟨n,hn,hJ⟩ := hJ
  refine ⟨n,hn,?_⟩
  intro f
  filter_upwards [hJ f] with A he N θ M s w d hp hs
  let h := d.room.self_of_nhds
  let p := s.scheduled d.fit d.small (Nat.zero_le _)
  have hy : Real.log (Tangent.Radii.radius N A θ 0) ≤ -A/100 :=
    d.radius_upper (Nat.zero_le _)
  have hz : s.Shot (-A/100) := p.discounted_shot hβ le_rfl (by linarith only [s.pos]) hy
  have hu : s.BeforeShot w (-A/100) (2*R) := fun i hi t h ht =>
    (s.ratio_le w i t _).mpr (hs i hi t h ht.le)
  let E := h.cloud (s.grid.firstFace (-A/100)) n f
  refine ⟨toMeasurable ν₀ E,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [measureReal_def,measure_toMeasurable]
    simpa only [measureReal_def,neg_mul,mul_assoc,E] using he s hz h hp le_rfl hu d.room
  intro l hl z hZ
  have hg : Cloud.CompactPast s.grid (fun r => h.mask r z)
      (s.grid.firstFace (-A/100)) n f A :=
    not_not.mp (fun hbad => hZ (subset_toMeasurable ν₀ E hbad))
  exact fun j hj => hg j (hj.trans hl)

end Board
end Gauge
end Critical.Shield.Method.Vary
