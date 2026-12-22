import PaperAlignment.PowerLensProjection
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcLensPrefixProjectionRawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
set_option maxRecDepth 3500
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
open Alarm.OffBall Tangent.Even
set_option Elab.async false

open scoped ProbabilityTheory
variable {l : ℕ} {x : UnitTorus}

theorem sourceInfo_le_all :
    sourceInfo W l x R ≤ (rawInfo W (Metric.closedBall x R)).space := by
  apply Measurable.comap_le
  apply rawPi
  intro i
  exact raw_test_measurable W i.1 i.2.property

theorem prefix_section_measured (y : ℕ → Ω) :
    @Measurable _ _ (sourceInfo W l x R) (rawInfo W (Metric.closedBall x R)).space
      (fun z => prefixJoin l (z,y)) := by
  apply Measurable.of_comap_le
  change MeasurableSpace.comap _ (MeasurableSpace.comap (rawRead W (Metric.closedBall x R))
    inferInstance) ≤ _
  rw [MeasurableSpace.comap_comp]
  apply Measurable.comap_le
  apply rawPi
  intro i
  have hr : Measurable[sourceInfo W l x R] (fun (z : ℕ → Ω)
      (j : Fin (l+1) × RawTest (Metric.closedBall x R)) =>
        W.evaluate j.2.val (z j.1)) := Measurable.of_comap_le le_rfl
  change Measurable[sourceInfo W l x R] (fun z =>
    W.evaluate i.2.val (if i.1 ≤ l then z i.1 else y i.1))
  by_cases hi : i.1 ≤ l
  · simp only [if_pos hi]
    exact (measurable_pi_apply ((⟨i.1,Nat.lt_succ_of_le hi⟩ : Fin (l+1)),i.2)).comp hr
  · simp only [if_neg hi]
    exact measurable_const

theorem sourceInfo_prefix {Z : (ℕ → Ω) → ℂ}
    (hZ : Measurable[sourceInfo W l x R] Z) (u : (ℕ → Ω) × (ℕ → Ω)) :
    Z (prefixJoin l u) = Z u.1 := by
  let G (z : ℕ → Ω) (i : Fin (l+1) × RawTest (Metric.closedBall x R)) :=
    W.evaluate i.2.val (z i.1)
  have he : G (prefixJoin l u) = G u.1 := by
    funext i
    simp only [G,prefixJoin,if_pos (Nat.le_of_lt_succ i.1.isLt)]
  have hs : MeasurableSet[MeasurableSpace.comap G inferInstance] (Z ⁻¹' {Z u.1}) :=
    hZ (measurableSet_singleton _)
  obtain ⟨S,_,hy⟩ := hs
  have ht : u.1 ∈ G ⁻¹' S := by rw [hy];exact rfl
  change prefixJoin l u ∈ Z ⁻¹' {Z u.1}
  rw [←hy,mem_preimage,he]
  exact ht

/-- For an integrable variable determined by levels through l, observing
the spatial ball at every later level leaves its conditional expectation
unchanged, almost surely. -/
theorem sourceInfo_projection {X : (ℕ → Ω) → ℂ} (hX : Integrable X ν₀)
    (he : ∀ᵐ z ∂(ν₀).prod ν₀, X (prefixJoin l z) = X z.1) :
    (ν₀)[X | sourceInfo W l x R] =ᵐ[ν₀]
      (ν₀)[X | (rawInfo W (Metric.closedBall x R)).space] :=
  prefix_cond_projection sourceInfo_le_all (rawInfo W _).le (prefixJoin_law P l)
    prefix_section_measured (fun _ hz => sourceInfo_prefix hz) hX he

end Board
end Gauge
end Critical.Shield.Method.Vary
end
