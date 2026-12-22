import PaperAlignment.EarlierLinearLevels
import PaperAlignment.EarlierMiddle

/-! One resampling event covers every intermediate level, including the actual signed insertions. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000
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
variable {y : ℝ} (e : s.Shot y)


open Shot
local notation "UV" => UnitTorusL2
local notation "obs" => s.grid.firstFace y


def MirroredInputs (hi : i ≤ endIndex) (X : TangentV) (x : UnitTorus) (R : ℝ)
    (z z' : ℕ → Ω) : Prop :=
  (∀ j ≤ (obs), ∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
    s.potentialAt j w z (u:UV) = s.potentialAt j w z' (u:UV)) ∧
  (∀ j ≤ (obs), ∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
    d.state hi X z j (u:UV) = d.state hi X z' j (u:UV)) ∧
  ∀ j ∈ Finset.Ico (ind i) (obs),
    ∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
      s.update j (d.inserted hi X z j) (u:UV) =
        s.update j (d.inserted hi X z' j) (u:UV)

include e in
theorem earlier_insertion_mirror {J : ℝ} (h : Regime C N θ) (hi : i ≤ endIndex)
    (X : TangentV) (hw : w ∈ Plate β J A) (hl : (obs) < s.grid.k) (hs : rad i ≤ Real.exp y)
    (hr : earlierSpan m φ M*A*Real.exp y ≤ R) (x : UnitTorus)
    (ho : Room.WindowResponse (h₀) (d.motion hi X).response (d.motion hi X).off) :
    ∀ᵐ z ∂twins W (testing R x), z.1 ∈ (h₀).safe (obs) → z.2 ∈ (h₀).safe (obs) →
      d.MirroredInputs (y:=y) hi X x R z.1 z.2 := by
  let hm := (OffBall.rawInfo W (testing R x)).le
  have ha := (ae_restrict_iff' ((h₀).safe_meas e.bound)).mp (d.point_follows e hi h ho)
  filter_upwards [d.earlier_level_agreement e h hi X hw hl hs hr x,
    (Twin.first ν₀ hm).quasiMeasurePreserving.ae ha,(Twin.second ν₀ hm).quasiMeasurePreserving.ae ha]
    with z hz h₁ h₂ hs₁ hs₂
  refine ⟨fun _ hj => (hz _ hj).1,fun _ hj => (hz _ hj).2 hs₁ hs₂,?_⟩
  intro j hj u hu
  have hj' := (Finset.mem_Ico.mp hj).2
  have ha := (hz (j+1) hj').2 hs₁ hs₂ u hu
  have hb := (hz j hj'.le).2 hs₁ hs₂ u hu
  rw [h₁ hs₁ j hj,h₂ hs₂ j hj,ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,hb] at ha
  exact add_left_cancel ha

theorem earlier_insertion_events (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {A C θ M J y : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), Regime C N θ → w ∈ Plate β J A →
      ∀ (e : s.Shot y), s.grid.firstFace y < s.grid.k →
      ∀ (X : TangentV) (x : UnitTorus) {R : ℝ}, earlierSpan m φ M*A*Real.exp y ≤ R →
      ∀ᵐ z ∂twins W (testing R x),
        z.1 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
        z.2 ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
        ∀ (i : ℕ) (hi : i ≤ Tangent.Radii.count N A θ), Tangent.Radii.radius N A θ i ≤ Real.exp y →
          d.MirroredInputs (y:=y) hi X x R z.1 z.2 := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (Room.RawMotion.window_response W φ m B)
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (4*φ.radius)] with
    N hN hφ A C θ M J y s w d h hw e hl X x R hr
  have he : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
    let r := d.room.self_of_nhds
    have hu' : r.data.i.ε = Real.exp (-(-w.1)) := record_scale r.pos w.2.1
    rw [hu',Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [d.fit.low,s.pos,hφ,hw.1,Real.add_one_le_exp (-w.1)]
  have hs (i : ℕ) (hi : i ≤ Tangent.Radii.count N A θ) (hj : Tangent.Radii.radius N A θ i ≤ Real.exp y) :=
    d.earlier_insertion_mirror e h hi X hw hl hj hr x
      (hT A (hN.trans d.fit.low) d.room.self_of_nhds d.room he (d.motion hi X))
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr fun hi => ae_all_iff.mpr (hs i hi)]
    with z hz h₁ h₂ i hi hj
  exact hz i hi hj h₁ h₂

#print axioms earlier_insertion_events
end Board
end Gauge
end Critical.Shield.Method.Vary