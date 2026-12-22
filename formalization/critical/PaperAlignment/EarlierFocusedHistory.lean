import PaperAlignment.EarlierFocusedState

/-! A common event of full measure for the normalized probe identities at every restart. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance earlierFocusedHistoryInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def EarlierProbeState {y : ℝ} (i : ℕ) (hi : i ≤ endIndex) (X : TangentV) (z : ℕ → Ω) :=
  ∀ j ∈ Finset.Ico (ind i) (s.grid.firstFace y),
  ∀ (hj : j < s.grid.k) (f : UnitTorusL2),
    let a := s.scheduled d.fit d.small hi
    let V := passing w A (r₀) X
    let σ := scaling w A (r₀) X
    let g := (h₀).selected hj z f
    let T := d.current hi hi X z
    (h₀).earlierRow hj z V (d.state hi X z j) f =
      -((h₀).earlierFocusedOld hj a.bound a.arc z f T).re/σ -
      (⟪g,d.earlierFrozenPrefix hi X z j g⟫_ℂ).re/s.grid.t (j+1)

include e in
theorem earlier_probe_states (hi : i ≤ endIndex) (hr : Regime C N θ)
    (hl : ind i ≤ s.grid.firstFace y) {X : TangentV}
    (ho : Room.WindowResponse (h₀) (d.motion hi X).response (d.motion hi X).off) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe (s.grid.firstFace y) → z ∈ (h₀).safe (ind i) →
      d.EarlierProbeState (y:=y) i hi X z := by
  have hm := (h₀).safe_meas e.bound
  have hm' := (h₀).safe_meas (s.scheduled d.fit d.small hi).bound
  filter_upwards [(ae_restrict_iff' hm').mp (d.force_eq hi hi X),
    (ae_restrict_iff' hm).mp (d.point_follows e hi hr ho)] with z h₂ h₃ hz hz' j hj hj' f
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hj
  exact d.earlier_focused_state hi X z hj' hl hu.le (h₃ hz) (h₂ hz') f

theorem earlier_physical_probe_states (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {A C θ M y : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {k : ℕ} (hk : k < Tangent.Radii.count N A θ),
      Regime C N θ → A/2 ≤ -w.1 →
      Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
      ∀ (e : s.Shot y) (X : TangentV),
      ∀ᵐ z ∂ν₀, z ∈ d.good → z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
        ∀ (i : ℕ) (hi : i ≤ k), d.EarlierProbeState (y:=y) i (hi.trans hk.le) X z := by

  obtain ⟨T,hT⟩ := eventually_atTop.1 (Room.RawMotion.window_response W φ m B)
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (4*φ.radius)] with
    N hN hφ A C θ M y s w d k hk hr hw hl hu e X
  have he : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
    let r := d.room.self_of_nhds
    have hu' : r.data.i.ε = Real.exp (-(-w.1)) := record_scale r.pos w.2.1
    rw [hu',Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [d.fit.low,hφ,hw,Real.add_one_le_exp (-w.1)]
  have hc := (d.shot_between hk hl hu).2.1
  have hs (i : ℕ) (hi : i ≤ k) :=
    d.earlier_probe_states (X:=X) e (hi.trans hk.le) hr ((d.level_le hk.le hi hr).trans hc)
      (hT A (hN.trans d.fit.low) d.room.self_of_nhds d.room he (d.motion (hi.trans hk.le) X))

  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hs i)] with z hz hg hs' i hi
  exact hz i hi hs' (d.safe _ (hi.trans_lt hk) hg)

end Board
end Gauge
end Critical.Shield.Method.Vary