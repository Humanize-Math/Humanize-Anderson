import Critical.MeterSensorJoin
import Critical.TangentDuoSilent
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentDuoInnerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm




/-- The sensor branch also works with a common, unweighted budget, including
the switch on either side of a collision of observation times. -/
theorem flat_inner (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hd : DecisionJets W φ m B) (hβ : β ≤ 1/100000000) :
    ∀ᶠ N in atTop,
    ∀ {A θ M C J H c F : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
    d.DecisionSignals → d.SafeCost → w ∈ Plate β J A →
    Regime C N θ → nearThreshold m φ M ≤ F → ∀ {X : TangentV} {j : ℕ},
      ∀ hj : j < Tangent.Radii.count N A θ, 0 ≤ H →
      d.Scalable X H (2*historyExponent m+60) →
      d.InnerTests X hj w.2.1.2.1 H c F (163850*focusRatio m) →
      d.LocalTests X hj w.2.1.2.1 H c F := by
  let γ := (Room.open_focused q).choose
  let L := focusRatio m
  have hx := (Room.open_focused q).choose_spec.2
  obtain ⟨hpos,hdep,hc'⟩ := focusRatio_ge m
  have he : 7 ≤ γ*L := by
    unfold γ L
    linarith only [hc',historyExponent_nonneg m]
  obtain ⟨δ,_,hδ⟩ := Room.open_port q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (hx.and ((switch_ready W φ m B).and
    ((Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β))).and
      ((ring_threshold he).and hδ))))
  filter_upwards [travelled W φ m B,eventually_ge_atTop A₀,eventually_ge_atTop (200*Real.pi),
    eventually_ge_atTop L] with N hw ho hN hL
  intro A θ M C J H c F w s d hs' hsafe hp ht hF X j hj hH hsc h
  obtain ⟨hopen,hs,hz,⟨_,hring,hshort,hleak⟩,hp'⟩ := h₀' A (ho.trans d.fit.low)
  have he' {t : ℝ} (ht' : t ≤ -A/100) : Alarm.Thermal.Slender t := by
    refine ⟨Real.exp_le_one_iff.mpr (by linarith only [s.pos,ht']),?_⟩
    rw [← le_div_iff₀ (Real.exp_pos t),one_div,←Real.exp_neg]
    linarith only [Real.add_one_le_exp (-t),ht',hN,d.fit.low]
  have h₁ : d.PairedTests X hj w.2.1.2.1 H c F := by
    refine h.paired hdep hs' hd ht ht.power hF hβ hp hsc hc' ?_ hH
    intro l hl t hh ht'
    exact Room.Focused.ringScale (h:=d.room.self_of_nhds)
      (hopen d.room.self_of_nhds hl.le hh (hs s) (he' ht') hpos)
      hpos (hL.trans d.fit.low) hl ht' (hs s) hz hshort hleak hring
  have hc : 32*(historyExponent m+512) ≤ crudePrice m + 2 :=
    (crudePrice_history m).trans (le_add_of_nonneg_right (by norm_num))
  exact h₁.localTests (γ:=δ) hsafe hp (hs s) (hw d (by linarith only [s.pos,hp.1])) hsc hz
    (fun {_} hl {_} hh ht' => hp' d.room.self_of_nhds hl hh (hs s) (he' ht')) hc hH

/-- Only the entry of the eighth norm on the differentiability set is
needed. The two radius regimes and both local conditional copies then
supply the entire heat window. -/
theorem flat_pass (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (hp : m.Profiles)
    (K : ℝ) (hloc : ∀ᶠ v in 𝓝[>] (0:ℝ), m.Localized v 1 K) (hh : 103 < m.H)
    (hd : DecisionJets W φ m B) (hβ : β ≤ 1/100000000) :
    ∃ c : ℝ, 0 < c ∧ ∀ {θ : ℝ}, 0 < θ → ∀ M : ℝ, ∃ F : ℝ, 1 ≤ F ∧
    ∀ᶠ N in atTop, ∀ {A C J H : ℝ} {w : Input} {s : Gauge W φ m B A}
      (d : Board s w N θ M),
      d.DecisionSignals → w ∈ Plate β J A → d.SafeCost → d.Certified → d.Pulses →
      Regime C N θ → ‖w.2.1.2.1‖ ≤ 1 → ∀ {X : TangentV} {j : ℕ},
      ∀ hj : j < Tangent.Radii.count N A θ, d.FlatScale X H →
      d.Scalable X H (2*historyExponent m+60) →
      (pdepth θ 32 < j → d.PulseSlope (j-(pdepth θ 32+1)) (frozenExponent q m.H K)) →
      d.EighthTests X hj H → d.DirectionMoments X hj w.2.1.2.1 H c F := by
  obtain ⟨ρ,hρ,hq⟩ := flat_silent W φ m hB hp K hloc hh
  let D := 163850*focusRatio m
  have hp' := (focusRatio_ge m).1
  have hD : 0 < D := by unfold D;linarith
  let c := min ρ ((1/3200)/D)
  have hc : 0 < c := lt_min hρ (by positivity)
  have hcl : c*D ≤ 1/3200 := (le_div_iff₀ hD).mp (min_le_right _ _)
  let r := 2*historyExponent m+60
  refine ⟨c,hc,?_⟩
  intro θ hθ M
  let F := max 1 (nearThreshold m φ M)
  have hF : 1 ≤ F := le_max_left _ _
  have hF' : nearThreshold m φ M ≤ F := le_max_right _ _
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    ((Room.awake_cost q.setup.loss.K (awakeDepth θ+1)).and awake_allowance)
  obtain ⟨γ,_,hx⟩ := marked_schedule W φ m B r
  refine ⟨F,hF,?_⟩
  filter_upwards [hx,travelled W φ m B,flat_inner W φ m B hd hβ,hq hθ M r D,
    eventually_ge_atTop A₀,eventually_ge_atTop (Room.startFactor B),eventually_ge_atTop (4:ℝ),
    Real.tendsto_exp_atTop.eventually
      (eventually_ge_atTop (128*64*exists_physicalHeatVector_norm_le_inverse.choose/β))]
    with N hx htr hi hs hN hA ha hz
  intro A C J H w s d hsig hP hsafe hcert hpulse h hw X j hj hb hsc h₁ h₈
  have htr' : d.Travelled := htr d (by linarith only [s.pos,hP.1])
  obtain ⟨he,h₂,h₆⟩ := h₀' A (hN.trans d.fit.low)
  have hu := hs d hd hsig hP hF hF' (min_le_left ρ ((1/3200)/D)) hj hsafe hcert h hw hb hsc h₁
  have hv := hu.inner h hpulse htr' hP hβ (hA.trans d.fit.low) (ha.trans d.fit.low)
    hc hcl (zero_le_one.trans hF) hb.nonneg he h₂ h₆ h₈
  have hloc' := hi d hsig hsafe hP h hF' hj hb.nonneg hsc hv
  have hk : d.KeptMoments X hj w.2.1.2.1 H c F := by
    intro l hl t ht hy h₁ u
    exact ⟨h₈ l hl t ht hy u,hloc' l hl t ht hy u⟩
  have hx' := hx s d.fit
  have hc₀ : 32*(historyExponent m+512) ≤ crudePrice m + 2 :=
    (crudePrice_history m).trans (le_add_of_nonneg_right (by norm_num))
  have h₁ := hk.single hsafe hP hx'.ready htr' hsc
    (hz.trans (Real.exp_le_exp.mpr d.fit.low)) hc₀ hb.nonneg
  exact single_to_direction h₁ hsafe hP hpulse hx' hsc h
    ((le_abs_self _).trans hw) hb.nonneg

end Board
end Gauge
end Critical.Shield.Method.Vary
