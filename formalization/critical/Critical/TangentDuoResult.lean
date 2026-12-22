import Critical.TangentDuoViews
import Critical.TangentQuarticSlope
import Critical.TangentThermalPresound
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentDuoResultFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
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
variable {x : State} (d : Board s (-A,x,0) N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H c F σ f D₁ : ℝ} {e : State} {X : TangentV} {l : ℕ}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm




open Tangent.Origin
open Cubic.Feed (duoScale)

open Alarm.OffBall Room Even

/-- Heat windows on a compensated physical trajectory. The global hypotheses on
the sensor list do not involve the particular trajectory or its tangent. -/
theorem SensorSetup.compensated {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hsc : Alarm.Selection.Screens W φ m 2 B (crudePrice m+13))
    (hB : 0 < B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hδ : q.δ ≤ β) (hβ : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) (hd : DecisionJets W φ m B) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ R in atTop, ∀ᶠ J in atTop,
    ∀ θ M : ℝ, 0 < θ → θ ≤ 1/5000000000 →
    ∃ F : ℝ, 1 ≤ F ∧ ∀ C b₀ : ℝ, 1 ≤ C → 0 < b₀ →
    ∀ᶠ N in atTop, ∀ {A σ : ℝ} {x : State} {s : Gauge W φ m B A}
      (d : Board s (-A,x,0) N θ M),
      d.DecisionSignals → d.SensorLine → (-A,x,0) ∈ Plate β J A →
      Regime C N θ → 0 < x.2.1 → x.2.1^2 * N ≤ 64 →
      ∀ {b : ℝ → State} {r v : ℝ} {L : Coordinates.Kinetic}, 0 < σ →
      cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*v| ≤ 800/Real.sqrt N →
      let e := arcDirection b r v (σ • L)
      let X := readingVelocity (Tangent.Radii.radius N A θ 0) x.2.1 e
      let H := duoScale N σ
      (∀ i ≤ Tangent.Radii.count N A θ, d.physicalReadings.D i X ≤ H) →
      Through (s.rolling A x) P (-A/100) (2*R) →
      (∀ l ∈ Set.Icc (s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0)))
          (s.grid.firstFace (-A/100)), ∀ hl : l ≤ s.grid.k,
        ∀ {y : ℝ} (hy : y ∈ s.grid.arc l),
          y ∈ Set.Icc (Real.log (Tangent.Radii.radius N A θ 0)) (-A/100) →
        d.room.self_of_nhds.DuoProbe hl hy (0,e,0) N σ c F) ∧
      ∀ l ∈ Set.Ico (s.grid.firstFace (Real.log (Tangent.Radii.radius N A θ 0)))
          (s.grid.firstFace (-A/100)), ∀ hl : l < s.grid.k,
        d.room.self_of_nhds.RawSwitch hl (0,e,0) σ b₀ 0 := by
  obtain ⟨c,hc,hc'⟩ := Board.compensated W φ m hB family.profiles hnorm K h.localized hh hd hβ
  refine ⟨c,hc,?_⟩
  have hp := flat_previous W φ q hB m.H zero_lt_one K (m:=m)
    rfl h.width h.localized family h.spatial hT hh hδ hβ hg
  have hs := h.testable hB family hT hh hδ hβ hg hsc
  have hv := h.flat_views hcover hB family hnorm hT hh hδ hβ hg hd
  have hK : Gauge.sensorWidth W φ m B K ≤ m.C := (le_max_right _ _).trans h.width
  have ha := mid_power W φ m hB family K h.spatial_plus hT hh hδ hβ hg hd hK h.localized
  have hb := plate_prices W φ m hB family (le_refl _) h.deep hT hh hδ hβ hg hd
    ⟨K,hK,h.localized⟩
  have hm := sound_room W φ m hB family (le_refl _) h.earlier hT hh hδ hβ hg
  filter_upwards [hp,hs,hv,ha,hb,hm] with R hp hs hv ha hb hm
  filter_upwards [hp,hs,hv,ha,hb,hm,eventually_ge_atTop (0:ℝ)] with J hp hs hv ha hb hm hJ
  intro θ M hθ ht
  obtain ⟨F,hF,hpass⟩ := hc' hθ ht M
  refine ⟨F,hF,?_⟩
  intro C b₀ hC hb₀
  obtain ⟨χ,r,D,f,n,hχ,hf,hD,hr,hv⟩ := hv θ M hθ
  obtain ⟨n₁,_,hm⟩ := hm
  let r₁ := ⌈2/θ⌉₊
  have ht' : 2 ≤ θ*r₁ := by
    rw [mul_comm]
    exact (div_le_iff₀ hθ).mp (Nat.le_ceil _)
  obtain ⟨T,hT'⟩ := eventually_atTop.mp <| (hm r₁).and
    (hb.and (ha hθ (ht.trans (by norm_num))))
  filter_upwards [hp hχ r D f n (2*n₁*r₁+1) hf θ M (show (0:ℝ) < 1/32000 by norm_num) hD hr,
    flat_strip W φ m hB family.profiles hnorm hh n₁ r₁ M ht',
    hpass J C b₀ hJ hC hb₀, hs, hv, eventually_ge_atTop T,eventually_ge_atTop (64:ℝ),
    Tangent.Origin.grows.eventually (eventually_ge_atTop (64*(J+40)))]
    with N hp₀ h₀' h₁ hs hv hA hN h₂
  intro A σ x s d hsig hline hP hr hg hq b t v L hσ hm hL hl e X H hD hS
  have hL₀ : -(-A,x,(0:State)).1 ≤ 2*A := by dsimp;linarith only [s.pos]
  have hS' : Through (s.rolling (-(-A)) x) P (-A/100) (2*R) := by rwa [neg_neg]
  obtain ⟨hs,hc,hp⟩ := hs d hP hL₀ hS' hq
  have hw : ‖x.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_of_pos hg]
    nlinarith only [hq,hN,mul_le_mul_of_nonneg_right hN (sq_nonneg x.2.1)]
  obtain ⟨h₃,h₄,h₅⟩ := hT' A (hA.trans d.fit.low)
  have hn := h₃ d hP hS'
  have hE : d.ArcPrices (2*historyExponent m+60) := h₄ d hP hS'
  have hsl := h₅ d hP hS'
  obtain ⟨hH,hv',hx⟩ := d.compensate_arc hσ hm hL hl hJ h₂
  have hX : d.FlatScale X H := d.flat_velocity hg (hσ.le.trans hH) (hv'.trans
    (mul_le_mul (Real.exp_le_exp.mpr (by linarith only [s.pos])) hH hσ.le
      (Real.exp_pos _).le)) hx hD
  have hrel := hv d hsig hline hs hc hP hS' hw hr hX
  have hprev : d.FlatViews X H (2*n₁*r₁+1) := by
    intro j hj l hℓ i hi hi'
    obtain ⟨E,hrep,hy⟩ := hrel j hj
    rw [show A/32000 = 1/32000*A by ring]
    exact hp₀ d hP hS' hs hc hw hr hX hj (by linarith only [h.large,historyExponent_nonneg m] : 24 ≤ u)
      hrep (fun h => (hd h (s.scheduled d.fit d.small hj).bound).1) hy l hℓ i hi hi'
  exact h₁ d hsig hP hs hc hp hr hg hw (fun i _ => hsl i) (L:=L) (v:=v) hσ hm hL hl hD
    (h₀' d hsig hs hc hP hr hw hn hE hX hprev)

end Board
end Gauge
end Critical.Shield.Method.Vary
