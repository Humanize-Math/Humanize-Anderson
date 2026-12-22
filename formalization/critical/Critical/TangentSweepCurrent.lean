import Critical.TangentSweepCoverage
import Critical.TangentSweepRequest
import Critical.TangentSlotMajor
import Critical.TangentSlotSurveyClip
import Critical.AnnulusEvenRequest
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepCurrentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2800000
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


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance sweepCurrentSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance sweepCurrentBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)


set_option maxHeartbeats 770000

theorem sweep_current (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B C θ M c c' K : ℝ)
    (n r : ℕ) (hc : 0 ≤ c) (hr : 2 ≤ θ*r) (hm : 103 < m.H)
    (hloc : ∀ᶠ u in 𝓝[>] (0:ℝ), m.Localized u 1 K) :
    ∀ᶠ N in atTop, ∀ {A J : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.DecisionSignals → d.SafeCost → d.Certified → w ∈ Plate β J A →
      ∀ (h : Regime C N θ) (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
      ∀ {a b : ℝ} (ρ : State),
      let g := w.2.1.2.1
      let e := h.geometry d.fit hg hq
      let p := e.budget h.ready
      let T := d.physicalReadings
      let X := Tangent.Match.trial a b g (1,ρ)
      |a| ≤ N → |b| ≤ (2+C)*(g^2)^2 → |leading w.2.1| ≤ C →
      Matched (T.m 0) (T.b 0) C (leading w.2.1) N g a b →
      T.Initial p e.size a b → T.Iteration p e.size a b →
      T.matrix (Tangent.Radii.count N A θ) X = 0 →
      d.ActiveViews p e.size (1,ρ) X (sweepLength n r) →
      (∀ k ≤ Tangent.Radii.count N A θ, d.Scalable X (d.request p e.size (1,ρ) X k) c) →
      d.PulsePrices (frozenExponent q m.H K) (offsetGain 1/8) →
      (∀ l ≤ s.grid.k, ∀ z, ‖d.room.self_of_nhds.jointRate
        (coord (s.grid.firstFace (-Critical.Budget.a*A)+1)) l z‖ ≤ Real.exp (c'*A)) →
      d.SweepCloud n r c →
      ∀ k (hk : k ≤ Tangent.Radii.count N A θ),
        Real.exp (-A/88) ≤ Tangent.Radii.radius N A θ k → d.FineCurrent hk X := by
  let o := sweepLength n r
  have hc' : 0 ≤ frozenExponent q m.H K := by linarith only [slot_exponent m K]
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1
    ((sweep_small C o).and ((sweep_rough_small q B C c).and
      (eventual_price (4*(o+2)+3) 16)))
  filter_upwards [sweep_changes W φ m B c c' o hc',sweep_charges W φ m B c,
    sweep_range o,count_length θ,retention W φ m B hm,
    paused_high W φ m B zero_lt_one hloc,eventually_ge_atTop A₀,
    eventually_ge_atTop (40000:ℝ),eventually_ge_atTop |M|]
    with N hcng hcharge hrange hlen hret hhigh hN hN' hM
  intro A J w s d hs hsafe hcert hw h hg hq a b ρ g e p T X ha hb he hf hi ht hz
    hviews hscale hprices hJoint hcloud k hk hl
  obtain ⟨hfee,hfee',hp⟩ := h₀' A (hN.trans d.fit.low)
  have hstart : A/2 ≤ -w.1 := (show A/2 ≤ A by linarith only [s.pos]).trans hw.1
  have hw' : ‖w.2.1.2.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact (matched_bounds h hg hq ha hb d.fit.low).2.2
  have hH : 0 ≤ d.request p e.size (1,ρ) X k := d.request_pos p
    (mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans h.ready.large) _)) _ _ hk
  have h₁ : d.request p e.size (1,ρ) X k ≤ 4*(1+C)*Real.exp (-6*A/25) :=
    Shooting.sweep_request (T:=T) h d.fit hg hq he hf hi ht ρ hk hl hz
  have h₂ : Real.exp (-A/88)^2 ≤ (d.site hk).S := by
    rw [d.site_time]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hl 2
  have h₃ := (Nat.cast_le.mpr hk).trans (hlen d.fit)
  have hx : forward (Tangent.Radii.radius N A θ 0) g X ≠ 0 := by
    intro hy
    have hh : -(1:ℝ) = 0 := congrArg Prod.fst hy
    norm_num at hh
  have hsig := hscale k hk
  have hshift := hcng d hs hsafe hcert hw (hret d hstart hw') h hg hq hk (1,ρ) X hsig hviews
    (hM.trans d.fit.low) h₃ hp (d.trial_request h hg hq ha hb (1,ρ) hk) hx
    (hJoint _ (s.scheduled d.fit d.small hk).bound) hprices (hhigh d hstart hw' X)
  exact d.sweep_coverage hc h hg hq hk hN' hr (hrange d.fit h hk hl)
    hcloud (hcharge d) (1,ρ) X hsig hshift (hfee h₃ h₂ hH h₁) (hfee' h₂ hH h₁)

end Board
end Gauge
end Critical.Shield.Method.Vary
