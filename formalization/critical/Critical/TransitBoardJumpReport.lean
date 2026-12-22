import Critical.TransitBoardJumpPrior

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardJumpReportFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
 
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



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance boardJumpReportSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance boardJumpReportBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

variable {μ : Measure (ℕ → Ω)} {κ Y : ℝ}
local notation "Z₀" => (ℕ → Ω)

local notation "η₁" => (1/100000000 : ℝ)
variable {D ε : ℝ} {n o l₀ : ℕ} {g δ : ℝ}
variable {b} [IsFiniteMeasure μ]


theorem end_aligned_report (q : Plan β) (c : ℝ) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ᶠ A in atTop,
    ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
      [Nonempty Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup}
      {θ B D₀ : ℝ} {w : Input} {s : Gauge W φ m B A} {h : s.Room w} (b : FlatBoard h θ D₀)
      {k l n : ℕ} {X : Column} {v : Input} {a N H ε t D : ℝ},
      0 ≤ H → b.EarlierSize k X v a H c → b.AlignedReadings k X v a N H ε (t-1) D →
      ReadySwitch s → ∀ (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t → A^2*Real.exp t ≤ 1 →
      s.terminalCut ≤ l → s.terminalCut < s.grid.k → t = -β*A → b.Spaced (t-1) D n s.terminalCut →
      ∀ {S : Set (ℕ → Ω)}, MeasurableSet S → S ⊆ h.safe l →
      (∀ z ∈ S, EndDensity h n (panelPower n) z) →
      ∀ {Y : ℝ} (p : Ends),
      (∀ i, i < l → 4*s.grid.t (i+1) ≤ radiusTime t →
        radiusTime t ≤ A^(panelPower n)*s.grid.t (i+1) →
        Capped ((Seed.product P : Measure (ℕ → Ω)).restrict S) 16 (changeJet (h.contact hl ht)
          (b.earlierJet k X v a i) (b.earlierJet k X v a l) p) (Y/radiusTime t^3)) →
      Capped ((Seed.product P : Measure (ℕ → Ω)).restrict S) 16
        (h.terminalLive hl ht v ((b.terminalMotion k X).response l) a p)
        ((((2*n:ℕ):ℝ)+1)*((B₀*A^10*(A^(panelPower n))^5*(Real.exp (ε*N^((η₁)/2))*H)
          + H + Y)/radiusTime t^3)) := by
  obtain ⟨B₀,U,γ,h₀,_,hγ,he⟩ := prior_estimate q
  refine ⟨B₀,h₀,?_⟩
  filter_upwards [cross_small hγ c U,Real.tendsto_exp_atTop.eventually
    (eventually_ge_atTop (1/β)),eventually_ge_atTop (2:ℝ)] with A hc hb ha
  intro Ω _ _ _ P W φ m θ B D₀ w s h b k l n X v a N H ε t D hH hV hP hr hl ht
    hs hR ho hk ht₀ hI S hS hsafe hcloud Y p hchange
  refine b.end_aligned_limit hS hl ht ho hk ht₀ hI hcloud p ?_ hchange
  intro i hi hread hu hv r E
  have hh : i+1 < s.grid.k := (Nat.succ_le_of_lt hi).trans_lt hk
  have heq : s.grid.firstFace (s.grid.logPoint (i+1)) = i := first_full s hh
  have hil : s.grid.firstFace (s.grid.logPoint (i+1)) ≤ l := heq.trans_le (hi.le.trans ho)
  have hprior : 4*(h.contact r.bound r.arc).S ≤ radiusTime t := by
    rw [panel_time hh]
    exact hu
  have hrow := (hP i hh hread).mono (Measure.restrict_mono
    ((show E ⊆ S from inter_subset_left).trans (hsafe.trans (Shot.later_safe h hil))) le_rfl)
  have hE := hS.inter (prior_meas (h:=h) r l t p)
  refine (he b r hV hr hb ha hil hl ht hs hR hprior p Measure.restrict_le_self hrow
    ((ae_restrict_mem hE).mono fun _ hz => hz.2)).mono ?_
  have htime : radiusTime t ≤ radiusTime t := le_rfl
  have hu' : radiusTime t ≤ 1 := by
    have hp := h.observation_time hl ht
    change RealAxis.HeatSymbol.time (-t) ≤ 1 at hp
    rw [RealAxis.HeatSymbol.time,neg_neg] at hp
    exact hp
  have hi' : (h.contact r.bound r.arc).S⁻¹ ≤ Real.exp A^6 := by
    change (RealAxis.HeatSymbol.time (-(s.grid.logPoint (i+1))))⁻¹ ≤ _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    exact (hr.2.2 h r.bound r.arc).start
  have hU := (h.contact r.bound r.arc).positive
  exact prior_cost (Alarm.Mass.pos t) hu' hU (hc hU hi') hH hrow.nonneg h₀ s.pos htime
    (by rw [panel_time hh]; exact hv)




end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
