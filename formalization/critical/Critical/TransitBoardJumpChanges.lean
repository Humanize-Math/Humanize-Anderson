import Critical.TransitBoardJumpVector

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance boardJumpChangesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance boardJumpChangesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance boardJumpChangesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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


theorem end_aligned_changes (q : Plan β) (m : Method q.setup) (n : ℕ) (ε : ℝ)
    {γ : ℝ} (hγ : 0 < γ) {g : ℝ} (hg : 0 < g) :
    ∀ᶠ A in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
      [Nonempty Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier}
      {θ B D₀ : ℝ} {w : Input} {s : Gauge W φ m B A} {h : s.Room w} (b : FlatBoard h θ D₀)
      {k l o : ℕ} {X : Column} {v : Input} {a N H t D : ℝ},
      1 ≤ N → N ≤ A → 0 ≤ H → b.EarlierSize k X v a H (2*historyExponent m+60) →
      b.AlignedReadings k X v a N H ε (t-1) D →
      ReadySwitch s → ∀ (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l), h.Port hl ht γ →
      l ≤ o → (thermalRange n:ℝ) ≤ D → (∀ j < l, radiusTime t ≤ A^(panelPower n)*s.grid.t (j+1) → b.Spaced (t-1) D n j) →
      (k=0 ∨ (fun i => s.grid.firstFace (b.grid.atTime i)) k ≤ s.grid.firstFace (t-D*Real.log A)) →
      DecisionJets W φ m B → CommonDecision h →
      ∀ {K K' δ C M κ : ℝ} {l₀ : ℕ}, RateProbes s K' → 0 ≤ δ →
      FrozenWindow s (thermalSpan n) n 1 K (heatReserve m) C δ M κ l₀ →
      ∀ {E : Set (ℕ → Ω)}, MeasurableSet E → E ⊆ h.safe l →
      (∀ z ∈ E, Cloud.CompactPast s.grid (fun r => h.mask r z) o n (panelPower n) A) →
      ∀ (p : Ends) i, i < l → 4*s.grid.t (i+1) ≤ radiusTime t →
        radiusTime t ≤ A^(panelPower n)*s.grid.t (i+1) →
        Capped ((Seed.product P : Measure (ℕ → Ω)).restrict E) 16 (changeJet (h.contact hl ht)
          (b.earlierJet k X v a i) (b.earlierJet k X v a l) p)
          ((Real.exp (2*g*A)*H)/radiusTime t^3) := by
  filter_upwards [terminal_lift hg n ε, panel_exp_cost q, panel_gate_costs m (panelPower n)
    hγ (2*historyExponent m+60) hg,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β))]
    with A ha hu hc hβ
  intro Ω _ _ _ P W φ θ B D₀ w s h b k l o X v a N H t D hn hn' hH hE hP hr hl ht
    hp hlo hD hs hk hd hc' K K' δ C M κ l₀ hpr he hF E hm hs' hnear p i hi htime hR
  have h₀ := h.observation_time hl ht
  change RealAxis.HeatSymbol.time (-t) ≤ 1 at h₀
  rw [RealAxis.HeatSymbol.time,neg_neg] at h₀
  have hμ : ((Seed.product P : Measure (ℕ → Ω)).restrict E) ≤
      ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe l)) := Measure.restrict_mono hs' le_rfl
  have hD' : (panelPower n:ℝ) ≤ D := (Nat.cast_le.mpr
    (Nat.le_add_right (panelPower n) (thermalSpan n))).trans hD
  have hi' := end_panel_log hl hi hD' hR (by linarith only [htime,s.grid.pos (i+1)])
  have hk' := hk.imp_right fun h' => h'.trans (s.grid.first_le hi'.1)
  have htpos := Alarm.Mass.pos t
  have hc₀ := hc.2 (Alarm.Mass.pos t) h₀ hH
  refine (hE.end_insertions hc' hd hpr hk' hl ht hi hR (L:=Real.exp (g*A)*H) (by positivity) hm hs' p hp hc.1 ?_).mono
    (hc₀.trans (div_le_self (div_nonneg (mul_nonneg (Real.exp_pos _).le hH)
      (pow_nonneg htpos.le _)) (by norm_num)))
  intro j hj y
  have h₁ := Finset.mem_Ico.mp hj
  have h₂ := hR.trans (mul_le_mul_of_nonneg_left (s.grid.increasing (Nat.succ_le_succ h₁.1)
    (Nat.succ_le_of_lt (h₁.2.trans_le hl))) (pow_nonneg s.pos.le _))
  have hs₀ := hs j h₁.2 h₂
  have h₃ := hu hH (Nat.cast_nonneg s.grid.k) s.grid.count (terminal_reserve m)
  exact (hP.end_vector hE hd (hc'.jet v) hc'.face hr hβ hH hk hl ht hlo h₁.2 h₂ hD hs₀ he
    hF h₃ hμ ((ae_restrict_mem hm).mono fun z hz => panel_depth hc' z (hnear z hz)) y).mono
    (ha hn hn' hH)



end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
