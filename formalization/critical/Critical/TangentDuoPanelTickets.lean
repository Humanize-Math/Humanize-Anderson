import Critical.TangentDuoPanelOpening
import Critical.TangentDuoSize

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance routePanelPriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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
local instance routePanelPriceSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance routePanelPriceBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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



open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}

/-- The late part of a return.  The indicator for the initial levels and the
common exceptional event are handled separately by the pricing argument. -/
def PanelHistory (i : ℕ) (X : Column) (v : Input) (a H : ℝ)
    (t f n : ℕ) (u₀ c : ℝ) (E : Set (ℕ → Ω)) : Prop :=
  ∀ l, ∀ hl : l ∈ b.faces i, A^(f+2+2*(4*n))*s.grid.t 0 < s.grid.t (l+1) →
    h.FrozenTickets ((Finset.mem_Ico.mp hl).2.trans_le (s.flat_shot b.grid (i+1)).bound)
      f n t u₀ c H 1 ((ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime (i+1))))) E v
      (b.earlierJet (i+1) X v a l)

theorem panel_history_price (setup : SensorSetup W φ m B K u₀)
    (hd : DecisionJets W φ m B) (family : Alarm.Family m)
    (hnorm : Collar.normalized m) (hh : 103 < m.H)
    (hB : 0 < B) (hβ : β ≤ 1/100000000)
    (hθ : 0 < θ) (hχ : 0 < χ) (t f n : ℕ) (hf : 1 ≤ f) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
    {h : s.Room (-A,x,0)} {D₀ : ℝ} (b : FlatBoard h θ D₀),
    |D₀| ≤ A → CommonDecision h → ‖x.2.1‖ ≤ 1 →
    (∀ i ≤ s.grid.firstFace (-β*A), (ν₀).real (h.safe i)ᶜ ≤ Real.exp (-(crudePrice m+2)*A)) →
    (∀ i < b.grid.part.count, 1/(4*A) ≤ |(s.flat_shot b.grid i).denominator h|) →
    ∀ {C H : ℝ} {E : Set (ℕ → Ω)}, Regime C A θ → 0 ≤ H →
      PanelSurvey h (f+2+2*(4*n)) n u₀ χ (frozenExponent q m.H K) E →
      ∀ {X : Column},
      let v := forward (Tangent.Radii.radius A A θ 0) x.2.1 X
      let a := Shot.factor A (Tangent.Radii.radius A A θ 0) x.2.1 X
      ‖v‖ ≤ Real.exp (7*A)*H → shortSize s v ≤ A^9*H →
      ∀ i < b.grid.part.count, (v ≠ 0 → |a| ≤ H ∧
        b.PanelHistory i X v a H (t+Even.offsetDegree χ A) f n u₀ (frozenExponent q m.H K) E) →
      ∀ p : Ends, Capped ((ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime (i+1))))) 128
        (b.insertionRow i X p) (Board.reserve A H) := by
  let c := frozenExponent q m.H K
  have hc : 0 ≤ c := frozenExponent_nonneg m K
  have hw : FrozenPrepared W φ m B (max 0 c + 26) := by
    obtain ⟨C,_,hp'⟩ := (frozen_window W φ q.setup.pos B zero_lt_one K
      (add_nonneg (le_max_left 0 c) (by norm_num : (0:ℝ) ≤ 26))).choose_spec
      rfl ((le_max_left _ _).trans setup.width) setup.localized family
    exact ⟨1,K,C,zero_le_one,hp'⟩
  rw [max_eq_right hc] at hw
  obtain ⟨ξ,hξ,hedge⟩ := corner_edge W φ m B hd hβ
  filter_upwards [panel_rates W φ m hB setup.localized hw hχ t f n hf,
    panel_opening W φ m hB setup.localized (f+2+2*(4*n)) hθ,
    panel_high W φ m B setup.localized,
    terminal_size W φ m B hnorm (by linarith only [hh]),hedge,
    eventually_ge_atTop (credit m * (16 * coefficient β)),
    eventually_ge_atTop (64*(Reading.pulseCost/β)),
    eventually_ge_atTop ((2*historyExponent m+60+17)/ξ)]
    with A hprice hopen hhigh hsize hedge he hc' hu
  intro s x h D₀ b hD hd' hg hs hden C H E hr hH hsurvey X v a hv hshort i hi hhistory p
  have ha : A ≤ -(-A,x,(0:State)).1 := (neg_neg A).symm.le
  by_cases hv' : v = 0
  · have hn := s.pos
    exact (b.quiet_insertion (X:=X) hv' i p).mono (by unfold Board.reserve;positivity)
  obtain ⟨h₁,h₂⟩ := hhistory hv'
  refine b.panel_jump hd (hd'.jet v) hr hi hH (hsize b hH hg (X:=X) hv h₁ (i+1))
    he hc' hξ hu (hedge b (i+1)) ?_ p
  refine hprice b ((show A/2 ≤ A by linarith only [s.pos]).trans ha) hg hd' hi hH
    hshort (hhigh b hH hg (X:=X) hv h₁ (i+1)) hsurvey ?_
  intro l hl
  rcases le_or_gt (s.grid.t (l+1)) (A^(f+2+2*(4*n))*s.grid.t 0) with ht|ht
  · exact Or.inl ⟨ht,hopen b ha hD hs hden hg (X:=X) hH hv hshort hi hl ht⟩
  exact Or.inr ⟨ht.le,h₂ l hl ht⟩

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

