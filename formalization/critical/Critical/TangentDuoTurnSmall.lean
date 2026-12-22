import Critical.TangentDuoTurnRisk

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance turnSmallFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance turnSmallSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance turnSmallBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {v : Input} {U : (ℕ → Ω) → Op}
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

private theorem turn_discount {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsFiniteMeasure μ]
    {f : Z → ℂ} {E : Set Z} {D : ℕ}
    (hn : 2 ≤ A) (hh : 0 ≤ H)
    (hf : Even.Capped μ 256 f (A^D*H))
    (hr : μ.real E ≤ Real.exp (-256*(((D+32:ℕ):ℝ)*Real.log A))) :
    Even.Capped (μ.restrict E) 128 f (A^(-1/5:ℝ)*H/2) := by
  have hp : 0 < A := by linarith only [hn]
  obtain ⟨Y,hY,hy⟩ := hf
  refine ⟨Y,(hY.short E hr).mono (le_trans (le_of_eq ?_) (green_piece_price hn le_rfl hh)),
    ae_restrict_of_ae hy⟩
  rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log hp,pow_add]
  field_simp
  ring

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem turn_small (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B)
    (hp : ∀ᶠ ρ in 𝓝[>] (0:ℝ), m.Localized ρ 1 K)
    (g : Green.Scheme β heatCost) (hC : 0 ≤ C) (o : ℕ)
    (hθ : 0 < θ) (hu : θ ≤ 1/50000) (hβ : β ≤ 1/100000000) :
    ∀ᶠ A in atTop, Room.PlateEntries W φ m B J R C A →
      ∀ {D₀ : ℝ} {w : Input} {s : Gauge W φ m B A} {h : s.Room w} (b : FlatBoard h θ D₀),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      |D₀| ≤ A → (∀ l < s.grid.k, ∀ z, h.mask l z = h.frozenMask l z) →
      (∀ i ≤ s.grid.firstFace (-β*A), (ν₀).real (h.safe i)ᶜ ≤ Real.exp (-(crudePrice m+2)*A)) →
      ‖w.2.1.2.1‖ ≤ 1 →
      ∀ {n : ℕ} {u₀ χ c : ℝ} {E : Set (ℕ → Ω)}, PanelSurvey h (o+2) n u₀ χ c E →
      ∀ {X : Column} {H G : ℝ}, 0 ≤ H → 0 ≤ G → H ≤ A*G →
      ‖forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (7*A)*H →
      shortSize s (forward (Tangent.Radii.radius A A θ 0) w.2.1.2.1 X) ≤ A^9*H →
      ∀ j < b.grid.part.count,
        (∀ i ≤ j, 1/(4*A) ≤ |(s.flat_shot b.grid i).denominator h|) →
        (Real.exp (b.grid.atTime j))^2 ≤ A^o*s.startTime →
        (∀ p : Ends, Even.Capped ((ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime (j+1)))))
          128 (b.turnReport j X p) (A^(1/100:ℝ)*G)) →
        b.TurnPrices j X G g.κ := by
  obtain ⟨D,h₀⟩ := initial_entry_price W φ m hB hp (o+2) hθ hu hβ
  filter_upwards [h₀,turn_risk (J:=J) (R:=R) W φ m B g hC hβ,
    turn_initial_time (W:=W) (φ:=φ) (m:=m) (B:=B) o,early_risk (D+1),
    (Real.tendsto_log_atTop.const_mul_atTop hθ).eventually (eventually_ge_atTop (1:ℝ)),
    eventually_ge_atTop (2:ℝ)] with A h₁ h₂ h₃ h₄ h₅ h₆
  intro hc D₀ w s h b hw hv hD hs ht hm n u₀ χ c E hsurvey X H G hH hG hAG hV hshort j hj hden hlow hfirst
  obtain ⟨hl,hr⟩ := b.front_ratio hj h₅ hu
  have htime := b.turn_low hβ hr hlow
  have ha := b.turn_activated hsurvey hs
    ((s.grid.increasing (Nat.le_succ _) (b.panel_bound hβ (j+1))).trans htime)
  have he := h₂ hc b hw hv (h₃ b hlow) (le_trans (by linarith only [(b.front j).positive]) hl) hr ha
  have hf := h₁ b hw.1 hD ht hm hH hV hshort j hj hden htime
  have hg : A^D*H ≤ A^(D+1)*G := by
    refine (mul_le_mul_of_nonneg_left hAG (pow_nonneg s.pos.le _)).trans_eq ?_
    rw [pow_succ,mul_assoc]
  refine ⟨hfirst,?_⟩
  intro p
  let μ := (ν₀).restrict (h.safe (s.grid.firstFace (b.grid.atTime (j+1))))
  have hμ : μ.real (b.turnFailure j g.κ p) ≤ (ν₀).real (b.turnFailure j g.κ p) :=
    ENNReal.toReal_mono (measure_ne_top _ _) ((show μ ≤ (ν₀) from Measure.restrict_le_self) _)
  have hE := hμ.trans ((he p).trans (h₄ b.grid.fit))
  constructor
  · intro u
    exact (turn_discount h₆ hG ((hf j (Nat.le_succ _) u).mono hg) hE).mono
      (half_le_self (mul_nonneg (Real.rpow_nonneg s.pos.le _) hG))
  · have heq : b.terminalEntry (j+1) X p =
        (fun z => Reading.report (b.corner (j+1)).positive (b.firstMark (j+1) (j+1) X z) p) := by
      funext z
      exact congrArg (fun T => Reading.report (b.front (j+1)).positive T p)
        (b.full_row (j+1) X (s.flat_shot b.grid (j+1)) z)
    rw [heq]
    exact turn_discount h₆ hG ((hf (j+1) le_rfl p).mono hg) hE

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
