import PaperAlignment.EarlierUniRectBare
import PaperAlignment.EarlierUniScalarEvent
import PaperAlignment.EarlierUniScalarBudget

/-! Simultaneous real moment orders and bounds under any coupling of the physical noise laws. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniRectOrdersUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
set_option Elab.async false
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
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

open Alarm.OffBall Alarm.Selection
local notation "obs" => s.grid.firstFace y
local notation "obsA" => d.point e
local notation "obsR" => Real.exp y
local notation "pairs" => ((ℕ → Ω) × (ℕ → Ω))
variable {σ U γ η δ ξ K₂ D F S H : ℝ} {hσ : 0 < σ}
variable {Λ Λ' : Set (ℕ → Ω)} {Y₀ : (ℕ → Ω) → ℝ}
variable {d} {e} {X : TangentV} {ρ c : ℕ}

local notation "n₀" => (⌊A⌋₊:ℝ)
variable {T : Set (ℕ → Ω)} {r : ℝ}

def RectLp {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    (μ : Measure Z) (r : ℝ) (Y : Z → E) (S : ℝ) :=
  ∀ p ∈ Ioc (0:ℝ) r, MemLp Y (ENNReal.ofReal p) μ ∧
    eLpNorm Y (ENNReal.ofReal p) μ ≤ ENNReal.ofReal S

theorem rect_lp {Z E : Type*} [MeasurableSpace Z] [NormedAddCommGroup E]
    {μ : Measure Z} [IsProbabilityMeasure μ] {Y : Z → E} (hr : r ≤ (ρ:ℝ))
    (h : Bound μ ρ Y S) : RectLp μ r Y S := by
  intro p hp
  have he : ENNReal.ofReal p ≤ ρ := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (hp.2.trans hr)
  have hc := (eLpNorm_le_eLpNorm_of_exponent_le he h.measured).trans h.upper
  exact ⟨⟨h.measured,hc.trans_lt ENNReal.ofReal_lt_top⟩,hc⟩

def RectLpCost (P : ProbabilityMeasure Ω) (r : ℝ) (Y : pairs → ℝ) (S : ℝ) :=
  ∀ (μ : Measure pairs) [IsProbabilityMeasure μ],
    MeasurePreserving Prod.fst μ (Seed.product P : Measure (ℕ → Ω)) →
    MeasurePreserving Prod.snd μ (Seed.product P : Measure (ℕ → Ω)) → RectLp μ r Y S

theorem rect_lp_error {Y : (ℕ → Ω) → ℝ} (hρ : ρ ≠ 0) (hr : r ≤ (ρ:ℝ))
    (h : Bound ν₀ ρ Y S) :
    RectLpCost P r (fun z => Y z.1+Y z.2) (2*S) := by
  intro μ _ hp hq
  rw [two_mul]
  exact rect_lp hr ((h.lift _ hp).add (h.lift _ hq) hρ)

def RectLpBare (d : Board s w N θ M) (e : s.Shot y) (hσ : 0 < σ)
    (r : ℝ) (c : ℕ) (X : TangentV) (T : Set (ℕ → Ω)) (H γ η D K₂ : ℝ) :=
  (∀ (p : PT) {u : ℝ}, 0 ≤ u → u*Real.exp y ≤ dist p.1 p.2 →
    RectLp ν₀ r (T.indicator (d.shortRowEntry hσ (Nat.zero_le (endIndex)) X e.bound e.arc p))
      ((n₀)^c*Real.exp (-(γ*u))*H)) ∧
  (∀ (p : PT) {U : ℝ}, D*Real.exp y ≤ U →
    ∃ Y : pairs → ℝ, RectLp (twins W (testing U p.1)) r Y
      (((n₀)^c*Real.exp (-(η*(U/Real.exp y)))+Real.exp (-K₂*(n₀)))*H) ∧
      ∀ᵐ z ∂twins W (testing U p.1), z.1 ∈ T → z.2 ∈ T →
        let L := d.shortRowEntry hσ (Nat.zero_le (endIndex)) X e.bound e.arc p
        ‖L z.1-L z.2‖ ≤ Y z) ∧
  ∃ E : Set (ℕ → Ω), MeasurableSet E ∧ E ⊆ T ∧ (ν₀).real Eᶜ ≤ (ν₀).real Tᶜ ∧
  ∀ (p : PT) {U : ℝ}, 2*D*Real.exp y ≤ U →
    ∃ Y : pairs → ℝ, RectLpCost P r Y
      (((n₀)^c*Real.exp (-(η/2*(U/Real.exp y)))+Real.exp (-K₂*(n₀)))*H) ∧
      ∀ z ∈ E, ∀ z' ∈ E, rawRead W (testing U p.1) z = rawRead W (testing U p.1) z' →
        let L := d.shortRowEntry hσ (Nat.zero_le (endIndex)) X e.bound e.arc p
        ‖L z-L z'‖ ≤ Y (z,z')

theorem rect_lp_bare (hr : r ≤ (ρ:ℝ)) (hm : MeasurableSet T)
    (hs : T ⊆ d.room.self_of_nhds.safe (s.grid.firstFace y))
    (h : d.UniInitial e hσ ρ c X Tᶜ Tᶜ H γ η D K₂)
    (ht : d.RectBarePair e hσ ρ c X T H η D K₂) :
    d.RectLpBare e hσ r c X T H γ η D K₂ := by
  refine ⟨?_,?_,?_⟩
  · intro p u hu hd
    exact rect_lp hr (((h.1 p hu hd).mono_measure (Measure.restrict_mono hs le_rfl)).indicator hm)
  · intro p U hu
    obtain ⟨Y,hY,hy⟩ := h.2 p hu
    refine ⟨Y,rect_lp hr hY,?_⟩
    filter_upwards [hy] with z hz h₁ h₂
    exact hz (not_not.mpr h₁) (not_not.mpr h₂) (not_not.mpr h₁) (not_not.mpr h₂) (hs h₁) (hs h₂)
  obtain ⟨E,hE,he,hc,ht⟩ := ht
  refine ⟨E,hE,he,hc,?_⟩
  intro p U hu
  obtain ⟨Y,hY,hy⟩ := ht p hu
  refine ⟨Y,?_,hy⟩
  intro μ _ hp hq
  exact rect_lp hr (hY μ hp hq)


end Board
end Gauge
end Critical.Shield.Method.Vary
end