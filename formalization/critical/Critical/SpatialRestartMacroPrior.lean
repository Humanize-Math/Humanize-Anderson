import Critical.SpatialRestartMacroPrice
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroPriorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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
local instance macroPriorSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroPriorBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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

variable {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] {κ Y : ℝ}
local notation "Z₀" => (ℕ → Ω)


def priorShot (r : s.Shot y) (l : ℕ) (t : ℝ) (p : Ends) (z : Z₀) : Prop :=
  ∀ x : UnitTorus, x = p.1 ∨ x = p.2 →
    h.Vacant z x (A^2*Real.exp t) (2*((h.contact r.bound r.arc).S/16)) (head₁) l

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem prior_meas (r : s.Shot y) (l : ℕ) (t : ℝ) (p : Ends) :
    MeasurableSet {z | priorShot (h:=h) r l t p z} := by
  let f (x : UnitTorus) := {z | h.Vacant z x (A^2*Real.exp t)
    (2*((h.contact r.bound r.arc).S/16)) (head₁) l}
  have he : {z | priorShot (h:=h) r l t p z} = f p.1 ∩ f p.2 := by
    ext z
    constructor
    · exact fun hz => ⟨hz _ (.inl rfl), hz _ (.inr rfl)⟩
    intro hz x hx
    rcases hx with rfl|rfl
    · exact hz.1
    exact hz.2
  rw [he]
  exact (h.vacant_meas _ _ _ _ _).inter (h.vacant_meas _ _ _ _ _)

def priorValue (k : ℕ) (X : Column) (v : Input) (a : ℝ)
    (r : s.Shot y) (hl : l ≤ s.grid.k) (ht : t ∈ s.grid.arc l) (p : Ends) :=
  let f := fun x z => returned (h.contact hl ht) (h.contact r.bound r.arc) z
    (markedSource (h.contact hl ht) x)
  b.earlierRead k X v a r (f p.1) (f p.2)

/-- The screened observable at an earlier time with both input columns returned
along the actual masked path. The earlier heat test alone pays for this part. -/
theorem prior_estimate (q : Plan β) :
    ∃ B₀ D γ : ℝ, 0 ≤ B₀ ∧ 0 < D ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω]
      [Nonempty Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup}
      {θ A B D₀ : ℝ} {w : Input} {s : Gauge W φ m B A} {h : s.Room w} (b : FlatBoard h θ D₀)
      {k l : ℕ} {y : ℝ} (r : s.Shot y) {X : Column} {v : Input} {a c H Y : ℝ},
      b.EarlierSize k X v a H c → ReadySwitch s → 1/β ≤ Real.exp A →
      2 ≤ A → s.grid.firstFace y ≤ l → ∀ (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t → A^2*Real.exp t ≤ 1 → 4*(h.contact r.bound r.arc).S ≤ radiusTime t →
      ∀ p : Ends, ∀ {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ],
      μ ≤ (Seed.product P : Measure (ℕ → Ω)) →
      HeatRows μ (b.earlierMark k X v a r) (h.contact r.bound r.arc).positive Y →
      (∀ᵐ z ∂μ, priorShot (h:=h) r l t p z) →
        Capped μ 128 (b.priorValue k X v a r hl ht p)
          (B₀*A^10*(radiusTime t/(h.contact r.bound r.arc).S)^5*Y/radiusTime t^3 +
            crossFee A c D γ (h.contact r.bound r.arc).S*H) := by
  obtain ⟨D,κ,γ,hD,hκ,hγ,hp⟩ := Room.patched_legs q
  refine ⟨D^2*radialCost hκ,D,γ,mul_nonneg (sq_nonneg _) (radialCost_nn hκ),hD,hγ,?_⟩
  intro Ω _ _ _ P W φ m θ A B D₀ w s h b k l y r X v a c H Y hc hr hβ ha hil hl t ht hs hR hb
    p μ _ hμ hrow hv
  have hh : radiusTime t = (h.contact hl ht).S := by
    change radiusTime t = RealAxis.HeatSymbol.time (-t)
    rw [RealAxis.HeatSymbol.time,neg_neg]
    rfl
  have hf := hp h hil hl r.arc ht ha hs hR (hb.trans_eq hh)
  exact hc.transported r hr hβ hD hκ hγ hμ hrow hR
    (hv.mono fun z hz => hf z p.1 (hz p.1 (.inl rfl)))
    (hv.mono fun z hz => hf z p.2 (hz p.2 (.inr rfl)))


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
