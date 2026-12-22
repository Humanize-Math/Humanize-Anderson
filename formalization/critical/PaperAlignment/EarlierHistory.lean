import PaperAlignment.EarlierPaper
import PaperAlignment.EarlierRestart

/-! Simultaneous pointwise restart estimates, including all intervening annular velocities. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3200000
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
variable {θ C : ℝ} {i j k l n f p : ℕ}
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0

local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces



variable {Z K₂ y : ℝ}
local notation "n₀" => (⌊A⌋₊:ℝ)
local notation "idx" => Fin (2*(2*n)+1)
local notation "dep" => largePower θ (chosenPower Z) (2*n)
local notation "which" => candidate θ (chosenPower Z) k
local notation "PT" => UnitTorus × UnitTorus



local notation "depth" => historyDepth θ (chosenPower Z) (2*n)

def FullPoint (D : Set (ℕ → Ω)) {d : Board s w N θ M} {hk : k < endIndex}
    {e : s.Shot y} {X : TangentV} {Z : ℝ} {n : ℕ} {g : LegRule q} {K₂ : ℝ} (t : PointTable (Ω := Ω) (s := s) d hk e X Z n g K₂) : Prop :=
    ∀ᵐ z ∂ν₀, ∀ᵐ z' ∂ν₀, z ∈ d.good → z' ∈ d.good →
    z ∉ D → z' ∉ D →
    z ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
    z' ∈ d.room.self_of_nhds.safe (s.grid.firstFace y) →
    ∀ p : PT, ∃ a : Fin (2*(2*n)+1),
      let i := candidate θ (chosenPower Z) k a
      let hi : i ≤ endIndex := (candidate_le (p := chosenPower Z) (θ := θ) (k := k) a.val).trans hk.le
      let r := A^2*Real.exp y
      let C' := pulsePrice (d.point e).S (d.site hi).S g.L A g.κ
      Real.exp y/(n₀)^(largePower θ (chosenPower Z) (2*n)) ≤ rad i ∧ rad i ≤ Real.exp y/(n₀)^Z ∧
      ∀ v, v = z ∨ v = z' →
        (∀ x, d.ChangeCells i hi X y n x v) ∧
        (∀ u ∈ ({p.1,p.2} : Set UnitTorus),
          d.room.self_of_nhds.Vacant v u (A^2*rad (k+1)) (100*rad i^2) (ind i) (ind (k+1))) ∧
        (∀ l : ℕ, i ≤ l → ∀ hl : l ≤ endIndex,
          Reading.report (d.point e).positive (d.pointRow e hl X v) p =
          d.pointOld e hi X v p - Reading.jump (d.point e) v
            (-(scaling w A (r₀) X) • d.changeSum y hi X v) p +
            ∑ j ∈ Finset.Ico i l, Reading.report (d.point e).positive (d.pointMotion e j X v) p) ∧
        ∀ x : UnitTorus, dist p.1 x ≤ r → dist p.2 x ≤ r →
          ‖d.pointOld e hi X v p‖ ≤ scaling w A (r₀) X *
            (C' * (t.panel a).sum x r g.κ v + t.error v)

theorem full_point {D : Set (ℕ → Ω)} {d : Board s w N θ M} {hk : k < endIndex}
    {e : s.Shot y} {X : TangentV} {Z : ℝ} {n : ℕ} {g : LegRule q} {K₂ : ℝ}
    (t : PointTable (Ω := Ω) (s := s) d hk e X Z n g K₂)
    (ht : PhysicalPoint D t) : FullPoint D t := by
  unfold FullPoint
  unfold PhysicalPoint at ht
  filter_upwards [ht,d.point_entries e X] with z h h₁
  filter_upwards [h,d.point_entries e X] with z' ha h₂ hz hz' hd hd' hs hs' p
  obtain ⟨a,hl,hu,hv⟩ := ha hz hz' hd hd' hs hs' p
  refine ⟨a,hl,hu,?_⟩
  intro v hw
  obtain ⟨hf,hg,hp,he⟩ := hv v hw
  refine ⟨hf,hg,?_,he⟩
  intro l hil hl'
  rcases hw with rfl|rfl
  · rw [h₁ _ l hil hl' p,hp]
  · rw [h₂ _ l hil hl' p,hp]

theorem earlier_history (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (hβ : β ≤ 1/100000000) {H : ℝ} (hH : 0 ≤ H) :
    ∀ᶠ B in atTop, ∀ (q : Plan β) (m : Method q.setup), Family m → 103 < m.H →
      q.δ ≤ β → ∀ R J : ℝ, ∃ n : ℕ, ∀ M K₂ θ Z : ℝ, 30 ≤ Z →
      ∃ g : LegRule q, ∀ᶠ N in atTop, ∀ {A C : ℝ} {s : Gauge W φ m B A} {w : Input}
        (d : Board s w N θ M), Regime C N θ → -w.1 = A → Trajectory.Body.Safe β J A w.2.1 →
        withinCap (s.sample w.2.1) P (R*(s.sample w.2.1).i.variance) (s.sample w.2.1).r.k →
        ∃ D : Set (ℕ → Ω), MeasurableSet D ∧ (ν₀).real D ≤ 2*Real.exp (-H*A) ∧
        ∀ {k : ℕ} (hk : k < Tangent.Radii.count N A θ) (y : ℝ),
        Tangent.Radii.radius N A θ k ≤ Real.exp y → Real.exp y ≤ Tangent.Radii.radius N A θ (k+1) →
        (⌊A⌋₊:ℝ)^(largePower θ (chosenPower Z) (2*n)+2) * Tangent.Radii.radius N A θ 0 ≤ Real.exp y →
        ∀ X : TangentV, ∃ e : s.Shot y, ∃ t : d.PointTable hk e X Z n g K₂, FullPoint D t := by
  filter_upwards [earlier_points W φ hβ hH] with B he
  intro q m hm hh hδ R J
  obtain ⟨n,hc⟩ := he q m hm hh hδ R J
  refine ⟨n,?_⟩
  intro M K₂ θ Z hZ
  obtain ⟨g,hg⟩ := hc M K₂ θ Z hZ
  refine ⟨g,?_⟩
  filter_upwards [hg] with N hn A C s w d hr hw hx hcap
  obtain ⟨D,hD,hp,hq⟩ := hn d hr hw hx hcap
  refine ⟨D,hD,hp,?_⟩
  intro k hk y hl hu hs X
  obtain ⟨e,t,he⟩ := hq hk y hl hu hs X
  exact ⟨e,t,full_point t he⟩

end Board
end Gauge
end Critical.Shield.Method.Vary