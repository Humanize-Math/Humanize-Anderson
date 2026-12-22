import Critical.TransitSparseBoard
import Critical.TransitArcVisitSparse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcVisitBoardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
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



variable {b : ℝ} {a : Plan b} {r : Method a.setup} {t : Gauge W φ r B A}
  {k n : ℕ} {X : TangentV}
local notation "last" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "rad" => Tangent.Radii.radius N A θ

theorem sparse_to_fixed (hr : Regime C N θ) (hk : k ≤ endIndex) (he : s.PadPrefix t)
    (hb : b ≤ 1/100000000)
    (hd : Real.exp (A/8)*d.charge hk X + Real.exp (-A/7) ≤ Real.exp (-A/9))
    (ht : Shot.Sparse.FixedReady W φ r B A) (hc : d.SparseTo hk X t R)
    (hw : ∀ᶠ u in 𝓝 w, t.Room u)
    (p : t.Shot y) (hy : -Critical.Budget.a*A ≤ y)
    (hs : t.BeforeShot w y (2*R)) (h : t.Room w)
    (hf : h.Exclusion (t.grid.firstFace y) (crudePrice r)) :
    ∀ {J' R' : ℝ}, t.SiteAlarms J' R' → w ∈ Plate b J' A → y ≤ -b*A →
      t.BeforeShot w y (2*R') → h.LateCells (t.grid.firstFace y) (Real.exp ((12/5)*y)) →
      let v := reverseVelocity (r₀) w.2.1.2.1 X
      p.FixedLocal h (direction v) (Shot.Rate (direction v) A (Real.exp (-A/9)) y) := by
  intro J' R' hT hp hy' hu hl v
  obtain ⟨Γ,I,hΓ,u,hoff,heq⟩ := d.shift h he p hy hr hk X
  have ha := p.sparse_profile h hT hb hw hp hu hy' hl
  have hi : level s N θ k ≤ t.grid.firstFace y := by
    refine (d.level_le (le_refl _) hk hr).trans ?_
    rw [level_end]
    exact he.face (s.endShot d.fit d.small) p hy
  have hx : -A ≤ y := by unfold Critical.Budget.a at hy; linarith only [s.pos,hy]
  refine ht p h hx hy' hp.1 hw ha hi (add_nonneg
    (mul_nonneg (Real.exp_pos _).le (d.charge_nn _ _)) (Real.exp_pos _).le)
    hd u ?_ v _ heq (hc hw h p hy hy' hs hf ha)
  intro l hl'
  apply (hoff _).mpr
  intro i h'
  exact Nat.lt_succ_of_le ((d.level_le hk h'.le hr).trans (Finset.mem_Ico.mp hl').1)


end Board

end Gauge
end Critical.Shield.Method.Vary
