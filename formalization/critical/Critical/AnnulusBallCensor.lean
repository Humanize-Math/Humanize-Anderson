import Critical.AnnulusBallDiscount

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallCensorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "touching" => fun x => Room.touch (h₀) l x \ E

def Visible (s : Gauge W φ m B A) (l a v : ℕ) (u H : ℝ)
    (F : (ℕ → Ω) → UnitTorus → ℝ) :=
  Measurable (Function.uncurry F) ∧ (∀ z x,0 ≤ F z x) ∧
  (∀ z,∃ b : ℝ, ∀ x,F z x ≤ b) ∧ ∀ x, PiecesAt s l a v u H (fun z => F z x)

def History (hk : k ≤ endIndex) (X : TangentV) (i l a v : ℕ) (u H : ℝ) (E : Set (ℕ → Ω)) :=
  ∃ F, Visible s l a v u H F ∧ ∀ᵐ z ∂d.pointLaw k,
    z ∉ E → ∀ x, d.recent hk X i l z x ≤ F z x

def Ahead (hk : k ≤ endIndex) (X : TangentV) (hi : i < level s N θ k)
    (l a v : ℕ) (u H : ℝ) (E : Set (ℕ → Ω)) :=
  ∀ x, ∃ F, Measurable F ∧ PiecesAt s l a v u H F ∧ ∀ᵐ z ∂d.pointLaw k,
    z ∉ E → d.oldEntry hk X hi x z ≤ F z

theorem recent_paid (hk : k ≤ endIndex) (hh : 0 ≤ H)
    (hd : (h₀).Discount l a v u) (hp : d.History hk X i l a v u H E) :
    Guard (d.pointLaw k) (touching) (d.recent hk X i l) ((A^(32+v))⁻¹*H) := by
  obtain ⟨F,⟨hF,h₁,h₂,h₃⟩,h₄⟩ := hp
  have he : Guard (d.pointLaw k) ((h₀).touch l) F ((A^(32+v))⁻¹*H) := by
    refine Guard.paid ((h₀).touch_measurable l) hF h₁ h₂ ?_
    intro x
    have hm : Measurable (fun z => F z x) := hF.comp (measurable_id.prodMk measurable_const)
    exact (hd hh hm (h₃ x) x).mono_measure Measure.restrict_le_self
  obtain ⟨Y,hY,hy,hb,hc,hm⟩ := he
  refine ⟨Y,hY,hy,hb,hc,?_⟩
  filter_upwards [h₄,hm] with z hz hz'
  exact fun x hx => (hz hx.2 x).trans (hz' x hx.1)

theorem old_paid (hk : k ≤ endIndex) (hi : i < level s N θ k) (hh : 0 ≤ H)
    (hd : (h₀).Discount l a v u) (hp : d.Ahead hk X hi l a v u H E)
    (hm : MeasurableSet E) (x : UnitTorus) (y : PT) :
    Bound ((d.pointLaw k).restrict ((touching) x)) 128 (d.oldEntry hk X hi y) ((A^(32+v))⁻¹*H) := by
  obtain ⟨F,hF,h₁,h₂⟩ := hp y
  have he := (hd hh hF h₁ x).mono_measure (Measure.restrict_le_self (s:=(touching) x)
    |>.trans (show d.pointLaw k ≤ ν₀ from Measure.restrict_le_self))
  have hs : MeasurableSet ((touching) x) := ((h₀).touch_section l x).diff hm
  refine he.major (d.old_meas hk X hi y).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_of_ae h₂,ae_restrict_mem hs] with z hz hz'
  have hn : 0 ≤ d.oldEntry hk X hi y z :=
    mul_nonneg (mul_nonneg (Shot.factor_pos _ _ _ _).le (pow_nonneg (s.grid.pos _).le _))
      (norm_nonneg _)
  rw [indicator_of_mem hz'.1,Real.norm_of_nonneg hn]
  exact (hz hz'.2).trans (le_abs_self _)

theorem area_paid (hk : k ≤ endIndex) (hi : i < level s N θ k) (hh : 0 ≤ H)
    (hd : (h₀).Discount l a v u) (hp : d.Ahead hk X hi l a v u H E)
    (hm : MeasurableSet E) (hR : t₀ ≤ A^o*s.grid.t (i+1)) :
    Guard (d.pointLaw k) (touching) (d.passage hk X hi l) (A^(12+o*3)*((A^(32+v))⁻¹*H)) := by
  letI : IsFiniteMeasure (d.pointLaw k) := by unfold pointLaw; infer_instance
  have hs : MeasurableSet {z : (ℕ → Ω) × UnitTorus | z.1 ∈ (touching) z.2} :=
    ((h₀).touch_measurable l).diff (hm.preimage measurable_fst)
  refine Guard.paid hs (d.passage_meas hk X hi l) (d.passage_nonneg hk X hi l)
    (d.passage_bounded hk X hi l) ?_
  intro x
  exact (d.passage_moment hk hi hR x (by decide : (64:ℕ) ≠ 0)
    (d.old_paid hk hi hh hd hp hm x)).indicator (((h₀).touch_section l x).diff hm)

end Board
end Gauge
end Critical.Shield.Method.Vary

