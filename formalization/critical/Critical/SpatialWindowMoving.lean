import Critical.SpatialWindowSmall
import Critical.SpatialWindowRange

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialWindowMovingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)



local instance spatialWindowMovingSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialWindowMovingBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

variable {D : ℕ}
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {δ : ℝ}
local notation "range₀" => m.dependency*(⌊A⌋₊:ℝ)*Real.sqrt (t₀)



variable {r : ℕ} {a₂ : ℝ}

theorem movingControl
    (h : d.Register J j l (j-r) D 15 (A^(r+13)*H/(σ₀)) a₂ X)
    (hi : i ≤ j+1) (hi' : j-r ≤ i)
    (hs : ShiftBudget A r D δ) (hh : 0 ≤ H) (hv : (σ₀) ≤ Real.exp (13*A)*H)
    (hp : RateProbes s K) (hm : MeasurableSet E)
    (hg : d.GuardRadii h.last i l D) (hb : d.UniformGradient (j+1) hp (stripRate δ) E) :
    Guard (d.frozenPointLaw (j+1)) (fun x => (h₀).frozen_touch l x \ E)
      (d.movingRate h.last X hi l) (Real.exp (δ*A/2)*H) := by
  have hl := (Finset.mem_Ico.mp h.slot).2
  obtain ⟨F,hF,hg',hb',hf⟩ := d.movingRate_meas (X:=X) h.last hi hl hp
  let Y (z) (x) := Eᶜ.indicator (fun z => F z x) z
  have hy : Measurable (Function.uncurry Y) := by
    have hu := hF.indicator (hm.compl.preimage
      (show Measurable (@Prod.fst (ℕ → Ω) UnitTorus) from measurable_fst))
    exact hu
  refine ⟨Y,hy,fun z x => Set.indicator_nonneg (fun _ _ => hg' _ _) z,?_,?_,?_⟩
  · intro z
    obtain ⟨c,hc⟩ := hb' z
    refine ⟨max c 0,fun x => ?_⟩
    by_cases hz : z ∈ Eᶜ
    · exact (Set.indicator_of_mem hz _).trans_le ((hc x).trans (le_max_left _ _))
    exact (Set.indicator_of_not_mem hz _).trans_le (le_max_right _ _)
  · intro x
    have hσ : 0 < (σ₀) := Shot.factor_pos _ _ _ _
    have hn := mul_nonneg hσ.le (strip_nn (stripRate δ) A)
    obtain ⟨Z,hz,he⟩ := d.hit_envelope h hi' x
    have hu := (hz.mono_measure (show d.frozenPointLaw (j+1) ≤ ν₀ from
      Measure.restrict_le_self)).scale ((σ₀)*strip (stripRate δ) A)
    rw [Real.norm_of_nonneg hn] at hu
    refine (hu.mono (hs hσ hh hv)).major
      ((hy.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) ?_
    filter_upwards [hf,d.movement_ticket h.last X hi (d.between_lt h.last h.slot)
      hp hl hg hb x,ae_restrict_of_ae he] with z hq ht hz'
    change ‖Y z x‖ ≤ ‖((σ₀)*strip (stripRate δ) A) • Z z‖
    rw [_root_.norm_smul,Real.norm_of_nonneg hn]
    by_cases hu : z ∈ Eᶜ
    · change ‖Eᶜ.indicator (fun z => F z x) z‖ ≤ _
      rw [Set.indicator_of_mem hu,hq]
      exact (ht hu).trans (mul_le_mul_of_nonneg_left hz' hn)
    dsimp only [Y]
    rw [Set.indicator_of_not_mem hu,norm_zero]
    exact mul_nonneg hn (norm_nonneg _)
  filter_upwards [hf] with z hz
  intro x hx
  dsimp only [Y]
  rw [Set.indicator_of_mem (show z ∈ Eᶜ from hx.2),hz]

end Board
end Gauge
end Critical.Shield.Method.Vary
