import Critical.SpatialRestartCovering

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartGuardedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartGuardedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartGuardedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

attribute [local fun_prop] continuous_physicalHeatVector
variable {S : Set (PT)} {p : ℕ}

theorem mixed_meas (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) :
    AEStronglyMeasurable (d.current hk (hi.trans hk) X) (d.pointLaw k) := by
  let p := s.scheduled d.fit d.small hk
  let Y := d.U (hi.trans hk) X (level s N θ k)
  have hu : MemLp Y ((128:ℕ):ℝ≥0∞) ((ν₀).restrict ((h₀).safe (level s N θ k))) := by
    rw [show ((128:ℕ):ℝ≥0∞) = 128 by norm_num]
    exact d.U_mem (hi.trans hk) X p.bound
  exact (p.blockRow_mem (h₀) (a:=(r₀)) (X:=X) d.room (by decide : (128:ℕ) ≠ 0) hu).1

def oldSize (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (z : ℕ → Ω) (t : PT) :=
  ‖Reading.report (d.site hk).positive (d.current hk (hi.trans hk) X z) t‖ /
    scaling w A (r₀) X

def guarded (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (E : Set (ℕ → Ω)) (S : Set (PT))
    (z : ℕ → Ω) (t : PT) :=
  (E ×ˢ S).indicator (Function.uncurry (d.oldSize hk hi X)) (z,t)

theorem guarded_nonneg (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV)
    (E : Set (ℕ → Ω)) (S : Set (PT)) (z : ℕ → Ω) (t : PT) :
    0 ≤ d.guarded hk hi X E S z t := by
  have hs := Shot.factor_pos A (r₀) w.2.1.2.1 X
  exact Set.indicator_nonneg (fun _ _ => div_nonneg (norm_nonneg _) hs.le) _

theorem guarded_joint (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV)
    (he : MeasurableSet E) (hs : E ⊆ (h₀).safe (level s N θ k)) (hS : MeasurableSet S)
    (hB : 0 ≤ H) (h : ∀ t ∈ S, Capped ((ν₀).restrict E) p
      (fun z => d.oldSize hk hi X z t) H) :
    Shot.JointEstimate ν₀ p (d.guarded hk hi X E S) H := by
  let T := d.current hk (hi.trans hk) X
  let f (z : Op × (PT)) :=
    ‖Reading.report (d.site hk).positive z.1 z.2‖ / scaling w A (r₀) X
  have hf : Continuous f := by
    unfold f Reading.report physicalHeatSmoothedKernel
    fun_prop
  have hm : AEStronglyMeasurable T ((ν₀).restrict E) :=
    (d.mixed_meas hk hi X).mono_measure (Measure.restrict_mono hs le_rfl)
  constructor
  · intro ν hν
    have hu := ((aestronglyMeasurable_indicator_iff he).mpr hm).comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_fst (ν:=ν))
    have ht := (hf.comp_aestronglyMeasurable
      (hu.prodMk measurable_snd.aestronglyMeasurable)).indicator (he.prod hS)
    refine ht.congr (.of_forall fun z => ?_)
    by_cases hz : z ∈ E ×ˢ S
    · simp only [Set.indicator_of_mem hz,Function.uncurry,guarded,Prod.mk.eta,
        Function.comp_apply,Set.indicator_of_mem hz.1]
      all_goals rfl
    simp only [Function.uncurry,guarded,Prod.mk.eta,Set.indicator,hz,if_false]
  intro t
  by_cases ht : t ∈ S
  · have hh := hf.comp_aestronglyMeasurable
      (hm.prodMk (aestronglyMeasurable_const (b:=t)))
    have hh' := ((h t ht).bound hh).indicator he
    convert hh' using 1
    funext z
    by_cases hz : z ∈ E
    · have hzt : (z,t) ∈ E ×ˢ S := ⟨hz,ht⟩
      simp only [guarded,Set.indicator,hzt,hz,if_true,Function.uncurry]
    have hzt : (z,t) ∉ E ×ˢ S := fun h => hz h.1
    simp only [guarded,Set.indicator,hzt,hz,if_false]
  simp only [guarded,Set.indicator,Set.mem_prod,ht,and_false,if_false]
  exact (Bound.zero (H:=ℝ) (μ:=ν₀) (p:=p)).mono hB


end Board
end Gauge
end Critical.Shield.Method.Vary
