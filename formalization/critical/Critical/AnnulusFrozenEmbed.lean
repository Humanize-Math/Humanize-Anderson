import Critical.AnnulusFrozenBook

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenEmbedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance annulusFrozenEmbedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenEmbedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open scoped Classical
abbrev Links (N A θ : ℝ) (k : ℕ) := Marker N A θ k × Marker N A θ k

def prolong (hi : i ≤ k) (p : Marker N A θ i) : Marker N A θ k :=
  (⟨⟨p.1.1.val,p.1.1.isLt.trans_le hi⟩,p.1.2⟩,p.2)

def extendLink (hi : i ≤ k) (p : Links N A θ i) : Links N A θ k :=
  (prolong hi p.1,prolong hi p.2)

theorem prolong_injective (hi : i ≤ k) :
    Function.Injective (prolong (N:=N) (A:=A) (θ:=θ) hi) := by
  rintro ⟨⟨⟨a,ha⟩,x⟩,e⟩ ⟨⟨⟨b,hb⟩,y⟩,f⟩ he
  have hh : a = b := congrArg (fun p => (p.1.1:ℕ)) he
  subst b
  simpa only [prolong,Prod.mk.injEq,Sigma.mk.inj_iff,heq_eq_eq] using he

theorem extendLink_injective (hi : i ≤ k) :
    Function.Injective (extendLink (N:=N) (A:=A) (θ:=θ) hi) :=
  fun _ _ he => Prod.ext (prolong_injective hi (congrArg Prod.fst he))
    (prolong_injective hi (congrArg Prod.snd he))

theorem prefix_links (hi : i ≤ k) :
    (edges (lattice N A θ i) (annulus N θ)).image (extendLink hi) =
      (edges (lattice N A θ k) (annulus N θ)).filter
        (fun p => (p.1.1.1:ℕ) < i) := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨⟨⟨_,x.1.isLt.trans_le hi⟩,x.2⟩,Finset.mem_univ _,rfl⟩,x.1.isLt⟩
  intro hp
  obtain ⟨he,hp⟩ := Finset.mem_filter.mp hp
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp he
  let y : Tangent.Cylindrical.Local.Lattice.Edge (lattice N A θ i) (annulus N θ) := ⟨⟨x.1,hp⟩,x.2⟩
  exact Finset.mem_image.mpr ⟨((y,false),(y,true)),
    Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩,rfl⟩

theorem prolong_place (hi : i ≤ k) (p : Marker N A θ i) (t : UnitTorus) :
    place (prolong hi p) t = place p t := rfl

end Board
end Gauge
end Critical.Shield.Method.Vary
