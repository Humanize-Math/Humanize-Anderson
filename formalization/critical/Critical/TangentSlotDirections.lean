import Critical.TangentSlotSpread
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotDirectionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 350000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotDirectionSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotDirectionBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

variable {ρ : ℝ}
open Even.Pieces

private theorem swap_windows {α β E : Type} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [SecondCountableTopology E]
    {ν : Measure (α × α)} [IsProbabilityMeasure ν] {σ : Measure β} [IsFiniteMeasure σ]
    {F : α × β → E} {G : Set E} (hf : StronglyMeasurable F) (hc : IsClosed G)
    (h : ∀ t, ∀ᵐ z ∂ν, F (z.1,t) - F (z.2,t) ∈ G) :
    ∀ᵐ z ∂ν, ∀ᵐ t ∂σ, F (z.1,t) - F (z.2,t) ∈ G := by
  letI : MeasurableSpace E := borel _
  letI : BorelSpace E := ⟨rfl⟩
  let J (z : α × α) (t : β) := F (z.1,t) - F (z.2,t) ∈ G
  have hh : Measurable (fun z : (α × α) × β => (z.1.1,z.2)) := by fun_prop
  have hh' : Measurable (fun z : (α × α) × β => (z.1.2,z.2)) := by fun_prop
  have he : MeasurableSet {z : (α × α) × β | J z.1 z.2} :=
    hc.measurableSet.preimage ((hf.measurable.comp hh).sub (hf.measurable.comp hh'))
  exact (Measure.ae_ae_comm (μ:=ν) (ν:=σ) (p:=J) he).mpr (.of_forall h)

theorem local_average_step
    {α E I Ω₁ : Type} [MeasurableSpace Ω₁] {ξ : Measure Ω₁} [IsFiniteMeasure ξ] [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    {μ : Measure α} {ν : Measure (α × α)} [IsProbabilityMeasure ν]
    (h₁ : MeasurePreserving Prod.fst ν μ) (h₂ : MeasurePreserving Prod.snd ν μ)
    (F : Tangent.Motion α Ω₁ I E) (S : Finset (I × I)) (hs : ∀ t, F.active t = S)
    (hu : StronglyMeasurable (fun z : α × Ω₁ => F.raw z.2 z.1))
    (hf : ∀ᵐ z ∂μ, ∀ e ∈ S, Integrable (fun t => F.term t e z) ξ)
    (G : Set E) (hc : IsClosed G)
    (h : ∀ t, ∀ e ∈ S, ∀ᵐ z ∂ν, F.term t e z.1 - F.term t e z.2 ∈ G)
    (T : Set (E →L[ℝ] ℝ)) (ht : ∀ u, u ∈ G ↔ ∀ p ∈ T, p u = 0) :
    ∀ᵐ z ∂ν, F.average ξ z.1 - F.average ξ z.2 ∈ G := by
  have hh : ∀ᵐ z ∂ν, ∀ᵐ t ∂(ξ : Measure Ω₁),
      F.raw t z.1 - F.raw t z.2 ∈ G := by
    refine swap_windows (α:=α) (β:=Ω₁) (E:=E) (ν := ν) (σ := ξ) (F:=fun z => F.raw z.2 z.1) (G:=G) hu hc ?_
    intro t
    filter_upwards [(ae_ball_iff S.countable_toSet).mpr (h t)] with z hz
    refine (ht (F.raw t z.1 - F.raw t z.2)).mpr fun p hp => ?_
    rw [Tangent.Motion.raw,Tangent.Motion.raw,← Finset.sum_sub_distrib,map_sum,hs]
    exact Finset.sum_eq_zero fun e he => (ht _).mp (hz e he) p hp
  filter_upwards [hh,h₁.quasiMeasurePreserving.ae hf,h₂.quasiMeasurePreserving.ae hf]
    with z hz hl hr
  have ha : Integrable (fun t => F.raw t z.1) ξ := by
    simp only [Tangent.Motion.raw,hs]
    exact integrable_finset_sum _ hl
  have hq : Integrable (fun t => F.raw t z.2) ξ := by
    simp only [Tangent.Motion.raw,hs]
    exact integrable_finset_sum _ hr
  refine (ht _).mpr fun p hp => ?_
  rw [Tangent.Motion.average,Tangent.Motion.average,← integral_sub ha hq]
  refine (p.integral_comp_comm (ha.sub hq)).symm.trans ?_
  exact integral_eq_zero_of_ae (hz.mono fun _ hv => (ht _).mp hv p hp)

theorem same_directions (hk : k ≤ endIndex) (X : TangentV)
    (hi : i < s.grid.k) (hw : w ∈ Plate β J A) (nh : (k : ℝ) ≤ A)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A)
    (hn : ∀ a : Fin k, R + A^2/lattice N A θ k a + A^2/2/lattice N A θ k a ≤ ρ)
    (x : UnitTorus) :
    let V := (d.motion hk X).perturb
    ∀ᵐ z ∂twins W (Metric.closedBall x ρ), ∀ b ≤ i, ∀ y, dist y x ≤ R →
      (h₀).bareSpot (π₀) b (V.average volume z.1 - V.average volume z.2) y = 0 := by
  intro V
  let U := Metric.closedBall x ρ
  let G := {u : D₀ | ∀ b ≤ i, ∀ y, dist y x ≤ R → (h₀).bareSpot (π₀) b u y = 0}
  let T (b : ℕ) (y : UnitTorus) :=
    let c := (h₀).channels b (Fin.last b)
    (ContinuousMap.evalCLM ℝ y).comp
      (c.signal.subtypeL.comp (c.lift.comp ((π₀) b)))
  let TS := {p : D₀ →L[ℝ] ℝ | ∃ b ≤ i, ∃ y, dist y x ≤ R ∧ p = T b y}
  have ht : ∀ u, u ∈ G ↔ ∀ p ∈ TS, p u = 0 := by
    intro u
    constructor
    · rintro h _ ⟨b,hb,y,hy,rfl⟩
      exact h b hb y hy
    intro h b hb y hy
    exact h _ ⟨b,hb,y,hy,rfl⟩
  exact local_average_step (ξ := (volume : Measure UnitTorus)) (Twin.first ν₀ (OffBall.rawInfo W U).le)
    (Twin.second ν₀ (OffBall.rawInfo W U).le) V (d.pairs hk).active (fun _ => rfl)
    ((d.motion hk X).measures.measured_raw W ((d.pairs hk).stencil (endLevel)))
    (d.term_integrable hk X) G (d.guard_closed x i R)
    (fun t _ hp => d.same_spots hk X hi hw nh hφ hm hn x t hp) TS ht

end Board
end Gauge
end Critical.Shield.Method.Vary

