import Critical.TangentThermalFreshSlice
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalFreshCoverFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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

local instance thermalFreshCoverSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance thermalFreshCoverBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
variable {D : ℕ}

structure ThermalRadii (hk : k ≤ endIndex) (i l D : ℕ) (R : ℝ) : Prop where
  grid : Tangent.Radii.window N M + 2*(annulus N θ:ℝ)+1 ≤ A^D/2/2
  width : ∀ b ≤ l, ∀ a : Fin k, b ≤ level s N θ a →
    let c := (h₀).channels b (Fin.last b)
    c.ε*c.φ.radius ≤ A^D/2/2/lattice N A θ k a
  span : ∀ a : Fin k, i ≤ (a:ℕ) →
    R ≤ A^D/2/lattice N A θ k a

theorem heat_miss_raw (hk : k ≤ endIndex) (X : TangentV)
    (hg : d.ThermalRadii hk i l D R) (x t : UnitTorus) {p : Links N A θ k}
    (hp : p ∈ d.batch hk i) (hmiss : hits D x t p = 0) :
    ∀ᵐ z ∂ν₀, ∀ b ≤ l, ∀ y, dist y x ≤ R →
      (h₀).bareSpot (π₀) b ((d.motion hk X).perturb.term t p z) y = 0 := by
  let V := (d.motion hk X).perturb
  let B := (d.pairs hk).stencil (endLevel)
  let Y := (d.motion hk X).measures
  obtain ⟨hp',hi⟩ := Finset.mem_filter.mp hp
  have he : A^D/lattice N A θ k p.1.1.1 ≤ dist x (place p.1 t) := by
    by_contra! h
    simp only [hits,if_pos h,one_ne_zero] at hmiss
  filter_upwards [(Y.realize W B).identity p.1 t] with z hz
  intro b hb y hy
  let c := (h₀).channels b (Fin.last b)
  have hm : p ∉ Lattice.hits (lattice N A θ k) (annulus N θ) y t (A^D/2) := by
    intro hu
    have hu' := (Finset.mem_filter.mp hu).2
    have h₁ := dist_triangle x y (place p.1 t)
    rw [dist_comm x y] at h₁
    have hr := (he.trans h₁).trans_lt (add_lt_add_of_le_of_lt (hy.trans (hg.span p.1.1.1 hi)) hu')
    rw [← add_div,add_halves] at hr
    exact (lt_irrefl _ hr)
  obtain ⟨hf,hu⟩ := Lattice.far (level:=fun a => level s N θ a)
    (d.grids hk) (endLevel) b c y t hg.grid (hg.width b hb) p hp' hm
  let g : c.signal →ₗ[ℝ] ℝ :=
    {toFun := fun u => u.val y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
  let T := c.lift.comp ((π₀) b)
  have hh : g (T (V.h t p.2)) = 0 := hf
  have hv : g (T (V.primitive t p.1 z)) = 0 := by
    change g (T ((Y.realize W B).U p.1 t z)) = 0
    rw [hz]
    exact hu _
  change g (T (V.term t p z)) = 0
  simp only [Motion.term,map_smul,map_sub,hh,hv,smul_zero,sub_zero]

theorem heat_miss (hk : k ≤ endIndex) (X : TangentV)
    (hg : d.ThermalRadii hk i l D R) (x : UnitTorus) {p : Links N A θ k}
    (hp : p ∈ d.batch hk i) :
    ∀ᵐ z ∂ν₀, ∀ᵐ t ∂(volume : Measure UnitTorus), hits D x t p = 0 →
      ∀ b ≤ l, ∀ y, dist y x ≤ R →
      (h₀).bareSpot (π₀) b ((d.motion hk X).perturb.term t p z) y = 0 := by
  letI : MeasurableSpace (D₀) := borel _
  letI : BorelSpace (D₀) := ⟨rfl⟩
  let V := (d.motion hk X).perturb
  let T (a : (ℕ → Ω) × UnitTorus) := V.term a.2 p a.1
  let U := {u : D₀ | ∀ b ≤ l, ∀ y, dist y x ≤ R →
    (h₀).bareSpot (π₀) b u y = 0}
  have hh : Measurable T :=
    (Even.Pieces.measured_term W (d.motion hk X).measures
      ((d.pairs hk).stencil (endLevel)) p).measurable
  have hm : MeasurableSet {a : (ℕ → Ω) × UnitTorus |
      hits D x a.2 p = 0 → T a ∈ U} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_eq_fun ((hits_meas D x p).comp measurable_snd)
      measurable_const).compl.union ((d.guard_closed x l R).measurableSet.preimage hh)
  refine (Measure.ae_ae_comm (p:=fun z t => hits D x t p = 0 → T (z,t) ∈ U) hm).mpr ?_
  filter_upwards with t
  by_cases he : hits D x t p = 0
  · exact (d.heat_miss_raw hk X hg x t hp he).mono fun _ hz _ => hz
  · exact .of_forall fun _ h => (he h).elim


theorem spot_remainder (hk : k ≤ endIndex) (X : TangentV) (hi : i ≤ k)
    (hg : d.ThermalRadii hk i l D R) (x : UnitTorus) :
    ∀ᵐ z ∂ν₀, ∀ b ≤ l, ∀ y, dist y x ≤ R →
      (h₀).bareSpot (π₀) b (d.heatRemainder hk hi X D x z) y = 0 := by
  have ht := (ae_ball_iff (d.batch hk i).countable_toSet).mpr
    (fun p hp => d.heat_miss hk X hg x hp)
  filter_upwards [d.heat_remainder hk hi X D x,ht] with z hz ht'
  intro b hb y hy
  let c := (h₀).channels b (Fin.last b)
  let T := c.signal.subtypeL.comp (c.lift.comp ((π₀) b))
  let V : D₀ →L[ℝ] ℝ := (ContinuousMap.evalCLM ℝ y).comp T
  exact hz V fun p hp => (ht' p hp).mono fun _ hv he => hv he b hb y hy

end Board
end Gauge
end Critical.Shield.Method.Vary
