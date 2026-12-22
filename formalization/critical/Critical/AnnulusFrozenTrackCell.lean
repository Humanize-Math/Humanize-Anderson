import Critical.AnnulusFrozenInfluence
import Critical.AnnulusFrozenItem
import Critical.AnnulusBallScan

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenTrackCellFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance annulusFrozenTrackCellSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenTrackCellBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

variable {D : ℕ}
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
local notation "range₀" => m.dependency*(⌊A⌋₊:ℝ)*Real.sqrt (t₀)

/-- Geometry for a group of new perturbations. The probe radius and the
mollifier radius each have their own share of the enlarged grid cell. -/
structure GuardRadii (hk : k ≤ endIndex) (i l D : ℕ) : Prop where
  grid : Tangent.Radii.window N M + 2*(annulus N θ:ℝ)+1 ≤ A^D/2/2
  width : ∀ b ≤ l, ∀ a : Fin k, b ≤ level s N θ a →
    let c := (h₀).channels b (Fin.last b)
    c.ε*c.φ.radius ≤ A^D/2/2/lattice N A θ k a
  span : ∀ a : Fin k, i ≤ (a:ℕ) →
    m.dependency*(⌊A⌋₊:ℝ)*Real.sqrt (s.grid.t (l+1)) ≤ A^D/2/lattice N A θ k a

theorem missed_shift (hk : k ≤ endIndex) (X : TangentV)
    (hg : d.GuardRadii hk i l D) (x t : UnitTorus) {p : Links N A θ k}
    (hp : p ∈ d.batch hk i) (hmiss : hits D x t p = 0) :
    ∀ᵐ z ∂ν₀, ∀ b ≤ l, ∀ y, dist y x ≤ range₀ →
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

end Board
end Gauge
end Critical.Shield.Method.Vary
