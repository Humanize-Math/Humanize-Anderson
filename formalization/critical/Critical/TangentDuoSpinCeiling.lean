import Critical.TangentDuoSpinPairing
import Critical.TangentDuoSpinCosts
import Critical.TangentDuoPanelIdle
import Critical.AnnulusFreeTwinNoise
import Critical.AnnulusEssential

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinCeilingInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1080000
set_option maxRecDepth 3500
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

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}


open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus

open Shot.Backheat Shot.Thermal Room Even Board
local notation "Op" => UnitTorusOperator
variable {c κ : ℝ}


open FreeSum
local notation "last" => s.grid.firstFace (-β*A)
local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
local notation "pairs₀" => FlatTape.pairSet b.grid b.ready h


open Lens.Annular LinearFlow.Meter Even.Pieces
open scoped Classical


local notation "L₁" => annulus A θ
local instance duoSpinCeilingSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinCeilingBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ


local notation "r₁" => b.grid.scale i
local notation "q₁" => s.flat_shot b.grid i


local notation "S₁" => Real.exp (-256*((historyExponent m+62)*A))
local notation "M₀" => Real.exp ((historyExponent m+18)*A)

variable {j : ℕ} {Y : ℝ}

private theorem terminal_row_idle (i : ℕ) (X : Column) (t : UnitTorus)
    (hv : forward (r₀) w.2.1.2.1 X = 0) : b.terminalReading i X t =ᵐ[ν₀] 0 := by
  let r := s.flat_shot b.grid i
  let U := b.terminalValue i X (b.terminalWalk X i) ((level) i)
  have h₀ : r.blockRow h (r₀) X U =ᵐ[ν₀] 0 := by
    filter_upwards [b.quiet_response hv i ((level) i)] with z hz
    have hzero : Shot.insertion (h.contact r.bound r.arc) z 0 = 0 := by
      ext1 f
      change kineticJet (0:State) (Shot.lift (h.contact r.bound r.arc) z f) = 0
      have hh := kineticJet_bound (0:State) (Shot.lift (h.contact r.bound r.arc) z f)
      have hv₀ : Trajectory.Body.kinetic (0:State) = 0 := rfl
      rw [hv₀,norm_zero,mul_zero,zero_mul] at hh
      exact norm_le_zero_iff.mp hh
    change r.blockRow h (r₀) X (b.terminalValue i X (b.terminalWalk X i) ((level) i)) z = 0
    rw [b.full_row i X r z,hv]
    simp [earlierMark,earlierJet,Room.correctedJet,Shot.sandwich,hzero,hz]
  have hmean : ∫ z, r.blockRow h (r₀) X U z ∂ν₀ = 0 := by
    rw [integral_congr_ae h₀]
    simp
  filter_upwards [h₀] with z he
  change r.cubeIntegral h (b.grid.scale i) (D₀*Real.log A) (r.blockRow h (r₀) X U z -
    ∫ c, r.blockRow h (r₀) X U c ∂ν₀) t = 0
  rw [he,hmean]
  simp [Shot.cubeIntegral,Shot.cubeEntry,physicalHeatSmoothedKernel]

theorem spin_value_cap (hj : j < endIndex) (X : Column) (t : UnitTorus) (i : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)) :
    ∀ᵐ z ∂ν₀, |b.spinValue hj X t i z| ≤ 2*Real.exp (10*A) ∧
      ‖b.spinGradient hj X t i z‖ ≤ Turn.stop*(2*Real.exp (10*A)) := by
  let S := (((pairs₀) (j+1))).stencil (last)
  let a := (b.terminalMotion (j+1) X).measures
  let u : FreeSum.Step (L₁) := fun _ => (false,⟨0,b.ready.annulus⟩)
  let p := b.spinEdge hj i u
  have hp : p ∈ S.active := by
    change p ∈ ((pairs₀) (j+1)).active
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨⟨⟨j,hj⟩,i,u⟩,Finset.mem_univ _,rfl⟩,Nat.lt_succ_self _⟩
  have hm : ∀ᵐ z ∂ν₀, |b.spinValue hj X t i z| ≤ 2*Real.exp (10*A) := by
    filter_upwards [(a.realize W S).local_test (b.spinTag hj i) t] with z hz
    change |(a.realize W S).Y (b.spinTag hj i) t z| ≤ _
    rw [hz,two_mul]
    exact a.bound_F W S _ _ _
  obtain ⟨b,hr,hi,_⟩ := a.single W S t p hp
  exact hm.and (b.primitive_essential hr hi (by positivity) hm)

theorem spin_value_cap_scaled (hj : j < endIndex) (t : UnitTorus) (i : FreeSum.Cell (b.grid.cells ⟨j,hj⟩))
    (hh : 0 ≤ H) (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H) :
    ∀ᵐ z ∂ν₀, |(Shot.factor A (r₀) w.2.1.2.1 X)*b.spinValue hj X t i z| ≤ 2*Real.exp (10*A)*(Real.exp (13*A)*H) ∧
      ‖(Shot.factor A (r₀) w.2.1.2.1 X) • b.spinGradient hj X t i z‖ ≤ Turn.stop*(2*Real.exp (10*A)*(Real.exp (13*A)*H)) := by
  have ht := Turn.stop_nonneg
  by_cases hx : forward (r₀) w.2.1.2.1 X = 0
  · have hb : b.terminalReading j X (tile t i) =ᵐ[(ν₀).restrict (h.safe ((level) j))] 0 := ae_restrict_of_ae (s:=h.safe ((level) j)) (b.terminal_row_idle j X (tile t i) hx)
    have hzero : Bound ((ν₀).restrict (h.safe ((level) j))) 128 (b.terminalReading j X (tile t i)) 0 := by
      exact ⟨le_rfl, aestronglyMeasurable_const.congr hb.symm, by
        rw [eLpNorm_congr_ae hb]
        simp⟩
    have hy := b.spin_extreme hj X t i (b.spin_unscaled _ hzero)
    rw [zero_add] at hy
    have hp := b.spin_primitive hj X t i hy
    rw [mul_zero] at hp
    filter_upwards [hy.vanish,hp.vanish] with z hz hu
    change (Shot.factor A (r₀) w.2.1.2.1 X)*b.spinValue hj X t i z = 0 at hz
    change ‖(Shot.factor A (r₀) w.2.1.2.1 X) • b.spinGradient hj X t i z‖ = 0 at hu
    rw [hu,hz,abs_zero]
    exact ⟨by positivity,by positivity⟩
  have hf : (Shot.factor A (r₀) w.2.1.2.1 X) ≤ Real.exp (13*A)*H := (balancing_norm s.pos.le hx).trans hv
  have hp := Shot.factor_pos A (r₀) w.2.1.2.1 X
  filter_upwards [b.spin_value_cap hj X t i] with z hz
  rw [abs_mul,abs_of_pos hp,norm_smul,Real.norm_of_nonneg hp.le]
  constructor
  · rw [mul_comm (Shot.factor A (r₀) w.2.1.2.1 X)]
    exact mul_le_mul hz.1 hf hp.le (by positivity)
  rw [mul_comm (Shot.factor A (r₀) w.2.1.2.1 X),←mul_assoc]
  exact mul_le_mul hz.2 hf hp.le (by positivity)

theorem spin_total_256 (hj : j < endIndex) [NeZero (b.grid.cells ⟨j,hj⟩)]
    (t : UnitTorus) (hn : 64 ≤ A) (hl : 400 ≤ Real.log A)
    (hh : 0 ≤ H) (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hg : 0 < g) (hx : 1 ≤ g*A) (hd : g/4 ≤ |b.spinDen j|)
    (h₁ : normal256 ≤ A) (h₂ : Turn.stop ≤ A) :
    Even.Bound (ν₀) 256 (b.spinTotal hj X t) (Real.exp (36*A)*H) := by
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have he : (b.spinTotal hj X t) = whirl (b.ready.cells ⟨j,hj⟩)
      (fun i z => c*b.spinValue hj X t i z) (b.spinNoise hj t) (b.spinBasis hj t)
      (fun i z => c • b.spinGradient hj X t i z) (b.spinDen j) :=
    rfl
  have hp : (0:ℝ) < b.grid.cells ⟨j,hj⟩ := by exact_mod_cast NeZero.pos (b.grid.cells ⟨j,hj⟩)
  have ht := Turn.stop_nonneg
  have hnorm (i : FreeSum.Cell (b.grid.cells ⟨j,hj⟩)) : ‖b.spinBasis hj t i‖ = 1 :=
    test_one ((last)) (FreeSum.tile t i) (inv_pos.mpr hp)
  rw [he]
  refine Even.Bound.mono ?_ (cost_total hn le_rfl hh hg hx hd h₁ h₂ (b.spin_order_high hj hl))
  refine whirl_large (b.ready.cells ⟨j,hj⟩) _ _ _ _ b.ready.annulus
    (fun i => (hnorm i).le) (by positivity) (by positivity) ?_
    (fun i => (b.spin_projected_mem hj X t i).1) (fun i => b.spin_value_cap_scaled hj t i hh hv)
    (fun i => scalar_256 W _ (hnorm i))
  intro i
  let S := ((pairs₀) (j+1)).stencil ((last))
  let a := (b.terminalMotion (j+1) X).measures
  exact measurable_const.mul (((a.realize W S).tested (b.spinTag hj i)).comp
    (measurable_const.prodMk measurable_id))

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
