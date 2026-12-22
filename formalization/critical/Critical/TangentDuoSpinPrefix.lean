import Critical.TangentDuoSpinAlarms
import Critical.SpatialRestartReadPair
import Critical.SpatialRestartMacroAperture


noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance spinReadEdgeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 260000

open Metric Channel Even.Pieces
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  [StandardBorelSpace Ω] [Nonempty Ω]
  {n : ℕ}

namespace Lattice
variable {K L : ℕ} {A R ρ r : ℝ} {m : Fin K → ℕ} {x : UnitTorus}

open scoped Classical

theorem spin_saved_edge {ℓ : ℕ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))}
    (hq : SharedPrefix W ℓ (closedBall x ρ) μ) (h : Prepared m L A R)
    {a : Fin (n+1) → Channel} (v : Raw.Readings a UnitTorus (Tag m L) A)
    (level : Fin K → ℕ) (den : Fin K → ℝ)
    (hd : ∀ i, Real.exp (-(4*A)) ≤ |den i|)
    (t : UnitTorus) (p : Tag m L × Tag m L) (hp : p ∈ edges m L)
    (hl : level p.1.1.1 ≤ ℓ)
    (ha : R+2*L+1 ≤ r) (ht : dist x (place p.1 t) + r/m p.1.1.1 ≤ ρ) :
    let V := v.motion W ((h.pairs level den hd).stencil n)
    ∀ᵐ z ∂μ, V.term t p z.1 = V.term t p z.2 := by
  obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hp
  have hm := h.positive e.1
  have hu : dist (place (e,false) t) (place (e,true) t) ≤ 2*(L:ℝ)/m e.1 :=
    move_upper (by exact_mod_cast hm) (h.cells e.1) _ _
  change dist x (place (e,false) t) + r/m e.1 ≤ ρ at ht
  apply Raw.Readings.saved_term hq
  · intro u
    refine ⟨?_,fun a ha => ?_⟩
    · refine Raw.region_slot (x := place (e,false) t) _ (div_pos h.width hm) ?_ _
      intro y hy
      have hh := Metric.mem_ball.mp hy
      change dist y (place (e,false) t) < R/m e.1 at hh
      have he := hh.le.trans (div_le_div_of_nonneg_right
        (show R ≤ r by linarith only [ha,Nat.cast_nonneg (α:=ℝ) L]) hm.le)
      exact Metric.mem_closedBall.mpr (by linarith only [he,ht,dist_triangle_right y x (place (e,false) t)])
    have he := Local.region_later n (level e.1) (place (e,false) t) (div_pos h.width hm)
      (hl.trans_lt ha) u
    rw [coord_apply] at he
    exact he
  refine ⟨?_,fun a ha => ?_⟩
  swap
  · have he := Local.test_later n (place (e,true) t) (m e.1:ℝ)⁻¹ ((Nat.zero_le _).trans_lt ha)
    rw [coord_apply] at he
    exact he
  refine Raw.test_slot (x := place (e,true) t) (S := (m e.1:ℝ)⁻¹) ?_
  intro y hy
  have hh := Metric.mem_ball.mp hy
  change dist y (place (e,true) t) < (m e.1:ℝ)⁻¹/2 at hh
  have hv : (m e.1:ℝ)⁻¹/2 + 2*(L:ℝ)/m e.1 ≤ r/m e.1 := by
    rw [show (m e.1:ℝ)⁻¹/2 = (1/2:ℝ)/m e.1 by ring,←add_div]
    exact div_le_div_of_nonneg_right (by linarith only [ha,h.width]) hm.le
  apply Metric.mem_closedBall.mpr
  linarith only [ht,hh,hu,hv,dist_triangle_right y x (place (e,false) t),
    dist_triangle_right y (place (e,false) t) (place (e,true) t)]

end Lattice
end Critical.Tangent.Cylindrical.Local
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinPrefixInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 380000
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
local instance duoSpinPrefixSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinPrefixBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even


local notation "size" => 15*(D₀*Real.log A)*b.grid.scale i

omit [Nonempty Ω] in
theorem spin_prefix (hi : i < endIndex) (t : UnitTorus) (u : FreeSum.Cell ((b.grid.cells ⟨i,hi⟩)))
    (ha : 16 ≤ Real.exp (β*A)) :
    SharedPrefix W ((level) i) (testing (size) (tile t u))
      (Twin.law (ν₀) (b.spin_local_le hi t u)) := by
  refine ⟨Twin.first _ _,Twin.second _ _,?_⟩
  intro l hl v hv
  have hh : 0 < D₀*Real.log A := by
    have := b.ready.width
    unfold Tangent.Radii.window at this
    linarith
  have hh₀ : (level) i ≤ last := by
    rw [←b.grid.last]
    exact b.terminal_levels hi.le
  let a : Fin b.grid.part.count := ⟨i,hi⟩
  have he : b.grid.scale i * b.grid.cells a < 16/15 := by
    have hs : 16 ≤ Real.exp (-b.grid.atTime i) :=
      ha.trans (Real.exp_le_exp.mpr (by linarith only [(b.grid.interval i).2]))
    have hc : (b.grid.cells a:ℝ) < Real.exp (-b.grid.atTime i)+1 :=
      Nat.ceil_lt_add_one (Real.exp_pos _).le
    rw [FlatGrid.scale,←inv_inv (Real.exp (b.grid.atTime i)),←Real.exp_neg,
      inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [hs,hc]
  have hw : (size) < Tangent.Radii.window A D₀ / b.grid.cells a := by
    rw [lt_div_iff₀ (b.ready.positive a),mul_assoc]
    unfold Tangent.Radii.window
    linarith only [mul_lt_mul_of_pos_left he hh]
  refine ((pairs₀) (i+1)).twin_region W (h.channels (last)) (b.spinTag hi u) t hl
    (hl.trans hh₀) ?_
  have hsub : testing (size) (tile t u) ⊆
      Metric.ball (tile t u) (Tangent.Radii.window A D₀ / b.grid.cells a) :=
    Metric.closedBall_subset_ball hw
  filter_upwards [hv] with y hy hn
  exact hy fun hx => hn (hsub hx)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem spin_prefix_width (_hi : i < endIndex) (hm : 2 ≤ D₀*Real.log A)
    (a : Fin (endIndex)) (ha : a.val < i) :
    let δ := 8*(annulus A θ:ℝ)
    (size)/2 + δ/b.grid.cells a + δ/2/b.grid.cells a ≤ size := by
  let L := (annulus A θ:ℝ)
  have hn := b.grid.fit.positive
  have hh₀ : 0 ≤ A^(θ/2)/2 := by have := zero_lt_one.trans hn; positivity
  have h₁ : L ≤ A^θ/2 :=
    (Nat.floor_le hh₀).trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hn.le (half_le_self b.grid.fit.power.le)) zero_le_two)
  have h₀ : (b.grid.cells a:ℝ)⁻¹ ≤ b.grid.scale a := by
    rw [FlatGrid.scale,←inv_inv (Real.exp (b.grid.atTime a)),←Real.exp_neg]
    exact (inv_le_inv₀ (b.ready.positive a) (Real.exp_pos _)).mpr (Nat.le_ceil _)
  have h₂ : L*(b.grid.cells a:ℝ)⁻¹ ≤ b.grid.scale i :=
    (mul_le_mul (h₁.trans (half_le_self (Real.rpow_nonneg s.pos.le _))) h₀ (by positivity)
      (Real.rpow_nonneg s.pos.le _)).trans
      (((le_div_iff₀ (show 0 < b.grid.scale a from Real.exp_pos _)).mp (b.grid.ratio a.isLt).1).trans
        (Real.exp_le_exp.mpr (b.grid.ordered ha)))
  have hp : 0 < b.grid.scale i := Real.exp_pos _
  have h₃ := mul_le_mul_of_nonneg_right hm hp.le
  intro δ
  rw [div_right_comm δ 2,div_eq_mul_inv _ (b.grid.cells a:ℝ)]
  change ((size)/2 + 8*L*(b.grid.cells a:ℝ)⁻¹ + 8*L*(b.grid.cells a:ℝ)⁻¹/2) ≤ size
  linarith only [h₂,h₃,hp]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
