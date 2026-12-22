import Critical.SpatialRestartMacroAperture

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroFilterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance macroFilterSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroFilterBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

theorem terminal_hits (k : ℕ) (X : Column)
    (hi : i < s.grid.k) (hw : A ≤ -w.1)
    {δ : ℝ} (hd : Tangent.Radii.window A D₀+2*annulus A θ+1 ≤ δ/2)
    (hφ : 8*φ.radius ≤ δ) (hm' : 4*m.d.φ.radius ≤ δ)
    (hn : ∀ a : Fin (endIndex), a.val < k → R + δ/b.grid.cells a + δ/2/b.grid.cells a ≤ ρ)
    (x t : UnitTorus) {p : (Ix) × (Ix)} (hp : p ∈ (b.terminalMotion k X).pairs.active) :
    let V := (b.terminalMotion k X).perturb
    ∀ᵐ z ∂twins W (Metric.closedBall x ρ), ∀ l ≤ i, ∀ y, dist y x ≤ R →
      h.bareSpot (π₁) l (V.term t p z.1 - V.term t p z.2) y = 0 := by
  intro V
  have hp' : p ∈ edges b.grid.cells (annulus A θ) := (Finset.mem_filter.mp hp).1
  have hk' : p.1.1.1.val < k := (FlatTape.pair_before b.grid b.ready h k p hp).1
  by_cases he : dist x (place p.1 t) + δ/2/b.grid.cells p.1.1.1 ≤ ρ
  · have hh : ∀ᵐ z ∂twins W (Metric.closedBall x ρ), V.term t p z.1 = V.term t p z.2 :=
      Lattice.same_edge W b.ready (b.terminalMotion k X).measures
        (fun a => (level) a)
        (fun a => (s.flat_shot b.grid a).denominator h)
        (fun a => (s.flat_shot b.grid a).denominator_lower h)
        t p hp' hd he
    filter_upwards [hh] with z hz l hb y hy
    rw [hz,sub_self]
    simp only [Room.bareSpot,map_zero]
    rfl
  let B := (b.terminalMotion k X).pairs.stencil (last)
  let Y := (b.terminalMotion k X).measures
  have far : ∀ᵐ z ∂ν₀, ∀ l ≤ i, ∀ y, dist y x ≤ R →
      h.bareSpot (π₁) l (V.term t p z) y = 0 := by
    filter_upwards [(Y.realize W B).identity p.1 t] with z hz
    intro l hb y hy
    let c := h.channels l (Fin.last l)
    have hm : p ∉ Lattice.hits (b.grid.cells) (annulus A θ) y t (δ) := by
      intro hu
      have hu' := (Finset.mem_filter.mp hu).2
      have h₁ := dist_triangle x y (place p.1 t)
      rw [dist_comm x y] at h₁
      have hh := h₁.trans_lt (add_lt_add_of_le_of_lt hy hu')
      exact he ((add_le_add_right hh.le _).trans (hn p.1.1.1 hk'))
    obtain ⟨hf,hu⟩ := Lattice.far («level»:=fun a => (level) a)
      b.ready (last) l c y t hd
      (b.terminal_channel_at hw hφ hm' (hb.trans hi.le) (Fin.last l)) p hp' hm
    let g : c.signal →ₗ[ℝ] ℝ :=
      {toFun := fun u => u.val y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
    let T := c.lift.comp ((π₁) l)
    have hh : g (T (V.h t p.2)) = 0 := hf
    have hv : g (T (V.primitive t p.1 z)) = 0 := by
      change g (T ((Y.realize W B).U p.1 t z)) = 0
      rw [hz]
      exact hu _
    change g (T (V.term t p z)) = 0
    simp only [Motion.term,map_smul,map_sub,hh,hv,smul_zero,sub_zero]
  filter_upwards [(Twin.first ν₀ (OffBall.rawInfo W (Metric.closedBall x ρ)).le).quasiMeasurePreserving.ae far,
    (Twin.second ν₀ (OffBall.rawInfo W (Metric.closedBall x ρ)).le).quasiMeasurePreserving.ae far] with z h₁ h₂ l hb y hy
  let c := h.channels l (Fin.last l)
  let T := c.signal.subtypeL.comp (c.lift.comp ((π₁) l))
  have heq : T (V.term t p z.1) y = T (V.term t p z.2) y :=
    (h₁ l hb y hy).trans (h₂ l hb y hy).symm
  change T (V.term t p z.1 - V.term t p z.2) y = 0
  rw [map_sub,ContinuousMap.sub_apply,heq,sub_self]


theorem terminal_dir (k : ℕ) (X : Column)
    (hi : i < s.grid.k) (hw : A ≤ -w.1)
    {δ : ℝ} (hd : Tangent.Radii.window A D₀+2*annulus A θ+1 ≤ δ/2)
    (hφ : 8*φ.radius ≤ δ) (hm : 4*m.d.φ.radius ≤ δ)
    (hn : ∀ a : Fin (endIndex), a.val < k → R + δ/b.grid.cells a + δ/2/b.grid.cells a ≤ ρ)
    (x : UnitTorus) :
    let V := (b.terminalMotion k X).perturb
    ∀ᵐ z ∂twins W (Metric.closedBall x ρ), ∀ l ≤ i, ∀ y, dist y x ≤ R →
      h.bareSpot (π₁) l (V.average volume z.1 - V.average volume z.2) y = 0 := by
  intro V
  let U := Metric.closedBall x ρ
  let G := {u : D₁ | ∀ l ≤ i, ∀ y, dist y x ≤ R → h.bareSpot (π₁) l u y = 0}
  let T (l : ℕ) (y : UnitTorus) :=
    let c := h.channels l (Fin.last l)
    (ContinuousMap.evalCLM ℝ y).comp
      (c.signal.subtypeL.comp (c.lift.comp ((π₁) l)))
  let TS := {p : D₁ →L[ℝ] ℝ | ∃ l ≤ i, ∃ y, dist y x ≤ R ∧ p = T l y}
  have ht : ∀ u, u ∈ G ↔ ∀ p ∈ TS, p u = 0 := by
    intro u
    constructor
    · rintro h _ ⟨l,hb,y,hy,rfl⟩
      exact h l hb y hy
    intro h l hb y hy
    exact h _ ⟨l,hb,y,hy,rfl⟩
  exact local_average_step (ξ := (volume : Measure UnitTorus)) (Twin.first ν₀ (OffBall.rawInfo W U).le)
    (Twin.second ν₀ (OffBall.rawInfo W U).le) V (b.terminalMotion k X).pairs.active (fun _ => rfl)
    ((b.terminalMotion k X).measures.measured_raw W ((b.terminalMotion k X).pairs.stencil (last)))
    (b.terminal_term k X) G (terminal_guard (h:=h) x i R)
    (fun t _ hp => b.terminal_hits k X hi hw hd hφ hm hn x t hp) TS ht


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
