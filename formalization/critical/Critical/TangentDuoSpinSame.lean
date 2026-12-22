import Critical.TangentDuoSpinPrefix
import Critical.SpatialRestartMacroSame
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoSpinSameInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 840000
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
local instance duoSpinSameSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoSpinSameBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Metric
local notation "c₁" => 256*(1+|D₀|)
local notation "Q₀" => FreeSum.allowance A θ
local notation "load₀" => b.terminalRows
local notation "K₀" => FreeSum.localCap A θ

open Cubic.Warm

local notation "ℓ₀" => D₀*Real.log A

open Even


variable {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsProbabilityMeasure μ] {ρ δ : ℝ} {j : ℕ}
local notation "size" => 15*(D₀*Real.log A)*b.grid.scale j
local notation "H₀" => UnitTorusL2
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i

omit [IsProbabilityMeasure μ] in
theorem spin_spots (k : ℕ) (X : Column)
    (hi : i < s.grid.k) (hw : A ≤ -w.1) (nh : Tangent.Radii.window A D₀ + 2*annulus A θ + 1 ≤ δ/2)
    (hφ : 8*φ.radius ≤ δ) (hm' : 4*m.d.φ.radius ≤ δ)
    (hn : ∀ a : Fin (endIndex), a.val < k → R + δ/b.grid.cells a + δ/2/b.grid.cells a ≤ ρ)
    (x : UnitTorus) (hc : SharedPrefix W ((level) k) (Metric.closedBall x ρ) μ)
    (t : UnitTorus) {p : (Ix) × (Ix)} (hp : p ∈ (b.terminalMotion k X).pairs.active) :
    let V := (b.terminalMotion k X).perturb
    ∀ᵐ z ∂μ, ∀ l ≤ i, ∀ y, dist y x ≤ R →
      h.bareSpot (π₁) l (V.term t p z.1 - V.term t p z.2) y = 0 := by
  intro V
  have hp' : p ∈ edges b.grid.cells (annulus A θ) := (Finset.mem_filter.mp hp).1
  have hk' : p.1.1.1.val < k := (FlatTape.pair_before b.grid b.ready h k p hp).1
  by_cases he : dist x (place p.1 t) + δ/2/b.grid.cells p.1.1.1 ≤ ρ
  · have hh : ∀ᵐ z ∂μ, V.term t p z.1 = V.term t p z.2 :=
      Lattice.spin_saved_edge hc b.ready (b.terminalMotion k X).measures
        (fun a => (level) a)
        (fun a => (s.flat_shot b.grid a).denominator h)
        (fun a => (s.flat_shot b.grid a).denominator_lower h)
        t p hp' (b.terminal_levels hk'.le) nh he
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
      b.ready (last) l c y t nh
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
  filter_upwards [hc.left.quasiMeasurePreserving.ae far,
    hc.right.quasiMeasurePreserving.ae far] with z h₁ h₂ l hb y hy
  let c := h.channels l (Fin.last l)
  let T := c.signal.subtypeL.comp (c.lift.comp ((π₁) l))
  have heq : T (V.term t p z.1) y = T (V.term t p z.2) y :=
    (h₁ l hb y hy).trans (h₂ l hb y hy).symm
  change T (V.term t p z.1 - V.term t p z.2) y = 0
  rw [map_sub,ContinuousMap.sub_apply,heq,sub_self]


theorem spin_same (k : ℕ) (X : Column)
    (hi : i < s.grid.k) (hw : A ≤ -w.1) (nh : Tangent.Radii.window A D₀ + 2*annulus A θ + 1 ≤ δ/2)
    (hφ : 8*φ.radius ≤ δ) (hm : 4*m.d.φ.radius ≤ δ)
    (hn : ∀ a : Fin (endIndex), a.val < k → R + δ/b.grid.cells a + δ/2/b.grid.cells a ≤ ρ)
    (x : UnitTorus) (hc : SharedPrefix W ((level) k) (Metric.closedBall x ρ) μ) :
    let V := (b.terminalMotion k X).perturb
    ∀ᵐ z ∂μ, ∀ l ≤ i, ∀ y, dist y x ≤ R →
      h.bareSpot (π₁) l (V.average volume z.1 - V.average volume z.2) y = 0 := by
  intro V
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
  exact local_average_step (ξ := (volume : Measure UnitTorus)) hc.left hc.right V (b.terminalMotion k X).pairs.active (fun _ => rfl)
    ((b.terminalMotion k X).measures.measured_raw W ((b.terminalMotion k X).pairs.stencil (last)))
    (b.terminal_term k X) G (terminal_guard (h:=h) x i R)
    (fun t _ hp => b.spin_spots k X hi hw nh hφ hm hn x hc t hp) TS ht



theorem spin_zone (hj : j < endIndex)
    (X : Column) (hw : A ≤ -w.1) (hi : i < s.grid.k)
    (hM : 2+2*φ.radius+2*m.d.φ.radius ≤ D₀*Real.log A) (x : UnitTorus)
    (hc : SharedPrefix W ((level) j) (testing (size) x) μ) :
    let V := (b.terminalMotion j X).perturb
    ∀ᵐ z ∂μ, ∀ l ≤ i, ∀ y, dist y x ≤ (size)/2 →
      h.bareSpot (π₁) l (V.average volume z.1 - V.average volume z.2) y = 0 := by
  have he := b.ready.step
  have hm := m.d.φ.radius_nonneg
  have hφ := φ.radius_nonneg
  have hM' : 2 ≤ D₀*Real.log A := by linarith only [hm,hφ,hM]
  refine b.spin_same j X hi hw ?_ ?_ ?_ (b.spin_prefix_width hj hM') x hc
  · unfold Tangent.Radii.window at he ⊢
    linarith only [he,hM']
  · unfold Tangent.Radii.window at he
    linarith only [he,hm,hM,hM']
  · unfold Tangent.Radii.window at he
    linarith only [he,hφ,hM,hM']

theorem spin_twin (hd : DecisionJets W φ m B)
    (hj : j < endIndex) (X : Column) (hw : A ≤ -w.1)
    (hi : i < s.grid.k) (hl : i < (level) j)
    (hM : 2+2*φ.radius+2*m.d.φ.radius ≤ D₀*Real.log A)
    (x : UnitTorus) (v : Input)
    (hc : SharedPrefix W ((level) j) (testing (size) x) μ)
    (hR : 0 < (size)/5+(cost₀))
    (hP : 2*((size)/5+(cost₀))+2*m.padding φ h.data.i s.grid i ≤ (size)) :
    ∀ᵐ z ∂μ,
      (∀ u : H₀, Inside u x ((size)/5) → s.potentialAt i w z.1 u = s.potentialAt i w z.2 u) ∧
      (z.1 ∈ h.safe i → z.2 ∈ h.safe i →
        ∀ u : H₀, Inside u x ((size)/5) →
          h.tangentJet i z.1 v u = h.tangentJet i z.2 v u ∧
          (b.terminalMotion j X).response i z.1 u = (b.terminalMotion j X).response i z.2 u) := by
  have hp : 0 ≤ m.padding φ h.data.i s.grid i := by
    unfold Method.padding
    exact le_trans (mul_nonneg h.data.i.positive.le φ.radius_nonneg) (le_max_left _ _)
  have he := h.read_match hi x hR (show _ ≤ (size) by linarith only [hP,hp]) hc hl
  have hg := (ae_restrict_iff' (h.safe_meas hi.le)).mp (h.tangentJet_eq b.room hi.le v)
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.one_le_floor_iff A).mpr (by linarith only [s.large] : 1 ≤ A)
  filter_upwards [he,h.read_jet b.room v hi x hR hP hc hl,hc.left.quasiMeasurePreserving.ae hg,
    hc.right.quasiMeasurePreserving.ae hg,h.read_rate (π₁) hi.le hc,
    b.spin_zone hj X hw hi hM x hc,
    hc.left.quasiMeasurePreserving.ae (h.frozen_zero_on (π₁) hi.le hn)]
    with z hz hjet h₁ h₂ hv hm' hs
  refine ⟨fun u hu => h.match_potential hz hu,?_⟩
  intro h₃ h₄ u hf
  rw [h₁ h₃,h₂ h₄]
  refine ⟨hjet h₃ h₄ u hf,?_⟩
  let V := (b.terminalMotion j X).perturb
  obtain ⟨_,hsafe,hn'⟩ := hd h hi.le
  have hgood := h.frozenSafe_good (show z.1 ∈ h.frozenSafe i by rw [hsafe];exact h₃)
  have he' := hs hgood (V.average volume z.1 - V.average volume z.2) x ((size)/5)
    (fun b hb y hy => hm' b hb y (hy.trans (by linarith only [hP,hp]))) u hf
  rw [hn',map_sub,ContinuousLinearMap.sub_apply,sub_eq_zero] at he'
  exact he'.trans (hv hz _ u hf)


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
