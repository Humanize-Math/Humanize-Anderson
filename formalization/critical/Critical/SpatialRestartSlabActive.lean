import Critical.SpatialRestartSlabRows
import Critical.TangentSlotPulseLarge
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroSlabActiveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
 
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
local instance macroSlabActiveSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroSlabActiveBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

variable {μ : Measure (ℕ → Ω)} {κ Y : ℝ}
local notation "Z₀" => (ℕ → Ω)

local notation "η₁" => (1/100000000 : ℝ)

open Alarm.Selection Alarm.OffBall Tangent.Match

theorem slab_discount {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {f : Y → ℂ} {E R : Set Y} {U T : ℝ} (hE : MeasurableSet E) (hR : MeasurableSet R)
    (hv : ν.real E ≤ Real.exp (-256*T))
    (hf : Capped (ν.restrict R) 256 f (Real.exp T * U)) :
    Capped ((ν.restrict R).restrict E) 128 f U := by
  obtain ⟨G,hG,hg⟩ := hf
  have hh := Board.clipped_pulse (hG.indicator hR) hE hv
  rw [mul_right_comm,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul] at hh
  refine ⟨_,(hh.mono_measure Measure.restrict_le_self).mono_measure Measure.restrict_le_self,?_⟩
  filter_upwards [ae_restrict_mem hE,ae_restrict_of_ae (ae_restrict_mem hR),
    ae_restrict_of_ae hg] with z hz hr hf
  rw [indicator_of_mem hz,indicator_of_mem hr]
  exact hf

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem slab_rare (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (hf : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop,
    ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0)),
      Trajectory.Body.Safe β (2*J) A x → Through (s.sample x) P (-β*A) (2*R) →
      ∀ {y t : ℝ}, s.Shot y → s.Shot t → y ≤ t → t < -β*A →
      (Real.exp t)^2/(Real.exp y)^2 ≤ A →
      ∀ p : Ends, (ν₀).real ((slabCalm h (s.grid.firstFace y) (s.grid.firstFace t) p t)ᶜ) ≤
        Real.exp (-(β*A/4)) := by
  have hh₀ := (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually
    (active_cores (W:=W) (φ:=φ) hf hh hb hδ hu hT)
  filter_upwards [hh₀] with R hr
  filter_upwards [hr] with J hj
  filter_upwards [hj,Room.terminal_faults (W:=W) (φ:=φ) (B:=B) m 1]
    with A ha he s x h hs hy y t r d _ ht hlim p
  have hstop : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  have he₀ := (s.grid.logPoint_mono (Nat.zero_le s.grid.k)).trans_eq hstop
  have hq := s.grid.first_spec he₀ hstop.ge
  have p' : s.Shot (-β*A) := ⟨hq.1,hq.2⟩
  specialize ha s (le_refl A) h
  rw [show -(-A,x,(0:State)).1 = A from neg_neg A] at ha
  have hv : h.Activation (s.grid.firstFace (-β*A)) (Real.exp (-β*A)) :=
    ha s le_rfl rfl hs p' le_rfl hy
  have hl := s.grid.first_le (ht.le.trans p'.arc.2)
  have hi : s.grid.firstFace t < s.grid.k := by
    by_contra! hle
    exact (not_le.mpr ht) (hstop.ge.trans ((s.grid.logPoint_mono hle).trans d.arc.1))
  have hamb := (s.grid.onArc d.bound d.arc).before
  have hpm := (s.grid.onArc r.bound r.arc).after
  change s.grid.t (s.grid.firstFace t) ≤ RealAxis.HeatSymbol.time (-t) at hamb
  change RealAxis.HeatSymbol.time (-y) ≤ (1+10*q.setup.δ/2) * s.grid.t (s.grid.firstFace y) at hpm
  rw [RealAxis.HeatSymbol.time,neg_neg] at hamb hpm
  have hgap : s.grid.t (s.grid.firstFace t) ≤ A^(2*1)*s.grid.t (s.grid.firstFace y) := by
    rw [show 2*1 = (2:ℕ) by decide,sq,mul_assoc]
    have hm : 1+10*q.setup.δ/2 ≤ A := by linarith only [s.large,q.setup.step,q.setup.small]
    refine hamb.trans (((div_le_iff₀ (by positivity)).mp hlim).trans ?_)
    exact mul_le_mul_of_nonneg_left (hpm.trans (mul_le_mul_of_nonneg_right hm
      (s.grid.pos _).le)) s.pos.le
  have h₀ : h.Activation (s.grid.firstFace t) (Real.exp (-β*A)) := fun i hi => hv i (hi.trans_le hl)
  obtain ⟨E,_,hp₁,h₁⟩ := he h hi d.arc h₀ hgap p.1
  obtain ⟨F,_,hp₂,h₂⟩ := he h hi d.arc h₀ hgap p.2
  have hh' : (slabCalm h (s.grid.firstFace y) (s.grid.firstFace t) p t)ᶜ ⊆ E ∪ F := by
    intro z hz
    by_contra hq
    have hu (x : UnitTorus) : A^2*Real.exp t + dist x x ≤ A^3*Real.exp t := by
      rw [dist_self,add_zero]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [s.large]) (by decide))
        (Real.exp_pos _).le
    exact hz ⟨Rest.shift (h₁ z (fun h => hq (.inl h))) (hu _),
      Rest.shift (h₂ z (fun h => hq (.inr h))) (hu _)⟩
  exact (measureReal_mono hh').trans ((measureReal_union_le E F).trans (by linarith only [hp₁,hp₂]))

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
