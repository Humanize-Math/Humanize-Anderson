import Critical.TangentDuoPanelGeometry
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance routePanelCornerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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
local instance routePanelCornerSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance routePanelCornerBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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


omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem corner_ext {c e : Contact (ℕ → Ω) β}
    (hs : c.s = e.s) (hb : c.b = e.b) (ha : c.a = e.a) : c = e := by
  cases c
  cases e
  simp only at hs hb ha
  subst_vars
  rfl

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem same_panel {k : ℕ} (hk : k < s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc k)
    (hu : h.stage k = h.frozenStage k) :
    h.frozenContact hk.le hy = h.contact hk.le hy :=
  (corner_ext (c:=h.contact hk.le hy) (e:=h.frozenContact hk.le hy) rfl
    (congrArg (restrictSample (restore_measurable W)) hu) rfl).symm

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_bound (hu : β ≤ 1/100000000) (j : ℕ) :
    s.grid.firstFace (b.grid.atTime j) < s.grid.k := by
  have hpos : 0 < s.grid.k := (Nat.zero_le _).trans_lt (Shot.initial_index b.grid.fit hu s)
  have he : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  have hf : b.grid.atTime j ≤ s.grid.logPoint (s.grid.k-1+1) := by
    rw [Nat.sub_add_cancel hpos,he]
    exact (b.grid.interval j).2
  exact (s.grid.first_le hf).trans_lt (Nat.sub_lt hpos Nat.zero_lt_one)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem corner_edge (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hd : DecisionJets W φ m B)
    (hu : β ≤ 1/100000000) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input}
      {θ D₀ : ℝ} {h : s.Room w} (b : FlatBoard h θ D₀) (j : ℕ),
      ∀ (z : ℕ → Ω) (x : UnitTorus),
      Edge (b.corner j) z x (A^2*Real.sqrt (b.corner j).S) (Real.exp (-(ξ*A^2))) := by
  obtain ⟨C,c,hC,hc,h⟩ := frozen_edge_constants (W:=W) (φ:=φ) (B:=B) q
  refine ⟨c/4,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (Real.log (C/(10*q.setup.δ))/(c/2)),
    eventually_ge_atTop (Real.log (2*Real.pi)/β)] with A ha hb hp
  intro s w θ D₀ r b j z x
  let a := b.corner j
  let p := s.flat_shot b.grid j
  have hl := (b.grid.interval j).2
  have hk := b.panel_bound hu j
  have hr : 2*Real.pi*Real.sqrt a.S ≤ 1 := by
    have hs : Real.sqrt a.S = Real.exp (b.grid.atTime j) :=
      (congrArg Real.sqrt (b.corner_time j)).trans (Real.sqrt_sq (show 0 ≤ b.grid.scale j from (Real.exp_pos _).le))
    rw [hs,←Real.log_le_log_iff (mul_pos (by positivity) (Real.exp_pos _)) zero_lt_one,
      Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_one,Real.log_exp]
    linarith only [hl,(div_le_iff₀ q.beta).mp hp]
  let R := A^2*Real.sqrt a.S
  have heq : r.frozenContact hk.le p.arc = a :=
    same_panel (h:=r) hk p.arc ((hd r le_rfl).1 _ hk)
  have hh : 2*Real.pi*Real.sqrt (r.frozenContact hk.le p.arc).S ≤ 1 := by rw [heq];exact hr
  have ht := h r hk p.arc hh z x R
  rw [heq] at ht
  obtain ⟨u,hs,hh⟩ := ht
  refine ⟨u,hs,hh.trans (mul_le_mul_of_nonneg_left ?_ a.positive.le)⟩
  apply (Real.sqrt_le_iff).mpr
  refine ⟨(Real.exp_pos _).le,?_⟩
  have hsmall : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hz : R / Real.sqrt a.S = A^2 := mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr a.positive).ne'
  change C * Real.exp (-c*(R/Real.sqrt a.S))/(10*q.setup.δ) ≤ _
  rw [hz,mul_div_right_comm,←Real.exp_log (div_pos hC hsmall),←Real.exp_add,
    sq (Real.exp _),←Real.exp_add,Real.exp_le_exp]
  have hi := mul_le_mul_of_nonneg_right (le_self_pow₀ ha (by decide : 2 ≠ 0)) hc.le
  linarith only [hi,(div_le_iff₀ (half_pos hc)).mp hb]


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

