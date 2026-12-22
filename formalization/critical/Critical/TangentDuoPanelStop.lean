import Critical.TangentDuoPanelLag

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance routePanelStopFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance routePanelStopSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance routePanelStopBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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



open Tangent.Match
variable {E : Set (ℕ → Ω)} {D χ u₀ : ℝ} {n o : ℕ}

local notation "Z₀" => ℕ → Ω
variable {f r : ℕ}

/-- Last calibration already in force when face i closes. -/
def panelIndex (j i : ℕ) :=
  if (level) 0 ≤ i then Nat.findGreatest (fun k => (level) k ≤ i) j else 0

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_index_base (j i : ℕ) :
    b.panelIndex j i ≤ j ∧ (b.panelIndex j i = 0 ∨ (level) (b.panelIndex j i) ≤ i) := by
  unfold panelIndex
  split_ifs with h
  · exact ⟨Nat.findGreatest_le _, Or.inr
      (Nat.findGreatest_spec (P:=fun k => (level) k ≤ i) (Nat.zero_le j) h)⟩
  exact ⟨Nat.zero_le _, Or.inl rfl⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_index_after (hl : l ∈ b.faces j) (hi : i < l) :
    s.grid.logPoint (i+1) ≤ b.grid.atTime (b.panelIndex j i + 1) := by
  have he : i < (level) (b.panelIndex j i+1) := by
    rcases (b.panel_index_base j i).1.eq_or_lt with he|he
    · rw [he]
      exact hi.trans (Finset.mem_Ico.mp hl).2
    by_contra! hle
    have hu : (level) 0 ≤ i := (b.terminal_levels (Nat.zero_le _)).trans hle
    have hnot : b.panelIndex j i + 1 ≤ b.panelIndex j i := by
      unfold panelIndex at he hle ⊢
      rw [if_pos hu] at he hle ⊢
      exact Nat.le_findGreatest (P:=fun k => (level) k ≤ i) he hle
    exact (Nat.not_succ_le_self _ hnot)
  exact (s.grid.logPoint_mono he).trans (s.flat_shot b.grid _).arc.1

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_index_lag (hj : j < b.grid.part.count) (hl : l ∈ b.faces j)
    (hi : i < l) (ht : s.grid.t (l+1) ≤ A^o*s.grid.t (i+1)) :
    j+1 ≤ b.panelIndex j i + layers θ o + 1 := by
  let k := b.panelIndex j i
  have hA := s.pos
  have ha := Real.log_pos b.grid.fit.positive
  have hθ := b.grid.fit.power
  have hk : k ≤ j := (b.panel_index_base j i).1
  rcases hk.eq_or_lt with he|he
  · rw [show b.panelIndex j i = j from he]
    omega
  have hh (p : ℕ) (h₁ : k+1 ≤ p) (h₂ : p < b.grid.part.count) :
      ((p:ℝ)-(k+1:ℕ))*(θ*Real.log A) ≤ b.grid.atTime p - b.grid.atTime (k+1) := by
    induction p,h₁ using Nat.le_induction with
    | base => simp
    | succ p _ ih =>
      have hx := (b.grid.ratio (Nat.lt_of_succ_lt h₂)).1
      rw [FlatGrid.scale,FlatGrid.scale,←Real.exp_sub,Real.rpow_def_of_pos hA,Real.exp_le_exp] at hx
      rw [Nat.cast_succ]
      linarith only [hx,ih (Nat.lt_of_succ_lt h₂)]
  have he' := b.panel_index_after hl hi
  have hℓ : l+1 ≤ s.grid.k := (Finset.mem_Ico.mp hl).2.trans_le (s.flat_shot b.grid (j+1)).bound
  have he₁ : i+1 ≤ s.grid.k := (Nat.succ_le_succ hi.le).trans hℓ
  have he₂ : b.grid.atTime j ≤ s.grid.logPoint (l+1) :=
    (s.flat_shot b.grid j).arc.2.trans (s.grid.logPoint_mono
      (Nat.succ_le_succ (Finset.mem_Ico.mp hl).1))
  rw [Mesh.logPoint,min_eq_left he₁,Real.log_sqrt (s.grid.pos _).le] at he'
  rw [Mesh.logPoint,min_eq_left hℓ,Real.log_sqrt (s.grid.pos _).le] at he₂
  have hu := Real.log_le_log (s.grid.pos _) ht
  rw [Real.log_mul (by positivity) (s.grid.pos _).ne',Real.log_pow] at hu
  have hx : (j:ℝ)-(k+1:ℕ) ≤ (2*(o:ℝ)+1)/θ := by
    rw [le_div_iff₀ hθ]
    apply le_of_mul_le_mul_right _ ha
    change _ ≤ b.grid.atTime (k+1) at he'
    linarith only [hh j he hj,hu,he',he₂,mul_nonneg (Nat.cast_nonneg (α:=ℝ) o) ha.le,ha]
  have hs : j ≤ ⌈(2*(o:ℝ)+1)/θ⌉₊ + (k+1) := by
    exact_mod_cast sub_le_iff_le_add.mp (hx.trans (Nat.le_ceil _))
  change j+1 ≤ k + layers θ o + 1
  unfold layers
  omega

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary

