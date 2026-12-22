import Critical.SpatialRestartMacroPrior
import Critical.TransitHeatFace
import Critical.TransitCloudScales
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroPanelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance macroPanelSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroPanelBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)


open Shot
local notation "sizeᵧ" => (A^3*Real.exp y)
local notation "r₁" => A^(θ/2)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "head₁" => s.grid.firstFace y
local notation "Dᵣ" => UnitTorusDomain
variable {X : Column}

variable {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ] {κ Y : ℝ}
local notation "Z₀" => (ℕ → Ω)

open RealAxis.HeatSymbol (time)

def panelPower (n : ℕ) := 2*(1+2+2*(2*n))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem panel_time {i : ℕ} (hi : i+1 < s.grid.k) :
    (h.contact (s.full_trial hi).bound (s.full_trial hi).arc).S = s.grid.t (i+1) := by
  change time (-(s.grid.logPoint (i+1))) = _
  rw [s.grid.logPoint_time,min_eq_left hi.le]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem prior_grid (h : s.Room w) {n o : ℕ} (hl : l < s.grid.k)
    (ht : t ∈ s.grid.arc l) (ho : l ≤ o)
    (hI : A^(panelPower n)*s.grid.t 0 ≤ s.grid.t (l+1)) :
    ∃ pick : Fin (2*n+1) → ℕ, ∃ hi : ∀ a, pick a < l,
      (∀ a, 4*s.grid.t (pick a+1) ≤ radiusTime t ∧
        s.grid.t (l+1) ≤ A^(panelPower n)*s.grid.t (pick a+1)) ∧
      ∀ p : Ends, ∀ z, Cloud.CompactPast s.grid (fun r => h.mask r z) o n (panelPower n) A →
        ∃ a, priorShot (h:=h) (s.full_trial (Nat.succ_le_of_lt (hi a) |>.trans_lt hl)) l t p z := by
  have ha : 4 ≤ A := by linarith only [s.large]
  have ha' : 16 ≤ A^2 := by nlinarith only [ha]
  obtain ⟨pick,hp,hs⟩ := s.grid.scale_choices (k:=2*n) (d:=1) hl
    (by linarith only [ha'] : 2 ≤ A^2) (by rwa [←pow_mul])
  have h₀ (a) : pick a < l := (hp a).1
  have h₁ (a) : s.grid.t (l+1) ≤ A^(panelPower n)*s.grid.t (pick a+1) := by
    unfold panelPower
    rw [pow_mul]
    exact (hp a).2.2
  have h₂ (a b) (hab : a < b) : A^2*s.grid.t (pick b+1) ≤ s.grid.t (pick a+1) := by
    refine le_of_mul_le_mul_left ?_ (by norm_num : (0:ℝ) < 16)
    rw [←mul_assoc]
    exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right ha' (sq_nonneg _)).trans_eq
      (sq (A^2)).symm) (s.grid.pos _).le).trans (hs _ _ hab)
  have he : Real.exp t ≤ Real.sqrt (s.grid.t (l+1)) := by
    have hh : time (-t) ≤ time (-(s.grid.logPoint (l+1))) := by
      rw [time,time,neg_neg,neg_neg]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ht.2) 2
    rw [s.grid.logPoint_time,min_eq_left hl,time,neg_neg] at hh
    exact (Real.le_sqrt (Real.exp_pos _).le (s.grid.pos _).le).mpr hh
  refine ⟨pick,h₀,fun a => ⟨?_,h₁ a⟩,?_⟩
  · have hh := (s.grid.onArc hl.le ht).before
    change s.grid.t l ≤ time (-t) at hh
    rw [time,neg_neg] at hh
    have hu : s.grid.t (l+1) ≤ 4*radiusTime t :=
      (s.grid.step l hl).2.trans (mul_le_mul
        (by linarith only [q.setup.step,q.setup.small]) hh (s.grid.pos _).le (by norm_num))
    have hb := (hp a).2.1
    rw [pow_one] at hb
    linarith only [hu,hb,mul_le_mul_of_nonneg_right ha' (s.grid.pos (pick a+1)).le]
  intro p z hz
  obtain ⟨a,hs⟩ := h.choose_earlier hl ho he p pick
    (fun a => s.grid.t (pick a+1)) (fun _ => s.grid.pos _) h₂ h₁
    (fun _ _ h₃ h₄ => s.grid.increasing (Nat.succ_le_succ h₃) ((Nat.succ_le_of_lt h₄).trans hl.le)) hz
  refine ⟨a,?_⟩
  rw [priorShot,panel_time ((Nat.succ_le_of_lt (h₀ a)).trans_lt hl),first_full s ((Nat.succ_le_of_lt (h₀ a)).trans_lt hl)]
  exact hs


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
