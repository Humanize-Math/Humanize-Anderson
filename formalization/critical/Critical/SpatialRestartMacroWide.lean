import Critical.SpatialRestartMacroTwin
import Critical.TangentSlotLongTwin

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartMacroWideFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance macroWideSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance macroWideBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "t₀" => Real.sqrt (s.grid.t (i+1))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem terminal_scale (h : s.Room w) (hw : w ∈ Plate β J A) (hi : i < s.grid.k)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2) :
    h.data.i.ε ≤ A*(t₀) := by
  have hh : 0 < 8*(2+1+B+1) := by have := (s.start 0).hb; positivity
  have hA := s.pos
  have he : h.data.i.ε^2 ≤ Real.exp 2 * (8*(2+1+B+1)) * s.startTime := by
    rw [show h.data.i.ε = Real.exp (-(-w.1)) from record_scale h.pos w.2.1,
      Gauge.startTime,Seed.micro,record_length,← mul_div_assoc, mul_right_comm (Real.exp 2),
      mul_div_cancel_right₀ _ hh.ne',← Real.exp_add, sq,← Real.exp_add,Real.exp_le_exp]
    linarith only [hw.1,Nat.floor_le hA.le]
  apply le_of_sq_le_sq
  · rw [mul_pow,Real.sq_sqrt (s.grid.pos _).le]
    exact he.trans (mul_le_mul hB (s.grid.first _ hi) s.startTime_pos.le (sq_nonneg _))
  positivity


omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem terminal_interior (h : s.Room w) (hw : w ∈ Plate β J A) (hi : i < s.grid.k)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    {R : ℝ} (hR : A^8*(t₀) ≤ R) :
    0 < R/5+(cost₀) ∧ 0 ≤ m.padding φ h.data.i s.grid i ∧
      2*(R/5+(cost₀))+2*m.padding φ h.data.i s.grid i ≤ R := by
  have hA : 1 ≤ A := by linarith only [s.large]
  have hs : 0 < (t₀) := Real.sqrt_pos.mpr (s.grid.pos _)
  have he := terminal_scale h hw hi hB
  have hp : (m.padding φ h.data.i s.grid i) ≤ A^2*(t₀) := by
    unfold Method.padding
    refine max_le ?_ ?_
    · have hφ' : φ.radius ≤ A := by linarith only [hφ,hA]
      exact (mul_le_mul he hφ' φ.radius_nonneg (by positivity)).trans_eq (by ring)
    rw [mul_comm (t₀)]
    exact mul_le_mul_of_nonneg_right (hm.trans (le_self_pow₀ hA (by decide))) hs.le
  have hu : 0 ≤ (m.padding φ h.data.i s.grid i) := by
    unfold Method.padding
    exact le_trans (mul_nonneg h.data.i.positive.le φ.radius_nonneg) (le_max_left _ _)
  have hc : 0 ≤ (cost₀) := Finset.sum_nonneg fun a _ =>
    (Real.sqrt_nonneg _).trans (m.reach_large (by
      exact_mod_cast (Nat.le_floor (show ((1:ℕ):ℝ) ≤ A by push_cast;linarith only [s.large])))
        (Real.sqrt_pos.mpr (s.grid.pos (a+1))))
  have hR' : 0 < R := lt_of_lt_of_le (by positivity) hR
  refine ⟨by positivity,hu,?_⟩
  have hw' : 40*A^2 ≤ A^8 :=
    (mul_le_mul_of_nonneg_right (by linarith only [s.large] : 40 ≤ A)
      (sq_nonneg _)).trans (by rw [←pow_succ']; exact pow_le_pow_right₀ hA (by decide))
  have hh := null_upper (s:=s) hi.le ha
  have ht := Real.sqrt_le_sqrt (s.grid.increasing (Nat.le_succ i) hi)
  have hn : 0 ≤ Room.saved (s:=s) i := by unfold Room.saved; positivity
  unfold nullRadius at hh
  linarith only [hp,hR,hR',hn,hh,mul_le_mul_of_nonneg_right hw' hs.le,
    mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 6*A^2)]


/-- The gate on all earlier compensators and that on the current cell
are both contained in the prescribed raw comparison ball. -/
theorem terminal_wide (hd : DecisionJets W φ m B) (k : ℕ) (X : Column)
    (hw : w ∈ Plate β J A) (hi : i < s.grid.k) (hh : (level) k ≤ i)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 4*φ.radius ≤ A) (hm : 2*m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    (hR : A^8*(t₀) ≤ R) (x : UnitTorus) (v : Input) :
    ∀ᵐ z ∂twins W (testing R x),
      (∀ u : UnitTorusL2, Inside u x (R/5) → s.potentialAt i w z.1 u = s.potentialAt i w z.2 u) ∧
      (z.1 ∈ h.safe i → z.2 ∈ h.safe i →
        ∀ u : UnitTorusL2, Inside u x (R/5) →
          h.tangentJet i z.1 v u = h.tangentJet i z.2 v u ∧
          (b.terminalMotion k X).response i z.1 u = (b.terminalMotion k X).response i z.2 u) := by
  have hp := s.pos
  have hs : 0 < (t₀) := Real.sqrt_pos.mpr (s.grid.pos _)
  obtain ⟨hr,_,hu⟩ := terminal_interior h hw hi hB (by linarith only [hφ,hp])
    (by linarith only [hm,hp]) ha hR
  apply b.terminal_twin hd k X hi hw.1 hφ hm x v hr hu
  intro a hak
  have hl := (b.terminal_levels hak.le).trans hh
  have he := (s.flat_shot b.grid a).arc.2.trans (s.grid.logPoint_mono (Nat.succ_le_succ hl))
  rw [Mesh.logPoint,min_eq_left hi] at he
  have ht := (b.grid.interval a).2
  have hβ := q.beta
  have hc : (b.grid.cells a:ℝ)⁻¹ ≤ Real.exp (b.grid.atTime a) :=
    (ceil_radius (ht.trans (by nlinarith only [mul_pos hβ hp]))).2
  have hh' := hc.trans ((Real.exp_le_exp.mpr he).trans_eq (Real.exp_log hs))
  have h₁ : 1 ≤ A := by linarith only [s.large]
  have hw' : 4*A^2 ≤ A^8 :=
    (mul_le_mul_of_nonneg_right (by linarith only [s.large] : 4 ≤ A)
      (sq_nonneg _)).trans (by rw [←pow_succ']; exact pow_le_pow_right₀ h₁ (by decide))
  rw [div_eq_mul_inv (A^2) (b.grid.cells a:ℝ), div_eq_mul_inv (A^2/2) (b.grid.cells a:ℝ)]
  linarith only [mul_le_mul_of_nonneg_right hw' hs.le,hR,
    mul_le_mul_of_nonneg_left hh' (sq_nonneg A),mul_nonneg (sq_nonneg A) hs.le]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
