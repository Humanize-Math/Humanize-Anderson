import Critical.TangentSlotNearZone
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotNearBaseSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearBaseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem tiny_padding (hw : w ∈ Plate β J A) (hl : l < s.grid.k) (hi : i ≤ l)
    {S : ℝ} (ht : rad 0 ≤ Real.sqrt S) (hs : s.grid.t l ≤ S) :
    m.padding φ (h₀).data.i s.grid i ≤ (2*φ.radius + 2*m.d.φ.radius)*Real.sqrt S := by
  have he : (h₀).data.i.ε ≤ 2*rad 0 := by
    rw [show (h₀).data.i.ε = Real.exp (-(-w.1)) from record_scale (h₀).pos w.2.1]
    have hq := Real.exp_le_exp.mpr (show -(-w.1) ≤ Tangent.Radii.phase N A θ 0 by
      linarith only [d.fit.time_zero,hw.1,Real.log_pos d.fit.positive])
    linarith only [hq,(d.fit.brackets (Nat.zero_le _)).1]
  have h₁ : s.grid.t (i+1) ≤ 2*S :=
    (s.grid.step i (hi.trans_lt hl)).2.trans
      (mul_le_mul (by linarith only [q.setup.step,q.setup.small])
        ((s.grid.increasing hi hl.le).trans hs) (s.grid.pos _).le (by norm_num))
  have hs' := (s.grid.pos _).trans_le hs
  have h₂ : Real.sqrt (s.grid.t (i+1)) ≤ 2*Real.sqrt S := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hs'.le]
    exact h₁.trans (mul_le_mul_of_nonneg_right (by norm_num) hs'.le)
  have hφ := φ.radius_nonneg
  have hm := m.d.φ.radius_nonneg
  unfold Method.padding
  rw [add_mul]
  refine max_le ?_ ?_
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (mul_le_mul_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_left ht (by norm_num))) hφ).trans_eq
      (by ring)
  refine le_add_of_nonneg_of_le (by positivity) ?_
  exact (mul_le_mul_of_nonneg_right h₂ hm).trans_eq (by ring)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem near_base (hw : w ∈ Plate β J A) (hθ : 0 < θ) (hl : l < s.grid.k)
    {S F : ℝ} (ht : rad 0 ≤ Real.sqrt S) (hs : s.grid.t l ≤ S)
    (hF : nearThreshold m φ M ≤ F) (hr : Cubic.Warm.zone N F θ S ≤ R) :
    Real.sqrt S ≤ R ∧ 0 < R ∧
    ∀ i ≤ l, 2*m.padding φ (h₀).data.i s.grid i ≤ R/2 := by
  have hφ := φ.radius_nonneg
  have hm := m.d.φ.radius_nonneg
  have hn := d.fit.positive
  have hh : 1 ≤ N^(θ/2)+Real.log N :=
    (Real.one_le_rpow hn.le (by positivity)).trans (le_add_of_nonneg_right (Real.log_pos hn).le)
  have hf := (nearThreshold_pos m φ M).trans_le hF
  have hy : nearThreshold m φ M * Real.sqrt S ≤ R :=
    (mul_le_mul_of_nonneg_right (hF.trans (le_mul_of_one_le_right hf.le hh))
      (Real.sqrt_nonneg S)).trans hr
  have hb : 1 ≤ nearThreshold m φ M := by
    unfold nearThreshold
    linarith only [hφ,hm,abs_nonneg M]
  have hss := Real.sqrt_pos.mpr ((s.grid.pos _).trans_le hs)
  have hx := (le_mul_of_one_le_left hss.le hb).trans hy
  refine ⟨hx,hss.trans_le hx,?_⟩
  intro i hi
  have hv : 4*(2*φ.radius + 2*m.d.φ.radius) ≤ nearThreshold m φ M := by
    unfold nearThreshold
    linarith only [abs_nonneg M,hφ,hm]
  linarith only [hy,mul_le_mul_of_nonneg_right hv hss.le,d.tiny_padding hw hl hi ht hs]

end Board
end Gauge
end Critical.Shield.Method.Vary

