import Critical.TangentSlotPulseSilent
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotPulseRadiiFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotPulseRadiiSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotPulseRadiiBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)
local notation "size₀" => A^3*(rad k)


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pulse_radius_upper {S : ℝ} (hS : s.grid.t l ≤ S) (hl : l ≤ s.grid.k) (ha : m.dependency ≤ A) :
    pulseRadius s l S ≤ 6*A^2*Real.sqrt S := by
  have hh : m.cost s.grid (⌊A⌋₊:ℝ) l ≤
      m.dependency * (⌊A⌋₊:ℝ) * Real.sqrt (s.grid.t l) := by
    cases l with
    | zero =>
      rw [Method.cost,Finset.range_zero,Finset.sum_empty]
      have := m.dependency_pos
      positivity
    | succ i => exact m.cost_bound s.grid s.rolling_good.2.1.1 i hl
  have hb : m.dependency * (⌊A⌋₊:ℝ) ≤ A^2 := by
    rw [sq]
    exact mul_le_mul ha (Nat.floor_le s.pos.le) (by positivity) s.pos.le
  have hw := (hh.trans (mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hS) (sq_nonneg _))
  unfold pulseRadius
  linarith only [hw]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem pulse_radii (hr : Regime C N θ)
    (hj : j ≤ endIndex) (hi : i ≤ j)
    (hw : w ∈ Plate β J A) (hn : (j:ℝ) ≤ A) (hl : l ≤ s.grid.k)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A)
    (hdep : m.dependency ≤ A) (ha : 12 ≤ A)
    {S : ℝ} (hS : s.grid.t l ≤ S) (hv : S ≤ A^(4*(r+2))*(rad i)^2) :
    d.ThermalRadii hj i l (4*(r+2)+3) (pulseRadius s l S) := by
  let k := 4*(r+2)
  have h₁ : 1 ≤ A := by linarith
  have h₂ : 2 ≤ A := by linarith
  have he : A^2/2 ≤ A^(k+3)/2/2 := by
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)).trans ?_
    rw [← pow_succ]
    exact pow_le_pow_right₀ h₁ (by omega)
  have hk : j ≤ endIndex := by omega
  refine ⟨(d.template hk hn).1.trans he,?_,?_⟩
  · intro b hb a h₃
    exact (d.spread_channel hk hw hφ hm (hb.trans hl) (Fin.last b) a h₃).trans
      (div_le_div_of_nonneg_right he (by positivity))
  intro a hu'
  have hp := d.fit.pos (a.isLt.le.trans hk)
  have hf : Real.sqrt S ≤ A^k*rad a := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by have := s.pos; positivity,hv.trans ?_⟩
    rw [mul_pow]
    exact mul_le_mul (le_self_pow₀ (one_le_pow₀ h₁) (by decide)) (pow_le_pow_left₀
      (d.fit.pos (hi.trans hk)).le (d.fit.site_le hr hu' (a.isLt.le.trans hk)) 2)
      (sq_nonneg _) (sq_nonneg _)
  rw [div_eq_mul_inv _ (lattice N A θ j a:ℝ),lattice,inv_order (a.isLt.trans_le hk)]
  refine ((pulse_radius_upper hS hl hdep).trans (mul_le_mul_of_nonneg_left hf (by positivity))).trans ?_
  rw [←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hp.le
  change 6*A^2*A^k ≤ A^(k+3)/2
  rw [pow_add,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  have hp' := one_le_pow₀ h₁ (n:=k)
  linarith only [mul_le_mul_of_nonneg_right ha (mul_nonneg (sq_nonneg A)
    (zero_le_one.trans hp'))]


end Board
end Gauge
end Critical.Shield.Method.Vary
