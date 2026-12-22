import Critical.TangentSlotNearRates
import Critical.TangentSlotPulseLens
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartRelayGuardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance restartRelayGuardSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance restartRelayGuardBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




open Shot

theorem relay_guard (q : Plan β) (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] (a : PulseLensCharges q) (c D : ℝ) :
    ∀ᶠ A in atTop,
    ∀ {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} {N θ M : ℝ} (d : Board s w N θ M),
      ReadySwitch s → m.dependency ≤ A →
      ∀ {i k : ℕ} (hi : i ≤ Tangent.Radii.count N A θ)
        (hk : k ≤ Tangent.Radii.count N A θ) {X : TangentV} {H Y r R : ℝ},
      d.Scalable X H c → 0 < H → H ≤ Y →
      HeatRows ((Seed.product P : Measure (ℕ → Ω)).restrict (d.room.self_of_nhds.safe (level s N θ i)))
        (d.current hi hk X) (d.site hi).positive Y →
      A^16*Tangent.Radii.radius N A θ i ≤ r → r ≤ R → R ≤ D*A*r →
      d.LiveTest hi hk X H c r Y a.κ R := by
  obtain ⟨γ,hγ,hs⟩ := scheduled_slot q Ω
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3:ℝ) (1/100)
    (by norm_num)).const_mul 2304
  rw [mul_zero] at he
  filter_upwards [hs,guard_fee hγ a.hκ c D,eventually_ge_atTop (20000000:ℝ),
    he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with A hs hc hA ht P W φ B m s w N θ M d hR hd i k hi hk X H Y r R
      hv hH hY hy hr hr' hu
  let f := Tangent.Radii.radius N A θ
  have hp : 0 < f i := d.fit.pos hi
  have ha := s.pos
  have hy' : 1 ≤ A := by linarith only [hA]
  have hb : 20000000*(A^3*f i) ≤ R := by
    refine le_trans ?_ (hr.trans hr')
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hA
      (pow_nonneg ha.le 3)).trans (by rw [←pow_succ']; exact pow_le_pow_right₀ hy' (by decide : 4 ≤ 16))) hp.le
  have he' : 20*m.dependency*A*f i ≤ R := by
    refine le_trans ?_ hb
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hp.le
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd
      (by norm_num : (0:ℝ) ≤ 20)) ha.le).trans ?_
    rw [mul_assoc,←sq]
    exact mul_le_mul (by norm_num : (20:ℝ) ≤ 20000000)
      (pow_le_pow_right₀ hy' (by decide : 2 ≤ 3)) (sq_nonneg _) (by norm_num)
  refine ⟨hy,?_,hb,he'⟩
  have hl : 9*(256*(A^3*Real.exp (Real.log (f i)))) ≤ 1 := by
    rw [Real.exp_log hp]
    have hu' := (Real.log_le_iff_le_exp hp).mp (d.radius_upper hi)
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      show -(1/100)*A = -A/100 by ring] at ht
    linarith only [ht,mul_le_mul_of_nonneg_left hu' (pow_nonneg ha.le 3)]
  have hj := s.scheduled d.fit d.small hi
  have hs' := hs d.room.self_of_nhds hj.bound hj.arc hR hl
  change SlotSize (d.site hi) (A^3*Real.exp (Real.log (f i))) _ _ at hs'
  rw [Real.exp_log hp] at hs'
  refine ⟨_,_,hs',hc ((by positivity : 0 < A^16*f i).trans_le hr)
    hu hH hY ?_⟩
  let v := forward (f 0) w.2.1.2.1 X
  exact (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
    ((norm_fst_le v.2).trans ((norm_snd_le v).trans hv.1)))

end Board
end Gauge
end Critical.Shield.Method.Vary
