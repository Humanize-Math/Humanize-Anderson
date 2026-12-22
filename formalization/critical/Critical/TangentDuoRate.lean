import Critical.TangentDuoRow
import Critical.TangentSlotNearMature

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoRatesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local instance duoRatesSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoRatesBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)



open Shot
local notation "Z₀" => (ℕ → Ω)
variable {X : Column} {μ : Measure (ℕ → Ω)}


/-- Estimates for the older marked row needed to pair it with the two
returned vectors. The radius is chosen on the earlier physical arc. -/
structure EarlierTest (k : ℕ) (X : Column) (v : Input) (a : ℝ) (u : s.Shot y)
    (H c r Y κ R : ℝ) : Prop where
  row : HeatRows ((ν₀).restrict (h.safe (s.grid.firstFace y))) (b.earlierMark k X v a u)
    (h.contact u.bound u.arc).positive Y
  price : ∃ L E : ℝ, SlotSize (h.contact u.bound u.arc) (A^3*Real.exp y) L E ∧
    4096*L^11*Real.sqrt E*((H+‖Trajectory.Body.kinetic v.2.1‖) +
      4*(Real.exp (c*A)*H)) ≤ quietRate κ R r*Y
  diameter : 20000000*(A^3*Real.exp y) ≤ R

theorem earlier_test (q : Plan β) (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [Nonempty Ω] (a : LensCharges q) (c D : ℝ) :
    ∀ᶠ A in atTop,
    ∀ {P : ProbabilityMeasure Ω} {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} {h : s.Room w} {θ D₀ : ℝ} (b : FlatBoard h θ D₀),
      ReadySwitch s →
      ∀ {k : ℕ} {X : Column} {v : Input} {σ H Y r R y : ℝ} (u : s.Shot y),
      b.EarlierSize k X v σ H c → 0 < H → H ≤ Y →
      HeatRows ((Seed.product P : Measure (ℕ → Ω)).restrict (h.safe (s.grid.firstFace y)))
        (b.earlierMark k X v σ u) (h.contact u.bound u.arc).positive Y →
      y ≤ -β*A → A^32*Real.exp y ≤ r → r ≤ R → R ≤ D*A*r →
      b.EarlierTest k X v σ u H c r Y a.κ R := by
  obtain ⟨γ,hγ,hs⟩ := scheduled_slot q Ω
  have he := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3:ℝ) β q.beta).const_mul 2304
  rw [mul_zero] at he
  filter_upwards [hs,guard_fee hγ a.hκ c D,eventually_ge_atTop (20000000:ℝ),
    he.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))]
    with A hs hc hA ht P W φ B m s w h θ D₀ b hR k X v σ H Y r R y u
      hv hH hY hy hterm hr hr' hu
  have hp := Real.exp_pos y
  have ha := s.pos
  have hy' : 1 ≤ A := by linarith only [hA]
  have hb : 20000000*(A^3*Real.exp y) ≤ R := by
    refine le_trans ?_ (hr.trans hr')
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hA
      (pow_nonneg ha.le 3)).trans (by rw [←pow_succ']; exact pow_le_pow_right₀ hy' (by decide : 4 ≤ 32))) hp.le
  refine ⟨hy,?_,hb⟩
  have hl : 9*(256*(A^3*Real.exp y)) ≤ 1 := by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] at ht
    have hu' := Real.exp_le_exp.mpr hterm
    linarith only [ht,mul_le_mul_of_nonneg_left hu' (pow_nonneg ha.le 3)]
  have hs' := hs h u.bound u.arc hR hl
  refine ⟨_,_,hs',hc ((by positivity : 0 < A^32*Real.exp y).trans_le hr)
    hu hH hY ?_⟩
  exact (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
    ((norm_fst_le v.2).trans ((norm_snd_le v).trans hv.1)))

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
