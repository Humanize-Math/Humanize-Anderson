import Critical.TransitFlatTape
import Critical.TangentFlatClose

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance flatBlockInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 390000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {i j : ℕ}
open Trajectory (direction stateBox LocalRay NearLip activeStrip)
open RealAxis (Controlled LawSteps)
local notation "Input" => ℝ × State × State
variable {C α Z : ℝ}


namespace Gauge
variable {w u v : Input} {θ : ℕ → ℝ} {a b : ℕ → Input}
  {s : Gauge W φ m B A}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent Tangent.Match
open Lifts (MatrixData)
variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {Γ I : Type} [MeasurableSpace Γ] {h : s.Room w} {U Y : ℝ} {e : State}
local notation "Column" => Tangent.Match.Velocity MatrixData

theorem stationary_price {a g : ℝ} (hg : 0 < g) (e : State)
    (hv : |2*e.2.1|+‖e.2.2‖ ≤ 1601*U) :
    let x := fixedColumn a g e
    |x.2.2.1/g| + ‖x.2.2.2‖ ≤ 1601*U := by
  change |-e.2.1*(2*g)/g| + ‖-e.2.2‖ ≤ _
  rw [show -e.2.1*(2*g)/g = -(2*e.2.1) by field_simp; ring,abs_neg,norm_neg]
  exact hv

namespace FlatTape
variable {d : FlatTape h Γ I} {b : Bounds}

structure Estimates (d : FlatTape h Γ I) (b : Bounds) (C U : ℝ) (e : State) : Prop where
  rate : 1601*(2*d.plan.C+1) ≤ C*A^C
  initial : StationaryStart ((d.rows b).m 0) ((d.rows b).D 0) ((d.rows b).F 0) d.plan.g d.plan.C
  walk : (d.rows b).FlatSteps d.plan (fixedColumn d.start w.2.1.2.1 e) (1601*U)

theorem Estimates.cost (z : d.Estimates b C U e) (hu : 0 ≤ U)
    (hv : |2*e.2.1|+‖e.2.2‖ ≤ 1601*U) :
    let x := fixedColumn d.start w.2.1.2.1 e
    NaturalBudget A C U e.1 d.start (((d.rows b).series x).largest d.plan.J) := by
  let x := fixedColumn d.start w.2.1.2.1 e
  have ha : |x.2.1| = d.start^2*|e.1| := by
    change |-e.1*d.start^2| = _
    rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg d.start),mul_comm]
  have hb : |x.2.2.1/d.plan.g| + ‖x.2.2.2‖ ≤ 1601*U := by
    have hg := d.plan.coupling
    rw [d.coupling] at hg ⊢
    exact stationary_price hg e hv
  have ht := z.walk.close_stationary z.initial rfl hb
  have hd : 0 ≤ ((d.rows b).series x).largest d.plan.J :=
    z.walk.pos.trans (((d.rows b).series x).le_largest (Nat.zero_le _))
  rw [ha] at ht
  refine ⟨d.length,hd,le_trans ?_ (le_add_of_nonneg_right ?_)⟩
  · exact ht.trans ((le_of_eq (by ring :
      (2*d.plan.C+1)*(1601*U) = 1601*(2*d.plan.C+1)*U)).trans
        (mul_le_mul_of_nonneg_right z.rate hu))
  exact div_nonneg (add_nonneg (add_nonneg hu (mul_nonneg (sq_nonneg _) (abs_nonneg _))) hd)
    (by norm_num)

end FlatTape

end Gauge
end Critical.Shield.Method.Vary
