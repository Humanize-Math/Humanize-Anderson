import Critical.AnnulusBallGrowth
import Critical.TangentSlotNearPacked
import Critical.AnnulusBallReading

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearWalkFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room
variable {i l p o r : ℕ} {D : ℝ} 
local notation "σ₀" => scaling w A (r₀) X
local notation "τ" => s.startTime

variable {b : ℕ}

def linearTransfer (s : Gauge W φ m B A) (M N : ℝ) (p o b : ℕ) :=
  A^b * (A^17*A) * (Real.exp (8*A/(2*p)) *
    (4*A*(2+Even.linearPair p*2)))*rowPrice s M N o

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem linearTransfer_nn (s : Gauge W φ m B A) (M N : ℝ) (p o b : ℕ) :
    0 ≤ linearTransfer s M N p o b := by
  have hh := rowPrice_nn s M N o
  have hp := Even.linearPair_one p
  have ha := s.pos
  unfold linearTransfer
  positivity

theorem linear_walk
    (hw : w ∈ Plate β J A) (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A)
    (hj : j < endIndex) (hc : ((j+1:ℕ):ℝ) ≤ A)
    (hb : ∀ i < j+1, ∀ hi : i ≤ endIndex, d.Calibrated hi)
    (hu : ∀ l ≤ s.grid.k, ‖push (endLevel) ((h₀).channels l)‖ ≤ A/s.startTime)
    (hs : d.SafeCost) (hg : ‖w.2.1.2.1‖ ≤ 1) (hK : RateProbes s K)
    (hp : 128 ≤ 2*p) (hy : Even.Bound ν₀ (2*p) (h₀).width (A^5/τ))
    (hD : shortSize s (forward (r₀) w.2.1.2.1 X) ≤ D)
    (he : 4*basisCharge*‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (24*A)*D)
    (hr : ∀ i ≤ j, (1+allGain m K)^(level s N θ i) ≤ A^r)
    (hS : ∀ i ≤ j, ∀ hi : i ≤ endIndex, (d.site hi).S ≤ A^o*τ)
    (htr : ∀ i ≤ j, prefixRate m (level s N θ i) ≤ A^b)
    (hk : k ≤ j+1)
    (hl : l ≤ s.grid.k) (hL : prefixRate m l ≤ A^b) :
    Even.Capped ν₀ (2*p) (d.U (hk.trans hj) X l)
      (((1+linearTransfer s M N p o b)^(k+1)*(A^(r+5)*D))/τ) := by
  have hA := s.pos
  have hτ := s.startTime_pos
  have hd := (shortSize_nn s _).trans hD
  let T := linearTransfer s M N p o b
  have ht := linearTransfer_nn s M N p o b
  have ht' : 1 ≤ 1+T := le_add_of_nonneg_right ht
  have ht₀ := zero_lt_one.trans_le ht'
  have hv := rowPrice_nn s M N o
  induction k using Nat.strong_induction_on generalizing l with
  | h k ih =>
    let L := (1+T)^k*(A^(r+5)*D)
    have hℓ : 0 ≤ L := by unfold L; positivity
    have hu' : A^(r+5)*D ≤ L := le_mul_of_one_le_left (by positivity) (one_le_pow₀ ht')
    have hq : ∀ i < k, ∀ t, Even.Bound ν₀ (2*p) ((d.walk X k i).read t)
        (rowPrice s M N o*L/σ₀) := by
      intro i hi x
      have hi' : i ≤ j := Nat.le_of_lt_succ (hi.trans_le hk)
      refine d.packed_reading (hk.trans hj) hi hs hg hK hp hy hD he (hr i hi')
        (hS _ hi' _) hu' ?_ x
      have hf := (s.scheduled d.fit d.small (hi.le.trans (hk.trans hj))).bound
      refine (ih i hi (hi.le.trans hk) hf (htr i hi')).mono ?_
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ ht' hi) (by positivity)) hτ.le
    have hx := d.linear_motion hw hφ hm (hk.trans hj) ((Nat.cast_le.mpr hk).trans hc)
      (fun i hi => hb i (hi.trans_le hk)) hl (hu l hl) (by omega : p ≠ 0) (mul_nonneg hv hℓ) hq
    refine hx.mono ?_
    have hnn := Even.linearPair_one p
    refine (mul_le_mul_of_nonneg_right hL (by positivity)).trans ?_
    refine le_trans (b:=T*L/τ) (le_of_eq ?_) ?_
    · unfold T linearTransfer
      ring
    rw [pow_succ',mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) hℓ) hτ.le

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem linear_growth (s : Gauge W φ m B A)
    (hr : rowPrice s M N o ≤ A^(16+o))
    (h₁ : 2+Even.linearPair p*2 ≤ A) (b : ℕ) :
    1+linearTransfer s M N p o b ≤ A^(b+38+o)*Real.exp (8*A/(2*p)) := by
  have ha := s.large
  have hp := s.pos
  have h₂ : 1 ≤ A := by linarith only [ha]
  have h₃ : 4*A*(2+Even.linearPair p*2) ≤ A^3 :=
    (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans (by
      nlinarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg A)])
  have h₄ : linearTransfer s M N p o b ≤ A^(b+37+o)*Real.exp (8*A/(2*p)) := by
    have h₅ := rowPrice_nn s M N o
    refine (mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₃ (Real.exp_pos (8*A/(2*p))).le)
      (by positivity : 0 ≤ A^b * (A^17*A))) hr h₅ (by positivity)).trans_eq ?_
    simp only [pow_add]
    ring
  let T := A^(b+37+o)*Real.exp (8*A/(2*p))
  have ht : 1 ≤ T := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h₂)
    (Real.one_le_exp_iff.mpr (by positivity))
  refine le_trans (b:=A*T) (by nlinarith only [ht,ha,show linearTransfer s M N p o b ≤ T from h₄])
    (le_of_eq ?_)
  unfold T; simp only [pow_add]; ring

end Board
end Gauge
end Critical.Shield.Method.Vary


