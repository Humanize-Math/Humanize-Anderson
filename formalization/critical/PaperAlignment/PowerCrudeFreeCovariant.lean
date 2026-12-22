import PaperAlignment.PowerCrudeFreeCovShift
import PaperAlignment.PowerCrudeFreeCovField
import PaperAlignment.PowerCrudeFreeCovVelocity
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcFreeCovariantFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500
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



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

open Shot FreeSum LinearFlow TwoLoop.Physical

/-- Twice the constant-mode covariance of the actual background and the
incoming tangent. The expectation is taken under the original noise law. -/
def sourceCovariance (hj : j ≤ endIndex) (X : TangentV) :=
  let v := Tangent.Match.constantMode (d.site hj)
  2*∫ z, obs 0 (d.current hj hj X z) * (v z - ∫ b, v b ∂ν₀) ∂ν₀

theorem raw_mode_difference (hj : j ≤ endIndex) (X : TangentV) (z : ℕ → Ω) :
    let G := (h₀).safe (level s N θ j)
    let Y := d.rowVelocity hj X
    obs 0 (d.current hj hj X z) - (d.centeredCurrent hj X z + ∫ u in G, Y u ∂ν₀) =
      Gᶜ.indicator Y z := by
  intro G Y
  let p := s.scheduled d.fit d.small hj
  let U := d.U hj X (level s N θ j) z
  have he : obs 0 (d.current hj hj X z) =
      Y z - p.modeFunctional (h₀) 0 z U := by
    change obs 0 (p.forwardMap (h₀) (r₀) z X + rowArm (d.site hj) z U) = _
    rw [map_add,sub_eq_add_neg,d.negative_mode hj z U]
    rfl
  rw [he]
  change Y z - p.modeFunctional (h₀) 0 z U -
    (G.indicator Y z - (∫ u in G, Y u ∂ν₀) - p.modeFunctional (h₀) 0 z U +
      (∫ u in G, Y u ∂ν₀)) = _
  by_cases hz : z ∈ G <;> simp [hz] <;> ring

private theorem covariance_rare {r D E : ℝ} (hd : 0 ≤ D) (he : 0 ≤ E)
    (ha : 3 ≤ A) (hr : r ≤ Real.exp (-256*((D+62)*A))) :
    2*(Real.sqrt r*(2*Real.exp (22*A)*(Real.exp ((D+60)*A)*E))) ≤
      Real.exp (-8*A)*E := by
  have hs : Real.sqrt r ≤ Real.exp (-128*((D+62)*A)) := by
    refine Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,hr.trans_eq ?_⟩
    rw [←Real.exp_nat_mul]
    push_cast
    ring_nf
  have h₄ : 4 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  calc
    _ = 4*Real.sqrt r*Real.exp (22*A)*Real.exp ((D+60)*A)*E := by ring
    _ ≤ Real.exp A*Real.exp (-128*((D+62)*A))*Real.exp (22*A)*Real.exp ((D+60)*A)*E := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul h₄ hs (Real.sqrt_nonneg _) (Real.exp_pos _).le)
          (Real.exp_pos _).le) (Real.exp_pos _).le) he
    _ ≤ _ := by
      rw [←Real.exp_add,←Real.exp_add,←Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
        nlinarith only [ha,mul_nonneg hd (show 0 ≤ A by linarith only [ha])])) he

theorem source_covariance_close (hj : j ≤ endIndex) (X : TangentV)
    (haccount : s.Account (Real.exp (2*A)))
    (hb : d.RowBudget) (hT : Shot.transportStart β ≤ A) (hn : Real.exp 100 ≤ N)
    (hE : 0 ≤ H) (ha : 3 ≤ A)
    (herr : Capped ν₀ 256 (d.rowVelocity hj X) (Real.exp ((historyExponent m+60)*A)*H))
    (hrare : (ν₀).real ((h₀).safe (level s N θ j))ᶜ ≤ Real.exp (-256*((historyExponent m+62)*A))) :
    |d.sourceCovariance hj X - d.physicalReadings.b j X| ≤ Real.exp (-8*A)*H := by
  let G := (h₀).safe (level s N θ j)
  let Y := d.rowVelocity hj X
  let p := s.scheduled d.fit d.small hj
  let V := d.rowPotential hj
  let Q := fun z => obs 0 (d.current hj hj X z)
  have he : Tangent.Match.constantMode (d.site hj) = fun z => -V z := by
    funext z
    have hu : V z = -Tangent.Match.constantMode (d.site hj) z :=
      congrArg Neg.neg (p.mode_eq 0 (h₀) z)
    rw [hu,neg_neg]
  have hdef : d.sourceCovariance hj X = -2*(∫ z, Q z * (V z - ∫ t, V t ∂ν₀) ∂ν₀) := by
    unfold sourceCovariance
    rw [he]
    change 2*(∫ z, Q z * (-V z - ∫ b, -V b ∂ν₀) ∂ν₀) = _
    rw [integral_neg]
    have heq : (fun z => Q z * (-V z - -(∫ b, V b ∂ν₀))) =
        fun z => -(Q z * (V z - ∫ b, V b ∂ν₀)) := by funext z; ring
    rw [heq,integral_neg]
    ring
  obtain ⟨hv,hu⟩ := d.rowPotential_bound hj haccount
  obtain ⟨hf,hz⟩ := d.centeredCurrent_zero hj X hb hT hn
  obtain ⟨hfv,hb'⟩ := d.centeredCurrent_integral hj X hb hT hn
  have hq : AEStronglyMeasurable Q ν₀ :=
    (obs 0).continuous.comp_aestronglyMeasurable (d.current_global_meas hj hj X)
  have h₁ := covariance_shift ((h₀).safe_meas p.bound) (Real.exp_pos _).le hv hu hf hz hfv
    hq herr (∫ z in G, Y z ∂ν₀) (d.raw_mode_difference hj X)
  let I := ∫ z, Q z * (V z - ∫ t, V t ∂ν₀) ∂ν₀
  let J := ∫ z, d.centeredCurrent hj X z * V z ∂ν₀
  change -d.physicalReadings.b j X = 2*J at hb'
  have heq : d.sourceCovariance hj X - d.physicalReadings.b j X = -2*(I-J) := by
    change d.sourceCovariance hj X = -2*I at hdef
    linarith only [hdef,hb']
  rw [heq,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2)).trans
    (covariance_rare (historyExponent_nonneg m) hE ha hrare)

end Board
end Gauge
end Critical.Shield.Method.Vary
end
