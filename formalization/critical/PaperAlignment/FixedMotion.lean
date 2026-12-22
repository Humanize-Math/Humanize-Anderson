import PaperAlignment.FixedSharp
import PaperAlignment.FixedCentered
import PaperAlignment.FixedJet

/-! The same admissible motion centers every allowed fixed reference.
Quantification over references and low modes comes after the motion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot (-N/100)) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime (-N/100)

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}

open Tangent
variable {U : (ℕ → Ω) → Operator}

def atFunctional (hx₀ : Allows β w x₀) (k : Grid 4) (z : ℕ → Ω) : Operator →L[ℝ] ℝ :=
  let f : UnitTorusL2 := p.testVector h hx₀ k z
  (-(refSum t₀ (kinetic x₀) k)^2) • Rebase.probe f

theorem at_superpose (k : Grid 4) (z : ℕ → Ω) (T : Operator) :
    p.atFunctional h hx₀ k z T = p.atLayer h x₀ k z (MotionData.sandwich ((c₀).G z) T) := by
  let R := (c₀).G z
  let S := reaction (c₀).b t₀ (kinetic x₀) z
  let Y := screen t₀ (kinetic x₀) - screen t₀ (kinetic w.2.1)
  have he : Rebase.Related Y R S := p.read_relation h hx₀ z
  have hh : (1-S*Y)*MotionData.sandwich R T*(1-Y*S) = -(S*T*S) := by
    change (1-S*Y)*(-(R*T*R))*(1-Y*S) = _
    rw [mul_neg,neg_mul,←mul_assoc,←mul_assoc,he.act,mul_assoc _ R,he.hit]
  let a := torusOperatorMode 1 k
  let r := refSum t₀ (kinetic x₀) k
  change (-r^2)*(⟪S a,T (S a)⟫_ℂ).re =
    Rebase.layer Y a r R (MotionData.sandwich R T)
  rw [he.layer_apply,hh,Meter.entry,ContinuousLinearMap.neg_apply,inner_neg_right,
    Complex.neg_re,neg_mul,mul_neg]
  have hs : Meter.Symmetric S := (p.secure_read h hx₀).symmetric z
  rw [hs]
  rfl

def CommonMotion (hx₀ : Allows β w x₀) (U : (ℕ → Ω) → Operator) : Prop :=
  ∃ d : MotionData g U,
    (∀ k, lowProbe k → d.Read (p.atMatrix x₀ k w) (p.atFunctional h hx₀ k)) ∧
    d.Read (fun z => p.atCentered x₀ w z ^ 2 / 2)
      (fun z => p.atCentered x₀ w z • p.atFunctional h hx₀ 0 z)

include b in
theorem common_motion (ha : N ≤ A) (ht : p.Transport h U) :
    p.CommonMotion h hx₀ U := by
  obtain ⟨d,a,hk,he⟩ := ht
  have hh : X^3 * X^3 * speed m A ≤ a.K := by
    refine le_trans ?_ hk
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [←pow_add,b.account.ambient,←Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    linarith only [g.pos]
  refine ⟨d,fun k h₀ => d.restore_read (c₀).G (a.observe (p.matrixSensor h hx₀ k) he
    (p.layer_sharp h b hx₀ ha h₀) ?_) (p.at_superpose h hx₀ k),?_⟩
  · have hX := b.account.pos
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ b.account.one)) (Real.exp_pos _).le).trans hh
  let c := (p.matrixSensor h hx₀ 0).centered (∫ z, p.atMatrix x₀ 0 w z ∂ν₀)
  refine d.restore_read (c₀).G (a.observe c he ?_ hh) ?_
  · intro z
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg
      (pow_nonneg b.account.pos.le _) (pow_nonneg b.account.pos.le _)) ?_
    intro T
    rw [ContinuousLinearMap.smul_apply,norm_smul,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul (p.centered_sharp h b hx₀ ha z)
      (((p.atLayer h x₀ 0 z).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (p.layer_sharp h b hx₀ ha (Or.inl rfl) z) (norm_nonneg _)))
      (norm_nonneg _) (pow_nonneg b.account.pos.le _)
  · intro z T
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,p.at_superpose h hx₀]
    rfl

end Shot
end Gauge
end Critical.Shield.Method.Vary
