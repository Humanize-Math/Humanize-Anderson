import Critical.AnnulusTransport

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularTransportLinearInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}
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


variable {g : Gauge W φ m B A} {w u' : Input}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)



namespace Shot
variable {p : g.Shot y} {h : g.Room w}
  {v : Input} {U : (ℕ → Ω) → Operator} {D : ℝ}
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y
local notation "E₀" => h.safe (g.grid.firstFace y)

open Tangent


open Lens.Annular
open LinearFlow.Meter


theorem Transport.linear_cancel (u : p.Transport h U) (L : Operator →L[ℝ] ℝ) :
    let T := MotionData.charge (U:=U) (c₀).G
    Integrable (fun z => L (T z)) ν₀ ∧ (∫ z, L (T z) ∂ν₀) = 0 := by
  intro T
  obtain ⟨d,a,hk,he⟩ := u
  let c := 1+‖L‖
  have hc : 0 < c := by unfold c; positivity
  let V := c⁻¹ • L
  have hv : ‖V‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
    intro T
    change ‖c⁻¹ • (L T)‖ ≤ 1*‖T‖
    rw [smul_eq_mul,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr hc.le),
      inv_mul_le_iff₀ hc,one_mul]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  let f := fun z => V ((c₀).G z)
  let r : Sensor (c₀).G f (fun _ => V) :=
    { read := V
      actual := fun _ => rfl
      smooth := fun _ => V.contDiff.contDiffAt
      derivative := fun _ => V.hasFDerivAt
      bound := ⟨‖V‖*((c₀).S/β),fun z => (V.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((model (c₀)).upper z) (norm_nonneg _))⟩
      lip := ⟨_,V.lipschitz.lipschitzOnWith⟩ }
  have ha : 1*speed m A ≤ a.K := (mul_le_mul_of_nonneg_right
    (Real.one_le_exp_iff.mpr (mul_nonneg (by norm_num) g.pos.le))
    (Real.exp_pos _).le).trans hk
  have hb : Integrable (fun z => V (T z)) ν₀ ∧ (∫ z, V (T z) ∂ν₀) = 0 :=
    (a.observe r he (fun _ => hv) ha).cancel
  have ht : (fun z => L (T z)) = fun z => c * V (T z) := by
    funext z
    rw [show V = c⁻¹ • L from rfl,ContinuousLinearMap.smul_apply,smul_eq_mul,
      mul_inv_cancel_left₀ hc.ne']
  rw [ht,integral_const_mul,hb.2,mul_zero]
  exact ⟨hb.1.const_mul _,rfl⟩

end Shot
end Gauge
end Critical.Shield.Method.Vary
