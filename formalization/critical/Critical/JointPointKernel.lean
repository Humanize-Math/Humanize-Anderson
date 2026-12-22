import Critical.JointPointMass
import Critical.AlarmRealVector
import Critical.ContactArcFace

/-! Identification of a pre-insertion field with its resolvent formula
on the entire arc. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 580000

open Alarm

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {β B L J : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {rates : Contact.Rates} {e : TailRange}

open Alarm Topology Alarm.Mass Alarm.OffBall.Source

open Alarm.Mass.Force RealAxis.HeatSymbol

namespace AdmissibleRecord

theorem frozen (he : AdmissibleRecord W φ q m L B J a) {j : ℕ} (hj : j < a.r.k)
    {x : ℝ} (hx : x ∈ a.r.arc j) :
    ∃ b : ∀ z, Stage a.a ((a.pre j).A z) (radiusTime x) (10*q.setup.δ),
      courseField a j x = fun z =>
        -(a.pre j).V z + (a.pre j).V z * (b z).R * (a.pre j).V z := by
  obtain ⟨hl,hu⟩ := arc_interval (a := a) hj hx
  have hh (z) := Alarm.stage (a.pre j) z (show 0 < radiusTime x from sq_pos_of_pos (Real.exp_pos x)) (mul_pos (by norm_num : (0:ℝ) < 10)
    q.setup.pos) (he.origin.regular.gap j hj _ hl hu z)
  let b := fun z => Classical.choice (hh z)
  obtain ⟨G,hG,hd,ha⟩ := he.origin.reference j
  have hD : (a.pre j).ref.D = a.a.D := by rw [hd,ha,matrixKinetic_eq_heat]
  refine ⟨b,?_⟩
  funext z
  let e : Medium a.a (a.pre j).ref (radiusTime x) (10*q.setup.δ) :=
    ⟨(a.pre j).V z,(a.pre j).symm z,b z⟩
  exact frozen_arc hD (a.pre j) rfl z e rfl

theorem preserves (he : AdmissibleRecord W φ q m L B J a) {j : ℕ} (hj : j < a.r.k)
    {x : ℝ} (hx : x ∈ a.r.arc j) (z : Space Ω) : PreservesReal (courseField a j x z) := by
  obtain ⟨b,hb⟩ := he.frozen hj hx
  have hi (u) : unitTorusL2Conjugation ((b z).R u) = (b z).R (unitTorusL2Conjugation u) := by
    let l : UnitTorusDomain := ⟨(b z).R u,(b z).eqn.inDomain _⟩
    have hc := (b z).eqn.inverse_apply (unitTorusDomainConjugation l)
    rw [he.origin.reflects j z (show 0 < radiusTime x from sq_pos_of_pos (Real.exp_pos x)),show Local.op a.a ((a.pre j).A z) (radiusTime x) l = u
      from (b z).eqn.apply_inverse _] at hc
    exact hc.symm
  have hk (g) : unitTorusL2Conjugation ((a.pre j).V z g) =
      (a.pre j).V z (unitTorusL2Conjugation g) := he.origin.real j z g
  intro f
  rw [hb]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply,map_add,map_neg,hk,hi]

theorem kernel (he : AdmissibleRecord W φ q m L B J a) (hm : MovingProbes m)
    {j : ℕ} (hj : j < a.r.k) {x : ℝ} (hx : x ∈ a.r.arc j)
    (hv : ∀ f, Measurable fun z => courseField a j x z f) {C γ : ℝ}
    (hc : 0 ≤ C) (hγ : 0 < γ)
    (hk : ∀ z, KernelCost (peeling x) (Real.exp x) C γ (courseField a j x z)) :
    Nonempty (Kernel (supply P) (courseField a j x) (peeling x)) := by
  have hw := Real.exp_pos x
  refine ⟨⟨hv,C/(Real.exp x)^6,by positivity,?_,?_,?_⟩⟩
  · refine .of_forall fun z => ?_
    rintro ⟨u,v⟩
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact (hk z u v).trans (mul_le_of_le_one_right hc (edge_le_one hγ hw _ _))
  · refine .of_forall fun z => ?_
    rintro ⟨u,v⟩
    exact physicalHeatSmoothedKernel_real_of_conjugation (peeling x) _ (he.preserves hj hx z) u v
  · obtain ⟨hl,hu⟩ := arc_interval (a := a) hj hx
    obtain ⟨b,hb⟩ := he.frozen hj hx
    rw [hb]
    exact he.origin.stationary hm j hj hw hl hu b (peeling x)

end AdmissibleRecord
end Critical.Shield.Method
