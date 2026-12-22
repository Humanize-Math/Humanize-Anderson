import Critical.JointMeanControl

/-! The screened field preserves real functions, including at the
post-insertion endpoint of a course. -/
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

namespace AdmissibleRecord

private theorem real_perturbation {A : Hamiltonian} {R V : Operator}
    (hi : IsDomainInverse A R) (hr : Reflects A) (hv : PreservesReal V) :
    PreservesReal (-V + V * R * V) := by
  have he (f) : unitTorusL2Conjugation (R f) = R (unitTorusL2Conjugation f) := by
    let l : UnitTorusDomain := ⟨R f,hi.inDomain _⟩
    have hc := hi.inverse_apply (unitTorusDomainConjugation l)
    rw [hr,show A l = f from hi.apply_inverse _] at hc
    exact hc.symm
  have hk (g) : unitTorusL2Conjugation (V g) = V (unitTorusL2Conjugation g) := hv g
  intro f
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply,map_add,map_neg,hk,he]

theorem preserves_all (he : AdmissibleRecord W φ q m L B J a) {j : ℕ} (hj : j ≤ a.r.k)
    {x : ℝ} (hx : x ∈ a.r.arc j) (z : Space Ω) : PreservesReal (courseField a j x z) := by
  have ho := he.origin
  obtain ⟨G,hG,hk,ha⟩ := ho.reference j
  have hd : (a.pre j).ref.D = a.a.D := by rw [hk,ha,matrixKinetic_eq_heat]
  obtain ⟨M,p,r,d,ht,hp,hδ,_,_,_,ha⟩ := he
  let ξ := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  have hj' : j ≤ r.k := by rw [ha] at hj; exact hj
  have hx' : x ∈ r.arc j := by rw [ha] at hx; exact hx
  let u := r.onArc hj' hx'
  let y := m.tapeContact W φ q p r d ht hp hδ u j
  let T := m.data W φ p.i r j
  have hh : courseField a j x z = y.field (T z) := by
    rw [ha]
    have hh := m.read_field W φ q p r d ht hp hδ u z ξ
    change y.field _ = courseField _ j (- -x) z at hh
    rw [neg_neg] at hh
    exact hh.symm
  have hb : y.a = a.a := by rw [ha]; rfl
  have h₀ : y.b.V (T z) = (a.pre j).V z := by
    rw [ha]
    let e := Readout.reference p
    let hn := d.good.2.1.1
    change (m.startAt p.i r B p.c p.kinetic e hn j j).V (m.data W φ p.i r j z) =
      (m.live W φ p.i r B p.c p.kinetic e hn j).start.V z
    cases j with
    | zero => rfl
    | succ k =>
      exact m.same_potential W φ p.i r B p.c p.kinetic e hn (k+1) z k (Nat.le_succ k) (fun _ => true)
  have heq : y.b.A (T z) = (a.pre j).A z := by
    rw [Sample.A,Sample.A,h₀,y.principal,hb,hd]
  rw [hh,Contact.field]
  refine real_perturbation (y.inverse _) ?_ ?_
  · rw [← y.local_operator,heq,hb]
    exact ho.reflects j z y.positive
  · rw [h₀]; exact ho.real j z

end AdmissibleRecord
end Critical.Shield.Method

