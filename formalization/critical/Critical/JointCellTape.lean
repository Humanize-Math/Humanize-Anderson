import Critical.JointCellEstimate
import Critical.JointMeanControl

/-! A difference of readings on a common noise tape is a single
stationary reading. This works also when the second tape drops
the last random perturbation at a decision. -/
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


namespace PointCut
open Set OffBall

open Alarm.OffBall.Source

local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

variable {j : ℕ} {V U : Space Ω → UnitTorusOperator}

def Covariant (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (a : Course (Space Ω) m) (j : ℕ)
    (V : Space Ω → UnitTorusOperator) : Prop :=
  ∃ T : Tape j → UnitTorusOperator, (∀ f, Measurable fun u => T u f) ∧
    (∀ z, V z = T (m.data W φ a.i a.r j z)) ∧ ∀ x u f,
      T (move x u) (torusTranslationIsometry x f) = torusTranslationIsometry x (T u f)

theorem Covariant.stationary (h : Covariant W φ a j V) : Point.Stationary (supply P) V := by
  obtain ⟨T,hm,hv,hc⟩ := h
  exact Point.tape W φ a.i m a.r j T hm hv hc

theorem Covariant.lift (h : Covariant W φ a j V) : Covariant W φ a (j+1) V := by
  obtain ⟨T,hm,hv,hc⟩ := h
  exact ⟨T ∘ shorten,fun f => (hm f).comp shorten_measurable,hv,
    fun x u f => hc x (shorten u) f⟩

theorem Covariant.sub (h : Covariant W φ a j V) (g : Covariant W φ a j U) :
    Covariant W φ a j (fun z => V z-U z) := by
  obtain ⟨T,hm,hv,hc⟩ := h
  obtain ⟨F,hn,hu,hd⟩ := g
  refine ⟨fun z => T z - F z,fun f => (hm f).sub (hn f),fun z => congrArg₂ (· - ·) (hv z) (hu z),?_⟩
  intro x u f
  simp only [ContinuousLinearMap.sub_apply,hc,hd,map_sub]

theorem covariant (he : AdmissibleRecord W φ q m L B J a)
    (hm : MovingProbes m) {j : ℕ} (hj : j ≤ a.r.k) {x : ℝ} (hx : x ∈ a.r.arc j) :
    Covariant W φ a j (courseField a j x) := by
  obtain ⟨M,p,r,d,ht,hp,hd,_,_,_,ha⟩ := he
  let ξ := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  have hj' : j ≤ r.k := by rw [ha] at hj; exact hj
  have hx' : x ∈ r.arc j := by rw [ha] at hx; exact hx
  let u := r.onArc hj' hx'
  let y := m.tapeContact W φ q p r d ht hp hd u j
  refine ⟨y.field,y.field_meas,?_,?_⟩
  · intro z
    rw [ha]
    have hh := m.read_field W φ q p r d ht hp hd u z ξ
    change y.field _ = courseField _ j (- -x) z at hh
    rw [neg_neg] at hh
    exact hh.symm
  · intro z t f
    let hG := matrixCube_of_upper p.symm p.cube
    have hS : y.S = (Real.exp (-u.s))^2 := rfl
    refine Medium.shift (p := y.medium hG t rfl hS)
      (q := y.medium hG (move z t) rfl hS) (transport_matrix hG z) ?_ f
    exact (hm.replay r (Readout.reference p) d.good.2.1.1 j p.i B p.c p.kinetic z t
      (transport_matrix hG z) j).1


theorem linear_sub (h : Contact.HeatBudget.Controlled V)
    (g : Contact.HeatBudget.Controlled U) {t : ℝ} (ht : 0 < t) (r : ℝ) (u v : UnitTorus) :
    (fun z => Point.linear (supply P) V ht r u v z - Point.linear (supply P) U ht r u v z) =
      Point.linear (supply P) (fun z => V z-U z) ht r u v := by
  have hi {T : Space Ω → UnitTorusOperator} (hc : Contact.HeatBudget.Controlled T) :
      Integrable (Point.eval ht r u v ∘ T) (supply P) := by
    obtain ⟨C,_,hb⟩ := hc.bound
    apply Integrable.const_mul
    refine Integrable.mono' (integrable_const
      (‖physicalHeatVector ht u‖*(C*‖physicalHeatVector ht v‖)))
      (Complex.continuous_re.measurable.comp
        ((innerSL ℂ (physicalHeatVector ht u)).measurable.comp
          (hc.meas (physicalHeatVector ht v)))).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hb z _) (norm_nonneg _)))
  have he : Point.eval ht r u v ∘ (fun z => V z-U z) =
      fun z => (Point.eval ht r u v ∘ V) z - (Point.eval ht r u v ∘ U) z := by
    funext z
    simp only [Function.comp_apply,Point.eval,physicalHeatSmoothedKernel,
      ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re,mul_sub]
  funext z
  unfold Point.linear centeredKernelStatistic
  rw [he,integral_sub (hi h) (hi g)]
  ring

end PointCut
end Critical.Shield.Method
