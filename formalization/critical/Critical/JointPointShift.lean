import Critical.JointPointOrigin
import Critical.JointPeelRange
import Critical.AlarmMoveKernel

/-! Stationarity of the actual heat-tested random variable on every
physical tape, including the final post-change observation. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000


namespace Point
open Readout Modes Seed Method

variable {Z : Type} [MeasurableSpace Z] {V : Z → UnitTorusOperator} {μ : Measure Z}

def Stationary (μ : Measure Z) (V : Z → UnitTorusOperator) : Prop :=
  ∀ {t : ℝ} (ht : 0 < t) (r : ℝ) (x y : UnitTorus), IdentDistrib
    (eval ht r x y ∘ V) (eval ht r 0 (y-x) ∘ V) μ μ

theorem Stationary.tail (h : Stationary μ V) {t : ℝ} (ht : 0 < t) (r : ℝ)
    (x y : UnitTorus) (z : ℝ) :
    μ.real {ω | z < |linear μ V ht r x y ω|} =
      μ.real {ω | z < |linear μ V ht r 0 (y-x) ω|} := by
  let f := eval ht r x y ∘ V
  let g := eval ht r 0 (y-x) ∘ V
  have hh : IdentDistrib f g μ μ := h ht r x y
  let a := ∫ u, g u ∂μ
  have he := hh.measure_mem_eq
    (s := {p : ℝ | z < |p-a|}) (measurableSet_lt measurable_const (measurable_id.sub_const _).abs)
  change μ.real {ω | z < |f ω - ∫ u, f u ∂μ|} = μ.real {ω | z < |g ω - a|}
  rw [hh.integral_eq]
  exact congrArg ENNReal.toReal he

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ) (j : ℕ)

theorem tape {V : Space Ω → UnitTorusOperator}
    (T : Tape j → UnitTorusOperator) (hm : ∀ f, Measurable (fun u => T u f))
    (hv : ∀ z, V z = T (m.data W φ i r j z))
    (hc : ∀ x u f, T (move x u) (torusTranslationIsometry x f) =
      torusTranslationIsometry x (T u f)) : Stationary (supply P) V := by
  let D := m.data W φ i r j
  let ν := (supply P).map D
  intro t ht w x y
  have pl : MeasurePreserving D (supply P) ν := ⟨m.data_measurable W φ i r j,rfl⟩
  have pr : MeasurePreserving (move x ∘ D) (supply P) ν :=
    (tape_preserving W φ i m r j x).comp pl
  have hi : IdentDistrib D (move x ∘ D) (supply P) (supply P) :=
    ⟨pl.measurable.aemeasurable,pr.measurable.aemeasurable,pl.map_eq.trans pr.map_eq.symm⟩
  have he : (eval ht w x y ∘ T) ∘ (move x ∘ D) = eval ht w 0 (y-x) ∘ V := by
    funext z
    rw [comp_apply,comp_apply,comp_apply,comp_apply,hv z,eval,eval,dist_zero_left,
      dist_comm x y,dist_eq_norm]
    have h₀ : physicalHeatVector ht x = torusTranslationIsometry x (physicalHeatVector ht 0) :=
      by rw [physicalHeatVector_translate,add_zero]
    have h₁ : physicalHeatVector ht y = torusTranslationIsometry x (physicalHeatVector ht (y-x)) :=
      by rw [physicalHeatVector_translate,show x+(y-x) = y by abel]
    change _ * (⟪physicalHeatVector ht x,T (move x (D z)) (physicalHeatVector ht y)⟫_ℂ).re =
      _ * (⟪physicalHeatVector ht 0,T (D z) (physicalHeatVector ht (y-x))⟫_ℂ).re
    rw [h₀,h₁,hc,LinearIsometryEquiv.inner_map_map]
  rw [← he]
  rw [show eval ht w x y ∘ V = (eval ht w x y ∘ T) ∘ D by
    funext z; rw [comp_apply,hv]; rfl]
  exact hi.comp (eval_measurable ht w x y hm)

end Point
end Critical.Shield.Alarm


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


theorem AdmissibleRecord.stationary (he : AdmissibleRecord W φ q m L B J a)
    (hm : MovingProbes m) {j : ℕ} (hj : j ≤ a.r.k) {x : ℝ} (hx : x ∈ a.r.arc j) :
    Point.Stationary (supply P) (courseField a j x) := by
  obtain ⟨M,p,r,d,ht,hp,hd,_,_,_,ha⟩ := he
  let ξ := p.i.y*Real.sqrt p.G.det/p.i.length - 1
  have hj' : j ≤ r.k := by rw [ha] at hj; exact hj
  have hx' : x ∈ r.arc j := by rw [ha] at hx; exact hx
  let u := r.onArc hj' hx'
  let y := m.tapeContact W φ q p r d ht hp hd u j
  intro t₀ ht₀
  refine Point.tape W φ p.i m r j y.field y.field_meas ?_ ?_ ht₀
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

end Critical.Shield.Method
