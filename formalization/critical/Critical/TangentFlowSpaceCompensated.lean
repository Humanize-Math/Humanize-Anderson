import Critical.TangentFlowSpaceTest
import Critical.TangentFlowSpacePairRule

/-! Cancellation for any polynomial formed from a common Gaussian motion. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)


namespace Shot

variable {g : Gauge W φ m B A} {U : (ℕ → Ω) → Operator}


namespace MotionData
variable {d : MotionData g U} {v : (ℕ → Ω) → Operator} {F G : (ℕ → Ω) → ℂ} {D E : (ℕ → Ω) → Operator →L[ℝ] ℂ}

open Cubic
variable {X Y X' Y' T T' Q Q' : Slot (ℕ → Ω)} {c : ℂ}

/-- A law-preserving perturbation adds one common directional derivative
    to all the readings. Its scalar coefficient may depend on the trial. -/
def Compensated (U : (ℕ → Ω) → Operator) (v : (ℕ → Ω) → Operator)
    (c : ℂ) (X Y : Slot (ℕ → Ω)) : Prop :=
  Admissible (Seed.product (P : ProbabilityMeasure Ω) : Measure (ℕ → Ω)) X ∧
  X.value = Y.value ∧
    ∃ D : (ℕ → Ω) → Operator →L[ℝ] ℂ, Nonempty (Factor v X.value D) ∧
      ∀ z, X.tangent z - Y.tangent z = c * D z (sandwich (v z) (U z))

namespace Compensated
variable (h : d.Transports v)
  (x : Compensated (P:=P) U v c X X') (y : Compensated (P:=P) U v c Y Y')
  (t : Compensated (P:=P) U v c T T') (r : Compensated (P:=P) U v c Q Q')

include x in
theorem value : X.value = X'.value := x.2.1

include x h in
theorem correct : Admissible ν₀ X' ∧ avg ν₀ X.tangent = avg ν₀ X'.tangent := by
  obtain ⟨hx,he,D,⟨f⟩,hp⟩ := x
  obtain ⟨hi,hz⟩ := f.vanishes h
  have hc : X.tangent-X'.tangent = fun z => c * D z (sandwich (v z) (U z)) := funext hp
  have hu : Integrable (X.tangent-X'.tangent) ν₀ := by rw [hc];exact hi.const_mul c
  have hv : Integrable X'.tangent ν₀ := by
    have hl := hx.finite.sub hu
    rwa [sub_sub_cancel] at hl
  refine ⟨⟨he ▸ hx.bounded,hv⟩,sub_eq_zero.mp ?_⟩
  unfold avg
  rw [← integral_sub hx.finite hv]
  change ∫ z, (X.tangent-X'.tangent) z ∂ν₀ = 0
  rw [hc,integral_const_mul,hz,mul_zero]

include x y in
theorem merge : Compensated (P:=P) U v c (Cubic.twin X Y) (Cubic.twin X' Y') := by
  obtain ⟨hx,he,D,⟨f⟩,hp⟩ := x
  obtain ⟨hy,hf,E,⟨q⟩,hq⟩ := y
  refine ⟨hx.twin_ok hy,congrArg₂ (· * ·) he hf,_,⟨f.mul q⟩,?_⟩
  intro z
  simp only [Cubic.twin,Pi.add_apply,Pi.mul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,← he,← hf]
  rw [show X.tangent z = X'.tangent z + c * D z (sandwich (v z) (U z)) from
    sub_eq_iff_eq_add'.mp (hp z),show Y.tangent z = Y'.tangent z + c * E z (sandwich (v z) (U z)) from
    sub_eq_iff_eq_add'.mp (hq z)]
  ring

include h x y in
theorem second : d2 ν₀ X Y = d2 ν₀ X' Y' := by
  obtain ⟨hx,h₁⟩ := x.correct h
  obtain ⟨hy,h₂⟩ := y.correct h
  rw [x.1.full_pair y.1,hx.full_pair hy,((x.merge y).correct h).2,
    h₁,h₂,x.value,y.value]

include h x y t in
theorem third : d3 ν₀ X Y T = d3 ν₀ X' Y' T' := by
  obtain ⟨hx,_⟩ := x.correct h
  obtain ⟨hy,h₂⟩ := y.correct h
  obtain ⟨ht,h₃⟩ := t.correct h
  have he := x.second h (y.merge t)
  rw [x.1.full_triple y.1 t.1,hx.full_triple hy ht,
    x.second h y,x.second h t,h₂,h₃,x.value,y.value,t.value] at he
  exact add_right_cancel (add_right_cancel (add_right_cancel (add_right_cancel he)))

include h x y t r in
theorem fourth : d4 ν₀ X Y T Q = d4 ν₀ X' Y' T' Q' := by
  obtain ⟨hx,_⟩ := x.correct h
  obtain ⟨hy,_⟩ := y.correct h
  obtain ⟨ht,h₃⟩ := t.correct h
  obtain ⟨hr,h₄⟩ := r.correct h
  have he := x.third h y (t.merge r)
  rw [x.1.full_fourth y.1 t.1 r.1,hx.full_fourth hy ht hr,
    x.third h y t,x.third h y r,x.second h t,y.second h r,x.second h r,y.second h t,
    h₃,h₄,x.value,y.value,t.value,r.value] at he
  exact add_right_cancel (add_right_cancel (add_right_cancel (add_right_cancel
    (add_right_cancel (add_right_cancel (add_right_cancel (add_right_cancel he)))))))

end Compensated

end MotionData
end Shot
end Gauge
end Critical.Shield.Method.Vary
