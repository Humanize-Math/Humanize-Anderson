import Critical.TangentFlowSpacePairTest
import Critical.TangentFlowJumpGate

noncomputable section
namespace Critical.Tangent.Cubic
open MeasureTheory
set_option maxHeartbeats 420000
variable {Ω E₀ : Type} [MeasurableSpace Ω] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {μ : Measure Ω} {U v : Ω → E₀}

variable {X Y X' Y' T T' : Slot Ω} {c : ℂ}

/-- A law-preserving perturbation adds one common directional derivative
    to all the readings. Its scalar coefficient may depend on the trial. -/
def Rotation (μ : Measure Ω) (U : Ω → E₀) (v : Ω → E₀)
    (c : ℂ) (X Y : Slot Ω) : Prop :=
  Admissible μ X ∧
  X.value = Y.value ∧
    ∃ D : Ω → E₀ →L[ℝ] ℂ, Nonempty (Witness v X.value D) ∧
      ∀ z, X.tangent z - Y.tangent z = c * D z (U z)

namespace Rotation
variable (h : StationaryDerivative μ v U)
  (x : Rotation μ U v c X X') (y : Rotation μ U v c Y Y')
  (t : Rotation μ U v c T T') 

include x in
theorem value : X.value = X'.value := x.2.1

include x h in
theorem correct : Admissible μ X' ∧ avg μ X.tangent = avg μ X'.tangent := by
  obtain ⟨hx,he,D,⟨f⟩,hp⟩ := x
  obtain ⟨hi,hz⟩ := f.vanishes h
  have hc : X.tangent-X'.tangent = fun z => c * D z (U z) := funext hp
  have hu : Integrable (X.tangent-X'.tangent) μ := by rw [hc];exact hi.const_mul c
  have hv : Integrable X'.tangent μ := by
    have hl := hx.finite.sub hu
    rwa [sub_sub_cancel] at hl
  refine ⟨⟨he ▸ hx.bounded,hv⟩,sub_eq_zero.mp ?_⟩
  unfold avg
  rw [← integral_sub hx.finite hv]
  change ∫ z, (X.tangent-X'.tangent) z ∂μ = 0
  rw [hc,integral_const_mul,hz,mul_zero]

include x y in
theorem merge : Rotation μ U v c (Cubic.twin X Y) (Cubic.twin X' Y') := by
  obtain ⟨hx,he,D,⟨f⟩,hp⟩ := x
  obtain ⟨hy,hf,E,⟨q⟩,hq⟩ := y
  refine ⟨hx.twin_ok hy,congrArg₂ (· * ·) he hf,_,⟨f.mul q⟩,?_⟩
  intro z
  simp only [Cubic.twin,Pi.add_apply,Pi.mul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,← he,← hf]
  rw [show X.tangent z = X'.tangent z + c * D z (U z) from
    sub_eq_iff_eq_add'.mp (hp z),show Y.tangent z = Y'.tangent z + c * E z (U z) from
    sub_eq_iff_eq_add'.mp (hq z)]
  ring

include h x y in
theorem second : d2 μ X Y = d2 μ X' Y' := by
  obtain ⟨hx,h₁⟩ := x.correct h
  obtain ⟨hy,h₂⟩ := y.correct h
  rw [x.1.full_pair y.1,hx.full_pair hy,((x.merge y).correct h).2,
    h₁,h₂,x.value,y.value]

include h x y t in
theorem third : d3 μ X Y T = d3 μ X' Y' T' := by
  obtain ⟨hx,_⟩ := x.correct h
  obtain ⟨hy,h₂⟩ := y.correct h
  obtain ⟨ht,h₃⟩ := t.correct h
  have he := x.second h (y.merge t)
  rw [x.1.full_triple y.1 t.1,hx.full_triple hy ht,
    x.second h y,x.second h t,h₂,h₃,x.value,y.value,t.value] at he
  exact add_right_cancel (add_right_cancel (add_right_cancel (add_right_cancel he)))

end Rotation
end Critical.Tangent.Cubic
