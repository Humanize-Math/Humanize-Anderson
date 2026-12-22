import Critical.TransitArcTurnRare
import Critical.TransitArcTurnMixed

noncomputable section
namespace Critical.Tangent.Cubic.Warm
open MeasureTheory Even
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {s b A σ : ℝ} {X Y : Slot Ω} {E : Set Ω}

set_option maxHeartbeats 365000

def levelBound (s b A : ℝ) := Real.exp (b*A)/s^3
def stepBound (s b A : ℝ) := 3*(Real.exp (-(3*b)*A)/s^3)

theorem sparse_crossing (hb : 0 ≤ b*A)
    (hm : MeasurableSet E) (he : μ.real E ≤ Real.exp (-(8*(2*b))*A))
    (hs : 0 < s) (hσ : 0 ≤ σ) (hx : Admissible μ X) (hy : Admissible μ Y)
    (hu : Capped μ 4 X.value (Real.exp (b*A)/s^3))
    (hv : Capped μ 4 Y.value (Real.exp (b*A)/s^3))
    (ht : Capped μ 4 X.tangent (σ*Real.exp (b*A)/s^3))
    (hw : Capped μ 4 Y.tangent (σ*Real.exp (b*A)/s^3))
    (hp : Capped μ 4 (Eᶜ.indicator (Y.value-X.value)) (Real.exp (-(2*(2*b))*A)/s^3))
    (hq : Capped μ 4 (Eᶜ.indicator (Y.tangent-X.tangent)) (σ*Real.exp (-(2*(2*b))*A)/s^3)) :
    Crossing μ X Y (levelBound s b A) (stepBound s b A) σ := by
  have hc : levelBound s b A*σ = σ*Real.exp (b*A)/s^3 := by unfold levelBound;ring
  refine ⟨⟨hx,hu,hc.symm ▸ ht⟩,⟨hy,hv,hc.symm ▸ hw⟩,⟨?_,?_⟩⟩
  · have hh := sparse_second (X:=X.value) (Y:=Y.value) (σ:=1) hb hm he
      (by simpa only [one_mul] using hu) (by simpa only [one_mul] using hv)
      (by simpa only [one_mul] using hp) hs zero_le_one
    simpa only [one_mul] using hh
  have hh := sparse_second hb hm he ht hw hq hs hσ
  rw [show stepBound s b A*σ = 3*(σ*Real.exp (-(3*b)*A)/s^3) by unfold stepBound;ring]
  exact hh

end Critical.Tangent.Cubic.Warm
