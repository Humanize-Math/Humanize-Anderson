import PaperAlignment.ShapeChordTight
import Critical.OriginKinetic

/-! Scale-independent bound of the ten tested second differences. -/
noncomputable section
namespace Critical.TwoLoop.Return.Difference
open Filter MeasureTheory Set FixedMass PAM4D Modes
open scoped Topology
set_option maxHeartbeats 420000
local notation "I" => Grid 4
variable {ε σ B ℓ N : ℝ} {Q : KineticMatrix} {k : I}
variable {m : UnitTorusMollifier}

theorem ModesAt.value_delta (h : ModesAt m ε (σ^2) Q 0 0)
    (r : Matched m ε (σ^2) ℓ Q k B) :
    2*shifted m ε (σ^2) Q 0 - shifted m ε (σ^2) Q k - shifted m ε (σ^2) Q (-k) =
      read m ε (σ^2) Q k := by
  refine ((((h.value 0).mul_left 2).sub (h.value k)).sub (h.value (-k))).unique ?_
  refine r.value.congr_fun ?_
  intro d
  simp only [green,sub_eq_add_neg,add_zero]
  ring

theorem shape_shifted (m : UnitTorusMollifier) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N in atTop, ∀ {L σ : ℝ} {Q : KineticMatrix},
    N ≤ L → Real.exp (-L) ≤ σ → σ ≤ Real.exp (-N) →
    (σ/Real.exp (-L))^8 ≤ Real.sqrt N → matrixCube Q (2/Real.sqrt N) →
    ‖Tangent.Match.project (shifted m (Real.exp (-L)) (σ^2) Q)‖ ≤ B := by
  obtain ⟨B,hB,h⟩ := shape_read m
  obtain ⟨D,hD,hh⟩ := matched m
  refine ⟨B,hB,?_⟩
  filter_upwards [h,hh,eventual_modes m] with N h₁ h₂ h₃
  intro L σ Q hL hs hu hq hc
  have he := Real.exp_pos (-L)
  have hp := he.trans_le hs
  have hm : ModesAt m (Real.exp (-L)) (σ^2) Q 0 0 := h₃ hL (sq_pos_of_pos hp) hc
  apply Tangent.Origin.ShortTests.project
  intro k hk
  have hr := h₂ hL ((one_le_div he).mpr hs) hq hc hk
  rw [mul_div_cancel₀ _ he.ne'] at hr
  rw [hm.value_delta hr]
  exact h₁ he hs hu hq hc hk

end Critical.TwoLoop.Return.Difference
end