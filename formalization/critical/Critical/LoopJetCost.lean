import Critical.LoopJetDerivative

/-! Uniform cost of the linear contraction and its scale derivative. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set FixedMass PAM4D
open scoped Topology ContDiff ComplexConjugate
set_option maxHeartbeats 320000
local notation "X" => Coordinates 4
variable (m : UnitTorusMollifier)

open Modes

theorem first_jet_cost :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ {τ : ℝ} {Q : KineticMatrix},
      0 < τ → τ ≤ 1 → matrixCube Q (1/8) →
      Summable (firstJet m L⁻¹ τ Q) ∧
        ∑' k, |firstJet m L⁻¹ τ Q k| ≤ C * L^2 := by
  obtain ⟨a,b,K,hk,he⟩ := signed m
  obtain ⟨C,hC,h⟩ := first_control m
  obtain ⟨A,hA,h₁⟩ := first_control a
  obtain ⟨B,hB,h₂⟩ := first_control b
  refine ⟨K*(2*C+A+B)+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (4*m.radius),
    eventually_ge_atTop (4*a.radius),eventually_ge_atTop (4*b.radius)] with L hl hm ha hb
  intro τ Q ht hu hQ
  obtain ⟨im,bm⟩ := h hl hm ht hu hQ
  obtain ⟨ia,ba⟩ := h₁ hl ha ht hu hQ
  obtain ⟨ib,bb⟩ := h₂ hl hb ht hu hQ
  let F (k : Grid 4) := K*(2*first m L⁻¹ τ Q k + first a L⁻¹ τ Q k + first b L⁻¹ τ Q k)
  have ih : HasSum F (K*(2*(∑' k, first m L⁻¹ τ Q k) +
      (∑' k, first a L⁻¹ τ Q k) + (∑' k, first b L⁻¹ τ Q k))) :=
    (((im.hasSum.mul_left 2).add ia.hasSum).add ib.hasSum).mul_left _
  have hx (k : Grid 4) : |firstJet m L⁻¹ τ Q k| ≤ F k := by
    have hg : 0 < cutoffGreenSymbol τ (matrixSymbol Q k) := cutoffGreenSymbol_pos ht ((matrixHeat Q hQ).pos k)
    rw [firstJet,abs_mul,abs_of_pos hg]
    unfold F first
    exact (mul_le_mul_of_nonneg_right (change_bound m hk he _ _) hg.le).trans_eq (by ring)
  have hi := Summable.of_nonneg_of_le (fun k => abs_nonneg _) hx ih.summable
  refine ⟨summable_abs_iff.mp hi,(hasSum_le hx hi.hasSum ih).trans ?_⟩
  have hh := mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left bm (by norm_num : (0:ℝ) ≤ 2)) ba) bb) hk.le
  linarith only [hh,sq_nonneg L]

end Critical.TwoLoop.Return
