import PaperAlignment.PowerLensCompact
noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body Shot
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance lensSandwichInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000

local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
local notation "State" => Trajectory.Body
variable {Ω : Type} [MeasurableSpace Ω] {β C δ S R r L D K : ℝ} {a : Contact (ℕ → Ω) β}
  {z z' : ℕ → Ω} {u x : UnitTorus} {p : PT}
def lensIncrease (β C : ℝ) := C/β+C

variable {τ : ℝ} {hτ : 0 < τ}
theorem lens_sandwich {T U : Op} (v : State) (hr : 0 < r) (hR : 0 ≤ R)
    (hx : dist x p.1 ≤ R/240) (hy : dist x p.2 ≤ R/240) (hC : 0 < C)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hV : EarlierOn x R (a.b.V z'-a.b.V z) L) (hT : EarlierOn x R (U-T) K)
    (hf : ∀ u, ‖shortNormal a hτ u‖ ≤ C/a.S^2 ∧
          CompactInput (a.G z (shortNormal a hτ u)) u r (C/a.S) δ) :
    ‖Reading.shortReport a.positive hτ (sandwich a z' v U) p -
      Reading.shortReport a.positive hτ (sandwich a z v T) p‖ ≤
      earlierBill (lensIncrease β C) β a.S (earlierLegFee a z' v U)
        (earlierGain r R δ (a.b.V z'-a.b.V z) L) (earlierGain r R δ (U-T) K) := by
  have ha := a.positive
  have hb := a.pos
  have hh := earlier_marked_change_price a z z' v T U (shortNormal a hτ p.1) (shortNormal a hτ p.2)
    (a.solve z').choose_spec.2 (hf p.1).2.1 (hf p.2).1
    (hV.compact hr hR hx hδ hL (hf p.1).2)
    (hV.compact hr hR hy hδ hL (hf p.2).2)
    (hT.compact hr hR hy hδ hK (hf p.2).2)
  have hp := Reading.pulseCost_nn
  have hc : 0 ≤ C/a.S := (norm_nonneg _).trans (hf p.1).2.1
  have hm := earlier_marked_norm a z' v U
  rw [lens_report_normal,lens_report_normal,Shot.entry,Shot.entry,←mul_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have he := hh.trans (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hm (by positivity))) hc))
  let F := earlierLegFee a z' v U
  let V := earlierGain r R δ (a.b.V z'-a.b.V z) L
  let D := earlierGain r R δ (U-T) K
  have hn : 0 ≤ F := (norm_nonneg _).trans hm
  have hv : 0 ≤ V := by unfold V earlierGain;positivity
  have hd : 0 ≤ D := by unfold D earlierGain;positivity
  have h₀ : C ≤ lensIncrease β C := le_add_of_nonneg_left (by positivity)
  have h₁ : lensIncrease β C ≤ 2*Reading.pulseCost/β+lensIncrease β C :=
    le_add_of_nonneg_left (by positivity)
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ a.S^3)).trans
    (le_trans (le_of_eq (b := a.S * (lensIncrease β C*C*F*V+C^2*D)) ?_) ?_)
  · unfold lensIncrease F V D earlierGain
    field_simp
    ring
  have hnn := hC.trans_le h₀
  unfold earlierBill
  gcongr

end Critical.Shield.Method.Vary.Gauge.Board
end
