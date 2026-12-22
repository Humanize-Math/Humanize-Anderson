import PaperAlignment.EarlierMarks
import PaperAlignment.EarlierOn
import Critical.TangentSlotSeed

/-! Two-sample comparison for the true physical response at a common observation radius. -/

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Board
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body Shot
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000

local notation "UV" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
local notation "State" => Trajectory.Body
variable {Ω : Type} [MeasurableSpace Ω] {β C δ S R r L D K : ℝ} {a : Contact (ℕ → Ω) β}
  {z z' : ℕ → Ω} {u x : UnitTorus} {p : PT}

def earlierGain (r R δ : ℝ) (T : Op) (L : ℝ) := ‖T‖*Real.exp (-(δ*(R/r/10))) + 2*L

def earlierBill (C β S F V D : ℝ) :=
  S*((2*Reading.pulseCost/β+C)*C*F*V+C^2*D)

theorem earlier_sandwich {T U : Op} (v : State) (hr : 0 < r) (hR : 0 ≤ R)
    (hx : dist x p.1 ≤ R/240) (hy : dist x p.2 ≤ R/240) (hs : a.S ≤ 1)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hV : EarlierOn x R (a.b.V z'-a.b.V z) L) (hT : EarlierOn x R (U-T) K)
    (hf : ∀ u, CompactInput (a.G z (normalPulse a u)) u r (C/a.S) δ) :
    ‖Reading.report a.positive (sandwich a z' v U) p -
      Reading.report a.positive (sandwich a z v T) p‖ ≤
      earlierBill C β a.S (earlierLegFee a z' v U)
        (earlierGain r R δ (a.b.V z'-a.b.V z) L) (earlierGain r R δ (U-T) K) := by
  have ha := a.positive
  have hb := a.pos
  have hh := earlier_marked_change_price a z z' v T U (normalPulse a p.1) (normalPulse a p.2)
    (a.solve z').choose_spec.2 (hf p.1).1 (pulse_norm a hs p.2)
    (hV.compact hr hR hx hδ hL (hf p.1))
    (hV.compact hr hR hy hδ hL (hf p.2))
    (hT.compact hr hR hy hδ hK (hf p.2))
  have hp := Reading.pulseCost_nn
  have hc : 0 ≤ C/a.S := (norm_nonneg _).trans (hf p.1).1
  have hm := earlier_marked_norm a z' v U
  rw [report_normal,report_normal,Shot.entry,Shot.entry,←mul_sub,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have he := hh.trans (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hm (by positivity))) hc))
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ a.S^3)).trans_eq ?_
  unfold earlierBill earlierGain
  field_simp
  ring

end Critical.Shield.Method.Vary.Gauge.Board