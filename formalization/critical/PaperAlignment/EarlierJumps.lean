import PaperAlignment.EarlierSandwich

/-! Two-sample response of a bounded insertion in physical units. -/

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

theorem earlier_jump_eq (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (T : Op) (p : PT) :
    Reading.report a.positive (sandwich a z 0 T) p = -Reading.jump a z T p := by
  have hh (f : UnitTorusDomain) : kineticJet (0:State) f = 0 := by
    have hu := kineticJet_bound (0:State) f
    rw [map_zero,norm_zero,mul_zero,zero_mul] at hu
    exact norm_le_zero_iff.mp hu
  rw [report_normal,Shot.entry,hh,zero_add,Reading.jump,
    normalPulse,normalPulse,map_smul,map_smul,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.ofReal_inv,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_pow]
  unfold Reading.pulse
  ring

theorem earlier_jump {T U : Op} (hr : 0 < r) (hR : 0 ≤ R)
    (hx : dist x p.1 ≤ R/240) (hy : dist x p.2 ≤ R/240) (hs : a.S ≤ 1)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hV : EarlierOn x R (a.b.V z'-a.b.V z) L) (hT : EarlierOn x R (U-T) K)
    (hf : ∀ u, CompactInput (a.G z (normalPulse a u)) u r (C/a.S) δ) :
    ‖Reading.jump a z' U p - Reading.jump a z T p‖ ≤
      earlierBill C β a.S (a.S*‖U‖/β)
        (earlierGain r R δ (a.b.V z'-a.b.V z) L) (earlierGain r R δ (U-T) K) := by
  have hh := earlier_sandwich 0 hr hR hx hy hs hδ hL hK hV hT hf
  rw [earlier_jump_eq,earlier_jump_eq,neg_sub_neg,norm_sub_rev,earlierLegFee,map_zero,norm_zero,
    mul_zero,zero_add] at hh
  exact hh

theorem earlier_jumps_outer {T U : Op} (hr : 0 < r) (hR : 0 ≤ R)
    (hx : dist x p.1 ≤ R/240) (hy : dist x p.2 ≤ R/240) (hs : a.S ≤ 1)
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hV : EarlierOn x R (a.b.V z'-a.b.V z) L)
    (hf : ∀ u, CompactInput (a.G z (normalPulse a u)) u r (C/a.S) δ) :
    ‖Reading.jump a z' U p - Reading.jump a z T p - Reading.jump a z' (U-T) p‖ ≤
      a.S*((2*Reading.pulseCost/β+C)*C*(a.S*‖T‖/β)*
        earlierGain r R δ (a.b.V z'-a.b.V z) L) := by
  have hh := earlier_jump hr hR hx hy hs hδ hL le_rfl hV
    (EarlierOn.zero_of_equal (T:=T) fun _ _ => rfl) hf
  have he : Reading.jump a z' (U-T) p = Reading.jump a z' U p - Reading.jump a z' T p := by
    rw [Reading.jump,Reading.jump,Reading.jump,ContinuousLinearMap.sub_apply,inner_sub_right,mul_sub]
  rw [he,show ∀ x y z : ℂ, x-y-(x-z)=z-y from fun _ _ _ => by abel]
  simpa only [earlierBill, earlierGain,sub_self,norm_zero,zero_mul,mul_zero,add_zero] using hh

end Critical.Shield.Method.Vary.Gauge.Board