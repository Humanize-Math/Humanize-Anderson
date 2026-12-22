import Critical.TransitArcCellResponse

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout Modes Decay
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance arcCellJetInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 560000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M δ w κ : ℝ}

open Trajectory.FirstContact.Outer.Residual


variable {G G' : KineticMatrix}

variable {e : Modes.Sample Ω} {r h J C B : ℝ}
local instance arcCellJetSep : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2


variable {L : Coordinates.Kinetic}

theorem ShortBase.time_norm (hd : ShortBase d G t) (ht : 0 < t)
    (ha : ‖a‖ ≤ 1/8) (z : Ω) : ‖reaction d t a z‖ ≤ 4*t :=
  ((hd.secure ht ha).solve z).2.trans_eq (by ring)

theorem ShortBase.control_jet (hd : ShortBase d G t) (hs : ShortRate Ω w t C κ)
    (ha : ‖a‖ ≤ 1/32) (hl : ‖L‖ ≤ 1) (z : Ω) :
    let S := reaction d t a z
    let Q := S * (screenJet t a L * S)
    ‖Q‖ ≤ w^2*4259840 ∧ Approximable Q w 4259840 C κ (1/32) := by
  intro S Q
  have ht := hs.time
  have hx : ‖a‖ ≤ 1/8 := ha.trans (by norm_num)
  have hr := hd.time_norm ht hx z
  constructor
  · have hb : ‖screenJet t a L‖ ≤ 128/t :=
      (jet_link ht hx L).trans (div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (by norm_num) hl) ht.le)
    refine (screenStep_triple hr hb hr).trans ?_
    have he : 4*t*(128/t*(4*t)) = 2048*t := by field_simp; ring
    rw [he]
    linarith only [hs.small,ht]
  intro h hh hu
  have hy := arc_line_size ha hl ⟨hh.le,hu⟩
  let T := reaction d t (a + h • L) z
  refine ⟨T,S,h⁻¹,hd.rapid hs hy z,hd.rapid hs hx z,by rw [abs_inv,abs_of_pos hh,one_div],?_⟩
  have he := screenStep_identity (hd.secure ht hx) (hd.secure ht hy) z
  have hb : ‖Q - ((h⁻¹:ℝ):ℂ) • (S-T)‖ ≤ w^2*4259840*h := by
    refine (screenStep_price ht hh hr (hd.time_norm ht hy z) (screenStep_bound ht ha hl hh hu)
      (screenStep_error ht ha hl hh hu) he).trans ?_
    rw [mul_comm (4259840:ℝ) t]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs.small (by norm_num)) hh.le
  intro f
  exact (Q - ((h⁻¹:ℝ):ℂ) • (S-T)).le_of_opNorm_le hb f

theorem ShortBase.rapid_jet (hd : ShortBase d G t) (hs : ShortRate Ω w t C κ)
    (ha : ‖a‖ ≤ 1/32) (hl : ‖L‖ ≤ 1) (z : Ω) :
    let S := reaction d t a z
    Rapid (S * (screenJet t a L * S)) w (approxFee 4259840 C (1/32)) (κ/2) := by
  obtain ⟨hn,hq⟩ := hd.control_jet hs ha hl z
  intro S x f hf
  exact hq.rapid hs.positive (by norm_num) hs.cost (by norm_num) hs.decay hn hf

end Critical.LinearFlow.Meter
