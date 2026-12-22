import Critical.AnnulusBallGuard

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusBallDiscountInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 390000
set_option synthInstance.maxHeartbeats 96000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Alarm.OffBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Room
open Tangent Even
variable {h : s.Room w} {l : ℕ} {a c κ : ℝ} {D v : ℕ}
local notation "r" => Real.sqrt (s.grid.t (l+1))

def PiecesAt (s : Gauge W φ m B A) (l : ℕ) (D v : ℕ) (c a : ℝ)
    (F : (ℕ → Ω) → ℝ) :=
  Pieces W (Real.sqrt (s.grid.t (l+1))/A^20) 128 F (A^D*a)
    (Real.exp (c*A)*a) ((A^(36+v))⁻¹*a)

def Discount (h : s.Room w) (l D v : ℕ) (c : ℝ) :=
  ∀ {a : ℝ}, 0 ≤ a → ∀ {F : (ℕ → Ω) → ℝ}, Measurable F → PiecesAt s l D v c a F →
    ∀ x, Bound ν₀ 128 ((h.touch l x).indicator F) ((A^(32+v))⁻¹*a)

theorem discount (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hκ : 0 < κ) (D v : ℕ) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {w : Input} {l j : ℕ} {c : ℝ} (h : s.Room w),
      h.RawCells j κ (256*((c+1)+2)) → l < j → j ≤ s.grid.k →
      s.buffer ≤ κ*Real.sqrt (s.grid.t (l+1)) → h.Discount l D v c := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑v) 1
    (by norm_num)).eventually (ge_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [Even.fee_factor hκ (D+v),ball_power hκ,ht] with A he hw hg
  intro s w l j c h hr hl hj hb a ha F hf hp x
  have hu := s.pos
  have hv : A^v ≤ Real.exp A := by
    simpa only [Real.rpow_natCast,neg_one_mul,Real.exp_neg,←div_eq_mul_inv,
      div_le_one (Real.exp_pos _)] using hg
  let b := (A^v)⁻¹*a
  have hn : 0 ≤ b := by unfold b; positivity
  have hi : Pieces W (κ*Real.sqrt (s.grid.t (l+1))) 128 F (A^(D+v)*b)
      (Real.exp ((c+1)*A)*b) ((A^36)⁻¹*b) := by
    unfold b
    rw [pow_add,mul_assoc,mul_inv_cancel_left₀ (by positivity : A^v ≠ 0)]
    have hh := pieces_mono hp (hw _)
    obtain ⟨Λ,m₀,π,Y,R,hY,hy,h₁,h₂,h₃,h₄,h₅⟩ := hh
    refine ⟨Λ,m₀,π,Y,R,hY,hy,h₁,h₂,fun i => (h₃ i).mono ?_,h₄.mono (le_of_eq ?_),h₅⟩
    · rw [add_mul,one_mul,Real.exp_add,mul_assoc]
      exact mul_le_mul_of_nonneg_left (show a ≤ Real.exp A*((A^v)⁻¹*a) by
        rw [←mul_assoc, ←div_eq_mul_inv]
        exact le_mul_of_one_le_left ha ((one_le_div (by positivity)).mpr hv))
        (Real.exp_pos _).le
    rw [pow_add,mul_inv, mul_assoc]
  have h' := hr.touch_fee hl hj hb hf x hn hi (he hn)
  rwa [show (A^32)⁻¹*b=(A^(32+v))⁻¹*a by unfold b;rw [pow_add,mul_inv,mul_assoc]] at h'

end Room

end Gauge
end Critical.Shield.Method.Vary

