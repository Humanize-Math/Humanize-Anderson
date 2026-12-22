import Critical.ShortCut
import Critical.ShortPower

/-! The localized norm estimate of Section 13 with both spatial
cutoffs visible. The small norm is needed only for the restriction
of S V S. The errors from the two exterior tails are charged separately. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open FixedMass PAM4D MeasureTheory Modes Readout
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 160000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (y' : ShortAt b (N^(1/50:ℝ)*w))
  (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

local notation "d₀" => y.random hw h₁ z
local notation "δ₀" => Real.exp (-(b.β*N))

structure Localized (ω : Ω × ℝ) (K F : ℝ) where
  T : UnitTorusOperator
  S : UnitTorusOperator
  C : UnitTorusOperator
  X : UnitTorusOperator
  Y : UnitTorusOperator
  u : UnitTorusL2
  left : T.adjoint * (1 + y'.upper ω * y.Dstar) * (d₀).K = X*S
  right : (d₀).K * (1 + y.Dstar * (d₀).K') * T = S*Y
  smallLeft : ‖X‖ ≤ K*(1+(N^(1/50:ℝ))^2)
  smallRight : ‖Y‖ ≤ K*(1+(N^(1/50:ℝ))^2)
  block : ‖T.adjoint * ((d₀).R ω-y'.upper ω) * T‖ ≤ K*N^(-1/50:ℝ)
  middle : ‖C*(S*(d₀).V ω*S)*C‖ ≤ K*N^(-2/5:ℝ)
  exterior : (‖X-X*C‖ * ‖Y‖ + ‖X*C‖ * ‖Y-C*Y‖) * ‖S*(d₀).V ω*S‖ ≤ K*N^(-1/50:ℝ)
  changes : ‖T.adjoint * (y'.upper ω * y.Ustar y' ω * (d₀).W ω *
    (1 + y.Dstar * (d₀).K')) * T‖ ≤ K*N^(-1/50:ℝ)
  weighted : ‖u‖^2 ≤ b.p.g^2*F
  truncate : ‖(d₀).R ω-(d₀).K'‖ * (‖(d₀).P ((d₀).V ω (d₀).ψ)‖ + ‖T u‖) *
    ‖(d₀).P ((d₀).V ω (d₀).ψ) - T u‖ ≤ w/δ₀
  initial : ‖(d₀).f + (d₀).P ((d₀).V ω (d₀).ψ)‖ ≤ K
  defect : ‖y.defect hw h₁ z ω‖ ≤ K*(w/δ₀)^4

variable {y y' hw h₁ z} {ω : Ω × ℝ} {K F : ℝ}

theorem Localized.operator (l : y.Localized y' hw h₁ z ω K F)
    (ha : reference b.p = HeatVectors.a z) (hk : 0 ≤ K) :
    ‖l.T.adjoint * ((d₀).R ω-(d₀).K') * l.T‖ ≤ (3*K+4*K^3)*N^(-1/50:ℝ) := by
  let M := K*(1+(N^(1/50:ℝ))^2)
  have hn := zero_lt_one.trans_le b.param.hn
  have hm : 0 ≤ M := by unfold M; positivity
  have hmid := (mul_le_mul
    (mul_le_mul l.smallLeft l.middle (norm_nonneg _) hm) l.smallRight (norm_nonneg _)
      (mul_nonneg hm (by positivity))).trans (middle_cost b.param.hn hk)
  exact (y.smoothCut y' hw h₁ z ha ω l.C l.left l.right).trans
    ((add_le_add l.block (add_le_add (add_le_add hmid l.exterior) l.changes)).trans_eq (by ring))

theorem Localized.error (l : y.Localized y' hw h₁ z ω K F)
    (ha : reference b.p = HeatVectors.a z) (hk : 0 ≤ K) (hF : 1 ≤ F)
    (hp : Paid N K b.layers.δ w δ₀) :
    (d₀).error ω (y.defect hw h₁ z ω) l.T l.u ≤ N^(-1/50:ℝ)*b.p.g^2*(fee K*F) := by
  have hn := zero_lt_one.trans_le b.param.hn
  obtain ⟨he,hc⟩ := hp.tail b.param.hn (coupling_lower b)
  have hh := (defect_cost (Real.exp_pos _) hw b.layers.aux.1 hk l.initial
    (y.R_size hw h₁ z ω) l.defect (norm_nonneg _) (norm_nonneg _)).trans hc
  have hm := mul_le_mul (l.operator ha hk) l.weighted (sq_nonneg _) (by positivity)
  have hL : N^(-1/50:ℝ)*b.p.g^2 ≤ N^(-1/50:ℝ)*b.p.g^2*F :=
    le_mul_of_one_le_right (by positivity) hF
  refine (add_le_add (add_le_add hm (l.truncate.trans (he.trans hL))) (hh.trans hL)).trans_eq ?_
  unfold fee
  ring

end Critical.ShortTest.ShortAt
