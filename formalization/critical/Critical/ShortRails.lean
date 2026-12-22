import Critical.ShortSides

/-! The two regularizing factors on a trajectory are fixed by the
screening multipliers. No choice of a factorization of the potential
or of a bound on either factor is required. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open FixedMass PAM4D MeasureTheory Modes Readout RealAxis
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 160000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (y' : ShortAt b (N^(1/50:ℝ)*w))
  (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

local notation "d₀" => y.random hw h₁ z
local notation "δ₀" => Real.exp (-(b.β*N))


local notation "M₀" => N^(1/50:ℝ)
local notation "Q₀" => HeatVectors.quarter w z

theorem radius_one (b : Record.Band φ W N D ξ a) : 1 ≤ M₀ :=
  Real.one_le_rpow b.param.hn (by norm_num)

private theorem next_time (b : Record.Band φ W N D ξ a) (hw : 0 < w) :
    w^2 ≤ HeatSymbol.time (-Real.log (M₀*w)) := by
  have hm := radius_one b
  rw [HeatVectors.time_eq (mul_pos (zero_lt_one.trans_le hm) hw)]
  exact pow_le_pow_left₀ hw.le (le_mul_of_one_le_left hw.le hm) _

def removal (b : Record.Band φ W N D ξ a) (hw : 0 < w) (z : Record.Box) :=
  HeatVectors.piece z (HeatVectors.time_eq hw).symm.le -
    HeatVectors.piece z (next_time b hw)

theorem removal_norm (b : Record.Band φ W N D ξ a) (hw : 0 < w) (z : Record.Box) :
    ‖removal b hw z‖ ≤ 4 := by
  refine (norm_sub_le _ _).trans ?_
  exact (add_le_add (HeatVectors.piece_norm _ _) (HeatVectors.piece_norm _ _)).trans_eq
    (by norm_num)

theorem factor (ha : reference b.p = HeatVectors.a z) :
    removal b hw z * Q₀ = y.Dstar ∧ Q₀ * removal b hw z = y.Dstar := by
  have he : y.Dstar = ((w^2:ℝ):ℂ) • ((HeatVectors.a z).L (-Real.log w) -
      (HeatVectors.a z).L (-Real.log (M₀*w))) := by
    rw [← ha]
    rfl
  rw [he,removal,sub_mul,mul_sub,smul_sub,
    (HeatVectors.piece_identity _ _).1,(HeatVectors.piece_identity _ _).1,
    (HeatVectors.piece_identity _ _).2,(HeatVectors.piece_identity _ _).2]
  exact ⟨rfl,rfl⟩

open Sides

variable (ω : Ω × ℝ) (B : UnitTorusOperator)

def Lhs := X Q₀ B (HeatVectors.K w z) (y'.upper ω) (removal b hw z)
def Rhs (b : Record.Band φ W N D ξ a) (hw : 0 < w) (z : Record.Box)
    (B : UnitTorusOperator) :=
  Y (HeatVectors.quarter w z) B (HeatVectors.K w z) (HeatVectors.K' w (N^(1/50:ℝ)) z)
    (removal b hw z)

theorem left_eq (ha : reference b.p = HeatVectors.a z) :
    (Sides.T Q₀ B).adjoint * (1 + y'.upper ω * y.Dstar) * (d₀).K =
      y'.Lhs hw z ω B * Q₀ :=
  Sides.left _ _ _ _ _ (HeatVectors.quarter_adjoint _ _) (HeatVectors.quarter_K hw z)
    (y.factor hw z ha).1

theorem right_eq (ha : reference b.p = HeatVectors.a z) :
    (d₀).K * (1 + y.Dstar * (d₀).K') * Sides.T Q₀ B = Q₀ * Rhs b hw z B :=
  Sides.right _ _ _ _ _ (HeatVectors.quarter_K hw z) (y.factor hw z ha).2

theorem lhs_norm {k : ℝ} (hb : ‖B‖ ≤ 1) (hk : 4 ≤ k) (hk' : 4/(10*b.layers.δ) ≤ k) :
    ‖y'.Lhs hw z ω B‖ ≤ k*(1+M₀^2) :=
  Sides.smallLeft (HeatVectors.quarter_norm _ _) hb (HeatVectors.green_norm hw z)
    (removal_norm b hw z) (y'.upper_size hw ω) b.layers.aux.1 hk hk'

theorem rhs_norm {k : ℝ} (hb : ‖B‖ ≤ 1) (hk : 4 ≤ k) :
    ‖Rhs b hw z B‖ ≤ k*(1+M₀^2) :=
  Sides.smallRight (HeatVectors.quarter_norm _ _) hb (HeatVectors.green_norm hw z)
    (removal_norm b hw z) (HeatVectors.upper_norm hw (radius_one b) z) hk

end Critical.ShortTest.ShortAt
