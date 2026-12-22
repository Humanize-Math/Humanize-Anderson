import Critical.ShortRunCalm

/-! The only estimate needed for the inserted potential in the short
resolvent identity is an exterior tail of the unperturbed input.
Separation, operator size and inactivity follow from the mesh. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open FixedMass PAM4D MeasureTheory Modes Readout Shield.Alarm Filter
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (y' : ShortAt b (N^(1/50:ℝ)*w))


variable (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)
local notation "d₀" => y.random hw h₁ z
local notation "Q₀" => HeatVectors.quarter w z

def Distant (ω : Ω × ℝ) (T : UnitTorusOperator) (c : ℝ) : Prop :=
  ∀ f : UnitTorusL2,
    Real.sqrt (∫ x in (shortBall N w)ᶜ, ‖(((d₀).W ω * (1 + y.Dstar * (d₀).K') * T) f) x‖^2
      ∂(volume : Measure UnitTorus)) ≤ Real.exp (-(c*N^2)) * ‖f‖

def BoxBounds (ω : Ω × ℝ) (u : UnitTorusL2) (K c : ℝ) : Prop :=
  ∃ B C : UnitTorusOperator, ‖B‖ ≤ 1 ∧
    Nonempty (Block (Sides.T Q₀ B) ((d₀).R ω) (y'.upper ω) N K) ∧
    Nonempty (Middle C (Q₀*(d₀).V ω*Q₀) N K) ∧
    Rows (Lhs (w := w) y' hw z ω B) (Rhs b hw z B) C N K ∧
    y.Distant hw h₁ z ω (Sides.T Q₀ B) c ∧
    Nonempty (y.Tail hw h₁ z ω B u K) ∧ Nonempty (y.Defect hw h₁ z ω K)

variable {y y' hw h₁ z} {ω : Ω × ℝ} {K c : ℝ} {u : UnitTorusL2}

theorem BoxBounds.local_bounds (h : y.BoxBounds y' hw h₁ z ω u K c)
    (hq : y.Quiet y' ω) (hk : Enough b.layers.δ K)
    (hp : (b.layers.k:ℝ) + 4*b.layers.B + (10*b.layers.δ)⁻¹ + N ≤ c*N^2) :
    y.LocalBounds y' hw h₁ z ω u K := by
  obtain ⟨B,C,hb,h₁',h₂,h₃,h₄,h₅,h₆⟩ := h
  refine ⟨B,C,hb,h₁',h₂,h₃,⟨⟨shortBall N w,outerBall N w,measurableSet_closedBall,
    measurableSet_closedBall,hq.order,hq.apart,hq.silent,c,hp,?_,h₄⟩⟩,h₅,h₆⟩
  exact (Sides.T_norm (HeatVectors.quarter_norm _ _) hb).trans (by linarith only [hk.large])

end Critical.ShortTest.ShortAt
