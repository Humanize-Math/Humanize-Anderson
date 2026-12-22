import Critical.ShortContractions
import Critical.ShortStrip

/-! Testing the actual smoothed effective kernel.
The auxiliary Random record only encodes the two scalar contractions.
Its K slot records the short Green operator, and its J slot is the
stripped quadratic form. Neither inverse is used in this record. -/
noncomputable section
namespace Critical.ShortTest
open FixedMass PAM4D MeasureTheory Modes Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000


namespace Random
variable {Ω : Type*} [MeasurableSpace Ω] (d : Random Ω)
  (S H : UnitTorusOperator) (f : UnitTorusL2)

def smoothed : Random Ω where
  K := d.K
  P := 1
  K' := H-d.K
  f := d.f
  ψ := f
  w := 1
  U x := -(S*d.V x*S)
  G _ := 0
  S _ := 0
  mu u := (S.continuous.measurable.comp (d.measurableV (S u))).neg
  mg := measurable_const
  ms := measurable_const

theorem smoothed_V (x : Ω) : (d.smoothed S H f).V x = S*d.V x*S := by
  simp [V,smoothed]

theorem smoothed_J : (d.smoothed S H f).J = H := by
  simp [J,smoothed]

variable {S H f}

theorem smoothed_X (H : UnitTorusOperator) (ha : S.adjoint = S) (hf : S f = d.ψ) :
    (d.smoothed S H f).X = d.X := by
  funext x
  rw [X,smoothed_V]
  change (⟪f,S (d.V x (S f))⟫_ℂ).re = _
  rw [← ContinuousLinearMap.adjoint_inner_left,ha,hf]
  rfl

theorem smoothed_Q (ha : S.adjoint = S) (hf : S f = d.ψ) (hj : S*H*S = d.J) :
    (d.smoothed S H f).Q = d.Q := by
  funext x
  change (d.smoothed S H f).form ((d.smoothed S H f).V x f) ((d.smoothed S H f).V x f) = _
  rw [form,smoothed_J,smoothed_V]
  change (⟪S (d.V x (S f)),H (S (d.V x (S f)))⟫_ℂ).re = _
  rw [← ContinuousLinearMap.adjoint_inner_right,ha,hf]
  change (⟪d.V x d.ψ,(S*H*S) (d.V x d.ψ)⟫_ℂ).re = _
  rw [hj]
  rfl

theorem smoothed_bound (H : UnitTorusOperator) (f : UnitTorusL2) (hs : ‖S‖ ≤ 1)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖d.V x‖ ≤ C) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖(d.smoothed S H f).V x‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := hb
  refine ⟨C,hC,fun x => ?_⟩
  rw [smoothed_V]
  have he := (norm_mul_le _ _).trans (mul_le_mul hs (h x) (norm_nonneg _) zero_le_one)
  exact (norm_mul_le _ _).trans ((mul_le_mul he hs (norm_nonneg _) (by positivity)).trans_eq
    (by ring))

end Random
namespace ShortAt

variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

local notation "d₀" => y.random hw h₁ z
local notation "hM" => Real.rpow_pos_of_pos (zero_lt_one.trans_le b.param.hn) (1/50:ℝ)

def heated :=
  (d₀).smoothed (HeatVectors.quarter w z) (HeatVectors.stripped hw hM z)
    (HeatVectors.preProfile hw h₁ z)

local notation "e₀" => y.heated hw h₁ z
open HeatVectors

theorem heated_V (x : Ω × ℝ) :
    (e₀).V x = quarter w z * (d₀).V x * quarter w z :=
  (d₀).smoothed_V _ _ _ _

theorem heated_X : (e₀).X = (d₀).X :=
  (d₀).smoothed_X _ (quarter_adjoint w z) (restore_profile hw z h₁)

theorem heated_Q : (e₀).Q = (d₀).Q :=
  (d₀).smoothed_Q (quarter_adjoint w z) (restore_profile hw z h₁) (restored hw hM z)

theorem heated_signal {μ : Measure (Ω × ℝ)} [IsProbabilityMeasure μ] {k ρ c : ℝ}
    (h : KernelTests (e₀) μ hw z N k ρ) (hc : 0 < c) (hρ : 0 < ρ)
    (hK : c ≤ (⟪ψCube hw h₁ z,HeatVectors.K w z (ψCube hw h₁ z)⟫_ℂ).re)
    (hs : 7*(k*N^(-1/100:ℝ)) ≤ c*ρ^2) :
    Third.Signal ((d₀).cubic μ) ((d₀).mixed μ (d₀).Q) (signalSize c ρ / N)
      (Third.coefficient * (signalSize c ρ)^2/16) N⁻¹ := by
  have hp : (e₀).J.IsPositive := by
    rw [heated,Random.smoothed_J]
    exact stripped_positive hw hM z
  have hV : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖(e₀).V x‖ ≤ C :=
    (d₀).smoothed_bound _ _ (quarter_norm _ _) (y.V_bound hw h₁ z)
  have he := (h.cumulants hw h₁ z rfl).signal hV hp (zero_lt_one.trans_le b.param.hn)
    hc hρ hK hs
  simpa only [Random.cubic,Random.mixed,y.heated_X hw h₁ z,y.heated_Q hw h₁ z] using he

end ShortAt
end Critical.ShortTest
