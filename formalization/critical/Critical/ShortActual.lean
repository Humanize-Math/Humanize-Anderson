import Critical.ShortAt
import Critical.ShortLift
import Critical.ShortRandom
import Critical.HeatVectors

/-! Section 13. Evaluate the perturbation, its two contractions and
the lifted equation on the physical sample, with the same scaling w
at both endpoints. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open FixedMass PAM4D MeasureTheory Modes Readout
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

def random : Random (Ω × ℝ) :=
  Random.ofSample (b.atLayer y.m) (HeatVectors.K w z) (HeatVectors.P w z)
    (ShortLift.R w ((HeatVectors.a z).shortGreen (-Real.log (N^(1/50:ℝ)*w))))
    (heatVector hw h₁ z) (HeatVectors.ψ hw h₁ z) w y.G (PositiveEnd.inverse b)
    y.measurable (PositiveEnd.measurable b)

def lift (ω : Ω × ℝ) : UnitTorusDomain :=
  ShortLift.hDomain (y.inverse ω) (y.U ω) (HeatVectors.ψ_domain hw h₁ z)

def defect (ω : Ω × ℝ) :=
  ShortLift.e w (PositiveEnd.T b ω) (HeatVectors.a z).D (y.U ω) (y.lift hw h₁ z ω)

theorem expansion (ha : reference b.p = HeatVectors.a z) (ω : Ω × ℝ) :
    let d := y.random hw h₁ z
    Expansion d.K d.P (d.R ω) (d.V ω) d.K' d.f d.ψ
      (y.lift hw h₁ z ω : UnitTorusL2) (y.defect hw h₁ z ω) := by
  let d := y.random hw h₁ z
  have ht := y.apply ω
  rw [ha] at ht
  exact ShortLift.expansion (K₀ := (HeatVectors.a z).shortGreen (-Real.log w))
    (P := HeatVectors.P w z) (D := (HeatVectors.a z).D)
    (L := (HeatVectors.a z).L (-Real.log w)) (U := y.U ω)
    (T₁ := PositiveEnd.T b ω) d.K' hw (HeatVectors.K_adjoint w z)
    (HeatVectors.P_adjoint w z) (PositiveEnd.adjoint b y.evolution ω)
    (y.inverse ω) (PositiveEnd.inverse_spec b y.evolution ω) ht
    (fun v => HeatVectors.K_green z _ v v.property)
    (HeatVectors.L_green z _) (HeatVectors.ψ_domain hw h₁ z)
    (HeatVectors.ψ_solve hw h₁ z).symm (HeatVectors.K_heatVector hw h₁ z)

theorem eval (ω : Ω × ℝ) :
    (y.random hw h₁ z).Z ω =
      ((heatFamily hw h₁).translates z).eval (PositiveEnd.inverse b ω) 0 := by
  refine (y.random hw h₁ z).eval_eq ((heatFamily hw h₁).translates z) ?_ rfl ω
  change heatVector hw h₁ z = torusTranslationIsometry 0 (heatVector hw h₁ z)
  symm
  apply Lp.ext
  simpa using torusTranslationIsometry_coe 0 (heatVector hw h₁ z)

end Critical.ShortTest.ShortAt
