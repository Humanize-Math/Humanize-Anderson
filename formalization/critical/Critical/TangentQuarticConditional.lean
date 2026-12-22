import Critical.TangentQuarticRestricted
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance slotQuarticConditionalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance slotQuarticConditionalProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


variable {J θ σ γ : ℝ}




open Stay Alarm.OffBall.Source
variable [IsProbabilityMeasure μ] {D c : ℝ} {y : Contact Z β}

theorem restricted_raw (hg : y.a = matrixHeat G hG)
    (hB : 0 ≤ B) (hV : ∀ z, ‖y.b.V z‖ ≤ B) (hA : 0 ≤ A)
    {E : Set Z} (he : MeasurableSet E) (hw : 0 < w) (hs : y.S = w^2)
    (hp : ∀ x v, (∫ z in E, (w^6*
      ‖physicalHeatSmoothedKernel y.eighth (y.field z) (x,v)‖)^58 ∂μ) ≤ A)
    (x v : UnitTorus) :
    (∫ z in E, (w^4*‖y.rawKernel (le_refl (1/4:ℝ)) z (x,v)‖)^58 ∂μ) ≤ A := by
  let L := A/(w^6)^58
  have hL : 0 ≤ L := by unfold L; positivity
  have hn := y.positive
  have hb := y.pos
  have hh (u : UnitTorusL2)
      (hp : ∀ x, (∫ z in E,
        ‖⟪physicalHeatVector y.eighth x,y.field z u⟫_ℂ‖^58 ∂μ) ≤ L)
      (x : UnitTorus) : (∫ z in E, ‖⟪y.reducedVector x,y.field z u⟫_ℂ‖^58 ∂μ) ≤ L :=
    restricted_contraction (y.contract_eighth hG hg) (y.field_meas u) (y.field_bound hB hV u)
      (by positivity) hL he hp x
  have heq (z : Z) (u v : UnitTorusL2) :
      ‖⟪u,y.field z v⟫_ℂ‖ = ‖⟪v,y.field z u⟫_ℂ‖ := by
    conv_rhs => rw [← Complex.norm_conj,inner_conj_symm,y.field_symmetric]
  simp_rw [mul_pow (w^6),integral_const_mul,physicalHeatSmoothedKernel] at hp
  have hu (s : UnitTorus) : (∫ z in E,
      ‖⟪y.reducedVector v,y.field z (physicalHeatVector y.eighth s)⟫_ℂ‖^58 ∂μ) ≤ L :=
    hh _ (fun t => (le_div_iff₀' (by positivity)).mpr (hp t s)) v
  simp_rw [y.quarter_field,norm_mul,Complex.norm_real,Real.norm_of_nonneg hn.le,
    ← mul_assoc (w^4) y.S,show w^4*y.S = w^6 by rw [hs]; ring,
    mul_pow (w^6),integral_const_mul]
  rw [←le_div_iff₀' (by positivity)]
  refine hh _ ?_ x
  intro t
  simp_rw [heq _ _ (y.reducedVector v)]
  exact hu t

end Critical.Shield.Spatial.Quartic
