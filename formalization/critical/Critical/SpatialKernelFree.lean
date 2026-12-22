import Critical.SpatialKernelReady
import Critical.JointHighProbe
import FixedMass.RareOrdinaryBoundedFormDomain

/-! Identification of the zero-profile resolvent on the heat probes. -/
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {Wn : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Method Set
variable {x : UnitTorus} {E F : Set (Space Ω)}
  {T D b γ κ K c R : ℝ} {h : ℕ}



open Alarm.OffBall Alarm.OffBall.Source Method.MeanPath
variable {J : ℝ} {rates : Contact.Rates} {e : TailRange}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {α : ℕ → ℝ} {U Y : ℕ → Set (Space Ω)}
open Point.High
variable {z : ℕ → Space Ω} {r : Series v z} {f : EuclideanRealL2}

theorem FlatLimit.heat (h : FlatLimit r) (ht : TalentiSharpSobolev4)
    {y : Coordinates 4} (hτ : 0 < τ) (p : Point.High.Probe τ y) : r.R 0 p.P = p.K := by
  have hz : ⇑(0 : EuclideanRealL2) =ᵐ[volume] fun _ => 0 :=
    Lp.coeFn_zero ℝ 2 (volume : Measure (Coordinates 4))
  have he (f : EuclideanRealL2) (k : RareWeakPDETest) :
      ⟪k.negativeLaplacianAsLp,r.R 0 f⟫_ℝ + ⟪k.asLp,Point.High.correction (r.R 0 f)⟫_ℝ -
        (∫ x,(0 : EuclideanRealL2) x*k.value x*r.R 0 f x) = ⟪k.asLp,f⟫_ℝ := by
    rw [integral_eq_zero_of_ae, sub_zero]
    · exact h f k
    filter_upwards [hz] with x hx
    simp [hx]
  have hb : ∀ᵐ x ∂(volume : Measure (Coordinates 4)), |(0 : EuclideanRealL2) x| ≤ 0 := by
    filter_upwards [hz] with x hx
    simp [hx]
  have hl := rareOrdinary_form_domain_of_bounded_weak_equations ht (r.R 0)
    Point.High.correction 0 hb (fun f => he f.asLp)
  have hc : Real.sqrt (∫ x, ((0 : EuclideanRealL2) x)^2) ≤ (1-(1:ℝ))*Real.sqrt sobolevSq := by
    rw [integral_eq_zero_of_ae]
    · simp
    filter_upwards [hz] with x hx
    simp [hx]
  have hf : ⇑(0 : EuclideanRealL2) =ᵐ[volume] fun x => (0 : EuclideanRealL2) x*p.K x := by
    filter_upwards [hz] with x hx
    simp [hx]
  simpa only [map_zero,add_zero] using rareOrdinary_resolvent_identity_of_weak_probes ht
    (r.R 0) Point.High.correction 0 zero_lt_one le_rfl hc
    (rareEuclideanCorrection_form_nonneg zero_lt_one) he hl p.P p.K 0
    (memLp_four_of_euclideanHeat4_coe hτ y p.K p.kernel) p.test hf

end Critical.Shield.Spatial
