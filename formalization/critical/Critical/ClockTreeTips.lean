import Critical.ClockTreeFold
import Critical.SpatialWeights

/-! Exponential localization of the three heat legs on one side of the connector. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}


open Shield.Alarm.Mass.Force.Mean



open Shield.Alarm.Mass.Force.Mean.Tree PairHeat
namespace Triple



open Quadrature

open Twist


open Trajectory.FirstContact
variable {κ A D' E : ℝ} {w : ℝ}
local notation "r" => Real.exp x

def separation (p : Vertices) (q : Fin 3) (b : Bool) (i : Fin 3) :=
  dist (p (q,b)) (p (i,false)) + dist (p (q,b)) (p (i,true))

theorem separation_nonneg (p : Vertices) (q : Fin 3) (b : Bool) (i : Fin 3) :
    0 ≤ separation p q b i := add_nonneg dist_nonneg dist_nonneg

theorem leaf_power (hk : 0 < κ) (hw : 0 < w) {g : ℝ} (p a b y : UnitTorus)
    (h : g ≤ E + (16*κ)/2 * (dist p y/w)) :
    g+ (-(9*(2*κ))*(dist p y/w) +
      (-(9*(2*κ))*(dist a y/w) + -(9*(2*κ))*(dist b y/w))) ≤
        E - κ*((dist p a+dist p b)/w) + -κ*(dist p y/w) := by
  have ht (z) := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (dist_triangle p y z) hw.le) hk.le
  have h₁ := ht a
  have h₂ := ht b
  rw [dist_comm y a,add_div] at h₁
  rw [dist_comm y b,add_div] at h₂
  rw [add_div]
  linarith only [h,h₁,h₂,mul_nonneg hk.le (div_nonneg (dist_nonneg : 0 ≤ dist p y) hw.le),
    mul_nonneg hk.le (div_nonneg (dist_nonneg : 0 ≤ dist a y) hw.le),
    mul_nonneg hk.le (div_nonneg (dist_nonneg : 0 ≤ dist b y) hw.le)]

theorem leaf_bound (hk : 0 < κ) (ha : HeatBound x (2*κ) A)
    (p : Vertices) (q i : Fin 3) (b : Bool) (ψ : C(UnitTorus,ℝ))
    (h : ∀ y, ψ y ≤ E+(16*κ)/2*(dist (p (q,b)) y/r)) :
    ∀ᵐ y ∂(volume : Measure UnitTorus), ‖Decay.weight ψ (tip x p q b {i}) y‖ ≤
      ((A/r^4)^3*Real.exp (E-κ*(separation p q b i/r)))*Real.exp (-κ*(dist (p (q,b)) y/r)) := by
  filter_upwards [torusMultiplication_coe (unitTorusExponentialWeight ψ) (tip x p q b {i}),
    tip_ae x p q b {i}] with y hy he
  rw [Decay.weight,hy,norm_mul,he]
  change ‖(Real.exp (ψ y):ℂ)‖ * ‖leaves x p q b {i} y‖ ≤ _
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,leaves,Finset.prod_singleton,
    norm_mul,norm_mul]
  have hA := zero_le_one.trans ha.large
  have hh (u) := (norm_nonneg _).trans (ha.bound u y)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (ha.bound _ y)
    (mul_le_mul (ha.bound _ y) (ha.bound _ y) (norm_nonneg _) (hh _))
    (by positivity) (hh _)) (Real.exp_pos _).le).trans ?_
  have hp := Real.exp_le_exp.mpr (leaf_power hk (Real.exp_pos x) (p (q,b))
    (p (i,false)) (p (i,true)) y (h y))
  simp only [Real.exp_add] at hp
  unfold separation
  linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ (A/r^4)^3 by positivity)]

theorem tips (hk : 0 < κ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {x A E : ℝ}, HeatBound x (2*κ) A →
      ∀ (p : Vertices) (q i : Fin 3) (b : Bool) (ψ : C(UnitTorus,ℝ)),
      (∀ y, ψ y ≤ E+(16*κ)/2*(dist (p (q,b)) y/Real.exp x)) →
      ‖Decay.weight ψ (tip x p q b {i})‖ ≤
        B*A^3/(Real.exp x)^10 * Real.exp (E-κ*(separation p q b i/Real.exp x)) := by
  obtain ⟨B,hB,h⟩ := Spatial.weighted_integral hk
  refine ⟨B,hB,?_⟩
  intro x A E ha p q i b ψ hg
  have hA := zero_le_one.trans ha.large
  refine (h (Real.exp_pos x) (by positivity) _ _ (leaf_bound hk ha p q i b ψ hg)).trans_eq ?_
  field_simp
  ring

end Triple
end Critical.TwoLoop.Physical.Character

