import Critical.TangentQuarticRegions
import Critical.SpatialCarry
import Critical.SeedVolume
noncomputable section
namespace Critical.Shield.Spatial.Quartic
open ProbabilityTheory Set PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance slotQuarticMassFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance slotQuarticMassProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000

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




theorem partition_cells {n : ℕ} (hn : 0 < n) :
    ∃ f : UnitTorus → MeshIndex n, Measurable f ∧
      ∀ x, dist x (unitScreeningGridCentre n (f x)) ≤ 1/(n:ℝ) := by
  classical
  letI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨a,ha⟩ := exists_surjective_nat (MeshIndex n)
  let p (x : UnitTorus) (i : ℕ) := x ∈ Metric.closedBall (unitScreeningGridCentre n (a i)) (1/(n:ℝ))
  have hp (x : UnitTorus) : ∃ i, p x i := by
    obtain ⟨u,hu⟩ := unitScreeningGrid_cover hn x
    obtain ⟨i,rfl⟩ := ha u
    exact ⟨i,hu⟩
  have hm : Measurable (fun x => Nat.find (hp x)) :=
    measurable_find hp (fun _ => Metric.isClosed_closedBall.measurableSet)
  exact ⟨fun x => a (Nat.find (hp x)),(measurable_of_countable a).comp hm,
    fun x => Metric.mem_closedBall.mp (Nat.find_spec (hp x))⟩

theorem window_L1 (hξ : 0 < ξ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {R : ℝ}, 0 < R → ∀ y : UnitTorus,
      (∫ x, window (ξ/(6*R)) x y) ≤ D*R^4 := by
  obtain ⟨D,hD,hd⟩ := exists_integral_unitTorus_radial_exp_le (by positivity : 0 < ξ/6)
  refine ⟨D,hD,?_⟩
  intro R hR y
  let f (x : UnitTorus) := window (ξ/(6*R)) x y
  change (∫ x, f x) ≤ _
  rw [← integral_add_left_eq_self (μ:=ν) f y]
  have hx (x : UnitTorus) : f (y+x) = Real.exp (-(ξ/6*(dist x 0/R))) := by
    unfold f window
    rw [show dist (y+x) y = dist x 0 by simpa only [add_zero] using dist_add_left y x 0]
    congr 1
    ring
  simpa only [hx] using hd hR

variable {I : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem mass_formula {f : UnitTorus → I} (hm : Measurable f) (g : I → ℝ)
    {Y : UnitTorus → ℝ} (hY : Integrable Y ν) :
    Integrable (fun x => g (f x)*Y x) ν ∧
    (∫ x, g (f x)*Y x) = ∑ i, (∫ x in f ⁻¹' {i}, Y x)*g i := by
  classical
  have hc (i : I) := (measurableSet_singleton i).preimage hm
  let U (i : I) := (f ⁻¹' {i}).indicator (fun x => Y x*g i)
  have he (x : UnitTorus) : g (f x)*Y x = ∑ i, U i x := by
    simp [U,Set.indicator,mul_comm]
  have hi (i : I) : Integrable (U i) ν := (hY.mul_const _).indicator (hc i)
  simp_rw [he]
  refine ⟨integrable_finset_sum _ (fun i _ => hi i),?_⟩
  rw [integral_finset_sum _ (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold U
  rw [integral_indicator (hc i),integral_mul_const]

theorem mass_limit {n : ℕ} {f : UnitTorus → MeshIndex n}
    (hm : Measurable f) (hs : 0 < s)
    (hu : ∀ x, dist x (unitScreeningGridCentre n (f x)) ≤ s)
    (hξ : 0 < ξ) (hr : 0 < r) (y : UnitTorus) :
    let Y (x : UnitTorus) := window (ξ/(6*r)) x y
    let W (i : MeshIndex n) := ∫ x in f ⁻¹' {i}, Y x
    (∀ i, 0 ≤ W i ∧ W i ≤ (4*s)^4) ∧ (∑ i, W i) = ∫ x, Y x := by
  intro Y W
  have hc : Continuous Y := by unfold Y window; fun_prop
  have hY := hc.integrable_of_hasCompactSupport (μ:=ν) (HasCompactSupport.of_compactSpace _)
  constructor
  · intro i
    refine ⟨integral_nonneg (fun _ => window_nn _ _ _),?_⟩
    have hh : f ⁻¹' {i} ⊆ Metric.ball (unitScreeningGridCentre n i) (2*s) := by
      intro x hx
      change f x = i at hx
      rw [←hx]
      exact Metric.mem_ball.mpr ((hu x).trans_lt (by linarith))
    refine (integral_mono hY.integrableOn (integrable_const (1:ℝ))
      (fun x => window_unit (by positivity : 0 ≤ ξ/(6*r)) x y)).trans ?_
    rw [setIntegral_const,smul_eq_mul,mul_one]
    exact (measureReal_mono hh).trans ((Seed.ball_upper _ (by positivity : 0 < 2*s)).trans_eq
      (by ring))
  simpa only [one_mul,mul_one] using (mass_formula hm (fun _ => 1) hY).2.symm

end Critical.Shield.Spatial.Quartic
