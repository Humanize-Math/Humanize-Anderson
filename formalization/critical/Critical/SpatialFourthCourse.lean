import Critical.SpatialFourthBound
import Critical.SpatialRecover

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthCourseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthCourseProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}


/-- The assumptions about the microscopic operator used for spatial regularity. -/
structure Bare (a : Course (Space Ω) m) (z : Space Ω) (K : ℝ) : Prop where
  seed : ∃ f : C(UnitTorus,ℂ), (a.pre 0).V z = -torusMultiplication f
  bounded : ∀ i ≤ a.r.k, ‖(a.pre i).V z‖ ≤ K/a.τ

theorem bare_of_origin (h : a.Origin W₀ φ L B) (z : Space Ω) :
    Bare a z q.setup.potential := by
  have hb := h.bounded
  obtain ⟨_,i,c,_,G,hG,hn,r,_,_,_,_,_,rfl⟩ := h
  exact ⟨⟨clampedPotential B i.strength i.ε (Resampling.field φ (Seed.copy W₀ 0) i z) -
    ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ), rfl⟩,fun i hi => hb i hi z⟩

theorem Channel.potential_charge (h : Channel a W₀ j w M hG) (hT : 0 ≤ T)
    (u : UnitTorusDomain) (hh : ∀ y, W y s κ u ≤ T) :
    W x s κ ((a.pre j).A z u - (a.pre 0).A z u) ≤ feeFactor q*(q.setup.M*T)/a.τ := by
  have hτ := lt_of_lt_of_le (Real.exp_pos _) h.plan.bottom
  have hM := q.setup.nonneg
  refine interval_charge a.r (fun l => (a.pre l).A z u) h.bound (Nat.zero_le _)
    hτ (by positivity) (fun l _ hl => a.r.first _ (hl.trans_le h.bound)) ?_
  intro l _ _
  rw [single h.base h.plan]
  exact (W_far (a.r.pos _) h.plan.pos hM _ ((sheet W₀ a (ticks a) l).range z) hh x).trans_eq
    (by ring)

theorem Bare.weight_seed (b : Bare a z K) (x : UnitTorus) (s κ : ℝ) (u : UnitTorusL2) :
    W x s κ ((a.pre 0).V z u) ≤ K/a.τ*W x s κ u := by
  let ψ := unitTorusExponentialWeight (radial x s κ)
  have he : torusMultiplication ψ * (a.pre 0).V z = (a.pre 0).V z * torusMultiplication ψ := by
    obtain ⟨f,hf⟩ := b.seed
    rw [hf,mul_neg,neg_mul,torusMultiplication_mul_eq,torusMultiplication_mul_eq,mul_comm f ψ]
  change ‖(torusMultiplication ψ * (a.pre 0).V z) u‖ ≤ _
  rw [he]
  exact (((a.pre 0).V z).le_of_opNorm_le (b.bounded _ (Nat.zero_le _)) _)

end Critical.Shield.Spatial
