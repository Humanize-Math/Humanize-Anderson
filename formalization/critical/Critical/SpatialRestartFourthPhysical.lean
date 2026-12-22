import Critical.SpatialRestartFourthCourse


noncomputable section
namespace Critical.Shield.Spatial.Deep
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialQuarticPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialQuarticPhysicalProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 275000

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


variable {J θ : ℝ} {ζ₀ : Depth}



open Quartic
variable {σ D : ℝ}

theorem critical_growth (h : Channel a W₀ j (Real.exp t) M hG)
    (p : Flexible.Threshold o q ξ θ) (hs : 0 < θ)
    (hh : Rare ζ₀ a W₀ j t (o.κ/6) o.γ p.d p.K H) :
    ∃ E, MeasurableSet E ∧ (Method.supply P).real E ≤ Real.exp (-8*(ζ₀.val*a.i.length)) ∧
      ∀ z ∉ E, ∀ (v : UnitTorusDomain) (k : ℕ), (∀ i ≤ k, a.τ ≤ stage t i) →
        Growth (bare o hG v t) (extra o a j t z v) k θ (H*priceFactor o q ξ) := by
  classical
  obtain ⟨E,hE,hp,he⟩ := hh
  refine ⟨E,hE,hp,?_⟩
  intro z hz v k bound
  refine bare_growth o h v hs.le p.positive p.unit p.far bound ?_
  intro y
  refine le_trans ?_ (he z hz k y)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hi'
  obtain ⟨hb,ha⟩ := Finset.mem_filter.mp hi'
  exact Finset.mem_filter.mpr ⟨hb,Flexible.witnessed p (bound (i+1) (Finset.mem_range.mp hb)) ha⟩

theorem face_ceiling (ha : Method.AdmissibleRecord W₀ φ q m L B J a) (hf : Face a t j) :
    t ≤ -(β/2)*a.i.length := by
  obtain ⟨hp,_⟩ := record_schedule ha
  have ht := (face_times hf).2.2
  have he := Real.exp_le_exp.mp ht
  have hi := mul_le_mul_of_nonpos_left
    (by linarith only [hp.right] : a.i.length/2 ≤ a.N) (neg_nonpos.mpr q.beta.le)
  linarith only [he,hi]

theorem solved_cost {G : KineticMatrix} (hG : matrixCube G (1/8))
    (R : UnitTorusOperator)
    (hr : IsDomainInverse (Local.op (matrixHeat G hG) ((a.pre j).A z) (Real.exp t ^ 2)) R)
    (f : UnitTorusL2) (hu : ‖R f‖ ≤ Real.exp t^2*C) (hf : ‖f‖ ≤ C) :
    ‖R f‖ ≤ (2*C)*Real.exp t^2 ∧
    ‖(a.pre j).A z ⟨R f,hr.inDomain f⟩‖ ≤ 2*C := by
  have eq := hr.apply_inverse f
  rw [Local.op_apply] at eq
  have hd := screened_size _ (Real.exp_pos t) eq hu (mul_le_mul_of_nonneg_left hf (sq_nonneg _))
  constructor
  · linarith only [hu,norm_nonneg (R f)]
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos (Real.exp_pos t))
    linarith only [hd]

end Critical.Shield.Spatial.Deep
