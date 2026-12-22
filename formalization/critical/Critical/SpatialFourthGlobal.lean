import Critical.SpatialFourthResolved
import Critical.SeedPacking

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthGlobalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthGlobalProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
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


theorem RMS.global {T : ℝ} (h : RMS u w (T^2)) (hw : 0 < w) (hu : w ≤ 1) (hT : 0 ≤ T) :
    ‖u‖ ≤ 4*T := by
  obtain ⟨p⟩ := Seed.cover (half_pos hw)
  let f (y : UnitTorus) := ‖u y‖^2
  let D (i : Fin p.n) := Metric.ball (p.center i) w
  have hh : Integrable f ν := (Lp.memLp u).integrable_norm_pow (p:=2) (by decide)
  have hi (i : Fin p.n) : Integrable ((D i).indicator f) ν := hh.indicator measurableSet_ball
  have he (y : UnitTorus) : f y ≤ ∑ i, (D i).indicator f y := by
    have hc : y ∈ D (p.label y) := Metric.mem_ball.mpr ((p.near y).trans_lt (by linarith))
    exact (Set.indicator_of_mem hc f).symm.le.trans (Finset.single_le_sum
      (f := fun i => (D i).indicator f y)
      (fun i _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) y) (Finset.mem_univ _))
  have hs : ‖u‖^2 ≤ (p.n:ℝ)*(w^4*T^2) := by
    rw [← complexL2_integral_norm_sq]
    refine (integral_mono hh (integrable_finset_sum _ (fun i _ => hi i)) he).trans ?_
    rw [integral_finset_sum _ (fun i _ => hi i)]
    refine (Finset.sum_le_sum (g:=fun _ => w^4*T^2) fun i _ => ?_).trans_eq ?_
    · rw [integral_indicator measurableSet_ball]
      exact h (p.center i)
    simp
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ 4*T)).mp
  have hn := p.number (half_pos hw) ((half_le_self hw.le).trans hu)
  exact hs.trans (by linarith only [mul_le_mul_of_nonneg_right hn (sq_nonneg T)])

theorem Top.global {S : Sample Z} {y : Z} (h : Top S y u w ξ A)
    (hs : Small w) (hξ : 0 ≤ ξ) (hA : 0 ≤ A) :
    ‖u‖ ≤ 4*(Real.exp (ξ*(1+2*Real.pi))*A) ∧ w^2*‖S.A y ⟨u,h.dom⟩‖ ≤ A := by
  refine ⟨(W_rms hs.pos hs.unit hξ h.mass).global hs.pos hs.unit (by positivity),?_⟩
  let v := S.A y ⟨u,h.dom⟩
  have hh : Integrable (fun x => ‖v x‖^2) ν := (Lp.memLp v).integrable_norm_pow (p:=2) (by decide)
  have he : ‖v‖^2 ≤ (A/w^2)^2 := by
    rw [← complexL2_integral_norm_sq]
    refine (integral_mono_ae hh (integrable_const ((A/w^2)^2)) ?_).trans_eq (by simp)
    filter_upwards [h.rhs] with x hx using pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hw := hs.pos
  exact (le_div_iff₀' (sq_pos_of_pos hw)).mp
    ((sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ A/w^2)).mp he)

end Critical.Shield.Spatial
