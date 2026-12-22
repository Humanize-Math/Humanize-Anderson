import Critical.TransitSparseIncoming
import Critical.TransitSparseBlur

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance TransitSparseOutgoingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance TransitSparseOutgoingProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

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


open ShortTest.ShortAt

theorem slice_far (hw : Small w) (hk : 0 < κ) (hd : d ≤ w)
    (u : UnitTorusL2) (x y : UnitTorus) :
    ‖localSlice u d y‖ ≤ Real.exp (2*κ/3) *
      Real.exp (-(2*κ/3)*(dist x y/w)) * ‖Decay.weight (-radial x w κ) u‖ := by
  let c := Real.exp (2*κ/3) * Real.exp (-(2*κ/3)*(dist x y/w))
  have hc : 0 ≤ c := by unfold c; positivity
  let v := Decay.weight (-radial x w κ) u
  change _ ≤ c * ‖v‖
  rw [← Real.norm_of_nonneg hc,← norm_smul c v]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cellProject_ae (Metric.ball y d) measurableSet_ball u,
    torusMultiplication_coe (unitTorusExponentialWeight (-radial x w κ)) u,
    Lp.coeFn_smul c v] with z hz hv hs
  rw [hs,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hc,localSlice,hz]
  by_cases ha : z ∈ Metric.ball y d
  · rw [Set.indicator_of_mem ha,show v z = _ from hv,norm_mul,← mul_assoc]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    change 1 ≤ c * ‖(Real.exp ((-radial x w κ) z):ℂ)‖
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    unfold c
    rw [← Real.exp_add,← Real.exp_add,Real.one_le_exp_iff,ContinuousMap.neg_apply]
    have hr := Contact.radial_right hw.pos hw.unit hk (γ := 2*(2*κ/3)) (by linarith) x y z
    have hh : dist y z/w ≤ 1 := by
      rw [div_le_iff₀ hw.pos,one_mul,dist_comm]
      exact (Metric.mem_ball.mp ha).le.trans hd
    linarith only [hr,mul_le_mul_of_nonneg_left hh hk.le]
  · rw [Set.indicator_of_not_mem ha,norm_zero]
    positivity

theorem blurred_far (hw : Small w) (hk : 0 < κ)
    (ht : 0 < τ) (hn : 0 < n) (hs : τ/n^2 ≤ 1) (hd : τ ≤ w^2)
    (u : UnitTorusL2) (x : UnitTorus)
    (hu : ‖Decay.weight (-radial x w κ) u‖ ≤ C*w^2) :
    ∀ᵐ y ∂ν, ‖Sync.heat ht hn u y‖ ≤
      (smoothing*Real.exp (2*κ/3)*C)*n^2*(w^2/τ)*Real.exp (-(2*κ/3)*(dist x y/w)) := by
  have hh : Real.sqrt τ ≤ w := Real.sqrt_le_iff.mpr ⟨hw.pos.le,hd⟩
  filter_upwards [pulse_slice ht hn le_rfl u] with y hy
  refine hy.trans ((mul_le_mul (exists_physicalHeatVector_norm_le_inverse.choose_spec.2
    (div_pos ht (sq_pos_of_pos hn)) hs y) ((slice_far hw hk hh u x y).trans
      (mul_le_mul_of_nonneg_left hu (by positivity))) (norm_nonneg _)
      (mul_nonneg smoothing_nn (by positivity))).trans_eq ?_)
  unfold smoothing
  field_simp
  ring

/-- Uniform deterministic off-diagonal decay for each actual heat pulse,
including all earlier truncated-heat outputs. -/
theorem heatAtom_far (Z : Type) [MeasurableSpace Z] (hd : 0 < β) :
    ∃ c D : ℝ, 0 < c ∧ 0 ≤ D ∧ ∀ {t}, Small (Real.exp t) →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) (y : Contact Z β) (z : Z),
      y.a = matrixHeat G hG → y.S = Real.exp t^2 → Prepared (y.b.V z) (Real.exp t) Method.heatCost →
      ∀ {τ n} (ht : 0 < τ) (hn : 0 < n), τ/n^2 ≤ 1 → τ ≤ Real.exp t^2 →
      ∀ x, ∀ᵐ u ∂ν, ‖Sync.heat ht hn (y.G z (heatAtom t x)) u‖ ≤
        D*n^2*(Real.exp t^2/τ)*Real.exp (-c*(dist x u/Real.exp t)) := by
  obtain ⟨κ,C,hκ,hC,hc⟩ := heatAtom_solution Z hd
  refine ⟨2*κ/3,smoothing*Real.exp (2*κ/3)*C,by positivity,
    mul_nonneg (mul_nonneg smoothing_nn (Real.exp_pos _).le) hC,?_⟩
  intro t hs G hG y z he ht hv τ n hτ hn hl hu x
  exact blurred_far hs hκ hτ hn hl hu _ x (hc hs hG y z he ht hv x)

end Critical.Shield.Spatial
