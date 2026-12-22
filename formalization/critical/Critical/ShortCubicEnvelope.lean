import Critical.ShortCubicTrack

/-! Scale bookkeeping for the integrable third-order drift. In the
transported initial pair defect the exponential ratio cancels one
of the two powers of the radius. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.Tree
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 155000

local instance : OpensMeasurableSpace Pair := inferInstanceAs (OpensMeasurableSpace (UnitTorus × UnitTorus))
local instance : SecondCountableTopology Pair :=
  inferInstanceAs (SecondCountableTopology (UnitTorus × UnitTorus))
variable {G : KineticMatrix} {a : RealAxis.HeatSymbol} {x : ℝ}

open PairHeat

variable {x y d u v t : ℝ} {n : ℕ}

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V D : ℝ → Ω → UnitTorusOperator}


variable {U W : Ω → UnitTorusOperator}


variable {A B C N K R : ℝ} {z : Record.Box}


def bulk (C K N : ℝ) := C*(1+12*K)*small N^18

def memory (C N s : ℝ) := C*small N^14 * Real.exp s

theorem reserve (hC : 0 ≤ C) (hK : 0 ≤ K) (hn : 1 ≤ N) (s t : ℝ) :
    (C*(small N^18+small N^14*Real.exp (-(t-s)))+12*(K/N)*(C*small N^14))*scaling 3 t ≤
      envelope (bulk C K N) (memory C N s) t := by
  have hp := small_pos N
  have hN := zero_lt_one.trans_le hn
  have he : N⁻¹*small N^14 ≤ small N^18 := by
    rw [← small_eight hN,← pow_add]
    exact pow_le_pow_of_le_one hp.le (small_le hn) (by decide)
  have he' : Real.exp (-(t-s))*scaling 3 t = Real.exp s*Real.exp t := by
    change Real.exp (-(t-s))*Real.exp t^2 = _
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
    push_cast; ring_nf
  rw [envelope,bulk,memory,div_eq_mul_inv]
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (show 0 ≤ K*C by positivity)) (scaling_pos 3 t).le,
    congrArg (fun y => (C*small N^14)*y) he']

theorem within (hk : 0 < K) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N in atTop, ∀ {Ω : Type} [MeasurableSpace Ω]
      {μ : Measure Ω} [IsProbabilityMeasure μ] {V D : ℝ → Ω → UnitTorusOperator}
      {z : Record.Box} {u v t s : ℝ}, Segment V D u v → t ∈ Ioo u v →
      Real.exp t ≤ 1 → 2*Real.pi*Real.exp t ≤ 1 →
      Inputs (V t) (D t) (HeatVectors.a z) t → Preserves (V t) → Stationary μ (V t) t →
      PairHeat.charge μ (V t) ≤ C/N →
      Costs μ (V t) t (PairHeat.charge μ (V t)) N K (t-s) →
      (∫ p, ‖deltaDot μ (V t) (D t) z t t p‖) ≤ envelope (bulk B C N) (memory B N s) t := by
  obtain ⟨B,hB,hr⟩ := PairPath.cube_rates hk
  refine ⟨B,hB,?_⟩
  filter_upwards [hr,eventually_ge_atTop (1:ℝ)] with N hp hn
  intro Ω _ μ _ V D z u v t s h ht ht₁ hπ hi hre hs hc he
  obtain ⟨h₂,h₃⟩ := hp z.cube rfl ht₁ hπ hi hre hs he
  exact (natural_size h ht (Real.exp_le_one_iff.mp ht₁) hi hre hs hc h₂ h₃).trans
    (reserve hB hC hn s t)

theorem initial_small (hk : 0 < K) :
    ∀ᶠ N in atTop, ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {U W : Ω → UnitTorusOperator} {z : Record.Box} {t s C : ℝ},
      Inputs U W (HeatVectors.a z) t → Stationary μ U t → t ≤ 0 →
      PairHeat.charge μ U ≤ C →
      Costs μ U t (PairHeat.charge μ U) N K (t-s) →
      (∫ p, ‖delta μ U z t t p‖) ≤ (1+6*C^2)*scaling 3 t := by
  have he : Tendsto (fun N => polyFee (1024*K)*allowance N) atTop (𝓝 0) := by
    simpa using allowance_zero.const_mul (polyFee (1024*K))
  filter_upwards [eventually_ge_atTop (1:ℝ),he.eventually (gt_mem_nhds zero_lt_one)] with N hn hp
  intro Ω _ μ _ U W z t s C hi hs ht hc hr
  have hu := small_pos N
  refine initial hi ht hc ((PairPath.cost_raw PairPath.tripleOrder
    (hi.tensor_cont μ) (station hs) t).trans ?_)
  exact (PairPath.raw_exp_rate hi hs hk hp.le PairPath.tripleOrder (A := small N^15)
    (by positivity) hr.third).trans (pow_le_one₀ hu.le (small_le hn))

end Critical.Shield.Alarm.Mass.Force.Mean.Tree
