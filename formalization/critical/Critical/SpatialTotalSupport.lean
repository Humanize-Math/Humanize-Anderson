import Critical.SpatialTotalUniform

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialTotalSupportFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialTotalSupportProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
namespace Gate
open Method.MeanPath
variable {x : UnitTorus} {R w s t τ n A B C D M T : ℝ} {u : UnitTorusL2}


open scoped ContinuousMap
variable {k J : ℕ} {D q₀ : ℝ} {a : ℕ → ℝ} {F : ℕ → C(UnitTorus,ℝ)}


open scoped ENNReal

theorem bounded_limit {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [IsFiniteMeasure μ] {V : ℕ → Set Z} {U : Set Z} {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ᵐ z ∂μ, z ∈ U → ∀ᶠ n in atTop, z ∈ V n)
    (hc : ∀ n, μ.real (V n) ≤ B) : μ.real U ≤ B := by
  let t (j : ℕ) := {z | ∀ n ≥ j, z ∈ V n}
  have ht : Monotone t := fun _ _ he _ hz n hn => hz n (he.trans hn)
  have he : U ≤ᵐ[μ] ⋃ i, t i :=
    h.mono fun _ hz h₀ => Set.mem_iUnion.mpr (eventually_atTop.mp (hz h₀))
  have hs : μ U ≤ ENNReal.ofReal B := by
    refine (measure_mono_ae he).trans ?_
    rw [ht.measure_iUnion]
    refine iSup_le fun i => (measure_mono (show t i ⊆ V i from fun _ hz => hz i le_rfl)).trans ?_
    simpa only [Measure.real_def,ENNReal.ofReal_toReal (measure_ne_top μ _)] using
      ENNReal.ofReal_le_ofReal (hc i)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq (ENNReal.toReal_ofReal hb)

/-- Support in the limit is contained in the lower set limit of the supports. -/
theorem occupied_limit {f : C(UnitTorus,ℝ)} {g : ℕ → C(UnitTorus,ℝ)}
    (ht : Tendsto g atTop (𝓝 f))
    (h : ∀ n, Real.sqrt ((ν).real (occupied x R w (g n))) ≤ A) :
    Real.sqrt ((ν).real (occupied x R w f)) ≤ A := by
  have he : 0 ≤ A := (Real.sqrt_nonneg _).trans (h 0)
  rw [Real.sqrt_le_iff]
  refine ⟨he,bounded_limit (V:=fun n => occupied x R w (g n)) (sq_nonneg _) ?_
    (fun n => (Real.sqrt_le_iff.mp (h n)).2)⟩
  refine .of_forall fun y hy => ?_
  have hv : Continuous (fun f : C(UnitTorus,ℝ) => f y) := continuous_id.eval continuous_const
  have hz : f y ≠ 0 := hy.2
  filter_upwards [((hv.tendsto f).comp ht).eventually (eventually_ne_nhds hz)] with n hn
  exact ⟨hy.1,hn⟩

theorem sparse_limit {G : ℕ → ℕ → C(UnitTorus,ℝ)} {q : ℕ → ℝ}
    (ht : ∀ l < k, Tendsto (fun n => G n l) atTop (𝓝 (F l)))
    (ha : ∀ i < k, 0 ≤ a i) (hq : 0 ≤ q₀) (hqq : ∀ n, q₀ ≤ q n)
    (hs : ∀ n, Sparse (G n) a k J D (q n)) : Sparse F a k J D q₀ := by
  classical
  intro j hj x
  let fires (l : ℕ) := a j ≤ q₀^(J+1) * a l ∧
    ∃ y, dist y x ≤ (↑(J+1:ℕ):ℝ)*D*Real.sqrt (a j) ∧ F l y ≠ 0
  let t := (Finset.range (j+1)).filter fires
  have hh (l) (hl : l ∈ t) : ∀ᶠ n in atTop, ∃ y,
      dist y x ≤ (↑(J+1:ℕ):ℝ)*D*Real.sqrt (a j) ∧ G n l y ≠ 0 := by
    obtain ⟨h₁,_,y,hy,hu⟩ := Finset.mem_filter.mp hl
    have hl' : l ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp h₁)
    have hv : Continuous (fun f : C(UnitTorus,ℝ) => f y) := continuous_id.eval continuous_const
    filter_upwards [((hv.tendsto _).comp (ht _ (hl'.trans_lt hj))).eventually
      (eventually_ne_nhds hu)] with n hn
    exact ⟨y,hy,hn⟩
  obtain ⟨n,hn⟩ := ((t.eventually_all).mpr hh).exists
  obtain ⟨u,hu,hu'⟩ := hs n j hj x
  refine ⟨u,hu,?_⟩
  intro l hl hq' y hy hf
  obtain ⟨y',hy',hf'⟩ := hn l (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hl),hq',y,hy,hf⟩)
  exact hu' l hl (hq'.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hq (hqq n) _) (ha l (hl.trans_lt hj)))) y' hy' hf'

end Gate
end Critical.Shield.Spatial
