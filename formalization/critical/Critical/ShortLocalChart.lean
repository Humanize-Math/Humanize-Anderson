import Critical.ShortLocalMethod
import Critical.ShortProbeChart

/-! No independent tests for the terminal defect, the distant input,
or the exterior rows are needed along a genuine trajectory. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Readout Shield Shield.Method ShortTest
open scoped FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)


def PairedSpatial : Prop :=
  ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (x : ℝ),
    Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 x) →
    ∃ t K ρ : ℝ, ∃ ht : 0 < t, 0 < ρ ∧
      18*t < (q.rate/2)/2 ∧ t < 1 ∧ 50*d.s.β < t ∧
      ∀ᶠ j in atTop, ∀ᶠ n in atTop, q.Genuine (i n) (a n) j →
        let p := q.Mark (i n) (a n) j
        ∀ (h : Available W φ d s m p B) (hv : RecordValid d s p)
          (ha : RecordBound W φ d s m p B)
          (hp : Record.Parameters φ (Seed.copy W 0) p d.s.β d.s.β),
          m.PairedChecks W φ d s p h hv ha (mesh j p.i h.layers.1.grid_exists) hp K ρ
            (q.testPoint (i n) (a n) j) (Real.exp_pos (-t*scale j)) (Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (scale_pos j).le))

variable {q φ W u B s m d mesh}



theorem PairedSpatial.core (h : q.PairedSpatial φ W u d B s m mesh)
    (hd : d.s.β ≤ 10*s.δ) : q.CoreSpatial φ W u d B s m mesh := by
  intro i a x hi hx K₀ c₀ hc₀
  obtain ⟨t,K',ρ,ht,hρ,h₁,h₂,h₃,hm⟩ := h i a x hi hx
  obtain ⟨A,C,hC,hp⟩ := paired_bounds hd
  obtain ⟨K,hK,he⟩ := ShortAt.Enough.exists_ge s.δ (max (max K₀ A) K')
  obtain ⟨hK₀,hA⟩ := max_le_iff.mp ((le_max_left (max K₀ A) K').trans hK)
  have hk : 0 < K := by linarith only [he.large]
  refine ⟨t,K,ρ,min c₀ C,ht,hk.le,hρ,lt_min hc₀ hC,hK₀,min_le_left _ _,h₁,h₂,h₃,he,?_⟩
  have hw : Tendsto (fun j => ShortAt.Locality.stretch (scale j)*Real.exp (-t*scale j))
      atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/50:ℝ) t ht).comp scale_tendsto
  have hπ := (hw.const_mul (2*Real.pi)).eventually
    (ge_mem_nhds (by rw [mul_zero]; exact zero_lt_one))
  filter_upwards [hp K hk hA,hm,hw.eventually (ge_mem_nhds zero_lt_one),hπ]
    with j hq hn hu hπ
  filter_upwards [hn] with n hn
  intro hg p hf hv hb hpar
  exact hq W φ m p hf hv hb (mesh j p.i hf.layers.1.grid_exists) hpar (q.testPoint (i n) (a n) j)
    rfl _ _ hu hπ ((le_max_right _ K').trans hK) (min_le_right _ _) (hn hg hf hv hb hpar)

end Critical.Trajectory.Chart
