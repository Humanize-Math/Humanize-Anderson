import Critical.ShortProbeReduce
import Critical.ShortRunChart

/-! The survey eliminates the tenth moment and two of the local
conditions in the short test at every genuine sampled mark. -/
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


def CoreSpatial : Prop :=
  ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (x : ℝ),
    Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 x) →
    ∀ K₀ c₀ : ℝ, 0 < c₀ → ∃ t K ρ c : ℝ, ∃ ht : 0 < t,
      0 ≤ K ∧ 0 < ρ ∧ 0 < c ∧ K₀ ≤ K ∧ c ≤ c₀ ∧
      18*t < (q.rate/2)/2 ∧ t < 1 ∧ 50*d.s.β < t ∧ ShortAt.Enough s.δ K ∧
      ∀ᶠ j in atTop, ∀ᶠ n in atTop, q.Genuine (i n) (a n) j →
        let p := q.Mark (i n) (a n) j
        ∀ (h : Available W φ d s m p B) (hv : RecordValid d s p)
          (ha : RecordBound W φ d s m p B)
          (hp : Record.Parameters φ (Seed.copy W 0) p d.s.β d.s.β),
          m.CoreChecks W φ d s p h hv ha (mesh j p.i h.layers.1.grid_exists) hp K ρ c
            (q.testPoint (i n) (a n) j) (Real.exp_pos (-t*scale j)) (Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (scale_pos j).le))

variable {q φ W u B s m d mesh}


theorem CoreSpatial.spatial {J : ℝ} (h : q.CoreSpatial φ W u d B s m mesh)
    (hd : d.s.β ≤ 10*s.δ)
    (hs : ∀ R : ℝ, 0 < R → ∃ (A H : ℝ) (r : FirstContact.Contact.Rates) (e : Method.TailRange),
      let scope := Method.Half.Domain W φ m q.L B J A
      q.Sampled φ W u s m B R scope ∧
      Method.SurveyRange W φ m q.L B J scope r e ∧
      Method.SurveyBounds W φ m (q.L+1) B scope H) :
    q.SpatialTests φ W u d B s m mesh := by
  intro i a x hi hx
  let R := |x|+1
  obtain ⟨A,H,r,e,hp,hu,hb⟩ := hs R (by unfold R; positivity)
  obtain ⟨K₀,c₀,hc₀,hr⟩ := hu.reduce_short hb hd
  obtain ⟨t,K,ρ,c,ht,hK,hρ,hc,hk,hC,h₁,h₂,h₃,h₄,hm⟩ := h i a x hi hx K₀ c₀ hc₀
  refine ⟨t,ShortAt.coreScale hK hρ hc,ht,h₁,h₂,h₃,h₄,?_⟩
  have hw : Tendsto (fun j => Real.exp (-t*scale j)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (scale_tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr ht))
  have small (M : ℝ) : ∀ᶠ j in atTop, M*Real.exp (-t*scale j) ≤ 1 :=
    (hw.const_mul M).eventually (ge_mem_nhds (by rw [mul_zero]; exact zero_lt_one))
  have ha : ∀ᶠ n in atTop, |a n| ≤ R := hx.abs.eventually (ge_mem_nhds (lt_add_one _))
  have hl : Tendsto (fun n => (i n).last) atTop atTop :=
    (q.model φ (Seed.copy W 0)).diverges.comp hi
  filter_upwards [hp.recorded,hr,hm,small 2,small (4*Real.pi)] with j hj hq hn h₂' hπ
  filter_upwards [hi.eventually hj,hn,ha,hl.eventually (eventually_gt_atTop j)] with n hy hn ha hl
  intro hg p hf hv hb hpar
  let s₀ := mesh j p.i hf.layers.1.grid_exists
  have hu := hy _ ha j (Finset.mem_Ico.mpr ⟨le_rfl,hl⟩) hg hf.layers.1.good.2.1.1 s₀
  exact hq p hf hv hb s₀ hpar hu hK hρ hc hk hC h₂' hπ _ _ (hn hg hf hv hb hpar)

end Critical.Trajectory.Chart
