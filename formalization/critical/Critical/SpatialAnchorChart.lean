import Critical.SpatialAnchors
import Critical.ShortLocalChart

/-! The local block estimate on recorded charts leaves only the three
anchored integral estimates at the first heat radius. -/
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


def AnchorSpatial : Prop :=
  ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (x : ℝ),
    Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 x) →
    ∃ t K ρ : ℝ, ∃ ht : 0 < t, 0 < ρ ∧
      18*t < (q.rate/2)/2 ∧ t < 1 ∧ 50*d.s.β < t ∧
      ∀ᶠ j in atTop, ∀ᶠ n in atTop, q.Genuine (i n) (a n) j →
        let p := q.Mark (i n) (a n) j
        ∀ (h : Available W φ d s m p B) (hv : RecordValid d s p)
          (ha : RecordBound W φ d s m p B)
          (hp : Record.Parameters φ (Seed.copy W 0) p d.s.β d.s.β),
          m.AnchorChecks W φ d s p h hv ha (mesh j p.i h.layers.1.grid_exists) hp K ρ
            (q.testPoint (i n) (a n) j) (Real.exp_pos (-t*scale j)) (Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (scale_pos j).le))

variable {q φ W u B s m d mesh}



theorem AnchorSpatial.paired {J J' A A' H : ℝ} (h : q.AnchorSpatial φ W u d B s m mesh)
    (hd : d.s.β ≤ 10*s.δ)
    (hc : Spatial.ScarceAt W φ m q.L B J' A')
    (hh : SurveyBounds W φ m (q.L+1) B (Half.Domain W φ m q.L B J A) H)
    (hj : J ≤ J') (ha' : A ≤ A')
    (hs : ∀ R : ℝ, 0 < R →
      q.Sampled φ W u s m B R (Half.Domain W φ m q.L B J A)) :
    q.PairedSpatial φ W u d B s m mesh := by
  intro i a x hi hx
  let R := |x|+1
  have hp := hs R (by unfold R; positivity)
  obtain ⟨K₁,_,hb⟩ := anchor_checks hc hh hj ha' hd
  obtain ⟨t,K,ρ,ht,hρ,h₁,h₂,h₃,hm⟩ := h i a x hi hx
  refine ⟨t,max K K₁,ρ,ht,hρ,h₁,h₂,h₃,?_⟩
  have ha : ∀ᶠ n in atTop, |a n| ≤ R := hx.abs.eventually (ge_mem_nhds (lt_add_one _))
  have hl : Tendsto (fun n => (i n).last) atTop atTop :=
    (q.model φ (Seed.copy W 0)).diverges.comp hi
  filter_upwards [hp.recorded,hb,hm] with j hj hq hn
  filter_upwards [hi.eventually hj,hn,ha,hl.eventually (eventually_gt_atTop j)] with n hy hn ha hl
  intro hg p hf hv hb hpar
  let s₀ := mesh j p.i hf.layers.1.grid_exists
  have hu := hy _ ha j (Finset.mem_Ico.mpr ⟨le_rfl,hl⟩) hg hf.layers.1.good.2.1.1 s₀
  have hw : Real.exp (-scale j) ≤ Real.exp (-t*scale j) :=
    Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right h₂.le (scale_pos j).le])
  exact hq p hf hv hb s₀ hpar hu _ _ _ hw (le_max_left _ _) (le_max_right _ _)
    (hn hg hf hv hb hpar)

end Critical.Trajectory.Chart
