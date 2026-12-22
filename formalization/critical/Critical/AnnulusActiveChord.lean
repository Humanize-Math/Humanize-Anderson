import Critical.AnnulusGridLater

/-! Simultaneous movement of the filtered score and the independent jitter. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass ContinuousMap
local instance movingActivationFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 235000


namespace Chord

private theorem local_uniform {a : ℕ → C(UnitTorus,ℝ)} {f : C(UnitTorus,ℝ)}
    (h : ∀ (x : UnitTorus) (n : ℕ → ℕ) (u : ℕ → UnitTorus),
      Tendsto n atTop atTop → Tendsto u atTop (𝓝 x) →
      Tendsto (fun k => a (n k) (u k)) atTop (𝓝 (f x))) :
    Tendsto a atTop (𝓝 f) := by
  apply ContinuousMap.tendsto_of_tendstoLocallyUniformly
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro x
  apply tendsto_iff_seq_tendsto.mpr
  intro u hu
  obtain ⟨h₁,h₂⟩ := tendsto_prod_iff'.mp hu
  exact (((f.continuous.tendsto x).comp h₂).prodMk_nhds
    (h x (Prod.fst ∘ u) (Prod.snd ∘ u) h₁ h₂)).mono_right (nhds_le_uniformity _)


variable {a b e f : ℕ → C(UnitTorus,ℝ)} {x y u v : C(UnitTorus,ℝ)} {θ : ℕ → ℝ}

def compose (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (f : C(UnitTorus,ℝ)) : C(UnitTorus,ℝ) :=
  ⟨g ∘ f,hg.continuous.comp f.continuous⟩

def vary (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (f d : C(UnitTorus,ℝ)) : C(UnitTorus,ℝ) :=
  ⟨fun z => fderiv ℝ g (f z) (d z),
    ((hg.continuous_fderiv (by simp)).comp f.continuous).clm_apply d.continuous⟩

theorem scalar (h : Chord θ a b x y) (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) :
    Chord θ (fun n => compose g hg (a n)) (fun n => compose g hg (b n))
      (compose g hg x) (vary g hg x y) := by
  have hc : Continuous (fun p : C(UnitTorus,ℝ) × UnitTorus => p.1 p.2) := continuous_eval
  have hm (r : UnitTorus) (n : ℕ → ℕ) (u : ℕ → UnitTorus)
      (hn : Tendsto n atTop atTop) (hu : Tendsto u atTop (𝓝 r)) :
      Chord (θ ∘ n) (fun k => a (n k) (u k)) (fun k => b (n k) (u k)) (x r) (y r) :=
    ⟨hn.eventually h.ne,((hc.tendsto _).comp ((h.fst.comp hn).prodMk_nhds hu)),
      ((hc.tendsto _).comp ((h.snd.comp hn).prodMk_nhds hu)),
      (hc.tendsto _).comp ((h.vel.comp hn).prodMk_nhds hu)⟩
  exact ⟨h.ne,
    local_uniform (fun r n u hn hu =>
      ((hm r n u hn hu).map (hg.hasStrictFDerivAt (by simp))).fst),
    local_uniform (fun r n u hn hu =>
      ((hm r n u hn hu).map (hg.hasStrictFDerivAt (by simp))).snd),
    local_uniform (fun r n u hn hu =>
      ((hm r n u hn hu).map (hg.hasStrictFDerivAt (by simp))).vel)⟩

theorem active (h : Chord θ a b x y) (d : Chord θ e f u v) :
    ∃ r, Chord θ (fun n => activate (e n) (a n)) (fun n => activate (f n) (b n))
      (activate u x) r := by
  have hj : ContDiff ℝ 1 j₀ := j₀_smooth.of_le (by simp)
  have he := d.scalar j₀ hj
  have hh : Chord θ (fun n => a n+compose j₀ hj (e n)) (fun n => b n+compose j₀ hj (f n))
      (x+compose j₀ hj u) (y+vary j₀ hj u v) := by
    refine ⟨h.ne,h.fst.add he.fst,h.snd.add he.snd,?_⟩
    refine (h.vel.add he.vel).congr fun n => ?_
    rw [add_sub_add_comm,smul_add]
  exact ⟨_,hh.scalar ψ (ψ_smooth.of_le (by simp))⟩

end Chord
end Critical.Shield

