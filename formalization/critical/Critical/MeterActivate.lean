import Critical.MeterChord

/-! Composition by the smooth activation switch in the uniform
topology. Auxiliary jitter is evaluated at the same sample on
both sides of every moving chord. -/
noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Filter Topology
open scoped FixedMass ContinuousMap
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000

def activate (η f : C(UnitTorus,ℝ)) : C(UnitTorus,ℝ) :=
  ⟨fun y => ψ (f y + j₀ (η y)),
    ψ_smooth.continuous.comp (f.continuous.add (j₀_smooth.continuous.comp η.continuous))⟩

def activateRate (η f g : C(UnitTorus,ℝ)) : C(UnitTorus,ℝ) :=
  ⟨fun y => fderiv ℝ ψ (f y + j₀ (η y)) (g y),
    (ψ_smooth.continuous_fderiv (by simp) |>.comp
      (f.continuous.add (j₀_smooth.continuous.comp η.continuous))).clm_apply g.continuous⟩

private theorem uniform {a : ℕ → C(UnitTorus,ℝ)} {f : C(UnitTorus,ℝ)}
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

theorem Chord.activation {a b : ℕ → C(UnitTorus,ℝ)} {f g : C(UnitTorus,ℝ)}
    {θ : ℕ → ℝ} (h : Chord θ a b f g) (η : C(UnitTorus,ℝ)) :
    Chord θ (fun n => activate η (a n)) (fun n => activate η (b n))
      (activate η f) (activateRate η f g) := by
  have hc : Continuous (fun p : C(UnitTorus,ℝ) × UnitTorus => p.1 p.2) := continuous_eval
  have hm (x : UnitTorus) (n : ℕ → ℕ) (u : ℕ → UnitTorus)
      (hn : Tendsto n atTop atTop) (hu : Tendsto u atTop (𝓝 x)) :
      Chord (θ ∘ n) (fun k => a (n k) (u k) + j₀ (η (u k)))
        (fun k => b (n k) (u k) + j₀ (η (u k))) (f x + j₀ (η x)) (g x) := by
    have hh := ((j₀_smooth.continuous.comp η.continuous).tendsto x).comp hu
    refine ⟨hn.eventually h.ne,((hc.tendsto _).comp ((h.fst.comp hn).prodMk_nhds hu)).add hh,
      ((hc.tendsto _).comp ((h.snd.comp hn).prodMk_nhds hu)).add hh,?_⟩
    simp only [add_sub_add_right_eq_sub]
    exact (hc.tendsto _).comp ((h.vel.comp hn).prodMk_nhds hu)
  exact ⟨h.ne,
    uniform (fun x n u hn hu =>
      ((hm x n u hn hu).map (ψ_smooth.hasStrictFDerivAt (by simp))).fst),
    uniform (fun x n u hn hu =>
      ((hm x n u hn hu).map (ψ_smooth.hasStrictFDerivAt (by simp))).snd),
    uniform (fun x n u hn hu =>
      ((hm x n u hn hu).map (ψ_smooth.hasStrictFDerivAt (by simp))).vel)⟩

end Critical.Shield
