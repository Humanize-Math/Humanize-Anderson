import Critical.ShortAnchorCubic

/-! The short probes on a genuine record require only the third-order
coefficient and the cost of the remainder of the physical tensor. -/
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


def CubicSpatial : Prop :=
  ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (x : ℝ),
    Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 x) →
    ∃ t K ρ : ℝ, 0 < t ∧ 1 ≤ K ∧ 0 < ρ ∧
      18*t < (q.rate/2)/2 ∧ t < 1 ∧ 50*d.s.β < t ∧
      ∀ᶠ j in atTop, ∀ᶠ n in atTop, q.Genuine (i n) (a n) j →
        let p := q.Mark (i n) (a n) j
        ∀ (h : Available W φ d s m p B), RecordValid d s p →
          RecordBound W φ d s m p B →
          m.CubicChecks W φ d s p h (mesh j p.i h.layers.1.grid_exists) K ρ
            (q.testPoint (i n) (a n) j) (-t*scale j)

variable {q φ W u B s m d mesh}




theorem CubicSpatial.masses {J A H : ℝ} {r : FirstContact.Contact.Rates} {e : TailRange}
    (h : q.CubicSpatial φ W u d B s m mesh)
    (hd : d.s.β ≤ 10*s.δ)
    (hB : 0 < B) (hprof : m.Profiles)
    (hu : SurveyRange W φ m q.L B J (Half.Domain W φ m q.L B J A) r e)
    (hh : SurveyBounds W φ m (q.L+1) B (Half.Domain W φ m q.L B J A) H)
    (hs : ∀ R : ℝ, 0 < R →
      q.Sampled φ W u s m B R (Half.Domain W φ m q.L B J A)) :
    q.MassSpatial φ W u d B s m mesh := by
  intro i a x hi hx
  let R := |x|+1
  have hp := hs R (by unfold R; positivity)
  obtain ⟨t,K,ρ,ht,hK,hρ,h₁,h₂,h₃,hm⟩ := h i a x hi hx
  have hb := hu.cubic_masses hh hd hB hprof (by linarith only [s.beta,h₃] : d.s.β < t)
  refine ⟨t,K,ρ,ht,zero_le_one.trans hK,hρ,h₁,h₂,h₃,?_⟩
  have ha : ∀ᶠ n in atTop, |a n| ≤ R := hx.abs.eventually (ge_mem_nhds (lt_add_one _))
  have hl : Tendsto (fun n => (i n).last) atTop atTop :=
    (q.model φ (Seed.copy W 0)).diverges.comp hi
  filter_upwards [hp.recorded,hb,hm] with j hj hq hn
  filter_upwards [hi.eventually hj,hn,ha,hl.eventually (eventually_gt_atTop j)] with n hy hn ha hl
  intro hg p hf hv hb hpar
  let s₀ := mesh j p.i hf.layers.1.grid_exists
  have hd' := hy _ ha j (Finset.mem_Ico.mpr ⟨le_rfl,hl⟩) hg hf.layers.1.good.2.1.1 s₀
  exact hq p hf hv hb s₀ hpar hd' hK _ _ (hn hg hf hv hb)

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem CubicSpatial.anchor {J A H : ℝ} {r : FirstContact.Contact.Rates} {e : TailRange}
    (h : q.CubicSpatial φ W u d B s m mesh)
    (hd : d.s.β ≤ 10*s.δ) (hB : 0 < B) (g : Alarm.Family m)
    (hu : SurveyRange W φ m q.L B J (Half.Domain W φ m q.L B J A) r e)
    (hh : SurveyBounds W φ m (q.L+1) B (Half.Domain W φ m q.L B J A) H)
    (hs : ∀ R : ℝ, 0 < R →
      q.Sampled φ W u s m B R (Half.Domain W φ m q.L B J A)) :
    q.AnchorSpatial φ W u d B s m mesh :=
  (h.masses hd hB g.profiles hu hh hs).anchor hd g.moving hu hh hs

end Critical.Trajectory.Chart
