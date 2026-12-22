import Critical.ShortCubicRadii
import Critical.ShortCubicChart

/-! No third-order input is needed for the recorded test. The heat
radius and a strictly positive lower coefficient are chosen internally. -/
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



variable {q φ W u B s m d mesh}

theorem CubicSpatial.automatic {J A H : ℝ} {r : FirstContact.Contact.Rates} {e : TailRange}
    (hd : d.s.β ≤ 10*s.δ) (hB : 0 < B) (g : Alarm.Family m)
    (hu : SurveyRange W φ m q.L B J (Half.Domain W φ m q.L B J A) r e)
    (hh : SurveyBounds W φ m (q.L+1) B (Half.Domain W φ m q.L B J A) H)
    (hs : ∀ R : ℝ, 0 < R →
      q.Sampled φ W u s m B R (Half.Domain W φ m q.L B J A)) :
    q.CubicSpatial φ W u d B s m mesh := by
  intro i a x hi hx
  let R := |x|+1
  let t := 64*d.s.β
  have ht := d.positive
  have ht' : 50*d.s.β < t := by unfold t; linarith only [ht]
  have hb := d.stopping
  unfold Critical.Budget.tau at hb
  have h₁ : 18*t < (q.rate/2)/2 := by
    unfold t; linarith only [hb,d.s.margin,ht,d.s.positive]
  have h₂ : t < 1 := by unfold t; linarith only [hb,d.upper]
  have h₃ : d.s.β < t := by linarith only [ht,ht']
  obtain ⟨K,hK,hm⟩ := hu.third hh hB g h₃ h₂
  refine ⟨t,K,1/2,ht.trans h₃,hK,by norm_num,h₁,h₂,ht',?_⟩
  have hp := hs R (by unfold R; positivity)
  have ha : ∀ᶠ n in atTop, |a n| ≤ R := hx.abs.eventually (ge_mem_nhds (lt_add_one _))
  have hl : Tendsto (fun n => (i n).last) atTop atTop :=
    (q.model φ (Seed.copy W 0)).diverges.comp hi
  filter_upwards [hp.recorded,scale_tendsto.eventually hm] with j hj hq
  filter_upwards [hi.eventually hj,ha,hl.eventually (eventually_gt_atTop j)] with n hy ha hl
  intro hg p hf _ _
  let s₀ := mesh j p.i hf.layers.1.grid_exists
  have hd' := hy _ ha j (Finset.mem_Ico.mpr ⟨le_rfl,hl⟩) hg hf.layers.1.good.2.1.1 s₀
  let b := shortCourse W φ d s m p hf s₀
  have he : b.i.length = scale j := p.size.length
  have hz : b.a = HeatVectors.a (q.testPoint (i n) (a n) j) := rfl
  intro k hk
  exact hq b he he hd' (hd'.admissible he hd) _ hz k hk.1 hk.2.1 hk.2.2

end Critical.Trajectory.Chart
