import Critical.TransitSpan
import Critical.TransitLine

noncomputable section
namespace Critical.Trajectory.Chart
open Set Shield.Method PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal Interval
local instance transitShotInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 460000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (q : Chart) (d : LocalPlan (q.rate/2)) (B : ℝ)
  (s : Seed.Plan d.s.β) (m : Method s.setup)
  (scope : Alarm.Course (Space Ω) m → Prop)

open Method

/-- At the observation radius, exact equality is obtained by varying the
physical mass. The interval stays inside the set of checked experiments. -/
theorem align_shot (hB : 0 < B) (norms : Collar.normalized m)
    (bounds : SurveyBounds W φ m (q.L+1) B scope (|m.badRate|+12))
    {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) (f : ℕ) :
    ∀ᶠ j in atTop, ∀ k : ℕ, j ≤ k → k ≤ j+1 → ∀ p z : Record.Box,
    let r := q.point k z
    let mesh := q.radialChoice d B s
    let probed := q.Probed φ W d B s m mesh scope r k
    let y := q.align φ W d B s m k p z
    matrixCube r.G ((10*s.δ)/256) →
    |r.i.y*Real.sqrt r.G.det/scale k-1| ≤ 2*d.s.β/1000 →
    ∀ {t ε : ℝ}, 0 ≤ t → |r.c|+t ≤ q.L*Real.exp (2*scale k) →
    0 ≤ ε → matrixCube r.G ε → 512*ε/(5*s.δ)^3 ≤ (scale j)^(-ρ)/16 →
    |q.localMean φ W d B s m k z - q.localMean φ W d B s m k p| ≤
      (scale k/(d.s.β*scale k))^(1/4:ℝ)*t/2 →
    (q.Same k p z → probed (q.point k p).c ρ (scale j) a f) →
    (¬ q.Same k p z → q.ProbedAround φ W d B s m mesh scope r k t ρ (scale j) a f) →
    |y-r.c| ≤ t ∧ q.physicalMean φ W d B s m mesh k r.i r.G y =
      q.localMean φ W d B s m k p ∧
    q.LineTest φ W d B s m scope r y k p z ρ (scale j) a f := by
  let mesh := q.radialChoice d B s
  filter_upwards [q.off_slope φ W d B s m mesh scope hB norms bounds ρ a f,
    scale_tendsto.eventually (eventually_ge_atTop 1)] with j h₀ hj
  intro k hk hk' p z r mesh' probed y hn hy t ε ht hb hε he he' hdiff hsame hspan
  let F := q.alongMean φ W d B s m k z
  let target := q.localMean φ W d B s m k p
  let α := (1:ℝ)/4*(scale j)^(-ρ)
  have hα : α ≤ 1/2 := by
    have hu := Real.rpow_le_one_of_one_le_of_nonpos hj (neg_nonpos.mpr hρ.le)
    dsimp only [α]
    linarith only [hu]
  have hk₀ := scale_pos k
  have hr := mul_pos s.beta hk₀
  have deriv {x : ℝ} (hx : |x| ≤ q.L*Real.exp (2*scale k))
      (hs : probed x ρ (scale j) a f) :
      MassSlope F (d.s.β*scale k) (scale k) α x r.c :=
    h₀ k hk hk' r le_rfl (by linarith only [hk₀]) hn hy hx hε he he' hs
  have hfin (ha : |y-r.c| ≤ t) (hd : F y = target) (hp : probed y ρ (scale j) a f) :
      |y-r.c| ≤ t ∧ F y = target ∧
      q.LineTest φ W d B s m scope r y k p z ρ (scale j) a f := by
    refine ⟨ha,hd,line_self hp ?_⟩
    change |target - F y| ≤ _
    rw [hd,sub_self,abs_zero]
    exact (Real.exp_pos _).le
  by_cases hs : q.Same k p z
  · have hey : y = (q.point k p).c := q.align_same φ W d B s m k p z hs.1 hs.2
    have hm : F y = target := by
      change q.physicalMean φ W d B s m mesh k (q.point k z).i (q.point k z).G y = _
      rw [hey,← hs.1,← hs.2]

      rfl
    have hp : probed y ρ (scale j) a f := by rw [hey]; exact hsame hs
    apply hfin _ hm hp
    apply (deriv (q.align_bound φ W d B s m k p z) hp).displacement hr hk₀ hα
    rw [hm]
    exact hdiff
  have hb₁ : |r.c-t| ≤ q.L*Real.exp (2*scale k) :=
    (abs_sub _ _).trans (by rwa [abs_of_nonneg ht])
  have hb₂ : |r.c+t| ≤ q.L*Real.exp (2*scale k) :=
    (abs_add_le _ _).trans (by rwa [abs_of_nonneg ht])
  have hh := hspan hs
  have hey : y = Match.shoot F (q.L*Real.exp (2*scale k)) target r.c := by
    unfold y align
    rw [if_neg hs]

  have hm : |y-r.c| ≤ t ∧ F y = target := by
    rw [hey]
    exact Match.seek hr hk₀ hα ht hb hdiff (deriv hb₁ hh.1) (deriv hb₂ hh.2)
  exact hfin hm.1 hm.2 (hh.at_mass hm.1)

end Critical.Trajectory.Chart
