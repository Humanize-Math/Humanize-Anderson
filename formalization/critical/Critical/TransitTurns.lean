import Critical.TransitGain
import Critical.AlarmOffScope
import Critical.JointOffWindow

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Method Filter Set
open scoped FixedMass InnerProductSpace Interval Topology
local instance transitTurnsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 560000
set_option synthInstance.maxHeartbeats 95000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (d : LocalPlan (q.rate/2)) (B : ℝ) (s : Seed.Plan d.s.β) (m : Method s.setup)
  (mesh : q.RadialChoice d B s)
  (scope : Alarm.Course (Space Ω) m → Prop)

/-- The hypotheses on an open segment expressed at the sampling points,
without any prescribed endpoint reading. -/
def Probed {N : ℝ} (p : Record.Point N q.L) (l : ℕ) (x ρ S a : ℝ) (f : ℕ) : Prop :=
  ∀ (hr : Nonempty (Seed.Mesh s.setup (scale l) (Seed.micro (q.L+1) B p.i)))
    (hn : 0 < (⌊p.i.length⌋₊:ℝ)),
    q.OffMass φ W d B s m mesh p l hr hn scope x ρ S a f

theorem off_slope (hB : 0 < B) (norms : Collar.normalized m)
    (bounds : SurveyBounds W φ m (q.L+1) B scope (|m.badRate|+12)) (ρ a : ℝ) (f : ℕ) :
    ∀ᶠ j in atTop, ∀ l : ℕ, j ≤ l → l ≤ j+1 → ∀ {N : ℝ} (r : Record.Point N q.L),
      scale l ≤ N → N ≤ 2*scale l → matrixCube r.G ((10*s.δ)/256) →
      |r.i.y*Real.sqrt r.G.det/N-1| ≤ 2*d.s.β/1000 →
      ∀ {x ε : ℝ}, |x| ≤ q.L*Real.exp (2*N) →
      0 ≤ ε → matrixCube r.G ε → 512*ε/(5*s.δ)^3 ≤ (scale j)^(-ρ)/16 →
      q.Probed φ W d B s m mesh scope r l x ρ (scale j) a f →
      MassSlope (q.physicalMean φ W d B s m mesh l r.i r.G) (d.s.β*scale l) N
        ((1:ℝ)/4*(scale j)^(-ρ)) x r.c := by
  have prof : m.Profiles := bounds.family.elim fun fam => fam.profiles
  obtain ⟨κ₀,hκ,T,hT⟩ := bounds.small
  have he : ∀ᶠ N in atTop, q.OffEstimate φ W d B s m scope κ₀ N := by
    filter_upwards [eventually_ge_atTop T] with N hN
    intro i c x G hG hn r hs
    have hu := bounds.origin _ (hs hn r)
    exact hT _ _ _ _ _ _ _ (hN.trans hu.start.low) (hs hn r)
  obtain ⟨J,hJ⟩ := q.ball_estimate φ W d B s m scope hB prof bounds.origin bounds.trust hκ hκ
  obtain ⟨S,hS⟩ := bounds.uniform
  let w := max a (Ladder.price (2*J))
  have hw : 0 ≤ w := le_trans (by unfold Ladder.price; positivity) (le_max_right _ _)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (scale_tendsto.eventually
    (((he.and (hJ f)).and (q.recovery φ W d B s m scope hB prof bounds.origin bounds.trust J f)).and
      (m.compressed W φ prof (2*J))))
  filter_upwards [q.cluster_slope φ W d B s m mesh hB norms ρ hw, eventually_ge_atTop k,
    scale_tendsto.eventually (eventually_ge_atTop 1),
    scale_tendsto.eventually (eventually_ge_atTop S)] with j h₀ h₁ h₂ h₃
  intro l hj hl N r hlow hhi hn hy x ε hx hε hG hε' hp
  have hlo : scale j ≤ N := (scale_mono hj).trans hlow
  have hline : Seed.Principal r.kinetic := by
    apply Seed.recorded_principal
    intro a b
    exact (hn a b).trans (by linarith only [s.small])
  apply h₀ l hj hl r hlow hhi hn hy hx hε hG hε'
  intro hr ht
  obtain ⟨⟨⟨ho,hb⟩,hu⟩,hc⟩ := hk l (h₁.trans hj)
  have hball := q.off_mass φ W d B s m mesh r l hr ht scope ho (hp hr ht)
  have hpack := q.ball_mass φ W d B s m mesh r l hr ht scope hb h₂ hball
  obtain ⟨D,U,hD,hU,hs,hm⟩ := q.packed_mass φ W d B s m mesh scope r l hr ht hu
    (scale_pos j) (scale_mono hj) (h₂.trans hlo) hpack
  have ht' := (h₃.trans hlo).trans r.size.length.ge
  exact q.cluster_mass φ W d B s m mesh r l hr ht hc hx hB hlow (scale_pos j)
    (scale_mono hj) hline (le_max_right _ _)
    ⟨D,U,hD,hU,fun c h => ⟨(hS _ _ _ _ _ ht' (hs c h).1).1,(hs c h).2⟩,hm⟩

end Critical.Trajectory.Chart
