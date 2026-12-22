import Critical.AlarmFluxMixContract

/-! The derivative of the unmarked scalar multiplying the marked
profile is controlled by the original unmarked second and third moments. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}

def scalarDrift (v : Visit (law P : Measure (Space Ω)) scope) (j : ℕ) (x : ℝ) :=
  Mass.drift (supply P) ((full v).field j x) ((full v).velocity j x)

theorem scalarDrift_eq (r : v.Retained) (ho : v.p.Origin W φ L B)
    (hj : j ≤ r.k) (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
    scalarDrift v j x =
      2 * Mass.triple (supply P) (r.field j x) v.p.a x +
      4 * Mass.factor v.p.a x * (∫ z, r.X j x z ∂supply P) * r.profile j x := by
  obtain ⟨u,w,_⟩ := r.mode_moments ho hj hx
  unfold scalarDrift Scan.Track.velocity
  rw [← earlier_field r hj,
    Mass.triple_eq _ _ _ _ (r.field_symm ho hj hx)]
  exact u.split (μ := supply P) w hx (Mass.factor v.p.a x)

private theorem scalar_ineq {t a b c d l n A H : ℝ} (ht : 0 < t)
    (hn : 1 ≤ n) (ha : |a| ≤ H/Real.sqrt n) (he : a = t*d)
    (hb : |b| ≤ A/n) (hc : |c| ≤ 32*H/n) (hl : |l| ≤ 2*t) :
    |2*c + 4*l*d*b| ≤ (64+8*A)*H/n := by
  have hp := zero_lt_one.trans_le hn
  have hh : 0 ≤ H := by
    simpa only [zero_mul] using (le_div_iff₀ (Real.sqrt_pos.mpr hp)).mp ((abs_nonneg _).trans ha)
  have he' : |t*d| ≤ H := by
    rw [← he]
    exact ha.trans (div_le_self hh (Real.one_le_sqrt.mpr hn))
  have hl' : |4*l*d| ≤ 8*H := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
    rw [abs_mul,abs_of_pos ht] at he'
    linarith only [mul_le_mul_of_nonneg_right hl (abs_nonneg d),he']
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos zero_lt_two]
  refine (add_le_add (mul_le_mul_of_nonneg_left hc zero_le_two)
    (mul_le_mul hl' hb (abs_nonneg _) (by positivity))).trans_eq ?_
  ring

theorem scalarDrift_bound (r : v.Retained) (ho : v.p.Origin W φ L B)
    (hn : 1 ≤ v.p.i.length)
    (ht : ∀ x, radiusTime x ≤ v.cut → (radiusTime x/4)^2 * scalarTrace (radiusTime x/4) ≤ 1)
    {H : ℝ} (h : r.Anchored H) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1)))
    (hb : r.profile j x ≤ 1200/β/v.p.i.length) :
    |scalarDrift v j x| ≤ (64+8*(1200/β))*H/v.p.i.length := by
  rw [scalarDrift_eq r ho hj hx]
  have hb' : |r.profile j x| ≤ 1200/β/v.p.i.length := by
    rw [abs_of_nonneg (show 0 ≤ r.profile j x from variance_nonneg _ _)]
    exact hb
  exact scalar_ineq (Mass.pos _) hn (h.size _ hj x hx).1 rfl hb'
    ((h.tensors ho ht).crude j hj x hx) (factor_small _ _)

end Critical.Shield.Alarm.OffBall.Source.Mark
