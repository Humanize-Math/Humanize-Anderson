import PaperAlignment.MassDisplacement

/-! Transfer of interior terminal values between different stopping schedules.
Only common-radius comparisons up to the second stopping time are used. -/
noncomputable section
namespace Critical.Cap.Sweep
open Set
set_option maxHeartbeats 370000
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {R ε : ℝ} {D : Set X} {E : Set Y} {F : X → ℝ} {G : Y → ℝ}
    (p : Sweep R F D) (q : Sweep R G E)

theorem prior {x : X} (hx : x ∈ D) (hR : 0 < R) (h : |F x| ≤ R)
    {t : ℝ} (ht : t ∈ p.I) : |p.m (x,t)| ≤ |F x| + R/10 := by
  obtain ⟨hl,he⟩ := p.clipped hx hR h
  let r := (p.radial x hx t ht ((p.finish.2 ht).trans_eq hl.symm)).some
  rw [he]
  change |p.a (x,t)/p.q x| ≤ |p.a (x,p.stop x)/p.q x| + R/10
  by_contra! hbad
  have hh : 0 ≤ |p.a (x,t)/p.q x| - r.A/2 - r.J := by
    linarith only [hbad,r.cost,abs_nonneg (p.a (x,p.stop x)/p.q x)]
  linarith only [mul_le_mul_of_nonneg_right r.run.one_le hh,r.run.growth,hbad,r.cost]

def PairedUntil (x : X) (y : Y) (ε : ℝ) : Prop :=
  ∀ s ∈ q.I, s ≤ q.stop y → ∃ t ∈ p.I,
    (s = q.last → t = p.last) ∧ |p.m (x,t) - q.m (y,s)| ≤ ε

theorem transfer {x : X} {y : Y} (hx : x ∈ D) (hy : y ∈ E)
    (hε : 0 ≤ ε) (h : |F x| + ε < R) (hc : p.PairedUntil q x y ε) :
    q.stop y = q.last ∧ |G y| < R ∧ |G y - F x| ≤ ε := by
  have hR : 0 < R := by linarith only [h,hε,abs_nonneg (F x)]
  have hu : |F x| ≤ R := by linarith only [h,hε]
  obtain ⟨t,ht,he,ha⟩ := hc _ (q.stops y hy) le_rfl
  have hb : |q.m (y,q.stop y)| ≤ |p.m (x,t)| + ε := by
    rw [abs_sub_comm] at ha
    have hh := abs_add_le (q.m (y,q.stop y) - p.m (x,t)) (p.m (x,t))
    rw [sub_add_cancel] at hh
    linarith only [hh,ha]
  have hs : q.stop y = q.last := by
    refine le_antisymm (q.finish.2 (q.stops _ hy)) (not_lt.mp fun hn => ?_)
    linarith only [q.exit_value hy hn,p.prior hx hR hu ht,hb,hR,h,hε]
  obtain ⟨hp,hf⟩ := p.clipped hx hR hu
  rw [he hs,← hp,← hf] at ha hb
  have hl : |q.m (y,q.stop y)| < R := hb.trans_lt h
  have hg : G y = q.m (y,q.stop y) := by
    have hc : G y = clip R (q.m (y,q.stop y)) := q.output _ hy
    rw [hc,clip,min_eq_right (by linarith only [(abs_lt.mp hl).2,hR]),
      max_eq_right (by linarith only [(abs_lt.mp hl).1,hR])]
  rw [hg,abs_sub_comm]
  exact ⟨hs,hl,ha⟩

end Critical.Cap.Sweep
