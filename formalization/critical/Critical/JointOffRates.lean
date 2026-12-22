import Critical.JointOffProxy

/-! Scale comparisons between the ball, padding and retained layer.
The common relative radius tends to zero without any rate hypothesis
on the small balls. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set
open scoped FixedMass Topology
set_option maxHeartbeats 470000

def relative (C κ L : ℝ) := 2*(κ + C*L^(-19:ℝ))
def mesh (L r : ℝ) := L^(-20:ℝ)*r
def fee (L r : ℝ) := (mesh L r)^2*L^(-60:ℝ)

theorem relative_top {L κ : ℕ → ℝ} (C : ℝ)
    (hl : Tendsto L atTop atTop) (hk : Tendsto κ atTop (𝓝 0)) :
    Tendsto (fun n => relative C (κ n) (L n)) atTop (𝓝 0) := by
  have hh : Tendsto (fun n => (L n)^(-19:ℝ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 19)).comp hl
  simpa only [relative,mul_zero,add_zero] using (hk.add (hh.const_mul C)).const_mul 2

theorem relative_size {C κ L r : ℝ} (hc : 0 ≤ C) (hk : 0 < κ) (hl : 0 < L)
    (hr : 0 < r) :
    0 < relative C κ L ∧ C*L*mesh L r ≤ relative C κ L*r/2 ∧
      κ*r ≤ relative C κ L*r/2 := by
  have he : C*L*mesh L r = C*L^(-19:ℝ)*r := by
    rw [show (-19:ℝ) = -20+1 by norm_num,Real.rpow_add hl,Real.rpow_one]
    unfold mesh
    ring
  rw [he]
  have h₀ : 0 ≤ C*L^(-19:ℝ)*r := by positivity
  have h₁ := mul_pos hk hr
  unfold relative
  exact ⟨by positivity,by linarith only [h₁],by linarith only [h₀]⟩

theorem fees {L : ℕ → ℝ} (hl : Tendsto L atTop atTop) (B : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {r : ℝ}, 0 < r → B/r^2*fee (L n) r ≤ ε/4 := by
  have hh : Tendsto (fun n => B*(L n)^(-100:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 100)).comp hl).const_mul B)
  filter_upwards [hh.eventually (gt_mem_nhds (show 0 < ε/4 by positivity)),
    hl.eventually_gt_atTop 0] with n hn h₀
  intro r hr
  refine le_trans (le_of_eq ?_) hn.le
  change _ = B*(L n)^(-100:ℝ)
  rw [show (-100:ℝ) = (-20+-20)+-60 by norm_num,Real.rpow_add h₀,Real.rpow_add h₀]
  unfold fee mesh
  field_simp
  ring

variable {β D E t u : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {p : Course (Space Ω) m} {k l : ℕ} {ht : 0 < t} {V : Space Ω → UnitTorusOperator}

theorem Replay.proxied (h : Replay W φ m p k ht V D E)
    {A : Set (Space Ω)} {y : UnitTorus} {R : ℝ}
    (hk : k < p.r.k) (hl : l < p.r.k) (hu : 0 < u)
    (hR : 0 < R) (hd : R + m.padding φ p.i p.r l ≤ u/2) (hp : D ≤ u/2)
    (ha : m.localized W φ p.i p.r l (testing R y) A)
    (z : UnitTorus) (ψ : Test) {ε : ℝ} (he : ‖ψ‖*E ≤ ε/4) :
    Proxy (supply P) A (h.price ψ z)
      (centeredKernelStatistic (supply P) (physicalFullKernelCellPairing ht V ψ univ))
      (centeredKernelStatistic (supply P)
        (physicalFullKernelCellPairing ht V (removed (2*u) (y-z) ψ) univ)) ε := by
  have hu' := half_le_self hu.le
  have hm : 0 ≤ m.padding φ p.i p.r l :=
    (mul_nonneg p.i.positive.le φ.radius_nonneg).trans (le_max_left _ _)
  have hh := independent (p := p) hk hl hu hR (hd.trans hu') (h.margin.trans hp)
    ((le_add_of_nonneg_right hm).trans hd) ha (h.proxy ψ u y z) (h.proxy_measurable _ _ _ _) ε
  exact ⟨_,_,h.shifted ψ z,h.shifted _ z,hh,
    fun ω => (h.proxy_bound hu (hp.trans hu') y z ψ ω).trans he⟩

end Critical.Shield.Alarm.OffBall
