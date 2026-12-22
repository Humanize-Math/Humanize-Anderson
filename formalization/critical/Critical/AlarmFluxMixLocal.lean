import Critical.AlarmFluxMixSpread
import Critical.AlarmFluxMixLimit

/-! A same-scale criterion for the marked marginal.  Only the seed,
the normalized local changes, and the smooth source are priced. -/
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


local notation "τ" => Scan.Track.logRadius (full v)

structure MixedLocal (r : v.Retained) (H : ℝ) : Prop where
  positive : 0 ≤ H
  seed : volumeCost (mixedAt v (τ 0) 0 (τ 0)) ≤ radiusTime (τ 0)*H
  changes : (∑ l ∈ Finset.range r.k, mixedChange v l) ≤ H / v.p.i.length
  smooth : ∀ l < r.k, ∀ t ∈ Ioo (τ l) (τ (l+1)),
    volumeCost (mixedSource v t l t) ≤
      radiusTime t * (H/v.p.i.length + H*Real.exp (-(t-τ 0)))

theorem MixedLocal.mixed {r : v.Retained} {H : ℝ} (d : MixedLocal r H)
    (ho : v.p.Origin W φ L B) : Mixed r (2*H) := by
  intro k hk y hy
  rw [tick_same r hk.le,tick_same r hk] at hy
  rw [← mixed_self r hk.le]
  have hK : k ≤ v.j := hk.le.trans r.prior
  have hp := v.p.i.length_pos
  have hH := d.positive
  have h₀ : τ 0 ≤ y := (Scan.log_order (full v) (Nat.zero_le k) (Nat.le_succ_of_le hK)).trans hy.1
  let A := radiusTime y * (H/v.p.i.length + H*Real.exp (-(y-τ 0)))
  have hy' := Mass.pos y
  have hA : 0 ≤ A := by unfold A; positivity
  have hflow := transport_pieces (t := τ) (f := mixedAt v y) hA hy
    (fun l hl => (full v).ordered l (hl.trans hK))
    (fun _ hl => (mixed_flow ho (hl.trans hK) y).1)
    (fun l hl t ht hty =>
      ⟨_,(mixed_flow ho (hl.trans hK) y).2 t ht,
        (spread_l1 (F := fun u => mixedSource v u l t) hty
          (fun hw => source_spread ho (hl.trans hK) ht hw)).trans
            ((d.smooth l (hl.trans_lt hk) t ht).trans
              (cubic_weight hty (τ 0) (div_nonneg hH hp.le) H))⟩)
  have hc : volumeCost (mixedAt v y 0 (τ 0)) ≤ radiusTime y * (H*Real.exp (-(y-τ 0))) := by
    refine (spread_l1 (F := fun u => mixedAt v u 0 (τ 0)) h₀
      (fun hw => mixed_spread ho (Nat.zero_le _) (left_mem_Icc.mpr
        ((full v).ordered _ (Nat.zero_le _))) hw)).trans (d.seed.trans ?_)
    have he := cubic_weight h₀ (τ 0) (le_refl (0:ℝ)) H
    simp only [sub_self,neg_zero,Real.exp_zero,mul_one,zero_add] at he
    exact he.trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (sub_nonpos.mpr h₀)))
  have hj : (∑ l ∈ Finset.range k, Mass.jumpCost τ (mixedAt v y) l) ≤
      radiusTime y * (H/v.p.i.length) := by
    refine (Finset.sum_le_sum (g := fun l => radiusTime y * mixedChange v l) ?_).trans ?_
    · intro l hl
      have ht := Finset.mem_range.mp hl
      exact mixed_jump_cost ho (ht.trans_le hK)
        ((Scan.log_order (full v) ht (Nat.le_succ_of_le hK)).trans hy.1)
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hy'.le
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk.le)
      (fun _ _ _ => div_nonneg (volumeCost_pos _) (Mass.pos _).le)).trans d.changes
  refine hflow.trans ((add_le_add (add_le_add hc le_rfl) hj).trans ?_)
  rw [Visit.Retained.allowance,tick_same r (Nat.zero_le _)]
  unfold A
  have hn := mul_nonneg hy'.le (mul_nonneg (mul_nonneg zero_le_two hH)
    (Real.exp_pos (-(r.logRadius (r.k+1)-y))).le)
  rw [mul_add (radiusTime y) _ (2*H*Real.exp (-(r.logRadius (r.k+1)-y)))]
  exact le_add_of_le_of_nonneg (le_of_eq (by ring)) hn

theorem MixedAnchors.of_local {b : ℕ → Visit (law P : Measure (Space Ω)) scope}
    {step : ∀ n, (b n).Retained} (ho : ∀ n, (b n).p.Origin W φ L B)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hc : ∀ᶠ n in atTop, MixedLocal (step n) (e n)) :
    MixedAnchors step := by
  have hv := he.const_mul 2
  rw [mul_zero] at hv
  refine ⟨_,hv,?_⟩
  filter_upwards [hc] with n hn
  exact ⟨mul_nonneg zero_le_two hn.positive,hn.mixed (ho n)⟩

end Critical.Shield.Alarm.OffBall.Source.Mark

