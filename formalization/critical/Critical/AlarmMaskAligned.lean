import Critical.AlarmMaskSmooth

/-! Scale separation and graph control replace the marked response
by the unmarked inverse for purposes of compact-test commutation. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop}
  {v : ℕ → Visit (law P : Measure (Space Ω)) scope} {z : ℕ → Space Ω}
  {h f : EuclideanRealL2} {d : ℕ}


namespace Series
variable {x : Series v z} {a : TestingScale (windows v z)}

theorem beam_dense {A B : ℕ × ℕ → Beam} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hu : ∀ᶠ p in rareIteratedLimit, ‖A p‖ ≤ C)
    (hv : ∀ p u, ‖B p u‖ ≤ D*‖u‖)
    (ht : ∀ k : RareWeakPDETest,
      Tendsto (fun p => A p k.asLp-B p k.asLp) rareIteratedLimit (𝓝 0)) (f : EuclideanRealL2) :
    Tendsto (fun p => A p f-B p f) rareIteratedLimit (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < C+D+1 := by positivity
  obtain ⟨k,hk⟩ := denseRange_rareWeakPDETest_asLp.exists_dist_lt f (div_pos (half_pos hε) hd)
  rw [dist_eq_norm,lt_div_iff₀ hd] at hk
  filter_upwards [hu,Metric.tendsto_nhds.mp (ht k) _ (half_pos hε)] with p hp hh
  rw [dist_zero_right] at hh ⊢
  have he : A p f-B p f = A p (f-k.asLp) + (A p k.asLp-B p k.asLp) - B p (f-k.asLp) := by
    rw [map_sub,map_sub]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans_lt ((add_le_add (norm_add_le _ _) le_rfl).trans_lt ?_)
  linarith only [hk,hh,(A p).le_of_opNorm_le hp (f-k.asLp),hv p (f-k.asLp),
    norm_nonneg (f-k.asLp)]

namespace Aligned
variable (b : x.Aligned d a) (hr : ∀ n, (v n).p.Origin W φ L B)

include b in
theorem apply (p : ℕ × ℕ) (f : EuclideanRealL2) :
    x.distorted d a false p f =
      let y := (x.track p.2).medium (d+p.1)
      y.state (terminalSmoothing a.α ((x.track p.2).level (d+p.1)).s b.pos.le y.step.pos
        ((windows v z p.2).view.adjoint f)) := by
  have he {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (h : t = s) :
      terminalSmoothing a.α t b.pos.le ht = terminalSmoothing a.α s b.pos.le hs := by
    subst s
    rfl
  change ((x.track p.2).medium (d+p.1)).state
    (a.S p ((windows v z p.2).view.adjoint f)) = _
  rw [TestingScale.S,he (a.positive p) ((x.track p.2).level (d+p.1)).stage.pos (b.time p)]

include b hr

theorem size : ∀ᶠ p in rareIteratedLimit, ‖x.distorted d a false p‖ ≤
    Medium.ceiling a.α (10*q.setup.δ) := by
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have hc := Medium.ceiling_nonneg b.pos hd
  filter_upwards [iterated_second.eventually (a.vanishing.eventually
    (gt_mem_nhds zero_lt_one))] with p hp
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro f
  let y := (x.track p.2).medium (d+p.1)
  obtain ⟨G,hG,hk,_⟩ := (hr p.2).reference ((v p.2).j-(d+p.1))
  have hs : ((x.track p.2).level (d+p.1)).s ≤ 1 :=
    ((x.track p.2).prior _).trans hp.le
  rw [b.apply]
  exact (y.test_uniform hG (hk.trans (matrixKinetic_eq_heat hG)) hd b.pos hs _).trans
    (mul_le_mul_of_nonneg_left ((windows v z p.2).lift_norm f) hc)

theorem approx (f : EuclideanRealL2) :
    Tendsto (fun p => x.distorted d a false p f - x.inverseLift d p f)
      rareIteratedLimit (𝓝 0) := by
  let D := 10*q.setup.δ
  have hd : 0 < D := mul_pos (by norm_num) q.setup.pos
  refine beam_dense (Medium.ceiling_nonneg b.pos hd) (inv_nonneg.mpr hd.le) (b.size hr)
    (x.inverseLift_bound d) (fun k => ?_) f
  have ht := (a.small.mul_const (TestingScale.energy k)).const_mul ((4+a.α)/D)
  rw [zero_mul,mul_zero] at ht
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (.of_forall fun _ => norm_nonneg _) ((iterated_second.eventually (a.ready k)).mono
      fun p hp => ?_) ht)
  obtain ⟨u,hu,_,_,hb⟩ := hp
  let y := (x.track p.2).medium (d+p.1)
  obtain ⟨G,hG,hk,_⟩ := (hr p.2).reference ((v p.2).j-(d+p.1))
  have hh := y.test_approx hG (hk.trans (matrixKinetic_eq_heat hG)) hd b.pos.le u
  rw [hu] at hh
  rw [b.apply]
  have ha := b.pos
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [b.time p]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb
    (div_nonneg y.step.pos.le (windows v z p.2).pos.le))
  rw [← mul_assoc,div_mul_cancel₀ _ (windows v z p.2).pos.ne']

end Aligned
end Series
end Critical.Shield.Alarm
