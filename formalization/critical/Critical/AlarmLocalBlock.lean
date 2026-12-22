import Critical.AlarmLocalWeak

/-! A local factor of the positive form need only commute asymptotically
with the fixed compact cutoffs. The weak source is then locally
nonnegative, locally bounded and detectable through the same cutoffs. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory Filter Metric
open scoped ENNReal NNReal FixedMass InnerProductSpace Topology
set_option maxHeartbeats 960000


namespace LocalOrder
variable {ι H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {l : Filter ι} [NeBot l] {a b k : ι → H} {C t : ℝ}

omit [l.NeBot] in
theorem shift (ha : Tendsto (fun i => a i - b i) l (𝓝 0))
    (hk : ∀ᶠ i in l, ‖k i‖ ≤ C) (ht : Tendsto (fun i => ⟪a i,k i⟫_ℝ) l (𝓝 t)) :
    Tendsto (fun i => ⟪b i,k i⟫_ℝ) l (𝓝 t) := by
  have hh : Tendsto (fun i => ⟪a i-b i,k i⟫_ℝ) l (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (.of_forall fun _ => norm_nonneg _) (hk.mono fun i hi =>
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))) ?_)
    simpa only [norm_zero,zero_mul] using ha.norm.mul_const C
  have he := ht.sub hh
  simpa only [inner_sub_left,sub_sub_cancel,sub_zero] using he

variable {V : ι → EuclideanRealL2 →L[ℝ] H} {u z : EuclideanRealL2}
  (hC : 0 ≤ C) (hV : ∀ᶠ i in l, ‖V i‖ ≤ C)
  (hw : ∀ k : EuclideanRealL2, Tendsto (fun i => ⟪V i k,V i u⟫_ℝ) l (𝓝 ⟪k,z⟫_ℝ))

omit [l.NeBot] in
include hV hw in
theorem test (c : Lens) (R : ι → H → H)
    (hs : ∀ i x y, ⟪R i x,y⟫_ℝ = ⟪x,R i y⟫_ℝ)
    (hd : ∀ k, Tendsto (fun i => V i (c.act k)-R i (V i k)) l (𝓝 0)) (k : EuclideanRealL2) :
    Tendsto (fun i => ⟪V i (c.act k),R i (V i u)⟫_ℝ) l (𝓝 ⟪c.act (c.act k),z⟫_ℝ) := by
  have ht := shift (hd (c.act k)) (hV.mono fun i hi => (V i).le_of_opNorm_le hi u)
    (hw (c.act (c.act k)))
  simp_rw [hs] at ht
  exact ht

include hV hw hC in
theorem localize
    (hc : ∀ c : Lens, ∃ R : ι → H → H, (∀ i x y, ⟪R i x,y⟫_ℝ = ⟪x,R i y⟫_ℝ) ∧
      ∀ k, Tendsto (fun i => V i (c.act k)-R i (V i k)) l (𝓝 0)) :
    LocalOrder u z (C^2) := by
  have ht (c : Lens) (k : EuclideanRealL2) :
      Tendsto (fun i => ⟪V i (c.act k),V i (c.act u)⟫_ℝ) l (𝓝 ⟪c.act (c.act k),z⟫_ℝ) := by
    obtain ⟨R,hs,hd⟩ := hc c
    have hh := test hV hw c R hs hd k
    have hh' : Tendsto (fun i => ⟪R i (V i u),V i (c.act k)⟫_ℝ) l
        (𝓝 ⟪c.act (c.act k),z⟫_ℝ) := hh.congr fun i => real_inner_comm _ _
    have he := (hd u).neg
    simp_rw [neg_sub,neg_zero] at he
    exact (shift he (hV.mono fun i hi => (V i).le_of_opNorm_le hi (c.act k)) hh').congr
      fun i => real_inner_comm _ _
  refine ⟨sq_nonneg _,fun c => ge_of_tendsto' (ht c u) (fun _ => real_inner_self_nonneg),
    fun c k => le_of_tendsto (ht c k) ?_⟩
  filter_upwards [hV] with i hi
  refine (real_inner_le_norm _ _).trans ((mul_le_mul ((V i).le_of_opNorm_le hi _)
    ((V i).le_of_opNorm_le hi _) (norm_nonneg _) (by positivity)).trans_eq ?_)
  ring

omit [l.NeBot] in
include hV hw in
theorem detect (c : Lens) (hz : c.act z ≠ 0) (R : ι → H → H)
    (hs : ∀ i x y, ⟪R i x,y⟫_ℝ = ⟪x,R i y⟫_ℝ)
    (hd : ∀ k, Tendsto (fun i => V i (c.act k)-R i (V i k)) l (𝓝 0)) :
    ∀ᶠ i in l, R i (V i u) ≠ 0 := by
  have ht := test hV hw c R hs hd z
  rw [c.inner_norm] at ht
  filter_upwards [ht.eventually (eventually_ne_nhds (sq_pos_of_pos (norm_pos_iff.mpr hz)).ne')]
    with i hi hh
  exact hi (by rw [hh,inner_zero_right])

end LocalOrder
end Critical.Shield.Alarm
