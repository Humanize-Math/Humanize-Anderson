import Critical.TransitMomentControl

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitMomentQuarterInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Alarm.OffBall
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

/-- The gap is unchanged when the reference scales are halved twice.
One choice of window controls the largest permitted gap. -/
theorem fourfold_capacity (hp : 0 < β) (hb : β ≤ 1/100000000) :
    ∃ K : ℝ, 1 ≤ K ∧ 1 < (β/6)^(1/4:ℝ)*K ∧ 8*(10*(4*β))*K < 1/100 := by
  let z := (β/6)^(1/4:ℝ)
  have hz : 0 < z := by unfold z; positivity
  have he : z ^ 4 = β/6 := by
    unfold z
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ β/6)]
    norm_num
  have hu : z ≤ 1/100 := by
    apply (pow_le_pow_iff_left₀ hz.le (by norm_num : (0:ℝ) ≤ 1/100)
      (by decide : (4:ℕ) ≠ 0)).mp
    rw [he]
    linarith
  refine ⟨2/z,(le_div_iff₀ hz).mpr (by linarith),?_,?_⟩
  · change 1 < z * (2/z)
    rw [mul_div_cancel₀ _ hz.ne']
    norm_num
  · rw [← mul_div_assoc,div_lt_iff₀ hz]
    have hl := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz.le hu 3) hz.le
    rw [← pow_succ,he] at hl
    linarith

open Alarm.OffBall.Source.Scan

theorem all_inward_quarter (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L : ℝ) (hl : 0 ≤ L+1)
    (d : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ 4*β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4) :
    ∀ᶠ l in atTop, ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, ∀ a : Course (Space Ω) m,
      a.i.length = N → AdmissibleRecord W φ q m L B J a →
        Inward a P R ((rateAt l).height φ β J) := by
  obtain ⟨K,hK,hm,hk⟩ := fourfold_capacity q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ 4*β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  filter_upwards [uniform_closed W φ m L hl d hb hT] with l he
  filter_upwards [eventually_gt_atTop (100*(radialPrice m P (rateAt l)+1)),
    eventually_ge_atTop (40:ℝ)] with R hR hp
  filter_upwards [Vary.large_height φ (rateAt l) q.beta (2*R)] with J hJ
  obtain ⟨e,h,hmean⟩ := he J
  filter_upwards [inward hl hb d hh hK hk' hT h (hmean K hm)] with N hN
  intro a ha hr
  exact hN a ha hr R hR hp (by linarith only [hJ,hp])

/-- The probability and the one-cell activation bound are simultaneous
along the actual pre-insertion prefix. The mesh length can vary with
the parameter, provided the clipping integer remains the same. -/
theorem rolling_survey_quarter (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    {H : ℝ} (hH : 0 ≤ H) (hc : Clipping W φ (H+10) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ 4*β) (hu : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∀ f : ℕ, ∀ᶠ A in atTop,
    ∀ (s : Gauge W φ m B A) {w : Input} {y : ℝ} (_p : s.Shot y)
      (_g : Gauge W φ m B (-w.1)) (h : s.Room w),
      w ∈ Plate β J A → ⌊-w.1⌋₊ = ⌊A⌋₊ → y ≤ -β*(-w.1) → s.BeforeShot w y R →
      h.Activation (s.grid.firstFace y) (Real.exp (-β*A)) ∧ ∀ k < s.grid.firstFace y,
        (ν₀).real {z | ¬ Cloud.CompactPast s.grid (fun l => h.mask l z) k n f A} ≤
          Real.exp (-H*A) := by
  obtain ⟨K,hK,hm,hk⟩ := fourfold_capacity q.beta hu
  have hk' : 8*(10*q.setup.δ)*K < 1/100 := by
    have hh : q.setup.δ ≤ 4*β := hδ
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [hh]) (zero_le_one.trans hK)) hk
  obtain ⟨l,hpeel,hin⟩ := ((uniform_closed W φ m 2 (by norm_num) d hB hT).and
    (all_inward_quarter W φ m 2 (by norm_num) d hh hB hδ hu hT)).exists
  filter_upwards [hin] with R hr
  have hl := (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id).const_mul_atTop
    (by norm_num : (0:ℝ) < 2)
  filter_upwards [hl.eventually hr] with J hJ
  obtain ⟨e,he,_⟩ := hpeel (2*J)
  obtain ⟨n,hn,hp⟩ := cloud_seen W φ m he hB d hH hc hT hh hK hk' hm
  refine ⟨n,hn,?_⟩
  intro f
  obtain ⟨T,ht⟩ := eventually_atTop.mp (hJ.and (hp f))
  let V := 1 + Real.log (8*(2+1+B+1))/2
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (20*V/β)]
    with A ha h₀ s w y p g h hw hf hy hs
  have hv : V ≤ β*A/20 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 20),mul_comm V,mul_comm β]
    exact (div_le_iff₀ q.beta).mp h₀
  obtain ⟨hi,hc⟩ := ht _ (ha.trans hw.1)
  have he := hi _ (g.at_length _) (g.valid hw.2.2)
  obtain ⟨h₁,h₂⟩ := h.passage p g hw hf hv hy hs he
  refine ⟨h₁,?_⟩
  intro k hk
  obtain ⟨hq,hk',_⟩ := same_faces s p g hf hy
  have hu := hc g (w := w) (hk.le.trans (hq.trans_le hk'))
    (recorded_cloud g w (h₂ k hk)) (h.aligned g hf) rfl
  refine (measureReal_mono ?_).trans (hu.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hw.1 (neg_nonpos.mpr hH))))
  intro z hz' hgood
  exact hz' (h.history_before p g hw.1 hf hy hk hgood)


/-- The measured prefix suffices even at the last, shorter step or at an
integer change of cutoff. All unmeasured steps are counted deterministically. -/
theorem late_survey_quarter (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    {H : ℝ} (hH : 0 ≤ H) (hc : Clipping W φ (H+10) B) (hT : TalentiSharpSobolev4)
    (hh : 103 < m.H) (hδ : q.δ ≤ 4*β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∃ n : ℕ, 0 < n ∧ ∀ f : ℕ, ∀ᶠ A in atTop,
    ∀ (s : Gauge W φ m B A) {w : Input} {y : ℝ} (_p : s.Shot y) (h : s.Room w),
      w ∈ Plate β J A → -A/100 ≤ y → s.BeforeShot w y R → (∀ᶠ u in 𝓝 w, s.Room u) →
      (ν₀).real (h.cloud (s.grid.firstFace y) n f) ≤ Real.exp (-H*A) := by
  obtain ⟨T,ht⟩ := lag_step (W:=W) (φ:=φ) (B:=B) m
  have hh₀ := (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually
    (rolling_survey_quarter W φ m hB d hH hc hT hh hδ hu)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hg
  filter_upwards [hh₀,eventually_gt_atTop (0:ℝ)] with R hr hR
  filter_upwards [hr,eventually_gt_atTop (0:ℝ)] with J hJ hj
  obtain ⟨n,hn,h₂⟩ := hJ
  refine ⟨(2*(2^T+2)+1)^4*n+T,by positivity,?_⟩
  intro f
  filter_upwards [h₂ f,ht,account W φ m B,eventually_ge_atTop M,
    eventually_gt_atTop (64*(2*J))] with A he ha hacc h₁ h₃ s w y p h hP hx hs hW
  obtain ⟨k,hk,hv,hk',hy,hl⟩ := ha p hx
  have h₀ : Through (s.rolling (-w.1) w.2.1) P (s.grid.logPoint (k+2)) R :=
    fun i hi t h ht => (s.ratio_le w i t _).mp (hs i hi t h (ht.trans_lt hy))
  have hs₀ : (ν₀).real (h.cloud k n f) ≤ Real.exp (-H*A) := by
    refine h.cloud_closed (Real.exp_pos _).le (hacc s) (by omega) ?_
    refine (dense_modes hW hj h₃ hR hP h₀).mono ?_
    rintro u ⟨g,hl',hf,hu,hc⟩
    obtain ⟨b⟩ := hM _ (h₁.trans hl')
    have h₄ : -u.1 ≤ (⌊A⌋₊:ℝ)+1 := by rw [← hf]; exact (Nat.lt_floor_add_one _).le
    have h₅ : s.grid.logPoint (k+2) ≤ -β*(-u.1) :=
      hl.trans (mul_le_mul_of_nonpos_left
        (h₄.trans (add_le_add (Nat.floor_le s.pos.le) le_rfl)) (neg_nonpos.mpr q.beta.le))
    have h₆ : s.BeforeShot u (s.grid.logPoint (k+2)) (2*R) :=
      fun i hi t ht ht' => (s.ratio_le u i t _).mpr (hc i hi t ht ht'.le)
    exact ⟨g,(he s (s.full_trial hk) b g ⟨hl',h₄,hu⟩ hf h₅ h₆).2 k
      (by rw [s.first_full hk]; exact Nat.lt_succ_self _)⟩
  refine (measureReal_mono ?_).trans hs₀
  exact fun z hz h' => hz (Cloud.CompactPast.spill h' (by omega) hv hk')

namespace Room
open Alarm.Selection
private def testTrust (m : Method q.setup) (P : ProbabilityMeasure Ω) (ρ : Cutoff)
    (x τ : ℝ) (a : RealAxis.HeatSymbol) (b : Sample (Space Ω)) {t : ℝ} (ht : 0 < t) :=
  let w := Real.sqrt t
  let tile := (Seed.cover (Real.sqrt_pos.mpr ht)).some
  ∀ u : Fin tile.n, (law P : Measure (Space Ω)).real
    {ω | ∃ y, dist y (tile.center u) ≤ 2*w ∧
      (m.H-2 ≤ (m.probes w).run b a t (m.C*⌊ρ.length⌋₊*w) ω y ∨
        Screen.rayleigh a (Screen.form (b.A ω)) t (testing (m.width.B*w) y) ≤ 7*(10*q.setup.δ))}
    ≤ Seed.deviation ρ x τ t


private theorem test_at {a b : Course (Space Ω) m}
    (hs : Sync a b) (hx : a.x = b.x) {j : ℕ}
    (ht : ∀ l ≤ j+1, a.r.t l = b.r.t l)
    (hu : b.trusted (supply P) j) : a.trusted (supply P) j := by
  change testTrust m P a.i a.x a.τ a.a (a.pre j) (a.r.pos (j+1))
  have he := hs.phase j (fun l hl => ht l (hl.trans (Nat.le_succ j)))
  have hb (τ t : ℝ) (hp : 0 < t) (he : τ = b.τ) (ht : t = b.r.t (j+1)) :
      testTrust m P b.i b.x τ b.a (b.pre j) hp := by
    subst τ t
    exact hu
  rw [hs.input,hx,hs.symbol,he]
  exact hb _ _ _ hs.start (ht _ le_rfl)

end Room

theorem active_cores_sharp_quarter (d : Family m) (hh : 103 < m.H) (hb : 0 < B) (hδ : q.δ ≤ 4*β)
    (hu : β ≤ 1/100000000) (hT : TalentiSharpSobolev4) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ N in atTop, ActiveCoreSharp W φ m B J R N := by
  obtain ⟨l,hr⟩ := (all_inward_quarter W φ m 2 (by norm_num) d hh hb hδ hu hT).exists
  filter_upwards [hr] with R hr
  have hm := (show Tendsto (fun t : ℝ => t) atTop atTop from tendsto_id).const_mul_atTop
    (by norm_num : (0:ℝ) < 2)
  filter_upwards [hm.eventually hr] with J hr
  obtain ⟨U,hU⟩ := eventually_atTop.mp hr
  let V := 1 + Real.log (8*(2+1+B+1))/2
  filter_upwards [eventually_ge_atTop U,eventually_ge_atTop (1:ℝ),eventually_ge_atTop (20*V/β)]
    with N hN h₁ h₂
  intro A s hn w h v hm hf hs y p hy hc
  let a := v.sample w.2.1
  have ha : a.i.length = -w.1 := v.at_length _
  have hn' := (hN.trans hn).trans hm
  have hu := hU _ hn'
  have hw := hu a ha (v.valid hs)
  have heq : s.startTime = a.τ := (h.sync_course (v := v) hm hf).start
  have hy' : y ≤ a.r.logPoint a.r.k := by rw [final_radius]; exact hy
  obtain ⟨hk,ht⟩ := s.grid.first_match a.r heq
    ((s.grid.logPoint_mono (Nat.zero_le _)).trans p.arc.1)
    (p.arc.2.trans (s.grid.log_terminal _)) hy'
  have h₀ : a.r.logPoint 0 ≤ y := (s.start_order v hm).trans
    ((s.grid.logPoint_mono (Nat.zero_le _)).trans p.arc.1)
  have hx : Face a y (s.grid.firstFace y) := by
    rw [hk]
    exact ⟨(a.r.first_spec h₀ hy').1,(a.r.first_spec h₀ hy').2⟩
  have hcap := (hc.near (by linarith only [hw.large]) hw.gap hx).1
  have hpr := hw.reliable.2 _ hx.bound hcap

  have hv : V ≤ β*A/20 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 20),mul_comm V,mul_comm β]
    exact (div_le_iff₀ q.beta).mp (h₂.trans hn)
  have he : -w.1 ≤ (⌊A⌋₊:ℝ)+1 := (Nat.lt_floor_add_one _).le.trans_eq (by rw [hf])
  refine h.earlier_sharp (J := J) ⟨hm,he,hs⟩ (h₁.trans hn) hv hf p.bound ?_ ?_
  · intro j hj
    exact (lt_of_not_ge fun hu => not_le.mpr hj (s.grid.first_le hu)).le
  intro j hj
  exact Room.test_at (h.sync_course (v := v) hm hf) rfl
    (fun t h => ht t (h.trans hj)) (hpr _ hj)


theorem late_activation_sharp_quarter (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (hB : 0 < B) (d : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ 4*β) (hu : β ≤ 1/100000000)
    (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ᶠ A in atTop,
    ∀ (s : Gauge W φ m B A) {w : Input} {y : ℝ} (_p : s.Shot y) (h : s.Room w),
      w ∈ Plate β J A → s.BeforeShot w y R → (∀ᶠ u in 𝓝 w, s.Room u) →
      h.LateCells (s.grid.firstFace y) (Real.exp ((12/5)*y)) →
      h.Activation (s.grid.firstFace y) (Real.exp ((12/5)*y)) := by
  have hh₀ := (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2)).eventually
    (active_cores_sharp_quarter (W:=W) (φ:=φ) d hh hB hδ hu hT)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hg
  filter_upwards [hh₀,eventually_gt_atTop (0:ℝ)] with R hr hR
  filter_upwards [hr,eventually_gt_atTop (0:ℝ)] with J hJ hj
  filter_upwards [hJ,eventually_ge_atTop M,eventually_gt_atTop (64*(2*J))]
    with A ha h₁ h₃ s w y p h hP hs hW he l hl
  by_cases hh₁ : -β*(-w.1) ≤ s.grid.logPoint (l+1)
  · exact he l hl hh₁
  have h₀ : s.grid.logPoint (l+1) < y := lt_of_not_ge
    fun hu => not_le.mpr hl (s.grid.first_le hu)
  obtain ⟨t,ht,hy⟩ := exists_between (lt_min h₀ (lt_of_not_ge hh₁))
  obtain ⟨hy,hy'⟩ := lt_min_iff.mp hy
  have ht' : s.Shot t :=
    let H := s.grid.first_spec ((s.grid.logPoint_mono (Nat.zero_le _)).trans ht.le)
      (hy.le.trans (p.arc.2.trans (s.grid.log_terminal _)))
    ⟨H.1,H.2⟩
  have h₄ : l < s.grid.firstFace t :=
    lt_of_not_ge fun hl' => not_le.mpr ht (ht'.arc.2.trans
      (s.grid.logPoint_mono (Nat.succ_le_succ hl')))
  have h₅ : Through (s.rolling (-w.1) w.2.1) P t R :=
    fun i hi t' h ht => (s.ratio_le w i t' _).mp (hs i hi t' h (ht.trans_lt hy))
  have h₆ : ∀ᶠ u : Input in 𝓝 w, t < -β*(-u.1) :=
    (show ContinuousAt (fun u : Input => -β*(-u.1)) w by fun_prop).eventually
      (lt_mem_nhds hy')
  suffices h.Activation (s.grid.firstFace t) (Real.exp ((12/5)*y)) from this l h₄
  refine h.activation_limit ht'.bound (Real.exp_pos _).le ?_
  refine ((dense_modes hW hj h₃ hR hP h₅).and_eventually h₆).mono ?_
  rintro u ⟨⟨g,hl',hf,hu,hc⟩,hx⟩
  obtain ⟨b⟩ := hM _ (h₁.trans hl')
  have hprior := ha s le_rfl g b hl' hf hu ht' hx.le ((s.through b _ hl' hf hx).mp hc)
  refine ⟨g,fun k hk i => (hprior k hk i).trans (Real.exp_le_exp.mpr ?_)⟩
  linarith only [hy]


end Gauge
end Critical.Shield.Method.Vary
