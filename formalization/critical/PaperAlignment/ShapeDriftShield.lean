import Critical.AnnulusBallTimed
import PaperAlignment.ShapeDriftForbid

noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped ENNReal FixedMass Topology InnerProductSpace
local instance instDriftScreenLocal : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000
set_option synthInstance.maxHeartbeats 114000

variable {β L B H M J : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier} {χ : ℕ → UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {A : ℕ → Set (Space Ω)} {κ : ℕ → ℝ}

open Method.PointCut.Look (OnSegment)
open TwoLoop.Return.FinitePart (segment)
variable {γ : ℕ → ℝ} {E : ℕ → Set (Space Ω)}

open Set
set_option maxRecDepth 2200
theorem vary_shield_deep (hχ : OnSegment χ φ ψ) (ho : ∀ n, (v n).p.Origin W (χ n) L B)
    (hk : Tendsto κ atTop (𝓝 0)) (h : ∀ n, Shielded W (χ n) (v n) (A n) (κ n)) :
    Tendsto (fun n => (v n).j) atTop atTop := by
  apply tendsto_atTop.mpr
  intro K
  let G := Real.sqrt ((1+q.setup.g)^(K+1))
  have hg : 0 < G := Real.sqrt_pos.mpr (pow_pos (add_pos zero_lt_one q.setup.ratio) _)
  filter_upwards [hk.eventually (gt_mem_nhds (div_pos (mollifier_positive φ) hg))]
    with n hn
  by_contra! hK
  let i := (v n).p.i
  have hm : micro L B i ≤ i.ε^2 := by
    have hu := Nat.lt_floor_add_one i.length
    have hl := (ho n).start.hl
    have hb := (ho n).start.hb
    have he : Real.exp (-2*i.length) = i.ε^2 := by
      rw [neg_mul,Real.exp_neg,← Seed.inv_sq,one_div,inv_inv]
    unfold micro
    exact (div_le_self (Real.exp_pos _).le (by linarith)).trans
      ((Real.exp_le_exp.mpr (by linarith)).trans_eq he)
  have ht := (Direct.few_steps (ho n) hK.le).trans (mul_le_mul_of_nonneg_left hm
    (pow_nonneg (add_pos zero_lt_one q.setup.ratio).le _))
  have hr : (v n).radius ≤ G*i.ε := by
    unfold G
    rw [← Real.sqrt_sq i.positive.le,← Real.sqrt_mul (pow_nonneg
      (add_pos zero_lt_one q.setup.ratio).le _)]
    exact Real.sqrt_le_sqrt ht
  obtain ⟨_,_,he,_⟩ := h n
  have hd : i.ε*(χ n).radius ≤ κ n*(v n).radius :=
    (le_max_left _ _).trans he
  have hd : i.ε*φ.radius ≤ κ n*(v n).radius := by
    obtain ⟨t,ht,heq⟩ := hχ n
    rw [heq] at hd
    exact (mul_le_mul_of_nonneg_left (le_max_left φ.radius ψ.radius) i.positive.le).trans hd
  have hp := mul_pos i.positive (mollifier_positive φ)
  have hh : 0 < κ n := pos_of_mul_pos_left (hp.trans_le hd) (v n).radius_pos.le
  exact not_lt_of_ge (hd.trans (mul_le_mul_of_nonneg_left hr hh.le))
    (by rw [← mul_assoc,mul_comm (i.ε)]; exact
      mul_lt_mul_of_pos_right ((lt_div_iff₀ hg).mp hn) i.positive)

theorem vary_shield_raw_exterior (hH : 0 ≤ H) (hl : Tendsto (length v) atTop atTop)
    (a : Reference v) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hk : Tendsto κ atTop (𝓝 0)) (hs : ∀ n, Shielded W (χ n) (v n) (A n) (κ n))
    (f g : ℕ → Endpoint) :
    Exterior (supply P) (length v) H A (fun n => siteRaw W (χ n) v f g n) := by
  let z (n : ℕ) := -(v n).site.z
  let r (n : ℕ) := (v n).radius
  let i (n : ℕ) := (v n).p.i
  have hstr : ∀ᶠ n in atTop, (i n).strength^2 ≤ (2*Real.pi)^2 := by
    have hc : Tendsto (fun n => coefficient (a.G n)) atTop (𝓝 (2*Real.pi^2)) := by
      have hu : Continuous (fun g : KineticMatrix => Real.sqrt g.det) :=
        Real.continuous_sqrt.comp (continuous_id.matrix_det)
      simpa only [coefficient,Matrix.det_one,Real.sqrt_one,Function.comp_def,mul_one] using
        (((hu.tendsto _).comp a.near).const_mul (2*Real.pi^2))
    filter_upwards [hc.eventually (gt_mem_nhds (by nlinarith only [Real.two_le_pi] :
      2*Real.pi^2 < 3*Real.pi^2))] with n hn
    exact pow_le_pow_left₀ (i n).coupling_pos.le
      (Visit.Retained.strength_bound (hr n) (le_of_lt hn) (a.clock n)) _
  have hp := Visit.period hl (fun n => (hr n).start.high)
  choose y hy hi using fun n => (hs n).independent (z n)
  intro j ε hε
  obtain ⟨M,C,hC,hf⟩ := single (fun n => (v n).radius_pos) hp f g j
  let F n := Endpoint.diagonal f g (fun n => (v n).radius_pos) n j
  let G n := cutoff (κ n*r n) (y n) * F n
  let Y n := shifted W (χ n) (i n) (z n) (G n)
  have he (n ω) : siteRaw W (χ n) v f g n ω j - Y n ω =
      shifted W (χ n) (i n) (z n) (F n-G n) ω := by

    exact (shifted_sub W (χ n) (i n) (z n) (F n) (G n) ω).symm
  refine ⟨Y,?_,?_,.of_forall fun n => hi n _ _⟩
  · have hh : Tendsto (fun n => (2*Real.pi)^2 * ((8*κ n)^4*M^2)) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_pow (by decide : 4 ≠ 0),zero_mul] using
        ((((hk.const_mul 8).pow 4).mul_const (M^2)).const_mul ((2*Real.pi)^2))
    have ht : Cheap (supply P) (length v) H
        (fun n => {ω | ε < |shifted W (χ n) (i n) (z n) (F n-G n) ω|}) := by
      refine vary_shifted_cheap W χ hH le_rfl (by simpa using hε) (i := i) hl z _ ?_
      intro b hb
      filter_upwards [hh.eventually (gt_mem_nhds hb),hstr,hf] with n hn hn' hd
      exact (mul_le_mul hn' (discarded (hy n) (v n).radius_pos (y n) (F n) hd.1)
        (sq_nonneg _) (sq_nonneg _)).trans hn.le
    simpa only [← he] using ht
  · refine vary_shifted_cheap W χ le_rfl (show 0 ≤ (2*Real.pi)^2*C by positivity)
      (by simpa using hε) (i := i) hl z G ?_
    intro b hb
    filter_upwards [hstr,hf] with n hn hd
    exact (mul_le_mul hn ((reduced _ _ (F n)).trans hd.2)
      (sq_nonneg _) (sq_nonneg _)).trans hb.le

theorem vary_shield_later_exterior {step : ∀ n, (v n).Retained} (d : Signs v M step) (hχ : OnSegment χ φ ψ) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hp : MovingProbes m) (hl : Tendsto (length v) atTop atTop)
    (hm : Tendsto (margin v) atTop (𝓝 M)) (hM : 0 < M) (hc₀ : MassData step)
    (hH : 0 ≤ H) (hk : Tendsto κ atTop (𝓝 0)) (hs : ∀ n, Shielded W (χ n) (v n) (A n) (κ n)) :
    Exterior (supply P) (length v) H A d.siteX := by
  obtain ⟨α,hα,hα'⟩ := d.limit
  have he : ∀ᶠ n in atTop, d.α n ∈ Set.Icc (α/2) (2*α) :=
    hα'.eventually (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨C,hC,h⟩ := segment_ready W φ ψ m L B hα hp
  have hd : ∀ᶠ n in atTop, Ready W (χ n) m (v n).p (d.pos n) C := by
    filter_upwards [hl.eventually h,he] with n hn hen
    obtain ⟨t,ht,heq⟩ := hχ n
    have hr' := hr n
    rw [heq] at hr' ⊢
    exact hn ht _ hr' rfl (d.pos n) hen
  let r (n : ℕ) := (v n).radius
  let a (n : ℕ) := relative C (κ n) (length v n)
  let z (n : ℕ) := (v n).site.z
  choose y hK h₀' hlocal using fun n => hs n
  have hκ (n) : 0 < κ n := hK n
  have hrel (n) := relative_size hC (hκ n) (v n).p.i.length_pos (v n).radius_pos
  have hpos (n) : 0 < a n := (hrel n).1
  have ha : Tendsto (fun n => 2*a n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (relative_top C hl hk).const_mul 2
  have hper := Visit.period hl (fun n => (hr n).high)
  have ht := fun n => (v n).radius_pos
  have hvar : 0 ≤ variance M := by unfold variance; positivity
  intro j ε hε
  obtain ⟨A₀,hctrl⟩ := control ht hper d.f d.g j
  let ψ := windows ht d.f d.g j
  let g (n : ℕ) := removed ((2*a n)*r n) (y n-z n) (ψ n)
  have hg := hctrl.removed ht (fun n => mul_pos (by norm_num : (0:ℝ) < 2) (hpos n)) ha
    (fun n => y n-z n)
  obtain ⟨h₀⟩ := vary_screened d hχ hr hp hl hm hM hc₀ hctrl
  obtain ⟨h₁⟩ := vary_screened d hχ hr hp hl hm hM hc₀ hg
  have heps : 0 < ε/4 := by positivity
  have hf₀ := cost hl hvar (sq_nonneg _) le_rfl (ε := ε/4) (by simpa using heps) h₀
  have hf₁ := cost hl hvar le_rfl hH (ε := ε/4) (by simpa using heps) h₁
  refine transfer (F := signal d ψ) (G := signal d g) hl hH hε hf₀ hf₁ ?_
  filter_upwards [hd,hctrl.bound,fees hl A₀ hε] with n hn hb he
  let w := mesh (length v n) (r n)
  have hw : 0 < w :=
    mul_pos (Real.rpow_pos_of_pos (v n).p.i.length_pos _) (v n).radius_pos
  have hu := mul_pos (hpos n) (v n).radius_pos
  have hi := (step n).prior.trans_lt (v n).inside
  have he' : ‖ψ n‖*fee (length v n) (r n) ≤ ε/4 :=
    (mul_le_mul_of_nonneg_right hb (show 0 ≤ fee (length v n) (r n) from
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (v n).p.i.length_pos.le _))).trans
      (he (v n).radius_pos)
  let H : Replay W (χ n) m (v n).p (step n).k (mul_pos (d.pos n) (v n).positive)
      (step n).effective (C*length v n*w) (fee (length v n) (r n)) :=
    Classical.choice (hn _ hi hw (step n).start (step n).next.le (step n).stage)
  have hξ := H.free_proxy hu (hrel n).2.1
    (hlocal n _ (step n).prior _ ((hrel n).2.2.trans (half_le_self hu.le)))
    (z n) (ψ n) he'
  have heq : H.price (ψ n) (z n) = fun ω => d.siteX n ω j :=
    H.exact_pair _ _ _
  rw [heq,← mul_assoc] at hξ
  exact hξ

theorem vary_shield_raw_settled (hH : 0 ≤ H) (hl : Tendsto (length v) atTop atTop)
    (a : Reference v) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hk : Tendsto κ atTop (𝓝 0)) (hs : ∀ n, Shielded W (χ n) (v n) (A n) (κ n))
    (s : Alarm.Schedule v)
    (hd : Changes v (ticket H) s.a s.pos (fun n => siteRaw W (χ n) v s.left s.right n))
    (hm : Marks v (ticket H) J) : VarySettled hr A H J := by
  obtain ⟨b,hb⟩ := s.vary_purchased hr hl a.matrices hd hm
  exact ⟨s.target,_,b,vary_shield_raw_exterior hH hl a hr hk hs s.left s.right,hb⟩

theorem vary_shield_later_settled (hχ : OnSegment χ φ ψ) (hH : 0 ≤ H) (hl : Tendsto (length v) atTop atTop)
    (a : Reference v) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hk : Tendsto κ atTop (𝓝 0)) (hs : ∀ n, Shielded W (χ n) (v n) (A n) (κ n))
    (hmv : MovingProbes m) (hlm : Tendsto (margin v) atTop (𝓝 M)) (hp : 0 < M)
    (step : ∀ n, (v n).Retained) (ha : VaryAnchors W χ L B step)
    (s : Alarm.Schedule v)
    (hd : Changes v (ticket H) s.a s.pos (s.cutReading step))
    (hm : Marks v (ticket H) J) : VarySettled hr A H J := by
  obtain ⟨b,hb⟩ := s.vary_purchased hr hl a.matrices hd hm
  have hc : MassData step := ha.mass hχ hr hl a.near (by intro n; rw [a.symbol]; rfl) a.clock
  let e := s.signs step (Faults.empty v M)
  exact ⟨s.target,_,b,vary_shield_later_exterior e hχ hr hmv hl hlm hp hc hH hk hs,hb⟩

theorem VarySettled.shield_impossible (hχ : OnSegment χ φ ψ) {hr : ∀ n, (v n).p.Origin W (χ n) L B} (d : VarySettled hr A H J)
    (hl : Tendsto (length v) atTop atTop) (hk : Tendsto κ atTop (𝓝 0))
    (ht : ∀ n, ShieldTrial W (χ n) (v n) (A n) (κ n) (κ n) H)
    (a : Reference v) (hH : 0 ≤ H) (hc : SegmentClipping W φ ψ H B) (u : Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H)
    (hj : 1 ≤ J) (hJ : 8*(10*q.setup.δ)*J < 1/100) : False := by
  obtain ⟨_,_,b,hx,he⟩ := d
  have hu : Occupied (supply P) (length v) κ H A (fun n => (v n).site.relaxed) :=
    ⟨hl,hk,fun n => (ht n).2.2.1,fun n => (ht n).2.2.2⟩
  exact hu.vary_masked_impossible hχ (fun _ => Set.Subset.rfl) hH a hr (fun n => (ht n).1)
    hc u hx (cheap_ticket b) he hT hh hj hJ

end Critical.Shield.Alarm.OffBall
end
