import Critical.JointOffLater
import Critical.JointOffRaw
import PaperAlignment.ShapeMasksStatistics

noncomputable section
namespace Critical.Shield.Alarm.OffBall
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method
open scoped ENNReal FixedMass Topology InnerProductSpace
local instance instDriftExteriorLocal : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
theorem vary_shifted_cheap (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (χ : ℕ → UnitTorusMollifier) {H a S : ℝ} (hH : 0 ≤ H) (hS : 0 ≤ S)
    (ha : Real.sqrt (2*H*S) < a) {i : ℕ → Cutoff}
    (hl : Tendsto (fun n => (i n).length) atTop atTop)
    (z : ℕ → UnitTorus) (f : ℕ → C(UnitTorus,ℝ))
    (hf : ∀ b : ℝ, S < b → ∀ᶠ n in atTop, (i n).strength^2 * energy (f n) ≤ b) :
    Cheap (supply P) (fun n => (i n).length) H
      (fun n => {ω | a < |shifted W (χ n) (i n) (z n) (f n) ω|}) := by
  let X n := shifted W (χ n) (i n) (z n) (f n)
  have hm (θ η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop,
      mgf (X n) (supply P) (θ*(i n).length) ≤ Real.exp ((θ^2*S/2+η)*(i n).length) := by
    have hq : 0 < θ^2+1 := by positivity
    filter_upwards [hf (S+η/(θ^2+1)) (lt_add_of_pos_right _ (by positivity))] with n hn
    obtain ⟨hi,hg⟩ := shifted_bound W (χ n) (i n) (z n) (f n) θ
    refine (Real.log_le_iff_le_exp (mgf_pos hi)).mp
      ((div_le_iff₀ (i n).length_pos).mp (hg.trans ?_))
    rw [mul_assoc]
    have hm := (le_div_iff₀ hq).mp (show (i n).strength^2 * energy (f n) - S ≤ η/(θ^2+1) by
      linarith only [hn])
    by_cases h : (i n).strength^2 * energy (f n) ≤ S
    · nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg θ),hη]
    nlinarith only [hm,h,hη]
  obtain ⟨b,hb,ht⟩ := eventually_twoSided_exponent_gt_cost (fun _ => supply P)
    (fun n => (i n).length) hl X hH hS ha (fun n θ => (shifted_bound W (χ n) _ _ _ θ).1) hm
  refine ⟨b,hb,?_⟩
  filter_upwards [ht] with n hn
  have hsub : {ω | a < |X n ω|} ⊆ {ω | a ≤ |X n ω|} := fun ω h => (show a < |X n ω| from h).le
  refine (measureReal_mono (μ := supply P) hsub).trans ?_
  simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hn

theorem vary_raw_exterior (hH : 0 ≤ H) (hl : Tendsto (length v) atTop atTop)
    (a : Reference v) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hk : Tendsto κ atTop (𝓝 0)) (hs : ∀ n, Shrink W (χ n) (v n) (A n) (κ n))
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

theorem segment_ready (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (L B : ℝ) {α : ℝ} (hα : 0 < α) (hmove : MovingProbes m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℝ in atTop, ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Icc (0:ℝ) 1), ∀ p : Course (Space Ω) m, p.Origin W (segment φ ψ tₛ htₛ) L B →
      n = p.i.length → ∀ {u : ℝ} (hu : 0 < u), u ∈ Icc (α/2) (2*α) → Ready W (segment φ ψ tₛ htₛ) m p hu C := by
  obtain ⟨A,S,hA,hS,h⟩ := kernel_estimates (half_pos hα) (2*α)
    (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  let C := max (S+2+m.separation (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) L B) (A*2^4*(2*(2*S+3))^4 + 1)
  have hc : 1 ≤ C := le_trans (le_add_of_nonneg_left (by positivity)) (le_max_right _ _)
  have hC := zero_le_one.trans hc
  refine ⟨C,hC,?_⟩
  filter_upwards [h,coarse_scales q.setup hα,eventually_ge_atTop (1:ℝ)] with n h hn' hn₀
  rintro tₛ htₛ _ ⟨N,i,c,x,G,hG,hn,r,fit,start,hp,hm,_,rfl⟩ he u hu hu'
  subst n
  intro j hj w hw hw₁ hw₂ b U V
  change j < r.k at hj
  change r.t j ≤ w^2 at hw₁
  change w^2 ≤ r.t (j+1) at hw₂
  have hw₃ : w ≤ Real.exp (-(β/2*i.length)) := by
    refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    rw [sq (Real.exp _),← Real.exp_add]
    exact (hw₂.trans (r.last _ hj)).trans
      (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_left start.high q.setup.beta.le]))
  obtain ⟨hw₄,hπ,hα',hpot⟩ := hn' hw hw₃
  obtain ⟨hw₅,hpot'⟩ := fine_scales start.hl start.hb start.low start.high start.bottom hpot hw
    ((r.first _ hj.le).trans hw₁)
  let d := matrixKinetic G hG
  let a := matrixHeat G hG
  obtain ⟨p,hp',hsize,hcost⟩ := snapshots i m r B c hn j hG fit start.good hp
    (base_clipped i B c d j start.hl start.hb hm) hj hw hw₁ hw₂
  have hs : ∀ t, Travels (p t).U w := by
    intro t y R f hf
    rw [hp' t]
    exact propagate i m r B c d a hn j hw.le hj (Real.sqrt_le_iff.mpr ⟨hw.le,hw₁⟩) t hf
  have hm' : ∀ f, Measurable (fun t => (p t).effective f) :=
    snapshot_measurable (m.startAt i r B c d a hn j j) p (m.base_ref i r B c d a hn j j) hp'
  have hlow : α/2*w^2 ≤ u*w^2 := mul_le_mul_of_nonneg_right hu'.1 (sq_nonneg _)
  have hhigh : u*w^2 ≤ 2*α*w^2 := mul_le_mul_of_nonneg_right hu'.2 (sq_nonneg _)
  have hsmall : 2*(u*w^2) ≤ 1 := by linarith only [hhigh,hα']
  have hn₁ : 1 ≤ (⌊i.length⌋₊:ℝ) := by
    have hp' : (0:ℕ) < ⌊i.length⌋₊ := by exact_mod_cast hn
    exact_mod_cast (show (1:ℕ) ≤ ⌊i.length⌋₊ from hp')
  have hn₂ := Nat.floor_le i.length_pos.le
  let F := footprint m r ⌊i.length⌋₊ S w j
  have hcell := h hw hw₅ hw₄ hπ (mul_pos hu (sq_pos_of_pos hw)) hlow hhigh hsmall
    hG p hcost hs (fun t => (hsize t).trans hpot') hm' F (by
      intro z t t' htt y hy f hf
      rw [hp' t,hp' t']
      exact agreement i m r B c d a hn j hn₁ j
        (fun l z' hz => htt l z' (within_footprint hn₁ hj hw hy hz)) f hf)
  have hmatch (z : Space Ω) : V z = (p (m.data W (segment φ ψ tₛ htₛ) i r j z)).effective :=
    snapshot_match i m r B c hn j W (segment φ ψ tₛ htₛ) p hp' z (b z)
  have hreach : F + w + m.padding (segment φ ψ tₛ htₛ) i r j ≤ C*i.length*w :=
    reach_bound start.hl start.hb hn₁ hn₂ hj hw hw₁ (le_max_left _ _)
  have hf : 0 ≤ F := by
    have := m.cellRadius_pos r hn j
    have := i.length_pos
    unfold F footprint
    positivity
  have hD : 0 ≤ m.padding (segment φ ψ tₛ htₛ) i r j :=
    (mul_nonneg i.positive.le (segment φ ψ tₛ htₛ).radius_nonneg).trans (le_max_left _ _)
  have he : F ≤ C*i.length*w := by linarith only [hreach,hD,hw]
  refine ⟨⟨fun u => (p u).effective,hm',hmatch,?_,by
    change m.padding (segment φ ψ tₛ htₛ) i r j ≤ C*i.length*w
    linarith only [hf,hreach,hw],hcell.small,?_⟩⟩
  · intro z t f
    refine Medium.shift (p := p t) (q := p (move z t)) (transport_matrix hG z) ?_ f
    intro g
    rw [hp',hp']
    exact (hmove.replay r a hn j i B c d z t (transport_matrix hG z) j).1 g
  · intro z y t t' htt
    exact hcell.interior z t t' (fun l a ha => htt l a (Metric.closedBall_subset_closedBall he ha))
      z (Metric.mem_closedBall_self (by positivity)) y

theorem vary_screened {b : ℕ → Visit (law P : Measure (Space Ω)) scope} {step : ∀ n, (b n).Retained}
    (d : Signs b M step) (hχ : OnSegment χ φ ψ) (hr : ∀ n, (b n).p.Origin W (χ n) L B)
    (hp : MovingProbes m) (hl : Tendsto (length b) atTop atTop)
    (hm : Tendsto (margin b) atTop (𝓝 M)) (hM : 0 < M) (hc₀ : MassData step)
    {Θ : ℕ → Test} {D A : ℝ} (hψ : Controlled Θ (fun n => (b n).radius) D A) :
    Nonempty (Screened (fun _ => supply P) (signal d Θ) (length b) (variance M) D) := by
  obtain ⟨α,hα,hα'⟩ := d.limit
  have he : ∀ᶠ n in atTop, d.α n ∈ Set.Icc (α/2) (2*α) :=
    hα'.eventually (Icc_mem_nhds (by linarith) (by linarith))
  obtain ⟨C,hC,h⟩ := segment_patches W φ ψ m L B hα
  let ht n := mul_pos (d.pos n) (b n).positive
  have hd : DiagonalTail (α/2) (2*α) := diagonal_tail (half_pos hα) (2*α)
  obtain ⟨H,hH,hD⟩ := Visit.Retained.vary_uniform step hχ hr hp hl d.pos hα hα' hd
  have hU (n : ℕ) := (hr n).bounded _ ((step n).prior.trans (b n).inside.le)
  have hc : ∀ᶠ n in atTop, (b n).p.Covered P (d.pos n) C := by
    filter_upwards [hl.eventually h,he] with n hn hen
    obtain ⟨t,ht,he⟩ := hχ n
    have hr' := hr n
    rw [he] at hr'
    suffices ∀ p : Course (Space Ω) m,
        p.Origin W (TwoLoop.Return.FinitePart.segment φ ψ t ht) L B → length b n = p.i.length →
        p.Covered P (d.pos n) C from this _ hr' rfl
    rintro p ⟨N,i,c,x,G,hG,hs,r,fit,start,hd,hm,_,rfl⟩ hi
    exact hn ht (x := x) hG hs r fit start hd hm hi (d.pos n) hen
  have hz : ∀ᵐ z ∂(law P : Measure (Space Ω)), True := .of_forall fun _ => trivial
  obtain ⟨z,_⟩ := hz.exists
  have ha := Visit.Retained.vary_mass step hr hl hm hM hc₀
  let U (n : ℕ) := q.setup.potential/micro L B (b n).p.i
  have hpos (n : ℕ) : 0 ≤ U n := (norm_nonneg _).trans (hU n z)
  have hu : ∀ n, ∃ E : ℝ, ∀ z, ‖(step n).effective z‖ ≤ E :=
    fun n => ⟨_,fun w => (step n).effective_norm (hpos n) w (hU n w)⟩
  have hper := Visit.period hl (fun n => (hr n).high)
  let a : WideData (supply P) (fun n => (step n).effective)
      (length b) Θ (variance M) D :=
    ⟨fun n => d.α n*(b n).cut,ht,fun n => Classical.choice
      ((step n).physical_kernel (hr n) hp (ht n)),fun n => (b n).radius,
      fun n => (b n).radius_pos,A,H,⟨hψ.positive,hH⟩,ha,hψ.mass,hψ.osc,hD⟩
  let w : WideTiles a :=
    ⟨φ,C,A,⟨hC,hψ.positive⟩,(hper.eventually_ge_atTop (1:ℝ)).mono fun n hn =>
      (one_le_div (b n).radius_pos).mp hn,hψ.bound,hψ.point,
      hc.mono fun n hn => (step n).patches hn (Θ n)⟩
  exact w.screened hl hu

theorem vary_later_exterior {step : ∀ n, (v n).Retained} (d : Signs v M step) (hχ : OnSegment χ φ ψ) (hr : ∀ n, (v n).p.Origin W (χ n) L B)
    (hp : MovingProbes m) (hl : Tendsto (length v) atTop atTop)
    (hm : Tendsto (margin v) atTop (𝓝 M)) (hM : 0 < M) (hc₀ : MassData step)
    (hH : 0 ≤ H) (hk : Tendsto κ atTop (𝓝 0)) (hs : ∀ n, Shrink W (χ n) (v n) (A n) (κ n)) :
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
  choose l hlj y R hR hspace hlocal using fun n => hs n
  have hκ (n) : 0 < κ n := ((hs n).independent 0).choose_spec.1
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
  have hξ := H.proxied hi ((hlj n).trans (v n).inside) hu (hR n)
    ((hspace n).trans (hrel n).2.2) (hrel n).2.1 (hlocal n) (z n) (ψ n) he'
  have heq : H.price (ψ n) (z n) = fun ω => d.siteX n ω j :=
    H.exact_pair _ _ _
  rw [heq,← mul_assoc] at hξ
  exact hξ

end Critical.Shield.Alarm.OffBall
end
