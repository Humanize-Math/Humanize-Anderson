import PaperAlignment.ShapeMasksCells
import PaperAlignment.ShapeAlarmTape

/-! Simultaneous test bounds along the marked path. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxWindowPriceN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ χ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}

variable {A b H c γ D z₁ a S T : ℝ}

theorem segment_mixed_test (hl : 0 ≤ L) (hb : 0 < B) (hγ : 0 < γ) (hd : 0 ≤ D)
    (hH : 0 ≤ H) (hc : 0 < c) (hz₁ : 0 < z₁) (ha : 0 < a) (hA : 1 ≤ A)
    (hs : 0 ≤ S) (htest : 0 ≤ T) :
    ∃ C K : ℝ, 1 ≤ C ∧ 0 ≤ K ∧
    ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {p : Course (Space Ω) m}, p.Origin W (segment φ χ tₛ htₛ) L B →
    ∀ {j}, j < p.r.k → 1 ≤ p.i.length →
    ∀ {w R : ℝ}, 0 < w → w ≤ 1 → w ≤ R → p.r.t j ≤ w^2 →
    ∀ {t : ℝ} (ht : 0 < t) (V : Space Ω → UnitTorusOperator) (G : Space Ω → Test),
    HasTape W (segment φ χ tₛ htₛ) m p j w H c (raw ht ∘ V) → HasTape W (segment φ χ tₛ htₛ) m p j w H c G →
    (∀ f, Measurable (fun z => V z f)) → (∀ z f g, ⟪V z f,g⟫_ℂ = ⟪f,V z g⟫_ℂ) →
    ∀ {z₀ : ℝ}, 0 ≤ z₀ → z₀ ≤ z₁ → z₀ ≤ S*Increment.small p.i.length 8 →
    RoughWindow (supply P) V ht w p.i.length z₀ z₁ a A →
    ∀ {M : Test}, Link M w D γ → ∀ ψ : Test,
      (∀ u v, ‖ψ (u,v)‖ ≤ (T/R^2)*coarsePolynomialWeight R u) →
      let X := fun z => (w/R)^2*observed (supply P) id
        (fun z => mixedSlot M (raw ht (V z)) (G z)) ψ z
      Nonempty (Increment.Marked (supply P) X p.i.length (w/R) C 8) ∧ ∀ z, |X z| ≤ K := by
  obtain ⟨H',c',hH',hc',hlocal⟩ := local_mixed hγ hc hd hH
  obtain ⟨E,hE,hmom⟩ := cross_moments hγ hc hd hH hz₁ ha hA hs
  obtain ⟨C,hC,hcost⟩ := Mark.segment_colored W φ χ m hl hb hc' hH' htest hE
  obtain ⟨K,hK,hseen⟩ := seen (μ := supply P) hc'
  refine ⟨C,2*K*T*H',hC,by positivity,?_⟩
  intro tₛ htₛ p ho j hj hn w R hw hu hr ht' t ht V G hf hg hmeas hsym z₀ hz hzz hprice htail M hM ψ hψ X
  obtain ⟨F,hF,hFl,he⟩ := hf
  obtain ⟨G',hG,hGl,rfl⟩ := hg
  let Y := m.data W (segment φ χ tₛ htₛ) p.i p.r j
  let U := fun u => mixedSlot M (F u) (G' u)
  have he' (z) : F (Y z) = raw ht (V z) := (congrFun he z).symm
  have hm : Measurable (joint U) := cross_measurable hF hG M
  have hU : Source.Local U w H' c' := hlocal hw hM hFl hGl
  have hp : Moments (supply P) Y U w p.i.length E (1/Real.sqrt p.i.length) :=
    hmom ht hw hn hz hzz hmeas hsym htail (m.data_measurable W (segment φ χ tₛ htₛ) p.i p.r j) hF hG he'
      hFl.edges hGl.edges hprice hM
  have heX : X = fun z => (w/R)^2*observed (supply P) Y U ψ z := by
    unfold X
    simp_rw [← he']
    rfl
  rw [heX]
  refine ⟨?_,hseen hw (hw.trans_le hr) htest hH' ψ hψ hU Y⟩
  obtain ⟨N,i,c,ξ,G,hG,hn',u,_,_,_,_,_,rfl⟩ := ho
  exact hcost htₛ i u hj hn hw hu hr ht' (ordinary hn _) _ hm hU hp ψ hψ

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxPointsN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ χ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}

variable {a z₁ f T : ℝ}


section
variable {m}

private theorem grow {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {φ : UnitTorusMollifier} {p : Course (Space Ω) m}
    {w H A c b : ℝ} {j : ℕ} {U : Space Ω → Test}
    (h : HasTape W φ m p j w H c U) (hw : 0 < w) (hh : 0 ≤ H) (ha : H ≤ A) (hb : b ≤ c) :
    HasTape W φ m p j w A b U := by
  obtain ⟨K,hK,hl,rfl⟩ := h
  exact ⟨K,hK,loose (hl.slower hw hh hb) ha,rfl⟩

private theorem price_window {n : ℝ} (hf : 0 < f) (hn : 1 ≤ n) :
    roughThreshold f n 4 ≤ f*Increment.small n 8 := by
  rw [roughThreshold,show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg (zero_le_one.trans hn),
    ← Real.sqrt_eq_rpow,Increment.small,one_div,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (le_add_of_nonneg_right (Real.log_nonneg hn)) (by decide)) (by positivity)
end


theorem segment_points (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < a) (hf : 0 < f) (htest : 0 ≤ T) :
    ∃ K C D N₀ : ℝ, 0 < K ∧ 1 ≤ C ∧ 0 ≤ D ∧ ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ χ tₛ htₛ) L B → N₀ ≤ v.p.i.length →
      ∀ (r : Scan.Track v) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
        SmallPoints (supply P) (r.field j x) (Force.eighth x) (Real.exp x)
          v.p.i.length (roughThreshold f v.p.i.length 4) z₁ K a →
      ∀ {R : ℝ}, Real.exp x ≤ R → ∀ ψ : Test,
        (∀ u v, ‖ψ (u,v)‖ ≤ (T/R^2)*coarsePolynomialWeight R u) →
        Nonempty (Increment.Marked (supply P) (slope r j x R ψ) v.p.i.length (Real.exp x/R) C 8) ∧
        ∀ z, |slope r j x R ψ z| ≤ D := by
  obtain ⟨K,M,hK,hg⟩ := Scan.segment_point_window (L := L) (B := B) W φ χ m hf ha
  have he : (0:ℝ) < 1/8 := by norm_num
  obtain ⟨H₁,c₁,N₁,hH₁,hc₁,hw₁⟩ := Scan.segment_tape_sources (L := L) (B := B) W φ χ m h he (1/8)
  obtain ⟨H₂,c₂,N₂,hH₂,hc₂,hw₂⟩ := Mark.segment_tape_sources (L := L) (B := B) W φ χ m h he (1/8)
  obtain ⟨D₀,γ,hd,hγ,hM⟩ := Gaussian.link_bound
  obtain ⟨C,D,hC,hD,hc⟩ := segment_mixed_test W φ χ m hl hb hγ hd (add_nonneg hH₁ hH₂)
    (lt_min hc₁ hc₂) hz₁ (half_pos ha) le_rfl hf.le htest
  obtain ⟨N₃,hfit⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  obtain ⟨N₄,hd₄⟩ := eventually_atTop.1
    ((tendsto_roughThreshold_atTop_zero f 4).eventually (gt_mem_nhds hz₁))
  refine ⟨K,C,D,max (max N₁ N₂) (max (max M N₄) (max (2*N₃) 1)),hK,hC,hD,?_⟩
  intro tₛ htₛ s v ho hlen r j hj x hx hp R hR ψ hψ
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp (le_of_max_le_left hlen)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (le_of_max_le_right hlen)
  obtain ⟨hm,hn₄⟩ := max_le_iff.mp h₁
  obtain ⟨hn₃,hi⟩ := max_le_iff.mp h₂
  have hn : N₃ ≤ v.p.N := by linarith only [hn₃,ho.high]
  have hw := (r.interval hx).2
  have hj' := (hj.trans r.prior).trans_lt v.inside
  have hw' : Real.exp x ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow]; exact hw.trans (v.p.r.unit _ hj')) zero_le_one
  have hπ := (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hw)
    (by positivity : 0 ≤ 2*Real.pi)).trans ((hfit v.p.N hn v.p.i ho.start.low).patch v.p.r _ hj')
  have ht : 4*(radiusTime x/8) ≤ 1 := by
    unfold radiusTime
    linarith only [pow_le_one₀ (Real.exp_pos x).le hw' (n := 2)]
  have he₀ : 1/8*(Real.exp x)^2 = radiusTime x/8 := by unfold radiusTime; ring
  obtain ⟨G,hG,_,hs⟩ := ho.reference j
  have hlink : Link (Gaussian.link v.p.a x) (Real.exp x) D₀ γ := by rw [hs]; exact hM hG x hw' hπ
  have h₃ := hw₁ htₛ ho hn₁ r j hj x hx (Force.eighth x) he₀.le he₀.ge ht
  have h₄ := hw₂ htₛ ho hn₂ r j hj x hx (Force.eighth x) he₀.le he₀.ge ht
  unfold slope
  simp_rw [velocity_sample r ho hj hx]
  exact hc htₛ ho hj' hi (Real.exp_pos x) hw' hR (r.interval hx).1 (Force.eighth x) _ _
    (grow h₃ (Real.exp_pos _) hH₁ (le_add_of_nonneg_right hH₂) (min_le_left _ _))
    (grow h₄ (Real.exp_pos _) hH₂ (le_add_of_nonneg_left hH₁) (min_le_right _ _))
    (r.measurable_field ho.regular hj hx) (r.field_symm ho hj hx)
    (threshold hf hi).le (hd₄ _ hn₄).le (price_window hf hi)
    (hg htₛ ho hm r j hj x hx hu hp) hlink ψ hψ

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxPricesN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}

variable (r : Scan.Track v) {R T H J C f z₁ c K : ℝ} (d : Scan.Probe R T)


theorem segment_prices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ χ : UnitTorusMollifier) (m : Method q.setup)
    (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1)
    (ha : 0 < c) (hf : 0 < f) (htest : 0 ≤ T) (hH : 1 ≤ H) (hj : 0 < J) :
    ∃ K C N₀ : ℝ, 0 < K ∧ 0 < C ∧ ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ χ tₛ htₛ) L B → N₀ ≤ v.p.i.length →
      ∀ (r : Scan.Track v) {R : ℝ} (d : Scan.Probe R T), Prices r d H C J f z₁ c K := by
  obtain ⟨K,U,D,N₁,hK,hU,hD,h₁⟩ := Mark.segment_points W φ χ m h hl hb hz₁ hu ha hf htest
  obtain ⟨V,N₂,hV,h₂⟩ := Mark.segment_jumps W φ χ m h hl hb htest
  let A := U+V+D+2*H
  have hh : 0 < H := zero_lt_one.trans_le hH
  have hu' : 0 < U := zero_lt_one.trans_le hU
  have hv : 0 < V := zero_lt_one.trans_le hV
  have hA : 0 < A := by unfold A; positivity
  have hh' : H ≤ A/2 := by unfold A; linarith
  obtain ⟨N₄,h₄⟩ := eventually_atTop.1 ((arc_charge (μ := supply P) hA hj.le).and
    ((Mark.charge (μ := supply P) hA hj).and (eventually_ge_atTop (1:ℝ))))
  let C := max (arcFactor A J) (Increment.marked A J)
  refine ⟨K,C,max (max N₁ N₂) N₄,hK,
    lt_of_lt_of_le (arcFactor_pos hA hj.le) (le_max_left _ _),?_⟩
  intro tₛ htₛ s v ho hlen r R d
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp (le_of_max_le_left hlen)
  have hn₄ := le_of_max_le_right hlen
  obtain ⟨harc,hjump,hL⟩ := h₄ _ hn₄
  have hlog := Real.log_nonneg hL
  constructor
  · intro j hj a b hab hl' hd hR hstop hlog' hsmall
    have hr := lt_of_lt_of_le (Real.exp_pos b) hR
    have hq : 0 < Real.exp b/R := by positivity
    obtain ⟨⟨u⟩,⟨w⟩,hderiv⟩ := path_moments r d ho hj hab
    refine (measureReal_mono ?_).trans (harc hl' hd hr
      (hlog'.trans (mul_le_mul_of_nonneg_right hh' (by positivity))) u w hderiv ?_ ?_)
    · exact fun _ hz => lt_of_le_of_lt (price_mono (le_max_left _ _) hq) hz
    · intro t ht z
      have ht' := (Real.exp_le_exp.mpr ht.2).trans hR
      change |drift r d j t z| ≤ _
      rw [drift_eq r d j (ht.2.trans hstop)]
      have hp := d.left t (ht.2.trans hstop)
      refine (h₁ htₛ ho hn₁ r j hj t (hab ht) (hsmall t ht) ht' _ hp).2 z |>.trans ?_
      apply (le_div_iff₀ (by positivity)).mpr
      exact (mul_le_of_le_one_right hD (pow_le_one₀ (by positivity) ((div_le_one hr).mpr ht'))).trans
        (by unfold A; linarith)
    · intro t ht
      have ht' := (Real.exp_le_exp.mpr ht.2).trans hR
      change Nonempty (Increment.Marked _ (drift r d j t) _ _ _ _)
      rw [drift_eq r d j (ht.2.trans hstop)]
      have hp := d.left t (ht.2.trans hstop)
      obtain ⟨g⟩ := (h₁ htₛ ho hn₁ r j hj t (hab ht) (hsmall t ht) ht' _ hp).1
      exact ⟨inflate g hu'.le (by unfold A; linarith) hL (by positivity)⟩
  · intro j hj b hR hstop hlog'
    have hr := lt_of_lt_of_le (Real.exp_pos b) hR
    have hq : 0 < Real.exp b/R := by positivity
    have he : crossRadius v.p.r j ≤ R := (Scan.jump_radius r hj).symm.le.trans hR
    have hp := d.left b hstop
    obtain ⟨g⟩ := h₂ htₛ ho hn₂ r j hj he _ hp
    rw [← place_jump r d ho hj hstop,← Scan.jump_radius r hj] at g
    refine (measureReal_mono ?_).trans (hjump hq (hlog'.trans
      (mul_le_mul_of_nonneg_right (hh'.trans (half_le_self hA.le)) (by positivity)))
      (inflate g hv.le (by unfold A; linarith) hL hq))
    exact fun _ hz => lt_of_le_of_lt (price_mono (le_max_right _ _) hq) hz

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxSuffixN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Scan

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ χ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup)
  {L B T H J f z₁ c : ℝ}

theorem segment_tested_path (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hz₁ : 0 < z₁) (hu : z₁ ≤ 1)
    (ha : 0 < c) (hf : 0 < f) (htest : 0 ≤ T) (hH : 1 ≤ H) (hj : 0 ≤ J) :
    ∃ K D N₀ : ℝ, 0 < K ∧ 0 < D ∧ ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ χ tₛ htₛ) L B → N₀ ≤ v.p.i.length →
      ∀ (r : Scan.Track v) {R : ℝ} (d : Scan.Probe R T) {p l : ℕ} {a b η : ℝ},
        Scan.Segment r p l a b R H → b ≤ d.stop → Scan.SmallSegment r p l a b f z₁ c K →
        Real.exp b/R ≤ η → η ≤ 1 →
        (supply P).real {z | D*envelope v.p.i.length η 8 <
          |reading r d l b z - reading r d p a z|} ≤ Real.exp (-(J*v.p.i.length)) := by
  obtain ⟨K,C,N₁,hK,hC,h₁⟩ := Mark.segment_prices W φ χ m h hl hb hz₁ hu ha hf htest hH
    (show 0 < J+1 by positivity)
  obtain ⟨D,hD,h₂⟩ := Suffix.total (μ := supply P) (add_pos hC hC) hH (stride_pos q.setup) J
  obtain ⟨N₂,hN⟩ := eventually_atTop.1 (h₂.and (eventually_ge_atTop (1:ℝ)))
  refine ⟨K,D,max N₁ N₂,hK,hD,?_⟩
  intro tₛ htₛ s v ho hlen r R d p l a b η seg hstop hsmall hη hu'
  obtain ⟨ht,hL⟩ := hN _ (le_of_max_le_right hlen)
  exact Mark.sum seg hH hC hL (h₁ htₛ ho (le_of_max_le_left hlen) r d) hstop hsmall
    (fun X Y => ht (seg.layout hH hL) X Y hη hu')


end Critical.Shield.Alarm.OffBall.Source.Mark
end
