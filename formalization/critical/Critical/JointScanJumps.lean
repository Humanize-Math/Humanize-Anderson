import Critical.JointScanContinuous

/-! No change at the current decision is used. Each strictly earlier
jump is tested on its common physical tape, and the incoming and
outgoing values are both evaluated at the full boundary radius. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000


section
open Collar
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}

def changeAt (r : Track v) (j : ℕ) (z : Space Ω) : Test :=
  let x := r.logRadius (j+1)
  raw (Force.eighth x) (r.field (j+1) x z) - raw (Force.eighth x) (r.field j x z)

theorem jump_radius (r : Track v) {j : ℕ} (_hj : j < r.k) :
    Real.exp (r.logRadius (j+1)) = crossRadius v.p.r j := by
  rw [Track.logRadius,Real.exp_log (Real.sqrt_pos.mpr (v.p.r.pos _))]

theorem change_measurable (r : Track v) (ho : v.p.Origin W φ L B) {j : ℕ} (hj : j < r.k) :
    Measurable (joint (changeAt r j)) := by
  let x := r.logRadius (j+1)
  have he (k) (hk : k ≤ r.k) (hx : x ∈ Icc (r.logRadius k) (r.logRadius (k+1))) :
      Measurable (joint (raw (Force.eighth x) ∘ r.field k x)) :=
    Complex.continuous_re.measurable.comp (measurable_physicalHeatKernelField (Force.eighth x)
      (r.field k x) (r.measurable_field ho.regular hk hx))
  exact (he _ hj (r.outgoing hj)).sub (he _ hj.le (r.incoming hj))

theorem jump_moments (q : Seed.Plan β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup} {L B : ℝ}
      {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
      (r : Track v), v.p.Origin W φ L B → v.p.i.length = n →
    ∀ {j}, j < r.k → 2*Real.pi*crossRadius v.p.r j ≤ 1 →
    ∀ k, Moments (supply P) id (changeAt r j) (crossRadius v.p.r j) n C k := by
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  obtain ⟨A,b,hA,hb,hh⟩ := crossing_cost hd
  let d := min (β/4) b
  have hp := q.setup.beta
  have hd' : 0 < d := by unfold d; positivity
  refine ⟨2*A/d,by positivity,?_⟩
  filter_upwards [near_large hp,eventually_ge_atTop (1:ℝ)] with n he hn
  intro Ω _ P W φ m L B scope v r ho hlen j hj hπ k x y p hp'
  let X := envelopeAt (changeAt r j) id (crossRadius v.p.r j) x y
  let E := nearby_event v.p j x (48*n)
  have hn' := zero_lt_one.trans_le hn
  have hj' := hj.trans_le r.prior
  have hj'' := hj'.trans v.inside
  let w := Real.exp (r.logRadius (j+1))
  have hw : 0 < w := Real.exp_pos _
  have hw' : w = crossRadius v.p.r j := jump_radius r hj
  have hu : w ≤ 1 := hw'.le.trans (Real.sqrt_le_one.mpr (v.p.r.unit _ hj''))
  have hπ' : 2*Real.pi*w ≤ 1 := by rw [hw']; exact hπ
  have hm : Measurable X :=
    (measurable_physicalKernelScaleEnvelope (hw.trans_eq hw') _ (change_measurable r ho hj)).comp
      (measurable_const.prodMk measurable_id)
  have hE : (supply P).real E ≤ Real.exp (-(d*n)) := by
    have hu := near_price ho hj' (by positivity : 0 < 48*n) x
    rw [hlen] at hu
    exact (hu.trans he).trans (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) hn'.le)))
  have hx (z) : |X z| ≤ A ∧ (z ∉ E → |X z| ≤ A*Real.exp (-(d*n))) := by
    let u := r.medium ho hj (r.outgoing hj) z
    let v₀ := r.medium ho hj.le (r.incoming hj) z
    have he := r.medium_eq ho hj (r.outgoing hj) z
    have he' := r.medium_eq ho hj.le (r.incoming hj) z
    have hm : Decay.Prepared u.U w heatCost := by
      rw [show u.U = _ from he.1]
      exact ho.prepared (lt_of_le_of_lt hj' v.inside) z hw (r.interval (r.outgoing hj)).1
    have hm' : Decay.Prepared v₀.U w heatCost := by
      rw [show v₀.U = _ from he'.1]
      exact ho.prepared hj'' z hw (r.interval (r.incoming hj)).1
    obtain ⟨G,hG,hk,ha⟩ := ho.represent 0
    have h₀ := hh hw hu hπ' (Force.eighth (r.logRadius (j+1))) rfl hG hk ha u v₀ hm hm' x y
    have hX : X z = w^6*(1+dist x y/w)^16*
        (heat (Force.eighth (r.logRadius (j+1))) u (x,y) -
          heat (Force.eighth (r.logRadius (j+1))) v₀ (x,y)) := by
      unfold X envelopeAt physicalKernelScaleEnvelope joint
      rw [← hw']
      simp only [Function.comp_apply,id_eq,changeAt,ContinuousMap.sub_apply,
        show r.field (j+1) (r.logRadius (j+1)) z = u.effective from he.2.symm,
        show r.field j (r.logRadius (j+1)) z = v₀.effective from he'.2.symm]
      rfl
    rw [hX]
    refine ⟨h₀.1,fun hz => (h₀.2 n hn' ?_).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) hn'.le))) hA)⟩
    intro f hf
    rw [show u.U = _ from he.1,show v₀.U = _ from he'.1]
    rw [hw',← mul_assoc] at hf
    exact inactive_difference ho j x z hz f hf
  exact rare_moment hA hd' hn hm (fun z => (hx z).1) hE (fun z => (hx z).2) hp' k

end

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {T : ℝ}


theorem tape_sources {α : ℝ} (h : m.Profiles) (hα : 0 < α) (σ : ℝ) :
    ∃ H b N₀ : ℝ, 0 ≤ H ∧ 0 < b ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : Track v) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      ∀ {t : ℝ} (ht : 0 < t), α*(Real.exp x)^2 ≤ t → t ≤ σ*(Real.exp x)^2 → 4*t ≤ 1 →
      HasTape W φ m v.p j (Real.exp x) H b (raw ht ∘ r.field j x) := by
  obtain ⟨H,b,hH,hb,hh⟩ := Collar.snapshots_local m h hα σ
  obtain ⟨D,hD⟩ := eventually_atTop.1 hh
  refine ⟨H,b,2*D,hH,hb,?_⟩
  intro s v ho hlen r j hj x hx t ht ht₁ ht₂ ht₃
  obtain ⟨h₁,h₂⟩ := r.interval hx
  have hj' := (hj.trans r.prior).trans_lt v.inside
  let e (z) := Classical.choice (r.exists_field ho.regular hj hx z)
  have he (z) : r.field j x z =
      -(v.p.pre j).V z + (v.p.pre j).V z * (e z).R * (v.p.pre j).V z := by
    exact r.field_eq j x z (e z)
  generalize hV : r.field j x = V at he ⊢
  let b := e
  generalize he' : e = e' at he
  clear b he' e
  have hn := ho.high
  generalize hp : v.p = p at *
  obtain ⟨N,i,c,ξ,G,hG,hn',u,_,start,hd',hm,_,rfl⟩ := ho
  change 2*D ≤ i.length at hlen
  change i.length ≤ 2*N at hn
  obtain ⟨p,hp',hF,hdec⟩ := hD N (by linarith only [hn,hlen]) i u hG hn' start.low
    start.hl start.hb hm hd' j hj' (Real.exp_pos x) h₁ h₂ ht ht₁ ht₂ ht₃
  refine ⟨_,hF,hdec,?_⟩
  funext z
  exact congrArg (raw ht) ((he z).trans (snapshot_match i m u B c hn' j W φ p hp' z (e' z)))

theorem tape_changes (h : m.Profiles) :
    ∃ H b N₀ : ℝ, 0 ≤ H ∧ 0 < b ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : Track v) (j : ℕ), j < r.k →
      HasTape W φ m v.p (j+1) (crossRadius v.p.r j) H b (changeAt r j) := by
  obtain ⟨H,b,N₀,hH,hb,hh⟩ := tape_sources (L := L) (B := B) W φ m h (by norm_num : (0:ℝ)<1/8) (1/8)
  refine ⟨2*H,b,N₀,by positivity,hb,?_⟩
  intro s v ho hl r j hj
  let x := r.logRadius (j+1)
  have h₀ : 1/8*(Real.exp x)^2 = radiusTime x/8 := by unfold radiusTime; ring
  have ht : 4*(radiusTime x/8) ≤ 1 := by
    have hi := (r.interval (r.incoming hj)).2.trans (v.p.r.unit _ ((hj.trans_le r.prior).trans v.inside))
    change (Real.exp x)^2 ≤ 1 at hi
    unfold radiusTime
    linarith only [hi]
  rw [← jump_radius r hj]
  exact HasTape.difference W φ m
    (hh ho hl r (j+1) hj x (r.outgoing hj) (Force.eighth x) h₀.le h₀.ge ht)
    (hh ho hl r j hj.le x (r.incoming hj) (Force.eighth x) h₀.le h₀.ge ht)


section
variable {m}

def pulse (r : Track v) (j : ℕ) (ψ : Test) : Space Ω → ℝ :=
  observed (supply P) id (changeAt r j) ψ

theorem pulse_eq (r : Track v) (j : ℕ) (ψ : Test) :
    let x := r.logRadius (j+1)
    pulse r j ψ = observed (supply P) id (raw (Force.eighth x) ∘
      (fun z => r.field (j+1) x z - r.field j x z)) ψ := by
  intro x
  have he : changeAt r j = raw (Force.eighth x) ∘
      (fun z => r.field (j+1) x z - r.field j x z) := by
    funext z
    ext ⟨u,v⟩
    simp only [Function.comp_apply,changeAt,ContinuousMap.sub_apply,raw,ContinuousMap.coe_mk,
      physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,inner_sub_right,Complex.sub_re,x]
  rw [pulse,he]

end

theorem jumps (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (htest : 0 ≤ T) (k : ℕ) :
    ∃ C N₀ : ℝ, 1 ≤ C ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : Track v) (j : ℕ), j < r.k →
      ∀ {R : ℝ}, crossRadius v.p.r j ≤ R → ∀ ψ : Test,
        (∀ u v, ‖ψ (u,v)‖ ≤ (T/R^2)*coarsePolynomialWeight R u) →
        Nonempty (Colored (supply P) v.p.i.length (crossRadius v.p.r j/R) C k (pulse r j ψ)) := by
  obtain ⟨H,b,N₁,hH,hb',htape⟩ := tape_changes (L := L) (B := B) W φ m h
  obtain ⟨A,hA,hM⟩ := jump_moments q
  obtain ⟨C,hC,hc⟩ := colored W φ m hl hb hb' hH htest hA k
  obtain ⟨N₂,hm⟩ := eventually_atTop.1 (hM.and (eventually_ge_atTop (1:ℝ)))
  obtain ⟨N₃,hfit⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  refine ⟨C,max N₁ (max N₂ (2*N₃)),hC,?_⟩
  intro s v ho hlen r j hj R hr ψ hψ
  obtain ⟨hn₁,hn⟩ := max_le_iff.mp hlen
  obtain ⟨hn₂,hn₃⟩ := max_le_iff.mp hn
  obtain ⟨hm',hlen'⟩ := hm _ hn₂
  have hj' := (hj.trans_le r.prior).trans v.inside
  have hπ := (hfit v.p.N (by linarith only [hn₃,ho.high]) v.p.i ho.start.low).patch v.p.r _ hj'
  have hw : 0 < crossRadius v.p.r j := Real.sqrt_pos.mpr (v.p.r.pos _)
  have hu : crossRadius v.p.r j ≤ 1 := Real.sqrt_le_one.mpr (v.p.r.unit _ hj')
  have ht : v.p.r.t (j+1) ≤ (crossRadius v.p.r j)^2 := (Real.sq_sqrt (v.p.r.pos _).le).ge
  obtain ⟨F,hF,hlocal,he⟩ := htape ho hn₁ r j hj
  have hvar := hm' r ho rfl hj hπ k
  rw [he] at hvar
  rw [pulse,he]
  have hi := lt_of_le_of_lt (hj.trans_le r.prior) v.inside
  generalize hp : v.p = p at *
  obtain ⟨N,i,c,ξ,G,hG,hn',u,_,_,_,_,_,rfl⟩ := ho
  exact hc i u hi hlen' hw hu hr ht F hF hlocal hvar ψ hψ


end Critical.Shield.Alarm.OffBall.Source.Scan
