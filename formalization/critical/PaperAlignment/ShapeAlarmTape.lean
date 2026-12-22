import PaperAlignment.ShapeAlarmGaussian
import PaperAlignment.ShapeScanned

/-! Simultaneous tape localization and endpoint moment bounds for the marked field. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxReadN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ ψ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {T : ℝ}


theorem segment_tape_sources {α : ℝ} (h : m.Profiles) (hα : 0 < α) (σ : ℝ) :
    ∃ H b N₀ : ℝ, 0 ≤ H ∧ 0 < b ∧ ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ ψ tₛ htₛ) L B → N₀ ≤ v.p.i.length →
      ∀ (r : Scan.Track v) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      ∀ {t : ℝ} (ht : 0 < t), α*(Real.exp x)^2 ≤ t → t ≤ σ*(Real.exp x)^2 → 4*t ≤ 1 →
      HasTape W (segment φ ψ tₛ htₛ) m v.p j (Real.exp x) H b (fun z => sample ht r j x z) := by
  obtain ⟨H,b,hH,hb,hh⟩ := Mark.snapshots_local m h hα σ
  obtain ⟨D,hD⟩ := eventually_atTop.1 hh
  refine ⟨H,b,2*D,hH,hb,?_⟩
  intro tₛ htₛ s v ho hlen r j hj x hx t ht ht₁ ht₂ ht₃
  obtain ⟨h₁,h₂⟩ := r.interval hx
  have hj' := (hj.trans r.prior).trans_lt v.inside
  let e (z) := Classical.choice (r.exists_field ho.regular hj hx z)
  have he (z) : J r j x z =
      (1-(v.p.pre j).V z * (e z).R) * (1-(e z).R * (v.p.pre j).V z) :=
    J_eq r ho (e z)
  unfold sample
  generalize hV : J r j x = V at he ⊢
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
  exact congrArg (fun U => (radiusTime x)⁻¹ • raw ht U)
    ((he z).trans (product_match i m u B c hn' j W (segment φ ψ tₛ htₛ) p hp' z (e' z)))

theorem segment_tape_changes (h : m.Profiles) :
    ∃ H b N₀ : ℝ, 0 ≤ H ∧ 0 < b ∧ ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ ψ tₛ htₛ) L B → N₀ ≤ v.p.i.length →
      ∀ (r : Scan.Track v) (j : ℕ), j < r.k →
      HasTape W (segment φ ψ tₛ htₛ) m v.p (j+1) (crossRadius v.p.r j) H b (Mark.changeAt r j) := by
  obtain ⟨H,b,N₀,hH,hb,hh⟩ := Mark.segment_tape_sources (L := L) (B := B) W φ ψ m h (by norm_num : (0:ℝ)<1/8) (1/8)
  refine ⟨2*H,b,N₀,by positivity,hb,?_⟩
  intro tₛ htₛ s v ho hl r j hj
  let x := r.logRadius (j+1)
  have h₀ : 1/8*(Real.exp x)^2 = radiusTime x/8 := by unfold radiusTime; ring
  have ht : 4*(radiusTime x/8) ≤ 1 := by
    have hi := (r.interval (r.incoming hj)).2.trans (v.p.r.unit _ ((hj.trans_le r.prior).trans v.inside))
    change (Real.exp x)^2 ≤ 1 at hi
    unfold radiusTime
    linarith only [hi]
  rw [← Scan.jump_radius r hj]
  exact HasTape.difference W (segment φ ψ tₛ htₛ) m
    (hh htₛ ho hl r (j+1) hj x (r.outgoing hj) (Force.eighth x) h₀.le h₀.ge ht)
    (hh htₛ ho hl r j hj.le x (r.incoming hj) (Force.eighth x) h₀.le h₀.ge ht)


end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxMicroscopicN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ ψ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}

  {T A : ℝ}

open Boot


theorem segment_defect_tape (h : m.Profiles) :
    ∃ H b N₀ : ℝ, 0 ≤ H ∧ 0 < b ∧ ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ ψ tₛ htₛ) L B → N₀ ≤ v.p.i.length →
      HasTape W (segment φ ψ tₛ htₛ) m v.p 0 (Real.exp (Boot.start v)) H b (defect v) := by
  have ha : (0:ℝ) < 1/8 := by norm_num
  obtain ⟨H,b,N₁,hH,hb,htape⟩ := Mark.segment_tape_sources (L := L) (B := B) W φ ψ m h ha (1/8)
  obtain ⟨D,hD,hd⟩ := unit_local ha
  refine ⟨2*(H+D),min b (2/3),N₁,by positivity,by positivity,?_⟩
  intro tₛ htₛ s v ho hn
  let x := Boot.start v
  have hr := Real.exp_pos x
  have hu : (Real.exp x)^2 ≤ 1 := ((full v).interval (start_region v)).2.trans
    (v.p.r.unit _ ((Nat.zero_le _).trans_lt v.inside))
  have h₀ : 1/8*(Real.exp x)^2 = radiusTime x/8 := by unfold radiusTime; ring
  obtain ⟨F,hF,hlocal,he⟩ := htape htₛ ho hn (full v) 0 (Nat.zero_le _) x
    (start_region v) (Force.eighth x) h₀.le h₀.ge (by unfold radiusTime; linarith only [hu])
  let G := (radiusTime x)⁻¹ • raw (Force.eighth x) 1
  have hg := hd hr (le_of_sq_le_sq (by simpa using hu) zero_le_one) (by linarith only [hu])
  rw [raw_congr _ (Force.eighth x) h₀] at hg
  refine ⟨fun u => F u-G,hF.sub (G.continuous.measurable.comp measurable_fst),
    Boot.difference hlocal hg hr hH hD,?_⟩
  funext z
  change (radiusTime x)⁻¹ • raw (Force.eighth x) (J (full v) 0 x z - 1) = _
  rw [raw_sub,smul_sub]
  exact congrArg (fun f => f-G) (congrFun he z)

theorem segment_defect_moments (hA : 0 ≤ A) (hb : 0 < B) :
    ∃ D N₀ : ℝ, 0 ≤ D ∧ ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} {c : ℝ}, v.p.Born W (segment φ ψ tₛ htₛ) L B c → N₀ ≤ v.p.i.length →
      v.p.i.strength ≤ 2*Real.pi → |c-1| * v.p.i.ε^2 * Real.sqrt v.p.i.length ≤ A →
      ∀ F : Tape 0 → Test, Measurable (joint F) → defect v = F ∘ m.data W (segment φ ψ tₛ htₛ) v.p.i v.p.r 0 →
      Moments (supply P) (m.data W (segment φ ψ tₛ htₛ) v.p.i v.p.r 0) F (Real.exp (Boot.start v)) v.p.i.length
        D (1/Real.sqrt v.p.i.length) := by
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have ha : (0:ℝ) < 1/8 := by norm_num
  obtain ⟨κ,hk⟩ := Mass.slope hd
  obtain ⟨D,hD,h⟩ := segment_initial_moments φ ψ hd ha hk.1
    (show 0 < 2*Real.pi+A by positivity)
  refine ⟨D,max 1 (max (2*Real.pi) (2*(max φ.radius ψ.radius+3))),hD,?_⟩
  intro tₛ htₛ s v c hc hlen hs hm F hf he
  let i := v.p.i
  let x := Boot.start v
  obtain ⟨hl,hh⟩ := max_le_iff.mp hlen
  obtain ⟨hπ,hε⟩ := max_le_iff.mp hh
  have h₀ : i.length+1 ≤ 1/i.ε := by
    rw [← Real.exp_log (one_div_pos.mpr i.positive)]
    exact Real.add_one_le_exp _
  have h₁ : i.ε*(2*(max φ.radius ψ.radius+3)) < 1 := by
    rw [mul_comm,← lt_div_iff₀ i.positive]
    linarith only [h₀,hε]
  obtain ⟨hr,hbound⟩ := start_small hc
  have hp : 2*Real.pi*Real.exp x ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hr (by positivity)).trans ?_
    exact (le_div_iff₀ i.positive).mp (by linarith only [h₀,hπ])
  have hu := hr.trans i.small.le
  let p := (full v).medium hc.origin (Nat.zero_le _) (start_region v)
  have ht := Real.exp_pos x
  refine h htₛ (Seed.copy W 0) hb.le i h₁ hl (Boot.amplitude hc hs hm) ht hr
    (by linarith only [pow_le_one₀ (Real.exp_pos _).le hu (n := 2)]) hbound p
    (Boot.transfer hc.origin hk hu hp) (m.data_measurable W (segment φ ψ tₛ htₛ) i v.p.r 0) hf ?_ ?_
  · intro z
    rw [clampedScreeningInitial_operator_eq]
    exact (defect_data hc z).1
  intro z
  rw [raw_congr _ (Force.eighth x) (by unfold radiusTime; ring)]
  exact (congrFun he z).symm.trans (defect_data hc z).2

end Critical.Shield.Alarm.OffBall.Source.Mark
end
