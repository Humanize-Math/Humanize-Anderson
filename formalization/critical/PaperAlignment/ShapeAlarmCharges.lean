import PaperAlignment.ShapeAlarmTape

/-! Simultaneous crossing, initial and slow variation costs. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxMixEarlyN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ ψ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}


theorem segment_charged_jump (h : m.Profiles) (hmv : MovingProbes m) :
    ∃ C A d N : ℝ, 0 ≤ C ∧ 0 ≤ A ∧ 0 < d ∧ ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Scan.Track v),
      v.p.Origin W (segment φ ψ tₛ htₛ) L B → N ≤ v.p.i.length → ∀ {j}, j < r.k →
      let x := r.logRadius (j+1)
      Charge (supply P) (fun z => J r (j+1) x z - J r j x z) x
        (toll C (A*Real.exp (-(d*v.p.i.length)))) := by
  obtain ⟨A,d,hA,hd,hM⟩ := Mark.jump_first q
  obtain ⟨H,b,N₁,hH,hb,hT⟩ := Mark.segment_tape_changes (L := L) (B := B) W φ ψ m h
  obtain ⟨D,hD,hh⟩ := heat_charge hb hH
  obtain ⟨N₂,hm⟩ := eventually_atTop.1 hM
  obtain ⟨N₃,hfit⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  refine ⟨D,A,d,max N₁ (max N₂ (2*N₃)),hD,hA,hd,?_⟩
  intro tₛ htₛ s v r ho hlen j hj x
  obtain ⟨hn₁,hn⟩ := max_le_iff.mp hlen
  obtain ⟨hn₂,hn₃⟩ := max_le_iff.mp hn
  have hj' := (hj.trans_le r.prior).trans v.inside
  have hπ := (hfit v.p.N (by linarith only [hn₃,ho.high]) v.p.i ho.start.low).patch v.p.r _ hj'
  let V := fun z => J r (j+1) x z - J r j x z
  have he : changeAt r j =
      fun z => (radiusTime x)⁻¹ • raw (Force.eighth x) (V z) := by
    funext z
    unfold V
    rw [raw_sub,smul_sub]
    rfl
  have hvar := hm _ hn₂ r ho rfl hj hπ
  have hcell := hT htₛ ho hn₁ r j hj
  rw [← Scan.jump_radius r hj,he] at hvar hcell
  refine hh (by positivity) (jump_control r ho hmv hj) ?_ hvar
  obtain ⟨F,_,hF,eq⟩ := hcell
  change ∀ z p l, |((radiusTime x)⁻¹ • raw (Force.eighth x) (V z)) (p,l)| ≤ _
  intro z p l
  have hz : (radiusTime x)⁻¹ • raw (Force.eighth x) (V z) =
    F (m.data W (segment φ ψ tₛ htₛ) v.p.i v.p.r (j+1) z) := congrFun eq z
  rw [hz]
  exact hF.edges _ p l

theorem segment_charged_start (h : m.Profiles) (hmv : MovingProbes m)
    {A : ℝ} (hA : 0 ≤ A) (hb : 0 < B) :
    ∃ C D N : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} {c : ℝ}, v.p.Born W (segment φ ψ tₛ htₛ) L B c →
      N ≤ v.p.i.length → v.p.i.strength ≤ 2*Real.pi →
      |c-1| * v.p.i.ε^2 * Real.sqrt v.p.i.length ≤ A →
      let x := Boot.start v
      Charge (supply P) (fun z => J (full v) 0 x z - 1) x (toll C (D*billJ v.p.i.length)) := by
  obtain ⟨H,b,N₁,hH,hb',htape⟩ := Mark.segment_defect_tape (L := L) (B := B) W φ ψ m h
  obtain ⟨D,N₂,hD,hM⟩ := Mark.segment_defect_moments (L := L) W φ ψ m hA hb
  obtain ⟨C,hC,hc⟩ := heat_charge hb' hH
  refine ⟨C,D,max (max N₁ N₂) 1,hC,hD,?_⟩
  intro tₛ htₛ s v c ho hn hs hm x
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp (le_of_max_le_left hn)
  obtain ⟨F,hF,hl,he⟩ := htape htₛ ho.origin hn₁
  have hvar := hM htₛ ho hn₂ hs hm F hF he
  let V := fun z => J (full v) 0 x z - 1
  have he' : (fun z => ((Real.exp x)^2)⁻¹ • raw (Force.eighth x) (V z)) =
      F ∘ m.data W (segment φ ψ tₛ htₛ) v.p.i v.p.r 0 := he
  have hh : Moments (supply P) id (fun z => (radiusTime x)⁻¹ • raw (Force.eighth x) (V z))
      (Real.exp x) v.p.i.length D (1/Real.sqrt v.p.i.length) := by
    change Moments _ _ (fun z => ((Real.exp x)^2)⁻¹ • raw (Force.eighth x) (V z)) _ _ _ _
    rw [he']
    exact hvar
  refine hc (mul_nonneg hD (billJ_nonneg (le_of_max_le_right hn)))
    (subtract_one (controlJ _ ho.origin hmv (Nat.zero_le _) (Boot.start_region v)).1) ?_ ?_
  · intro z p l
    have hz : (radiusTime x)⁻¹ • raw (Force.eighth x) (V z) =
      F (m.data W (segment φ ψ tₛ htₛ) v.p.i v.p.r 0 z) := congrFun he' z
    change |((radiusTime x)⁻¹ • raw (Force.eighth x) (V z)) (p,l)| ≤ _
    rw [hz]
    exact hl.edges _ p l
  intro p l
  have ht := (hh p l 1 Nat.one_pos).2
  simp only [pow_one] at ht
  exact ht

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxMixJumpReadN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


local notation "μ" => supply P

theorem segment_jump_mark_window (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (h : m.Profiles) (hmv : MovingProbes m)
    (L B : ℝ) :
    ∃ C d N : ℝ, 0 ≤ C ∧ 0 < d ∧
    ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) s},
      v.p.Origin W (segment φ ψ tₛ htₛ) L B → N ≤ v.p.i.length → ∀ {j}, j < v.j →
      ∀ p : UnitTorus, let x := (full v).logRadius (j+1)
      (radiusTime x)⁻¹ *
        (∫ z, ‖evaluation (supply P) (J (full v) (j+1) x) x z p -
          evaluation (supply P) (J (full v) j x) x z p‖ ∂supply P) ≤
        C * Real.exp (-(d*v.p.i.length)) / (Real.exp x)^2 := by
  obtain ⟨D,hD,hr⟩ := first_row
  obtain ⟨H,b,N₁,hH,hb,hc⟩ := segment_tape_changes (L := L) (B := B) W φ ψ m h
  obtain ⟨A,d,hA,hd,hM⟩ := jump_first q
  obtain ⟨N₂,hm⟩ := eventually_atTop.1 hM
  obtain ⟨N₃,hfit⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  refine ⟨2*(D*A),d,max N₁ (max N₂ (2*N₃)),by positivity,hd,?_⟩
  intro tₛ htₛ s v ho hn j hj p x
  obtain ⟨hn₁,hn'⟩ := max_le_iff.mp hn
  obtain ⟨hn₂,hn₃⟩ := max_le_iff.mp hn'
  have hπ := (hfit v.p.N (by linarith only [hn₃,ho.high]) v.p.i ho.start.low).patch
    v.p.r (j+1) (hj.trans v.inside)
  let w := crossRadius v.p.r j
  have hw : 0 < w := Real.sqrt_pos.mpr (v.p.r.pos _)
  have hg (z : Space Ω) (p q : UnitTorus) : |changeAt (full v) j z (p,q)| ≤ H*w⁻¹^6 := by
    obtain ⟨F,_,hl,he⟩ := hc htₛ ho hn₁ (full v) j hj
    rw [he]
    exact (hl.decay _ _ _).trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb.le (div_nonneg dist_nonneg hw.le)))))
  have hv := hr hw (by positivity : 0 ≤ A*Real.exp (-(d*v.p.i.length)))
    (change_measurable (full v) ho hj) hg (hm _ hn₂ (full v) ho rfl hj hπ) p
  refine (eval_J_first ho hmv hj p).trans ((mul_le_mul_of_nonneg_left hv zero_le_two).trans_eq ?_)
  rw [show Real.exp x = w from Scan.jump_radius (full v) hj]
  ring

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxMeanSlowN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ ψ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}

variable {a z₁ f : ℝ}

section
variable {m}

private theorem segmentMore {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {φ : UnitTorusMollifier} {p : Course (Space Ω) m}
    {w H A c b : ℝ} {j : ℕ} {U : Space Ω → Test}
    (h : HasTape W φ m p j w H c U) (hw : 0 < w) (hh : 0 ≤ H) (ha : H ≤ A) (hb : b ≤ c) :
    HasTape W φ m p j w A b U := by
  obtain ⟨K,hK,hl,rfl⟩ := h
  exact ⟨K,hK,loose (hl.slower hw hh hb) ha,rfl⟩

private theorem segmentUpperWindow {n : ℝ} (hf : 0 < f) (hn : 1 ≤ n) :
    roughThreshold f n 4 ≤ f*Increment.small n 8 := by
  rw [roughThreshold,show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg (zero_le_one.trans hn),
    ← Real.sqrt_eq_rpow,Increment.small,one_div,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (le_add_of_nonneg_right (Real.log_nonneg hn)) (by decide)) (by positivity)
end

theorem segment_slow (h : m.Profiles)
    (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < a) (hf : 0 < f) :
    ∃ K C N₀ : ℝ, 0 < K ∧ 0 ≤ C ∧ ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ ψ tₛ htₛ) L B → N₀ ≤ v.p.i.length →
      ∀ (r : Scan.Track v) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
        SmallPoints (supply P) (r.field j x) (Force.eighth x) (Real.exp x)
          v.p.i.length (roughThreshold f v.p.i.length 4) z₁ K a →
        |driftJ r j x| ≤ C * amount v.p.i.length (1/Real.sqrt v.p.i.length) 1 := by
  obtain ⟨K,M,hK,hg⟩ := Scan.segment_point_window (L := L) (B := B) W φ ψ m hf ha
  have he : (0:ℝ) < 1/8 := by norm_num
  obtain ⟨H₁,c₁,N₁,hH₁,hc₁,hw₁⟩ := Scan.segment_tape_sources (L := L) (B := B) W φ ψ m h he (1/8)
  obtain ⟨H₂,c₂,N₂,hH₂,hc₂,hw₂⟩ := Mark.segment_tape_sources (L := L) (B := B) W φ ψ m h he (1/8)
  obtain ⟨D₀,γ,hd,hγ,hM⟩ := Gaussian.link_bound
  obtain ⟨E,hE,hc⟩ := cross_moments hγ (lt_min hc₁ hc₂) hd (add_nonneg hH₁ hH₂)
    hz₁ (half_pos ha) le_rfl hf.le
  obtain ⟨D,hD,hb⟩ := mode_error
  obtain ⟨N₃,hfit⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  obtain ⟨N₄,hd₄⟩ := eventually_atTop.1
    ((tendsto_roughThreshold_atTop_zero f 4).eventually (gt_mem_nhds hz₁))
  refine ⟨K,D*E,max (max N₁ N₂) (max (max M N₄) (max (2*N₃) 1)),hK,mul_nonneg hD hE,?_⟩
  intro tₛ htₛ s v ho hlen r j hj x hx hp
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
  obtain ⟨F,hF,hFl,he⟩ := segmentMore h₃ (Real.exp_pos _) hH₁ (le_add_of_nonneg_right hH₂)
    (min_le_left _ c₂)
  obtain ⟨G',hG',hGl,hg'⟩ := segmentMore h₄ (Real.exp_pos _) hH₂ (le_add_of_nonneg_left hH₁)
    (min_le_right c₁ _)
  let Y := m.data W (segment φ ψ tₛ htₛ) v.p.i v.p.r j
  have he' (z) : F (Y z) = raw (Force.eighth x) (r.field j x z) := (congrFun he z).symm
  have hmom := hc (Force.eighth x) (Real.exp_pos x) hi (threshold hf hi).le
    (hd₄ _ hn₄).le (r.measurable_field ho.regular hj hx) (r.field_symm ho hj hx)
    (hg htₛ ho hm r j hj x hx hu hp) (m.data_measurable W (segment φ ψ tₛ htₛ) v.p.i v.p.r j)
    hF hG' he' hFl.edges hGl.edges (segmentUpperWindow hf hi) hlink
  apply hb (Real.exp_pos x) hi hE (by positivity : 0 ≤ 1/Real.sqrt v.p.i.length) (Force.eighth x)
    (velocity r j x) (velocity_control r ho hj hx)
  change Moments (supply P) id (fun z => (radiusTime x)⁻¹ • raw (Force.eighth x)
    (velocity r j x z)) _ _ _ _
  simp_rw [velocity_sample r ho hj hx,← he',hg']
  exact hmom

end Critical.Shield.Alarm.OffBall.Source.Mark
end

noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
open Critical.TwoLoop.Return.FinitePart
open Critical.Shield.Method.PointCut.Look (OnSegment)
local instance instShapeAlarmAlarmFluxMixSpeedN1 : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ ψ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}

variable {a z₁ f : ℝ}

theorem segment_charged_slow (h : m.Profiles)
    (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < a) (hf : 0 < f) :
    ∃ K C E N₀ : ℝ, 0 < K ∧ 0 ≤ C ∧ 0 ≤ E ∧ ∀ {tₛ : ℝ} (htₛ : tₛ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ ψ tₛ htₛ) L B → N₀ ≤ v.p.i.length →
      ∀ (r : Scan.Track v) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
        SmallPoints (supply P) (r.field j x) (Force.eighth x) (Real.exp x)
          v.p.i.length (roughThreshold f v.p.i.length 4) z₁ K a →
        Charge (supply P) (velocity r j x) x (toll C (E*billJ v.p.i.length)) := by
  obtain ⟨K,M,hK,hg⟩ := Scan.segment_point_window (L := L) (B := B) W φ ψ m hf ha
  have he : (0:ℝ) < 1/8 := by norm_num
  obtain ⟨H₁,c₁,N₁,hH₁,hc₁,hw₁⟩ := Scan.segment_tape_sources (L := L) (B := B) W φ ψ m h he (1/8)
  obtain ⟨H₂,c₂,N₂,hH₂,hc₂,hw₂⟩ := Mark.segment_tape_sources (L := L) (B := B) W φ ψ m h he (1/8)
  obtain ⟨D₀,γ,hd,hγ,hM⟩ := Gaussian.link_bound
  obtain ⟨E,hE,hc⟩ := cross_moments hγ (lt_min hc₁ hc₂) hd (add_nonneg hH₁ hH₂)
    hz₁ (half_pos ha) le_rfl hf.le
  obtain ⟨U,u,hU,hu',hflow⟩ := local_mixed hγ (lt_min hc₁ hc₂) hd (add_nonneg hH₁ hH₂)
  obtain ⟨D,hD,hb⟩ := heat_charge hu' hU
  obtain ⟨N₃,hfit⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  obtain ⟨N₄,hd₄⟩ := eventually_atTop.1
    ((tendsto_roughThreshold_atTop_zero f 4).eventually (gt_mem_nhds hz₁))
  refine ⟨K,D,E,max (max N₁ N₂) (max (max M N₄) (max (2*N₃) 1)),hK,hD,hE,?_⟩
  intro tₛ htₛ s v ho hlen r j hj x hx hp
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
  obtain ⟨F,hF,hFl,he⟩ := segmentMore h₃ (Real.exp_pos _) hH₁ (le_add_of_nonneg_right hH₂)
    (min_le_left _ c₂)
  obtain ⟨G',hG',hGl,hg'⟩ := segmentMore h₄ (Real.exp_pos _) hH₂ (le_add_of_nonneg_left hH₁)
    (min_le_right c₁ _)
  let Y := m.data W (segment φ ψ tₛ htₛ) v.p.i v.p.r j
  have he' (z) : F (Y z) = raw (Force.eighth x) (r.field j x z) := (congrFun he z).symm
  have hmom := hc (Force.eighth x) (Real.exp_pos x) hi (threshold hf hi).le
    (hd₄ _ hn₄).le (r.measurable_field ho.regular hj hx) (r.field_symm ho hj hx)
    (hg htₛ ho hm r j hj x hx hu hp) (m.data_measurable W (segment φ ψ tₛ htₛ) v.p.i v.p.r j)
    hF hG' he' hFl.edges hGl.edges (segmentUpperWindow hf hi) hlink
  refine hb (mul_nonneg hE (billJ_nonneg hi)) (velocity_control r ho hj hx) ?_ ?_
  · intro z p l
    simp only [velocity_sample r ho hj hx,← he',show sample (Force.eighth x) r j x z = G' (Y z) from congrFun hg' z]
    exact (hflow (Real.exp_pos _) hlink hFl hGl).edges (Y z) p l
  intro p l
  have heq : (fun z => (radiusTime x)⁻¹ • raw (Force.eighth x) (velocity r j x z)) =
      (fun z => mixedSlot (Gaussian.link v.p.a x) (F (Y z)) (G' (Y z))) := by
    funext z
    simp only [velocity_sample r ho hj hx,← he',show sample (Force.eighth x) r j x z = G' (Y z) from congrFun hg' z]

  rw [heq]
  have hi' := (hmom p l 1 Nat.one_pos).2
  simp only [pow_one] at hi'
  exact hi'

end Critical.Shield.Alarm.OffBall.Source.Mark
end
