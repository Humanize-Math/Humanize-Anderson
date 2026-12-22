import Critical.AlarmFluxMixCharge

/-! Point control on the ordinary kernel controls the velocity and all later heat evaluations of the mark. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance AlarmFluxMixSpeedInstFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}

variable {a z₁ f : ℝ}

section
variable {m}

private theorem more {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
    {φ : UnitTorusMollifier} {p : Course (Space Ω) m}
    {w H A c b : ℝ} {j : ℕ} {U : Space Ω → Test}
    (h : HasTape W φ m p j w H c U) (hw : 0 < w) (hh : 0 ≤ H) (ha : H ≤ A) (hb : b ≤ c) :
    HasTape W φ m p j w A b U := by
  obtain ⟨K,hK,hl,rfl⟩ := h
  exact ⟨K,hK,loose (hl.slower hw hh hb) ha,rfl⟩

private theorem upper_window {n : ℝ} (hf : 0 < f) (hn : 1 ≤ n) :
    roughThreshold f n 4 ≤ f*Increment.small n 8 := by
  rw [roughThreshold,show (-1/2:ℝ) = -(1/2) by ring,Real.rpow_neg (zero_le_one.trans hn),
    ← Real.sqrt_eq_rpow,Increment.small,one_div,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (le_add_of_nonneg_right (Real.log_nonneg hn)) (by decide)) (by positivity)
end

theorem charged_slow (h : m.Profiles)
    (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < a) (hf : 0 < f) :
    ∃ K C E N₀ : ℝ, 0 < K ∧ 0 ≤ C ∧ 0 ≤ E ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : Scan.Track v) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
        SmallPoints (supply P) (r.field j x) (Force.eighth x) (Real.exp x)
          v.p.i.length (roughThreshold f v.p.i.length 4) z₁ K a →
        Charge (supply P) (velocity r j x) x (toll C (E*billJ v.p.i.length)) := by
  obtain ⟨K,M,hK,hg⟩ := Scan.point_window (L := L) (B := B) W φ m hf ha
  have he : (0:ℝ) < 1/8 := by norm_num
  obtain ⟨H₁,c₁,N₁,hH₁,hc₁,hw₁⟩ := Scan.tape_sources (L := L) (B := B) W φ m h he (1/8)
  obtain ⟨H₂,c₂,N₂,hH₂,hc₂,hw₂⟩ := Mark.tape_sources (L := L) (B := B) W φ m h he (1/8)
  obtain ⟨D₀,γ,hd,hγ,hM⟩ := Gaussian.link_bound
  obtain ⟨E,hE,hc⟩ := cross_moments hγ (lt_min hc₁ hc₂) hd (add_nonneg hH₁ hH₂)
    hz₁ (half_pos ha) le_rfl hf.le
  obtain ⟨U,u,hU,hu',hflow⟩ := local_mixed hγ (lt_min hc₁ hc₂) hd (add_nonneg hH₁ hH₂)
  obtain ⟨D,hD,hb⟩ := heat_charge hu' hU
  obtain ⟨N₃,hfit⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  obtain ⟨N₄,hd₄⟩ := eventually_atTop.1
    ((tendsto_roughThreshold_atTop_zero f 4).eventually (gt_mem_nhds hz₁))
  refine ⟨K,D,E,max (max N₁ N₂) (max (max M N₄) (max (2*N₃) 1)),hK,hD,hE,?_⟩
  intro s v ho hlen r j hj x hx hp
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
  have h₃ := hw₁ ho hn₁ r j hj x hx (Force.eighth x) he₀.le he₀.ge ht
  have h₄ := hw₂ ho hn₂ r j hj x hx (Force.eighth x) he₀.le he₀.ge ht
  obtain ⟨F,hF,hFl,he⟩ := more h₃ (Real.exp_pos _) hH₁ (le_add_of_nonneg_right hH₂)
    (min_le_left _ c₂)
  obtain ⟨G',hG',hGl,hg'⟩ := more h₄ (Real.exp_pos _) hH₂ (le_add_of_nonneg_left hH₁)
    (min_le_right c₁ _)
  let Y := m.data W φ v.p.i v.p.r j
  have he' (z) : F (Y z) = raw (Force.eighth x) (r.field j x z) := (congrFun he z).symm
  have hmom := hc (Force.eighth x) (Real.exp_pos x) hi (threshold hf hi).le
    (hd₄ _ hn₄).le (r.measurable_field ho.regular hj hx) (r.field_symm ho hj hx)
    (hg ho hm r j hj x hx hu hp) (m.data_measurable W φ v.p.i v.p.r j)
    hF hG' he' hFl.edges hGl.edges (upper_window hf hi) hlink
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

