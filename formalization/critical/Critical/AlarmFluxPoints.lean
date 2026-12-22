import Critical.AlarmFluxWindowPrice

/-! The marked velocity uses exactly the unmarked small-point test.
The bounded marked factor, supplied by the two-vector estimate,
introduces no additional random field hypothesis. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} (m : Method q.setup) {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}

variable {a z₁ f T : ℝ}

section
variable {m}

def slope (r : Scan.Track v) (j : ℕ) (x R : ℝ) (ψ : Test) : Space Ω → ℝ :=
  fun z => (Real.exp x/R)^2*observed (supply P) id
    (fun z => (radiusTime x)⁻¹ • raw (Force.eighth x) (velocity r j x z)) ψ z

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

theorem points (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B)
    (hz₁ : 0 < z₁) (hu : z₁ ≤ 1) (ha : 0 < a) (hf : 0 < f) (htest : 0 ≤ T) :
    ∃ K C D N₀ : ℝ, 0 < K ∧ 1 ≤ C ∧ 0 ≤ D ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      ∀ (r : Scan.Track v) (j : ℕ), j ≤ r.k →
      ∀ (x : ℝ), x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
        SmallPoints (supply P) (r.field j x) (Force.eighth x) (Real.exp x)
          v.p.i.length (roughThreshold f v.p.i.length 4) z₁ K a →
      ∀ {R : ℝ}, Real.exp x ≤ R → ∀ ψ : Test,
        (∀ u v, ‖ψ (u,v)‖ ≤ (T/R^2)*coarsePolynomialWeight R u) →
        Nonempty (Increment.Marked (supply P) (slope r j x R ψ) v.p.i.length (Real.exp x/R) C 8) ∧
        ∀ z, |slope r j x R ψ z| ≤ D := by
  obtain ⟨K,M,hK,hg⟩ := Scan.point_window (L := L) (B := B) W φ m hf ha
  have he : (0:ℝ) < 1/8 := by norm_num
  obtain ⟨H₁,c₁,N₁,hH₁,hc₁,hw₁⟩ := Scan.tape_sources (L := L) (B := B) W φ m h he (1/8)
  obtain ⟨H₂,c₂,N₂,hH₂,hc₂,hw₂⟩ := Mark.tape_sources (L := L) (B := B) W φ m h he (1/8)
  obtain ⟨D₀,γ,hd,hγ,hM⟩ := Gaussian.link_bound
  obtain ⟨C,D,hC,hD,hc⟩ := mixed_test W φ m hl hb hγ hd (add_nonneg hH₁ hH₂)
    (lt_min hc₁ hc₂) hz₁ (half_pos ha) le_rfl hf.le htest
  obtain ⟨N₃,hfit⟩ := eventually_atTop.1 (fits q.setup (2*Real.pi))
  obtain ⟨N₄,hd₄⟩ := eventually_atTop.1
    ((tendsto_roughThreshold_atTop_zero f 4).eventually (gt_mem_nhds hz₁))
  refine ⟨K,C,D,max (max N₁ N₂) (max (max M N₄) (max (2*N₃) 1)),hK,hC,hD,?_⟩
  intro s v ho hlen r j hj x hx hp R hR ψ hψ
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
  unfold slope
  simp_rw [velocity_sample r ho hj hx]
  exact hc ho hj' hi (Real.exp_pos x) hw' hR (r.interval hx).1 (Force.eighth x) _ _
    (grow h₃ (Real.exp_pos _) hH₁ (le_add_of_nonneg_right hH₂) (min_le_left _ _))
    (grow h₄ (Real.exp_pos _) hH₂ (le_add_of_nonneg_left hH₁) (min_le_right _ _))
    (r.measurable_field ho.regular hj hx) (r.field_symm ho hj hx)
    (threshold hf hi).le (hd₄ _ hn₄).le (price_window hf hi)
    (hg ho hm r j hj x hx hu hp) hlink ψ hψ

end Critical.Shield.Alarm.OffBall.Source.Mark

