import Critical.JointHighInitialCells
import PaperAlignment.ShapeQuadratic
import PaperAlignment.ShapePalette

/-! Initial scan for the whole family, at the common support radius. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Decay
open TwoLoop.Return.FinitePart
open scoped FixedMass Topology InnerProductSpace NNReal
local instance bootSegmentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 780000


open Scan Mass
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  
   {q : Seed.Plan β} 
  {H : ℝ}
variable (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ χ : UnitTorusMollifier) (m : Method q.setup) {L B T : ℝ}

theorem segment_first_tape (h : m.Profiles) :
    ∃ C γ N₀ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W (segment φ χ t₀ ht₀) L B → N₀ ≤ v.p.i.length →
      HasTape W (segment φ χ t₀ ht₀) m v.p 0 (Real.exp (start v)) C γ (Source.raw (Force.eighth (start v)) ∘ first v) := by
  have ha : (0:ℝ) < 1/8 := by norm_num
  obtain ⟨H,b,N₀,hH,hb,hsrc⟩ := Scan.segment_tape_sources (L := L) (B := B) W φ χ m h ha (1/8)
  obtain ⟨K,hK,hclip⟩ := clip_local ha
  refine ⟨2*(H+K),min b (1/3),N₀,by positivity,by positivity,?_⟩
  intro t₀ ht₀ s v ho hlen
  obtain ⟨c,hc⟩ := ho.born
  have hw := Real.exp_pos (start v)
  have he := (start_small hc).1.trans v.p.i.small.le
  have ht : 4*(radiusTime (start v)/8) ≤ 1 := by
    unfold radiusTime
    nlinarith only [pow_le_one₀ hw.le he (n:=2)]
  have he' : 1/8*(Real.exp (start v))^2 = radiusTime (start v)/8 := by unfold radiusTime; ring
  obtain ⟨F,hF,hFl,hFe⟩ := hsrc ht₀ ho hlen (full v) 0 (Nat.zero_le _) (start v)
    (start_region v) (Force.eighth _) he'.le he'.ge ht
  have ht' : 2*(1/8*(Real.exp (start v))^2) ≤ 1 := by linarith only [he',ht]
  have hg := hclip v.p.i ho.start.hb.le hw he ht' (start_small hc).2
  have hg' : Local (Source.raw (Force.eighth (start v)) ∘ clip v.p.i B c) (Real.exp (start v)) K (1/3) := by
    rw [raw_time (mul_pos ha (sq_pos_of_pos hw)) (Force.eighth (start v)) he'] at hg
    exact hg
  refine ⟨fun u => F u - Source.raw (Force.eighth (start v)) (clip v.p.i B c u),
    hF.sub (clip_measurable v.p.i B c (Force.eighth (start v))),difference hFl hg' hw hH hK,?_⟩
  funext z
  have hz := congrFun hFe z
  simp only [Function.comp_apply] at hz ⊢
  rw [← hz,first,(multiplier hc z).1]
  ext1 u
  simp only [raw,ContinuousMap.coe_mk,ContinuousMap.sub_apply,ContinuousMap.add_apply,
    ContinuousMap.neg_apply,physicalHeatSmoothedKernel,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,inner_add_right,
    inner_neg_right,Complex.add_re,Complex.neg_re,sub_eq_add_neg]

theorem segment_first_moments (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} {c : ℝ}, v.p.Born W (segment φ χ t₀ ht₀) L B c →
      1 ≤ v.p.i.length → 2*Real.pi ≤ v.p.i.length → 2*((segment φ χ t₀ ht₀).radius+3) ≤ v.p.i.length →
      v.p.i.strength ≤ 2*Real.pi → |c-1| * v.p.i.ε^2 * Real.sqrt v.p.i.length ≤ H →
      ∀ {F : Tape 0 → Test}, Measurable (joint F) →
      Source.raw (Force.eighth (start v)) ∘ first v = F ∘ m.data W (segment φ χ t₀ ht₀) v.p.i v.p.r 0 →
      ∀ k, Moments (supply P) (m.data W (segment φ χ t₀ ht₀) v.p.i v.p.r 0) F (Real.exp (start v)) v.p.i.length C k := by
  have hδ := mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos
  have hα : (0:ℝ) < 1/8 := by norm_num
  obtain ⟨κ,hκ⟩ := Mass.slope hδ
  obtain ⟨C,hC,h⟩ := segment_quadratic_moments φ χ hδ hα hκ.1
    (by positivity : 0 < (2*Real.pi+H)^2)
  refine ⟨C,hC,?_⟩
  intro t₀ ht₀ s v c hc hl hπ hε hs hh F hf he k
  let i := v.p.i
  have ha : i.length+1 ≤ 1/i.ε := by
    rw [← Real.exp_log (one_div_pos.mpr i.positive)]
    exact Real.add_one_le_exp _
  have hu : i.ε*(2*((segment φ χ t₀ ht₀).radius+3)) < 1 := by
    rw [mul_comm,← lt_div_iff₀ i.positive]
    linarith only [ha,hε]
  have hπ' : 2*Real.pi*Real.exp (start v) ≤ 1 := by
    have hu : 2*Real.pi*i.ε ≤ 1 := (le_div_iff₀ i.positive).mp (by linarith only [ha,hπ])
    exact (mul_le_mul_of_nonneg_left (start_small hc).1 (by positivity)).trans hu
  have hw := Real.exp_pos (start v)
  have hw' := (start_small hc).1.trans v.p.i.small.le
  have ht : 2*(1/8*(Real.exp (start v))^2) ≤ 1 := by
    linarith only [pow_le_one₀ hw.le hw' (n:=2)]
  let p := (full v).medium hc.origin (Nat.zero_le _) (start_region v)
  refine h ht₀ (Seed.copy W 0) hc.origin.start.hb.le v.p.i hu hl (amplitude hc hs hh)
    hw (start_small hc).1 ht p (transfer hc.origin hκ hw' hπ') (m.data_measurable W (segment φ χ t₀ ht₀) _ _ _) hf ?_ k
  intro z
  have hz := congrFun he z
  simp only [Function.comp_apply] at hz
  rw [← hz,first_eq hc z,clampedScreeningInitial_operator_eq]
  have he' : 1/8*(Real.exp (start v))^2 = radiusTime (start v)/8 := by unfold radiusTime; ring
  rw [raw_time (mul_pos hα (sq_pos_of_pos hw)) (Force.eighth (start v)) he']

theorem segment_cellsAt (h : m.Profiles) (hl : 0 ≤ L) (hb : 0 < B) (hH : 0 ≤ H) (hT : 0 ≤ T) :
    ∃ C N₀ : ℝ, 1 ≤ C ∧ ∀ {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0:ℝ) 1), ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} {c R : ℝ}, Real.exp (start v) ≤ R → v.p.Born W (segment φ χ t₀ ht₀) L B c →
      N₀ ≤ v.p.i.length → v.p.i.strength ≤ 2*Real.pi →
      |c-1| * v.p.i.ε^2 * Real.sqrt v.p.i.length ≤ H → ∀ d : Scan.Probe R T, start v ≤ d.stop →
      Nonempty (Colored (supply P) v.p.i.length (Real.exp (start v)/R) C 8 (testAt v d)) := by
  obtain ⟨K,b,N₁,hK,hb',htape⟩ := segment_first_tape (L := L) (B := B) W φ χ m h
  obtain ⟨A,hA,hM⟩ := segment_first_moments (L := L) (B := B) W φ χ m hH
  obtain ⟨C,hC,hc⟩ := segment_colored W φ χ m hl hb hb' hK hT hA 8
  refine ⟨C,max N₁ (max 1 (max (2*Real.pi) (2*((segment φ χ 0 ⟨le_rfl,zero_le_one⟩).radius+3)))),hC,?_⟩
  intro t₀ ht₀ s v c R hr ho hlen hi hm d hd
  obtain ⟨hn₁,hn⟩ := max_le_iff.mp hlen
  obtain ⟨hn₂,hn₃⟩ := max_le_iff.mp hn
  obtain ⟨hπ,hε⟩ := max_le_iff.mp hn₃
  have hw := Real.exp_pos (start v)
  have hu := (start_small ho).1.trans v.p.i.small.le
  have ht := ((full v).interval (start_region v)).1
  obtain ⟨F,hF,hlocal,he⟩ := htape ht₀ ho.origin hn₁
  have hvar := hM ht₀ ho hn₂ hπ hε hi hm hF he 8
  rw [testAt,← d.observed_eq _ hd,he]
  have hi := lt_of_le_of_lt (Nat.zero_le _) v.inside
  have hw' := d.left _ hd
  generalize hp : v.p = p at *
  obtain ⟨N,i,ξ,G,hG,hn',u,_,_,_,_,_,rfl⟩ := ho
  exact hc ht₀ i u hi hn₂ hw hu hr ht F hF hlocal hvar _ hw'

end Critical.Shield.Alarm.OffBall.Source.Boot
end
