import Critical.AlarmFluxGaussianMoment
import Critical.AlarmFluxUnit

/-! Initial marked charges. The clipping bound controls one side of
the product. The other side uses the exact Gaussian law of the
resampled noise, including the zero mode. -/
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

  {T A : ℝ}

open Boot

theorem raw_congr {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (h : s = t) :
    raw hs = raw ht := by
  subst t
  rfl

theorem defect_tape (h : m.Profiles) :
    ∃ H b N₀ : ℝ, 0 ≤ H ∧ 0 < b ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s}, v.p.Origin W φ L B → N₀ ≤ v.p.i.length →
      HasTape W φ m v.p 0 (Real.exp (Boot.start v)) H b (defect v) := by
  have ha : (0:ℝ) < 1/8 := by norm_num
  obtain ⟨H,b,N₁,hH,hb,htape⟩ := Mark.tape_sources (L := L) (B := B) W φ m h ha (1/8)
  obtain ⟨D,hD,hd⟩ := unit_local ha
  refine ⟨2*(H+D),min b (2/3),N₁,by positivity,by positivity,?_⟩
  intro s v ho hn
  let x := Boot.start v
  have hr := Real.exp_pos x
  have hu : (Real.exp x)^2 ≤ 1 := ((full v).interval (start_region v)).2.trans
    (v.p.r.unit _ ((Nat.zero_le _).trans_lt v.inside))
  have h₀ : 1/8*(Real.exp x)^2 = radiusTime x/8 := by unfold radiusTime; ring
  obtain ⟨F,hF,hlocal,he⟩ := htape ho hn (full v) 0 (Nat.zero_le _) x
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

theorem defect_moments (hA : 0 ≤ A) (hb : 0 < B) :
    ∃ D N₀ : ℝ, 0 ≤ D ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} {c : ℝ}, v.p.Born W φ L B c → N₀ ≤ v.p.i.length →
      v.p.i.strength ≤ 2*Real.pi → |c-1| * v.p.i.ε^2 * Real.sqrt v.p.i.length ≤ A →
      ∀ F : Tape 0 → Test, Measurable (joint F) → defect v = F ∘ m.data W φ v.p.i v.p.r 0 →
      Moments (supply P) (m.data W φ v.p.i v.p.r 0) F (Real.exp (Boot.start v)) v.p.i.length
        D (1/Real.sqrt v.p.i.length) := by
  have hd : 0 < 10*q.setup.δ := mul_pos (by norm_num) q.setup.pos
  have ha : (0:ℝ) < 1/8 := by norm_num
  obtain ⟨κ,hk⟩ := Mass.slope hd
  obtain ⟨D,hD,h⟩ := initial_moments φ hd ha hk.1
    (show 0 < 2*Real.pi+A by positivity)
  refine ⟨D,max 1 (max (2*Real.pi) (2*(φ.radius+3))),hD,?_⟩
  intro s v c hc hlen hs hm F hf he
  let i := v.p.i
  let x := Boot.start v
  obtain ⟨hl,hh⟩ := max_le_iff.mp hlen
  obtain ⟨hπ,hε⟩ := max_le_iff.mp hh
  have h₀ : i.length+1 ≤ 1/i.ε := by
    rw [← Real.exp_log (one_div_pos.mpr i.positive)]
    exact Real.add_one_le_exp _
  have h₁ : i.ε*(2*(φ.radius+3)) < 1 := by
    rw [mul_comm,← lt_div_iff₀ i.positive]
    linarith only [h₀,hε]
  obtain ⟨hr,hbound⟩ := start_small hc
  have hp : 2*Real.pi*Real.exp x ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hr (by positivity)).trans ?_
    exact (le_div_iff₀ i.positive).mp (by linarith only [h₀,hπ])
  have hu := hr.trans i.small.le
  let p := (full v).medium hc.origin (Nat.zero_le _) (start_region v)
  have ht := Real.exp_pos x
  refine h (Seed.copy W 0) hb.le i h₁ hl (Boot.amplitude hc hs hm) ht hr
    (by linarith only [pow_le_one₀ (Real.exp_pos _).le hu (n := 2)]) hbound p
    (Boot.transfer hc.origin hk hu hp) (m.data_measurable W φ i v.p.r 0) hf ?_ ?_
  · intro z
    rw [clampedScreeningInitial_operator_eq]
    exact (defect_data hc z).1
  intro z
  rw [raw_congr _ (Force.eighth x) (by unfold radiusTime; ring)]
  exact (congrFun he z).symm.trans (defect_data hc z).2

end Critical.Shield.Alarm.OffBall.Source.Mark

