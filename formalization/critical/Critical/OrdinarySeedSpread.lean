import Critical.OrdinarySeedDecay
import Critical.MeanSeedTrack

/-! The two endpoints retain their spatial separation on the initial face. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance meanSeedSpatialFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 280000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {n i j : ℕ} {a b c d x y u e K H z₁ γ : ℝ}
local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length
open Force Force.Mean



open Boot

theorem mean_seed_spread (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) :
    ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      AdmissibleRecord W φ q m L B J v.p → v.p.i.length = l →
      Spread η (Real.exp (r.logRadius 0)) (C*tiny l^512) (tensor (I := Fin 1) (supply P)
        (r.field 0 (r.logRadius 0)) (r.logRadius 0)) := by
  obtain ⟨C,η,hC,hη,h⟩ := mean_exponential φ m J (show (0:ℝ) < 1/16 by norm_num) rfl
  refine ⟨C*(2*Real.pi)^2,η,by positivity,hη,?_⟩
  filter_upwards [Record.coupling_rates zero_lt_one,
    eventually_ge_atTop (2*(φ.radius+3)),eventually_ge_atTop (2*Real.pi)] with l hg h₁ h₂
  intro s v r ha hl z p q'
  subst l
  let i := v.p.i
  obtain ⟨c,hc,hm⟩ := ha.born
  have he : i.length+1 ≤ 1/i.ε := by
    rw [← Real.exp_log (one_div_pos.mpr i.positive)]
    exact Real.add_one_le_exp _
  have hclear : i.ε*(2*(φ.radius+3)) < 1 := by
    rw [mul_comm,← lt_div_iff₀ i.positive]
    linarith only [he,h₁]
  have hw := (start_small hc).1
  have hπ : 2*Real.pi*Real.exp (start v) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*Real.pi)).trans ?_
    exact (le_div_iff₀ i.positive).mp (by linarith only [he,h₂])
  have ht : 2*(1/16*(Real.exp (start v))^2) ≤ 1 := by
    linarith only [pow_le_one₀ (Real.exp_pos _).le (hw.trans i.small.le) (n := 2)]
  have hid {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (h : t = s) (U : UnitTorusOperator) (z) :
      physicalHeatSmoothedKernel ht U z = physicalHeatSmoothedKernel hs U z := by subst s; rfl
  have hh := h W v hc hclear hπ ht (hg _ ha.corridor).2.1 hm (z (0,false),z (0,true))
  have hp : 0 < coupling i.strength i.ε := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  rw [tensor,physicalHeatCumulant,uvOrderedCumulant_fin_one]
  rw [show r.logRadius 0 = start v from rfl]
  simp_rw [hid (peeling (start v)) (mul_pos (show (0:ℝ) < 1/16 by norm_num)
    (sq_pos_of_pos (Real.exp_pos (start v)))) (by unfold radiusTime; ring)]
  have hd : dist (z p) (z q') ≤ dist (z (0,false)) (z (0,true)) := by
    rcases p with ⟨p,b⟩
    rcases q' with ⟨p',b'⟩
    fin_cases p
    fin_cases p'
    cases b <;> cases b' <;> simp [dist_comm,dist_nonneg]
  refine hh.trans (mul_le_mul ?_ ?_ (Real.exp_pos _).le (by have := tiny_pos i.length_pos; positivity))
  · refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (corridor_tiny ha.corridor) _) hC).trans_eq ?_
    rw [mul_pow,← pow_mul,← mul_assoc]
  · exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hd (Real.exp_pos _).le) hη.le))

end Critical.Shield.Alarm.OffBall.Source.Scan.Track
