import Critical.MeanSeedHeight
import Critical.MeanJumps

/-! Uniform projected initial mean and the cost of the switches
on the same prefix and at the same final observation time. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance meanSeedTrackFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem mean_seed_height (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      AdmissibleRecord W φ q m L B J v.p → v.p.i.length = l →
      Height (r.logRadius 0) (C*tiny l^512) (tensor (I := Fin 1) (supply P)
        (r.field 0 (r.logRadius 0)) (r.logRadius 0)) := by
  obtain ⟨C,hC,h⟩ := mean_height φ m J (show (0:ℝ) < 1/16 by norm_num)
  refine ⟨C*(2*Real.pi)^2,by positivity,?_⟩
  filter_upwards [Record.coupling_rates zero_lt_one,
    eventually_ge_atTop (2*(φ.radius+3)),eventually_ge_atTop (2*Real.pi)] with l hg h₁ h₂
  intro s v r ha hl z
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
  refine hh.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le (corridor_tiny ha.corridor) _) hC).trans_eq ?_
  rw [mul_pow,← pow_mul,← mul_assoc]

theorem mean_seed {D K A κ γ : ℝ} (hK : 0 ≤ K) (hk : 0 < κ)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (L B J : ℝ) (hmv : MovingProbes m) :
    ∀ᶠ l in atTop, ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} (r : Track v),
      AdmissibleRecord W φ q m L B J v.p → v.p.i.length = l → ∀ y, r.logRadius 0 ≤ y →
      r.SlotPrices 1 D K A κ γ y →
      Mean.price (supply P) (r.field 0 (r.logRadius 0)) y ≤ tiny l^506 := by
  obtain ⟨C,hC,h⟩ := initial_transport
  obtain ⟨U,hU,hu⟩ := Mean.clear
  obtain ⟨T,hT,ht⟩ := mean_seed_height W φ m L B J
  filter_upwards [tiny_margins (C*U),ht,Mean.read_small hK hT hk (by decide : 507+5 ≤ 512)
    (by decide)] with l hc hp hs
  intro s v r ho hl y hy hw
  subst l
  have hx : r.logRadius 0 ∈ Icc (r.logRadius 0) (r.logRadius (0+1)) :=
    ⟨le_rfl,r.ordered 0 (Nat.zero_le _)⟩
  have hv := r.mean_valid ho.origin hmv (Nat.zero_le _) hx
  have hh := hs (hv.measured.cont (supply P) (peeling (r.logRadius 0))) (hw.kernel 0 (Nat.zero_le _) _ hx) (hp r ho rfl)
  have he := hu (r.logRadius 0) _ (Mean.first_cont (supply P) (r.logRadius 0) hv.measured)
  refine (h hy hv).trans ((mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left hh hU)) hC).trans ?_)
  rw [← mul_assoc,show 507 = 506+1 from rfl,pow_succ,mul_left_comm]
  exact mul_le_of_le_one_right (pow_nonneg (tiny_pos v.p.i.length_pos).le _) (hc.trans (by norm_num))

end Critical.Shield.Alarm.OffBall.Source.Scan.Track
