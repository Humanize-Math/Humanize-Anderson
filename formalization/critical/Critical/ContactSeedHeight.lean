import Critical.ContactSeedBound

/-! The exact extra coupling at arity n supplies the microscopic
height with a fixed constant for all sufficiently large records. -/
noncomputable section
namespace Critical.Shield.Method
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
set_option maxRecDepth 3600

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier)
  {β N K B L : ℝ} (q : Plan β) (m : Method q.setup)
  (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
  (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)

open Alarm Topology


variable {W φ q m} {J : ℝ} {a : Course (Space Ω) m}
  {scope : Course (Space Ω) m → Prop} {v : ℕ → Visit (law P : Measure (Space Ω)) scope}
  {rates : Contact.Rates} {e : TailRange}

open Alarm.Mass Alarm.Mass.Force Set
open OffBall.Source.Scan

open OffBall.Source.Boot

theorem seed_power (C : ℝ) (hC : 0 ≤ C) (n : ℕ) :
    ∀ᶠ N in atTop, ∀ {i}, Record.Corridor N i →
      C*(coupling i.strength i.ε)^(n+1) ≤ tiny N^(255*(n+1)) := by
  filter_upwards [tiny_margins (C*(2*Real.pi)^(n+1)),eventually_ge_atTop (1:ℝ)] with N hm hn
  intro i hi
  have hp := tiny_pos (zero_lt_one.trans_le hn)
  have hg : 0 < coupling i.strength i.ε := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg.le (corridor_tiny hi) _) hC).trans ?_
  rw [mul_pow,← pow_mul,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le (tiny_small hn)
    (show 1+255*(n+1) ≤ 256*(n+1) by omega)) (by positivity)).trans ?_
  rw [pow_add (tiny N) 1,pow_one,← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (hm.trans (by norm_num))

variable {b : Visit (law P : Measure (Space Ω)) scope}

theorem seed_identity (ho : b.p.Origin W φ L B) (r : b.Retained) {n : ℕ}
    (z : Ends (Fin n)) :
    let ht := mul_pos (show (0:ℝ) < 1/16 by norm_num) (sq_pos_of_pos (Real.exp_pos (start b)))
    tensor (law P : Measure (Space Ω)) (r.field 0 (r.logRadius 0)) (r.logRadius 0) z =
      uvOrderedCumulant (supply P) (fun j => startEntry ht b (z (j,false),z (j,true))) := by
  intro ht
  have he : r.logRadius 0 = start b := by rw [Visit.Retained.logRadius,if_pos (Nat.zero_le _)]; rfl
  have hx : start b ∈ Icc (r.logRadius 0) (r.logRadius (0+1)) := by
    rw [← he]
    exact left_mem_Icc.mpr (r.ordered _ (Nat.zero_le _))
  rw [he,← retained_field ho r (Nat.zero_le _) hx,track_field (full b) ho (Nat.zero_le _) (start_region b)]
  have hid {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (h : t = s) (U : UnitTorusOperator) (z) :
      physicalHeatSmoothedKernel ht U z = physicalHeatSmoothedKernel hs U z := by subst s; rfl
  unfold tensor physicalHeatCumulant startEntry
  simp_rw [hid (peeling (start b)) ht (by unfold radiusTime; ring)]
  rfl

theorem seed_height {n : ℕ} (hn : 3 ≤ n) (hb : 0 < B)
    (hl : Tendsto (length v) atTop atTop)
    (ha : ∀ k, AdmissibleRecord W φ q m L B J (v k).p) :
    ∀ᶠ k in atTop, ∀ r : (v k).Retained, r.SeedHeight n 1 := by
  have hα : (0:ℝ) < 1/16 := by norm_num
  obtain ⟨C,hC,h⟩ := start_bound φ m J hα hb hn
  filter_upwards [hl.eventually (seed_power C hC n),
    hl.eventually (Record.coupling_rates zero_lt_one),
    hl.eventually_ge_atTop (2*(φ.radius+3)),hl.eventually_ge_atTop (2*Real.pi)]
    with k hk hg h₁ h₂
  intro r z
  let i := (v k).p.i
  obtain ⟨c,hc,hm⟩ := (ha k).born
  have he : i.length+1 ≤ 1/i.ε := by
    rw [← Real.exp_log (one_div_pos.mpr i.positive)]
    exact Real.add_one_le_exp _
  have hclear : i.ε*(2*(φ.radius+3)) < 1 := by
    rw [mul_comm,← lt_div_iff₀ i.positive]
    change 2*(φ.radius+3) ≤ i.length at h₁
    linarith only [he,h₁]
  have hw := (start_small hc).1
  have hπ : 2*Real.pi*Real.exp (start (v k)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ 2*Real.pi)).trans ?_
    change 2*Real.pi ≤ i.length at h₂
    exact (le_div_iff₀ i.positive).mp (by linarith only [he,h₂])
  have ht : 2*(1/16*(Real.exp (start (v k)))^2) ≤ 1 := by
    linarith only [pow_le_one₀ (Real.exp_pos _).le (hw.trans i.small.le) (n := 2)]
  have hr : r.logRadius 0 = start (v k) := by
    rw [Visit.Retained.logRadius,if_pos (Nat.zero_le _)]
    rfl
  rw [seed_identity hc.origin,one_mul,hr]
  exact (h W (v k) hc hclear hπ ht (hg _ (ha k).corridor).2.1 hm
    (fun j => (z (j,false),z (j,true)))).trans
      (div_le_div_of_nonneg_right (hk (ha k).corridor) (by positivity))

end Critical.Shield.Method
