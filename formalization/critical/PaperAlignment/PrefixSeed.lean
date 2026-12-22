import PaperAlignment.PrefixBand
import PaperAlignment.PrefixRange
import PaperAlignment.PrefixRadial
import Critical.JointCellLinearPrice

/-! Initial data at any heat time in [σw²,w²/16]. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Decay
open scoped FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

open Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {p : Course (Space Ω) m}

local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2


open Arc

private theorem thermal_power {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {F : Z → ℝ} (hf : Measurable F) (hu : ∀ z, 0 ≤ F z) {M A : ℝ} (hd : 0 < M) (ha : 1 ≤ A)
    (h : ∀ u ≥ 1, μ {ω | M * u < F ω} ≤ ENNReal.ofReal (A*Real.exp (-(u^2))))
    {n : ℕ} (hn : 0 < n) :
    Moment μ n F ((1+A*Real.exp 1)*M*Real.sqrt n) := by
  have ht := eLpNorm_le_of_gaussian_envelope_tail μ hf hu hd ha h hn
  have hmem : MemLp F n μ := ⟨hf.aestronglyMeasurable,ht.trans_lt ENNReal.ofReal_lt_top⟩
  have hi : Integrable (fun ω => |F ω|^n) μ := by
    simpa only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs] using
      hmem.integrable_norm_rpow (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top _)
  have := zero_lt_one.trans_le ha
  refine ⟨hi,(eLpNorm_nonneg_nat_le_iff μ (fun ω => abs_nonneg (F ω))
    (by positivity) hn hi).1 ?_⟩
  simpa only [← Real.norm_eq_abs,eLpNorm_norm] using ht

variable (W φ m L B)

theorem initial_heat {σ : ℝ} (hσ : 0 < σ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} {c : ℝ}, v.p.Born W φ L B c →
      2*(φ.radius+3) ≤ v.p.i.length →
      v.p.i.strength ≤ 2*Real.pi → |c-1| * v.p.i.ε^2 * Real.sqrt v.p.i.length ≤ H →
      let w := Real.exp (start v)
      ∀ {t : ℝ} (ht : 0 < t), σ*w^2 ≤ t → t ≤ w^2/16 →
      ∀ p : ℕ, 0 < p → Entries (supply P) p ht w
        (fun z => -(v.p.pre 0).V z) (C*(Real.sqrt p/Real.sqrt v.p.i.length)) := by
  have hα : (0:ℝ) < 1/16 := by norm_num
  have hb : (0:ℝ) < 1/3 := by norm_num
  obtain ⟨D,A,hD,hA,h⟩ := linear_tail φ hα
  let C := (1+A*Real.exp 1)*D*(2*Real.pi+H)*loss (1/3)
  have hA' := zero_lt_one.trans_le hA
  have hL : 0 < loss (1/3) := by unfold loss; positivity
  have hC : 0 < C := by unfold C; positivity
  let b := 4*Real.sqrt σ
  have hb' : 0 < b := by unfold b; positivity
  refine ⟨C/b^6,by positivity,?_⟩
  intro s v c hc hε hs hh W' t ht₀ hlo hup p hp
  let i := v.p.i
  let w := 4*Real.sqrt t
  have hw : 0 < w := by unfold w; positivity
  have hr : 0 < W' := Real.exp_pos _
  have hl : b*W' ≤ w := by
    unfold b w
    have h := Real.sqrt_le_sqrt hlo
    rw [Real.sqrt_mul hσ.le,Real.sqrt_sq hr.le] at h
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have he : 1/16*w^2 = t := by unfold w; rw [mul_pow,Real.sq_sqrt ht₀.le]; ring
  have huw : w ≤ W' := le_of_sq_le_sq (by linarith only [he,hup]) hr.le
  let ht := mul_pos hα (sq_pos_of_pos hw)
  have hsc : Entries (supply P) p ht w (fun z => -(v.p.pre 0).V z)
      (C*(Real.sqrt p/Real.sqrt i.length)) → Entries (supply P) p ht₀ W'
      (fun z => -(v.p.pre 0).V z) ((C/b^6)*(Real.sqrt p/Real.sqrt i.length)) := by
    intro h
    have hh : Entries (supply P) p ht₀ w (fun z => -(v.p.pre 0).V z)
        (C*(Real.sqrt p/Real.sqrt i.length)) := by simpa only [he] using h
    intro x y
    have hx := Arc.weight_pos hw x y
    have hy := Arc.weight_pos hr x y
    have hi := i.length_pos
    refine (hh x y).mono (by positivity) (mul_le_mul (Arc.weight_mono hw huw x y)
      ?_ (by positivity) hy.le)
    rw [div_mul_eq_mul_div,div_div,← mul_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hl 6)
  apply hsc
  intro x y
  have ha : i.length+1 ≤ 1/i.ε := by
    rw [← Real.exp_log (one_div_pos.mpr i.positive)]
    exact Real.add_one_le_exp _
  have hu : i.ε*(2*(φ.radius+3)) < 1 := by
    rw [mul_comm,← lt_div_iff₀ i.positive]
    linarith only [ha,hε]
  have hw' : w ≤ 1 := huw.trans ((start_small hc).1.trans v.p.i.small.le)
  have ht' : 2*(1/16*w^2) ≤ 1 := by
    linarith only [pow_le_one₀ hw.le hw' (n:=2)]
  have hN := i.length_pos
  have h₀ := amplitude hc hs hh
  have h₁ : coupling i.strength i.ε + w^2*|c-1| ≤ (2*Real.pi+H)/Real.sqrt i.length := by
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hw.le huw 2) (abs_nonneg _))) ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,Real.sq_sqrt hN.le]
    exact h₀
  let F (z : Space Ω) := ‖physicalHeatSmoothedKernel ht (-(v.p.pre 0).V z) (x,y)‖
  have hfm : Measurable F := (Arc.meas_kernel (V := fun z => -(v.p.pre 0).V z)
    (fun f => ((v.p.pre 0).meas f).neg) ht x y).norm
  have hxy := Arc.weight_pos hw x y
  let M := D*((2*Real.pi+H)/Real.sqrt i.length)*loss (1/3)*Arc.weight w x y/w^6
  have hm : 0 < M := by unfold M; positivity
  refine (thermal_power hfm (fun _ => norm_nonneg _) hm hA ?_ hp).mono (by positivity) ?_
  · intro u hup
    refine le_trans (measure_mono ?_) (h (Seed.copy W 0) (counterterm:=c-1)
      hc.origin.start.hb.le i hu hw (huw.trans (start_small hc).1) ht' x y u hup)
    intro z hz
    have hs' : M*u < F z := hz
    have ha' := (mul_le_mul_of_nonneg_left h₁ hD.le)
    have hu' := zero_lt_one.trans_le hup
    have he := mul_le_mul (mul_le_mul_of_nonneg_right ha' hu'.le)
      (edge_polynomial hb hw x y) (Real.exp_nonneg _) (by positivity)
    rw [Set.mem_setOf,← neg_mul]
    apply lt_of_le_of_lt he
    have hgt := mul_lt_mul_of_pos_left hs' (pow_pos hw 6)
    unfold F M at hgt
    rw [(multiplier hc z).2,neg_neg] at hgt
    exact lt_of_eq_of_lt (by unfold Arc.weight; field_simp; ring) hgt
  · exact le_of_eq (by unfold M C; ring)

theorem thermal_price_point {σ : ℝ} (hσ : 0 < σ) (hmv : MovingProbes m) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} {c : ℝ}, v.p.Born W φ L B c →
      1 ≤ v.p.i.length → 2*Real.pi ≤ v.p.i.length → 2*(φ.radius+3) ≤ v.p.i.length →
      v.p.i.strength ≤ 2*Real.pi → |c-1| * v.p.i.ε^2 * Real.sqrt v.p.i.length ≤ H →
      ThermalPrice (supply P) (first v) (Real.exp (start v)) v.p.i.length C σ := by
  have hδ := mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos
  obtain ⟨κ,hκ⟩ := Mass.slope hδ
  obtain ⟨C,hC,h⟩ := thermal_moments φ hσ hδ hκ.1
    (by positivity : 0 < (2*Real.pi+H)^2)
  refine ⟨C,hC,?_⟩
  intro s v c hc hl hπ hε hs hh t ht hlo hup
  let i := v.p.i
  have ha : i.length+1 ≤ 1/i.ε := by
    rw [← Real.exp_log (one_div_pos.mpr i.positive)]
    exact Real.add_one_le_exp _
  have hu : i.ε*(2*(φ.radius+3)) < 1 := by
    rw [mul_comm,← lt_div_iff₀ i.positive]
    linarith only [ha,hε]
  have hπ' : 2*Real.pi*Real.exp (start v) ≤ 1 := by
    have hu : 2*Real.pi*i.ε ≤ 1 := (le_div_iff₀ i.positive).mp (by linarith only [ha,hπ])
    exact (mul_le_mul_of_nonneg_left (start_small hc).1 (by positivity)).trans hu
  have hw := Real.exp_pos (start v)
  have hw' := (start_small hc).1.trans v.p.i.small.le
  have ht' : 2*t ≤ 1 := by
    linarith only [pow_le_one₀ hw.le hw' (n:=2),hup]
  let p := (full v).medium hc.origin (Nat.zero_le _) (start_region v)
  have hm : Measurable (joint (raw ht ∘ first v)) :=
    Complex.continuous_re.measurable.comp
      (measurable_physicalHeatKernelField ht _ (first_measurable hc hmv))
  refine h (Seed.copy W 0) hc.origin.start.hb.le v.p.i hu hl (amplitude hc hs hh)
    hw (start_small hc).1 ht ht' hlo hup p (transfer hc.origin hκ hw' hπ') measurable_id hm ?_ 0
  intro z
  simp only [Function.comp_apply,id_eq,first_eq hc z,clampedScreeningInitial_operator_eq]
  rfl

end Critical.Shield.Alarm.OffBall.Source.Boot
