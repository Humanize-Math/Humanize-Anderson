import Critical.JointCellNoise
import Critical.JointCellStart
import Critical.JointCellEntries

/-! Initial linear entries cost one square root on every moment. -/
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

private theorem linear_power {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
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

theorem initial_linear (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} {c : ℝ}, v.p.Born W φ L B c →
      1 ≤ v.p.i.length → 2*(φ.radius+3) ≤ v.p.i.length →
      v.p.i.strength ≤ 2*Real.pi → |c-1| * v.p.i.ε^2 * Real.sqrt v.p.i.length ≤ H →
      ∀ p : ℕ, 0 < p → Entries (supply P) p (Mass.Force.peeling (start v))
        (Real.exp (start v)) (fun z => -(v.p.pre 0).V z) (C*Arc.Scale.price v.p.i.length p) := by
  have hα : (0:ℝ) < 1/16 := by norm_num
  have hb : (0:ℝ) < 1/3 := by norm_num
  obtain ⟨D,A,hD,hA,h⟩ := linear_tail φ hα
  let C := (1+A*Real.exp 1)*D*(2*Real.pi+H)*loss (1/3)
  have hA' := zero_lt_one.trans_le hA
  have hL : 0 < loss (1/3) := by unfold loss; positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC.le,?_⟩
  intro s v c hc hl hε hs hh p hp
  let i := v.p.i
  let w := Real.exp (start v)
  have hw : 0 < w := Real.exp_pos _
  let ht := mul_pos hα (sq_pos_of_pos hw)
  have he : Entries (supply P) p ht w (fun z => -(v.p.pre 0).V z)
      (C*Arc.Scale.price i.length p) → Entries (supply P) p (Mass.Force.peeling (start v))
        w (fun z => -(v.p.pre 0).V z) (C*Arc.Scale.price i.length p) := by
    intro ht'
    simpa only [show (1:ℝ)/16*w^2 = Mass.radiusTime (start v)/16 by
      unfold w Mass.radiusTime; ring] using ht'
  apply he
  intro x y
  have ha : i.length+1 ≤ 1/i.ε := by
    rw [← Real.exp_log (one_div_pos.mpr i.positive)]
    exact Real.add_one_le_exp _
  have hu : i.ε*(2*(φ.radius+3)) < 1 := by
    rw [mul_comm,← lt_div_iff₀ i.positive]
    linarith only [ha,hε]
  have hw' : w ≤ 1 := (start_small hc).1.trans v.p.i.small.le
  have ht' : 2*(1/16*w^2) ≤ 1 := by
    linarith only [pow_le_one₀ hw.le hw' (n:=2)]
  have hN := i.length_pos
  have h₀ := amplitude hc hs hh
  have h₁ : coupling i.strength i.ε + w^2*|c-1| ≤ (2*Real.pi+H)/Real.sqrt i.length := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,Real.sq_sqrt hN.le]
    exact h₀
  let F (z : Space Ω) := ‖physicalHeatSmoothedKernel ht (-(v.p.pre 0).V z) (x,y)‖
  have hfm : Measurable F := (Arc.meas_kernel (V := fun z => -(v.p.pre 0).V z)
    (fun f => ((v.p.pre 0).meas f).neg) ht x y).norm
  have hxy := Arc.weight_pos hw x y
  let M := D*((2*Real.pi+H)/Real.sqrt i.length)*loss (1/3)*Arc.weight w x y/w^6
  have hm : 0 < M := by unfold M; positivity
  refine (linear_power hfm (fun _ => norm_nonneg _) hm hA ?_ hp).mono (by positivity) ?_
  · intro u hup
    refine le_trans (measure_mono ?_) (h (Seed.copy W 0) (counterterm:=c-1)
      hc.origin.start.hb.le i hu hw (start_small hc).1 ht' x y u hup)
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
  · have hh' := mul_le_mul_of_nonneg_left (Arc.Scale.sqrt_ratio hl p)
      (by positivity : 0 ≤ Arc.weight w x y*C/w^6)
    unfold M C
    unfold C at hh'
    convert hh' using 1 <;> ring

end Critical.Shield.Alarm.OffBall.Source.Boot
