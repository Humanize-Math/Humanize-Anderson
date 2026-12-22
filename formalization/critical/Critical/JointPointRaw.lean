import Critical.JointPointOrigin
import Critical.AlarmGaussian

/-! The microscopic alternative uses the original Gaussian field,
including its resampled constant coordinate. Its variance cost is
uniform over the physical corridor. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 420000


namespace Point
open Readout Modes Seed Method

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {r t : ℝ} (ht : 0 < t) (x y : UnitTorus)

def bareField (ω : Space Ω) : UnitTorusOperator :=
  torusMultiplication (rawPotential i.strength i.ε
    (Resampling.field φ (Seed.copy W 0) i ω))

def diagonal (r : ℝ) :=
  diagonalTensorTest (fun _ : Fin 1 => r^6*(1+dist x y/r)^16)
    (fun _ => unitTorusRealHeatBump ht x) (fun _ => unitTorusRealHeatBump ht y)

theorem bare_eval (r : ℝ) :
    eval ht r x y ∘ bareField W φ i =
      raw φ (Seed.copy W 0) i (diagonal ht x y r) := by
  funext ω
  rw [comp_apply,eval,bareField,physicalHeatSmoothedKernel_mul_re,raw,rawTest,
    ← integral_const_mul,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [diagonal,diagonalTensorTest,Fin.sum_univ_one]
  let F := Resampling.field φ (Seed.copy W 0) i ω
  let g := coupling i.strength i.ε
  change r^6*(1+dist x y/r)^16*(unitHeatNoiseTest ht x y z * ((g*(F z).re:ℝ):ℂ).re) =
    g*(r^6*(1+dist x y/r)^16*unitHeatNoiseTest ht x y z*(F z).re)
  rw [Complex.ofReal_re]
  ring

theorem bare_tail :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      (φ : UnitTorusMollifier) (i : Cutoff), i.strength ≤ 2*Real.pi →
      ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ {z : ℝ}, 0 < z →
      ∀ {t : ℝ} (ht : 0 < t), t = r^2/16 → ∀ x y : UnitTorus,
      (supply P).real {ω | z/4 < |eval ht r x y (bareField W φ i ω)|} ≤
        2*Real.exp (-(c*i.length*z^2)) := by
  let α : ℝ := 1/16
  have hα : 0 < α := by norm_num [α]
  obtain ⟨B,hB,h⟩ :=
    exists_normalized_microscopicGaussianPairing_weighted_heatPair_log_mgf_le hα hα
  let K := (2*Real.pi)^2*B/2
  have hK : 0 ≤ K := by unfold K; positivity
  let θ := 1/(16*(1+K))
  have hθ : 0 < θ := by unfold θ; positivity
  refine ⟨θ/16,by positivity,?_⟩
  intro Ω _ P W φ i hi r hr hr' z hz t ht ht' x y
  have ht'' : t = α*r^2 := by rw [ht']; unfold α; ring
  clear ht'
  subst t
  letI : Fact (0 < (1:ℝ)/r) := ⟨one_div_pos.mpr hr⟩
  have hper : 2*Real.sqrt α ≤ 1/r := by
    have hh : Real.sqrt α ≤ 1/2 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num [α]⟩
    exact (show 2*Real.sqrt α ≤ 1 by linarith).trans
      ((le_div_iff₀ hr).mpr (by simpa only [one_mul] using hr'))
  let W₀ := Seed.copy W 0
  let ν := (Seed.product P : Measure (ℕ → Ω))
  let ψ := diagonal ht x y r
  let Y := microscopicGaussianPairing φ W₀ i.ε (coupling i.strength i.ε) ψ
  let e := torusUVDilation 1 r
  have hInt (u : ℝ) : Integrable (fun ω => Real.exp (u*Y ω)) ν :=
    integrable_exp_microscopicGaussianPairing φ W₀ i.positive _ ψ u
  have hm (a : ℝ) : Real.log (mgf Y ν (a*i.length*z)) ≤ (K*a^2)*(i.length*z^2) := by
    have hp := h φ W₀ hr hper i.positive i.small hz
      (show α ∈ Icc α α from ⟨le_rfl,le_rfl⟩) (show α ∈ Icc α α from ⟨le_rfl,le_rfl⟩)
      a i.strength (e.symm x) (e.symm y)
    dsimp only at hp
    rw [physicalWeightedGaussianPoint_diagonal_dilation hr hα x y] at hp
    rw [← div_le_iff₀ (mul_pos i.length_pos (sq_pos_of_pos hz))]
    refine hp.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ i.coupling_pos.le hi 2) (by positivity : 0 ≤ a^2/2)) hB).trans_eq ?_)
    unfold K
    ring
  have hh : IdentDistrib (Resampling.field φ W₀ i) (φ.sample W₀ i.ε) (supply P) ν :=
    ⟨(Resampling.field_measurable φ W₀ i).aemeasurable,(φ.measurable_sample W₀ _).aemeasurable,
      Resampling.field_law φ W₀ i⟩
  have he : IdentDistrib (eval ht r x y ∘ bareField W φ i) Y (supply P) ν := by
    rw [bare_eval]
    exact hh.comp (rawTest_measurable (coupling i.strength i.ε) ψ)
  have he' := congrArg ENNReal.toReal (he.measure_mem_eq
    (s := {a : ℝ | z/4 < |a|}) (measurableSet_lt measurable_const measurable_id.abs))
  refine he'.trans_le ((measureReal_mono (s₂ := {ω | z/8 ≤ |Y ω|}) ?_).trans ?_)
  · intro ω hω
    change z/4 < |Y ω| at hω
    change z/8 ≤ |Y ω|
    linarith only [hω,hz]
  · have hb := measureReal_abs_ge_point_of_two_cgf Y hK i.length_pos hz hInt (hm θ) (hm (-θ))
    exact hb.trans_eq (by change 2*Real.exp (-(θ/16)*(i.length*z^2)) = _; congr 2; ring)

end Point
end Critical.Shield.Alarm
