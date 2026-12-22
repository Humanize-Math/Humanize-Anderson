import Critical.JointPointRaw
import Critical.SpatialRestartModerateDiagonal
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance moderateRawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 660000


namespace Point

variable {L C H M A D r s t t' ρ : ℝ} {Z : Type} [MeasurableSpace Z]
  {μ : Measure Z} [IsProbabilityMeasure μ] {V : Z → UnitTorusOperator}


open Readout Modes Seed Method

theorem weighted_log_mgf
    {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) (hu : 16*T = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {r ε z s t : ℝ} [Fact (0 < (1 : ℝ)/r)], 0 < r → 2*Real.sqrt T ≤ 1/r →
      0 < ε → ε < 1 → 0 < z → ∀ (hs : s ∈ Icc τ T) (ht : t ∈ Icc τ T)
      (θ strength : ℝ) (x y : PAMTorus (1/r)),
      let a (_ : Fin 1) := (1+dist x y)^16
      let f (_ : Fin 1) := coarsePeriodicGaussianTest (hτ.trans_le hs.1) x
      let k (_ : Fin 1) := coarsePeriodicGaussianTest (hτ.trans_le ht.1) y
      let ψ := diagonalTensorTest (fun j ↦ r⁻¹^2*a j)
        (fun j ↦ unitCoarseDilatedTest (f j)) (fun j ↦ unitCoarseDilatedTest (k j))
      let Z := microscopicGaussianPairing φ W ε (coupling strength ε) ψ
      let L := logCutoff ε
      Real.log (mgf Z P (θ*L*z)) / (L*z^2) ≤ θ^2/2*strength^2*(B*Real.exp (-(dist x y))) := by
  obtain ⟨B,hB,hW⟩ := exists_coarsePeriodic_heatPair_diagonal_sq_gaussian_le hτ hT
  refine ⟨B*Real.exp 300,by positivity,?_⟩
  intro Ω _ P _ φ W r ε z s t _ hr hL hε hε₁ hz hs ht θ strength x y a f k ψ Z L
  have h := normalized_microscopicGaussianPairing_dilated_tensor_log_mgf_le φ W hr hε hε₁ hz θ strength a f k
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simp only [Fin.sum_univ_one,a,f,k,coarsePeriodicGaussianTest,ContinuousMap.coe_mk]
  have hEq (u : PAMTorus (1/r)) :
      ((1+dist x y)^16*compactTorusHeat4 (1/r) s (u-x)*compactTorusHeat4 (1/r) t (u-y))^2 =
        (1+dist x y)^32*(compactTorusHeat4 (1/r) s (u-x)*compactTorusHeat4 (1/r) t (u-y))^2 := by
    rw [mul_pow,mul_pow,← pow_mul]
    norm_num
    ring
  simp_rw [hEq]
  rw [integral_const_mul]
  have hb : (1+dist x y)^32 ≤ (Real.exp (dist x y))^32 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [Real.add_one_le_exp (dist x y)]) _
  refine (mul_le_mul_of_nonneg_left (hW hL hs ht x y) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right hb (by positivity)).trans ?_
  rw [← Real.exp_nat_mul,mul_left_comm,mul_assoc B (Real.exp 300),← Real.exp_add,← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
  rw [hu,div_one]
  push_cast
  nlinarith only [sq_nonneg (dist x y-33/2)]

theorem moderate_bare :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      (φ : UnitTorusMollifier) (i : Cutoff), i.strength ≤ 2*Real.pi →
      ∀ {r : ℝ}, 0 < r → r ≤ 1 → ∀ {z : ℝ}, 0 < z →
      ∀ {t : ℝ} (ht : 0 < t), t = r^2/16 → ∀ x y : UnitTorus,
      ∀ {R : ℝ}, 1 ≤ R → R ≤ Real.exp (dist x y/r) →
      (supply P).real {ω | z/4 < |eval ht r x y (bareField W φ i ω)|} ≤
        2*Real.exp (-(c*(i.length*R)*z^2)) := by
  let α : ℝ := 1/16
  have hα : 0 < α := by norm_num [α]
  obtain ⟨B,hB,h⟩ :=
    weighted_log_mgf hα hα (by norm_num [α])
  let K := (2*Real.pi)^2*B/2
  have hK : 0 ≤ K := by unfold K; positivity
  let θ := 1/(16*(1+K))
  have hθ : 0 < θ := by unfold θ; positivity
  refine ⟨θ/16,by positivity,?_⟩
  intro Ω _ P W φ i hi r hr hr' z hz t ht ht' x y R hR hrD
  have hR' := zero_lt_one.trans_le hR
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
  have hm (a : ℝ) : Real.log (mgf Y ν (a*(i.length*R)*z)) ≤ (K*a^2)*((i.length*R)*z^2) := by
    have hp := h φ W₀ hr hper i.positive i.small hz
      (show α ∈ Icc α α from ⟨le_rfl,le_rfl⟩) (show α ∈ Icc α α from ⟨le_rfl,le_rfl⟩)
      (a*R) i.strength (e.symm x) (e.symm y)
    dsimp only at hp
    rw [physicalWeightedGaussianPoint_diagonal_dilation hr hα x y] at hp
    have he : dist (e.symm x) (e.symm y) = dist x y/r := by
      have hh := torusUVDilation_dist (L:=1) hr (e.symm x) (e.symm y)
      change dist (e (e.symm x)) (e (e.symm y)) = r * _ at hh
      rw [e.apply_symm_apply,e.apply_symm_apply] at hh
      rw [hh,mul_div_cancel_left₀ _ hr.ne']
    have hv : Real.exp (-dist (e.symm x) (e.symm y)) ≤ 1/R := by
      rw [he,Real.exp_neg,← one_div]
      exact div_le_div_of_nonneg_left zero_le_one hR' hrD
    have hh := (mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ i.coupling_pos.le hi 2) (by positivity : 0 ≤ (a*R)^2/2))
      (mul_le_mul_of_nonneg_left hv hB) (by positivity) (by positivity))
    rw [show a*(i.length*R)*z = a*R*i.length*z by ring]
    rw [show i.length*R*z^2 = R*(i.length*z^2) by ring, ← mul_assoc (K*a^2),
      ← div_le_iff₀ (mul_pos i.length_pos (sq_pos_of_pos hz))]
    refine hp.trans (hh.trans_eq ?_)
    unfold K
    have hL := i.length_pos
    field_simp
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
  · have hb := measureReal_abs_ge_point_of_two_cgf Y hK (mul_pos i.length_pos hR') hz hInt (hm θ) (hm (-θ))
    exact hb.trans_eq (by change 2*Real.exp (-(θ/16)*((i.length*R)*z^2)) = _; congr 2; ring)

end Point
end Critical.Shield.Alarm
