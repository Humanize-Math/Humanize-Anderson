import Critical.ContactSeedNoise

/-! The inverse term at the microscopic end is quadratic in the
coupling for every admissible symmetric reference matrix. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Boot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Scan
open scoped FixedMass Topology InnerProductSpace ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 470000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {c H D κ : ℝ} {n : ℕ}

local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

variable {α J : ℝ} {W φ}

theorem first_meas (h : v.p.Origin W φ L B) {t : ℝ} (ht : 0 < t)
    (u : UnitTorus × UnitTorus) :
    Measurable fun z => physicalHeatSmoothedKernel ht (first v z) u :=
  measurable_kernelPair (fun f => ((full v).measurable_field h.regular
    (Nat.zero_le _) (start_region v) f).add ((v.p.pre 0).meas f))
    (physicalHeatVector ht u.1) (physicalHeatVector ht u.2)

theorem quad_bound (φ : UnitTorusMollifier) (m : Method q.setup) (J : ℝ) (hα : 0 < α)
    (hn : 0 < n) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      {scope : Course (Space Ω) m → Prop} (v : Visit (law P : Measure (Space Ω)) scope)
      {L B c : ℝ}, v.p.Born W φ L B c →
      let i := v.p.i
      let g := coupling i.strength i.ε
      let r := Real.exp (start v)
      let ht := mul_pos hα (sq_pos_of_pos (Real.exp_pos (start v)))
      i.ε * (2*(φ.radius+3)) < 1 → 2*Real.pi*r ≤ 1 → 2*(α*r^2) ≤ 1 →
      g ≤ 1 → |c-1| < J*g^2/i.ε^2 → ∀ u,
      eLpNorm (fun z => physicalHeatSmoothedKernel ht (first v z) u) n (supply P) ≤
        ENNReal.ofReal (Q*r⁻¹^6*g^2) := by
  have hd := mul_pos (show (0:ℝ) < 10 by norm_num) q.setup.pos
  obtain ⟨κ,hκ⟩ := Mass.slope hd
  obtain ⟨D,A,hD,hA,h⟩ := quadratic_tail φ hd hα hκ.1
  let C := (1+A*Real.exp 1)^2 * D * (1+|J|)^2 * (2*n)
  refine ⟨C,by unfold C; positivity,?_⟩
  rintro Ω _ P W s v L B c hc i g r ht hclear hπ ht' hg' hm ⟨x,y⟩
  have hr : 0 < r := Real.exp_pos _
  have hg : 0 < g := div_pos i.coupling_pos (Real.sqrt_pos.mpr i.length_pos)
  have he := (start_small hc).1
  have hu : r ≤ 1 := he.trans i.small.le
  let p := (full v).medium hc.origin (Nat.zero_le _) (start_region v)
  have ha : g+r^2*|c-1| ≤ (1+|J|)*g := by
    have hh := (lt_div_iff₀ (sq_pos_of_pos i.positive)).mp hm
    have hb : r^2*|c-1| ≤ |c-1| * i.ε^2 := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le he 2) (abs_nonneg _)
    rw [add_mul,one_mul]
    exact add_le_add le_rfl (hb.trans (hh.le.trans (mul_le_mul (le_abs_self _)
      (by rw [sq]; exact mul_le_of_le_one_right hg.le hg') (sq_nonneg _) (abs_nonneg _))))
  let M := D*(1+|J|)^2*r⁻¹^6*g^2
  have hM : 0 < M := by unfold M; positivity
  refine (eLpNorm_le_of_square_envelope_tail (supply P) (first_meas hc.origin ht (x,y))
    (Real.sqrt_pos.mpr hM) hA ?_ hn).trans_eq ?_
  · intro u hu'
    refine (measure_mono ?_).trans (h (Seed.copy W 0) (counterterm := c-1)
      hc.origin.start.hb.le i hclear hr he ht' p (transfer hc.origin hκ hu hπ) x y u hu')
    intro z hz
    change (Real.sqrt M)^2*u^2 < ‖physicalHeatSmoothedKernel ht (first v z) (x,y)‖ at hz
    rw [Real.sq_sqrt hM.le,first_eq hc z] at hz
    dsimp only
    rw [Set.mem_setOf,clampedScreeningInitial_operator_eq]
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hz (pow_pos hr 6))
    have h₀ : Real.exp (-((2*κ/3)*(dist x y/r))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg
        (div_nonneg (mul_nonneg (by norm_num) hκ.1.le) (by norm_num)) (div_nonneg dist_nonneg hr.le)))
    refine (mul_le_of_le_one_right (by positivity) h₀).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) ha 2) hD.le) (sq_nonneg u)).trans_eq ?_)
    unfold M
    rw [inv_pow]
    field_simp
    ring
  · rw [Real.sq_sqrt hM.le]
    congr 1
    unfold C M
    ring

end Critical.Shield.Alarm.OffBall.Source.Boot
