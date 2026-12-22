import Critical.AlarmFluxProbe
import Critical.JointScanBoot

/-! The free marked kernel is deterministic. Subtracting it leaves
the centered probe unchanged and makes the microscopic scale small. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


open Collar Scan
variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {j : ℕ} {x : ℝ}


theorem unit_local {α : ℝ} (hα : 0 < α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {w : ℝ} (hw : 0 < w), w ≤ 1 → 2*(α*w^2) ≤ 1 →
      Local (fun _ : Tape 0 => (w^2)⁻¹ • raw (mul_pos hα (sq_pos_of_pos hw)) 1) w B (2/3) := by
  obtain ⟨B,hB,hBase⟩ := exists_norm_weighted_restricted_physicalHeatVector_le hα
    (by norm_num : (0:ℝ) ≤ 1)
  refine ⟨B^2,sq_nonneg _,?_⟩
  intro w hw hu ht
  let ht' := mul_pos hα (sq_pos_of_pos hw)
  let W (u : UnitTorus) := torusMultiplication (unitTorusExponentialWeight
    (screeningDistanceWeight u w 1))
  let F (u : UnitTorus) := physicalHeatVector ht' u
  have hW (u : UnitTorus) : ‖W u (F u)‖ ≤ B * w⁻¹ ^ 2 := by
    simpa only [F,restrictedTorusL2_univ] using hBase hw hu ht u univ MeasurableSet.univ
  constructor
  · intro _ x y
    have hr := norm_inner_radial_weight_le hw hu zero_le_one x y (F x) (F y)
    change |(w^2)⁻¹ * (⟪F x,F y⟫_ℂ).re| ≤ _
    rw [abs_mul,abs_of_pos (by positivity : 0 < (w^2)⁻¹)]
    have he := hr.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hW x) (Real.exp_nonneg _))
      (hW y) (norm_nonneg _) (by positivity))
    refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans he) (by positivity)).trans_eq ?_
    rw [show -(1/w)*(2*dist x y/3) = -(2/3)*(dist x y/w) by ring]
    field_simp
    ring
  intro R hr z u v he x y hx hy
  rw [sub_self,abs_zero]
  positivity

def defect (v : Visit (law P : Measure (Space Ω)) scope) (z : Space Ω) : Test :=
  let x := Boot.start v
  (radiusTime x)⁻¹ • raw (Force.eighth x) (J (full v) 0 x z - 1)

theorem defect_probe (ho : v.p.Origin W φ L B) {R T : ℝ} (d : Scan.Probe R T)
    (hx : Boot.start v ≤ d.stop) :
    let x := Boot.start v
    (fun z => (Real.exp x/R)^2 * observed (supply P) id (defect v)
      (d.test (radiusTime x/8)) z) = reading (full v) d 0 x := by
  intro x
  obtain ⟨⟨u⟩,_,_⟩ := path_moments (full v) d ho (Nat.zero_le _) (Set.Subset.refl _)
  have he := placed d (supply P) hx (fun z => J (full v) 0 x z - 1)
  refine he.trans ?_
  funext z
  simp only [reading,centeredKernelStatistic,map_sub]
  rw [integral_sub (u.int (Boot.start_region v)) (integrable_const _),
    integral_const,measureReal_def,measure_univ,ENNReal.toReal_one,one_smul]
  unfold x
  ring

theorem defect_data {c : ℝ} (h : v.p.Born W φ L B c) (z : Space Ω) :
    let p := (full v).medium h.origin (Nat.zero_le _) (Boot.start_region v) z
    let x := Boot.start v
    p.U = -initialEffectivePotential B v.p.i.strength v.p.i.ε (c-1)
      (Resampling.field φ (Seed.copy W 0) v.p.i z) ∧
    defect v z = ((Real.exp x)^2)⁻¹ • raw (Force.eighth x) (product p-1) := by
  intro p x
  have hp := ((full v).medium_eq h.origin (Nat.zero_le _) (Boot.start_region v) z).1
  refine ⟨hp.trans (Boot.multiplier h z).2,?_⟩
  have he : J (full v) 0 x z = product p := by
    let s := Classical.choice ((full v).exists_field h.origin.regular (Nat.zero_le _) (Boot.start_region v) z)
    let R := p.step.R
    have hR : s.R = R := by
      apply s.eqn.unique
      have hh : IsDomainInverse (Local.op v.p.a ((v.p.pre 0).ref.D +
          p.U.toLinearMap.comp UnitTorusDomain.subtype) (radiusTime x)) R := p.step.eqn
      change p.U = (v.p.pre 0).V z at hp
      rw [hp] at hh
      exact hh
    rw [J_eq (full v) h.origin s,hR]
    change _ = (1-p.U*R)*(1-R*p.U)
    rw [show p.U = _ from hp]
  change (radiusTime x)⁻¹ • raw (Force.eighth x) (J (full v) 0 x z - 1) = _
  rw [he]
  rfl

end Critical.Shield.Alarm.OffBall.Source.Mark

