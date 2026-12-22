import Critical.JointOffVelocities
import Critical.AlarmMaskKernelRate
import Critical.AlarmMaskTransfer
import FixedMass.PhysicalSmallThresholdGridApproximation
import FixedMass.PhysicalSmallThresholdRoughNet

/-! Scale-correct spatial modulus at the two heat test points.
Only a uniform kernel bound at half the selected heat time is used. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass
open scoped FixedMass Topology InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 920000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {a A z₁ S T : ℝ}

def KernelCost {t : ℝ} (ht : 0 < t) (w A b : ℝ) (V : UnitTorusOperator) : Prop :=
  ∀ x y, w^6*‖physicalHeatSmoothedKernel ht V (x,y)‖ ≤ A*edge b w x y

def Smooth {t : ℝ} (ht : 0 < t) (w D : ℝ) (V : UnitTorusOperator) : Prop :=
  ∀ x y x' y' : UnitTorus, dist x x' ≤ w → dist y y' ≤ w →
    let Q := physicalHeatSmoothedKernel ht V
    w^6 * ‖Q (x',y')-Q (x,y)‖ ≤ D*(dist x x'/w+dist y y'/w)

theorem kernel_cost (q : Seed.Plan β) (ha : 0 < a) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup} {L B : ℝ}
      {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
      (r : v.Retained), v.p.Origin W φ L B → ∀ {j}, j ≤ r.k →
      ∀ {x : ℝ}, x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      Real.exp x ≤ 1 → 2*Real.pi*Real.exp x ≤ 1 → ∀ {t : ℝ} (ht : 0 < t),
      t = a*(Real.exp x)^2 → 4*t ≤ 1 → ∀ z, KernelCost ht (Real.exp x) C γ (r.field j x z) := by
  obtain ⟨C,γ,hc,hγ,h⟩ := Mass.kernel_exponential ha (mul_pos (by norm_num : (0:ℝ) < 10)
    q.setup.pos) (by unfold heatCost; positivity : 0 ≤ heatCost)
  refine ⟨C,γ,hc,hγ,?_⟩
  intro Ω _ P W φ m L B scope v r ho j hj x hx hw hπ t ht he htime z u y
  let p := r.medium ho hj hx z
  have hp : p.effective = r.field j x z := (r.medium_eq ho hj hx z).2
  have he' : Decay.Prepared p.U (Real.exp x) heatCost := by
    rw [show p.U = _ from (r.medium_eq ho hj hx z).1]
    exact ho.prepared ((hj.trans r.prior).trans_lt v.inside) z (Real.exp_pos _) (interval m r hj hx).1
  obtain ⟨G,hG,hd,ha⟩ := ho.represent 0
  have he'' {d : Kinetic} {a : RealAxis.HeatSymbol}
      (p : Medium a d ((Real.exp x)^2) (10*q.setup.δ))
      (hd : d = matrixKinetic G hG) (ha : a = matrixHeat G hG)
      (hu : Decay.Prepared p.U (Real.exp x) heatCost) :
      ‖physicalHeatSmoothedKernel ht p.effective (u,y)‖ ≤ C/(Real.exp x)^6*edge γ (Real.exp x) u y := by
    subst d a
    exact h (Real.exp_pos _) hw hπ ht he htime hG p hu _ _
  rw [← hp]
  exact (mul_le_mul_of_nonneg_left (he'' p hd ha he') (by positivity)).trans_eq (by field_simp)

theorem modulus (hA : 0 ≤ A) : ∃ D : ℝ, 0 ≤ D ∧ ∀ (x : ℝ), Real.exp x ≤ 1 →
    ∀ {b : ℝ}, 0 < b → ∀ V, KernelCost (half_pos (Force.eighth x)) (Real.exp x) A b V →
      Smooth (Force.eighth x) (Real.exp x) D V := by
  obtain ⟨C,hC,hHeat⟩ := exists_integral_abs_unitTorusHeat_firstDifference_le
    (by norm_num : (0:ℝ) < 1/16)
  refine ⟨A*C,by positivity,?_⟩
  intro x hw b hb V hk u v u' v' hu hv Q
  let w := Real.exp x
  have hw' : 0 < w := Real.exp_pos x
  have hs : 0 < 1/16*w^2 := by positivity
  have he : 1/16*w^2 = radiusTime x/8/2 := by unfold w radiusTime; ring
  have h₀ (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (he : s = t) :
      physicalHeatSmoothedKernel hs V = physicalHeatSmoothedKernel ht V := by subst t; rfl
  have hbase (u v) : ‖physicalHeatSmoothedKernel hs V (u,v)‖ ≤ A/w^6 := by
    rw [h₀ _ _ hs _ he,le_div_iff₀ (by positivity),mul_comm]
    exact (hk u v).trans (mul_le_of_le_one_right hA (edge_le_one hb hw' _ _))
  have hl := norm_physicalHeatSmoothedKernel_sub_le_L1_probes hs hs V u v u' v'
    (by positivity) hbase
  rw [h₀ _ _ (add_pos hs hs) (Force.eighth x) (by rw [he]; ring)] at hl
  letI : Fact (0 < (1:ℝ)/w) := ⟨by positivity⟩
  have hL : 2*Real.sqrt (4*(1/16)) ≤ 1/w := by
    refine le_trans ?_ ((le_div_iff₀ hw').mpr (by rw [one_mul]; exact hw) : (1:ℝ) ≤ 1/w)
    have h := Real.sqrt_le_iff.mpr (show 0 ≤ (1:ℝ)/2 ∧ 4*(1/16) ≤ (1/2:ℝ)^2 by norm_num)
    linarith only [h]
  have hUL := add_le_add (hHeat hw' hL u u' hu) (hHeat hw' hL v v' hv)
  refine (mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_left hUL
    (by positivity))) (by positivity : 0 ≤ w^6)).trans_eq ?_
  change w^6*(A/w^6*(C*(dist u u'/w)+C*(dist v v'/w))) = A*C*(dist u u'/w+dist v v'/w)
  field_simp
  ring

end Critical.Shield.Alarm.OffBall.Source
