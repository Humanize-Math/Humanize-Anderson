import Critical.ContactEighthVisit
import Critical.JointScanJumps
import Critical.JointCellIntegration
import Critical.AlarmMaskKernelRate

/-! Uniform deterministic bounds for the right endpoint, using
the heat time of the left endpoint. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Arc
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Method Set Mass Function
open scoped FixedMass Topology InnerProductSpace ENNReal NNReal
local instance arcFieldsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 960000


open Scan Decay

theorem kernel_range {α β δ B : ℝ} (ha : 0 < α) (hd : 0 < δ) (hb : 0 ≤ B) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {t : ℝ} (ht : 0 < t), α*w^2 ≤ t → t ≤ β*w^2 → 4*t ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8))
        (p : Medium (matrixHeat G hG) (matrixKinetic G hG) (w^2) δ),
      Decay.Prepared p.U w B → ∀ (x y : UnitTorus),
        ‖physicalHeatSmoothedKernel ht p.effective (x,y)‖ ≤
          C / w^6 * Real.exp (-γ*(dist x y/w)) := by
  obtain ⟨C,γ,hc,hγ,h⟩ := diagonal_tail ha β
  obtain ⟨κ,hk,hm⟩ := matrix_transfer hd hb
  obtain ⟨M,hM,he⟩ := exists_norm_weighted_restricted_physicalHeatVector_le_interval
    (β := β) ha hk.le
  refine ⟨kernelPrice C γ δ κ M,sampleRate γ κ,kernelPrice_nonneg hc.le hd hM,
    sampleRate_pos hγ hk,?_⟩
  intro w hw hu hπ t ht hl hr hs G hG p hU x y
  have ht' := hm hw hu hπ hG p hU
  refine Mass.kernel_cost (C := C) (γ := γ) hu hd hk ht' ht ?_ hM ?_ x y
  · intro z
    have hh := h hw hu hπ ht hl hr hs hG z
    exact ⟨hw,hu,hc.le,hγ,hh.1,hh.2⟩
  · intro z
    have hh := he hw ht hu (by linarith only [ht,hs]) hl hr z Set.univ MeasurableSet.univ
    rwa [restrictedTorusL2_univ,inv_pow,← div_eq_mul_inv] at hh

theorem fixed_range {β : ℝ} (q : Seed.Plan β) {a b : ℝ} (ha : 0 < a) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup} {L B : ℝ}
      {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
      (r : Scan.Track v), v.p.Origin W φ L B → ∀ {j}, j ≤ r.k →
      ∀ {x : ℝ}, x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) →
      Real.exp x ≤ 1 → 2*Real.pi*Real.exp x ≤ 1 → ∀ {t : ℝ} (ht : 0 < t),
      a*(Real.exp x)^2 ≤ t → t ≤ b*(Real.exp x)^2 → 4*t ≤ 1 → ∀ z, Source.KernelCost ht (Real.exp x) C γ (r.field j x z) := by
  obtain ⟨C,γ,hc,hγ,h⟩ := kernel_range (β := b) ha (mul_pos (by norm_num : (0:ℝ) < 10)
    q.setup.pos) (by unfold heatCost; positivity : 0 ≤ heatCost)
  refine ⟨C,γ,hc,hγ,?_⟩
  intro Ω _ P W φ m L B scope v r ho j hj x hx hw hπ t ht he hu₁ htime z u y
  let p := r.medium ho hj hx z
  have hp : p.effective = r.field j x z := (r.medium_eq ho hj hx z).2
  have he' : Decay.Prepared p.U (Real.exp x) heatCost := by
    rw [show p.U = _ from (r.medium_eq ho hj hx z).1]
    exact ho.prepared ((hj.trans r.prior).trans_lt v.inside) z (Real.exp_pos _) (r.interval hx).1
  obtain ⟨G,hG,hd,ha⟩ := ho.represent 0
  have he'' {d : Kinetic} {a : RealAxis.HeatSymbol}
      (p : Medium a d ((Real.exp x)^2) (10*q.setup.δ))
      (hd : d = matrixKinetic G hG) (ha : a = matrixHeat G hG)
      (hu : Decay.Prepared p.U (Real.exp x) heatCost) :
      ‖physicalHeatSmoothedKernel ht p.effective (u,y)‖ ≤ C/(Real.exp x)^6*edge γ (Real.exp x) u y := by
    subst d a
    exact h (Real.exp_pos _) hw hπ ht he hu₁ htime hG p hu _ _
  rw [← hp]
  exact (mul_le_mul_of_nonneg_left (he'' p hd ha he') (by positivity)).trans_eq (by field_simp)

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  (r : Scan.Track v) {j : ℕ} {x : ℝ}

theorem change (h : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : x ∈ Icc (r.logRadius j) (r.logRadius (j+1))) {y : ℝ}
    (hy : y ∈ Icc (r.logRadius j) (r.logRadius (j+1))) (z : Space Ω) :
    r.field j y z-r.field j x z = r.field j x z * links v.p.a x y * r.field j y z := by
  obtain ⟨G,hG,hk,ha⟩ := h.reference j
  have hd : (v.p.pre j).ref.D = v.p.a.D := by rw [ha,hk,matrixKinetic_eq_heat]
  have hk : IsDomainInverse v.p.a.D (v.p.pre j).ref.G := by rw [← hd]; exact (v.p.pre j).ref.inv
  let U := (v.p.pre j).V z
  let K (t : ℝ) := green v.p.a (radiusTime t)
  have he (t : ℝ) (ht : t ∈ Icc (r.logRadius j) (r.logRadius (j+1))) :
      IsUnit (1 - (-U)*K t) ∧ effectivePotential (K t) (-U) = r.field j t z := by
    obtain ⟨e⟩ := r.exists_field h.regular hj ht z
    rw [r.field_eq j t z e]
    apply Mass.frozen (Mass.inverse v.p.a hk (t := radiusTime t)) e.eqn
    intro u
    change (v.p.pre j).ref.D u + U (u:UnitTorusL2) +
      Screen.corr v.p.a (radiusTime t) (u:UnitTorusL2) =
      v.p.a.D u + Screen.corr v.p.a (radiusTime t) (u:UnitTorusL2) + U (u:UnitTorusL2)
    rw [hd,add_right_comm]

  rw [← (he _ hx).2,← (he _ hy).2]
  exact effectivePotential_sub_of_cutoff_change (he _ hx).1 (he _ hy).1

end Critical.Shield.Alarm.OffBall.Source.Arc
