import Critical.JointCellRadial
import Critical.JointCellTape
import Critical.JointScanIdentity

/-! The actual centered correction at the bottom of the mesh. -/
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

private theorem centered_scaled (h : v.p.Born W φ L B c) (A : ℝ) (F G : UnitTorusL2)
    (z : Space Ω) (hz : z ∉ changed φ (Seed.copy W 0) B v.p.i) :
    let T := A • Flux.pair F G
    centeredKernelStatistic (supply P) (fun u => T (first v u)) z =
      centeredKernelStatistic (supply P) (fun u => T ((full v).field 0 (start v) u)) z -
        T (Scan.raw W φ v z) := by
  intro T
  let V := (full v).field 0 (start v)
  let Y := field (Seed.copy W 0) φ v.p.i B
  let J := T.comp (torusMultiplicationCLM.restrictScalars ℝ)
  let b := J (ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ))
  have hi : Integrable (fun u => T (V u)) (supply P) := by
    obtain ⟨C,hC,hb⟩ := (full v).bounded h.origin (Nat.zero_le _)
    have hm : Measurable (fun u => T (V u)) := measurable_const.mul
      (Complex.continuous_re.measurable.comp ((innerSL ℂ F).measurable.comp
        ((full v).measurable_field h.origin.regular (Nat.zero_le _) (start_region v) G)))
    refine (integrable_const (‖T‖*C)).mono' hm.aestronglyMeasurable ?_
    filter_upwards with u
    exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb _ (start_region v) u).1 (norm_nonneg _))
  have hj : Integrable Y (supply P) := field_int (Seed.copy W 0) φ v.p.i h.origin.start.hb.le
  have he : (∫ u, J (Y u) ∂supply P) = 0 := by
    rw [J.integral_comp_comm hj,show (∫ u, Y u ∂supply P) = 0 from
      field_zero (Seed.copy W 0) φ v.p.i h.origin.start.hb.le,map_zero]
  have hu (u) : T (first v u) = T (V u) + -(J (Y u) - b) := by
    rw [first,(multiplier h u).2,map_add,map_neg]
    exact congrArg (T (V u) + ·) (congrArg Neg.neg
      (map_sub J (Y u) (ContinuousMap.const UnitTorus ((c-1:ℝ):ℂ))))
  have hz' : J (Y z) = T (Scan.raw W φ v z) := by
    have hh : Y z = rawPotential v.p.i.strength v.p.i.ε (Resampling.field φ (Seed.copy W 0) v.p.i z) :=
      Classical.byContradiction hz
    rw [hh]
    rfl
  simp_rw [hu]
  rw [← hz']
  exact centered_add hi (J.integrable_comp hj) he b z

theorem centered_eval (h : v.p.Born W φ L B c) {t : ℝ} (ht : 0 < t)
    (r : ℝ) (u y : UnitTorus) (z : Space Ω)
    (hz : z ∉ changed φ (Seed.copy W 0) B v.p.i) :
    Point.linear (supply P) (first v) ht r u y z =
      Point.linear (supply P) (courseField v.p 0 (v.p.r.logPoint 0)) ht r u y z -
        Point.eval ht r u y (Point.bareField W φ v.p.i z) := by
  have he : v.p.r.logPoint 0 = start v := by rw [Mesh.logPoint,min_eq_left (Nat.zero_le _)]; rfl
  rw [he,track_field (full v) h.origin (Nat.zero_le _) (start_region v)]
  exact centered_scaled h (r^6*(1+dist u y/r)^16)
    (physicalHeatVector ht u) (physicalHeatVector ht y) z hz

theorem first_covariant (h : v.p.Born W φ L B c) (hmv : MovingProbes m) :
    PointCut.Covariant W φ v.p 0 (first v) := by
  have hj : 0 < v.p.r.k := (Nat.zero_le _).trans_lt v.inside
  obtain ⟨hl,hu⟩ := (full v).interval (start_region v)
  obtain ⟨V,hm,he,ht⟩ := h.smooth_tape hmv hj hl hu
    ((full v).experiment h.origin (Nat.zero_le _) (start_region v))
  let U := clip v.p.i B c
  have hm' : Measurable U :=
    (Seed.continuous_potential B v.p.i.strength v.p.i.ε (c-1)).measurable.comp (measurable_pi_apply 0)
  let J (u) := V u - U u
  have hjm (f) : Measurable (fun u => J u f) := (hm f).sub (hm'.apply_continuousLinearMap f)
  have he' (u) : first v u = J (m.data W φ v.p.i v.p.r 0 u) := by
    rw [first,he,(multiplier h u).1]
    exact (sub_eq_add_neg _ _).symm
  refine ⟨J,hjm,he',?_⟩
  intro z u f
  have hh : U (move z u) = torusTranslateOperator z (U u) := by
    unfold U clip initialEffectivePotential
    rw [torusTranslateOperator_multiplication]
    rfl
  unfold J
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,ht z,hh,
    torusTranslateOperator_apply,LinearIsometryEquiv.symm_apply_apply,map_sub]

theorem first_measurable (h : v.p.Born W φ L B c) (hmv : MovingProbes m)
    (f : UnitTorusL2) : Measurable (fun z => first v z f) := by
  obtain ⟨T,hm,he,_⟩ := first_covariant h hmv
  simp_rw [he]
  exact (hm f).comp (m.data_measurable W φ _ _ _)

variable (W φ m L B)

theorem initial_price_point (hmv : MovingProbes m) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {s : Course (Space Ω) m → Prop}
      {v : Visit (law P : Measure (Space Ω)) s} {c : ℝ}, v.p.Born W φ L B c →
      1 ≤ v.p.i.length → 2*Real.pi ≤ v.p.i.length → 2*(φ.radius+3) ≤ v.p.i.length →
      v.p.i.strength ≤ 2*Real.pi → |c-1| * v.p.i.ε^2 * Real.sqrt v.p.i.length ≤ H →
      ∀ k, PointCut.PointPrice (supply P) (first v) (Real.exp (start v)) v.p.i.length C k := by
  have hδ := mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos
  obtain ⟨κ,hκ⟩ := Mass.slope hδ
  obtain ⟨C,hC,h⟩ := initial_moments φ hδ hκ.1
    (by positivity : 0 < (2*Real.pi+H)^2)
  refine ⟨C,hC,?_⟩
  intro s v c hc hl hπ hε hs hh k t ht hlo hup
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
    hw (start_small hc).1 ht ht' hlo hup p (transfer hc.origin hκ hw' hπ') measurable_id hm ?_ k
  intro z
  simp only [Function.comp_apply,id_eq,first_eq hc z,clampedScreeningInitial_operator_eq]
  rfl

end Critical.Shield.Alarm.OffBall.Source.Boot
