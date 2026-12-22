import Critical.AlarmScaleActual

/-! Motion of the covariance over a time interval chosen inside a
smooth arc, with the testing time held fixed until the endpoint. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.PairHeat
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance pairMovingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance pairMovingProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 670000

variable {Z : Type} [MeasurableSpace Z] {V U F : Z → UnitTorusOperator}
  {μ : Measure Z} [IsProbabilityMeasure μ] {a b x y K : ℝ}

theorem tri (μ : Measure Z) [IsProbabilityMeasure μ]
    (h : Limited (fun _ : Fin 2 => V)) (k : Limited (fun _ : Fin 2 => U))
    (l : Limited (fun _ : Fin 2 => F)) (y : ℝ) :
    rangeAt μ V F 2 y ≤ rangeAt μ V U 2 y + rangeAt μ U F 2 y := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  have hc : Continuous (tensor (I := Fin 2) μ V y) := h.cont μ (peeling y)
  have he : Continuous (tensor (I := Fin 2) μ U y) := k.cont μ (peeling y)
  have hf : Continuous (tensor (I := Fin 2) μ F y) := l.cont μ (peeling y)
  have hi := (hc.sub he).norm.integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  have hj := (he.sub hf).norm.integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  unfold rangeAt
  rw [← integral_add hi hj]
  exact integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (hi.add hj) (.of_forall fun z => norm_sub_le_norm_sub_add_norm_sub _
      (tensor μ U y z) _)

theorem displace {A D : ℝ → Z → UnitTorusOperator} (h : Segment A D a b)
    (hx : x ∈ Icc a b) (hxy : x ≤ y) (hy : y ≤ b)
    (hk : ∀ t ∈ Icc x y, Production μ (A t) (D t) 2 t K) :
    rangeAt μ (A y) (A x) 2 y ≤ 2*K*(y-x) := by
  have hsub : Segment A D x y :=
    ⟨h.value,h.change,fun t ht => h.deriv t ⟨hx.1.trans_lt ht.1,ht.2.trans_le hy⟩⟩
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  let f (t : ℝ) (z : Ends (Fin 2)) := ‖generator μ (A t) (D t) y z‖
  have hi : Integrable (uncurry f) ((volume.restrict (Ioc x y)).prod volume) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact ((h.cont μ y (n := 2)).norm.continuousOn.integrableOn_compact (μ := (volume : Measure ℝ).prod volume)
      ((isCompact_Icc (a := x) (b := y)).prod isCompact_univ)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self (le_refl _))
  have hu (z : Ends (Fin 2)) : ‖tensor μ (A y) y z - tensor μ (A x) y z‖ ≤
      ∫ t in Ioc x y, f t z := by
    rw [hsub.evolve μ hxy le_rfl]
    exact norm_integral_le_integral_norm _
  refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    hi.integral_prod_right (.of_forall hu)).trans ?_
  refine (integral_integral_swap hi).symm.le.trans ?_
  have hg : Integrable (fun _ => 2*K) (volume.restrict (Ioc x y)) :=
    integrableOn_const.mpr (.inr measure_Ioc_lt_top)
  refine (integral_mono_ae hi.integral_prod_left hg ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    refine (h.speed ht.2 (hk _ ⟨ht.1.le,ht.2⟩)).trans_eq ?_
    norm_num [scaling]
  · rw [setIntegral_const,Real.volume_real_Ioc_of_le hxy,smul_eq_mul,mul_comm]

end Critical.Shield.Alarm.Mass.Force.PairHeat

namespace Critical.Shield.Alarm.Visit.Retained
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance pairGlideFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {K e : ℝ} {r : v.Retained} {j : ℕ} {x y : ℝ}

local notation "μ₀" => (law P : Measure (Space Ω))

structure Glide (r : v.Retained) (K e : ℝ) : Prop where
  positive : 0 ≤ e
  motion : ∀ j ≤ r.k, ∀ x ∈ Icc (r.logRadius j) (r.logRadius (j+1)),
    Force.Production μ₀ (r.field j x) (r.velocity j x) 2 x K
  insert : ∀ j < r.k, let x := r.logRadius (j+1)
    Force.rangeAt μ₀ (r.field (j+1) x) (r.field j x) 2 x ≤ e

theorem Glide.local_cost (h : r.Glide K e) (ho : v.p.Origin W φ L B) (hj : j ≤ r.k)
    (hx : r.logRadius j ≤ x) (hxy : x ≤ y) (hy : y ≤ r.logRadius (j+1)) :
    Force.rangeAt μ₀ (r.field j y) (r.field j x) 2 y ≤ 2*K*(y-x) := by
  have he := r.actual_segment ho hj
  have hu := Force.PairHeat.displace (μ := μ₀) (K := K) he ⟨hx,hxy.trans hy⟩ hxy hy
  have h₀ : x ∈ Icc (r.logRadius j) (r.logRadius (j+1)) := ⟨hx,hxy.trans hy⟩
  have h₁ : y ∈ Icc (r.logRadius j) (r.logRadius (j+1)) := ⟨hx.trans hxy,hy⟩
  simp only [Function.comp_apply,restrictArc,Force.fixTime_same h₀,Force.fixTime_same h₁] at hu
  apply hu
  intro t ht
  have ht' : t ∈ Icc (r.logRadius j) (r.logRadius (j+1)) := ⟨hx.trans ht.1,ht.2.trans hy⟩
  rw [Force.fixTime_same ht']
  exact h.motion j hj t ht'

end Critical.Shield.Alarm.Visit.Retained
