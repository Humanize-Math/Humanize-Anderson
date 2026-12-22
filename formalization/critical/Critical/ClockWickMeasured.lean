import Critical.ClockWickSpeed
import Critical.MeanClosed
import FixedMass.PhysicalMarkedInitialProjection
import FixedMass.PhysicalMarkedMeanShape

/-! Test the velocity at unit radius against one diagonal Fourier coefficient. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 190000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}


open Shield.Alarm.Mass.Force.Mean

omit [MeasurableSpace Z] in
theorem pair_origin {F : Pair → ℂ} (hc : Continuous F)
    (hs : ∀ t p, F (t + p.1,t + p.2) = F p) :
    (∫ p, F p ∂(volume : Measure UnitTorus).prod volume) =
      ∫ z : Fin 1 → UnitTorus, F (0,z 0) := by
  let e := MeasurableEquiv.funUnique (Fin 1) UnitTorus
  have he : MeasurePreserving e volume volume := measurePreserving_funUnique
    (volume : Measure UnitTorus) (Fin 1)
  have hi := hc.integrable_of_hasCompactSupport
    (μ := (volume : Measure UnitTorus).prod volume) (HasCompactSupport.of_compactSpace _)
  rw [integral_prod _ hi,show (∫ z : Fin 1 → UnitTorus, F (0,z 0)) = ∫ y, F (0,y)
    from he.integral_comp' (fun y => F (0,y))]
  have hh (t : UnitTorus) : (∫ y, F (t,y)) = ∫ y, F (0,y) := by
    rw [← integral_add_left_eq_self (fun y => F (t,y)) t]
    exact integral_congr_ae (.of_forall fun y => by simpa only [add_zero] using hs t (0,y))
  simp only [hh,integral_const,measureReal_univ_eq_one,one_smul]

omit [MeasurableSpace Z] in
theorem read_shift (k : Grid 4) (t : UnitTorus) (p : Pair) :
    read x (k,k) (t+p.1,t+p.2) = read x (k,k) p := by
  have h₀ (a : UnitTorus) : compactTorusCharacter 1 (0 : Grid 4) a = 1 := by
    simp [compactTorusCharacter, periodicFrequency, spatialCharacter, gridPoint]
  simpa only [sub_neg_eq_add, add_comm _ t,sub_self,h₀,one_mul] using
    read_translate x (k,k) p (-t)

theorem measured (hl : Limited (fun _ : Fin 1 => V)) (hs : Stationary μ V x)
    (k : Grid 4) : average μ V (k,k) =
      ∫ z : Fin 1 → UnitTorus, read x (k,k) (0,z 0) * Mean.first μ V x z := by
  let F (z : Z) := physicalHeatSmoothedKernel (peeling x) (V z)
  obtain ⟨B,hB,hb⟩ := hl.size
  obtain ⟨C,hC,hc⟩ := exists_norm_physicalHeatSmoothedKernel_le (peeling x)
  obtain ⟨A,hA,ha⟩ := compact_bound (read_cont x (k,k))
  have hm : Mixed F (C*B) := by
    refine ⟨?_,by positivity,?_⟩
    · change Measurable ((fun p : Pair × Z => physicalHeatSmoothedKernel (peeling x) (V p.2) p.1) ∘ Prod.swap)
      exact (measurable_physicalHeatKernelField (peeling x) V (hl.meas 0)).comp measurable_swap
    exact fun z p => (hc _ _).trans (mul_le_mul_of_nonneg_left (hb 0 z) hC)
  have hk : CBound (read x (k,k)) A := ⟨(read_cont _ _).measurable,hA,ha⟩
  have hi : Continuous (core μ V x) := by
    have he : Continuous ends := by
      apply continuous_pi
      rintro ⟨i,b⟩
      cases b
      · exact continuous_fst
      · exact continuous_snd
    rw [show core μ V x = tensor μ V x ∘ ends from funext fun _ => core_eq _]
    exact (hl.cont μ (peeling x)).comp he
  rw [Mean.origin, average, show sample V (k,k) =
    Mixed.against (read x (k,k)) F ((volume : Measure UnitTorus).prod volume) from
    funext fun z => (represented x (k,k) (V z)).symm,
    hm.unweighted (μ := μ) hk]
  exact pair_origin (F := fun p => read x (k,k) p * core μ V x p) ((read_cont x (k,k)).mul hi)
    (fun t p => by simp only [read_shift,core_shift hs])

end Critical.TwoLoop.Physical.Character
