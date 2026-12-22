import Critical.PairSourceSegment

/-! Initial-layer terms have the same decay as one step of the pair
propagator. Their convolution is linear times the same exponential. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.PairPath
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance pairMemoryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance pairMemoryProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 226000



variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V D : ℝ → Ω → UnitTorusOperator} {a b t y B C : ℝ} {n : ℕ}

open Segment


theorem DecayRate.memory {o E : ℝ} (h : DecayRate n C) (hC : 0 ≤ C)
    (hv : Segment V D a b) (ht : t ∈ Icc a b) (hy : t ≤ y) (e : Order n)
    (he : ∀ s ∈ Icc a t, Exact (fun u => relativeSource μ (V s) (D s) u e) s)
    (hs : ∀ s ∈ Icc a t, rawCost (n := n) s (relativeSource μ (V s) (D s) s e) ≤
      B + E*Real.exp (-(s-o))) :
    observe (n := n) y (curve μ (V t) e y) ≤ observe (n := n) y (curve μ (V a) e y) +
      (C*B)*(Real.exp (-(y-t))-Real.exp (-(y-a))) + (t-a)*(C*E*Real.exp (-(y-o))) := by
  obtain ⟨hi,hb⟩ := duhamel hv μ ht y e
  have hc : Continuous (fun s => (C*B)*Real.exp (-(y-s))) := by fun_prop
  have hf : IntegrableOn (fun s => (C*B)*Real.exp (-(y-s))) (Icc a t) := hc.integrableOn_Icc
  have hg := hf.mono_set Ioc_subset_Icc_self
  have hh : IntegrableOn (fun _ => C*E*Real.exp (-(y-o))) (Ioc a t) :=
    continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [add_assoc,← decay_integral ht.1]
  have hk : (∫ _s in Ioc a t, C*E*Real.exp (-(y-o))) = (t-a)*(C*E*Real.exp (-(y-o))) := by
    rw [setIntegral_const,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1),smul_eq_mul]
  rw [← hk,← integral_add hg hh]
  refine hb.trans (add_le_add le_rfl (setIntegral_mono_on hi (hg.add hh) measurableSet_Ioc ?_))
  intro s hu
  have hu' := Ioc_subset_Icc_self hu
  refine (h (hu.2.trans hy) (he s hu')).trans ((mul_le_mul_of_nonneg_left (hs s hu')
    (mul_nonneg hC (Real.exp_pos _).le)).trans_eq ?_)
  rw [show -(y-o) = -(y-s) + -(s-o) by ring,Real.exp_add]
  ring

end Critical.Shield.Alarm.Mass.Force.Mean.PairPath
