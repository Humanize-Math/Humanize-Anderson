import Critical.PairSourceTransport
import Critical.PairSourceFlow

/-! The covariance complement and the full third cumulant both
gain at least one power of radius in the transport step. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.PairPath
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance pairSourceDegreeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance pairSourceDegreeProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 480000


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x y : ℝ} {n : ℕ}


abbrev Order (n : ℕ) := Fin n × Bool ≃ Fin ((2*n-1)+1)
abbrev Data (n : ℕ) := Relative (2*n-1)

def observe (x : ℝ) (F : Data n) :=
  if n = 2 then ordinaryCumulantNorm n (Real.exp x) (removeCumulantDiagonal (radiusTime x/16) F)
  else ordinaryCumulantNorm n (Real.exp x) F

def rawCost (x : ℝ) (F : Data n) := ordinaryCumulantNorm n (Real.exp x) F

theorem raw_nonneg (x : ℝ) (F : Data n) : 0 ≤ rawCost (n := n) x F :=
  scaledCumulantNorm_nonneg (Real.exp_pos _) _ _

theorem observe_nonneg (x : ℝ) (F : Data n) : 0 ≤ observe (n := n) x F := by
  unfold observe
  split <;> exact scaledCumulantNorm_nonneg (Real.exp_pos _) _ _

def Exact (F : ℝ → Relative n) (x : ℝ) : Prop :=
  Measurable (F x) ∧ (∃ B, ∀ z, ‖F x z‖ ≤ B) ∧ ∀ {y : ℝ}, x < y →
    F y = compactRelativeSmoothing4 1 (1/16*((Real.exp y)^2-(Real.exp x)^2)) (F x)

def DecayRate (n : ℕ) (C : ℝ) : Prop :=
  ∀ {x y : ℝ}, x ≤ y → ∀ {F : ℝ → Data n}, Exact F x →
    observe (n := n) y (F y) ≤ C * Real.exp (-(y-x)) * rawCost (n := n) x (F x)

theorem decay_rate (hn : n = 2 ∨ n = 3) : ∃ C : ℝ, 0 ≤ C ∧ DecayRate n C := by
  rcases hn with rfl|rfl
  · obtain ⟨C,hC,h⟩ := gain
    refine ⟨C,hC,?_⟩
    intro x y hxy F he
    exact h hxy he.1 he.2.1 (fun e => congrArg F e) he.2.2
  obtain ⟨C,hC,h⟩ := scaledCumulantNorm_heatTransport (n := 5) (L := 1)
    (show 0 < (1/16:ℝ) by norm_num)
  refine ⟨C+1,by positivity,?_⟩
  intro x y hxy F he
  rw [observe,if_neg (by decide : (3:ℕ) ≠ 2),rawCost]
  have hp := raw_nonneg (n := 3) x (F x)
  rcases hxy.eq_or_lt with rfl|hxy
  · rw [sub_self,neg_zero,Real.exp_zero,mul_one]
    exact le_mul_of_one_le_left hp (le_add_of_nonneg_left hC)
  obtain ⟨hm,⟨B,hB⟩,ht⟩ := he
  rw [ht hxy]
  have hh := h (Real.exp_pos _) (Real.exp_lt_exp.mpr hxy) (-2) (F x) hm hB
  have hr : (Real.exp y / Real.exp x)^(-2:ℤ) ≤ Real.exp (-(y-x)) := by
    rw [← Real.exp_sub,show (-2:ℤ) = -((2:ℕ):ℤ) from rfl,zpow_neg,zpow_natCast,
      ← Real.exp_nat_mul,← Real.exp_neg,Real.exp_le_exp]
    norm_num
    linarith only [hxy]
  exact hh.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) hr (by positivity) (by positivity)) hp)

def curve (μ : Measure Ω) (V : Ω → UnitTorusOperator) (e : Order n) (x : ℝ) :=
  tensor μ V x ∘ Segment.site e

theorem curve_exact (e : Order n) (hs : Stationary μ V x)
    (hl : Limited (fun _ : Fin n => V)) : Exact (curve μ V e) x := by
  obtain ⟨B,hB,hb⟩ := hl.size
  obtain ⟨hm,hc⟩ := physicalRelativeCumulant_measurable_bounded μ (peeling x) hB
    _ e hl.meas hb
  refine ⟨hm,hc,?_⟩
  intro y hxy
  let d := 1/16*((Real.exp y)^2-(Real.exp x)^2)
  have he : d + radiusTime x/16 = radiusTime y/16 := by unfold d radiusTime; ring
  have hd : 0 < d := by linarith only [peeled_mono hxy,he]
  have hh {t : ℝ} (ht : 0 < t) (ht' : t = radiusTime y/16) :
      physicalRelativeCumulant μ ht (fun _ : Fin n => V) e = curve μ V e y := by subst t; rfl
  rw [← hh (add_pos hd (peeling x)) he]
  exact funext (physicalRelativeCumulant_resmooth μ hd (peeling x) hB _ hl.meas hb
    e (station hs))

theorem source_exact (e : Order n) (h : Inputs V D a x) (hr : Preserves V)
    (hd : Preserves D) (hs : Stationary μ V x) :
    Exact (fun y => relativeSource μ V D y e) x := by
  obtain ⟨B,hB⟩ := h.field.bound
  have hh := physicalGenerator_relative_measurable_bounded μ (peeling x) (abs_nonneg B)
    e V (connector a x) h.measurable (fun z => (hB z).trans (le_abs_self B))
  dsimp only at hh
  refine ⟨?_,?_,fun hxy => source_resmooth h hr hd hs hxy e⟩
  · dsimp only; rw [relativeSource_eq h μ x]; exact hh.1
  · dsimp only; rw [relativeSource_eq h μ x]; exact hh.2

end Critical.Shield.Alarm.Mass.Force.Mean.PairPath
