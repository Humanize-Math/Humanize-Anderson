import Critical.ClockWickStationary

/-! The two- and three-slot generator identities with one uncontracted frequency. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Character
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}




variable (h : Inputs V D a x)
include h

theorem slot₂ (μ : Measure Z) [IsProbabilityMeasure μ] (p q : Frequencies) :
    uvOrderedCumulant μ ![sample V p,centered μ V q] = c₂ μ V p q := by
  let k := ![p,q]
  have hi : (fun i => sample V (k i)) = ![sample V p,sample V q] := by
    funext i
    fin_cases i <;> rfl
  have he := (center h μ k (by decide) ![0,average μ V q]).trans
    (tested_cumulant h μ k).symm
  have hh : (fun i z => sample V (k i) z - ![0,average μ V q] i) =
      ![sample V p,centered μ V q] := by
    funext i z
    fin_cases i
    · exact sub_zero _
    · rfl
  rw [hi,hh] at he
  exact he

theorem slot₃ (μ : Measure Z) [IsProbabilityMeasure μ] (p q u : Frequencies) :
    uvOrderedCumulant μ ![sample V p,sample V q,centered μ V u] = c₃ μ V p q u ∧
    uvOrderedCumulant μ ![sample V p,centered μ V q,centered μ V u] = c₃ μ V p q u := by
  let k := ![p,q,u]
  have hi : (fun i => sample V (k i)) = ![sample V p,sample V q,sample V u] := by
    funext i
    fin_cases i <;> rfl
  have he (c : Fin 3 → ℂ) := (center h μ k (by decide) c).trans (tested_cumulant h μ k).symm
  simp only [hi] at he
  constructor
  · have hh : (fun i z => sample V (k i) z - ![0,0,average μ V u] i) =
        ![sample V p,sample V q,centered μ V u] := by
      funext i z
      fin_cases i
      · exact sub_zero _
      · exact sub_zero _
      · rfl
    rw [← hh]
    exact he _
  · have hh : (fun i z => sample V (k i) z - ![0,average μ V q,average μ V u] i) =
        ![sample V p,centered μ V q,centered μ V u] := by
      funext i z
      fin_cases i
      · exact sub_zero _
      · rfl
      · rfl
    rw [← hh]
    exact he _

theorem slot₄ (μ : Measure Z) [IsProbabilityMeasure μ] (p q u w : Frequencies) :
    uvOrderedCumulant μ ![sample V p,sample V q,centered μ V u,centered μ V w] = c₄ μ V p q u w := by
  let k := ![p,q,u,w]
  have hi : (fun i => sample V (k i)) = ![sample V p,sample V q,sample V u,sample V w] := by
    funext i
    fin_cases i <;> rfl
  have he := (center h μ k (by decide) ![0,0,average μ V u,average μ V w]).trans
    (tested_cumulant h μ k).symm
  have hh : (fun i z => sample V (k i) z - ![0,0,average μ V u,average μ V w] i) =
      ![sample V p,sample V q,centered μ V u,centered μ V w] := by
    funext i z
    fin_cases i
    · exact sub_zero _
    · exact sub_zero _
    · rfl
    · rfl
  rw [hi,hh] at he
  exact he

theorem split₂ (μ : Measure Z) [IsProbabilityMeasure μ] (p q u : Frequencies) :
    Force.covariance μ (sample V p*sample V q) (centered μ V u) =
      c₃ μ V p q u + average μ V p*c₂ μ V q u + c₂ μ V p u*average μ V q := by
  obtain ⟨_,hp⟩ := sample_bound h p
  obtain ⟨_,hq⟩ := sample_bound h q
  obtain ⟨_,hu⟩ := bounded h μ u
  rw [Force.split_two μ hp hq hu,(slot₃ h μ p q u).1,slot₂ h,slot₂ h]
  rfl

theorem split₃ (μ : Measure Z) [IsProbabilityMeasure μ] (p q u w : Frequencies) :
    Force.covariance μ (sample V p*sample V q) (centered μ V u*centered μ V w) =
      c₄ μ V p q u w + average μ V p*c₃ μ V q u w + c₃ μ V p u w*average μ V q +
      c₂ μ V p u*c₂ μ V q w + c₂ μ V p w*c₂ μ V q u := by
  obtain ⟨_,hp⟩ := sample_bound h p
  obtain ⟨_,hq⟩ := sample_bound h q
  obtain ⟨_,hu⟩ := bounded h μ u
  obtain ⟨_,hw⟩ := bounded h μ w
  rw [Force.split_four hp hq hu hw (centered_zero h μ u) (centered_zero h μ w),
    slot₄ h,(slot₃ h μ q u w).2,(slot₃ h μ p u w).2,slot₂ h,slot₂ h,slot₂ h,slot₂ h]
  rfl

end Critical.TwoLoop.Physical.Character
