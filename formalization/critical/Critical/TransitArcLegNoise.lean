import Critical.TransitArcSpreadLegs
import Critical.AnnulusBallRaw

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegNoiseSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {F G : (ℕ → Ω) → E₀} {t w A B K D κ R : ℝ} {b : Seed.Cover w}
local notation "ν₀" => Seed.product P

structure NoiseLeg (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (b : Seed.Cover w) (F : (ℕ → Ω) → E₀) (A D κ : ℝ) : Prop where
  positive : 0 ≤ A
  moment : ∀ i, FourthLeg ν₀ (fun z => slice b i (F z)) A
  close : ∀ i, ∀ R : ℝ, D*w ≤ R →
    ∃ U : (ℕ → Ω) → E₀, Measurable[(rawInfo W (Metric.closedBall (b.center i) (R/4))).space] U ∧
      FourthLeg ν₀ U A ∧
      FourthLeg ν₀ ((fun z => slice b i (F z))-U) (A*clusterTail w κ R)

theorem NoiseLeg.legs (h : NoiseLeg W b F A D κ) (g : NoiseLeg W b G B D κ)
    (hw : 0 < w) (hd : 0 < D) : Legs ν₀ b F G A B D κ := by
  refine ⟨⟨h.positive,g.positive⟩,h.moment,g.moment,?_⟩
  intro i j hij
  let R := dist (b.center i) (b.center j)
  obtain ⟨U,hu,h₁,h₁'⟩ := h.close i _ hij
  obtain ⟨V,hv,h₂,h₂'⟩ := g.close i _ hij
  obtain ⟨S,hs,h₃,h₃'⟩ := h.close j _ hij
  obtain ⟨T,ht,h₄,h₄'⟩ := g.close j _ hij
  refine ⟨U,V,S,T,?_,⟨h₁,h₂,h₁',h₂'⟩,⟨h₃,h₄,h₃',h₄'⟩⟩
  have he : Disjoint (Metric.closedBall (b.center i) (R/4)) (Metric.closedBall (b.center j) (R/4)) := by
    refine Set.disjoint_left.mpr ?_
    intro x hxi hxj
    have hr : 0 < R := (mul_pos hd hw).trans_le hij
    change dist x (b.center i) ≤ R/4 at hxi
    change dist x (b.center j) ≤ R/4 at hxj
    have hh : R ≤ dist x (b.center i)+dist x (b.center j) := by
      rw [dist_comm x (b.center i)]
      exact dist_triangle _ _ _
    linarith only [hr,hh,hxi,hxj]
  exact indep_of_indep_of_le_right
    (indep_of_indep_of_le_left (rawRead_indep W he) (hu.prodMk hv).comap_le)
    (hs.prodMk ht).comap_le

end Critical.LinearFlow.Meter
