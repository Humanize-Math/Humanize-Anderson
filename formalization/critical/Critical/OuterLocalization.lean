import Critical.OuterBounds

/-! First assertion of the localization proposition. The coefficient
of g²/ε² depends on the mollifier alone. The scale beyond which the
conclusion holds may depend on the test and the gap in the observable. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

variable {f : UnitTorusL2} {δ : ℝ}

theorem large_mass_exit {u : ℝ} (hf : RealProbe f) (hδ : 0 < δ) :
    ∀ᶠ i in Cutoff.approach u, ∀ c : ℝ,
      (threshold φ+1)*(coupling i.strength i.ε)^2/i.ε^2 ≤ |c-1| →
        ResidualExit P (inverse φ W i c) f δ := by
  obtain ⟨b⟩ := probe hf
  obtain ⟨K,_,hk⟩ := uniform_cost φ W f hf
  filter_upwards [terminal_corridor (u := u),
    (Cutoff.length_tendsto (u := u)).eventually hk,initial (u := u) φ W f K hδ]
    with i hi hcost h
  intro c hc
  exact (h b (threshold φ) c (hcost i hi 1 (scalar φ W i).cube b) hc).exit

theorem recorded_large_mass_exit (hf : RealProbe f) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ {L} (p : Record.Point N L),
      (threshold φ+1)*p.g^2/p.i.ε^2 ≤ |p.c-1| →
        ResidualExit P (RecordContour.original p φ W) f δ := by
  obtain ⟨b⟩ := probe hf
  obtain ⟨K,_,hk⟩ := uniform_cost φ W f hf
  filter_upwards [hk,recorded φ W f K hδ] with N hcost h
  intro L p hc
  exact (h p b (threshold φ) (hcost p.i p.size p.G (record φ W p).cube b) hc).exit

theorem scalar_localization {u : ℝ} (hf : RealProbe f) (hδ : 0 < δ) :
    ∀ᶠ i in Cutoff.approach u, ∀ c : ℝ,
      δ ≤ 1 - M P (realEntry (inverse φ W i c) f) →
        |c-1| < (threshold φ+1)*(coupling i.strength i.ε)^2/i.ε^2 := by
  filter_upwards [large_mass_exit (u := u) φ W hf hδ] with i hi
  intro c hc
  exact lt_of_not_ge fun h => (not_le.mpr (hi c h).smallLift.small) hc

theorem recorded_localization (hf : RealProbe f) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ {L} (p : Record.Point N L),
      δ ≤ 1 - M P (realEntry (RecordContour.original p φ W) f) →
        |p.c-1| < (threshold φ+1)*p.g^2/p.i.ε^2 := by
  filter_upwards [recorded_large_mass_exit φ W hf hδ] with N hN
  intro L p hp
  exact lt_of_not_ge fun h => (not_le.mpr (hN p h).smallLift.small) hp

end Critical.Trajectory.FirstContact.Outer
