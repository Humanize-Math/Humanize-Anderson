import PaperAlignment.StayProbe

/-! The cutoff threshold is unchanged in the C¹⁶ version. The starting
strip may depend on the probe and on the detection threshold. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology Setup
open scoped FixedMass InnerProductSpace ComplexConjugate ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 140000
universe v
variable {Ω : Type v} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
open scoped ContDiff
open PaperAlignment.StayOuter

theorem uniform_cost_three : ∀ f : UnitTorusL2, StayProbe f → ∃ K : ℝ, 0 < K ∧
    ∀ᶠ N in atTop, ∀ i, Record.Corridor N i →
      ∀ G (hG : matrixCube G (1/8)) (b : Probe f),
        (physical φ W i G hG).Estimates b (P : Measure Ω) (threshold φ) K := by
  intro f hf
  obtain ⟨C,hC,hp⟩ := PaperAlignment.StayOuter.Commutator.probe_cost_three.{v} hf
  let m := ((2 * φ.radius)^2 * φ.bound)^2
  have hm : 0 ≤ m := sq_nonneg _
  let n := noiseCost φ
  have hn : 0 ≤ n := by unfold n noiseCost; positivity
  let A := both (sourceCost m n)
  have hA : 0 ≤ A := both_nonneg (sourceCost_nonneg hm hn)
  refine ⟨budget A (n*A) C (counterCost m),budget_pos hA (mul_nonneg hn hA),?_⟩
  filter_upwards [small.{v},
    Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (2 * φ.radius))]
    with N hs hball
  intro i hi G hG b
  let d := physical φ W i G hG
  have he : Real.exp N = 1 / i.ε := by
    rw [← hi.length]
    exact Real.exp_log (one_div_pos.mpr i.positive)
  rw [he,lt_div_iff₀ i.positive] at hball
  have hcell : i.ε * φ.radius < 1 / 2 := by linarith
  obtain ⟨h₁,h₂,h₃⟩ := hp b d
  exact actual_estimates φ W i G hG (b := b) (C := C) (hs d hi) ⟨hC,h₁,h₂,h₃⟩ hm hn
    (noise_second φ W i hcell)
    (fun _ h => (v_chaos φ W i G hG).multiply (a := d) (φ := φ) rfl hcell h)
    (fun _ h => (w_chaos φ W i G hG (d.contraction (P : Measure Ω))).multiply
      (a := d) (φ := φ) rfl hcell h)
variable {f : UnitTorusL2} {δ : ℝ}

theorem large_mass_exit_three {u : ℝ} (hf : StayProbe f) (hδ : 0 < δ) :
    ∀ᶠ i in Cutoff.approach u, ∀ c : ℝ,
      (threshold φ+1)*(coupling i.strength i.ε)^2/i.ε^2 ≤ |c-1| →
        ResidualExit P (inverse φ W i c) f δ := by
  obtain ⟨b⟩ := probe_three hf
  obtain ⟨K,_,hk⟩ := uniform_cost_three φ W f hf
  filter_upwards [terminal_corridor (u := u),
    (Cutoff.length_tendsto (u := u)).eventually hk,initial (u := u) φ W f K hδ]
    with i hi hcost h
  intro c hc
  exact (h b (threshold φ) c (hcost i hi 1 (scalar φ W i).cube b) hc).exit

theorem recorded_large_mass_exit_three (hf : StayProbe f) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ {L} (p : Record.Point N L),
      (threshold φ+1)*p.g^2/p.i.ε^2 ≤ |p.c-1| →
        ResidualExit P (RecordContour.original p φ W) f δ := by
  obtain ⟨b⟩ := probe_three hf
  obtain ⟨K,_,hk⟩ := uniform_cost_three φ W f hf
  filter_upwards [hk,recorded φ W f K hδ] with N hcost h
  intro L p hc
  exact (h p b (threshold φ) (hcost p.i p.size p.G (record φ W p).cube b) hc).exit

theorem scalar_localization_three {u : ℝ} (hf : StayProbe f) (hδ : 0 < δ) :
    ∀ᶠ i in Cutoff.approach u, ∀ c : ℝ,
      δ ≤ 1 - M P (realEntry (inverse φ W i c) f) →
        |c-1| < (threshold φ+1)*(coupling i.strength i.ε)^2/i.ε^2 := by
  filter_upwards [large_mass_exit_three (u := u) φ W hf hδ] with i hi
  intro c hc
  exact lt_of_not_ge fun h => (not_le.mpr (hi c h).smallLift.small) hc

theorem recorded_localization_three (hf : StayProbe f) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ {L} (p : Record.Point N L),
      δ ≤ 1 - M P (realEntry (RecordContour.original p φ W) f) →
        |p.c-1| < (threshold φ+1)*p.g^2/p.i.ε^2 := by
  filter_upwards [recorded_large_mass_exit_three φ W hf hδ] with N hN
  intro L p hp
  exact lt_of_not_ge fun h => (not_le.mpr (hN p h).smallLift.small) hp

/-- The outer mass estimate for any real C¹⁶ function on the torus. -/
theorem scalar_localization_C16 {u : ℝ} {F : C(UnitTorus, ℝ)}
    (hs : ContDiff ℝ 16 (fun x : Coordinates 4 => F (torusProjection4 1 x)))
    (ha : ∀ᵐ x ∂(volume : Measure UnitTorus), f x = (F x : ℂ)) (hδ : 0 < δ) :
    ∀ᶠ i in Cutoff.approach u, ∀ c : ℝ,
      δ ≤ 1 - M P (realEntry (inverse φ W i c) f) →
        |c-1| < (threshold φ+1)*(coupling i.strength i.ε)^2/i.ε^2 :=
  scalar_localization_three φ W (StayProbe.of_C16 hs ha) hδ

theorem recorded_localization_C16 {F : C(UnitTorus, ℝ)}
    (hs : ContDiff ℝ 16 (fun x : Coordinates 4 => F (torusProjection4 1 x)))
    (ha : ∀ᵐ x ∂(volume : Measure UnitTorus), f x = (F x : ℂ)) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, ∀ {L} (p : Record.Point N L),
      δ ≤ 1 - M P (realEntry (RecordContour.original p φ W) f) →
        |p.c-1| < (threshold φ+1)*p.g^2/p.i.ε^2 :=
  recorded_localization_three φ W (StayProbe.of_C16 hs ha) hδ

end Critical.Trajectory.FirstContact.Outer

