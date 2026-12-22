import PaperAlignment.ShapeExitOuter
import PaperAlignment.ShapeExitInterior
import PaperAlignment.ShapeExitRange
import PaperAlignment.VaryEndpointMeterActive

/-! A positive diagonal test rules out large signed masses and all
contacts with a prescribed allowance. Neither the prefix height nor a
choice of probe family enters the length bound for the mass test. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance instShapeExitFinal : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

open Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  [StandardBorelSpace Ω] [Nonempty Ω]
open TwoLoop.Return.FinitePart Set

theorem segment_exclusion (φ ψ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (β : ℝ) :
    ∀ᶠ B in atTop, ∀ {s : Seed.Plan β} {m : Method s.setup} {L ε : ℝ} {w : PAM4D.Grid 4 → ℂ},
      0 ≤ L → β ≤ 10*s.δ → Alarm.MovingProbes m →
      m.ReadyBasis (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩) (L+1) B →
      FourierForm.Bounded w → FourierForm.flip w = w → 0 < ε → ∀ A : ℝ,
      ∀ᶠ N in atTop, ∀ {t : ℝ} (hh : t ∈ Icc (0:ℝ) 1) (p : Record.Point N L),
        matrixCube p.G (1/16) →
        ε ≤ probeTest (p.law (segment φ ψ t hh) (Seed.copy W 0)) MatrixProbe.diag w →
        |p.c-1| < (Outer.threshold (segment φ ψ 0 ⟨le_rfl,zero_le_one⟩)+1)*p.g^2/p.i.ε^2 ∧
          ¬m.Encounter W (segment φ ψ t hh) s B A p := by
  filter_upwards [segment_evidence W φ ψ β] with B hl
  intro s m L ε w hL hd hmove hready hw hw' hε A
  obtain ⟨f,_,hreal,hdec,hentry⟩ := FourierForm.physical_probe hw hw'
  have hf : RealProbe f := ⟨hreal,hdec⟩
  let Y := 2*Real.exp (1/2)+1+auxCost f (contactBound β)
  let K := max 88 (max s.setup.loss.K (max A Y))
  have hk : 88 ≤ K := le_max_left _ _
  have hc : s.setup.loss.K ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hj : A ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hy : Y ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hK : 0 < K := lt_of_lt_of_le (by norm_num) hk
  have he := hl s m f hL hk hc hd hy hf hmove hready
  have hi := uniform_kernels_interior (Seed.copy W 0) f hf K β hK s.beta
  have ht := interior_small (Q:=Seed.product P) hf hK.le hε
  filter_upwards [he,small_coupling hi,small_coupling ht,
    Outer.segment_recorded_exit φ ψ (Seed.copy W 0) hf hε] with N hh he' hv ho
  intro t h p hg htest
  let χ := segment φ ψ t h
  let R := RecordContour.original p χ (Seed.copy W 0)
  have hno (h : ResidualExit (Seed.product P) R f ε) : False := by
    have hex : SampledExit (p.law χ (Seed.copy W 0)) f ε :=
      ⟨ℕ → Ω,inferInstance,Seed.product P,R,(p.original_measurable χ (Seed.copy W 0)).aemeasurable,
        p.original_law χ (Seed.copy W 0),h⟩
    exact not_le.mpr (hex.small hw hentry) htest
  refine ⟨lt_of_not_ge (fun hx => hno (ho h p hx)),?_⟩
  intro henc
  have hm := m.encounter_mono W χ s p henc hj
  have hobs := hh h p hg (m.encounter_hit W χ s p hm) R Filter.EventuallyEq.rfl
  obtain ⟨z,⟨hz⟩⟩ := he' p.i p.size χ R hobs
  exact hno (hv p.i p.size hz)

end Critical.Trajectory.Chart
end
