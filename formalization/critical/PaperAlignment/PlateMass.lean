import PaperAlignment.MassLocalChoice
import PaperAlignment.MassChoiceFlow
import PaperAlignment.CommonTargetMass
import PaperAlignment.FixedRadius


noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance fixedRadiusMassFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1150000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (u : ℝ) {α ρ B : ℝ} (d : LocalPlan (α/2))
  (s : Seed.Plan d.s.β) (m : Method s.setup)

open Method.MeanPath Method.Vary

open Alarm.Selection

variable [StandardBorelSpace Ω] [Nonempty Ω]

variable {φ W u d s}


variable {β : ℝ} {a : Seed.Plan β} {m : Method a.setup}


/-- Arbitrary position in the dyadic plate. The smallness of β is independent
of that position and of the earlier fraction chosen in a fixed compact interval.
The large-B and large-N thresholds here are allowed to depend on them. -/
theorem paper_plate_mass {ε : ℝ} (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)) (he : 0 < ε)
    {j₀ : ℝ} (hj₀ : 2 ≤ j₀) :
    ∃ δ > 0, ∀ᶠ α in 𝓝[>] (0:ℝ), 0 < α ∧
      ∀ ρ ∈ Set.Icc (1:ℝ) 2, ∀ j ∈ Set.Icc (1:ℝ) j₀,
        let β := j*α/ρ
        ∀ᶠ B in atTop, 0 < B ∧ InputMethods W φ β B δ ε ∧
        (∀ (q q' : Seed.Plan β) (m : Method q.setup) (m' : Method q'.setup),
          Alarm.Family m → 103 < m.H → β ≤ 10*q.δ → q.δ ≤ β →
          Alarm.Family m' → 103 < m'.H → β ≤ 10*q'.δ → q'.δ ≤ β → ∀ A : ℝ, 0 < A →
            ∀ᶠ L in atTop, Reset.TerminalMassPair W φ m m' B A L) ∧
        ∃ (s : Seed.Plan β) (m : Method s.setup),
          β ≤ 10*s.δ ∧ s.δ ≤ β ∧ Nonempty (Alarm.Family m) ∧ 103 < m.H ∧
          (∀ᶠ L in atTop, Nonempty (Method.Vary.Gauge W φ m B L)) ∧
          ClockFamily W φ m B ∧ Gauge.PrescribeMass W φ m B ∧ Prescribed.LocalMasses W φ m B ∧
          Gauge.PlateEstimate W φ m B α ρ j δ ε := by
  obtain ⟨δ,hd,h⟩ := paper_mass_choice φ W he
  obtain ⟨η,hη,h'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp h
  have hp : 0 < j₀ := by linarith only [hj₀]
  refine ⟨δ,hd,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (div_pos hη hp)] with α ha
  have ha₀ := ha.1
  refine ⟨ha₀,?_⟩
  intro ρ hρ j hj β
  have hr := zero_lt_one.trans_le hρ.1
  have hj' := zero_lt_one.trans_le hj.1
  have hb : β ∈ Set.Ioc (0:ℝ) η :=
    ⟨div_pos (mul_pos hj' ha₀) hr,
      (div_le_self (mul_nonneg hj'.le ha₀.le) hρ.1).trans
        ((mul_le_mul_of_nonneg_right hj.2 ha₀.le).trans (by
          rw [mul_comm];exact ((lt_div_iff₀ hp).mp ha.2).le))⟩
  have ht := h' hb
  filter_upwards [ht.2.2,Reset.terminal_pair W φ ht.2.1]
    with B ⟨hB,hmethods,s,m,h₁,h₂,h₃,h₄,hg,hc,hm,hn,ho⟩ hpair
  exact ⟨hB,hmethods,hpair,s,m,h₁,h₂,h₃,h₄,hg,hc,hm,
    Prescribed.local_masses hm (by linarith only [ht.2.1]),Gauge.plate_estimate ha₀ hρ hj.1 rfl hn ho⟩

#print axioms paper_plate_mass
end Critical.Trajectory.Chart
