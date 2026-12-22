import PaperAlignment.WaveAnchorMean
import PaperAlignment.SingleRecord
import PaperAlignment.CommonRecenterDecay
import Critical.SpatialRetain

/-! The locality hypotheses hold for a recorded section, including the
post-insertion side of a mesh contact. No condition on the potential
is transferred from the recorded section to the zero-potential problem. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveAnchorPreparedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveAnchorPreparedVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus

open Decay

theorem prepared_decay (hβ : 0 < β) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ {w : ℝ}, 0 < w → w ≤ 1 → 2*Real.pi*w ≤ 1 →
      ∀ {G : KineticMatrix} (hG : matrixCube G (1/8)) {y : Contact (Space Ω) β},
        y.a = matrixHeat G hG → y.S = w^2 →
        (∀ z, Prepared (y.b.V z) w Method.heatCost) →
        ∀ hb : β ≤ 1, AllShort y w C γ ∧ AllShort (vacant y hb) w C γ := by
  obtain ⟨C,γ,hC,hγ,h⟩ := changed_decay (Ω := Ω) hβ zero_lt_one le_rfl
  refine ⟨C,γ,hC,hγ,?_⟩
  intro w hw hu hp G hG y ha ht hh hb
  have he {a : Contact (Space Ω) β} (ha : a.a = matrixHeat G hG) (ht : a.S = w^2)
      (hm : ∀ z, Prepared (a.b.V z) w Method.heatCost) : AllShort a w C γ := by
    intro p z u l hl
    exact (h hw hu hp hG a z p ha ht (hm z) u).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ((le_div_iff₀ hw).mpr hl)
        (neg_nonpos.mpr hγ.le))) hC)
  refine ⟨he ha ht hh,he ha ht (fun z => ?_)⟩
  have h₀ : Prepared 0 w 0 := Prepared.locality (fun ψ u => by simp)
  intro ψ k g hg
  exact h₀.mono (by unfold Method.heatCost; positivity) g hg

theorem recorded_prepared (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup)
    (p : Record.Point N L) (r : Mesh q.setup N (micro (L+1) B p.i))
    (h : Start φ (Seed.copy W 0) q.setup (L+1) B N p.i)
    (ht : Fits q.setup N ⌊p.i.length⌋₊ m.width.B) (hp : Principal p.kinetic)
    (hd : β ≤ 10*q.δ) (u : SectionAt r) (z : Space Ω) :
    Prepared ((recordContact W φ m p r h ht hp hd u).b.V z)
      (Real.exp (-u.s)) Method.heatCost := by
  have hn := h.good.2.1.1
  let d := Seed.sample φ (Seed.copy W 0) B p.i p.c p.kinetic
  let f := (m.rule W r (Readout.reference p) ⌊p.i.length⌋₊).paint r hn d
  have hn' : 1 ≤ (⌊p.i.length⌋₊ : ℝ) := by
    exact_mod_cast (show 1 ≤ ⌊p.i.length⌋₊ from Nat.pos_iff_ne_zero.mpr
      (by intro he;rw [he,Nat.cast_zero] at hn;exact (lt_irrefl _) hn))
  intro ψ k g hg
  exact Shield.Spatial.prepare (q := q) f r hn d z u.stop ht.loss (Real.exp_pos _)
    ((div_le_self (r.pos _).le (one_le_pow₀ hn')).trans u.before)
    (Decay.initial φ (Seed.copy W 0) B p.i p.c _ z (Real.exp (-u.s))) g hg

end Critical.Shield.Reset.Comparison
end
