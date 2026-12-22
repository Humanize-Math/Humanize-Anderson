import PaperAlignment.SingleWaveInput

/-! Simultaneous comparison on every admissible physical mesh. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Readout Shield Shield.Method
open scoped FixedMass
local instance singleWavePhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 230000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (d : LocalPlan (q.rate/2))

variable {B : ℝ} (s : Seed.Plan d.s.β) (m : Method s.setup)

theorem wave_physical (e : d.Wave) (hs : q.SinglePath u)
    (hv : ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (x : ℝ),
      Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 x) →
      ∀ᶠ j in atTop, ∀ᶠ n in atTop, q.Genuine (i n) (a n) j)
    (ha : q.Alarms φ W u B s m) 
    (ht : ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) q.L, Available W φ d s m p B) :
    ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (x : ℝ),
      Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 x) →
      ∀ᶠ j in atTop, ∀ᶠ n in atTop,
        let p := q.Mark (i n) (a n) j
        ∀ (r : Seed.Mesh s.setup (scale j) (Seed.micro (q.L+1) B p.i))
          (hn : 0 < (⌊p.i.length⌋₊:ℝ)) (v : SectionAt r),
          v.s = (2*d.s.β)*scale j →
          ∃ K : Space Ω → Fourier, Measurable K ∧
          (supply P).map K = (p.law φ (Seed.copy W 0) : Measure Fourier) ∧
          Nonempty (WaveControl (show (d.linked s).Wave from ⟨e.beta⟩).rates j
            (normalProduct (Seed.product P)) K
            (m.live W φ p.i r B p.c p.kinetic (Readout.reference p) hn v.k).start.A) := by
  intro i a x hi hx
  have hn := q.numerical φ W u d s m hs ha hi hx ((q.model φ (Seed.copy W 0)).diverges.comp hi)
  let e' : (d.linked s).Wave := ⟨e.beta⟩
  filter_upwards [ht,hn,hv i a x hi hx,e.radius,Collar.Node.small e.scheme,
    q.wave_input φ (Seed.copy W 0) (d.linked s) e'] with j h₁ h₂ h₃ hs' hsmall h₅
  filter_upwards [h₂,h₃] with n hh' hy
  obtain ⟨v,t⟩ := hh' hy
  intro p r h w hw
  obtain ⟨l,b,hm,hk,hcap,hreal,he,hb⟩ :=
    Method.coupled_wave W φ d s m p r e hs' hsmall w hw (h₁ p) v t
  have H := h₅ _ l _ b w.k hm hk hcap hreal hb
  rw [he] at H
  exact H

end Critical.Trajectory.Chart
