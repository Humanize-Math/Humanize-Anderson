import PaperAlignment.SingleWavePhysical
import PaperAlignment.SingleWaveAbsolute
import PaperAlignment.SingleRecord

/-! Part II, §19. The two promised L¹ estimates hold for the same
sample, for arbitrary retained faces of the same physical mesh. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Readout Shield Shield.Method
open scoped FixedMass
local instance singleWaveReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 230000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (d : LocalPlan (q.rate/2))

variable {B : ℝ} (s : Seed.Plan d.s.β) (m : Method s.setup)


open Waves Readout.Absolute Reset Reset.Comparison
theorem wave_read {j : ℕ} (hb : d.s.b = Single.b j) (hβ : d.s.β = Single.beta j)
    (hi : d.s.ι = Single.iota j) (hn : d.s.n = 25001) (hs : q.SinglePath u)
    (hv : ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (x : ℝ),
      Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 x) →
      ∀ᶠ j in atTop, ∀ᶠ n in atTop, q.Genuine (i n) (a n) j)
    (ha : q.Alarms φ W u B s m) 
    (ht : ∀ᶠ j in atTop, ∀ p : Record.Point (scale j) q.L, Available W φ d s m p B) :
    ∀ (i : ℕ → Cutoff) (a : ℕ → ℝ) (x : ℝ),
      Tendsto i atTop (Cutoff.approach u) → Tendsto a atTop (𝓝 x) →
      ∀ᶠ k in atTop, ∀ᶠ n in atTop,
        let p := q.Mark (i n) (a n) k
        ∀ (r : Seed.Mesh s.setup (scale k) (Seed.micro (q.L+1) B p.i))
          (h₀ : Seed.Start φ (Seed.copy W 0) s.setup (q.L+1) B (scale k) p.i)
          (hfit : Shield.Fits s.setup (scale k) ⌊p.i.length⌋₊ m.width.B)
          (hpr : Seed.Principal p.kinetic) (hd : d.s.β ≤ 10*s.δ)
          (w : SectionAt r), w.s = 2*d.s.β*scale k →
        let y := recordContact W φ m p r h₀ hfit hpr hd w
        ∃ K : Space Ω → Fourier, Measurable K ∧
          (supply P).map K = (p.law φ (Seed.copy W 0) : Measure Fourier) ∧
          ∀ v : Reference y, v.G = 1 → ∀ l : PAM4D.Grid 4, y.S*(3/2*frequency l) ≤ 1/8 →
            err (supply P) (offDiag j k l ∘ K) (v.offAt l) ≤ 1/(scale k)^5 ∧
            err (supply P) (diag j k l ∘ K) (v.measureAt 1 l) ≤ 1/(scale k)^2 := by
  intro i a x hi' hx
  let e : d.Wave := ⟨by rw [hβ,hb]; rfl⟩
  let e' : (d.linked s).Wave := ⟨e.beta⟩
  filter_upwards [q.wave_physical φ W u d s m e hs hv ha ht i a x hi' hx,
    WaveControl.prescribed e' hb hβ hi hn,
    WaveControl.uniform (P := P) (β := d.s.β) e'.rates] with k hk hp hu
  filter_upwards [hk] with n hl
  intro p r h₀ hfit hpr hd w hw y
  obtain ⟨K,hm,hlaw,hK⟩ := hl r h₀.good.2.1.1 w hw
  refine ⟨K,hm,hlaw,?_⟩
  intro v hv'
  have he : Real.exp (-y.s) = e'.scheme.d k := by
    change Real.exp (-w.s) = Real.exp (-(2*d.s.β)*scale k)
    rw [hw,neg_mul]
  exact hu hp (y := y) hK v hv' he hm

end Critical.Trajectory.Chart
