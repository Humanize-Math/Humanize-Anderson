import PaperAlignment.SingleWaveRead

/-! The two-copy law needs a smaller diagonal error than a single
kinetic difference. Pay for the third power before taking any averages. -/
noncomputable section
namespace Critical.Readout.WaveControl
open Filter MeasureTheory Finset FixedMass PAM4D Absolute Modes Collar.Node
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance twinAbsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000


open Waves Shield Shield.Method Shield.Reset Trajectory.FirstContact
open RealAxis RealAxis.HeatSymbol
variable {c : ℝ} {s : Schedule c} {r : Rates s.budget} {i j : ℕ}

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β : ℝ} {y : Contact (Space Ω) β}
  {K : Space Ω → Fourier}
private theorem twin_shrink {t : ℝ} (ht : 0 < t) (b : ℝ) (n : ℕ) :
    ∀ᶠ i in atTop, b*Real.exp (-t*scale i) ≤ 1/(scale i)^n := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) t ht).comp scale_tendsto
  have hh := h.const_mul b
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one)] with i hi
  change b*((scale i)^(n:ℝ)*Real.exp (-t*scale i)) < 1 at hi
  rw [Real.rpow_natCast] at hi
  rw [le_div_iff₀ (pow_pos (scale_pos i) n)]
  rw [mul_assoc,mul_comm (Real.exp _)]
  exact hi.le

theorem twin_uniform (r : Rates s.budget) :
    ∀ᶠ i in atTop, ∀ {j : ℕ}, Prescribed s j i →
    ∀ {y : Contact (Space Ω) β} {K : Space Ω → Fourier},
      Nonempty (WaveControl r i (normalProduct (Seed.product P)) K y.b.A) →
      ∀ v : Reference y, v.G = 1 → Real.exp (-y.s) = s.d i → Measurable K →
      ∀ k : Grid 4, y.S*(3/2*frequency k) ≤ 1/8 →
        err (supply P) (diag j i k ∘ K) (v.measureAt 1 k) ≤ 1/(scale i)^3 := by
  let C := r.returnCoeff + 2*r.pairCoeff
  have hβ : 0 < 2*s.β := mul_pos (by norm_num) (s.positive.trans s.damping)
  have ht := twin_shrink hβ 2 0
  filter_upwards [ht,s.budget.physical,twin_shrink r.margin_pos (4*Real.exp 1*C) 3] with i hi hp h₃ j h y K hx v hv he hm k hk
  have hs : (s.d i)^2 ≤ 1/2 := by
    rw [s.cap_eq,neg_mul (2:ℝ) s.β]
    rw [pow_zero,div_one] at hi
    linarith
  obtain ⟨_,hd⟩ := hx.some.absolute v h hv he hm hp hs k hk
  rw [mul_assoc (4*Real.exp 1)] at h₃
  exact hd.trans h₃

end Critical.Readout.WaveControl
end

noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Filter Topology Readout Shield Shield.Method
open scoped FixedMass
local instance twinReadFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 230000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (q : Chart) (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (d : LocalPlan (q.rate/2))

variable {B : ℝ} (s : Seed.Plan d.s.β) (m : Method s.setup)


open Waves Readout.Absolute Reset Reset.Comparison
theorem twin_read {j : ℕ} (hb : d.s.b = Single.b j) (hβ : d.s.β = Single.beta j)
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
            err (supply P) (diag j k l ∘ K) (v.measureAt 1 l) ≤ 1/(scale k)^3 := by
  intro i a x hi' hx
  let e : d.Wave := ⟨by rw [hβ,hb]; rfl⟩
  let e' : (d.linked s).Wave := ⟨e.beta⟩
  filter_upwards [q.wave_physical φ W u d s m e hs hv ha ht i a x hi' hx,
    WaveControl.prescribed e' hb hβ hi hn,
    WaveControl.twin_uniform (P := P) (β := d.s.β) e'.rates] with k hk hp hu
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
end
