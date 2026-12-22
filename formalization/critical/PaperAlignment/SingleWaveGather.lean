import PaperAlignment.SingleWaveAtMeter
import PaperAlignment.SingleWavePrices

/-! Spectral return on a general recorded band. -/
noncomputable section
namespace Critical.Readout
open Filter MeasureTheory Finset FixedMass PAM4D Absolute Modes
open scoped FixedMass InnerProductSpace
local instance singleWaveGatherFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 175000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {c D a : ℝ} {d : LocalPlan c} (e : d.Wave) {j : ℕ}
  {x : Record.Band φ W (scale j) D d.t a}
  (meter : Meter d.rates j x) {k : ℕ}

theorem WaveControl.gather {s : Schedule c} (r : Rates s.budget) (i : ℕ)
    (μ : ProbabilityMeasure Ω) (ν : Law)
    (left right : Sample Ω)
    (hreal₁ : ∀ ω, Collar.Node.Reflects (left.A ω))
    (hreal₂ : ∀ ω, Collar.Node.Reflects (right.A ω))
    (hends : TensorEndpoints r i left right)
    (hpos : ∀ (f : RealVector), ∀ j ∈ range s.n, ∀ k ∈ range s.n,
      err (μ : Measure Ω) (waveObs f s i left.A (j+1) (k+1))
        (waveObs f s i right.A (j+1) (k+1)) ≤ r.liftCost i)
    (B t δ : ℝ) (hb : B = r.B) (ht : t = r.t) (hd : δ = r.tolerance i)
    (h : ∃ K : Ω → Fourier, Measurable K ∧ (μ : Measure Ω).map K = (ν : Measure Fourier) ∧
      ∃ E : Set Ω, MeasurableSet E ∧
        (μ : Measure Ω).real E ≤ B*Real.exp ((-t/2)*scale i) ∧
        ∀ ω ∉ E, ∃ U V : Operator, K ω = kernel16 U ∧
          U.adjoint = U ∧ V.adjoint = V ∧ IsDomainInverse (left.A ω) V ∧
          ‖U-V‖ ≤ δ) :
    ∃ K : Ω → Fourier, Measurable K ∧ (μ : Measure Ω).map K = (ν : Measure Fourier) ∧
      Nonempty (WaveControl r i μ K right.A) := by
  subst B t δ
  obtain ⟨K,hK,hl,E,hE,hp,hg⟩ := h
  exact ⟨K,hK,hl,⟨⟨left,right,rfl,hreal₁,hreal₂,hends,hpos,E,hE,hp,hg⟩⟩⟩

theorem Meter.wave_control (hz : Real.log 10 ≤ 4*(d.rates.t*scale j) ∧
      2*(d.rates.t*scale j) ≤ -Real.log (d.s.r j))
    (hs : e.scheme.r j = d.s.r j) (ht : Collar.Node.Small e.scheme j)
    (htotal : e.activity.C * scale j * e.activity.perLevel j ≤ e.rates.liftCost j)
    (hi : 4 ≤ scale j) (hc : x.layers.loss.K ≤ d.loss.K)
    (hm : meter.m < k) (hk : k ≤ x.layers.k)
    (hcap : ∀ j', k = j'+1 → (x.layers.layer j').t ≤ (e.scheme.d j)^2 ∧
      (e.scheme.d j)^2 ≤ (1+10*x.layers.δ/2)*(x.layers.layer j').t)
    (hreal : ∀ i ω, Collar.Node.Reflects ((x.layers.layer i).start.A ω))
    (hcells : ∀ f₀ : RealVector, ∀ a ∈ Finset.range d.s.n, ∀ b ∈ Finset.range d.s.n,
        ∀ i, meter.m ≤ i → i < k → ∃ o : ActiveRadius e.scheme.β (scale j),
          ∀ t ∈ Set.Icc (0:ℝ) 1, Nonempty (WaveMask f₀ e.activity j o
            (waveMean f₀ e.scheme j (normalProduct P) x.layers i (a+1) (b+1)) t)) :
    ∃ (K : Ω × ℝ → Fourier), Measurable K ∧
      (normalProduct P : Measure (Ω × ℝ)).map K = (x.p.law φ W : Measure Fourier) ∧
      Nonempty (WaveControl e.rates j (normalProduct P) K
      (x.layers.layer k).start.A) := by
  exact WaveControl.gather (s := e.scheme) e.rates j (normalProduct P)
    (x.p.law φ W) meter.left (x.atLayer k) (hreal meter.m) (hreal k)
    (Meter.wave_ends (x := x) (l := k) e meter hm hk hs hcap)
    (Meter.wave_levels (x := x) (k := k) e meter ht htotal hi hc hm hk hcells)
    d.rates.B d.rates.t (d.rates.tolerance j) (e.prices j).1 (e.prices j).2.1 (e.prices j).2.2
    (Meter.spectral_kernel (v := d.s) (rr := d.rates) (b := x) meter hz)

end Critical.Readout
