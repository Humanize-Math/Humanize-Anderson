import Critical.LayerRun
import Critical.TraceActivation

/-! A trace comparison for actual masked physical operators. Matching
at the start and across levels is equality on the common Fourier domain.
The chosen bases can vary with the mask and at degeneracies. -/
noncomputable section
namespace Critical.Modes
open PAM4D FixedMass Readout MeasureTheory ShortTest
open scoped ENNReal FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 950000

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem sample_eq {d e : Sample Ω} (hr : d.ref = e.ref) (hv : d.V = e.V) :
    d = e := by
  cases d
  cases e
  cases hr
  cases hv
  rfl

theorem CutLayer.sample_empty {n : ℕ} (h : CutLayer Ω n) :
    h.sample (fun _ => false) = h.start := by
  refine sample_eq rfl (funext fun ω => ?_)
  simp only [CutLayer.sample,CutLayer.U,Screen.correction,h.empty,mul_zero,
    zero_mul,smul_zero,add_zero]

structure Insertions (μ : Measure Ω) [IsFiniteMeasure μ] (A : Ω → Hamiltonian) (N C β : ℝ) where
  k : ℕ
  cells : ℕ → ℕ
  layer : ∀ i, CutLayer Ω (cells i)
  bad : Set Ω
  measurable : MeasurableSet bad
  rare : μ.real bad ≤ Real.exp (-180*N)
  initial : ∀ᵐ ω ∂μ, ω ∉ bad → (layer 0).start.A ω = A ω
  H : ℝ
  D : ℝ
  hH : 81 ≤ H
  hD : 1 ≤ D
  last : D ≤ Real.exp (2*β*N)
  amplitude : FinalTrace.allowance β H ≤ C
  δ : ℝ
  B : ℝ
  aux : 0 < δ ∧ 0 ≤ B
  prefactor : GapCount.constant δ B ScreenCount.traceConstant ≤ H
  finish : ∀ᵐ ω ∂μ, Nonempty (Run layer ω k D δ B)
  loss : Loss
  ready : loss.Ready β N
  count : (k : ℝ) ≤ loss.K*N
  budget : ∀ i < k, ∀ t ∈ Set.Icc (0:ℝ) 1,
    loss.Comparison β N (layer i).t (traceMean μ (((layer i).layer μ).level.Y N))
      (siteMean μ ((layer i).layer μ).level.R) t

namespace Insertions
variable {μ : Measure Ω} [IsFiniteMeasure μ] {A : Ω → Hamiltonian} {N C β : ℝ} (p : Insertions μ A N C β)

def chain (v : Ω → LowProject.Basis) (e : Ω → ℕ → ℝ)
    (mem : ∀ ω j, v ω j ∈ UnitTorusDomain)
    (eig : ∀ ω j, A ω ⟨v ω j,mem ω j⟩ = (e ω j:ℂ) • v ω j) :
    TraceChain μ (fun ω => TraceOverlap.trace N (v ω) (e ω)) N (C*Real.exp (4*β*N)) where
  k := p.k
  cells := p.cells
  level i := ((p.layer i).layer μ).level
  bad := p.bad
  measurable := p.measurable
  rare := p.rare
  initial := p.initial.mono fun ω h hn =>
    ((p.layer 0).layer μ).overlap N _ ω (mem ω) (eig ω)
      (((p.layer 0).initial ω).trans (h hn))
  join i hi := p.finish.mono fun ω h => by
    have hu := ((p.layer i).sample (fun _ => true)).damped_spec ω
    rw [h.some.join i hi,← (p.layer (i+1)).initial ω] at hu
    exact hu.unique (((p.layer (i+1)).sample (fun _ => false)).damped_spec ω)
  H := p.H
  D := p.D
  hH := p.hH
  hD := p.hD
  δ := p.δ
  B := p.B
  aux := p.aux
  prefactor := p.prefactor
  spectrum := p.finish.mono fun ω h => by
    change Nonempty (ScreenCount.Data (((p.layer p.k).sample (fun _ => false)).basis ω)
      (((p.layer p.k).sample (fun _ => false)).energy ω) p.D p.δ p.B)
    rw [CutLayer.sample_empty]
    exact ⟨h.some.ending.data⟩
  a _ := p.loss.relative β N
  r _ := Real.exp (-N)
  pos _ _ := p.ready.nonneg
  pos' _ _ := (Real.exp_pos _).le
  small := (p.ready.total p.count).1
  total := FinalTrace.sufficient (by linarith only [p.ready.2.1]) (by linarith only [p.hH])
    p.ready.1 (zero_le_one.trans p.hD) p.last (p.ready.total p.count).2 p.amplitude
  budget i hi t ht := p.ready.sites (p.budget i hi t ht)

end Insertions
end Critical.Modes
