import Critical.SpectralModel
import Critical.LowProject
import Critical.Column
import Critical.TraceChain

/-! The Fourier projection used to remove the damping and the
columns used for the Sobolev tails come from the same eigenbasis. -/
noncomputable section
namespace Critical
open PAM4D FixedMass MeasureTheory
open scoped ENNReal InnerProductSpace FixedMass
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 800000

namespace SpectralModel
variable {Z : Type*} [MeasurableSpace Z] {ν : Law} {N : ℝ} (d : SpectralModel Z ν N)

/-- On the physical endpoint no loss to an anisotropic principal part
is needed. The unit background mass is included in the free generator. -/
theorem physical_kinetic (strength ε c : ℝ) (r : C(UnitTorus, ℂ))
    (h : |c-1| + ‖torusScaledNoiseOperator (coupling strength ε : ℂ) r‖ ≤ Real.exp (6*N))
    (f : UnitTorusDomain) :
    ‖fixedMassOperator 1 strength ε (c-1) r f - torusFreeGenerator 1 f‖ ≤
      ‖torusFreeGenerator 1 f‖ / 2 + Real.exp (6*N)*‖(f:UnitTorusL2)‖ := by
  let V := torusScaledNoiseOperator (coupling strength ε : ℂ) r
  have he : fixedMassOperator 1 strength ε (c-1) r f - torusFreeGenerator 1 f =
      ((c-1:ℝ):ℂ) • (f:UnitTorusL2) - V f := by
    rw [fixedMassOperator_apply,Complex.ofReal_one,sub_self,zero_smul,add_zero]
    change torusFreeGenerator 1 f + ((c-1:ℝ):ℂ) • (f:UnitTorusL2) - V f -
      torusFreeGenerator 1 f = _
    abel
  rw [he]
  refine (norm_sub_le _ _).trans (le_trans ?_ (le_add_of_nonneg_left (by positivity)))
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
  have hb := mul_le_mul_of_nonneg_right h (norm_nonneg (f:UnitTorusL2))
  rw [add_mul] at hb
  exact (add_le_add le_rfl (V.le_opNorm _)).trans hb

def weight (i : ℕ) (z : Z) := LowProject.weight N (d.v z) i

def trace := dampedTrace d.weight d.t d.g

theorem trace_le (x : Z × ℝ) : d.trace x ≤ LowProject.rank N :=
  (dampedTrace_bounds (W := d.weight) (t := d.t) (g := d.g) (D := LowProject.rank N)
    (fun i z => (LowProject.weight_range N (d.v z) i).1)
    (fun z => LowProject.weight_sum N (d.v z)) x ∅).2

theorem finite_trace (x : Z × ℝ) (J : Finset ℕ) :
    ∑ i ∈ J, d.weight i x.1 * (1+(d.t i x.1-d.g*x.2)^2)⁻¹ ≤ d.trace x :=
  (dampedTrace_bounds (W := d.weight) (t := d.t) (g := d.g) (D := LowProject.rank N)
    (fun i z => (LowProject.weight_range N (d.v z) i).1)
    (fun z => LowProject.weight_sum N (d.v z)) x J).1

theorem trace_integrable (hm : ∀ i, Measurable (d.weight i)) :
    Integrable d.trace (normalProduct d.p : Measure (Z × ℝ)) :=
  dampedTrace_integrable (D := LowProject.rank N)
    (fun i z => (LowProject.weight_range N (d.v z) i).1)
    (fun z => LowProject.weight_sum N (d.v z)) hm d.mt d.p d.g

theorem columns (x : Z × ℝ) (hx : x ∉ d.clip) (hn : ∀ i, d.eigen x i ≠ 0) (s : ℝ) :
    Bands.hsNorm s (d.X x) ^ 2 ≤ ∑' i : ℕ, Column.cols s (d.v x.1) i / (d.eigen x i)^2 := by
  obtain ⟨R,he,hd⟩ := d.diagonal x hx hn
  rw [he]
  exact Column.expansion s (d.v x.1) R (d.eigen x) hd
end SpectralModel

/-- Single-cutoff input on the physical eigenbasis. The real inverse
is needed only off the clipping set and away from zero eigenvalues. -/
structure Projected (Z : Type*) [MeasurableSpace Z] (ν : Law) (B ξ a N : ℝ) where
  model : SpectralModel Z ν N
  C : ℝ
  β : ℝ
  large : 160000 ≤ C
  pos : 0 ≤ β ∧ 0 < model.g ∧ model.g ≤ 1 ∧ 1 ≤ N ∧ 0 ≤ a
  small : 5*β+a ≤ ξ
  amplitude : model.g⁻¹ ≤ Real.exp (β*N)
  modes : ∀ i k, Measurable (fun z => ⟪torusOperatorMode 1 k, model.v z i⟫_ℂ)
  stages : TraceChain (normalProduct model.p : Measure (Z × ℝ)) model.trace N
    (C*Real.exp (4*β*N))
  clipping : (normalProduct model.p : Measure (Z × ℝ)).real model.clip ≤ C * Real.exp (-a*N)
  size : 4 + 3*C*Real.exp 2 + C ≤ B ∧ 3*C+2*Wegner.constant*C ≤ B

namespace Projected
variable {Z : Type*} [MeasurableSpace Z] {ν : Law} {B ξ a N : ℝ} (p : Projected Z ν B ξ a N)

theorem weight_measurable (i : ℕ) : Measurable (p.model.weight i) :=
  LowProject.weight_measurable N i (p.modes i)

def interpolated : Interpolated Z ν B ξ a N where
  p := p.model.p
  X := p.model.X
  measurable := p.model.measurable
  law := p.model.law
  tr := p.model.trace
  clip := p.model.clip
  C := p.C
  g := p.model.g
  β := p.β
  pos := ⟨by linarith [p.large],p.pos.1,p.pos.2.1,p.pos.2.2.1,
    zero_le_one.trans p.pos.2.2.2.1,p.pos.2.2.2.2⟩
  small := p.small
  amplitude := p.amplitude
  integrable := p.model.trace_integrable p.weight_measurable
  stages := p.stages.interpolation p.pos.2.2.2.1
    (p.model.trace_integrable p.weight_measurable) p.model.trace_le
  clipping := p.clipping
  t := p.model.t
  W := p.model.weight
  mt := p.model.mt
  mw := p.weight_measurable
  weight i z := LowProject.weight_range N (p.model.v z) i
  captures x hx := LowProject.capture (p.model.v x.1) (p.model.eigen x)
    p.pos.2.2.2.1 (p.model.mem x.1) (p.model.generator x hx)
  projects := p.model.finite_trace
  count x hx u hu J hJ := by
    refine le_trans (LowProject.count (p.model.v x.1) (p.model.eigen x)
      p.pos.2.2.2.1 (p.model.mem x.1) (p.model.generator x hx) u hu J hJ) ?_
    exact mul_le_mul_of_nonneg_right (by linarith [p.large]) (sq_nonneg _)
  cols s i z := Column.cols s (p.model.v z) i
  range s _ i z := Column.range s (p.model.v z) i
  rank _ hs z J := Column.rank_le hs (p.model.v z) J (by linarith [p.large])
  expansion x hx hn s _ := p.model.columns x hx hn s
  size := p.size
end Projected
end Critical
