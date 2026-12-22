import PaperAlignment.VaryEndpointMeterPoint

/-! Readouts on arbitrary admissible dyadic records, without a scalar
terminal chart. The mesh is the one used by the original moving matrix. -/
noncomputable section
namespace Critical.Trajectory.Chart.MatrixMeter
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
set_option maxRecDepth 3500

open Method Method.MeanPath Method.Vary Method.Vary.MatrixStart Waves
open Reset Reset.Comparison
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {α u : ℝ} {j : ℕ} (a : MatrixMeter φ W α j)
variable {k : ℕ} {p : Record.Point (scale k) 2}

open Readout.Absolute

def ComparisonAt {k : ℕ} {p : Record.Point (scale k) 2} (w : a.Point k p) : Prop :=
  let y := recordContact W φ a.m p w.r w.h w.ht w.hp w.hd w.w
  ∃ K : Space Ω → Fourier, Measurable K ∧
    (supply P).map K = (p.law φ (Seed.copy W 0) : Measure Fourier) ∧
    ∀ l : PAM4D.Grid 4, y.S*(3/2*frequency l) ≤ 1/8 →
      Absolute.err (supply P) (offDiag j k l ∘ K) (w.v.offAt l) ≤ 1/(scale k)^5 ∧
      Absolute.err (supply P) (diag j k l ∘ K) (w.v.measureAt 1 l) ≤ 1/(scale k)^2

theorem compared [StandardBorelSpace Ω] [Nonempty Ω] :
    ∀ᶠ k in atTop, ∀ z : Record.Box,
      let p := z.point k 2 (by norm_num)
      Allowed W φ a.m a.B a.J a.A (scale k) p → ∀ w : a.Point k p, a.ComparisonAt w := by
  let q := dyadicArray α (fun _ => Record.Box.origin)
  let e : a.d.Wave := ⟨by rw [a.hβ,a.hb]; rfl⟩
  let e' : (a.d.linked a.s).Wave := ⟨e.beta⟩
  obtain ⟨_,_,_,hd⟩ := a.survey
  obtain ⟨T,hT⟩ := hd.bounds.uniform
  filter_upwards [a.available,scale_tendsto.eventually (eventually_ge_atTop T),
    e.radius,Collar.Node.small e.scheme,q.wave_input φ (Seed.copy W 0) (a.d.linked a.s) e',
    WaveControl.prescribed e' a.hb a.hβ a.hi a.hn,
    WaveControl.uniform (P:=P) (β:=a.d.s.β) e'.rates]
    with k hk ht hs he h₅ hp hu
  intro z p h w
  unfold ComparisonAt
  intro y
  have hv : RecordValid a.d a.s p := ⟨h.1,h.2.1⟩
  have hr : RecordBound W φ a.d a.s a.m p a.B :=
    (hT _ _ _ _ _ (ht.trans_eq p.size.length.symm) h.2.2).1
  obtain ⟨l,b,hm,hk',hcap,hreal,heq,hb⟩ := Method.coupled_wave W φ a.d a.s a.m p w.r e
    hs he w.w w.hw (hk p) hv hr
  have hK := h₅ z l _ b w.w.k hm hk' hcap hreal hb
  rw [heq] at hK
  obtain ⟨K,hmeas,hlaw,hK⟩ := hK
  refine ⟨K,hmeas,hlaw,?_⟩
  have he' : Real.exp (-y.s) = e'.scheme.d k := by
    change Real.exp (-w.w.s) = Real.exp (-(2*a.d.s.β)*scale k)
    rw [w.hw,neg_mul]
  exact hu hp (y:=y) hK w.v w.hv he' hmeas

end Critical.Trajectory.Chart.MatrixMeter
