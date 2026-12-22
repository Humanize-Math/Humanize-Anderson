import PaperAlignment.TracePayment
import PaperAlignment.TraceCertificates

noncomputable section
namespace Critical.Shield
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass ContinuousMap InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 730000

namespace Method
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ n : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ)
  (B c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol) (hn : 0 < n) (j : ℕ)
local instance fundReadSpace {Z : Type} [MeasurableSpace Z] {ρ : Measure Z}
    (p : Parametrization ρ) : MeasurableSpace p.X := p.space
theorem deep_funded (D : ℝ) {L B : ℝ} (hl : 0 ≤ L) (hb : 0 < B) :
    ∀ᶠ N in atTop, ∀ i : Cutoff, N ≤ i.length → i.length ≤ 2*N →
      (normalProduct P : Measure (Ω × ℝ)).real (changed φ W (B/2) i) ≤ Real.exp (-(D+1)*N) →
      ∀ (hn : 0 < (⌊i.length⌋₊:ℝ)) (r : Mesh s N (micro L B i)) (j : ℕ), j < r.k →
      ∀ (c : ℝ) (d : Kinetic) (a : RealAxis.HeatSymbol)
        (E : Fin (r.tiles j).n → Set UnitTorus) (A δ : ℝ),
      m.DeepSites W φ i r B c d a hn j D E A δ →
      m.FundedSites W φ i r B c d a hn j D E A δ := by
  filter_upwards [eventually_ge_atTop (1:ℝ),m.failure_rate W φ D hl hb]
    with N hN h i hi hu hc hn r j hj c d a E A δ h₀ p₀ hp t
  obtain ⟨p,hL,hbad,hh,_,_,hs⟩ := h₀ p₀ hp t
  let e := m.rejected W φ i r B j p
  have hem : MeasurableSet e := m.rejected_measurable W φ i r B j p
  let q := {p with bad := e, exception := hem}
  refine ⟨q,⟨hh,hL,h i hi hu hc r j hj hp p⟩,?_⟩
  · refine hs.mono fun z hz hz' => ?_
    obtain ⟨h₁,h₂⟩ := margins i r B j (n := (⌊i.length⌋₊:ℝ)) (u := (p.read z).2.1)
      hz'
    exact hz (by rw [hbad]; simp) h₁ h₂

end Method
end Critical.Shield
