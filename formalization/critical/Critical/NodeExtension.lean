import Critical.NodePayment

/-! Transport the signed site certificate to any coupling with
the correct projection, while discarding exactly the rejected set. -/
noncomputable section
namespace Critical.Shield.Parametrization
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 510000

variable {Z S : Type} [MeasurableSpace Z] [MeasurableSpace S]
    {ρ : Measure Z} (p : Parametrization ρ)
local instance lateworldSpace : MeasurableSpace p.X := p.space

theorem extend {η : ProbabilityMeasure S} (π : p.X × ℝ → S)
    (hm : Measurable π) (hl : p.ν.map π = (η : Measure S))
    (proj : S → Z) (he : proj ∘ π = p.read)
    (F G : Z → ℝ) (A cost N K n : ℝ)
    (hf : Measurable F) (hc : ∀ z, |F z| ≤ 2)
    (hs : cost = ∫ z, F (proj z) ∂(η : Measure S))
    (hz : Measurable proj) (hN : 1 ≤ N) (hn : n ≤ 2*N) (hk : K ≤ 6)
    (hh : p.h ≤ 1) (hL : 100*N ≤ p.L)
    (D : Set (p.X × ℝ)) (hd : MeasurableSet D)
    (hr : p.ν.real D ≤ Real.exp (-179*N))
    (hg : ∀ᵐ z ∂p.ν, z ∉ D →
      Nonempty (ExtraLift.Collar (fun u => |F (p.read (z.1,u))|) z.2 p.h (G (p.read z)) A)) :
    Nonempty (ExtraLift.Site η cost (G ∘ proj) A (Real.exp (-K*N-5*n))) := by
  let q := {p with bad := D,exception := hd}
  have ha : q.affordable N :=
    ⟨hh,hL,hr.trans (Real.exp_le_exp.mpr (by linarith only [hN]))⟩
  refine q.signed π hm hl F (G ∘ proj) A 2 _ cost hf (by norm_num) hc ?_
    (q.paid_node hN hn hk ha) ?_
  · refine hs.trans ?_
    have h : (η : Measure S).map proj = ρ := by
      rw [← hl,Measure.map_map hz hm,he,p.law]
    conv_rhs => rw [← h]
    exact (integral_map hz.aemeasurable hf.aestronglyMeasurable).symm
  · filter_upwards [hg] with z h h'
    change Nonempty (ExtraLift.Collar _ _ _ (G ((proj ∘ π) z)) A)
    rw [he]
    exact h h'

end Critical.Shield.Parametrization
