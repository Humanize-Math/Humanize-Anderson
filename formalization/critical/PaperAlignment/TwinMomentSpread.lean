import PaperAlignment.TwinMomentPartition
import PaperAlignment.WaveAverageTscaled
import Critical.ClockManyIntegral

/-! The centered constant Fourier entry is the integral of a field on pairs
of endpoints. Move each cumulant through that integral and use the spatial
split of the underlying tapes to bound it at every order through six. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact ProbabilityTheory
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Stay.Source.EndpointKernel Cluster
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : ProbabilityMeasure Ω} {Q : ProbabilityMeasure Ξ}
  {j : ℕ} {N β w A C c B : ℝ} {a : Setup β}
  {K : Tape j → Edge → ℂ}
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
open Alarm.Mass.Force
variable {n : ℕ} {V : Ξ → Edge → ℂ}
local notation "μ₀" => (Q : Measure Ξ)
local notation "νₑ" => Contact.endpointVolume

def twinTensor (Q : ProbabilityMeasure Ξ) (V : Ξ → Edge → ℂ)
    (z : Ends (Fin n)) : ℂ :=
  uvOrderedCumulant (Q : Measure Ξ) (fun i : Fin n => fun u => V u (z (i,false), z (i,true)))

theorem twin_integral {X : Ξ → ℝ} (n : ℕ)
    (hf : Waves.Kernel.Field Q V) (hp : ∀ u p, ‖V u p‖ ≤ B)
    (hr : Waves.Kernel.Represents νₑ V X (fun _ => 1)) :
    (realTestedCumulant μ₀ X n : ℂ) = ∫ z : Ends (Fin n), twinTensor Q V z := by
  classical
  let I := Fin n
  let Y (i : I) (y : Edge) (u : Ξ) := V u y
  let ν : Measure UnitTorus := volume
  let e := heatEndpointPairEquiv I UnitTorus
  have he : MeasurePreserving e (Measure.pi fun _ : I => ν.prod ν) volume := by
    rw [volume_pi]
    exact measurePreserving_heatEndpointPairEquiv ν
  have hi (p : Setoid I) (b : Quotient p) :
      Integrable (fun z : (UVDependentBlock p b → Edge) × Ξ =>
        ∏ i : UVDependentBlock p b, Y i.1 (z.1 i) z.2)
        ((Measure.pi (fun _ : UVDependentBlock p b => νₑ)).prod μ₀) := by
    refine bounded_product ((Measure.pi (fun _ : UVDependentBlock p b => νₑ)).prod μ₀) (f := fun (i : UVDependentBlock p b) z => Y i.1 (z.1 i) z.2) ?_
    intro i
    have hπ : Measurable (fun z : (UVDependentBlock p b → Edge) × Ξ => (z.2,z.1 i)) :=
      measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst)
    exact ⟨|B|,hf.measured.comp hπ,abs_nonneg _,fun z => (hp z.2 (z.1 i)).trans (le_abs_self _)⟩
  have hh := uvOrderedCumulant_integral_product (P:=μ₀) (fun _ : I => ν.prod ν) Y hi
  have ht : (fun i u => ∫ y, Y i y u ∂ν.prod ν) = fun _ : I => fun u => (X u : ℂ) := by
    funext i u
    simpa only [one_mul] using (hr u).symm
  rw [ht] at hh
  rw [realTestedCumulant_ofReal,← hh,← he.integral_comp']
  rfl

theorem twin_spread {T : Ξ → Tape j} (h : ScaledKernel K w A C c)
    (hw : 0 < w) (hc : 0 < c) (hC : 0 ≤ C) (ha : 0 < A) (ht : Measurable T)
    (hs : SpatialSplit μ₀ T (A*w))
    (he : V = centeredRead Q T (unscaled w K) ∘ T) (n : ℕ) :
    Spread (c/Slots.span (Fin n)) w (Slots.prefactor (Fin n) A c * (2*C)^n)
      (twinTensor Q V (n:=n)) := by
  subst V
  intro z i j'
  let H := centeredRead Q T (unscaled w K)
  have hl := (h.undo hw).localKernel.centered Q T hw (by positivity) ht
  have hu : Slots (fun l : Fin n => fun r => H r (z (l,false),z (l,true)))
      (fun l => z (l,false)) (fun l => z (l,true)) w (A*w) (2*(w^4*(C/w^6))/w^4) c := by
    constructor
    · exact fun _ => hl.meas _
    · exact fun _ _ => hl.slope hw _ _ _
    intro R hr l r t hx
    rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity)]
    exact hl.localize hr hx _
  have hn := hu.every hw hc (by positivity) ha hs ht i.1 j'.1 (!i.2) (!j'.2)
  have hh : ∀ i : Fin n × Bool, (if !i.2 then z (i.1,false) else z (i.1,true)) = z i := by
    rintro ⟨l,_|_⟩ <;> rfl
  dsimp only at hn
  rw [hh i,hh j',Fintype.card_fin,show 2*(w^4*(C/w^6))/w^4 = 2*C/w^6 by field_simp; ring,
    div_pow,←mul_div_assoc,←pow_mul] at hn
  exact hn

end Critical.Shield.Reset.Comparison
end
