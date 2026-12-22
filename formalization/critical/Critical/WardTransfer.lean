import Critical.WardComplex

/-! The integration-by-parts recurrence transferred to the original
complex Gaussian modes, simultaneously at every order. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Ward
open PAM4D FixedMass MeasureTheory
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 150000
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {J : Type} [DecidableEq J] {s : Finset J} {j : J}
  {F G H : J → Ω → ℂ} {A B D : Ω → ℂ}
variable {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
local notation "ν" => (P : Measure Ω)

theorem Identity.transfer [Fintype J] (h : Identity μ A F)
    (ha : A =ᵐ[μ] B) (hf : ∀ j, F j =ᵐ[μ] G j) : Identity μ B G := by
  have hp (s : Finset J) : slots F s =ᵐ[μ] slots G s := by
    filter_upwards [ae_all_iff.mpr hf] with x hx
    exact Finset.prod_congr rfl fun j _ => hx j
  have ht (s) : tested A F s =ᵐ[μ] tested B G s := ha.mul (hp s)
  refine ⟨fun s => (h.plain s).congr (hp s),fun s => (h.marked s).congr (ht s),?_⟩
  intro s
  rw [← integral_congr_ae (ht s),h.ward]
  exact Finset.sum_congr rfl fun l _ =>
    congrArg₂ (·*·) (integral_congr_ae (ht {l})) (integral_congr_ae (hp (s.erase l)))

open TwoLoop.Return
variable (φ : UnitTorusMollifier) (i : Cutoff)
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

theorem mode_eq (k : Grid 4) :
    mixed W (averaged φ k i.positive false) (averaged φ k i.positive true) =ᵐ[ν] ξ φ W i k := by
  filter_upwards [noise_component φ W i k false,noise_component φ W i k true] with x hr hi
  simp only [mixed,mix,lift,← hr,← hi,modeComponentValue,Bool.false_eq_true,if_false,if_true]
  rw [mul_comm Complex.I,Complex.re_add_im]

theorem mode_identity [Fintype J] (k : Grid 4) (f : J → Grid 4) :
    Identity ν (ξ φ W i k) (fun l => ξ φ W i (f l)) := by
  exact (complex_identity W _ _ (fun l => averaged φ (f l) i.positive false)
    (fun l => averaged φ (f l) i.positive true)).transfer
    (mode_eq W φ i k) (fun l => mode_eq W φ i (f l))

theorem mode_integral [Fintype J] (k : Grid 4) (f : J → Grid 4) (s : Finset J) :
    (∫ x, ξ φ W i k x * ∏ l ∈ s, ξ φ W i (f l) x ∂ν) =
      ∑ l ∈ s, rawCov φ W i k (f l) *
        (∫ x, ∏ u ∈ s.erase l, ξ φ W i (f u) x ∂ν) := by
  simpa only [summand,slots,tested,Finset.prod_singleton,rawCov]
    using (mode_identity W φ i k f).ward s

end Critical.Trajectory.FirstContact.Outer.Ward
