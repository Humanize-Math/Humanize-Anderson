import PaperAlignment.CommonPhiBornTrace

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance commonPhiBornDyadicFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 790000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open ProbabilityTheory
variable {C : ℝ}
attribute [local instance] Critical.fourier_separable
open Readout
namespace ScreenCost
variable {U t θ w : ℝ}

theorem trace_bound_geometric (h : matrixCube Q (1/8)) (s : Finset (Grid 4))
    (hC : 0 ≤ C) (hc : ∀ t : ℝ, 0 < t → t ≤ 1 →
      ∑ k ∈ s, freeHeatSymbol t (massiveFrequency 1 k) ≤ C*(1/t^2))
    (ht : 0 < t) (hU : t ≤ U) (hv : U ≤ 1) (l : ℕ) (hl : U ≤ 2^l*t) :
    0 ≤ trace φ i Q s U - trace φ i Q s t ∧
    trace φ i Q s U - trace φ i Q s t ≤ 8*C/t := by
  induction l generalizing t with
  | zero =>
    rw [pow_zero,one_mul] at hl
    rw [←hU.antisymm hl,sub_self]
    exact ⟨le_rfl,by positivity⟩
  | succ l ih =>
    have hh := trace_step φ i h s hc ht hU
    rcases le_or_gt U (2*t) with hu|hu
    · exact ⟨(hh hu hv).1,(hh hu hv).2.trans (by gcongr; norm_num)⟩
    have ha := trace_step φ i h s hc ht (by linarith only [ht] : t ≤ 2*t) le_rfl (hu.le.trans hv)
    have hb := ih (t:=2*t) (by positivity) hu.le (by rw [pow_succ,mul_assoc] at hl; exact hl)
    have he : 8*C/(2*t)+4*C/t=8*C/t := by field_simp; ring
    constructor
    · linarith only [ha.1,hb.1]
    linarith only [ha.2,hb.2,he]

theorem trace_all :
    ∃ B ≥ (0:ℝ), ∀ (i : Cutoff) (Q : KineticMatrix), matrixCube Q (1/8) →
      ∀ (t U : ℝ), 0 < t → t ≤ U → U ≤ 1 →
      ∀ (s : Finset (Grid 4)), |trace φ i Q s U - trace φ i Q s t| ≤ B/t := by
  obtain ⟨C,hC,hc⟩ := TwoLoop.Return.trace_bound
  refine ⟨8*C,by positivity,?_⟩
  intro i Q h t U ht hU hu s
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (U/t) (by norm_num : (1:ℝ) < 2)
  have he := trace_bound_geometric φ i h s hC (hc s) ht hU hu l
    ((div_lt_iff₀ ht).mp hl).le
  rw [abs_of_nonneg he.1]
  exact he.2

end ScreenCost
end Critical.Trajectory.FirstContact.Outer
