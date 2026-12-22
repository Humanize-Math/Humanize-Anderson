import Critical.AnnulusStrongBase

/-! Essential separability and strong measurability on each safe prefix. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularSafeStrongBaseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 330000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical

namespace Room

variable (h : s.Room w)
local instance annularSafeStrongSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularSafeStrongBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}





open TopologicalSpace

private theorem matching_set {Z : Type} [MeasurableSpace Z] {T : Z → Operator}
    (h : ∀ u, Measurable (fun ω => T ω u))
    {S : Set Operator} (hc : IsClosed S) (hs : IsSeparable S) :
    MeasurableSet (T ⁻¹' S) := by
  obtain ⟨U,hU,hcount,hd⟩ := hs.exists_countable_dense_subset
  letI : Countable U := hcount.to_subtype
  have he : T ⁻¹' S =
      ⋂ n : ℕ, ⋃ J : U, {ω | ‖T ω - J.val‖ < 1 / ((n:ℝ) + 1)} := by
    ext ω
    simp only [Set.mem_preimage,Set.mem_iInter,Set.mem_iUnion,Set.mem_setOf_eq]
    constructor
    · intro hω n
      obtain ⟨J,hJ,hj⟩ := Metric.mem_closure_iff.mp (hd hω)
        (1 / ((n:ℝ) + 1)) (by positivity)
      rw [dist_eq_norm] at hj
      exact ⟨⟨J,hJ⟩,hj⟩
    · intro hh
      apply hc.closure_subset_iff.mpr hU
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨J,hj⟩ := hh n
      exact ⟨J,J.property,by rw [dist_eq_norm]; exact hj.trans hn⟩
  rw [he]
  apply MeasurableSet.iInter
  intro n
  apply MeasurableSet.iUnion
  intro J
  exact measurableSet_lt (RandomPrincipal.measurable_norm (fun ω => T ω - J.val)
    (fun u => (h u).sub_const (J.val u))) measurable_const

theorem strong_of_separable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} {T : Z → Operator}
    (h : ∀ u, Measurable (fun ω => T ω u)) {S : Set Operator} (hs : IsSeparable S)
    (he : ∀ᵐ z ∂μ, T z ∈ S) : AEStronglyMeasurable T μ := by
  let q := T ⁻¹' closure S
  have hq : MeasurableSet q := matching_set h isClosed_closure hs.closure
  let F := q.indicator T
  have ht : Measurable F := by
    apply measurable_of_isClosed
    intro s hc
    have hu : MeasurableSet (T ⁻¹' (s ∩ closure S)) :=
      matching_set h (hc.inter isClosed_closure) (hs.closure.mono inter_subset_right)
    have hv : F ⁻¹' s = (T ⁻¹' (s ∩ closure S)) ∪ (qᶜ ∩ (fun _ : Z => (0:Operator)) ⁻¹' s) := by
      ext z
      by_cases hz : T z ∈ closure S
      · have hz' : z ∈ q := hz
        simp only [Set.mem_preimage,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,hz',hz,
          F,Set.indicator_of_mem,not_true_eq_false,and_true,false_and,or_false]
      · have hz' : z ∉ q := hz
        simp only [Set.mem_preimage,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff,hz',hz,
          F,Set.indicator_of_not_mem,not_false_eq_true,and_false,true_and,false_or]
    rw [hv]
    exact hu.union (hq.compl.inter (hc.measurableSet.preimage measurable_const))
  have hh : T =ᵐ[μ] F := he.mono fun _ hz => (indicator_of_mem (show _ ∈ q from subset_closure hz) T).symm
  exact aestronglyMeasurable_iff_aemeasurable_separable.mpr
    ⟨⟨F,ht,hh⟩,S,hs,he⟩

theorem derivative_support (π : ℕ → H →L[ℝ] RealTorusL2) (hj : j ≤ s.grid.k) :
    ∃ S : Set Operator, IsSeparable S ∧ ∀ᵐ z ∂ν₀,
      h.good j z → ∀ d : H, h.jointRate π j z d ∈ S := by
  induction j with
  | zero =>
    exact ⟨Set.range multiplication,isSeparable_range multiplication.continuous,
      (h.initial_almost π).mono fun _ hz hs => hz hs.1⟩
  | succ i ih =>
    obtain ⟨S,hS,he⟩ := ih (Nat.le_of_succ_le hj)
    let G (q : Operator × Operator) := q.1 + q.2
    have hg : Continuous G := continuous_fst.add continuous_snd
    refine ⟨G '' (S ×ˢ Set.range (s.update i)),(hS.prod
      (isSeparable_range (s.update i).continuous)).image hg,?_⟩
    filter_upwards [he,h.change_almost π (show i<s.grid.k from hj)] with z hz ht
    intro hs d
    obtain ⟨q,hq⟩ := ht (hs.2 i (Nat.lt_succ_self i)) d
    exact ⟨(_,s.update i q),⟨hz ⟨hs.1,fun k hk =>
      hs.2 k (Nat.lt_succ_of_lt hk)⟩ d,⟨q,rfl⟩⟩,hq.symm⟩

theorem derivative_meas [SecondCountableTopology H] (π : ℕ → H →L[ℝ] RealTorusL2)
    (hj : j ≤ s.grid.k) {U : (ℕ → Ω) → H} (hm : AEStronglyMeasurable U ν₀) :
    AEStronglyMeasurable (fun z => h.jointRate π j z (U z))
      ((ν₀).restrict (h.safe j)) := by
  obtain ⟨V,hV,hv⟩ := h.field_version π hj hm
  obtain ⟨S,hS,hs⟩ := h.derivative_support π hj
  refine (strong_of_separable (μ:=(ν₀).restrict (h.safe j)) hV hS ?_).congr (ae_restrict_of_ae hv)
  filter_upwards [ae_restrict_of_ae hv,ae_restrict_of_ae hs,
    ae_restrict_mem (h.safe_meas hj)] with z hz hh he
  rw [hz]
  exact hh (h.safe_good he) _

end Room
end Gauge
end Critical.Shield.Method.Vary

