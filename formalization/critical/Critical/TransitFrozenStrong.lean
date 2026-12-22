import Critical.TransitFrozenMotion
import Critical.AnnulusStrongGood

/-! A true noise variation, including the fresh slot, has a derivative
in the range of the bounded insertion map on each safe level. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFrozenStrongFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000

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
local instance transitFrozenStrongSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance transitFrozenStrongBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {π : ℕ → H →L[ℝ] RealTorusL2} {θ : ℕ → ℝ} {a : ℕ → ℕ → Ω} {z : ℕ → Ω}
  {D : Operator} {d : H}



namespace FrozenLeg
variable {h} (l : h.FrozenLeg j z θ a D) (hj : j < s.grid.k)

private def tested (h : s.Room w) (j : ℕ) (u : ℕ → Ω) : Choice Unit where
  F _ := h.frozenOutput j u
  measurable := ((h.frozenNode j).measurable.comp measurable_prodMk_left).comp measurable_snd
  range _ := (h.frozenNode j).range _

include l hj in
theorem moving_chord (hs : h.FrozenClean j z)
    (hu : ∃ r, Chord θ (fun n => auxiliary s j (a n)) (fun _ => auxiliary s j z)
      (auxiliary s j z) r) :
    ∃ r, Tendsto (fun n => (θ n)⁻¹ • (h.frozenMask j (a n)-h.frozenMask j z)) atTop (𝓝 r) := by
  obtain ⟨C,_,hc⟩ := l.output_bound hj
  have hf : ∀ x, Tendsto (fun n => h.frozenOutput j (a n) x) atTop (𝓝 (h.frozenOutput j z x)) := by
    intro x
    have he := l.small.abs.mul_const C
    rw [abs_zero,zero_mul] at he
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hc,he.eventually (gt_mem_nhds hε)] with n hn he'
    rw [Real.dist_eq]
    exact (hn x).trans_lt he'
  have hd := m.d.spread_chord (Real.sqrt_pos.mpr (s.grid.pos (j+1)))
    (a := fun n => tested h j (a n)) (b := fun _ => tested h j z) (c := tested h j z)
    () l.ne hf (fun _ => tendsto_const_nhds) (l.output_vel hj hs) hc
  obtain ⟨r,hr⟩ := hu
  obtain ⟨t,ht⟩ := hd.active hr
  refine ⟨t,ht.vel.congr fun n => ?_⟩
  rw [h.frozenMask_eq j (a n),h.frozenMask_eq j z]
  rfl

include l hj in
theorem change {V : Operator} (r : h.FrozenLeg (j+1) z θ a V) (hs : h.FrozenClean j z)
    (hu : ∃ r, Chord θ (fun n => auxiliary s j (a n)) (fun _ => auxiliary s j z)
      (auxiliary s j z) r) :
    ∃ q, V = D + s.update j q := by
  obtain ⟨t,ht⟩ := l.moving_chord hj hs hu
  refine ⟨t,?_⟩
  have hh := ((s.update j).continuous.tendsto _).comp ht
  apply r.slope.unique
  intro x y
  have hc : Continuous (fun A : Operator => ⟪A x,y⟫_ℂ) :=
    (continuous_id.clm_apply continuous_const).inner continuous_const
  have hv := (l.slope x y).add ((hc.tendsto _).comp hh)
  rw [ContinuousLinearMap.add_apply,inner_add_left]
  refine hv.congr fun n => ?_
  dsimp only
  rw [h.frozen_evolve j (a n),h.frozen_evolve j z,add_sub_add_comm,smul_add,
    ContinuousLinearMap.add_apply,inner_add_left]
  simp only [Function.comp_apply,map_smul,map_sub,Nat.add_sub_cancel]

end FrozenLeg
variable (π : ℕ → H →L[ℝ] RealTorusL2)

theorem frozen_initial_almost :
    ∀ᵐ z ∂ν₀, h.Dry z → ∀ d : H, h.frozenNoise π 0 z d ∈ Set.range multiplication := by
  have hp := (h.frozen_observed π (Nat.zero_le _)).and (h.accurate 0)
  filter_upwards [hp] with z hz
  intro hs d
  obtain ⟨θ,a,ht,ha,ch⟩ := restricted_path (h.shifts_tape 0) (h.measured_tape 0) hp
    (h.tape 0 z) (h.combined π 0 d)
  have l := h.frozen_leg (Nat.zero_le _) hz.1 (fun n => (ha n).1) ht ch
  have hl : h.Leg 0 z θ a (h.frozenNoise π 0 z d) := by
    refine ⟨l.ne,l.small,?_,?_⟩
    · simpa only [h.frozen_zero] using l.price
    · simpa only [h.frozen_zero] using l.slope
  exact ⟨_,(h.initial_range hl hs (h.raw_initial_chord hz.2 (fun n => (ha n).2) ch)).symm⟩

theorem frozen_change_almost (hj : j<s.grid.k) :
    ∀ᵐ z ∂ν₀, h.FrozenClean j z → ∀ d : H,
      ∃ q, h.frozenNoise π (j+1) z d = h.frozenNoise π j z d + s.update j q := by
  have hp : ∀ᵐ z ∂ν₀, h.FrozenObserved π hj.le z ∧
      h.FrozenObserved π (show j+1 ≤ s.grid.k from hj) z ∧ h.Accurate (j+1) z :=
    (h.frozen_observed π hj.le).and ((h.frozen_observed π (show j+1 ≤ s.grid.k from hj)).and (h.accurate (j+1)))
  filter_upwards [hp] with z hz
  intro hs d
  obtain ⟨θ,a,ht,ha,ch⟩ := restricted_path (h.shifts_tape (j+1)) (h.measured_tape (j+1)) hp
    (h.tape (j+1) z) (h.combined π (j+1) d)
  have h₁ := h.frozen_leg hj.le hz.1 (fun n => (ha n).1) ht (h.previous ch)
  have h₂ := h.frozen_leg (show j+1 ≤ s.grid.k from hj) hz.2.1 (fun n => (ha n).2.1) ht ch
  exact h₁.change hj h₂ hs (h.variable_auxiliary hz.2.2 (fun n => (ha n).2.2) ch)

open TopologicalSpace

theorem frozen_derivative_support (π : ℕ → H →L[ℝ] RealTorusL2) (hj : j ≤ s.grid.k) :
    ∃ S : Set Operator, IsSeparable S ∧ ∀ᵐ z ∂ν₀,
      h.frozenGood j z → ∀ d : H, h.frozenNoise π j z d ∈ S := by
  induction j with
  | zero =>
    exact ⟨Set.range multiplication,isSeparable_range multiplication.continuous,
      (h.frozen_initial_almost π).mono fun _ hz hs => hz hs.1⟩
  | succ i ih =>
    obtain ⟨S,hS,he⟩ := ih (Nat.le_of_succ_le hj)
    let G (q : Operator × Operator) := q.1 + q.2
    have hg : Continuous G := continuous_fst.add continuous_snd
    refine ⟨G '' (S ×ˢ Set.range (s.update i)),(hS.prod
      (isSeparable_range (s.update i).continuous)).image hg,?_⟩
    filter_upwards [he,h.frozen_change_almost π (show i<s.grid.k from hj)] with z hz ht
    intro hs d
    obtain ⟨q,hq⟩ := ht (hs.2 i (Nat.lt_succ_self i)) d
    exact ⟨(_,s.update i q),⟨hz ⟨hs.1,fun k hk =>
      hs.2 k (Nat.lt_succ_of_lt hk)⟩ d,⟨q,rfl⟩⟩,hq.symm⟩

theorem frozen_derivative_meas [SecondCountableTopology H] (π : ℕ → H →L[ℝ] RealTorusL2)
    (hj : j ≤ s.grid.k) {U : (ℕ → Ω) → H} (hm : AEStronglyMeasurable U ν₀) :
    AEStronglyMeasurable (fun z => h.frozenNoise π j z (U z))
      ((ν₀).restrict (h.frozenSafe j)) := by
  obtain ⟨V,hV,hv⟩ := h.frozen_field_version π hj hm
  obtain ⟨S,hS,hs⟩ := h.frozen_derivative_support π hj
  refine (strong_of_separable (μ:=(ν₀).restrict (h.frozenSafe j)) hV hS ?_).congr (ae_restrict_of_ae hv)
  filter_upwards [ae_restrict_of_ae hv,ae_restrict_of_ae hs,
    ae_restrict_mem (h.frozenSafe_meas hj)] with z hz hh he
  rw [hz]
  exact hh (h.frozenSafe_good he) _


namespace RawMotion
variable [StandardBorelSpace Ω] [Nonempty Ω]
  {Γ I : Type} [MeasurableSpace Γ] {h} (d : h.RawMotion j Γ I)

theorem frozen_strong {l : ℕ} (hl : l ≤ s.grid.k) :
    AEStronglyMeasurable (d.frozen l) ((ν₀).restrict (h.frozenSafe l)) :=
  h.frozen_derivative_meas (Channel.coord (j+1)) hl d.measured

theorem frozen_moment {k : ℕ} (hk : k ≠ 0) {l : ℕ} (hl : l ≤ s.grid.k) :
    MemLp (d.frozen l) k ((ν₀).restrict (h.frozenSafe l)) := by
  have he : MemLp (d.perturb.average (d.offset : Measure Γ)) k ν₀ :=
    d.measures.moment W (d.pairs.stencil j) hk
  apply (he.restrict (h.frozenSafe l)).of_le_mul
    (c:=(motionBudget s:ℝ) * ‖h.combined (Channel.coord (j+1)) l‖) (d.frozen_strong hl)
  filter_upwards with z
  exact ((h.frozenNoise (Channel.coord (j+1)) l z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (h.frozenNoise_bound (Channel.coord (j+1)) hl z) (norm_nonneg _))

end RawMotion
end Room

end Gauge
end Critical.Shield.Method.Vary
