import PaperAlignment.PowerMarkedPhysical

/-! A bound for the complete history on every sample, before making any exclusions. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance markedCrudeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 180000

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
set_option Elab.async false
open Shot Alarm.OffBall
variable {η C T t : ℝ} {ζ₀ : Spatial.Deep.Depth}




open Spatial.Quartic

open Board Channel

open Local FreeSum Even Metric
local notation "Atom" => UnitTorus × UnitTorus


open Shot
open private bounded_pair from PaperAlignment.PowerGradientRiesz


theorem marked_budget (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (hu : a.S ≤ 1)
    (D : UnitTorusOperator) (p : Atom) :
    ‖markedJump a z D p‖ ≤ (heatConst/β)^2*a.S*‖D‖ := by
  have ha := a.positive
  have hb := a.pos
  have hp := heat_const_nonneg
  have he (x : UnitTorus) : ‖a.G z (markedSource a x)‖ ≤ (heatConst/β)/a.S := by
    have hc : ‖markedSource a x‖ ≤ heatConst/a.S^2 := by
      have hh := heat_particle_bound a hu x
      rw [heatParticle,norm_smul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hh
      exact (le_div_iff₀' (by positivity)).mpr hh
    refine ((a.G z).le_opNorm _).trans ((mul_le_mul (a.solve z).choose_spec.2 hc
      (norm_nonneg _) (by positivity)).trans_eq ?_)
    field_simp
    ring
  rw [marked_jump_eq,norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans
    (mul_le_mul (he p.1) ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (he p.2) (norm_nonneg _))) (norm_nonneg _) (by positivity))) (by positivity)).trans_eq ?_
  field_simp
  <;> ring

theorem T_grad_marked_crude (φ : UnitTorusMollifier) (m : Method q.setup) :
    ∀ᶠ A in atTop, ∀ {s : Gauge W φ m B A} {x : State}
      (h : s.Room (-A,x,0)) {k : ℕ} (hk : k ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc k),
        t ≤ 0 → ∀ (z : ℕ → Ω) (p : Atom),
        let a := h.contact hk ht
        (∀ u : FullNoise, ‖markedJump a z (h.jointRate noiseSlot k z u) p‖ ≤
          Real.exp ((historyExponent m+17)*A)*‖u‖) ∧
        ∀ e : ℂ →L[ℝ] ℝ, ‖e‖ ≤ 1 →
          ‖h.markedGradient k z a p e‖ ≤ Real.exp ((historyExponent m+17)*A) := by
  let L := (heatConst/β)^2
  have hl : 0 ≤ L := by unfold L; positivity
  filter_upwards [coord_small (W:=W) (B:=B) φ m,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (L*(β/2)^2)),
    (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const φ.radius).eventually
      (gt_mem_nhds (show (0:ℝ)*φ.radius < 1/2 by norm_num))]
    with A ha hL hε
  intro s x h k hk t ht hu z p a
  have he : h.data.i.ε * φ.radius < 1/2 := by
    have hr : h.data.i.ε = Real.exp (-A) := by
      simpa only [neg_neg] using record_scale h.pos x
    rw [hr]
    exact hε
  have hs : a.S ≤ 1 := by
    rw [show a.S = _ from h.true_arc_time hk ht]
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr hu)
  have hc := (h.jointRate_bound (coord (k+1)) hk z).trans (ha h he _ _ hk)
  have h₁ (u : FullNoise) : ‖markedJump a z (h.jointRate noiseSlot k z u) p‖ ≤
      Real.exp ((historyExponent m+17)*A)*‖u‖ := by
    rw [h.noise_rate hk (Nat.lt_succ_self k)]
    have hb := ((h.jointRate (coord (k+1)) k z).le_opNorm (firstSlots (k+1) u)).trans
      (mul_le_mul hc (firstSlots_norm _ _) (norm_nonneg _) (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))
    refine (marked_budget a z hs _ p).trans ((mul_le_mul
      (mul_le_of_le_one_right hl hs) hb (norm_nonneg _) hl).trans ?_)
    rw [← mul_assoc,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hL
      (show 0 ≤ Shot.speed m A from (Real.exp_pos _).le)).trans_eq ?_) (norm_nonneg _)
    rw [Shot.speed,← Real.exp_add]
    congr 1
    ring
  refine ⟨h₁,?_⟩
  intro e he
  apply bounded_pair (Real.exp_pos _).le
  rw [marked_pair]
  exact ((e.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) he)).trans (h₁ _)

end Room
end Gauge
end Critical.Shield.Method.Vary
