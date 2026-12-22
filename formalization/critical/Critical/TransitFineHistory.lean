import Critical.AnnulusEvenMany
import Critical.TransitPointJet

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFineHistoryInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Tangent

namespace Room

variable (h : s.Room w)
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

/-- The good-set derivative inherits the deterministic finite-difference
bound, without replacing the amplification rate by the global jet rate. -/
theorem history_derivative (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k)
    (v : Input) :
    ∀ᵐ z ∂((ν₀).restrict (h.safe j)), ‖h.jet v s.surface j z‖ ≤
      Real.exp (historyExponent m*A)*(‖v‖*s.reserve + ‖h.initialJet v s.surface z‖) := by
  let t (n : ℕ) := 1/((n:ℝ)+1)
  let p n := (w,t n)
  have hn (n) : t n ≠ 0 := by unfold t; positivity
  have hp : Tendsto p atTop (offsets w) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.prodMk_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat,.of_forall hn⟩
  have h₀ := (ae_restrict_mem (μ:=ν₀) (h.safe_meas hj)).mono fun _ hz => h.safe_good hz
  have ht := path_differential v hw s.surface_coupled hj h₀
  have hb := initial_differential v hw s.surface_coupled (h₀.mono fun _ hz => hz.1)
  filter_upwards [ht p hp,hb p hp] with z hz hy
  refine le_of_tendsto_of_tendsto hz.norm
    ((tendsto_const_nhds.add hy.norm).const_mul _) ?_
  filter_upwards [((offsets_move v).comp hp).eventually hw] with n hu
  change s.Room (w + t n • v) at hu
  let R := s.potentialAt 0 (w+t n • v) z - s.potentialAt 0 w z
  have h₁ : ‖s.potentialAt j (w+t n • v) z - s.potentialAt j w z‖ ≤
      Real.exp (historyExponent m*A)*(dist (w+t n • v) w*s.reserve + ‖R‖) := by
    rw [hu.potential,h.potential]
    refine history_exp hu h z hj (le_add_of_nonneg_right (norm_nonneg _)) ?_
    have hs := s.reserve_pos
    rw [show R = hu.source.V (restore W z) - h.source.V (restore W z) by
      unfold R; rw [hu.potential,h.potential]; rfl]
    exact le_add_of_nonneg_left (by positivity)
  change ‖(t n)⁻¹ • (s.potentialAt j (w+t n • v) z - s.potentialAt j w z)‖ ≤
    Real.exp (historyExponent m*A)*(‖v‖*s.reserve + ‖(t n)⁻¹ • R‖)
  rw [_root_.norm_smul (t n)⁻¹ (s.potentialAt j (w+t n • v) z - s.potentialAt j w z),
    _root_.norm_smul (t n)⁻¹ R]
  refine (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans_eq ?_
  rw [dist_eq_norm,add_sub_cancel_left,_root_.norm_smul (t n) v,norm_inv,mul_left_comm,
    mul_add,← mul_assoc ‖t n‖⁻¹,← mul_assoc ‖t n‖⁻¹,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn n)),one_mul]

theorem history_bound {p : ℕ} (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hj : j ≤ s.grid.k)
    {v : Input} (hv : ‖v‖ ≤ Real.exp (8*A)) (hg : ‖w.2.1.2.1‖ ≤ 1)
    (hF : Even.Bound ν₀ p h.firstWeight (Real.exp (9*A))) :
    Even.Bound ((ν₀).restrict (h.safe j)) p (h.jet v s.surface j)
      (Real.exp ((historyExponent m+17)*A)) := by
  have he := (hF.mono_measure (Measure.restrict_le_self (s:=h.safe j))).weighted
    (Real.exp_pos (historyExponent m*A + 8*A)).le (h.jet_meas hw hj v)
  have hs : Real.exp (historyExponent m*A+8*A)*Real.exp (9*A) =
      Real.exp ((historyExponent m+17)*A) := by rw [← Real.exp_add]; ring_nf
  rw [← hs]
  apply he
  filter_upwards [h.history_derivative hw hj v] with z hz
  rw [Real.norm_of_nonneg (h.firstWeight_nn z),Real.exp_add,mul_assoc]
  exact hz.trans (mul_le_mul_of_nonneg_left ((h.initial_size hg v z).trans
    (mul_le_mul_of_nonneg_right hv (h.firstWeight_nn z))) (Real.exp_pos _).le)

end Room

end Gauge
end Critical.Shield.Method.Vary
