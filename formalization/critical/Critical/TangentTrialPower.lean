import Critical.TangentDuoCrudeReady
import Critical.AnnulusEvenBoard
import Critical.AnnulusBallWidth

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance jointTrialPowerInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 920000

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

open Shot
open scoped ContinuousMap

open VaryMatrix Tangent
namespace Room
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "n₀" => (⌊A⌋₊:ℝ)


variable {x : State} {k n : ℕ} {t : ℝ} {a : s.Room w}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open Tangent.Even

theorem firstWeight_le_width (z : ℕ → Ω) : h.firstWeight z ≤ h.width z := by
  have ht : s.startTime ≤ 1 := s.grid.start.ge.trans (s.grid.unit 0 (Nat.zero_le _))
  unfold firstWeight width
  gcongr
  exact (le_div_iff₀ s.startTime_pos).mpr (mul_le_of_le_one_right (norm_nonneg _) ht)

theorem trial_jet (hd : CrudeReady m B A (n+2)) (hk : k ≤ s.grid.k)
    (hg : ‖w.2.1.2.1‖ ≤ 1) {z : ℕ → Ω}
    (hfull : ∀ c : ℝ, ∀ i < k, a.feasible z c n i = Set.univ) (v : Input) :
    let Y := (A^2)^(n+1)*(‖v‖*a.width z)
    s.reserve*‖v.2.1‖ ≤ Y ∧ ‖a.jet v s.surface k z‖ ≤ Y := by
  intro Y
  have hi := (a.initial_size hg v z).trans (mul_le_mul_of_nonneg_left
    (a.firstWeight_le_width z) (norm_nonneg _))
  have hr := mul_nonneg (norm_nonneg v) s.reserve_pos.le
  have h₁ := (le_add_of_nonneg_right (norm_nonneg _)).trans hi
  have h₂ := (le_add_of_nonneg_left hr).trans hi
  have hy := hr.trans h₁
  refine ⟨?_,(a.crude_velocity_bound hk h₂ h₁ hfull).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (zero_le_one.trans (crudePriceStep_one m k)) (crude_step_sq hk hd.one hd.depth) _) hy)⟩
  rw [mul_comm]
  exact ((mul_le_mul_of_nonneg_right ((norm_fst_le v.2).trans (norm_snd_le v))
    s.reserve_pos.le).trans h₁).trans
      (le_mul_of_one_le_left hy (one_le_pow₀ (one_le_pow₀ hd.one)))

theorem trial_power (s : Gauge W φ m B A) (hd : CrudeReady m B A (n+2)) :
    (A^2)^(n+1)*(A^5/s.startTime) ≤ crudePower A (n+2) := by
  have hs : 1/s.startTime ≤ s.reserve :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_left q.setup.bound) s.startTime_pos.le
  have hr := (hs.trans (crude_reserve s)).trans
    (mul_le_mul_of_nonneg_right hd.reserve (Real.exp_pos _).le)
  calc
    _ = (A^2)^(n+1)*(A^5*(1/s.startTime)) := by rw [mul_one_div]
    _ ≤ (A^2)^(n+1)*(A^5*(A*Real.exp (2*A))) := by have := s.pos; gcongr
    _ = _ := by unfold crudePower; rw [← pow_mul]; ring

theorem CrudeReady.trial_sandwich (hd : CrudeReady m B A (n+2))
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (hg : ‖w.2.1.2.1‖ ≤ 1)
    (hm : Bound ν₀ 128 a.width (A^5/s.startTime))
    (hk : k ≤ s.grid.k) (ht : t ∈ s.grid.arc k) (v : Input)
    {F : Set (ℕ → Ω)} (hF : MeasurableSet F)
    (hchain : ∀ z ∉ F, ∀ c : ℝ, ∀ i < k, a.feasible z c n i = Set.univ)
    (p : UnitTorus × UnitTorus) :
    let b := a.contact hk ht
    Capped ((ν₀).restrict (a.safe k ∩ Fᶜ)) 128 (fun z =>
      Reading.report b.positive (Shot.sandwich b z v.2.1 (a.tangentJet k z v)) p)
        ((Real.exp t)^2 * (Real.exp ((2+β/8)*A)*‖v‖)) := by
  intro b
  let L := b.S*(2*sandwichPrice β)*(A^2)^(n+1)*‖v‖
  have hp := sandwichPrice_nonneg q.beta
  have hb := b.positive
  have hl : 0 ≤ L := by unfold L; positivity
  have h₃ : b.S = (Real.exp t)^2 := by change (Real.exp (-(-t)))^2 = _; rw [neg_neg]
  have hsize := hm.scale L
  rw [Real.norm_of_nonneg hl] at hsize
  refine ⟨_,(hsize.mono ?_).mono_measure Measure.restrict_le_self,?_⟩
  · calc
      _ = b.S * ((2*sandwichPrice β)*((A^2)^(n+1)*(A^5/s.startTime))*‖v‖) := by unfold L; ring
      _ ≤ _ := by
        rw [← h₃]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (trial_power s hd) (by positivity)).trans hd.absorb)
          (norm_nonneg _)) hb.le
  · have hh := (ae_restrict_iff' (a.safe_meas hk)).mp (a.tangentJet_eq hw hk v)
    filter_upwards [ae_restrict_mem ((a.safe_meas hk).inter hF.compl),ae_restrict_of_ae hh]
      with z hz ht'
    rw [ht' hz.1]
    obtain ⟨h₁,h₂⟩ := trial_jet hd hk hg (hchain z hz.2) v
    refine (a.sandwich_contact hk ht z v.2.1 (a.jet v s.surface k z) p).trans
      ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (mul_nonneg hp hb.le)).trans ?_)
    change _ ≤ L*a.width z
    unfold L
    exact le_of_eq (by ring)

end Room
end Gauge
end Critical.Shield.Method.Vary
