import Critical.AnnulusFreeCrudeGood

/-! Simultaneous off-diagonal and remote-noise estimates for the physical
screened kernel. The exceptional set does not depend on the input direction
or the number of retained noise coordinates. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance gradientPowerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1200000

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

variable [StandardBorelSpace Ω] [Nonempty Ω]


open Spatial.Quartic

open Board Channel


variable {h} {n k : ℕ} {a : Contact (ℕ → Ω) β} {κ r Y G : ℝ} {z : ℕ → Ω}


open private jump_gain from Critical.AnnulusFreeCrudeGood
open Local FreeSum Even Metric
local notation "Atom" => UnitTorus × UnitTorus
local instance gradientPowerSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance gradientPowerBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

def GlobalJump (h : s.Room w) (n k : ℕ) (z : ℕ → Ω) (a : Contact (ℕ → Ω) β)
    (κ r G : ℝ) : Prop :=
  ∀ (p : Atom) (u : Directions n),
    ‖Reading.jump a z (h.jointRate (coord n) k z u) p‖ ≤
      G * ‖u‖ * Real.exp (-(2*κ)*(dist p.1 p.2/r))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem global_jump (h : s.Room w) (n : ℕ) (hk : k ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe k →
      ∀ (a : Contact (ℕ → Ω) β) {κ r Y T : ℝ}, 0 < κ → 0 < r → a.S = r^2 → 0 ≤ Y → Y ≤ T →
        h.GradientCharges (coord n) k z a (show 0 < a.S/16 by linarith only [a.positive])
          κ r (Y/r^6) (fun x u => beams n x (2*r) u) (4*r) →
        h.GlobalJump n k z a κ r T := by
  filter_upwards [h.gradient_charges (coord n) hk] with z hz
  intro hs a κ r Y T hκ hr ha hY hT hc p u
  obtain ⟨hall,_⟩ := hz hs a (show 0 < a.S/16 by linarith only [a.positive])
    hκ.le hr (show 0 ≤ Y/r^6 by positivity) (show 2*r ≤ 4*r by linarith) hc
  have he : a.S^3*(Y/r^6) = Y := by rw [ha,←pow_mul]; norm_num; field_simp
  rw [pulse_jump_eq]
  have hp := a.positive
  refine (mul_le_mul_of_nonneg_left (hall u p) (by positivity : 0 ≤ a.S^3)).trans ?_
  rw [← mul_assoc,← mul_assoc,he]
  gcongr

theorem joint_gradient {u : ℝ} (g : SensorSetup W φ m B K u)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {δ : ℝ}, 0 < δ →
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ N in atTop, ∀ {A : ℝ}, N ≤ A → A ≤ 2*N →
    ∀ {s : Gauge W φ m B A} {x : State} (h : s.Room (-A,x,0)) {t : ℝ} (y : s.Shot t),
      t ≤ -β*A → (-A,x,0) ∈ Plate β J A → 0 < x.2.1 →
      Through (s.sample x) P (-β*A) (2*R) → h.data.i.ε * φ.radius ≤ Real.exp t →
      let k := s.grid.firstFace t
      ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ Real.exp (-256*(2*(frozenExponent q m.H K*A))) ∧
        ∀ n : ℕ, k < n → ∀ᵐ z ∂(ν₀).restrict (h.safe k), z ∉ E →
          h.GlobalJump n k z (h.contact y.bound y.arc) κ (Real.exp t) (x.2.1*N^δ) ∧
          h.LocalJump n k z (h.contact y.bound y.arc) κ (Real.exp t) (x.2.1*N^δ) := by
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (jump_samples g hB family hT hh hδ hβ)] with R hj
  filter_upwards [ht.eventually hj] with J hdata
  intro δ hd
  let θ := min δ 1
  have hθ : 0 < θ := lt_min hd zero_lt_one
  obtain ⟨C,c,hC,hc,h₀⟩ := hdata hθ (min_le_right _ _)
  have hk : 0 < c/8 := by positivity
  refine ⟨c/8,hk,?_⟩
  obtain ⟨T,hT'⟩ := eventually_atTop.1 (h₀.and (gradient_budget q.setup φ hk hθ C 1))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (1/β),eventually_ge_atTop (2:ℝ),
    (tendsto_rpow_atTop (show 0 < δ/2 by positivity)).eventually
      (eventually_ge_atTop (Real.exp (4*(c/8))))] with N hn hn' hN hex
  intro A ha ha' s x h t y hy hP hg hrun hε k
  obtain ⟨ht',_,_,_,hG,_,hcol,_⟩ := hT' A (hn.trans ha)
  have hx : Trajectory.Body.Safe β (2*J) A x := by
    have h₁ : Trajectory.Body.Safe β (2*J) (- -A) x := hP.2.2
    rwa [neg_neg] at h₁
  obtain ⟨E,hE,hμ,hz⟩ := ht' h y.bound y.arc hy rfl hx hrun
  refine ⟨E,hE,hμ,?_⟩
  intro n hn₀
  letI : NeZero n := ⟨Nat.ne_of_gt ((Nat.zero_le k).trans_lt hn₀)⟩
  have hb : 1 ≤ β*A := (div_le_iff₀' q.beta).mp (hn'.trans ha)
  obtain ⟨hu₀,hu₁,hu₂,_⟩ := h.pulse_scale y.bound y.arc hy rfl hb
  have hr := Real.exp_pos t
  have hs := hu₂.trans (le_mul_of_one_le_left hr.le (by norm_num : (1:ℝ) ≤ 2))
  filter_upwards [hz n hn₀,ae_restrict_mem (h.safe_meas y.bound),ae_restrict_of_ae
    (h.local_jump n y.bound),ae_restrict_of_ae (h.global_jump n y.bound)] with z hz' hsafe hjump hall he
  obtain ⟨hcharge⟩ := (hz' he).charges y.bound hr hu₀ hu₁ hs hε hc hg.le hC hG hcol
  have hgain := jump_gain hd hθ (min_le_left _ _) hN ha ha' hg.le hex
  have hnn := mul_nonneg hg.le (pow_nonneg hG 3)
  exact ⟨hall hsafe _ hk hr hu₁ hnn
    ((le_mul_of_one_le_left hnn (Real.one_le_exp_iff.mpr (by positivity))).trans hgain) hcharge,
    (hjump hsafe _ hk hr hu₁ hnn hcharge).mono hgain⟩

end Room
end Gauge
end Critical.Shield.Method.Vary

