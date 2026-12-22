import PaperAlignment.PowerLensMildColumns
import PaperAlignment.PowerLensRestart
import PaperAlignment.PowerGradient
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildPulseannFreeGradJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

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
variable {z z' : ℕ → Ω}
set_option Elab.async false
variable {k J : ℕ} {C F q₀ ρ I T : ℝ}
open Spatial.Gate

open Spatial.Fourth Tangent.FreeSum
variable {κ r a : ℝ} {i : ℕ}
local notation "τ" => s.grid.t (j+1)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₁" => Real.sqrt (τ)

open Tangent.Cylindrical.Channel

variable {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100)
theorem mild_pulse_jump_eq (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (T : UnitTorusOperator)
    (p : UnitTorus × UnitTorus) :
    ‖Reading.shortJump a hσ z T p‖ = a.S^3 * ‖physicalHeatSmoothedKernel
      (mul_pos hσ a.positive) (sandwiched a z T) p‖ := by
  have hp := a.positive
  rw [sandwiched_norm,Reading.shortJump,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (by positivity),← inner_conj_symm,Complex.norm_conj,div_eq_mul_inv,mul_assoc]
  rfl
end Room
end Gauge
end Critical.Shield.Method.Vary
end
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildLocalcrudeJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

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
local instance ulMildLocalcrudeJumpSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance ulMildLocalcrudeJumpBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩


open Channel Local FreeSum Even Metric Shot
local notation "Atom" => UnitTorus × UnitTorus
variable {n k : ℕ} {a : Contact (ℕ → Ω) β} {κ r Y G : ℝ} {z : ℕ → Ω}

set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100)
def MildLocalJump (n k : ℕ) (z : ℕ → Ω) (a : Contact (ℕ → Ω) β) (κ r G : ℝ) : Prop :=
  ∀ (p : Atom) (x : UnitTorus) (u : Directions n),
    (∀ i, Supported (u i) (closedBall x (2*r))) →
      ‖Reading.shortJump a hσ z (h.jointRate (coord n) k z u) p‖ ≤
        G * (Real.exp (-κ*(dist x p.1/r)) * ‖u‖)

open private local_price from Critical.AnnulusFreeCrudeJump

theorem mild_local_jump (n : ℕ) (hk : k ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe k →
      ∀ (a : Contact (ℕ → Ω) β) {κ r Y : ℝ}, 0 < κ → 0 < r → a.S = r^2 → 0 ≤ Y →
        h.GradientCharges (coord n) k z a (mul_pos hσ a.positive)
          κ r (Y/r^6) (fun x u => beams n x (2*r) u) (4*r) →
        h.MildLocalJump hσ n k z a κ r (Real.exp (4*κ)*Y) := by
  filter_upwards [h.gradient_charges (coord n) hk] with z hz
  intro hs a κ r Y hκ hr ha hY hc p x u hu
  obtain ⟨hall,hfar⟩ := hz hs a (mul_pos hσ a.positive)
    hκ.le hr (show 0 ≤ Y/r^6 by positivity) (show 2*r ≤ 4*r by linarith) hc
  have he : a.S^3*(Y/r^6) = Y := by rw [ha,←pow_mul]; norm_num; field_simp
  rw [mild_pulse_jump_eq]
  have hp := a.positive
  by_cases hx : 4*r < dist x p.1
  · have hs' := hfar x p.1 hx u p (by rw [dist_self]; positivity)
    dsimp only at hs'
    rw [beams_fix hu] at hs'
    have hw : Real.exp (-κ*(dist p.1 p.2/r)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hκ.le) (div_nonneg dist_nonneg hr.le))
    refine (mul_le_mul_of_nonneg_left (hs'.trans (mul_le_of_le_one_right
      (by positivity) hw)) (by positivity : 0 ≤ a.S^3)).trans ?_
    rw [←mul_assoc,←mul_assoc,he]
    calc
      _ = 1*Y * (Real.exp (-κ*(dist x p.1/r))*‖u‖) := by ring
      _ ≤ _ := by gcongr; exact Real.one_le_exp_iff.mpr (by positivity)
  have hw : Real.exp (-(2*κ)*(dist p.1 p.2/r)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (div_nonneg dist_nonneg hr.le))
  refine (mul_le_mul_of_nonneg_left ((hall u p).trans (mul_le_of_le_one_right
    (by positivity) hw)) (by positivity : 0 ≤ a.S^3)).trans ?_
  rw [←mul_assoc,he]
  refine (le_mul_of_one_le_left (mul_nonneg hY (norm_nonneg u))
    (local_price hκ.le hr (le_of_not_gt hx))).trans_eq ?_
  ring

variable {h} {hσ}

theorem MildLocalJump.mono (hz : h.MildLocalJump hσ n k z a κ r G) (hg : G ≤ Y) :
    h.MildLocalJump hσ n k z a κ r Y := by
  intro p x u hu
  exact (hz p x u hu).trans (mul_le_mul_of_nonneg_right hg (by positivity))
theorem MildLocalJump.parts (hh : h.MildLocalJump hσ n k z a κ r G) (p : Atom)
    {ι : Type*} (I : Finset ι) (x : ι → UnitTorus) (U : ι → Directions n)
    (u : Directions n) (hu : ∑ j ∈ I, U j = u)
    (hs : ∀ j ∈ I, ∀ i, Supported (U j i) (closedBall (x j) (2*r))) :
    ‖Reading.shortJump a hσ z (h.jointRate (coord n) k z u) p‖ ≤
      G * ∑ j ∈ I, Real.exp (-κ*(dist (x j) p.1/r)) * ‖U j‖ := by
  have he : Reading.shortJump a hσ z (h.jointRate (coord n) k z u) p =
      ∑ j ∈ I, Reading.shortJump a hσ z (h.jointRate (coord n) k z (U j)) p := by
    rw [←hu]
    simp only [Reading.shortJump,map_sum,ContinuousLinearMap.sum_apply,inner_sum,Finset.mul_sum]
  rw [he,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => hh p (x j) (U j) (hs j hj))

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulMildJointgradientPowerFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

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
local instance ulMildJointgradientPowerSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance ulMildJointgradientPowerBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

variable {σ : ℝ} (hσ : 0 < σ) (uσ : σ ≤ 1/100)
def MildGlobalJump (h : s.Room w) (n k : ℕ) (z : ℕ → Ω) (a : Contact (ℕ → Ω) β)
    (κ r G : ℝ) : Prop :=
  ∀ (p : Atom) (u : Directions n),
    ‖Reading.shortJump a hσ z (h.jointRate (coord n) k z u) p‖ ≤
      G * ‖u‖ * Real.exp (-(2*κ)*(dist p.1 p.2/r))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem mild_global_jump (h : s.Room w) (n : ℕ) (hk : k ≤ s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ h.safe k →
      ∀ (a : Contact (ℕ → Ω) β) {κ r Y T : ℝ}, 0 < κ → 0 < r → a.S = r^2 → 0 ≤ Y → Y ≤ T →
        h.GradientCharges (coord n) k z a (mul_pos hσ a.positive)
          κ r (Y/r^6) (fun x u => beams n x (2*r) u) (4*r) →
        h.MildGlobalJump hσ n k z a κ r T := by
  filter_upwards [h.gradient_charges (coord n) hk] with z hz
  intro hs a κ r Y T hκ hr ha hY hT hc p u
  obtain ⟨hall,_⟩ := hz hs a (mul_pos hσ a.positive)
    hκ.le hr (show 0 ≤ Y/r^6 by positivity) (show 2*r ≤ 4*r by linarith) hc
  have he : a.S^3*(Y/r^6) = Y := by rw [ha,←pow_mul]; norm_num; field_simp
  rw [mild_pulse_jump_eq]
  have hp := a.positive
  refine (mul_le_mul_of_nonneg_left (hall u p) (by positivity : 0 ≤ a.S^3)).trans ?_
  rw [← mul_assoc,← mul_assoc,he]
  gcongr

include uσ in
theorem mild_joint_gradient {u : ℝ} (g : SensorSetup W φ m B K u)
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
          h.MildGlobalJump hσ n k z (h.contact y.bound y.arc) κ (Real.exp t) (x.2.1*N^δ) ∧
          h.MildLocalJump hσ n k z (h.contact y.bound y.arc) κ (Real.exp t) (x.2.1*N^δ) := by
  have ht := tendsto_id.const_mul_atTop (show (0:ℝ) < 2 by norm_num)
  filter_upwards [ht.eventually (mild_jump_samples hσ uσ g hB family hT hh hδ hβ)] with R hj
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
    (h.mild_local_jump hσ n y.bound),ae_restrict_of_ae (h.mild_global_jump hσ n y.bound)] with z hz' hsafe hjump hall he
  obtain ⟨hcharge⟩ := (hz' he).charges hσ y.bound hr hu₀ hu₁ hs hε hc hg.le hC hG hcol
  have hgain := jump_gain hd hθ (min_le_left _ _) hN ha ha' hg.le hex
  have hnn := mul_nonneg hg.le (pow_nonneg hG 3)
  exact ⟨hall hsafe _ hk hr hu₁ hnn
    ((le_mul_of_one_le_left hnn (Real.one_le_exp_iff.mpr (by positivity))).trans hgain) hcharge,
    (hjump hsafe _ hk hr hu₁ hnn hcharge).mono hgain⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
end

