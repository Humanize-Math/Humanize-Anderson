import Critical.TangentThermalOptic

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovThermalApertureInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovThermalApertureTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Trajectory (activeStrip stateBox Rules direction velocities)
variable {n : ℕ} {C : ℝ} {r : Rules}

open Tangent Tangent.Match Tangent.Radii
open Lifts (MatrixData)
open Trajectory.Chart (moveCost)
variable {θ g a b d : ℝ} {T : Readings MatrixData}

open Tangent.Origin TwoLoop.Physical

namespace Gauge



local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {v : Input} {σ ρ κ τ : ℝ}




open Outer.Residual
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} {f : H}



open scoped ComplexConjugate
open Room

open Shot Outer
namespace Optic
variable (p : s.Optic y j) (h : s.Room w)
local notation "c₀" => p.contact h
local notation "k₀" => j

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe (k₀)
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}


variable {t : ℝ}

theorem initial_bound (hd : (c₀).S*|w.2.1.1 - 1| ≤ t*(h.data.g*R)) :
    ∀ᵐ z ∂(ν₀).restrict (E₀), ∀ f : H,
     (c₀).S*‖(c₀).b.V z f‖ ≤ t*(h.data.g*R)*‖f‖ +
      (c₀).S*‖h.earlier (k₀) z f‖ + (c₀).S*‖h.fresh φ z f‖ := by
  filter_upwards [ae_restrict_mem (h.safe_meas p.bound)] with z hz
  intro f
  have he : (c₀).b.V z = s.potentialAt (k₀) w z := (h.potential (k₀) z).symm
  have hs := (c₀).positive
  rw [he,h.split_potential (k₀) z (h.safe_good hz).1,h.rough_eq,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,ContinuousLinearMap.neg_apply]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) hs.le).trans ?_
  rw [mul_add,mul_add,norm_smul,Complex.norm_real,Real.norm_eq_abs,norm_neg,
    ← mul_assoc (c₀).S]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hd (norm_nonneg _)) le_rfl) le_rfl

/-- All three Gaussian fields live on a common probability space. -/
structure Flight (p : s.Optic y j) (h : s.Room w) (d : JetSplit φ) (C R σ t : ℝ) : Prop where
  zones : p.Zones h C σ
  trial : Start.Trial (ν₁) (h.safe (j)) (p.contact h)
    (h.fresh φ) (h.earlier (j)) R h.data.g (t^4)
  slope : Start.Source (ν₁) (h.safe (j)) (p.contact h)
    (slopeSource h d) R h.data.g (t^4) (h.data.g/t^2)
  time : (p.contact h).S = σ^2
  cutoff : Real.exp (-(A+2)) < h.data.i.ε
  payment : R*t^4 ≤ X₀
  cost : h.data.g^2*(t^4)^3 ≤ h.data.g/t^2
  unit : 1 ≤ t
  rate : 1/A ≤ h.data.g/t^2
  length : 1 ≤ A

variable {p h}

theorem Flight.comparison (r : p.Flight h d₀ C R σ t) :
    h.data.g/t^2 ≤ h.data.g :=
  div_le_self h.data.g_positive.le (one_le_pow₀ r.unit)

theorem Flight.combined (r : p.Flight h d₀ C R σ t) (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hy : 0 ≤ Y) (hv : ‖v.2.1.2.2‖ ≤ Y)
    (hk : Major (ν₁) (E₀) 256 (fun z => (c₀).S*‖h.initialJet v s.surface z‖) (X₀*Y))
    (hl : Start.Test (ν₁) (E₀) (c₀) (h.initialJet v s.surface) K) :
    Start.Paired (ν₁) (E₀) (c₀) (fun z => p.tangentMap h z v)
      (4*(graphPrice R*‖kinetic v.2.1‖ + (K + 1/A*Y))) := by
  refine (r.trial.paired v.2.1 (hl.add (r.zones.dynamic_test hw hy hv hk))).congr ?_
  filter_upwards [p.tangentMap_eq h hw v] with z hz
  rw [hz,initial_split]
  rfl

variable {M₀ : (ℕ → Ω) → Op}
local notation "g₀" => h.data.g

theorem Flight.source (r : p.Flight h d₀ C R σ t)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u)
    (hv : v.2.1.2.2 = 0)
    (hk : Start.Source (ν₁) (E₀) (c₀) M₀ R (g₀) (t^4) Y)
    (hy : h.data.g/t^2 ≤ Y)
    (he : ∀ᵐ z ∂(ν₀).restrict (E₀), h.initialJet v s.surface z = -M₀ z) :
    Start.Paired (ν₁) (E₀) (c₀) (fun z => p.tangentMap h z v)
      (4*(Start.pairPrice R R+1)*Y) := by
  have hc := zero_le_one.trans r.trial.regular.big
  have h₁ : Major (ν₁) (E₀) 256
      (fun z => (c₀).S*‖h.initialJet v s.surface z‖) (X₀*1) := by
    refine (hk.operator.lower (by decide : 256 ≤ 512)).mono
      (by rw [mul_one];exact r.payment) ?_
    exact he.mono fun z hz => by rw [hz,norm_neg]
  have h₂ : Start.Test (ν₁) (E₀) (c₀) M₀ (Start.pairPrice R R*Y) :=
    r.trial.pair hk hc (r.cost.trans hy)
  refine (r.combined hw zero_le_one (by rw [hv,norm_zero];exact zero_le_one)
    h₁ (h₂.congr (he.mono fun _ hz => Or.inr hz))).less ?_
  rw [show kinetic v.2.1 = 0 from hv,norm_zero,mul_zero]
  linarith only [r.rate.trans hy]

theorem Flight.time_column (r : p.Flight h d₀ C R σ t)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) :
    Start.Paired (ν₁) (E₀) (c₀) (fun z => p.tangentMap h z lengthMove)
      (4*(Start.pairPrice R R+1)*(h.data.g/t^2)) := by
  refine r.source (v:=lengthMove) hw rfl r.slope le_rfl ?_
  filter_upwards [ae_restrict_of_ae (h.derivative_eq d₀ r.cutoff)] with z hz
  rw [h.length_initial,hz]
  rfl

theorem Flight.noise_column (r : p.Flight h d₀ C R σ t)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) :
    Start.Paired (ν₁) (E₀) (c₀) (fun z => p.tangentMap h z (noiseMove w))
      (4*(Start.pairPrice R R+1)*h.data.g) := by
  refine r.source (v:=noiseMove w) hw rfl r.trial.source r.comparison ?_
  filter_upwards [ae_restrict_mem (h.safe_meas p.bound)] with z hz
  have hd := (h.safe_good hz).1
  obtain ⟨hl,hh⟩ := clamp_dry h hd
  rw [h.initial_noise _ hd,hl,hh]

theorem Flight.mass_column (r : p.Flight h d₀ C R σ t)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) :
    Start.Paired (ν₁) (E₀) (c₀) (fun z => p.tangentMap h z (scalarMove σ))
      (4*(R*R+1)) := by
  have hs := (c₀).positive
  have h₁ : Major (ν₁) (E₀) 256
      (fun z => (c₀).S*‖h.initialJet (scalarMove σ) s.surface z‖) (X₀*1) := by
    refine (Major.fixed (by decide : 0 < 256) zero_le_one).mono
      (by rw [mul_one];exact r.zones.big) (.of_forall fun z => ?_)
    refine (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (scalar_weight h σ z)) hs.le).trans ?_
    rw [← r.time,mul_one_div,div_self hs.ne']
  have h₂ : Start.Test (ν₁) (E₀) (c₀) (h.initialJet (scalarMove σ) s.surface) (R*R) := by
    refine r.trial.regular.scalar.congr (.of_forall fun z => Or.inl ?_)
    simp only [Room.initialJet,Room.rawJet,scalarMove,zero_smul,zero_mul,map_zero,smul_zero,
      add_zero,sub_zero,multiplication_one,r.time,one_div,Complex.ofReal_inv]
  refine (r.combined hw zero_le_one (by change ‖(0:MatrixData)‖ ≤ 1; simp) h₁ h₂).less ?_
  rw [show kinetic (scalarMove σ).2.1 = 0 from rfl,norm_zero]
  linarith only [one_div_le_one_div_of_le zero_lt_one r.length]

theorem Flight.matrix_column (r : p.Flight h d₀ C R σ t)
    (hw : ∀ᶠ u in 𝓝 w, s.Room u) (u : MatrixData) :
    Start.Paired (ν₁) (E₀) (c₀) (fun z => p.tangentMap h z (kineticMove u))
      (4*(graphPrice R+1)*‖u‖) := by
  have h₁ : Major (ν₁) (E₀) 256
      (fun z => (c₀).S*‖h.initialJet (kineticMove u) s.surface z‖) (X₀*‖u‖) := by
    refine (Major.fixed (by decide : 0 < 256) (mul_nonneg
      (zero_le_one.trans r.zones.big) (norm_nonneg u))).mono le_rfl (.of_forall fun z => ?_)
    rw [matrix_initial,norm_zero,mul_zero]
    exact mul_nonneg (zero_le_one.trans r.zones.big) (norm_nonneg u)
  have h₂ : Start.Test (ν₁) (E₀) (c₀) (h.initialJet (kineticMove u) s.surface) 0 :=
    Start.Test.zero.congr (.of_forall fun z => Or.inl (matrix_initial h u z))
  refine (r.combined hw (norm_nonneg u) le_rfl h₁ h₂).less ?_
  rw [show kinetic (kineticMove u).2.1 = u from rfl]
  linarith only [mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le zero_lt_one r.length) (norm_nonneg u)]
end Optic
end Gauge
end Critical.Shield.Method.Vary

