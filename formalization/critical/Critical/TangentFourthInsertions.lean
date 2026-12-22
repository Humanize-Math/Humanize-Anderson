import Critical.TangentFourthInsert

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ovTouchFourthInsertionsInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
local instance ovTouchFourthInsertionsTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
variable {n : ℕ} {C : ℝ}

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
variable {E : Set (ℕ → Ω)} {x x' : UnitTorus} 



open scoped ComplexConjugate
open Room
namespace Shot



open Outer
variable (p : s.Shot y) (h : s.Room w)
local notation "c₀" => h.contact p.bound p.arc
local notation "k₀" => s.grid.firstFace y

open RollingNoise.Six Outer.Residual.Touch

open Outer.Start Outer.Modulation
local notation "ν₁" => Seed.product P
local notation "E₀" => h.safe k₀
local notation "X₀" => allowance β A
local notation "D₀" => (q.setup.potential+1)*startFactor B
variable {Y : ℝ} {d₀ : JetSplit φ}

variable {p h} {t : ℝ} {M₀ : (ℕ → Ω) → Op}
local notation "g₀" => h.data.g


open Shield.Alarm.OffBall.Collar

theorem flat_all (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ) (hu : β ≤ 1/100000000) :
    ∀ᶠ N in atTop, ∀ {A θ : ℝ} {s : Gauge W φ m B A} {w : Input}
    (h : s.Room w) (p : Fit N A θ), w ∈ Plate β J A →
    (s.scheduled p hu (Nat.zero_le _)).FlatShot h
      (Tangent.Radii.radius N A θ 0) (root N) := by
  obtain ⟨C,hC,hc⟩ := Outer.Block.profile (Ω := ℕ → Ω) q.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  obtain ⟨L,hL⟩ := eventually_atTop.mp
    ((allowance_poly q.beta (4*149^4) 135).and (small_sections q.setup.beta))
  filter_upwards [eventually_ge_atTop L,eventually_ge_atTop (2:ℝ),
    grows.eventually (eventually_ge_atTop C),
    grows.eventually (eventually_ge_atTop (1600:ℝ)),
    grows.eventually (eventually_ge_atTop (Real.exp 1 ^ 2)),
    grows.eventually (eventually_ge_atTop (2*|J|)),
    grows.eventually (eventually_ge_atTop (liftFactor q B))] with N hn hl hh hx hx' hJ hp
  intro A θ s w h u hw
  let p := s.scheduled u hu (Nat.zero_le _)
  let σ := Tangent.Radii.radius N A θ 0
  let a := h.contact p.bound p.arc
  have hj := Shot.initial_index u hu s
  have hs : 0 < σ := u.pos (Nat.zero_le _)
  have ht : a.S = σ^2 := by
    change Real.exp (-(-Real.log σ))^2 = _
    rw [neg_neg,Real.exp_log hs]
  obtain ⟨h₁,h₂⟩ := hL A (hn.trans u.low)
  obtain ⟨hσ,hπ⟩ := h₂ a.S (s.grid.onArc p.bound p.arc).short
  rw [ht,Real.sqrt_sq hs.le] at hσ hπ
  have hr : root N ≤ A := le_trans (show root N ≤ N by
    unfold root
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith only [hl] : 1 ≤ N)
      (by norm_num : (1/100:ℝ) ≤ 1)).trans_eq (Real.rpow_one _)) u.low
  refine ⟨?_,hs,hσ,by linarith only [hx],hl.trans u.low,
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hx]) hr 135)
      (by positivity)).trans h₁⟩
  intro z
  obtain ⟨-,-,h₃,-,-,-⟩ := h.plate_physical hw u hx hx' hJ hp ht
  have hd := (prefactor_le s a.positive).1
  have hv := hc hs hπ h.cube a rfl ht z (h.prior_prepared p.bound p.arc hs ht z)
    (bare_travels h hj p.arc z ht hs) _ ((by norm_num : (1:ℝ) ≤ 1024).trans hd)
    (h.bare_smooth hj p.arc 0 (by simp [squareSum,periodicFrequency]) z).zero
  refine hv.increase hs.le ?_
  have hi := ((Scale.fixed h₃.big hC hh).mul h₃).le
  simpa only [show (1:ℤ)+3 = ((4:ℕ):ℤ) by rfl,zpow_natCast] using hi

variable (r : p.Flight h d₀ C R σ t)
  (hw : ∀ᶠ u in 𝓝 w, s.Room u) (f : p.FlatShot h σ t)
include r hw f

theorem Flight.insert_source
    (hv : v.2.1.2.2 = 0)
    (hk : Start.Source (ν₁) (E₀) (c₀) M₀ R (g₀) (t^4) Y)
    (he : ∀ᵐ z ∂(ν₀).restrict (E₀), h.initialJet v s.surface z = -M₀ z) :
    Outer.Block.Fourth (ν₁) Set.univ σ (t^(-127:ℤ)/σ^2) (p.inserted h v) := by
  rw [← mul_one (t^(-127:ℤ)/σ^2)]
  refine r.insert hw f zero_le_one (by rw [hv,norm_zero];exact zero_le_one) ?_
  refine (hk.operator.lower (by decide : 256 ≤ 512)).mono
    (by rw [mul_one];exact r.payment) ?_
  exact he.mono fun z hz => by rw [hz,norm_neg]

theorem Flight.insert_time :
    Outer.Block.Fourth (ν₁) Set.univ σ (t^(-127:ℤ)/σ^2) (p.inserted h lengthMove) := by
  refine r.insert_source hw f rfl r.slope ?_
  filter_upwards [ae_restrict_of_ae (h.derivative_eq d₀ r.cutoff)] with z hz
  rw [h.length_initial,hz]
  rfl

theorem Flight.insert_noise :
    Outer.Block.Fourth (ν₁) Set.univ σ (t^(-127:ℤ)/σ^2) (p.inserted h (noiseMove w)) := by
  refine r.insert_source hw f rfl r.trial.source ?_
  filter_upwards [ae_restrict_mem (h.safe_meas p.bound)] with z hz
  have hd := (h.safe_good hz).1
  obtain ⟨hl,hh⟩ := clamp_dry h hd
  rw [h.initial_noise _ hd,hl,hh]

theorem Flight.insert_mass :
    Outer.Block.Fourth (ν₁) Set.univ σ (t^(-127:ℤ)/σ^2) (p.inserted h (scalarMove σ)) := by
  rw [← mul_one (t^(-127:ℤ)/σ^2)]
  refine r.insert hw f zero_le_one (by change ‖(0:MatrixData)‖ ≤ 1; simp) ?_
  refine (Major.fixed (by decide : 0 < 256) zero_le_one).mono
    (by rw [mul_one];exact r.zones.big) (.of_forall fun z => ?_)
  have hs := (c₀).positive
  refine (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (scalar_weight h σ z)) hs.le).trans ?_
  rw [← r.time,mul_one_div,div_self hs.ne']

theorem Flight.insert_matrix (u : MatrixData) :
    Outer.Block.Fourth (ν₁) Set.univ σ (t^(-127:ℤ)/σ^2*‖u‖) (p.inserted h (kineticMove u)) := by
  refine r.insert hw f (norm_nonneg u) le_rfl ?_
  refine (Major.fixed (by decide : 0 < 256) (mul_nonneg
    (zero_le_one.trans r.zones.big) (norm_nonneg u))).mono le_rfl (.of_forall fun z => ?_)
  rw [matrix_initial,norm_zero,mul_zero]
  exact mul_nonneg (zero_le_one.trans r.zones.big) (norm_nonneg u)

end Shot
end Gauge
end Critical.Shield.Method.Vary
