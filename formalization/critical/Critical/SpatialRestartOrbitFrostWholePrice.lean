import Critical.SpatialRestartOrbitIce
import Critical.SpatialRestartMacroLinear
import Critical.TangentDuoField
import Critical.SpatialRestartMacroWide
import Critical.SpatialRestartMacroCore
import Critical.SpatialRestartOrbitFrostWindow
import Critical.SpatialRestartOrbitFrostWholeGrid
noncomputable section
namespace Critical.Tangent.Even.Pieces.Twin
open MeasureTheory ProbabilityTheory Set
set_option maxHeartbeats 500000

variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {A H Y₀ D K : ℝ} {Y : α → ℂ}

theorem FrostGuard.moment (h : FrostGuard μ Y D K) :
    Bound μ 4 Y (D+K) := by
  obtain ⟨Z,hZ,hz⟩ := h.shield
  have hb : Bound μ 4 (fun _ => D) D := Bound.constant (Real.norm_of_nonneg h.pos).le
  refine (hb.add (hZ.limit (by decide)) (by decide)).major h.measured ?_
  exact hz.mono fun _ h' => h'.trans (le_abs_self _)

theorem frost_long (ha : 1 ≤ A) (hh : 0 ≤ H) (hy : 0 ≤ Y₀)
    {b u : ℝ} (hu : (8*H+500)*A ≤ b*u)
    (h : FrostGuard μ Y
      (Real.exp ((8*H+100)*A)*Y₀*Real.exp (-(2*b*u)))
      (Real.exp ((2*H+64)*A)*Y₀*Real.exp (-(2*b*u)))) :
    Bound μ 4 Y (Y₀*Real.exp (-320*A)*Real.exp (-(b*u))) := by
  have hA := zero_le_one.trans ha
  have hc : 2 ≤ Real.exp A := by linarith only [Real.add_one_le_exp A,ha]
  refine h.moment.mono ?_
  rw [←add_mul,←add_mul]
  have h₀ : Real.exp ((2*H+64)*A) ≤ Real.exp ((8*H+100)*A) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hh]) hA)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((add_le_add (le_refl _) h₀).trans (show _ ≤ Real.exp A * Real.exp ((8*H+100)*A) from
      by rw [← two_mul];exact mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)) hy)
    (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,mul_comm _ Y₀,mul_assoc Y₀,mul_assoc Y₀,←Real.exp_add,←Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hu,hA])) hy

end Critical.Tangent.Even.Pieces.Twin
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitFrostGuardedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
namespace Room
open Shot Shot.Backheat

open RealAxis.HeatSymbol
local notation "H" => UnitTorusL2


variable {A C δ t L σ κ : ℝ} {w : Input} {s : Gauge W φ m B A} {j : ℕ}

open Tangent Tangent.Cubic.Warm Even Even.Pieces
local notation "Op" => UnitTorusOperator
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

theorem frost_charge_cost (m : Method q.setup)
    (hA : 0 ≤ A) (hσ : 0 ≤ σ) (hC : 3*C^2 ≤ Real.exp A)
    (ht : -A ≤ t) :
    3*(C/radiusTime t)^2 * (Real.exp ((2*historyExponent m+60)*A)*σ) ≤
      Real.exp ((2*historyExponent m+64)*A)*(σ/radiusTime t) := by
  have hu : 1/radiusTime t ≤ Real.exp (2*A) := by
    rw [radiusTime,sq,←Real.exp_add,one_div,←Real.exp_neg,Real.exp_le_exp]
    linarith only [ht]
  have hp := Alarm.Mass.pos t
  calc
    _ = (3*C^2*(1/radiusTime t))*Real.exp ((2*historyExponent m+60)*A)*(σ/radiusTime t) := by
      ring
    _ ≤ (Real.exp A*Real.exp (2*A))*Real.exp ((2*historyExponent m+60)*A)*(σ/radiusTime t) := by
      gcongr
    _ ≤ _ := by
      rw [←Real.exp_add,←Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hA])) (by positivity)

theorem frost_replay_cost (m : Method q.setup)
    (hA : 0 ≤ A) (hσ : 0 ≤ σ) (hL : L ≤ Real.exp A) :
    L*(Real.exp (historyExponent m*A)*Real.exp (2*A)^6)^8/radiusTime t*σ ≤
      Real.exp ((8*historyExponent m+100)*A)*(σ/radiusTime t) := by
  have hp := Alarm.Mass.pos t
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hL (by positivity)) hp.le) hσ).trans ?_
  rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_nat_mul,←Real.exp_add,
    div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  push_cast
  linarith only [hA]

variable {U T Y : (ℕ → Ω) → Op} {h : s.Room w}
local notation "S₀" => radiusTime t

theorem FrostPulseTest.paid {hj : j ≤ s.grid.k} {ht : t ∈ s.grid.arc j}
    (h₀ : h.FrostPulseTest hj ht C δ) (hd : 0 < δ)
    (hσ : 0 ≤ σ) (hC : 3*C^2 ≤ Real.exp A) (hL : L ≤ Real.exp A) (ht₀ : -A ≤ t)
    (hp : 0 < (S₀)/512)
    (hu : Capped (ν₀) 256 U (Real.exp ((2*historyExponent m+60)*A)*σ))
    (hr : ∀ᵐ z ∂ν₀, Reach s j (U z))
    (hY : Y = T + Shot.MotionData.charge (U:=U) (h.contact hj ht).G)
    (hmeas : StronglyMeasurable Y)
    (p : Ends) (hreplay : ∀ᵐ z ∂ν₀,
       ‖physicalHeatSmoothedKernel hp (T z) p‖ ≤
       L*(Real.exp (historyExponent m*A)*Real.exp (2*A)^6)^8/(S₀) *
         Real.exp (-(κ*(dist p.1 p.2/Real.exp t)))*σ)
    (F : ℝ) (hF : 0 ≤ F) (hk : Real.exp (-(κ*(dist p.1 p.2/Real.exp t))) ≤ F)
    (hcut : 1 ≤ F ∨ (4*Real.sqrt (s.grid.t (j+1)) ≤ dist p.1 p.2 ∧
      0 < dist p.1 p.2 ∧ Real.exp (-(δ/4 * (dist p.1 p.2/Real.exp t))) ≤ F)) :
    Twin.FrostGuard (ν₀) (fun z => physicalHeatSmoothedKernel hp (Y z) p)
      (Real.exp ((8*historyExponent m+100)*A)*(σ/(S₀))*F)
      (Real.exp ((2*historyExponent m+64)*A)*(σ/(S₀))*F) := by
  let V := Shot.MotionData.charge (U:=U) (h.contact hj ht).G
  have hS := Alarm.Mass.pos t
  have h₁ := frost_replay_cost (t:=t) m s.pos.le hσ hL
  have h₂ := frost_charge_cost m s.pos.le hσ hC ht₀
  have hme : Continuous (fun Z : Op => physicalHeatSmoothedKernel hp Z p) := by
    unfold physicalHeatSmoothedKernel
    exact continuous_const.inner (continuous_id.clm_apply continuous_const)
  refine ⟨(hme.comp_stronglyMeasurable hmeas).aestronglyMeasurable,by positivity,?_⟩
  have h₃ : Capped (ν₀) 256 (fun z => physicalHeatSmoothedKernel hp (V z) p)
      (Real.exp ((2*historyExponent m+64)*A)*(σ/(S₀))*F) := by
    refine Capped.mono (hu.weighted (C:=3*(C/(S₀))^2*F) (by positivity) ?_)
      ((mul_right_comm _ _ _).trans_le (mul_le_mul_of_nonneg_right h₂ hF))
    filter_upwards [hr] with z hz
    obtain ⟨ha,hb⟩ := h₀.evaluate hd hp z U hz p
    rw [mul_right_comm]
    rcases hcut with he | ⟨hh,hj,he⟩
    · exact ha.trans (le_mul_of_one_le_right (by positivity) he)
    exact (hb hh hj).trans (mul_le_mul_of_nonneg_left he (by positivity))
  obtain ⟨Z,hZ,hz⟩ := h₃
  refine ⟨Z,hZ.limit (by decide),?_⟩
  filter_upwards [hreplay,hz] with z hq hf
  rw [mul_right_comm] at hq
  have hb := hq.trans (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le)
  have he : physicalHeatSmoothedKernel hp (Y z) p =
      physicalHeatSmoothedKernel hp (T z) p + physicalHeatSmoothedKernel hp (V z) p := by
    rw [hY, Pi.add_apply,physicalHeatSmoothedKernel, ContinuousLinearMap.add_apply, inner_add_right]
    rfl
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (hb.trans (mul_le_mul_of_nonneg_left hk
    (by positivity))) hf)

/-- Restore the two tails by different estimates. The long-distance bound
holds on the whole tape, so it remains valid at macroscopic separations. -/
theorem FrostPulseTest.spatial {hj : j < s.grid.k} {ht : t ∈ s.grid.arc j}
    (h₀ : h.FrostPulseTest hj.le ht C δ) (hd : 0 < δ)
    (hσ : 0 ≤ σ) (hC : 3*C^2 ≤ Real.exp A) (hL : L ≤ Real.exp A) (ht₀ : -A ≤ t)
    (hp : 0 < (S₀)/512)
    (hu : Capped (ν₀) 256 U (Real.exp ((2*historyExponent m+60)*A)*σ))
    (hr : ∀ᵐ z ∂ν₀, Reach s j (U z))
    (hY : Y = T + Shot.MotionData.charge (U:=U) (h.contact hj.le ht).G)
    (hmeas : StronglyMeasurable Y)
    (hbad : (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-(32*(historyExponent m+511)*A)))
    {D c : ℝ} (hD : 8 ≤ D) (hc : 0 < c) (hκ : 2*c ≤ κ)
    (hδ : 2*c ≤ δ/4) (hU : 8*historyExponent m+500 ≤ c*D)
    (hreplay : ∀ᵐ z ∂ν₀, ∀ p : Ends, ‖physicalHeatSmoothedKernel hp (T z) p‖ ≤
       L*(Real.exp (historyExponent m*A)*Real.exp (2*A)^6)^8/(S₀) *
         Real.exp (-(κ*(dist p.1 p.2/Real.exp t)))*σ)
    (p : Ends) :
    let V := fun z => physicalHeatSmoothedKernel hp (Y z) p
    Twin.FrostAccess (ν₀) (h.safe j) V A (historyExponent m) (σ/(S₀)) ∧
    (D*A*Real.exp t ≤ dist p.1 p.2 →
      Bound (ν₀) 4 V (σ/(S₀)*Real.exp (-320*A)*Real.exp (-(c*(dist p.1 p.2/Real.exp t))))) := by
  intro V
  have ha : 1 ≤ A := by linarith only [s.large]
  have hS := Alarm.Mass.pos t
  have hh := historyExponent_nonneg m
  have he := h₀.paid hd hσ hC hL ht₀ hp hu hr hY hmeas p (hreplay.mono fun _ hz => hz p)
  have he' : Real.sqrt (s.grid.t (j+1)) ≤ 2*Real.exp t := by
    have hh := (s.grid.onArc hj.le ht).before
    change s.grid.t j ≤ time (-t) at hh
    rw [time,neg_neg] at hh
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (s.grid.step j hj).2.trans ?_⟩
    rw [mul_pow]
    exact mul_le_mul (by linarith only [q.setup.step,q.setup.small]) hh
      (s.grid.pos _).le (by norm_num)
  let d := dist p.1 p.2/Real.exp t
  have hd' : 0 ≤ d := by unfold d; positivity
  have hk : 0 < κ := by linarith only [hc,hκ]
  constructor
  · have h₁ := he 1 zero_le_one
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hk.le hd'))) (Or.inl le_rfl)
    rw [mul_one,mul_one] at h₁
    exact ⟨ha,hh,by positivity,h.safe_meas hj.le,hbad,h₁⟩
  intro hfar
  have hlim : 8*Real.exp t ≤ dist p.1 p.2 :=
    (mul_le_mul_of_nonneg_right (hD.trans (le_mul_of_one_le_right
      (by linarith only [hD]) ha)) (Real.exp_pos _).le).trans hfar
  have hb : (8*historyExponent m+500)*A ≤ c*d := by
    have hm : D*A ≤ d := (le_div_iff₀ (Real.exp_pos _)).mpr hfar
    exact (mul_le_mul_of_nonneg_right hU s.pos.le).trans ((mul_assoc _ _ _).trans_le
      (mul_le_mul_of_nonneg_left hm hc.le))
  refine Twin.frost_long ha hh (by positivity) hb
    (he _ (Real.exp_pos _).le ?_ (Or.inr ⟨by linarith only [he',hlim],
      (by positivity : 0 < 8*Real.exp t).trans_le hlim,?_⟩))
  · exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hκ hd'))
  · exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hδ hd'))

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitFrostFocusInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 700000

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


namespace Room
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "I" => Grid 4
variable (h : s.Room w)
open Outer.Modulation
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2

local notation "ν₁" => Seed.product P

open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar

open Alarm.OffBall

open Alarm.OffBall.Source


variable {γ : ℝ} {hj : j ≤ s.grid.k} {hy : y ∈ s.grid.arc j}

structure FrostFocused (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (γ L : ℝ) : Prop where
  size : ∀ x : UnitTorus, ‖Shot.frostPulse (h.contact hj hy) x‖ ≤ Real.exp A^13
  bounded : ∀ z x, let p := h.contact hj hy
    ‖p.G z (Shot.frostPulse p x)‖ ≤ Real.exp A^7
  tail : ∀ z x, let p := h.contact hj hy
    ∃ u : UnitTorusDomain, Screen.Supported u (testing (L*A*Real.exp y) x) ∧
      ‖p.G z (Shot.frostPulse p x) - (u:H)‖ ≤ Real.exp A^7*Real.exp (-(γ*L*A))

theorem open_frost_focus (q : Plan β) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ A in atTop,
    ∀ {Ω : Type} [MeasurableSpace Ω] [Nonempty Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j ≤ s.grid.k) {y : ℝ} (hy : y ∈ s.grid.arc j), Board.ReadySwitch s →
      Alarm.Thermal.Slender y → ∀ {L : ℝ}, 1 ≤ L → h.FrostFocused hj hy γ L := by
  obtain ⟨C,γ,hC,hγ,h₀⟩ := Alarm.frost_shell q.beta
    (by unfold heatCost; positivity : 0 ≤ heatCost)
  refine ⟨γ,hγ,?_⟩
  filter_upwards [Real.tendsto_exp_atTop.eventually (eventually_ge_atTop C)]
    with A ha Ω _ _ P W φ B m s w h j hj y hy hr' hπ L hL
  let r := Real.exp y
  let p := h.contact hj hy
  have hr : 0 < r := Real.exp_pos _
  have hs : p.S = r^2 := by
    change time (-y) = r^2
    rw [time,neg_neg]
  have ht : 0 < r^2/512 := by positivity
  have hn : r⁻¹^2 ≤ Real.exp A^6 := by
    rw [inv_pow]
    exact (hr'.2.2 h hj hy).start
  have h₁ : C*r⁻¹^4 ≤ Real.exp A^13 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul]
    exact (mul_le_mul ha (pow_le_pow_left₀ (by positivity) hn 2) (by positivity)
      (Real.exp_pos _).le).trans_eq (by ring)
  have h₂ : C*r⁻¹^2 ≤ Real.exp A^7 :=
    (mul_le_mul ha hn (by positivity) (Real.exp_pos _).le).trans_eq (by ring)
  have hf (x) : Shot.frostPulse p x =
      ((p.base⁻¹:ℝ):ℂ) • physicalHeatVector ht x := by
    unfold Shot.frostPulse
    apply congrArg ((fun u : UnitTorusL2 => ((p.base⁻¹:ℝ):ℂ) • u))
    congr 2
  have hm (z : ℕ → Ω) :=
    let b := p.medium h.cube z rfl hs
    let hb : Decay.Prepared b.U r heatCost := h.prior_prepared hj hy hr hs z
    h₀ hr hπ.1 hπ.2 ht rfl h.cube b hb p.base_pos (hs.symm.trans_le
      (Reading.base_lower p (hs.trans_le (pow_le_one₀ hr.le hπ.1))))
  constructor
  · intro x
    rw [hf]
    exact (hm (fun _ => Classical.arbitrary Ω) x).1.trans h₁
  · intro z x p'
    dsimp only [p']
    rw [hf]
    exact (hm z x).2.1.trans h₂
  · intro z x p'
    dsimp only [p']
    rw [hf]
    obtain ⟨u,hu,hx⟩ := (hm z x).2.2 (L*A) (by have := s.pos;have := zero_lt_one.trans_le hL;positivity)
    exact ⟨u,hu,hx.trans (mul_le_mul h₂ (le_of_eq (congrArg Real.exp (by ring)))
      (Real.exp_pos _).le (by positivity))⟩

open Shot

/-- Uniform deterministic bounds for the source, the resolvent and its graph norm,
with Dirichlet tails at a fixed multiple of the linear radius. -/
structure FrostRingScale (hj : j ≤ s.grid.k) (hy : y ∈ s.grid.arc j) (γ L : ℝ) : Prop where
  positive : 0 < (L*A*Real.exp y)
  delay : Real.sqrt (s.grid.t (j+1)) ≤ 2*(L*A*Real.exp y)
  short : 9*(256*(L*A*Real.exp y)) ≤ 1
  large : 1 ≤ Real.exp A^39
  budget : 0 ≤ leak A γ
  unit : leak A γ ≤ 1
  cost : ((L*A*Real.exp y)^2)⁻¹ ≤ Real.exp A^39
  gate : Rings.ringGain ≤ Real.exp A^39
  potential : ∀ z, ‖(h.contact hj hy).b.V z‖ ≤ Real.exp A^39
  green : ∀ z, ‖(h.contact hj hy).G z‖ ≤ Real.exp A^39
  inverse : (h.contact hj hy).S⁻¹ ≤ Real.exp A^39
  side : ∀ z x, SlotSide (h.contact hj hy) z (frostPulse (h.contact hj hy) x) x
    ((L*A*Real.exp y)) (Real.exp A^39) (leak A γ)

def frostRatio (m : Method q.setup) :=
  max 1 (max (20*m.dependency) ((54000+2*(2*historyExponent m+60))/(open_frost_focus q).choose))

theorem frostRatio_ge (m : Method q.setup) :
    1 ≤ frostRatio m ∧ 20*m.dependency ≤ 163850*frostRatio m ∧
    54000+2*(2*historyExponent m+60) ≤ (open_frost_focus q).choose * frostRatio m := by
  have hp : 1 ≤ frostRatio m := le_max_left _ _
  refine ⟨hp,?_,?_⟩
  · have hh : 20*m.dependency ≤ frostRatio m := (le_max_left _ _).trans (le_max_right _ _)
    linarith only [hp,hh]
  · exact (div_le_iff₀' (open_frost_focus q).choose_spec.1).mp
      ((le_max_right _ _).trans (le_max_right _ _))


end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitPulseRingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}


namespace Room
open RealAxis.HeatSymbol Outer Outer.Residual
open Alarm.OffBall.Collar Alarm.OffBall Alarm.OffBall.Source
open Shot Board
variable {γ : ℝ} {hj : j ≤ s.grid.k} {hy : y ∈ s.grid.arc j}

theorem FrostFocused.frost_ring_scale {D : ℝ} (p : h.FrostFocused hj hy γ D) (hD : 1 ≤ D) (hd : D ≤ A) (hi : j < s.grid.k)
    (hy' : y ≤ -β*A) (hr : Board.ReadySwitch s)
    (hβ : 1/β ≤ Real.exp A) (hs : 4608*(A^2*Real.exp (-β*A)) ≤ 1)
    (he : leak A (γ*D) ≤ 1) (hg : Rings.ringGain ≤ Real.exp A) :
    h.FrostRingScale hj hy (γ*D) D := by
  let a := h.contact hj hy
  let L := Real.exp A
  have ha := hr.1
  have h₁ : 1 ≤ A := by linarith only [ha]
  have hp := Real.one_le_exp_iff.mpr s.pos.le
  have hb := hr.2.2 h hj hy
  have ht : a.S⁻¹ ≤ L^6 := by
    change (time (-y))⁻¹ ≤ _
    rw [time,neg_neg]
    exact hb.start
  have hu : Real.sqrt (s.grid.t (j+1)) ≤ 2*Real.exp y := by
    have hh := (s.grid.onArc hj hy).before
    change s.grid.t j ≤ time (-y) at hh
    rw [time,neg_neg] at hh
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, (s.grid.step j hi).2.trans ?_⟩
    rw [mul_pow]
    exact mul_le_mul (by linarith only [q.setup.step,q.setup.small]) hh
      (s.grid.pos _).le (by norm_num)
  have he' : Real.exp y ≤ D*A*Real.exp y :=
    le_mul_of_one_le_left (Real.exp_pos _).le (one_le_mul_of_one_le_of_one_le hD h₁)
  have hm : D*A*Real.exp y ≤ A^2*Real.exp (-β*A) :=
    mul_le_mul ((mul_le_mul_of_nonneg_right hd s.pos.le).trans_eq (sq A).symm)
      (Real.exp_le_exp.mpr hy') (Real.exp_pos _).le (sq_nonneg _)
  have hl : L^13 ≤ L^39 := pow_le_pow_right₀ hp (by decide)
  refine ⟨(Real.exp_pos _).trans_le he',hu.trans (mul_le_mul_of_nonneg_left he' (by norm_num)),
    by linarith only [hm,hs],one_le_pow₀ hp,
    by unfold leak; positivity,he,?_,hg.trans (le_self_pow₀ hp (by decide)),
    fun z => (hb.bare z).trans (pow_le_pow_right₀ hp (by decide)),?_,
    ht.trans (pow_le_pow_right₀ hp (by decide)),?_⟩
  · exact (inv_anti₀ (by positivity) (pow_le_pow_left₀ (Real.exp_pos _).le he' 2)).trans
      (hb.start.trans (pow_le_pow_right₀ hp (by decide)))
  · intro z
    exact (a.solve z).choose_spec.2.trans ((div_le_div_of_nonneg_right
      (h.observation_time hj hy) q.beta.le).trans (hβ.trans (le_self_pow₀ hp (by decide))))
  · intro z x
    have h₃ : ‖a.G z (frostPulse a x)‖ ≤ L^13 :=
      (p.bounded z x).trans (pow_le_pow_right₀ hp (by decide))
    refine ⟨(p.size x).trans hl,h₃.trans hl,?_,?_⟩
    · have hp' : 12 ≤ L^13 :=
        (show 12 ≤ L by linarith only [hb.large]).trans (le_self_pow₀ hp (by decide))
      simpa only [← pow_mul] using slot_graph a hp'
        ((hb.bare z).trans (pow_le_pow_right₀ hp (by decide)))
        (ht.trans (pow_le_pow_right₀ hp (by decide))) (p.size x) h₃
    · exact p.tail z x


/-- The uniform cut is made at a fixed multiple of A times the physical radius.
This remains valid up to the last face of the shorter grid. -/
theorem frost_linear_rings [Nonempty Ω]
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ A in atTop, frostRatio m ≤ A ∧
      ∀ {s : Gauge W φ m B A} {w : Input} (h : s.Room w) {i : ℕ} (hi : i < s.grid.k)
        {t : ℝ} (ht : t ∈ s.grid.arc i), t ≤ -β*A →
        h.FrostRingScale hi.le ht ((open_frost_focus q).choose * frostRatio m) (frostRatio m) := by
  let L := frostRatio m
  have hx := (open_frost_focus q).choose_spec.2
  obtain ⟨hpos,_,hc'⟩ := frostRatio_ge m
  have he : 7 ≤ (open_frost_focus q).choose*L := by
    unfold L
    linarith only [hc',historyExponent_nonneg m]
  have hz := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(2:ℕ):ℝ)
    β q.beta).const_mul 4608
  rw [mul_zero] at hz
  filter_upwards [hx,switch_ready W φ m B,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (1/β)),
    ring_threshold he,eventually_ge_atTop L,
    hz.eventually (ge_mem_nhds zero_lt_one),
    eventually_ge_atTop (2*Real.pi/β)]
    with A hopen hready hβ hb hL hshort hπ
  refine ⟨hL,?_⟩
  intro s w h i hi t ht ht'
  have hs : 4608*(A^2*Real.exp (-β*A)) ≤ 1 := by
    rw [← Real.rpow_natCast];exact hshort
  refine FrostFocused.frost_ring_scale (h:=h) (hopen h hi.le ht (hready s) ?_ hpos)
    hpos hL hi ht' (hready s) hβ hs hb.2.2.2 hb.2.1
  refine ⟨Real.exp_le_one_iff.mpr (ht'.trans (by nlinarith only [mul_pos q.beta s.pos])),?_⟩
  rw [← le_div_iff₀ (Real.exp_pos t),one_div,←Real.exp_neg]
  linarith only [Real.add_one_le_exp (-t),ht',(div_le_iff₀ q.beta).mp hπ]

end Room
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitPulsePairFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance frostPinSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance frostPinBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem frost_distant (hi : i < s.grid.k) (ht : t ∈ s.grid.arc i)
    (hscale : h.FrostRingScale hi.le ht γ L) {z : ℕ → Ω}
    (hreach : Reach s i (h.correctedJet U a i v z)) (hfar : 32769*(w₀) < dist p.1 p.2) :
    ‖h.frostLive hi.le ht v U a p z‖ ≤
      (B₀)*(‖kinetic v.2.1‖+‖h.correctedJet U a i v z‖) := by
  let V := h.correctedJet U a i v z
  have hn := zero_le_one.trans hscale.large
  have hr : (t₀) ≤ 2*(w₀) := hscale.delay
  unfold frostLive
  rw [norm_neg]
  refine (Shot.relative_far v.2.1 V hscale.positive hscale.short hscale.large
    hscale.budget hscale.unit (hscale.side z p.1) (hscale.side z p.2) hfar ?_).trans ?_
  · intro u v hu hv
    have hh : (w₀)+(t₀)+(w₀) < dist p.2 p.1 := by
      rw [dist_comm];linarith only [hfar,hr,hscale.positive]
    rw [← inner_conj_symm,hreach hv hu hh,map_zero]
  · have hb := Shot.ring_cost hscale.large hscale.budget hscale.unit hscale.cost hscale.gate
    refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hb
      (by norm_num : (0:ℝ) ≤ 16)).trans ?_) (by positivity)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      linarith only [pow_le_pow_right₀ hscale.large (by decide : 5 ≤ 11),
        pow_nonneg hn 5]) (Real.sqrt_nonneg _)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem frost_local (hi : i < s.grid.k) (ht : t ∈ s.grid.arc i)
    (hscale : h.FrostRingScale hi.le ht γ L)
    (hR : 163850*(w₀) ≤ R)
    (hnear : dist p.1 p.2 ≤ 32769*(w₀)) {z z' : ℕ → Ω}
    (hV : ∀ u : H₀, Inside u p.1 (R/5) → s.potentialAt i w z u = s.potentialAt i w z' u)
    (hT : ∀ u : H₀, Inside u p.1 (R/5) →
      h.correctedJet U a i v z u = h.correctedJet U a i v z' u) :
    ‖h.frostLive hi.le ht v U a p z - h.frostLive hi.le ht v U a p z'‖ ≤
      (B₀)*(‖kinetic v.2.1‖+(‖h.correctedJet U a i v z‖+‖h.correctedJet U a i v z'‖)) := by
  let source := h.contact hi.le ht
  have hr : 32770*(w₀) ≤ R/5 := by linarith only [hR]
  have he {u : H₀} (hu : Inside u p.2 (w₀)) : Inside u p.1 (R/5) := by
    filter_upwards [hu] with x hx
    intro hy
    apply hx
    intro ht'
    apply hy
    rw [dist_comm] at hnear
    exact (dist_triangle x p.2 p.1).trans ((add_le_add
      (show dist x p.2 ≤ (w₀) from ht') hnear).trans (by linarith only [hr]))
  unfold frostLive
  rw [neg_sub_neg,norm_sub_rev]
  refine Shot.relative_slots v.2.1 (h.correctedJet U a i v z') (h.correctedJet U a i v z)
    hscale.positive hscale.short hscale.large hscale.budget hscale.unit
    hscale.cost hscale.gate (hscale.side z' p.1) (hscale.side z' p.2)
    (hscale.side z p.1) (hscale.side z p.2) (hscale.potential z') (hscale.potential z)
    (hscale.green z) hscale.inverse ?_ ?_ (fun h => False.elim ((not_lt.mpr hnear) h))
  · intro _ u hu
    apply (show s.potentialAt i w z (u:H₀) = s.potentialAt i w z' (u:H₀) →
        source.b.V z (u:H₀) = source.b.V z' (u:H₀) by
      rw [h.potential,h.potential];exact fun h => h)
    apply hV
    exact hu.elim (fun h => h.mono (by linarith only [hr,hscale.positive])) he
  · intro u v _ hv
    rw [hT _ (he hv)]


end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitPulseLinearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance frostLinearSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance frostLinearBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)

/-- The diagonal comparison on a cut subprobability only uses the two
one-tape moments and agreement of the active derivative in the interior. -/
theorem frost_linear (hd : DecisionJets W φ m B) (k : ℕ) (X : Column)
    (hw : A ≤ -w.1) (hi : i < s.grid.k) (hh : (level) k ≤ i)
    (hφ : 4*φ.radius ≤ A) (hm : 2*m.d.φ.radius ≤ A)
    (ht : t ∈ s.grid.arc i) (hscale : h.FrostRingScale hi.le ht γ L)
    (hL : 1 ≤ L) (hdep : 20*m.dependency ≤ 163850*L)
    (hγ : 54000+2*c ≤ γ) (hH : 0 ≤ H)
    (hv : ‖v‖ ≤ Real.exp (c*A)*H)
    (htj : Capped ν₀ 128 (h.correctedJet ((b.terminalMotion k X).response i) a i v)
      (2*Real.exp (c*A)*H)) (p : Ends)
    (hR : dist p.1 p.2 ≤ 32769*(w₀) → 163850*(w₀) ≤ R) :
    let S := h.safe i
    let V := h.frostLive hi.le ht v ((b.terminalMotion k X).response i) a p
    Capped ((twins W (Metric.closedBall p.1 R)).restrict (S ×ˢ S)) 4
      (fun z => V z.1 - V z.2) (Real.exp (-320*A)*H/4) := by
  intro S V
  let U := Metric.closedBall p.1 R
  let μ := twins W U
  have hm₀ := (OffBall.rawInfo W U).le
  have h₁ := Twin.first ν₀ hm₀
  have h₂ := Twin.second ν₀ hm₀
  have hk : ‖kinetic v.2.1‖ ≤ Real.exp (c*A)*H :=
    (norm_snd_le v.2.1.2).trans ((norm_snd_le v.2.1).trans
      ((norm_fst_le v.2).trans ((norm_snd_le v).trans hv)))
  obtain ⟨Y,hY,hy⟩ := htj
  let g := Real.exp (c*A)*H
  have hc : Bound ν₀ 128 (fun z => g + Y z) (3*Real.exp (c*A)*H) :=
    ((Bound.constant (x:=g) (Real.norm_of_nonneg (by unfold g; positivity)).le).add hY
      (by decide)).mono (by unfold g;linarith)
  let Z := fun z => g+Y z
  have hz : Bound ν₀ 4 Z (3*Real.exp (c*A)*H) := hc.limit (by decide)
  have hy' : Bound μ 4 (fun z => Z z.1 + Z z.2)
      (3*Real.exp (c*A)*H+3*Real.exp (c*A)*H) :=
    (hz.lift _ h₁).add (hz.lift _ h₂) (by decide)
  refine Capped.mono ?_ (ringFee_price (by linarith only [s.large] : 1 ≤ A) hγ hH)
  refine (hy'.capped.mono_measure Measure.restrict_le_self).weighted (ringFee_pos A γ) ?_
  rw [ae_restrict_iff' ((h.safe_meas hi.le).prod (h.safe_meas hi.le))]
  have hl := b.terminal_reach k X v a hi
  have hm' := h₁.quasiMeasurePreserving.ae (hy.and hl)
  have hn' := h₂.quasiMeasurePreserving.ae (hy.and hl)
  by_cases he : dist p.1 p.2 ≤ 32769*(w₀)
  · obtain ⟨hl,hu,hw'⟩ := b.terminal_core hw hi ht hh hφ hm hL hdep (hR he)
    have h₃ : 8*φ.radius ≤ 4*A := by linarith only [s.pos,hφ]
    have h₄ : 4*m.d.φ.radius ≤ 4*A := by linarith only [s.pos,hm]
    filter_upwards [hm',hn',b.terminal_steps hd k X hi hw b.terminal_window_short h₃ h₄
      p.1 v hl hu hw']
      with z hq hf hz' hsafe
    have heq : ∀ u : H₀, Inside u p.1 (R/5) →
        h.correctedJet ((b.terminalMotion k X).response i) a i v z.1 u =
        h.correctedJet ((b.terminalMotion k X).response i) a i v z.2 u := by
      intro u hu
      obtain ⟨h₃,h₄⟩ := hz'.2 hsafe.1 hsafe.2 u hu
      simp only [correctedJet,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,h₃,h₄]
    refine (frost_local hi ht hscale (hR he) he hz'.1 heq).trans
      (mul_le_mul_of_nonneg_left ?_ (ringFee_pos A γ))
    refine le_trans ?_ (show Z z.1 + Z z.2 ≤ ‖Z z.1 + Z z.2‖ from le_abs_self _)
    unfold Z g
    linarith only [hq.1,hf.1,hk,norm_nonneg (kinetic v.2.1)]
  filter_upwards [hm',hn'] with z hq hf hsafe
  have hx := lt_of_not_ge he
  refine (norm_sub_le _ _).trans ((add_le_add
    (frost_distant hi ht hscale (hq.2 hsafe.1) hx)
    (frost_distant hi ht hscale (hf.2 hsafe.2) hx)).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ((add_le_add (add_le_add hk hq.1) (add_le_add hk hf.1)).trans
    (le_abs_self _)) (ringFee_pos A γ)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitFrostReceiptFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 120000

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


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

variable {h : s.Room w} {D₀ : ℝ}


namespace FlatBoard

variable [StandardBorelSpace Ω] [Nonempty Ω]
variable {x : State} {h₀ : s.Room (-A,x,0)} (b : FlatBoard h₀ θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

local notation "rtime" => b.grid.atTime
local notation "indices" => (fun i => s.grid.firstFace (rtime i))
local notation "last" => s.grid.firstFace (-β*A)
variable {l k : ℕ}

open Cubic.Warm Even
open Cubic.Feed (duoScale)
local notation "η₁" => (1/100000000 : ℝ)
variable {X : Column} {e : State} {σ c F a₀ : ℝ}

open Board

open Room


variable {H t d ε : ℝ} {v : Input} {i : ℕ}

open Tangent.Even.Pieces


local notation "Op" => UnitTorusOperator
local notation "S₀" => radiusTime t

def frostLoss (A N ξ ρ x : ℝ) :=
  4*A^332*Real.exp (N^((ξ/100000)/2))*Real.exp (-(ρ*x))

/-- Prices for entries on the full law.  The estimates for resampling use
the actual joint law at the indicated radius. -/
structure FrostPrices (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (V : Ends → (ℕ → Ω) → ℂ) (A N t D θ ξ ρ c E : ℝ) : Prop where
  size : ∀ p : Ends, dist p.1 p.2 ≤ D*A*Real.exp t →
    Bound (ν₀) 4 (V p) (E*(N^(ξ/512)/4+Real.exp (-320*A)))
  band : ∀ p : Ends, dist p.1 p.2 ≤ D*A*Real.exp t → Real.exp t ≤ dist p.1 p.2 →
    Bound (ν₀) 4 (V p) (E*(frostLoss A N ξ ρ (dist p.1 p.2/Real.exp t)+Real.exp (-320*A)))
  far : ∀ p : Ends, D*A*Real.exp t ≤ dist p.1 p.2 →
    Bound (ν₀) 4 (V p) (E*Real.exp (-320*A)*Real.exp (-(c*(dist p.1 p.2/Real.exp t))))
  shadow : ∀ p : Ends, ∀ R ∈ Icc (Real.exp t) (D*A*Real.exp t),
    80*A^(θ/2:ℝ)*Real.exp t ≤ R → dist p.1 p.2 ≤ R →
    Bound (twins W (testing R p.1)) 4 (fun z => V p z.1 - V p z.2)
      (E*(frostLoss A N ξ ρ (R/Real.exp t)+Real.exp (-320*A)))
  long : ∀ p : Ends, ∀ R : ℝ, D*A*Real.exp t ≤ R →
    Bound (twins W (testing R p.1)) 4 (fun z => V p z.1 - V p z.2)
      (E*(2*Real.exp (-320*A)))

variable {b} {Y : (ℕ → Ω) → Op} {a D ξ ρ : ℝ}

open LinearFlow.Meter

theorem frost_assembled (r : s.Shot t) (hp : 0 < (S₀)/512)
    (hH : 0 ≤ H) (ht : radiusTime t ≤ 1) (hf : b.FrostSafe k X v a N H ξ ρ D r)
    (he : ∀ᵐ z ∂(ν₀).restrict (h₀.safe (s.grid.firstFace t)),
      Y z = Shot.responseForm (h₀.contact r.bound r.arc) z v.2.1
        (h₀.correctedJet ((b.terminalMotion k X).response (s.grid.firstFace t)) a (s.grid.firstFace t) v z))
    (ha : ∀ p : Ends,
      let V := fun z => physicalHeatSmoothedKernel hp (Y z) p
      Twin.FrostAccess (ν₀) (h₀.safe (s.grid.firstFace t)) V A (historyExponent m) (H/(S₀)) ∧
        (D*A*Real.exp t ≤ dist p.1 p.2 →
        Bound (ν₀) 4 V (H/(S₀)*Real.exp (-320*A)*Real.exp (-(c*(dist p.1 p.2/Real.exp t))))))
    (hd : ∀ p : Ends, ∀ R : ℝ, D*A*Real.exp t ≤ R →
      let S := h₀.safe (s.grid.firstFace t)
      let V := h₀.frostLive r.bound r.arc v ((b.terminalMotion k X).response (s.grid.firstFace t)) a p
      Capped ((twins W (testing R p.1)).restrict (S ×ˢ S)) 4
        (fun z => V z.1 - V z.2) (Real.exp (-320*A)*H/4)) :
    FrostPrices W (fun p z => physicalHeatSmoothedKernel hp (Y z) p)
      A N t D θ ξ ρ c (H/(S₀)) := by
  let e := h₀.contact r.bound r.arc
  let S := h₀.safe (s.grid.firstFace t)
  let U := (b.terminalMotion k X).response (s.grid.firstFace t)
  let V := h₀.frostLive r.bound r.arc v U a
  let Z := fun p z => physicalHeatSmoothedKernel hp (Y z) p
  let F := Real.exp (N^((ξ/100000)/2))*H
  have ht₀ := Alarm.Mass.pos t
  have hs : MeasurableSet S := h₀.safe_meas r.bound
  have hv : e.base ≤ (S₀) := by
    have hu : e.S = radiusTime t := h₀.true_arc_time r.bound r.arc
    rw [e.base_eq,hu]
    linarith only [Real.add_one_le_exp (-(S₀))]
  have hu : ‖((e.base^2:ℝ):ℂ)‖ ≤ (S₀)^2 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ e.base_pos.le hv _
  have hx (p : Ends) : ∀ᵐ z ∂(ν₀).restrict S, Z p z = ((e.base^2:ℝ):ℂ)*V p z := by
    filter_upwards [he] with z hq
    exact h₀.frost_kernel r.bound r.arc v U a z p hq hp
  have back (p : Ends) {L : ℝ} (h : Capped ((ν₀).restrict S) 4 (V p) L) :
      Bound (ν₀) 4 (Z p) ((S₀)^2*L + Real.exp (-320*A)*(H/(S₀))) := by
    refine (ha p).1.restore (h.weighted (sq_nonneg _) ?_)
    filter_upwards [hx p] with z hz
    change ‖Z p z‖ ≤ _
    rw [hz,norm_mul]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  have both (R : ℝ) (p : Ends) {L : ℝ}
      (h : Capped ((twins W (testing R p.1)).restrict (S ×ˢ S)) 4
        (fun z => V p z.1 - V p z.2) L) :
      Bound (twins W (testing R p.1)) 4 (fun z => Z p z.1 - Z p z.2)
        ((S₀)^2*L + Real.exp (-320*A)*(H/(S₀))) := by
    have hm := (OffBall.rawInfo W (testing R p.1)).le
    have h₁ := Twin.first (ν₀) hm
    have h₂ := Twin.second (ν₀) hm
    have h₃ := (ae_restrict_iff' hs).mp (hx p)
    refine (ha p).1.restore_pair (hm:=hm) (h.weighted (sq_nonneg _) ?_)
    rw [ae_restrict_iff' (hs.prod hs)]
    filter_upwards [h₁.quasiMeasurePreserving.ae h₃,h₂.quasiMeasurePreserving.ae h₃] with z hj hk hq
    change ‖Z p z.1 - Z p z.2‖ ≤ _
    rw [hj hq.1,hk hq.2,←mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  have split (R : ℝ) :
      (S₀)^2*(2*frostBand A F ρ R t + 2*frostBand A F ρ R t) =
        H/(S₀)*frostLoss A N ξ ρ (R/Real.exp t) := by
    unfold F frostBand frostLoss
    field_simp
    ring
  constructor
  · intro p hq
    refine (back p (hf p hq).1).mono (le_of_eq ?_)
    field_simp
    ring
  · intro p hq hr
    let d := dist p.1 p.2
    have hh := ((hf p hq).2 d ⟨hr,hq⟩).1 (by unfold d;linarith only [dist_nonneg (x:=p.1) (y:=p.2)])
    refine (back p hh).mono ?_
    have hb : 0 ≤ frostBand A F ρ d t := by unfold F frostBand; positivity
    rw [mul_add (H/(S₀)), ←split, mul_comm (H/(S₀)) (Real.exp _)]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith only [hb]) (sq_nonneg _)) le_rfl
  · exact fun p => (ha p).2
  · intro p R hr hr' hd
    refine (both R p (((hf p (hd.trans hr.2)).2 R hr).2 hr')).mono (le_of_eq ?_)
    rw [split]
    ring
  intro p R hR
  refine (both R p (hd p R hR)).mono ?_
  have h₁ : (S₀)^2 ≤ 1 := pow_le_one₀ ht₀.le ht
  have h₂ := mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ Real.exp (-320*A)*H/4)
  have h₃ := mul_le_mul_of_nonneg_left (le_div_self hH ht₀ ht) (Real.exp_pos (-320*A)).le
  linarith only [h₂,h₃,mul_nonneg (Real.exp_pos (-320*A)).le hH]

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end
