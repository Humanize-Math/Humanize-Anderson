import PaperAlignment.ShapeJumpFront
import PaperAlignment.ShapeSolveCharge
import Critical.TangentSlotPulseShared

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpSharedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ ψ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} {j : ℕ}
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

open Trajectory (direction)
namespace Board
open ShapeGauges
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board (F₀.pinned rₛ) w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData

open Tangent.Match

local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
variable {g H : ℝ} {X : TangentV}

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => F₀.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => F₀.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level (F₀.pinned rₛ) N θ k))
local notation "entryOrder" => Board.order (window) (raise)

local instance shapeJumpSharedSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpSharedBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

open Shot.Thermal
open Alarm.OffBall.Collar
open Shot
local notation "s₀" => (F₀.pinned rₛ)
local notation "ind" => level (F₀.pinned rₛ) N θ
local notation "π₀" => coord (endLevel+1)
local notation "ℓ₀" => level (F₀.pinned rₛ) N θ k
local notation "Dᵣ" => UnitTorusDomain
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {r : ℕ} {χ : ℝ}
local notation "indices" => level (F₀.pinned rₛ) N θ
theorem shapePulseSum (hi : i ≤ endIndex) (X : TangentV) (z : Z₀)
    (hl : l ≤ (F₀.pinned rₛ).grid.k) (ha : 1 ≤ A) {S : ℝ} (hs : 0 < S)
    (hu : S ≤ A^o*(d.site hi).S) (x : UnitTorus) (Y : ℕ → ℝ)
    (hY : ∀ k ∈ Finset.Ico (indices i) l, 0 ≤ Y k)
    (hQ : ∀ k ∈ Finset.Ico (indices i) l, ∀ a,
      dist a x ≤ gateWidth A o*Real.sqrt ((F₀.pinned rₛ).grid.t (k+1)) → |d.driftPastRate hi X k z a| ≤ Y k)
    (u : UnitTorusDomain) (hu' : Screen.Supported u (testing (A^2*Real.sqrt S) x)) :
    ‖(∑ k ∈ Finset.Ico (indices i) l, (F₀.pinned rₛ).update k (d.driftPastRate hi X k z)) (u:H₀)‖ ≤
      (q.setup.M*A^o*(∑ k ∈ Finset.Ico (indices i) l, Y k))/S*‖(u:H₀)‖ := by
  rw [ContinuousLinearMap.sum_apply,mul_div_right_comm,Finset.mul_sum,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hx := hu.trans (mul_le_mul_of_nonneg_left
    (d.site_earlier hi (Finset.mem_Ico.mp hk).1 ((Finset.mem_Ico.mp hk).2.trans_le hl))
    (pow_nonneg (F₀.pinned rₛ).pos.le o))
  exact pulse_update k o ha hs hx _ (hY k hk) x (hQ k hk) u hu'

theorem shapePulseLine (hi : i ≤ endIndex) (X : TangentV) (h : Regime C N θ)
    (hl : l ≤ (F₀.pinned rₛ).grid.k) {t : ℝ} (ht : t ∈ (F₀.pinned rₛ).grid.arc l)
    (hil : indices i ≤ l) (hu : radiusTime t ≤ A^o*(d.site hi).S)
    {D γ : ℝ} (hd : 0 < D) (hγ : 0 < γ)
    (hw : ∀ z x, WarmLeg ((h₀).contact hl ht) z x A D γ) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe l → ∀ (p : PT) (Y : ℕ → ℝ),
    (∀ k ∈ Finset.Ico (indices i) l, 0 ≤ Y k) →
    (∀ k ∈ Finset.Ico (indices i) l, ∀ a,
      dist a p.2 ≤ gateWidth A o*Real.sqrt ((F₀.pinned rₛ).grid.t (k+1)) → |d.driftPastRate hi X k z a| ≤ Y k) →
    let a := (h₀).contact hl ht
    let T := totalMotion d hi X l z-Move.force d hi hi X z
    ‖Reading.jump a z T p‖ ≤
      2*D^2*(q.setup.M*A^o*(∑ k ∈ Finset.Ico (indices i) l, Y k))+
        D^2*Real.exp (-(γ*A^2))*‖T‖ := by
  filter_upwards [d.driftPast_sum hi X h hl hil] with z hz
  intro hs p Y hY hQ a T
  have ha : 1 ≤ A := by linarith only [(F₀.pinned rₛ).large]
  have hS : a.S = radiusTime t := by
    change RealAxis.HeatSymbol.time (-t) = _
    rw [RealAxis.HeatSymbol.time,neg_neg]
    rfl
  have hn := mul_nonneg (mul_nonneg q.setup.nonneg (pow_nonneg (F₀.pinned rₛ).pos.le o))
    (Finset.sum_nonneg hY)
  have he := pulse_estimate a z p (Move.force d hi hi X) (totalMotion d hi X l) hd hγ hn
    ((h₀).observation_time hl ht) (hw z p.1) (hw z p.2)
  change ‖Reading.jump a z (totalMotion d hi X l z-Move.force d hi hi X z) p‖ ≤ _
  rw [pulse_jump,norm_mul,Complex.norm_real,Real.norm_of_nonneg (pow_nonneg a.positive.le 3),
    mul_comm,←le_div_iff₀ (pow_pos a.positive 3)]
  refine he ?_
  intro u hu'
  rw [←Move.live_supplied d hi hi X]
  erw [hz hs]
  exact d.shapePulseSum hi X z hl ha a.positive (hS.trans_le hu) p.2 Y hY hQ u hu'

theorem shapePulseCapped (hi : i ≤ endIndex) (X : TangentV) (h : Regime C N θ)
    (hl : l ≤ (F₀.pinned rₛ).grid.k) {t : ℝ} (ht : t ∈ (F₀.pinned rₛ).grid.arc l)
    (hil : indices i ≤ l) (hu : radiusTime t ≤ A^o*(d.site hi).S)
    {D γ : ℝ} (hd : 0 < D) (hγ : 0 < γ)
    (hw : ∀ z x, WarmLeg ((h₀).contact hl ht) z x A D γ)
    {E : Set (ℕ → Ω)} (he : E ⊆ (h₀).safe l) (hL : 0 ≤ L)
    (hgr : ∀ k ∈ Finset.Ico (indices i) l,
      Guard ((ν₀).restrict E) ((h₀).touch k) (d.shapePastSlope hi X k) L)
    (hscale : Move.Full d X 128 H c) (p : PT) :
    Capped ((ν₀).restrict E) 128
      (fun z => Reading.jump ((h₀).contact hl ht) z (totalMotion d hi X l z-Move.force d hi hi X z) p)
      ((2*D^2*(q.setup.M*A^o)) * ((q.setup.loss.K*A)*(sensorBudget m (gateWidth A o)*L))+
        D^2*Real.exp (-(γ*A^2))*(4*(Real.exp (c*A)*H))) := by
  have ha := (F₀.pinned rₛ).pos
  have hw' : 0 ≤ gateWidth A o := by unfold gateWidth; positivity
  obtain ⟨Y,hY,hb,hy⟩ := d.shapePulseGuards hi X hl he p.2 hw' hL hgr
  have h₁ := hscale.supplied128 hi hl
  have h₂ := hscale.supplied128 hi ((F₀.pinned rₛ).scheduled d.fit d.small hi).bound
  erw [Move.live_supplied d hi hi X] at h₂
  obtain ⟨U,hU,hU'⟩ := (h₁.sub h₂ (by decide)).mono_measure
    (Measure.restrict_le_self (s:=E))
  have hB := hb.scale (2*D^2*(q.setup.M*A^o))
  have hC := hU.scale (D^2*Real.exp (-(γ*A^2)))
  have hM := q.setup.nonneg
  rw [Real.norm_of_nonneg (by positivity)] at hB
  rw [Real.norm_of_nonneg (by positivity),←add_mul,show (2:ℝ)+2=4 by norm_num] at hC
  refine ⟨_,hB.add hC (by decide),?_⟩
  have hh : ∀ᵐ z ∂(ν₀).restrict E, z ∈ (h₀).safe l :=
    ae_mono (Measure.restrict_mono he le_rfl) (ae_restrict_mem ((h₀).safe_meas hl))
  filter_upwards [hh,hU',ae_restrict_of_ae (d.shapePulseLine hi X h hl ht hil hu hd hγ hw)]
    with z hz hz' hz''
  refine (hz'' hz p (fun k => Y k z) (fun k hk => hY k hk z)
    (fun k hk => hy k hk z)).trans ?_
  rw [←mul_assoc (2*D^2)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hz' (by positivity))

theorem shapeSharedPulse (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B c : ℝ)
    {χ : ℝ} (hχ : 0 < χ) (o : ℕ) :
    ∀ᶠ N in atTop, ∀ {A C θ M : ℝ} {w : Input} {F₀ : ShapeGauges W φ ψ m B A} {rₛ : Set.Icc (0:ℝ) 1} (d : Board (F₀.pinned rₛ) w N θ M),
      ∀ (h : Regime C N θ)
      (hg : 0 < w.2.1.2.1) (hq : w.2.1.2.1^2*N ≤ 64),
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ) (x X : TangentV),
      let e := h.geometry d.fit hg hq
      let d₀ := e.budget h.ready
      let H := d.shapeRequest d₀ e.size x X j
      Move.Full d X 128 H c → d.shapeEarlierGuards d₀ e.size x X j o χ →
      ∀ {i} (hi : i < (F₀.pinned rₛ).grid.k), i < level (F₀.pinned rₛ) N θ j → ∀ {k} (hk : k ≤ j),
      StopBand (s:=(F₀.pinned rₛ)) (N:=N) (θ:=θ) j o i k →
      ∀ (p : PT) (E : Set (ℕ → Ω)),
      let y := d.room.self_of_nhds.contact hi.le ((F₀.pinned rₛ).grid.arc_right i)
      let hκ := hk.trans hj.le
      Capped ((ν₀).restrict (d.shapeSlotSafe (j+1) E)) 128
        (pulseChange y (Move.force d hκ hκ X) (totalMotion d hκ X i) p)
        (strip χ A*H/2/((F₀.pinned rₛ).grid.t (i+1))^3) := by
  obtain ⟨D,γ,hd,hγ,hy⟩ := Room.warm_legs q
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (pulse_coeff m (4*(o+2)) o hγ hχ D c)
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (800:ℝ)]
    with N hn hn' A C θ M w F₀ rₛ d h hg hq j hj x X e d₀ H hm hv i hi he k hk hr p E y hκ
  have ht : radiusTime ((F₀.pinned rₛ).grid.logPoint (i+1)) = (F₀.pinned rₛ).grid.t (i+1) := by
    have hh := (F₀.pinned rₛ).grid.logPoint_time (i+1)
    rw [min_eq_left hi,RealAxis.HeatSymbol.time,neg_neg] at hh
    exact hh
  have hr' : radiusTime ((F₀.pinned rₛ).grid.logPoint (i+1)) ≤ A^(4*(o+2))*(d.site hκ).S := by
    rw [ht,d.site_time]
    exact hr.2.2.2.2
  have hj' := he.trans_le (d.level_le hj (Nat.le_succ j) h)
  have he' : d.shapeSlotSafe (j+1) E ⊆ d.room.self_of_nhds.safe i := by
    exact fun _ hz => Shot.later_safe d.room.self_of_nhds hj'.le hz.1
  have hH : 0 ≤ H := rowNeed_nn d d₀
    (mul_nonneg hg.le (Real.rpow_nonneg (zero_le_one.trans h.ready.large) _)) x X hj.le hj.le
  have hw := ((F₀.pinned rₛ).grid.logPoint_mono hj').trans ((F₀.pinned rₛ).scheduled d.fit d.small hj).arc.1
  have hg' := d.shapePulseInterval (E:=E) h hg hq x X hj he hk hr hv
  have hA := (F₀.pinned rₛ).pos
  have hb := d.shapePulseCapped hκ X h hi.le ((F₀.pinned rₛ).grid.arc_right i) hr.2.2.1 hr' hd hγ
    (hy d.room.self_of_nhds hi.le ((F₀.pinned rₛ).grid.arc_right i) (d.narrow hn' hj hw)) he'
    (show 0 ≤ Real.exp (offsetGain χ/8*A)*(A^o*H) by positivity) hg' hm p
  have hu := capped_change y p _ _ (hb.mono (h₀' A (hn.trans d.fit.low) hH))
  have htime : y.S = (F₀.pinned rₛ).grid.t (i+1) := by
    change RealAxis.HeatSymbol.time (-(F₀.pinned rₛ).grid.logPoint (i+1)) = _
    rw [Mesh.logPoint_time,min_eq_left hi]
  rw [htime] at hu
  exact hu


end Board
end Gauge
end Critical.Shield.Method.Vary
end
