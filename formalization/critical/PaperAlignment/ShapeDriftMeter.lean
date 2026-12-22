import PaperAlignment.ShapeMovedFull
import PaperAlignment.ShapeJumpRetained
import Critical.TransitArcGreenNear

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeDriftMeterFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeDriftMeterSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeDriftMeterBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}

local notation "π₀" => coord (endLevel+1)
local notation "H₀" => UnitTorusL2
local notation "Dᵣ" => UnitTorusDomain
local notation "Z₀" => (ℕ → Ω)
local notation "ind" => level (F₀.pinned rₛ) N θ
local notation "R₀" => sensorRadius (F₀.pinned rₛ) l
open Shot.Thermal Shot Cubic.Warm
open scoped ComplexConjugate
variable {t : ℝ} {e r : ℕ}

local notation "d₀" => shapeSensor d.room d.fit d.small (upperValue d)
local notation "charge₀" => Tangent.Match.ShapeSolve.Sensor.rows (d₀)
local notation "s₀" => (F₀.pinned rₛ)
local notation "zone" => Room.safe (h₀) (ind k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


theorem drift_forward (w : Input) (A r : ℝ) (X : TangentV) :
    ‖forward r w.2.1.2.1 X‖ ≤ Real.exp (8*A)*scaling w A r X := by
  unfold scaling Shot.factor
  split
  · rename_i h; rw [h,norm_zero];positivity
  rw [mul_comm,←div_le_iff₀ (Real.exp_pos _)]
  exact le_max_right _ _

structure DriftReserve (d : Board (F₀.pinned rₛ) w N θ M) : Prop where
  full : ∀ X, Move.Full d X 256 (scaling w A (r₀) X) (historyExponent m+39)
  report : Reading.report_bound.choose * (4/β^2) ≤ Real.exp A
  first : kineticCost (s₀) ≤ Real.exp ((historyExponent m+11)*A)

theorem drift_reserve (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ ψ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hh : 103 < m.H) :
    ∀ᶠ A in atTop, ∀ {F : ShapeGauges W φ ψ m B A} {r : Set.Icc (0:ℝ) 1}
      {N θ M : ℝ} {w : Input} (d : Board (F.pinned r) w N θ M), A/2 ≤ -w.1 →
      d.room.self_of_nhds.data.g ≤ 1 → d.DriftReserve := by
  filter_upwards [shape_jet_full (by decide : 0 < (256:ℕ)) W φ ψ m B hh,
    shape_account W φ ψ m B,shape_coord_small (W:=W) (B:=B) φ ψ m, annularGain_large 128,
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (Reading.report_bound.choose * (4/β^2)))]
    with A ha hb hc hu hp F r N θ M w d hl ht
  have hk := bill_price (s:=F.pinned r) (hb r (F.pinned r))
    (by linarith only [historyExponent_nonneg m] : 10 ≤ historyExponent m + 10)
  rw [show historyExponent m + 10 + 1 = historyExponent m + 11 by ring] at hk
  refine ⟨?_,hp,(le_add_of_nonneg_right (Real.exp_pos _).le).trans hk⟩
  intro X
  let σ := scaling w A (Tangent.Radii.radius N A θ 0) X
  have hs : 0 < σ := Shot.factor_pos _ _ _ _
  have hv := drift_forward w A (Tangent.Radii.radius N A θ 0) X
  have hv' : ‖forward (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*σ :=
    hv.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [F.pos])) hs.le)
  refine ⟨hv'.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hs.le),?_,?_⟩
  · nlinarith only [historyExponent_nonneg m,F.pos]
  · intro l h
    exact (ha d.room.self_of_nhds hl ht h hv').mono (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith only [F.pos])) hs.le)
  intro k hk l h
  have hσ : ‖normalization A (Tangent.Radii.radius N A θ 0) w.2.1.2.1 X‖ ≤
      Real.exp (13*A)*(σ/Real.exp (13*A)) := by
    rw [d.shapeFactor_eq X,Real.norm_of_nonneg (Shot.factor_pos _ _ _ _).le,mul_div_cancel₀ _ (Real.exp_pos _).ne']
    all_goals exact le_rfl
  refine (fedValue_price256 d hk X hu (hc (r:=r) d.room.self_of_nhds hl _) hσ l h).mono ?_
  change Real.exp _ * (σ/Real.exp (13*A)) ≤ Real.exp _ * σ
  rw [←mul_div_assoc,div_le_iff₀ (Real.exp_pos _),mul_right_comm _ σ,← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (le_of_eq (by ring))) hs.le

theorem driftCurrentCap (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) {D E : ℝ}
    (ht : Even.Capped ν₀ 256 (inputJet (h₀) (r₀) X (level (F₀.pinned rₛ) N θ j)) D)
    (hu : Even.Capped ν₀ 256 (fedValue d hk X (level (F₀.pinned rₛ) N θ j)) E) :
    Even.Capped ν₀ 256 (Move.current d hj hk X)
      ((4/β^2 / (d.site hj).S)*(kineticCost (s₀)*‖forward (r₀) w.2.1.2.1 X‖+(D+E))) := by
  let v := forward (r₀) w.2.1.2.1 X
  have hv : ‖kinetic v.2.1‖ ≤ ‖v‖ := (norm_snd_le v.2.1.2).trans
    ((norm_snd_le v.2.1).trans ((norm_fst_le v.2).trans (norm_snd_le v)))
  let p := (F₀.pinned rₛ).scheduled d.fit d.small hj
  have hs : (d.site hj).S ≤ 1 :=
    under ((d.radius_upper hj).trans (by linarith only [(F₀.pinned rₛ).pos]))
  have hp := (d.site hj).positive
  refine (ht.add hu (by decide)).affine (by decide)
    (mul_nonneg (kineticCost_nn (F₀.pinned rₛ)) (norm_nonneg _)) (by positivity) ?_
  refine .of_forall fun z => ?_
  refine (Reading.sandwich_budget (d.site hj) z hs
    ((h₀).bounded p.bound (restore W z)) v.2.1 (inputJet (h₀) (r₀) X (level (F₀.pinned rₛ) N θ j) z + fedValue d hk X (level (F₀.pinned rₛ) N θ j) z)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hv (kineticCost_nn (F₀.pinned rₛ))) le_rfl) (by positivity)

theorem driftMixed_envelope (h : d.DriftReserve)
    (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) :
    ∃ Y : (ℕ → Ω) → ℝ, Bound ν₀ 256 Y (Real.exp ((historyExponent m+41)*A)) ∧
      ∀ᵐ z ∂ν₀, ∀ t : PT,
        ‖Reading.report (d.site hk).positive (Move.current d hk (hi.trans hk) X z) t‖ ≤
          scaling w A (r₀) X * ‖Y z‖ := by
  let a := d.site hk
  let σ := scaling w A (r₀) X
  let v := forward (r₀) w.2.1.2.1 X
  let c := Reading.report_bound.choose
  have hc : 0 ≤ c := Reading.report_bound.choose_spec.1
  have ha := a.positive
  have hb := q.beta
  have hv : ‖v‖ ≤ Real.exp (8*A)*σ := by
    unfold σ scaling Shot.factor
    split
    · rename_i h; unfold v;rw [h,norm_zero];positivity
    rw [mul_comm,←div_le_iff₀ (Real.exp_pos _)]
    exact le_max_right _ _
  have hs : 0 < σ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hh : a.S ≤ 1 := under ((d.radius_upper hk).trans (by linarith only [(F₀.pinned rₛ).pos]))

  have he : kineticCost (s₀)*‖v‖ ≤ Real.exp ((historyExponent m+39)*A)*σ := by
    refine (mul_le_mul h.first hv (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [(s₀).pos])) hs.le
  have hg := ((s₀).scheduled d.fit d.small hk).bound
  obtain ⟨Y,hY,hy⟩ := d.driftCurrentCap hk (hi.trans hk) X
    ((h.full X).2.1 _ hg) ((h.full X).2.2 (hi.trans hk) _ hg)
  let L := c*a.S/σ
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨_,(hY.scale L).mono ?_,?_⟩
  · rw [Real.norm_of_nonneg hl]
    let T := Real.exp ((historyExponent m+39)*A)*σ
    have hu : 0 ≤ T := mul_nonneg (Real.exp_pos _).le hs.le
    have hm : kineticCost (s₀)*‖v‖ + (T+T) ≤ Real.exp A * T := by
      have ha' : 3 ≤ Real.exp A := by linarith only [(s₀).large,Real.add_one_le_exp A]
      change kineticCost (s₀)*‖v‖ ≤ T at he
      linarith only [mul_le_mul_of_nonneg_right ha' hu,he]
    change c*a.S/σ*((4/β^2/a.S)*(kineticCost (s₀)*‖v‖+(T+T))) ≤ _
    rw [show ∀ x : ℝ, c*a.S/σ*((4/β^2/a.S)*x) = c*(4/β^2)*x/σ by
      intro x; field_simp; ring,div_le_iff₀ hs]
    refine (mul_le_mul h.report hm (by have := kineticCost_nn (s₀); positivity) (Real.exp_pos _).le).trans_eq ?_
    unfold T
    rw [←mul_assoc,←mul_assoc,← Real.exp_add,← Real.exp_add]
    ring_nf
  filter_upwards [hy] with z hz
  intro t
  rw [smul_eq_mul,norm_mul,Real.norm_of_nonneg hl]
  refine (Reading.report_bound.choose_spec.2 ha hh (Move.current d hk (hi.trans hk) X z) t).trans ?_
  have hY' : ‖Move.current d hk (hi.trans hk) X z‖ ≤ ‖Y z‖ := hz.trans (le_abs_self _)
  refine (mul_le_mul_of_nonneg_left hY' (by positivity : 0 ≤ c*a.S)).trans_eq ?_
  change c*a.S*‖Y z‖ = σ*(c*a.S/σ*‖Y z‖)
  field_simp

def driftOldSize (hk : k ≤ endIndex) (hi : i ≤ k) (X : TangentV) (z : ℕ → Ω) (t : PT) :=
  ‖Reading.report (d.site hk).positive (Move.current d hk (hi.trans hk) X z) t‖ /
    scaling w A (r₀) X

attribute [local fun_prop] continuous_physicalHeatVector

/-- A joint version of the genuine thermal response at one previous
radius. On a single event of probability one the version agrees at
every pair of endpoints with the physical operator, restricted to the
safe event at this radius. -/
structure DriftPanel (hk : k ≤ endIndex) (X : TangentV) where
  read : (PT) → (ℕ → Ω) → ℝ
  joint : Measurable (Function.uncurry read)
  actual : ∀ᵐ z ∂ν₀, ∀ t,
    read t z = (zone).indicator (fun z => d.driftOldSize hk (le_refl k) X z t) z
  low : ∀ t, Bound ν₀ 128 (read t) ((charge₀).D k X / scaling w A (r₀) X)
  high : ∀ t, Bound ν₀ 256 (read t) (raw)

theorem driftPanel (h : d.DriftReserve) (hk : k ≤ endIndex) (X : TangentV) :
    Nonempty (d.DriftPanel hk X) := by
  let T := Move.current d hk hk X
  let E := (h₀).safe (level (F₀.pinned rₛ) N θ k)
  let σ := scaling w A (r₀) X
  have hs : 0 < σ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hm : MeasurableSet E := (h₀).safe_meas ((F₀.pinned rₛ).scheduled d.fit d.small hk).bound
  have hT : AEStronglyMeasurable (E.indicator T) ν₀ :=
    (aestronglyMeasurable_indicator_iff hm).mpr (d.shapeRow_mem hk X)
  let V := hT.mk (E.indicator T)
  let f (z : Op × (PT)) := ‖Reading.report (d.site hk).positive z.1 z.2‖ / σ
  have hf : Continuous f := by
    unfold f Reading.report physicalHeatSmoothedKernel
    fun_prop
  let Y (t : PT) (z : ℕ → Ω) := f (V z,t)
  have hy : Measurable (Function.uncurry Y) := by
    have hu : Measurable V := hT.stronglyMeasurable_mk.measurable
    exact hf.measurable.comp ((hu.comp measurable_snd).prodMk measurable_fst)
  have he : ∀ᵐ z ∂ν₀, ∀ t,
      Y t z = E.indicator (fun z => d.driftOldSize hk (le_refl k) X z t) z := by
    filter_upwards [hT.ae_eq_mk] with z hz
    intro t
    change f (V z,t) = _
    change E.indicator T z = V z at hz
    rw [←hz]
    by_cases hE : z ∈ E
    · rw [Set.indicator_of_mem hE,Set.indicator_of_mem hE]
      rfl
    simp [Set.indicator,hE,f,Reading.report,physicalHeatSmoothedKernel]
  have hY (t : PT) : AEStronglyMeasurable (Y t) ν₀ :=
    (hy.comp measurable_prodMk_left).aestronglyMeasurable
  refine ⟨⟨Y,hy,he,?_,?_⟩⟩
  · intro t
    have hv := (d.shapeEntry hk X t).norm.scale σ⁻¹
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hs.le),←div_eq_inv_mul] at hv
    refine (hv.indicator hm).major (hY t) ?_
    have ht (z) : d.shapeSample hk X t z =
        Reading.report (d.site hk).positive (T z) t := by
      rfl
    filter_upwards [he] with z hz
    rw [hz t]
    by_cases hE : z ∈ E
    · rw [Set.indicator_of_mem hE,Set.indicator_of_mem hE,smul_eq_mul,←div_eq_inv_mul,ht]
      exact le_rfl
    rw [Set.indicator_of_not_mem hE,Set.indicator_of_not_mem hE]
  intro t
  obtain ⟨Q,hQ,hq⟩ := d.driftMixed_envelope h hk (le_refl k) X
  refine hQ.major (hY t) ?_
  filter_upwards [he,hq] with z hz hu
  rw [hz t]
  by_cases hE : z ∈ E
  · rw [Set.indicator_of_mem hE,driftOldSize,
      Real.norm_of_nonneg (div_nonneg (norm_nonneg _) hs.le),div_le_iff₀ hs,mul_comm]
    exact hu t
  rw [Set.indicator_of_not_mem hE,norm_zero]
  exact norm_nonneg _

/-- Comparison of a physical two-leg measurement under resampling
outside the testing ball. Its center need not be an endpoint. -/
def driftProximity (hk : k ≤ endIndex) (X : TangentV) (ρ e : ℝ) :=
  ∀ (t : PT) (x : UnitTorus), dist t.2 x ≤ ρ/4 →
    ∃ Z : (sample) × (sample) → ℝ,
      Bound (twins W (Metric.closedBall x ρ)) 128 Z e ∧
        ∀ᵐ z ∂twins W (Metric.closedBall x ρ), z.1 ∈ (zone) → z.2 ∈ (zone) →
          ‖d.shapeSample hk X t z.1 - d.shapeSample hk X t z.2‖ ≤
            scaling w A (r₀) X * ‖Z z‖

omit [StandardBorelSpace Ω] [Nonempty Ω] in
private theorem drift_normalized_dist {σ : ℝ} {a b : ℂ} {e : ℝ}
    (hs : 0 < σ) (h : ‖a-b‖ ≤ σ*e) : ‖‖a‖/σ-‖b‖/σ‖ ≤ e := by
  rw [←sub_div,norm_div,Real.norm_of_nonneg hs.le,div_le_iff₀ hs,Real.norm_eq_abs]
  exact (abs_norm_sub_norm_le a b).trans (h.trans_eq (mul_comm _ _))

set_option Elab.async false in
theorem driftPanel_slots {hk : k ≤ endIndex}
    (hp : d.DriftPanel hk X) (h : d.driftProximity hk X ρ ε) (hρ : 0 < ρ)
    (hs : (ν₀).real (zone)ᶜ ≤ Real.exp (-256*c)) :
    Nonempty (Slotted W ρ ((charge₀).D k X / (σ₀)) (raw)
      (ε + 4*(raw)*Real.exp (-c)) hp.read) := by
  obtain ⟨q'⟩ := Seed.cover (show 0 < ρ/4 by positivity)
  refine ⟨⟨q'.n,q'.center,fun t => q'.label t.2,q'.meas.comp measurable_snd,
    hp.joint,hp.low,hp.high,?_⟩⟩
  intro t
  let x := q'.center (q'.label t.2)
  obtain ⟨Z,hZ,hz⟩ := h t x (q'.near _)
  let μ := twins W (Metric.closedBall x ρ)
  have f : MeasurePreserving Prod.fst μ ν₀ := Twin.first _ _
  have g : MeasurePreserving Prod.snd μ ν₀ := Twin.second _ _
  have he := (h₀).safe_meas ((F₀.pinned rₛ).scheduled d.fit d.small hk).bound
  refine Twin.direct_error f g (hp.high t) hZ he.compl hs ?_
  have eq (z : ℕ → Ω) : d.shapeSample hk X t z =
      Reading.report (d.site hk).positive (Move.current d hk hk X z) t := by
    rfl
  filter_upwards [hz,f.quasiMeasurePreserving.ae hp.actual,g.quasiMeasurePreserving.ae hp.actual]
    with z ha h₁ h₂ hb hc
  have hb' : z.1 ∈ (zone) := not_not.mp hb
  have hc' : z.2 ∈ (zone) := not_not.mp hc
  rw [h₁ t,h₂ t,Set.indicator_of_mem hb',Set.indicator_of_mem hc']
  have ht := ha hb' hc'
  rw [eq,eq] at ht
  exact drift_normalized_dist (Shot.factor_pos A (r₀) w.2.1.2.1 X) ht


end Board
end Gauge
end Critical.Shield.Method.Vary
end
