import PaperAlignment.ShapeJumpGradient
import PaperAlignment.ShapeJumpRetained
import PaperAlignment.ShapeJumpBills
import Critical.SpatialWindowUse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpMovingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeJumpMovingSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpMovingBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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
open Cubic.Warm
variable {δ : ℝ} {p : ℕ}

local notation "load₀" => Tangent.Match.ShapeSolve.Sensor.rows (shapeSensor d.room d.fit d.small (upperValue d))

def shapeMovingRate (hk : k ≤ endIndex) (X : TangentV) (hi : i ≤ k) (l : ℕ)
    (z : ℕ → Ω) (x : UnitTorus) :=
  ‖(h₀).frozenVectorRate l z 0
    (fedValue d hk X l z - fedValue d (hi.trans hk) X l z) x‖

theorem shapeMovingExact (hk : k ≤ endIndex) (X : TangentV) (hi : i ≤ k)
    (hl : l < (F₀.pinned rₛ).grid.k) (hp : RateProbes (F₀.pinned rₛ) K) :
    ∀ᵐ z ∂ν₀, ∀ x, d.shapeMovingRate hk X hi l z x = scaling w A (r₀) X *
      ‖∫ t, ∑ p ∈ d.batch hk (i),
        d.sensorLine hl hp z x ((shapeMotion d hk X).perturb.term t p z)‖ := by
  let r := i
  filter_upwards [d.shapePrefixAverage hi hk X, d.shapeTermIntegrable hk X] with z hz ht
  intro x
  let T := d.sensorLine hl hp z x
  let F := (shapeMotion d hk X).perturb
  have hu : Integrable (fun t => ∑ p ∈ d.batch hk r, F.term t p z) volume :=
    integrable_finset_sum _ (fun p h => ht p (Finset.mem_filter.mp h).1)
  have he : T ((shapeMotion d hk X).perturb.average volume z -
      (shapeMotion d (hi.trans hk) X).perturb.average volume z) =
      ∫ t, ∑ p ∈ d.batch hk r, T (F.term t p z) := by
    rw [hz, ← T.integral_comp_comm hu]
    simp only [map_sum]
  have hs : (h₀).frozenVectorRate l z 0 ((shapeMotion d hk X).frozen l z -
      (shapeMotion d (hi.trans hk) X).frozen l z) x =
      T ((shapeMotion d hk X).perturb.average volume z -
        (shapeMotion d (hi.trans hk) X).perturb.average volume z) := by
    unfold T sensorLine
    rw [ContinuousLinearMap.comp_apply, map_sub]
    rfl
  let c := scaling w A (r₀) X
  have hc : 0 ≤ c := (Shot.factor_pos _ _ _ _).le
  let V := (shapeMotion d hk X).frozen l z - (shapeMotion d (hi.trans hk) X).frozen l z
  have ht' : fedValue d hk X l z - fedValue d (hi.trans hk) X l z = c • V := by
    change normalization A (r₀) w.2.1.2.1 X • (shapeMotion d hk X).response l z -
      normalization A (r₀) w.2.1.2.1 X • (shapeMotion d (hi.trans hk) X).response l z = _
    rw [d.shapeFactor_eq,← smul_sub,← (shapeMotion d hk X).frozen_eq,← (shapeMotion d (hi.trans hk) X).frozen_eq]
    rfl
  unfold shapeMovingRate
  rw [ht']
  change ‖(h₀).frozenLinear hl hp z x (c • V)‖ = _
  rw [map_smul,_root_.norm_smul,Real.norm_of_nonneg hc]
  exact congrArg (fun y => c*‖y‖) (hs.trans he)

local notation "law₁" => d.pointLaw k
theorem shapeMovingMeas (hk : k ≤ endIndex) (hu : i ≤ k)
    (hl : l < level (F₀.pinned rₛ) N θ k) (hp : RateProbes (F₀.pinned rₛ) K) :
    ∃ F : (ℕ → Ω) → UnitTorus → ℝ, Measurable (Function.uncurry F) ∧
      (∀ z x, 0 ≤ F z x) ∧ (∀ z, ∃ b : ℝ, ∀ x, F z x ≤ b) ∧
      ∀ᵐ z ∂law₁, F z = d.shapeMovingRate hk X hu l z := by
  let hi := hu.trans hk
  let U z := fedValue d hk X l z - fedValue d hi X l z
  have hj := hl.trans_le ((F₀.pinned rₛ).scheduled d.fit d.small hk).bound
  have hm : AEStronglyMeasurable U (law₁) :=
    (((responseValue_mem d hk X (motionRows d X k) hj.le).1).sub
      (responseValue_mem d hi X (motionRows d X i ) hj.le).1).mono_measure
      (Measure.restrict_mono (Shot.later_safe (h₀) hl.le) le_rfl)
  let V := hm.mk U
  refine ⟨fun z x => ‖(h₀).frozenVectorRate l z 0 (V z) x‖,
    ((h₀).frozen_vector_joint hj 0 hm.stronglyMeasurable_mk).norm,
    fun z x => norm_nonneg _, ?_, ?_⟩
  · intro z
    refine ⟨sensorCost q K * (t₀) * ‖V z‖,fun x => ?_⟩
    exact (h₀).frozen_kinetic_sensor hj z hp
      (by simp [Trajectory.Body.kinetic]) le_rfl x
  · filter_upwards [hm.ae_eq_mk] with z hz
    change U z = V z at hz
    rw [← hz]
    rfl

theorem shapeHitEnvelope (h : d.shapeRegister J j l lo D 15 a₁ a₂ X)
    (hi : lo ≤ i) (x : UnitTorus) :
    ∃ Z : (ℕ → Ω) → ℝ, Bound ν₀ 128 Z (A^(4*D+15)*a₁+2*Real.exp (-15*A)) ∧
      ∀ᵐ z ∂ν₀, ‖d.shapeHitSum h.last X i D x z‖ ≤ ‖Z z‖ := by
  let p := d.shapeHitList h.last X hi D x
  let f : Links N A θ (j+1) → ℝ := fun e => (d.pairs h.last).radius e.1
  obtain ⟨ρ,hρ⟩ := (p.S.finite_toSet.image f).bddAbove
  have hb := d.shapeOffsetBill h.last X p.S p.hs p.L p.measured p.x
    (ρ:=ρ) (r₁:=0) (δ:=0) D 15 h.price h.plate h.length h.calibrated h.one h.two
    (by norm_num) p.size p.near
    (fun t e he _ _ => h.rows _ (p.after e he) (Nat.le_of_lt_succ e.1.1.1.isLt) _)
    (fun _ e he _ hu => (not_lt.mpr (show f e ≤ ρ from
      hρ (Set.mem_image_of_mem f he)) hu).elim)
  obtain ⟨F,Q,hF,hQ,he⟩ := hb
  have hc := ((hF.norm.bound (by decide)).lift _ (Pieces.project_law W)).add hQ.norm (by decide)
  refine ⟨fun z => ‖F (Pieces.project W z)‖ + ‖Q z‖,?_,?_⟩
  · rw [two_mul,←add_assoc]
    simpa only [add_zero,mul_zero,zero_add] using hc
  · rw [p.value]
    exact he.mono fun _ hz => hz.trans ((le_abs_self _).trans (Real.norm_eq_abs _).ge)

theorem shapeMovingTicket (hk : k ≤ endIndex) (X : TangentV)
    (hi : i ≤ k) (hl : l < (F₀.pinned rₛ).grid.k) (hp : RateProbes (F₀.pinned rₛ) K) (hL : l < level (F₀.pinned rₛ) N θ k)
    (hg : d.GuardRadii hk i l D)
    (hh : d.UniformGradient k hp χ E) (x : UnitTorus) :
    ∀ᵐ z ∂law₁, z ∉ E → ‖d.shapeMovingRate hk X hi l z x‖ ≤
      ((scaling w A (r₀) X)*strip χ A) * ‖d.shapeHitSum hk X i D x z‖ := by
  have he : d.pointLaw k = Measure.restrict ν₀ ((h₀).frozenSafe (level (F₀.pinned rₛ) N θ k)) := by
    erw [(h₀).frozenSafe_eq ((F₀.pinned rₛ).scheduled d.fit d.small hk).bound]
    rfl
  rw [he]
  let S := d.batch hk i
  have ht := (ae_ball_iff S.countable_toSet).mpr
    (fun p hat => d.shapeMissedRate hk X hl hp hL hg x hat)
  filter_upwards [hh,ht,ae_restrict_of_ae (d.shapeMovingExact hk X hi hl hp),
    ae_restrict_of_ae (d.shapeHitsIntegrable hk X D x)] with z hz hu hr hi
  intro he
  have hs : 0 < scaling w A (r₀) X := Shot.factor_pos _ _ _ _
  rw [hr x,norm_mul,Real.norm_of_nonneg hs.le,norm_norm,mul_assoc (scaling w A (r₀) X)]
  refine mul_le_mul_of_nonneg_left ?_ hs.le
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.le_norm_self _) (strip_nn χ A))
  rw [shapeHitSum,← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hi i).const_mul _) ?_
  filter_upwards [(ae_ball_iff S.countable_toSet).mpr hu] with t hs
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p h₁ => ?_)
  by_cases hb : dist x (place p.1 t) < A^D/lattice N A θ k p.1.1.1
  · rw [hits,if_pos hb,one_mul]
    exact ((d.sensorLine hl hp z x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hz he l hL hl x) (norm_nonneg _))
  · have hm : hits D x t p = 0 := if_neg hb
    rw [hs p h₁ hm,hm,norm_zero,zero_mul,mul_zero]

theorem shapeMovingControl
    (h : d.shapeRegister J j l (j-r) D 15 (A^(r+13)*H/(σ₀)) a₂ X)
    (hi : i ≤ j+1) (hi' : j-r ≤ i)
    (hs : ShiftBudget A r D δ) (hh : 0 ≤ H) (hv : (σ₀) ≤ Real.exp (13*A)*H)
    (hp : RateProbes (F₀.pinned rₛ) K) (hm : MeasurableSet E)
    (hg : d.GuardRadii h.last i l D) (hb : d.UniformGradient (j+1) hp (stripRate δ) E) :
    Guard (d.pointLaw (j+1)) (fun x => (h₀).touch l x \ E)
      (d.shapeMovingRate h.last X hi l) (Real.exp (δ*A/2)*H) := by
  have hl := (Finset.mem_Ico.mp h.slot).2
  obtain ⟨F,hF,hg',hb',hf⟩ := d.shapeMovingMeas (X:=X) h.last hi hl hp
  let Y (z) (x) := Eᶜ.indicator (fun z => F z x) z
  have hy : Measurable (Function.uncurry Y) := by
    have hu := hF.indicator (hm.compl.preimage
      (show Measurable (@Prod.fst (ℕ → Ω) UnitTorus) from measurable_fst))
    exact hu
  refine ⟨Y,hy,fun z x => Set.indicator_nonneg (fun _ _ => hg' _ _) z,?_,?_,?_⟩
  · intro z
    obtain ⟨c,hc⟩ := hb' z
    refine ⟨max c 0,fun x => ?_⟩
    by_cases hz : z ∈ Eᶜ
    · exact (Set.indicator_of_mem hz _).trans_le ((hc x).trans (le_max_left _ _))
    exact (Set.indicator_of_not_mem hz _).trans_le (le_max_right _ _)
  · intro x
    have hσ : 0 < (σ₀) := Shot.factor_pos _ _ _ _
    have hn := mul_nonneg hσ.le (strip_nn (stripRate δ) A)
    obtain ⟨Z,hz,he⟩ := d.shapeHitEnvelope h hi' x
    have hu := (hz.mono_measure (show d.pointLaw (j+1) ≤ ν₀ from
      Measure.restrict_le_self)).scale ((σ₀)*strip (stripRate δ) A)
    rw [Real.norm_of_nonneg hn] at hu
    refine (hu.mono (hs hσ hh hv)).major
      ((hy.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) ?_
    filter_upwards [hf,d.shapeMovingTicket h.last X hi (d.between_lt h.last h.slot)
      hp hl hg hb x,ae_restrict_of_ae he] with z hq ht hz'
    change ‖Y z x‖ ≤ ‖((σ₀)*strip (stripRate δ) A) • Z z‖
    rw [_root_.norm_smul,Real.norm_of_nonneg hn]
    by_cases hu : z ∈ Eᶜ
    · change ‖Eᶜ.indicator (fun z => F z x) z‖ ≤ _
      rw [Set.indicator_of_mem hu,hq]
      exact (ht hu).trans (mul_le_mul_of_nonneg_left hz' hn)
    dsimp only [Y]
    rw [Set.indicator_of_not_mem hu,norm_zero]
    exact mul_nonneg hn (norm_nonneg _)
  filter_upwards [hf] with z hz
  intro x hx
  dsimp only [Y]
  rw [Set.indicator_of_mem (show z ∈ Eᶜ from hx.2),hz]

theorem shapeOldStep (hr : d.ShapeRetention) (hs : d.SafeCost) (hj : j < endIndex)
    (hw : w ∈ Plate β J A) (hn : ((j+1:ℕ):ℝ) ≤ A)
    (hc : ∀ i < j+1, ∀ hi : i ≤ endIndex, d.Calibrated hi)
    (hm : |M| ≤ A) (hH : 0 ≤ H)
    (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hf : (σ₀) ≤ Real.exp (13*A)*H)
    (hp : Price A (p+4) 15) (hs₀ : ShiftBudget A p (p+4) δ)
    (hd : ∀ i, j-p ≤ i → i ≤ j → (load₀).D i X ≤ A^p * H)
    (he : MeasurableSet E) (ht : RateProbes (F₀.pinned rₛ) K)
    (hg : Regime C N θ)
    (hφ : 2*(TwoLoop.Return.FinitePart.segment φ ψ rₛ.1 rₛ.2).radius ≤ A) (hm' : m.d.φ.radius ≤ A) (hd' : m.dependency ≤ A)
    (hs' : d.UniformGradient (j+1) ht (stripRate δ) E)
    (hl : l ∈ between (F₀.pinned rₛ) N θ j) (hi : i ≤ j+1) (hi' : j ≤ i+p) :
    Guard (d.pointLaw (j+1)) (fun x => (h₀).touch l x \ E)
      (d.shapeMovingRate hj X hi l) (Real.exp (δ*A/2)*H) := by
  have h := d.shapeRetainedRegister hr hs hj hl hw hn hc hm (le_refl 10) hH hv hf hp hd
  have hb := d.lag_radii (r:=p+1) hj hg hw hn (Finset.mem_Ico.mp hl).2
    hφ hm' hd' (le_refl (p+4)) (by omega : j+1 ≤ i+(p+1))
  exact d.shapeMovingControl h hi (by omega) hs₀ hH hf ht he hb hs'


end Board
end Gauge
end Critical.Shield.Method.Vary
end
