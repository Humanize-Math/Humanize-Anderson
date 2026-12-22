import PaperAlignment.ShapeJumpEarly
import PaperAlignment.ShapeJumpRetained
import PaperAlignment.ShapeMovedFull
import Critical.TangentDuoCrudeBoth
import Critical.AnnulusBallTangent

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpPureFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 640000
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

local instance shapeJumpPureSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpPureBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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

open Cubic.Warm Critical.Shape.Sweep Tangent.Match.ShapeSolve

local notation "d₀" => shapeSensor d.room d.fit d.small (upperValue d)
local notation "charge₀" => Tangent.Match.ShapeSolve.Sensor.rows (d₀)
local notation "ind₀" => level (F₀.pinned rₛ) N θ i

open FreeSum

private theorem crude_at_zero (h : ShapeGauges.Early (p:=128) (h₀)) (hp : RateProbes (s₀) K)
    (X : TangentV) :
    Capped ν₀ 128 (inputJet (h₀) (r₀) X 0)
      (A^5*(4*‖forward (r₀) w.2.1.2.1 X‖)/(s₀).startTime) := by
  exact h (o:=0) (X:=X) (Nat.zero_le _) hp (short_basic (s₀) _) (by simp)

private theorem shapeCrudePrice (hd : Room.CrudeReady m B A (n+4))
    (ha : 8 ≤ A) (H : ℝ) (hh : 0 ≤ H) :
    (sandwichPrice β*(2*(A^2)^(n+1))) *
      ((s₀).reserve*H + A^5*(4*H)/(s₀).startTime) ≤ Real.exp ((2+β/8)*A)*H := by
  have hp := F₀.pos
  have hr := (Room.crude_reserve (s₀)).trans
    (mul_le_mul_of_nonneg_right hd.reserve (Real.exp_pos _).le)
  have ht := (s₀).startTime_pos
  have he : 1/(s₀).startTime ≤ (s₀).reserve :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_left q.setup.bound) ht.le
  have h₁ : (s₀).reserve*H + A^5*(4*H)/(s₀).startTime ≤ A^7*Real.exp (2*A)*H := by
    calc
      _ = (s₀).reserve*H + A^5*(4*H)*(1/(s₀).startTime) := by ring
      _ ≤ A*Real.exp (2*A)*H + A^5*(4*H)*(A*Real.exp (2*A)) :=
        add_le_add (mul_le_mul_of_nonneg_right hr hh)
          (mul_le_mul_of_nonneg_left (he.trans hr) (by positivity))
      _ = (A + 4*A^6)*Real.exp (2*A)*H := by ring
      _ ≤ _ := by
        have h₁ : A ≤ A^6 := le_self_pow₀ hd.one (by decide)
        have h₂ : A + 4*A^6 ≤ A^7 := by
          rw [pow_succ]
          linarith only [h₁,mul_le_mul_of_nonneg_left ha (show 0 ≤ A^6 by positivity),
            show 0 ≤ A^6 by positivity]
        gcongr
  have hs := sandwichPrice_nonneg q.beta
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd.absorb hh)
  rw [crudePower]
  calc
    _ = 2*sandwichPrice β*(A^(2*(n+1)+7)*Real.exp (2*A))*H := by rw [pow_add A (2*(n+1)) 7, pow_mul A 2 (n+1)];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd.one
        (by omega)) (Real.exp_pos _).le) (by positivity)) hh

def shapePure (hi : i ≤ endIndex) (X : TangentV) (p : PT) (z : ℕ → Ω) :=
  Reading.report (d.site hi).positive
    (Shot.sandwich (d.site hi) z (forward (r₀) w.2.1.2.1 X).2.1
      (inputJet (h₀) (r₀) X (ind₀) z)) p

theorem shapeCrudePure (hi : i ≤ endIndex) (hd : Room.CrudeReady m B A (n+4))
    (ha : 8 ≤ A) (h : ShapeGauges.Early (p:=128) (h₀)) (hp : RateProbes (s₀) K)
    (hE : MeasurableSet E)
    (hchain : ∀ z ∈ E, ∀ c : ℝ, ∀ l < (ind₀), (h₀).feasible z c n l = Set.univ)
    (p : PT) :
    Capped ((ν₀).restrict E) 128 (d.shapePure hi X p)
      ((rad i)^2 * (Real.exp ((2+β/8)*A)*‖forward (r₀) w.2.1.2.1 X‖)) := by
  let a := d.site hi
  let v := arcDirectionAt (r₀) w.2.1.2.1 X
  let V := forward (r₀) w.2.1.2.1 X
  have hv : ‖v‖ ≤ ‖V‖ := by
    rw [Prod.norm_def,Prod.norm_def V]
    exact max_le_max (by change ‖(0:ℝ)‖ ≤ _;rw [norm_zero];exact norm_nonneg _) le_rfl
  have he : ‖V.2.1‖ ≤ ‖V‖ := (norm_fst_le V.2).trans (norm_snd_le V)
  have hl := ((s₀).scheduled d.fit d.small hi).bound
  have hS : a.S = (rad i)^2 := by
    change (Real.exp (-(-Real.log (rad i))))^2 = _
    rw [neg_neg,Real.exp_log (d.fit.pos hi)]
  have hs := sandwichPrice_nonneg q.beta
  have hc := (s₀).reserve_pos.le
  have hb := mul_nonneg hc (norm_nonneg V)
  let D := a.S * (sandwichPrice β*(2*(A^2)^(n+1)))
  have hD : 0 ≤ D := by unfold D; have := a.positive; positivity
  obtain ⟨Y,hY,hy⟩ := d.crude_at_zero h hp X
  have hZ := ((Bound.constant (le_of_eq (Real.norm_of_nonneg hb))).add hY (by decide)).scale D
  rw [Real.norm_of_nonneg hD] at hZ
  refine ⟨_,(hZ.mono ?_).mono_measure Measure.restrict_le_self,?_⟩
  · unfold D
    rw [mul_assoc a.S,hS]
    exact mul_le_mul_of_nonneg_left (shapeCrudePrice (F₀:=F₀) (rₛ:=rₛ) hd ha _ (norm_nonneg _))
      (sq_nonneg _)
  filter_upwards [ae_restrict_mem hE,ae_restrict_of_ae hy] with z hz hy
  let T := (s₀).reserve*‖V‖ + Y z
  have hy' : ‖(h₀).shapeJet φ ψ v X.1 z‖ ≤ T := hy.trans (le_add_of_nonneg_left hb)
  have hT := (norm_nonneg _).trans hy'
  have hu : ‖v‖*(s₀).reserve ≤ T := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hv hc).trans
      (le_add_of_nonneg_right ((norm_nonneg _).trans hy))
  have hk : ‖inputJet (h₀) (r₀) X (ind₀) z‖ ≤ (A^2)^(n+1)*T :=
    ((h₀).crude_velocity_bound hl hy' hu (hchain z hz)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
        (zero_le_one.trans (crudePriceStep_one m _)) (crude_step_sq hl hd.one hd.depth) _) hT)
  have hm : (s₀).reserve*‖V.2.1‖ ≤ (A^2)^(n+1)*T :=
    (mul_le_mul_of_nonneg_left he hc).trans ((le_add_of_nonneg_right
      ((norm_nonneg _).trans hy)).trans
        (le_mul_of_one_le_left hT (one_le_pow₀ (one_le_pow₀ hd.one))))
  refine ((h₀).sandwich_contact hl ((s₀).scheduled d.fit d.small hi).arc z V.2.1
    (inputJet (h₀) (r₀) X (ind₀) z) p).trans ?_
  change sandwichPrice β*a.S*_ ≤ D*T
  exact (mul_le_mul_of_nonneg_left (add_le_add hm hk) (mul_nonneg hs a.positive.le)).trans_eq
    (by unfold D; ring)

theorem shapeCrudeSplit (hi : i ≤ endIndex) (X : TangentV) (p : PT) (z : ℕ → Ω) :
    ‖d.shapeSample hi X p z‖ ≤ ‖d.shapePure hi X p z‖ +
      ‖Reading.jump (d.site hi) z (fedValue d hi X (ind₀) z) p‖ := by
  let a := d.site hi
  let v := (forward (r₀) w.2.1.2.1 X).2.1
  let U := fedValue d hi X (ind₀) z
  let V := Shot.sandwich a z v (inputJet (h₀) (r₀) X (ind₀) z)
  let T := Room.sandwiched a z U
  have he : d.shapeRow hi X z = V - T := by
    change Shot.sandwich a z v (inputJet (h₀) (r₀) X (ind₀) z + U) = _
    simp only [V,T,Shot.sandwich,Room.sandwiched,add_mul,←add_assoc,mul_add,
      Complex.ofReal_neg,neg_smul,smul_add,sub_eq_add_neg,neg_add]
    <;> abel
  change ‖Reading.report a.positive (d.shapeRow hi X z) p‖ ≤ _
  rw [he]
  have h₁ : Reading.report a.positive (V-T) p =
      Reading.report a.positive V p - Reading.report a.positive T p := by
    simp only [Reading.report,physicalHeatSmoothedKernel,ContinuousLinearMap.sub_apply,
      inner_sub_right,mul_sub]
  rw [h₁]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  change ‖Reading.report a.positive (Room.sandwiched a z U) p‖ ≤ ‖Reading.jump a z U p‖
  rw [Room.pulse_jump_eq,Reading.report,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg a.positive.le 3)]

theorem shapeCrudeRare (hi : i ≤ endIndex)
    (hfull : Move.Full d X 256 ‖forward (r₀) w.2.1.2.1 X‖ (historyExponent m+52))
    (hd : Room.CrudeReady m B A n)
    (hc : 3*sandwichPrice β ≤ Real.exp A)
    (ht : (ν₀).real E ≤ Real.exp (-256*((historyExponent m+63)*A))) (p : PT) :
    Capped ((ν₀).restrict E) 128 (d.shapeSample hi X p) ‖forward (r₀) w.2.1.2.1 X‖ := by
  let V := forward (r₀) w.2.1.2.1 X
  let a := d.site hi
  let D := Real.exp ((historyExponent m+52)*A)
  have he : ‖V.2.1‖ ≤ ‖V‖ := (norm_fst_le V.2).trans (norm_snd_le V)
  have hl := ((s₀).scheduled d.fit d.small hi).bound
  have hs := sandwichPrice_nonneg q.beta
  have ha := a.positive
  have hg := F₀.pos
  have hD : 0 < D := Real.exp_pos _
  have hr : (s₀).reserve ≤ D := by
    refine (Room.crude_reserve (s₀)).trans ((mul_le_mul_of_nonneg_right
      (hd.reserve.trans (show A ≤ Real.exp A by linarith only [Real.add_one_le_exp A]))
      (Real.exp_pos _).le).trans ?_)
    rw [←Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hg,mul_nonneg (historyExponent_nonneg m) hg.le])
  have ht' : Capped ν₀ 256 (d.shapeSample hi X p)
      ((sandwichPrice β*a.S)*(D*‖V‖ + 2*(D*‖V‖))) := by
    refine (hfull.supplied (by decide) hi hl).affine (by decide) (by positivity)
      (mul_nonneg hs ha.le) (.of_forall fun z => ?_)
    refine ((h₀).sandwich_contact hl ((s₀).scheduled d.fit d.small hi).arc z V.2.1
      (totalMotion d hi X (ind₀) z) p).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hr he (norm_nonneg _) hD.le)
      le_rfl) (mul_nonneg hs ha.le)
  refine (ht'.short _ ht).mono ?_
  have hS : a.S ≤ 1 :=
    under ((d.radius_upper hi).trans (by linarith only [hg]))
  calc
    _ = (3*sandwichPrice β)*a.S*D*Real.exp (-((historyExponent m+63)*A))*‖V‖ := by ring
    _ ≤ Real.exp A * D * Real.exp (-((historyExponent m+63)*A))*‖V‖ := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (by positivity) hS).trans hc)
          hD.le) (Real.exp_pos _).le) (norm_nonneg _)
    _ ≤ _ := by
      unfold D
      rw [←Real.exp_add,←Real.exp_add]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith only [hg]))

theorem shapeCrudeJoint (hi : i ≤ endIndex) (hd : Room.CrudeReady m B A (n+4))
    (ha : 8 ≤ A) (h : ShapeGauges.Early (p:=128) (h₀)) (hp : RateProbes (s₀) K)
    (hfull : Move.Full d X 256 ‖forward (r₀) w.2.1.2.1 X‖ (historyExponent m+52))
    (hc : 3*sandwichPrice β ≤ Real.exp A)
    {T : Set (ℕ → Ω)} (hE : MeasurableSet E) (hT : MeasurableSet T)
    (ht : (ν₀).real E ≤ Real.exp (-256*((historyExponent m+64)*A)))
    (ht' : (ν₀).real T ≤ Real.exp (-256*((historyExponent m+64)*A)))
    (hchain : ∀ z ∉ T, ∀ c : ℝ, ∀ l < (ind₀), (h₀).feasible z c n l = Set.univ)
    (hj : ∀ p : PT, Capped ((ν₀).restrict ((h₀).safe (ind₀) ∩ Eᶜ)) 128
      (fun z => Reading.jump (d.site hi) z (fedValue d hi X (ind₀) z) p) H) :
    (charge₀).D i X ≤ ((rad i)^2 * (Real.exp ((2+β/8)*A)*‖forward (r₀) w.2.1.2.1 X‖) + H) +
      ‖forward (r₀) w.2.1.2.1 X‖ := by
  have hl := ((s₀).scheduled d.fit d.small hi).bound
  have hs := (h₀).safe_meas hl
  have hb : (ν₀).real (E ∪ T) ≤ Real.exp (-256*((historyExponent m+63)*A)) := by
    refine (measureReal_union_le _ _).trans ((add_le_add ht ht').trans ?_)
    rw [←two_mul,show -256*((historyExponent m+63)*A) =
      256*A + -256*((historyExponent m+64)*A) by ring,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [ha,Real.add_one_le_exp (256*A)]) (Real.exp_pos _).le
  have hold (p : PT) := d.shapeCrudePure (X:=X) hi hd ha h hp
    (hs.inter (hE.union hT).compl) (fun z hz => hchain z (fun ht => hz.2 (.inr ht))) p
  have he : (h₀).safe (ind₀) ∩ (E ∪ T)ᶜ ⊆ (h₀).safe (ind₀) ∩ Eᶜ :=
    fun _ hz => ⟨hz.1,fun h => hz.2 (Or.inl h)⟩
  have ha' (p : PT) := Capped.crude_total (by decide) hs (hE.union hT)
    ((hold p).split ((hj p).mono_measure (Measure.restrict_mono he le_rfl)) (by decide)
      (.of_forall (d.shapeCrudeSplit hi X p))) (d.shapeCrudeRare hi hfull hd hc hb p)
  change ((d₀).depth i X).toReal ≤ _
  refine ENNReal.toReal_le_of_le_ofReal (ha' (0,0)).pos ?_
  change (⨆ p, eLpNorm ((d₀).sample i X p) 128 ((d₀).law i)) ≤ _
  refine iSup_le fun p => ?_
  rw [d.shapeReport hi,d.shapeLaw hi]
  exact (ha' p).crude_upper

end Board
end Gauge
end Critical.Shield.Method.Vary
end
