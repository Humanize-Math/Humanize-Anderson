import PaperAlignment.ShapeJumpTerms
import Critical.TangentSlotPaid

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpTapeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 530000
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

local instance shapeJumpTapeSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpTapeBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}

attribute [local instance] Room.dual
open scoped Classical
local notation "D₀" => Directions (endLevel+1)
variable {lo D : ℕ}


local notation "π₀" => coord (endLevel+1)
local notation "Dᵣ" => UnitTorusDomain
local notation "H₀" => UnitTorusL2
local notation "τ₀" => Real.sqrt (F₀.grid.t (i+1))
local notation "window₀" => A^4*(τ₀)
local notation "size₀" => A^3*(τ₀)
open Shot.Thermal
open Alarm.OffBall.Collar

theorem shapeSameSpots (hk : k ≤ endIndex) (X : TangentV)
    (hi : i < (F₀.pinned rₛ).grid.k) (hw : w ∈ Plate β J A) (nh : (k : ℝ) ≤ A)
    (hφ : 2*(TwoLoop.Return.FinitePart.segment φ ψ rₛ.1 rₛ.2).radius ≤ A) (hm' : m.d.φ.radius ≤ A)
    (hn : ∀ a : Fin k, R + A^2/lattice N A θ k a + A^2/2/lattice N A θ k a ≤ ρ)
    (x t : UnitTorus) {p : Links N A θ k} (hp : p ∈ (d.pairs hk).active) :
    let V := (shapeMotion d hk X).perturb
    ∀ᵐ z ∂twins W (Metric.closedBall x ρ), ∀ b ≤ i, ∀ y, dist y x ≤ R →
      (h₀).bareSpot (π₀) b (V.term t p z.1 - V.term t p z.2) y = 0 := by
  intro V
  by_cases he : dist x (place p.1 t) + A^2/2/lattice N A θ k p.1.1.1 ≤ ρ
  · have hh : ∀ᵐ z ∂twins W (Metric.closedBall x ρ), V.term t p z.1 = V.term t p z.2 :=
      Lattice.same_edge W (d.grids hk) (shapeMotion d hk X).measures
        (fun a => level (F₀.pinned rₛ) N θ a)
        (fun a => ((F₀.pinned rₛ).scheduled d.fit d.small (a.isLt.le.trans hk)).denominator (h₀))
        (fun a => ((F₀.pinned rₛ).scheduled d.fit d.small (a.isLt.le.trans hk)).denominator_lower (h₀))
        t p hp (d.template hk nh).1 he
    filter_upwards [hh] with z hz b hb y hy
    rw [hz,sub_self]
    simp only [Room.bareSpot,map_zero]
    rfl
  let B := (d.pairs hk).stencil ((F₀.pinned rₛ).grid.firstFace (-Critical.Budget.a*A))
  let Y := (shapeMotion d hk X).measures
  have far : ∀ᵐ z ∂ν₀, ∀ b ≤ i, ∀ y, dist y x ≤ R →
      (h₀).bareSpot (π₀) b (V.term t p z) y = 0 := by
    filter_upwards [(Y.realize W B).identity p.1 t] with z hz
    intro b hb y hy
    let c := (h₀).channels b (Fin.last b)
    have hm : p ∉ Lattice.hits (lattice N A θ k) (annulus N θ) y t (A^2) := by
      intro hu
      have hu' := (Finset.mem_filter.mp hu).2
      have h₁ := dist_triangle x y (place p.1 t)
      rw [dist_comm x y] at h₁
      have hh := h₁.trans_lt (add_lt_add_of_le_of_lt hy hu')
      exact he ((add_le_add_right hh.le _).trans (hn p.1.1.1))
    obtain ⟨hf,hu⟩ := Lattice.far (level:=fun a => level (F₀.pinned rₛ) N θ a)
      (d.grids hk) ((F₀.pinned rₛ).grid.firstFace (-Critical.Budget.a*A)) b c y t (d.template hk nh).1
      (d.spread_channel hk hw hφ hm' (hb.trans hi.le) (Fin.last b)) p hp hm
    let g : c.signal →ₗ[ℝ] ℝ :=
      {toFun := fun u => u.val y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl}
    let T := c.lift.comp ((π₀) b)
    have hh : g (T (V.h t p.2)) = 0 := hf
    have hv : g (T (V.primitive t p.1 z)) = 0 := by
      change g (T ((Y.realize W B).U p.1 t z)) = 0
      rw [hz]
      exact hu _
    change g (T (V.term t p z)) = 0
    simp only [Motion.term,map_smul,map_sub,hh,hv,smul_zero,sub_zero]
  filter_upwards [(Twin.first ν₀ (OffBall.rawInfo W (Metric.closedBall x ρ)).le).quasiMeasurePreserving.ae far,
    (Twin.second ν₀ (OffBall.rawInfo W (Metric.closedBall x ρ)).le).quasiMeasurePreserving.ae far] with z h₁ h₂ b hb y hy
  let c := (h₀).channels b (Fin.last b)
  let T := c.signal.subtypeL.comp (c.lift.comp ((π₀) b))
  have heq : T (V.term t p z.1) y = T (V.term t p z.2) y :=
    (h₁ b hb y hy).trans (h₂ b hb y hy).symm
  change T (V.term t p z.1 - V.term t p z.2) y = 0
  rw [map_sub,ContinuousMap.sub_apply,heq,sub_self]

theorem shapeSameDirections (hk : k ≤ endIndex) (X : TangentV)
    (hi : i < (F₀.pinned rₛ).grid.k) (hw : w ∈ Plate β J A) (nh : (k : ℝ) ≤ A)
    (hφ : 2*(TwoLoop.Return.FinitePart.segment φ ψ rₛ.1 rₛ.2).radius ≤ A) (hm : m.d.φ.radius ≤ A)
    (hn : ∀ a : Fin k, R + A^2/lattice N A θ k a + A^2/2/lattice N A θ k a ≤ ρ)
    (x : UnitTorus) :
    let V := (shapeMotion d hk X).perturb
    ∀ᵐ z ∂twins W (Metric.closedBall x ρ), ∀ b ≤ i, ∀ y, dist y x ≤ R →
      (h₀).bareSpot (π₀) b (V.average volume z.1 - V.average volume z.2) y = 0 := by
  intro V
  let U := Metric.closedBall x ρ
  let G := {u : D₀ | ∀ b ≤ i, ∀ y, dist y x ≤ R → (h₀).bareSpot (π₀) b u y = 0}
  let T (b : ℕ) (y : UnitTorus) :=
    let c := (h₀).channels b (Fin.last b)
    (ContinuousMap.evalCLM ℝ y).comp
      (c.signal.subtypeL.comp (c.lift.comp ((π₀) b)))
  let TS := {p : D₀ →L[ℝ] ℝ | ∃ b ≤ i, ∃ y, dist y x ≤ R ∧ p = T b y}
  have ht : ∀ u, u ∈ G ↔ ∀ p ∈ TS, p u = 0 := by
    intro u
    constructor
    · rintro h _ ⟨b,hb,y,hy,rfl⟩
      exact h b hb y hy
    intro h b hb y hy
    exact h _ ⟨b,hb,y,hy,rfl⟩
  exact local_average_step (ξ := (volume : Measure UnitTorus)) (Twin.first ν₀ (OffBall.rawInfo W U).le)
    (Twin.second ν₀ (OffBall.rawInfo W U).le) V (d.pairs hk).active (fun _ => rfl)
    ((shapeMotion d hk X).measures.measured_raw W ((d.pairs hk).stencil ((F₀.pinned rₛ).grid.firstFace (-Critical.Budget.a*A))))
    (d.shapeTermIntegrable hk X) G (d.guard_closed x i R)
    (fun t _ hp => d.shapeSameSpots hk X hi hw nh hφ hm hn x t hp) TS ht

theorem shapePausedSame (hk : k ≤ endIndex) (X : TangentV)
    (hi : i < (F₀.pinned rₛ).grid.k) (hw : w ∈ Plate β J A) (nh : (k : ℝ) ≤ A)
    (hφ : 2*(TwoLoop.Return.FinitePart.segment φ ψ rₛ.1 rₛ.2).radius ≤ A) (hm : m.d.φ.radius ≤ A)
    {f : ℕ} (hf : 60 ≤ f) (ht : A^f*(F₀.pinned rₛ).grid.t (i+1) ≤ (F₀.pinned rₛ).grid.t (l+1)) (x : UnitTorus) :
    let V := (shapeMotion d ((pause_le (F₀.pinned rₛ) N θ k i).trans hk) X).perturb
    ∀ᵐ z ∂twins W (Metric.closedBall x (sensorRadius (F₀.pinned rₛ) l)), ∀ b ≤ i, ∀ y,
      dist y x ≤ A^8 * Real.sqrt ((F₀.pinned rₛ).grid.t (i+1)) →
      (h₀).bareSpot (π₀) b (V.average volume z.1 - V.average volume z.2) y = 0 := by
  apply d.shapeSameDirections _ X hi hw ((Nat.cast_le.mpr (pause_le (F₀.pinned rₛ) N θ k i)).trans nh) hφ hm _ x
  intro a
  have h₂ : 3 ≤ A := by linarith only [(F₀.pinned rₛ).large]
  have h₁ : 1 ≤ A := by linarith
  have he := d.slot_past hk hi a
  rw [div_right_comm (A^2) 2]
  refine le_trans ?_ (slot_gap (F₀.pinned rₛ) hf ht)
  have hq : A^8 + A^2 + A^2/2 ≤ A^10 := by
    have hu := pow_le_pow_right₀ h₁ (show 2 ≤ 8 by decide)
    have hv := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ A^8)
    rw [←pow_succ] at hv
    refine le_trans ?_ (hv.trans (pow_le_pow_right₀ h₁ (show 8+1 ≤ 10 by decide)))
    linarith only [hu,sq_nonneg A]
  linarith only [he,mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg ((F₀.pinned rₛ).grid.t (i+1)))]

theorem shapePausedSilent (hk : k ≤ endIndex) (X : TangentV)
    (hi : i < (F₀.pinned rₛ).grid.k) (hw : w ∈ Plate β J A) (nh : (k : ℝ) ≤ A)
    (hφ : 2*(TwoLoop.Return.FinitePart.segment φ ψ rₛ.1 rₛ.2).radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    {f : ℕ} (hf : 60 ≤ f) (ht : A^f*(F₀.pinned rₛ).grid.t (i+1) ≤ (F₀.pinned rₛ).grid.t (l+1)) (x : UnitTorus) :
    let V := (shapeMotion d ((pause_le (F₀.pinned rₛ) N θ k i).trans hk) X).perturb
    ∀ᵐ z ∂twins W (Metric.closedBall x (sensorRadius (F₀.pinned rₛ) l)), (h₀).frozenGood i z.1 →
      ∀ a : UnitTorus, ∀ u v : Dᵣ, Screen.Supported u (testing (A^4*(τ₀)) a) →
        Screen.Supported v (testing (A^4*(τ₀)) x) →
        ⟪(u:H₀),(h₀).frozenNoise (π₀) i z.1 (V.average volume z.1 - V.average volume z.2)
          (v:H₀)⟫_ℂ = 0 := by
  intro V
  have hn : 1 ≤ (⌊A⌋₊:ℝ) := by
    exact_mod_cast (Nat.le_floor (show ((1:ℕ):ℝ) ≤ A by push_cast;linarith only [(F₀.pinned rₛ).large]))
  have hr : Real.sqrt ((F₀.pinned rₛ).grid.t i) ≤ A^4*(τ₀) :=
    (Real.sqrt_le_sqrt ((F₀.pinned rₛ).grid.increasing (Nat.le_succ i) hi)).trans
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) (one_le_pow₀ (show 1 ≤ A by linarith only [(F₀.pinned rₛ).large])))
  let U := Metric.closedBall x (sensorRadius (F₀.pinned rₛ) l)
  have he := (Twin.first ν₀ (OffBall.rawInfo W U).le).quasiMeasurePreserving
  filter_upwards [d.shapePausedSame hk X hi hw nh hφ hm hf ht x,
    he.ae ((h₀).muted_noise (π₀) hi.le hn),he.ae ((h₀).telescope_noise (π₀) hi.le)]
    with z hz hv hs
  intro hg a u v hu hh
  let D := V.average volume z.1 - V.average volume z.2
  have hmute := hv hg D x (5*(A^4*(τ₀))) (fun b hb y hy =>
    hz b hb y (hy.trans (muted_radius (s:=(F₀.pinned rₛ)) hi ha)))
  exact silent_cross hi.le hr hmute _ (fun j => (h₀).incidence (π₀) j z.1 D)
    (hs hg D i le_rfl) hu hh


end Board
end Gauge
end Critical.Shield.Method.Vary
end
