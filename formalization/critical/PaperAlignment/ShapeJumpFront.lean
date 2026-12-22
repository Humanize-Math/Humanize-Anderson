import PaperAlignment.ShapeJumpPast
import PaperAlignment.ShapeDriftMonitor
import Critical.TangentSlotPulseFrontier

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance shapeJumpFrontFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance shapeJumpFrontSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance shapeJumpFrontBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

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

def shapeSlotSafe (d : Board (F₀.pinned rₛ) w N θ M) (k : ℕ) (E : Set (ℕ → Ω)) :=
  d.room.self_of_nhds.safe (indices k) \ E

theorem shapeSuppliedGuard (hi : i ≤ endIndex) (X : TangentV)
    (hk : k < (F₀.pinned rₛ).grid.k) (_he : E ⊆ (h₀).safe k) (x : UnitTorus) {R : ℝ} (hr : 0 ≤ R)
    (h : Guard ((ν₀).restrict E) ((h₀).touch k) (d.shapePastSlope hi X k) L) :
    ∃ Y : (ℕ → Ω) → ℝ, (∀ z, 0 ≤ Y z) ∧
      Bound ((ν₀).restrict E) 128 Y (sensorBudget m R*L) ∧
      ∀ z a, dist a x ≤ R*Real.sqrt ((F₀.pinned rₛ).grid.t (k+1)) → |d.driftPastRate hi X k z a| ≤ Y z := by
  obtain ⟨U,hU,hu,hb,hp,hG⟩ := h
  have hL := (hp x).pos
  have hh := (h₀).mask_local_moment hk (arcDirectionAt (r₀) w.2.1.2.1 X) (totalMotion d hi X k)
    (E:=E) (by decide : 0 < (128:ℕ)) hL hr U hU hu hb
    (fun y => by simpa using (hp y).upper) x
  obtain ⟨Y,hY,hy,hy',hq⟩ := hh (hG.mono fun z hz a _ hne u hu' =>
    hz u ((h₀).touched k z a u hne hu'))
  exact ⟨Y,hY,⟨mul_nonneg (sensorBudget_nonneg _ _) hL,hy,hy'⟩,hq⟩

theorem shapePulseGuards (hi : i ≤ endIndex) (X : TangentV)
    (hl : l ≤ (F₀.pinned rₛ).grid.k) (he : E ⊆ (h₀).safe l) (x : UnitTorus) {R : ℝ} (hr : 0 ≤ R)
    (hL : 0 ≤ L)
    (h : ∀ k ∈ Finset.Ico (indices i) l,
      Guard ((ν₀).restrict E) ((h₀).touch k) (d.shapePastSlope hi X k) L) :
    ∃ Y : ℕ → (ℕ → Ω) → ℝ, (∀ k ∈ Finset.Ico (indices i) l, ∀ z, 0 ≤ Y k z) ∧
      Bound ((ν₀).restrict E) 128 (fun z => ∑ k ∈ Finset.Ico (indices i) l, Y k z)
        ((q.setup.loss.K*A)*(sensorBudget m R*L)) ∧
      ∀ k ∈ Finset.Ico (indices i) l, ∀ z a, dist a x ≤ R*Real.sqrt ((F₀.pinned rₛ).grid.t (k+1)) →
        |d.driftPastRate hi X k z a| ≤ Y k z := by
  let T := Finset.Ico (indices i) l
  have hh (k) (hk : k ∈ T) := d.shapeSuppliedGuard hi X
    ((Finset.mem_Ico.mp hk).2.trans_le hl)
    (he.trans (Shot.later_safe (h₀) (Finset.mem_Ico.mp hk).2.le)) x hr (h k hk)
  choose! Y hY hb hy using hh
  refine ⟨Y,hY,?_,hy⟩
  have hh : T.card ≤ (F₀.pinned rₛ).grid.k := by unfold T; rw [Nat.card_Ico]; omega
  exact (Bound.uniform_sum (T:=Y) (by decide : (128:ℕ) ≠ 0) T hb).mono
    (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hh).trans (F₀.pinned rₛ).grid.count)
      (mul_nonneg (sensorBudget_nonneg _ _) hL))

def shapeEarlierGuards (p : Tangent.Budget) (ε : ℝ) (x X : TangentV) (j r : ℕ) (χ : ℝ) : Prop :=
  ∀ a, a < j → ∀ ha' : a < endIndex, ∀ k ∈ between (F₀.pinned rₛ) N θ a,
    ∀ i, ∀ hi : i ≤ a+1, a ≤ i+r →
      Guard (d.pointLaw (a+1)) ((h₀).touch k)
        (d.shapePastSlope (hi.trans ha') X k)
        (Real.exp (offsetGain χ/8*A)*d.shapeRequest p ε x X a)

theorem shapePulseInterval (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (x X : TangentV) (hj : j < endIndex)
    (hi : i < level (F₀.pinned rₛ) N θ j) (hk : k ≤ j) (hr : StopBand (s:=(F₀.pinned rₛ)) (N:=N) (θ:=θ) j o i k) :
    let e := h.geometry d.fit hg hq
    let d₀ := e.budget h.ready
    let H := d.shapeRequest d₀ e.size x X j
    d.shapeEarlierGuards d₀ e.size x X j o χ →
    ∀ l ∈ Finset.Ico (indices k) i,
      Guard ((ν₀).restrict (d.shapeSlotSafe (j+1) E)) ((h₀).touch l)
        (d.shapePastSlope (hk.trans hj.le) X l) (Real.exp (offsetGain χ/8*A)*(A^o*H)) := by
  intro e d₀ H ht l hl
  have hk' : k < j := lt_of_not_ge (fun hh => (not_le.mpr hi)
    ((d.level_le (hk.trans hj.le) hh h).trans hr.2.2.1))
  have hl' : l < level (F₀.pinned rₛ) N θ (j-1+1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
    exact (Finset.mem_Ico.mp hl).2.trans hi
  obtain ⟨a,ha,haj,hla⟩ := slot_interval (i:=k) (j:=j-1) (N:=N) (θ:=θ) (F₀.pinned rₛ)
    (Finset.mem_Ico.mp hl).1 hl' (by omega)
  have he : a < j := by omega
  have hga := ht a he (he.trans hj) l hla k (ha.trans (Nat.le_succ a))
    (haj.trans (Nat.sub_le _ _) |>.trans hr.2.1)
  have hu := d.shapeSlotRequest h hg hq x X hj.le (r:=o)
    ((Nat.sub_le_iff_le_add.mpr hr.2.1).trans ha) he.le
  have hm : d.shapeSlotSafe (j+1) E ⊆ (h₀).safe (level (F₀.pinned rₛ) N θ (a+1)) :=
    fun z hz => Shot.later_safe (h₀) (d.level_le hj (Nat.succ_le_succ he.le) h) hz.1
  obtain ⟨Y,hY,hy,hb,hc,hd⟩ := hga.mono (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le)
  have hm' : (ν₀).restrict (d.shapeSlotSafe (j+1) E) ≤ d.pointLaw (a+1) :=
    Measure.restrict_mono hm le_rfl
  exact ⟨Y,hY,hy,hb,fun y => (hc y).mono_measure hm',ae_mono hm' hd⟩

theorem shapeGuardInduction {p : Tangent.Budget} {ε : ℝ} {x X : TangentV} {r : ℕ}
    (T : ℕ → Prop) (h : ∀ a, ∀ ha' : a < endIndex,
      d.shapeEarlierGuards p ε x X a r χ → T a ∧
        ∀ k ∈ between (F₀.pinned rₛ) N θ a, ∀ i, ∀ hi : i ≤ a+1, a ≤ i+r →
          Guard (d.pointLaw (a+1)) ((h₀).touch k)
            (d.shapePastSlope (hi.trans ha') X k)
            (Real.exp (offsetGain χ/8*A)*d.shapeRequest p ε x X a)) :
    (∀ a, a < endIndex → T a) ∧ (∀ b : ℕ, d.shapeEarlierGuards p ε x X b r χ) := by
  have aux : ∀ b : ℕ, d.shapeEarlierGuards p ε x X b r χ := by
    intro b
    induction b with
    | zero => intro a ha; exact False.elim (Nat.not_lt_zero a ha)
    | succ b ih =>
      intro a ha ha'
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with hab | rfl
      · exact ih a hab ha'
      · exact (h a ha' ih).2
  exact ⟨fun a ha => (h a ha (aux a)).1,aux⟩


end Board
end Gauge
end Critical.Shield.Method.Vary
end
